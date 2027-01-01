From Candidate Require Import ProofBatch0054 ProofBatch0047 ProofBatch0039 ProofBatch0049 ProofBatch0002 ProofBatch0000 ProofBatch0007 ProofBatch0012 ProofBatch0023 ProofBatch0038 ProofBatch0029 ProofBatch0036 ProofBatch0032 ProofBatch0018 ProofBatch0040 ProofBatch0046 ProofBatch0035 ProofBatch0003 ProofBatch0013 ProofBatch0037 ProofBatch0011 ProofBatch0025 ProofBatch0024 ProofBatch0001 ProofBatch0034 ProofBatch0006 ProofBatch0042 ProofBatch0028 ProofBatch0050 ProofBatch0043 ProofBatch0052 ProofBatch0021 ProofBatch0053 ProofBatch0022 ProofBatch0014 ProofBatch0020 ProofBatch0051 ProofBatch0044 ProofBatch0055 ProofBatch0068 ProofBatch0067 ProofBatch0069 ProofBatch0070 ProofBatch0077 ProofBatch0074 ProofBatch0057 ProofBatch0093 ProofBatch0072 ProofBatch0104 ProofBatch0079 ProofBatch0045 ProofBatch0071 ProofBatch0076 ProofBatch0088 ProofBatch0078 ProofBatch0063 ProofBatch0056 ProofBatch0080 ProofBatch0041 ProofBatch0103 ProofBatch0004 ProofBatch0060 ProofBatch0065 ProofBatch0059 ProofBatch0085 ProofBatch0090 ProofBatch0089 ProofBatch0019 ProofBatch0010 ProofBatch0058 ProofBatch0061 ProofBatch0086 ProofBatch0083 ProofBatch0064 ProofBatch0026 ProofBatch0009 ProofBatch0073 ProofBatch0005 ProofBatch0008 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0066 ProofBatch0091 ProofBatch0084 ProofBatch0092 ProofBatch0095 ProofBatch0097 ProofBatch0081 ProofBatch0101 ProofBatch0062 ProofBatch0075 ProofBatch0102 ProofBatch0096 ProofBatch0100 ProofBatch0082 ProofBatch0087 ProofBatch0094 ProofBatch0098 ProofBatch0099.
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
Module Qbpb.
Import Qas Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX QG Qae Qad Qaq.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw Qac Qhf Qan Qcv Qag QbY Qab Qau Qfw Qa8.
Import alignment.
Import Qg0 Qaq Qcj Qeb Qcv Qhp QhG QcY QcX.
Import alignment.
Import Qb2 Qb3i Qas Qb3n.
Example witness_registration_names:forallb(fun key=>forallb(Qag.entry_ok key Yrx)(functions guestAst) &&keeps_key key Yrx after_block_read&&keeps_key key Yrx(Yh guestFn_ws_storage_root_of)) [strlit "bs";strlit "ts";strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem account_witness_mode(warm:bool)body input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(bytes:N)nib rv(owns:word 64->N->Prop): (body=after_block_read \/body=Yh guestFn_ws_storage_root_of) ->owns(n2w 88)(w2n bs+80-88) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start body en ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->registered_by_mode warm en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->evaluate(body,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->registered_by_mode warm last bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros Kind Prefix D start At Nib lo L F I U P Inv Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base;pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(proj1 Inv)as(hp&os&fs&ws&Hp&Al&Hi&BsFit&TxFit&MF&Fst&Top&_).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;destruct Kind as[->| ->].
- apply(YkG en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in*;try assumption;lia.
- apply(YEO en last x rv C);[|exact Run].
apply(YE1 input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in*;try assumption;lia. }
destruct(Yh2 body en last(w2n hp)rv C ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity) (ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Range:YgH en).
{ exists hp;split;[exact Hp|unfold Yus;change(w2n hp<=scratchStart)in Hi;unfold lo in L;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Yw8 QG.entry_call start 0(proj1 M)Base(Ywo start M Base)(body,en)At ltac:(destruct Kind as[->| ->];reflexivity)_ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Align).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yeo8 warm en last bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first hp next lo owns Prefix(path_mapped _ _ _ _ M At)Inv Hp H Align Span L F I);try assumption.
intros g In;pose proof witness_registration_names as All;rewrite forallb_forall in All;specialize(All g In).
apply andb_true_iff in All as(A&S);apply andb_true_iff in A as(G&W).
assert(K:keeps_key g Yrx body=true)by(destruct Kind as[->| ->];assumption).
exact(Yap _ _ G(body,en)C K _ _ Run).
Qed.
Import Qb3o QlP.
  Theorem Yh2A input ctxt s0 k en last lower nib rv(hp bs arr:word 64)(floor:N)(b0:state 64 HostMemory.HostMemory)(sources:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yn en hp ->w2n hp<=w2n Yy ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last -> (forall b len,sources b len ->lo<=w2n b/\w2n b+len<=w2n hp) ->Ycd(sources)b0 en ->Ycd(sources)b0 last.
Proof.
intros D start At Nib lo L F I U P Hp Hi Run Time Inside Kb.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
intros b len x S(Lo&Up);destruct(Inside b len S)as(Lb&Ub).
rewrite<-(Kb b len x S(conj Lo Up)).
apply(YkG en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi ltac:(lia)Nib);unfold lo in*;try assumption;lia.
Qed.
End Qbpb.
Module Qbpc.
Import Qas Qai.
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
Import QaX QG Qae Qad.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qhf Qan Qag QbY Qab Qau Qfw Qa8.
Import alignment.
Import QbG Qhp QcY QcX.
Import alignment.
Import Qb2 QaQ QaC Qas QbU.
Example witness_registration_names:forallb(fun key=>forallb(Qag.entry_ok key Yrx)(functions guestAst) &&keeps_key key Yrx after_block_read&&keeps_key key Yrx(Yh guestFn_ws_storage_root_of)) [strlit "bs";strlit "ts";strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qb3o Qlt QeN.
Import Qbpa Qbpb QlP Qae.
  Theorem Yh2B input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv(fence0:word 64)(len0:N)(sources:word 64->N->Prop) (b0:state 64 HostMemory.HostMemory)(hp:word 64):let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let ext:=fun(b1:word 64)(m:N)=>owns b1 m \/sources b1 m in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YdZ en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun _ parts records zones=>YcL parts records zones fence0 len0) ->Y7 en bs tx msg fence first ext ->Ycd(sources)b0 en ->Yn en hp ->w2n hp<=w2n Yy -> (forall b1 m,sources b1 m ->lo<=w2n b1/\w2n b1+m<=w2n hp) ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YdZ last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun _ parts records zones=>YcL parts records zones fence0 len0) /\ Y7 last bs tx msg fence first ext/\Ycd(sources)b0 last.
Proof.
intros owns ext D start At Nib lo L F I U P SlabEn ExtEn Kb Hp Hi Inside Run Time.
pose proof(Yed en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns _ SlabEn)as Ie.
pose proof(YeoV input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D At Nib L F I U P Ie Run Time)as Ord.
assert(Pre:ext(n2w 88)(w2n bs+80-88))by(left;left;left;left;unfold YbC;right;right;right;right;right;auto).
pose proof(Yh29 after_block_read input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)nib rv ext fence0 len0(or_introl eq_refl)Pre D At Nib L F I U P(conj ExtEn(proj2 SlabEn))Run Time)as WS.
split;[exact(conj(proj1 Ord)(proj2 WS))|split;[exact(proj1 WS)|]].
exact(Yh2A input ctxt s0 k en last lower nib rv hp bs arr floor b0 sources D At Nib L F I U P Hp Hi Run Time Inside Kb).
Qed.
End Qbpc.
Module Qbpd.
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
Import QDs Qau Qa8 Qa0 Qdi QaT Qbl QZ QQ QG QJ QY Qab Qac QU QT QpS.
Open Scope N_scope.
Import QjQ QdB QFO.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAq QaQ QaC QbU QJa Qln QeN Qe3 QIz QYG.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qb4B QIz Qab QaT QU Qb7n Qj9 QcX.
Import SourceSemantics Parameters.
Import Qb7o QVb Qcb QcY Qan Qah Qb7q Qb7n Qj9 Qb7s.
Import QaV Qai.
Import QT QJ QaM Qc7 QU ProtectedGlobal.
Import Parameters.
Import QQ QY QaX QG.
Import SourceSemantics.
Import Qah Qfc Qbl QeK QG Qc8 Qdn Qac Qhf Qan QbY Qcb Qab Qau Qfw Qe6 Qa0 Qa8 QeF Qdi QcY QcX QjQ Qas QbU QaT QU QZ Qce QbLA QbpP QbpR Qay QaC.
  Import QbpY Qbpc QbpX QKR Qlt QeN QlP QaQ.
  Lemma Yh2C {F}(u v b0:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first(owns ext:word 64->N->Prop)(fence0:word 64)(len0:N)(sources:word 64->N->Prop):Yj v=Yj u ->YdZ u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun _ parts records zones=>YcL parts records zones fence0 len0) /\ Y7 u bs tx msg fence first ext/\Ycd(sources)b0 u ->YdZ v bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun _ parts records zones=>YcL parts records zones fence0 len0) /\ Y7 v bs tx msg fence first ext/\Ycd(sources)b0 v.
Proof.
intros E(Sl&Ex&Kb);split;[exact(Yh26 u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Sl)|split;[exact(YvG u v bs tx msg fence first ext E Ex)|]].
intros b1 m a S C;change(memory(Yj v)a=memory b0 a);rewrite E;exact(Kb b1 m a S C).
Qed.
  Theorem Yh2D input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret(fence0:word 64)(len0:N)(sources:word 64->N->Prop)(b0:state 64 HostMemory.HostMemory):let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let ext:=fun(b1:word 64)(m:N)=>owns b1 m \/sources b1 m in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out block_lookup_tail s ->FLOOKUP(globals s)YaG=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YdZ s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun _ parts records zones=>YcL parts records zones fence0 len0) /\Y7 s bs tx msg fence first ext/\Ycd(sources)b0 s ->Ya s(strlit "addr")addr ->Yl s tx 16=Word aw ->YiE s aw addr -> (forall b1 m,sources b1 m ->lo<=w2n b1) ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YdZ t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun _ parts records zones=>YcL parts records zones fence0 len0) /\Y7 t bs tx msg fence first ext/\Ycd(sources)b0 t.
Proof.
intros owns ext D start Root At Nib lo L F I U P Tri Arg Slot Row SegLo Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(Yqn block_lookup_tail s s t addr ret(reached_root _ _) (proj1 Ms)Arg Run)as[Eq|(en&fin&before&last&rv&Mark&Entry&In&Exec&Next&_&Visit&RunW&Exit)].
- exact(Yh2C s t b0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns ext fence0 len0 sources Eq Tri).
- assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
pose proof(Yh2C s en b0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns ext fence0 len0 sources Entry Tri)as(SlE&ExE&KbE).
assert(SlotE:Yl en tx 16=Word aw)by(change(Yl(Yj en)tx 16=Word aw);now rewrite Entry).
assert(RowE:YiE en aw addr)by(change(YiE(Yj en)aw addr);rewrite Entry;exact Row).
destruct(Yh27 en fin b0 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv fence0 len0 sources Me SlE ExE KbE In SlotE RowE Exec)as(SlF&ExF&KbF).
pose proof(Yh2C fin before b0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns ext fence0 len0 sources Next(conj SlF(conj ExF KbF)))as(SlB&ExB&KbB).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)YaG=Some(ValWord nib)).
{ rewrite(Ykv input ctxt s0 k out before _ D Root To),<-(Ykv input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
pose proof ExB as(hb&_&_&_&Hb&_&Hmax&_&_&_&_&_&_&_&_&_&_&_&_&BoundsB).
assert(Inside:forall b1 m,sources b1 m ->lo<=w2n b1/\w2n b1+m<=w2n hb).
{ intros b1 m S;split;[exact(SegLo b1 m S)|exact(proj2(proj2(BoundsB b1 m(or_intror S))))]. }
destruct(Yh2B input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret fence0 len0 sources b0 hb D(reached_trans _ _ _ _ _ _ Root To)Nb L F I U P SlB ExB KbB Hb Hmax Inside RunW ltac:(lia))as(SlL&ExL&KbL).
exact(Yh2C last t b0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns ext fence0 len0 sources Exit(conj SlL(conj ExL KbL))).
Qed.
End Qbpd.
Module Qbpe.
Import Qas Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX QG Qae.
Import SourceSemantics.
Import Qac Qbl QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qaa Qac Qhf Qag QbY Qab Qbh Qau Qfw Qe6 Qa0 Qa8 Qat.
Import alignment.
Import QcP QbG QbC Qdi.
Import alignment.
Import QcA QmV QjQ QaC QaK Qas QbU QwM Qbi QbC Qaub QzR QG Qaa Qab Qac Qg8 Qag.
Local Abbreviation allocation:=(Yh1 false).
Import QatJ QdB QkK QwM QjQ Qaub Qb7e Q6f Ql5 Qel QoL QD2 QeN.
Import Qb7f QcA QuB.
  Lemma rows_transfer_same_old {F}(s t:state 64 F)hp top bs arr old:List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV t bs)(block_rows++[YaJ])old -> (forall r,List.In r old ->YaD s hp r) ->(forall r,List.In r old ->YaD t top r) ->Ye7 s bs arr ->Ye7 t bs arr.
Proof.
intros Bs Bt Rs Rt R0 hp' items BindT ReadyT.
assert(E:items=old)by exact(Yvv t hp' top bs _ items old BindT Bt ReadyT Rt).
subst items;exact(R0 hp old Bs Rs).
Qed.
  Import QbpU Qlt QeN.
  Theorem Yh2E {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(fence0:word 64)(len0:N):let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>YdZ u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun _ parts records zones=>YcL parts records zones fence0 len0)in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->Tables s ->YbI s msg ->Ye7 s bs arr ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->Tables t/\Ye7 t bs arr.
Proof.
intros owns Tables M Base Root Low Before Hi Align KB Init Disjoint R0 Run.
destruct(YeyK initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB(Yed s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns _ Init)Disjoint Run)as(Final&MsgWords&WarmWords).
destruct Init as(Rt&hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& ((Packet&Heat) &SlabE) &IX).
destruct Rt as(h&os&fs&ws&Ph&Al&Max&BTx&Tx&Fence&After&Top&Bg&Tg&Br&Trow&Warm&Gr&Unique&Bounds).
unfold Yn in Ph,H;rewrite H in Ph;injection Ph as<-.
set(bytes:=w2n stop-w2n packet).
set(pieces:=YeK s hp dir parts records zones).
set(pinned:=fun b k=>YOg bs tx(old++fresh)b k \/pieces b k \/(b=packet/\k=bytes)).
assert(PacketRange:88<=w2n packet/\24<=bytes/\w2n packet+bytes<=w2n hp)by(apply Bounds;right;auto).
assert(Range:forall b k,Yvf pinned buf b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n hp).
{ intros b k[[[(-> & ->)|[(-> & ->)|(r&I&S)]]|[Piece|(-> & ->)]]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 G r I))as(L&W&Wide&Live);exact(YcI s hp _ _ _ _ Live L Wide b k S).
- exact(Yn1 s hp dir parts records zones Dir b k Piece).
- exact PacketRange.
- unfold sourceBase in Low;lia. }
assert(Away:Yav(Yvf pinned buf)index).
{ intros b k q m[[A|[P|(-> & ->)]]|S]Seg.
- exact(Apart b k q m A Seg).
- destruct(Safe q m Seg)as(Cov&Rows&Lists).
exact(YCT s hp dir parts records zones q m(proj2(proj2(proj2(proj2(proj2 Dir)))))Cov Rows Lists b k P).
- destruct(IX q m Seg);[right|left];assumption.
- exact(Scratch b k q m S Seg). }
destruct(YeBb initial s t hp index buf rv pinned M Base Root H Al ltac:(lia)Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)as(top&arrays&Ptr&A&Span&New&Kept&Origin&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
set(more:=Yw6 parts hp top).
assert(Shape:more=parts \/(more=Yqk parts hp top/\w2n hp+24<=w2n top))by(unfold more,Yw6;destruct(decide _);auto).
assert(Ext:forall b k,parts b k ->more b k)by(intros b k P;destruct Shape as[->|(-> &_)];[exact P|left;exact P]).
assert(Ret:forall b k,YcL parts records zones b k ->YcL more records zones b k).
{ intros b k((p&n0&P&L&U) &Away0);split;[exists p,n0;auto|exact Away0]. }
pose proof(YJ _ _(proj1 M)_ _ Root)as C.
assert(Dt:YcW t top dir more records zones).
{ refine(Yp8 s t hp top dir parts more records zones Dir(path_mapped _ _ _ _ M Root)Dom Byte Ptr(proj1 Span)Shape(Yap _ _(proj1 fill_preserves_account_directory)(allocation,s)C(proj2 fill_preserves_account_directory)_ _ Run)_).
intros b k P a Cell;apply(Words b k a(or_intror(or_introl P))Cell).
destruct Regions as(_&_&_& (Cov&Rows&Lists) &_).
pose proof(YCT s hp dir parts records zones buf 64(proj2(proj2(proj2(proj2(proj2 Dir)))))Cov Rows Lists b k P).
unfold YU in*;unfold YC in Cell;lia. }
assert(OwnBuf:YdF(YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold YbC;cbn[builder_base YqX];right;right;right;right;left;split;[reflexivity|rewrite Yo by(pose proof(w2n_lt tx);lia);lia]. }
assert(RowWords:forall r,List.In r(old++fresh) ->forall b k a,YV r b k ->YC b k a ->memory t a=memory s a).
{ intros r I b k a Seg Cell;apply(Words b k a(or_introl(or_intror(or_intror(ex_intro _ r(conj I Seg)))))Cell).
destruct(proj2(proj1 G r I)buf 64 b k OwnBuf Seg);unfold YC in Cell;[right|left];lia. }
assert(Fb:forall a,YC bs 80 a ->memory t a=memory s a).
{ intros a Cell;apply(Words(n2w 88)(w2n bs+80-88)a(or_introl(or_introl(conj eq_refl eq_refl))));unfold YC in*;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia. }
assert(Ft:forall a,YC tx 72 a ->memory t a=memory s a).
{ intros a Cell;apply(Words tx 72 a(or_introl(or_intror(or_introl(conj eq_refl eq_refl))))Cell);unfold YC in Cell;right;lia. }
assert(WarmReady:forall q,List.In q ws ->Ybi s hp q)by(intros q I;exact(proj1(proj1 Gr q(in_or_app _ _ _(or_intror I))))).
assert(HeatT:YBY t top more records zones msg).
{ split;[apply Ret;exact(proj1 Heat)|exists ws;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom MsgWords)|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;split.
+destruct(WarmReady r I)as(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(Yma s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte(fun b k a=>WarmWords hp ws H Warm WarmReady r b k a I)).
+intros b k Seg;apply Ret;exact(YeZ4 s hp parts records zones msg Heat ws Warm WarmReady r I b k Seg). }
assert(BlT:List.Forall2(YaV t bs)(block_rows++[YaJ])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom Fb)|exact Bl].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->YaD t top r).
{ intros r I;assert(I2:List.In r(old++fresh))by(apply in_or_app;left;exact I).
destruct(Strong r I2(or_introl I))as(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(Yf8 s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte(RowWords r I2)). }
pose proof(rows_transfer_same_old s t hp top bs arr old Bl BlT(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))ReadyT R0)as RowsT.
split;[|exact RowsT].
split;[exact Final|exists top,more,records,zones,old,fresh,(YdP index arrays)].
do 18(split;[shelve|]).
{ intros b k Seg;destruct(Kept packet bytes b k(or_introl(or_intror(or_intror(conj eq_refl eq_refl))))Seg);[right|left];assumption. }
Unshelve. all:try assumption;try lia.
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom Ft)|exact Tr].
intros spec I;unfold tx_rows in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
- exact(Yly s t hp top _ _ G(proj1 Span)Dom Byte(fun r b k a I=>RowWords r I b k a)).
- intros r I Case;assert(R:YaD s hp r).
{ apply(Strong r I);destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yl in*;rewrite<-Slot;symmetry;apply Ft;unfold YC;assert(i+8<=72)by(cbn in Off;lia);rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct R as(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(Yf8 s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte(RowWords r I)).
- intros r I b k S;apply Ret;exact(Sep r I b k S).
- rewrite(Yap _ _(proj1 fill_preserves_builder_index)(allocation,s)C(proj2 fill_preserves_builder_index)_ _ Run);exact Name.
- intros b k q m O Seg;exact(Kept b k q m(or_introl(or_introl O))Seg).
- intros b k q m O Seg;exact(Kept b k q m(or_intror O)Seg).
- exact(Y1b s t hp top dir parts records zones index(YdP index arrays)Dir Safe New eq_refl Origin).
- destruct Regions as(B&T&X&S&K);exact(conj(Ret _ _ B)(conj(Ret _ _ T)(conj(Ret _ _ X)(conj(Ret _ _ S)(Ret _ _ K))))).
- exact(conj(conj(Ret _ _ Packet)HeatT)(Ret _ _ SlabE)).
Qed.
End Qbpe.
Module Qbpf.
Import Qas.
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
Import QQ QaX QG Qae.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qhf Qag QbY Qab Qau Qfw Qa8.
Import alignment.
Import alignment.
Import Qb2 Qfr QaQ QaC Qas QbU QzR QG Qab Qg8 Qag QVG.
Local Abbreviation allocation:=(Yh1 false).
Example allocation_record_names: (forallb(Qag.entry_ok(strlit "bs")YPt)(functions guestAst)=true/\keeps_key(strlit "bs")YPt allocation=true) /\ (forallb(Qag.entry_ok(strlit "ts")YPt)(functions guestAst)=true/\keeps_key(strlit "ts")YPt allocation=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qb7d QVG Qae.
  Theorem Yh2F {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(X:word 64->N->Prop):let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YbI s msg ->Y7 s bs tx msg fence first(fun b k=>owns b k \/X b k) ->evaluate(allocation,s)=(Some(panSem.Return rv),t) -> (forall hp,Yn s hp ->exists top,Yn t top/\w2n hp<=w2n top) ->Y7 t bs tx msg fence first(fun b k=>owns b k \/X b k).
Proof.
intros owns M Base Root Low Before Hi Align KB Init Sep Ext Run Grow.
destruct(YeyJ initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB Init Sep Run)as(Words&Rt&_).
pose proof Ext as(h&os&fs&ws&H&_&_&_&_&_&_&_&BsS&TsS&_).
destruct(YAr s bs tx msg fence first h _ Ext H)as(old&fresh&warm&Bl&Tr&Wa&Gr&Rec).
destruct(Grow h H)as(top&Ht&Le).
pose proof Rt as(h2&_&_&_&H2&Al2&Max2&_&_&_&_&_&BsT&TsT&_).
unfold Yn in Ht,H2;rewrite Ht in H2;injection H2 as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Rec t top Ht Al2(conj Le Max2));[rewrite BsT,BsS;reflexivity|rewrite TsT,TsS;reflexivity|exact Dom|exact Byte|].
intros a C;apply(Words h old fresh warm H Bl Tr Wa);[|exact C].
split;[|exact(proj2 Gr)].
intros r I;destruct(proj1 Gr r I)as(R&A);split;[exact R|intros b k c m O S;exact(A b k c m(or_introl O)S)].
Qed.
End Qbpf.
Module Qbpg.
Import Base Classical.
Import words.
Import panSem.
Import QdB Qas Qae Qab.
Open Scope N_scope.
Import finite_map.
Import Qb2 QaT Qau Qae.
Import QBU QtF Qat Qe6.
  Theorem Yh2G {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling sources:YFL s bs pl rows n bo arr tx log buf cell directory floor ceiling -> (forall b len,Yde sources b len ->ceiling<=w2n b) ->exists hp index,Yn s hp/\FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq index)) /\ Yau index=28/\YaD s hp index/\Yav(Yvf(Yde sources)buf)index.
Proof.
intros(hp&segments&records&zones&old&fresh&index&H&Dir&B&T&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&SepI&Floor&FB&Regions&Reads)Above.
exists hp,index;split;[exact H|split;[exact Name|split;[exact Width|split;[exact Ready|]]]].
intros b len c k[Sg|Sb]Seg.
- pose proof(proj2 Reads index Name Ready c k Seg);pose proof(Above b len Sg);unfold YU;lia.
- exact(Scratch b len c k Sb Seg).
Qed.
End Qbpg.
Module Qbph.
Import Base Classical.
Import words.
Import panSem.
Import QdB Qas Qae Qab.
Open Scope N_scope.
Import finite_map.
Import Qb2 QaT Qau.
Import QBU QtF.
Import Qbpg Q0x Qcy QcA Qe6 Qae.
  Definition Yh2H {F}(s:state 64 F)(segs:word 64->N->Prop)(buf:word 64):=forall h r,Yn s h ->YaD s h r ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq r)) ->Yav(Yvf segs buf)r.
Lemma Yh2I {F}(s t:state 64 F)segs buf:YNr s t ->Yh2H s segs buf ->Yh2H t segs buf.
Proof. intros O K h r H R N;destruct(O h r H R N)as(hp&Hs&Rs&Ns);exact(K hp r Hs Rs Ns). Qed.
  Lemma Yh2J {F}(s t:state 64 F)hp top ix:Yn s hp ->YaD s hp ix ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq ix)) ->Yn t top ->YaD t top ix ->FLOOKUP(globals t)(Yag false)=Some(ValWord(Yq ix)) ->YNr s t.
Proof.
intros H R N Ht Rt Nt h q P Rq Nq.
assert(A:Yq q=Yq ix)by(rewrite Nt in Nq;injection Nq as E;symmetry;exact E).
assert(E:q=ix)by exact(Ya9 t h top q ix(YaQ t h q Rq)(YaQ t top ix Rt)A).
subst q;exists hp;exact(conj H(conj R N)).
Qed.
  Lemma Yh2K {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling sources:YFL s bs pl rows n bo arr tx log buf cell directory floor ceiling -> (forall b len,Yde sources b len ->ceiling<=w2n b) ->Yh2H s(Yde sources)buf.
Proof.
intros C Above h r Hh Rr Nr.
destruct(Yh2G s bs pl rows n bo arr tx log buf cell directory floor ceiling sources C Above)as(hp&ix&H&N&_&R&Ap).
assert(h=hp)by(unfold Yn in Hh,H;rewrite H in Hh;now injection Hh);subst h.
assert(A:Yq r=Yq ix)by(rewrite N in Nr;injection Nr as E;symmetry;exact E).
assert(E:r=ix)by exact(Ya9 s hp hp r ix(YaQ s hp r Rr)(YaQ s hp ix R)A).
subst r;exact Ap.
Qed.
End Qbph.
Module Qbpi.
Import Base Classical.
Import words.
Import panSem.
Import QdB Qas Qae Qab.
Open Scope N_scope.
Import finite_map.
Import Qb2 QaT Qau.
Import Qcy QcA Qe6 Qae.
Import Qbph.
  Lemma Yh2L {F}(t:state 64 F)(segs:word 64->N->Prop)(buf:word 64)top ix:Yn t top ->YaD t top ix ->FLOOKUP(globals t)(Yag false)=Some(ValWord(Yq ix)) ->Yav(Yvf segs buf)ix ->Yh2H t segs buf.
Proof.
intros H R N Ap h r Hh Rr Nr.
assert(h=top)by(unfold Yn in Hh,H;rewrite H in Hh;now injection Hh);subst h.
assert(A:Yq r=Yq ix)by(rewrite N in Nr;injection Nr as E;symmetry;exact E).
assert(E:r=ix)by exact(Ya9 t top top r ix(YaQ t top r Rr)(YaQ t top ix R)A).
subst r;exact Ap.
Qed.
End Qbpi.
Module Qbpj.
Import Qaub Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX QG Qae.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qhf Qag QbY Qab Qau Qfw Qe6 Qa8.
Import alignment.
Import alignment.
Import QaQ QaC Qas QbU Qaub QzR QG Qab Qg8 Qag.
Local Abbreviation allocation:=(Yh1 false).
Import QatJ QdB Qaub Qb7e.
Import Qb7f QuB.
Import QbpU Qlt QeN.
Import Qbpe Qbpf Qbph Qbpi QlP Qe6.
  Theorem allocation_carry {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(fence0:word 64)(len0:N)(sources:word 64->N->Prop)(b0:state 64 F):let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>YdZ u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun _ parts records zones=>YcL parts records zones fence0 len0)in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->let segs:=sources in let ext:=fun p k=>owns p k \/segs p k in Tables s ->YbI s msg ->Ye7 s bs arr ->Y7 s bs tx msg fence first ext ->Ycd segs b0 s ->Yh2H s segs buf ->(forall p k,segs p k ->w2n buf+64<=w2n p) ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->Tables t/\Ye7 t bs arr/\Y7 t bs tx msg fence first ext/\ Ycd segs b0 t/\Yh2H t segs buf.
Proof.
intros owns Tables M Base Root Low Before Hi Align KB segs ext Init Sep R0 Ex Keep Kai Above Run.
destruct(Yh2E initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv fence0 len0 M Base Root Low Before Hi Align KB Init Sep R0 Run)as(Final&Rows).
pose proof(Yed s bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns _ Init)as Plain.
pose proof Plain as(_&hp&parts&records&zones&old&fresh&ix&H&Dir&Bl&Tr&G&Strong&SX&Name&Width&Order&Ready&_).
pose proof Ex as(h&os&fs&ws&Ph&Al&Max&BTx&Tx&Fence&After&Top&Bg&Tg&Br&Trow&Warm&Gr&Unique&Bounds).
assert(h=hp)by(unfold Yn in Ph,H;rewrite H in Ph;now injection Ph);subst h.
assert(Range:forall p n,Yvf segs buf p n ->88<=w2n p/\24<=n/\w2n p+n<=w2n hp).
{ intros p len[S|(-> & ->)];[exact(Bounds p len(or_intror S))|unfold sourceBase in Low;lia]. }
destruct(YeBb initial s t hp ix buf rv segs M Base Root H Al ltac:(lia)Max Width Ready(Kai hp ix H Ready Name)Range Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)as(top&arrays&Ptr&A&Span&New&Ap&Origin&Words).
pose proof(proj1 Span)as Grow.
assert(Kt:Ycd segs b0 t).
{ intros b len a S C;pose proof(Above b len S);destruct C as(Lo&End).
rewrite(Words b len a S(conj Lo End)ltac:(right;lia));exact(Keep b len a S(conj Lo End)). }
refine(conj Final(conj Rows(conj _(conj Kt _)))).
- apply(Yh2F initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv segs M Base Root Low Before Hi Align KB Plain Sep Ex Run).
intros p P;unfold Yn in P,H;rewrite H in P;injection P as<-;exists top;auto.
- refine(Yh2L t segs buf top(YdP ix arrays)Ptr New _ Ap).
pose proof(YJ _ _(proj1 M)_ _ Root)as C.
rewrite(Yap _ _(proj1 fill_preserves_builder_index)(allocation,s)C(proj2 fill_preserves_builder_index)_ _ Run);exact Name.
Qed.
End Qbpj.
Module QCz.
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
Import QDs Qau Qa8 Qae Qa0 Qdi QaT Qbl QZ QQ QG QJ Qaf QY Qab QU QT QN QpS.
Open Scope N_scope.
Import QjQ QdB QFO.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAq QaQ QaC QbU QJa Qln QeN Qe3 QIz QYG.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qfr Qb4B Q5c QIz Qab QaT QU Qb7n Qj9 QcX.
Import SourceSemantics Parameters.
Import Qb7o Qcb QcY Qan Qah Qai QbL7 QKV.
Import alignment.
Import Qaw.
Import QboP QbpT QuB Qay.
Import QAG QbLA Q0x Qlt QbL9 Qg8 Qb6W Qb7l Qb8F QPu QCV Qb85 Qb8A QQF QoL QbLF QlP Qj9 Qaub Qe6.
Import Qbpd Qbpj Qbph QeN.
Definition YjZ {F}(b0 u:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0(sources:word 64->N->Prop) :=let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let segs:=sources in YdZ u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun _ parts records zones=>YcL parts records zones fence0 len0) /\ Y7 u bs tx msg fence first(fun b k=>owns b k \/segs b k) /\ Ycd segs b0 u/\ Yh2H u segs buf.
Lemma Yh2M {F}(u v b0:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0(sources:word 64->N->Prop):Yj v=Yj u ->YjZ b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources ->YjZ b0 v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources.
Proof.
intros E(S&Ex&K&A).
destruct(Yh2C u v b0 bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first _ _ fence0 len0 sources E(conj S(conj Ex K)))as(Sv&Ev&Kv).
exact(conj Sv(conj Ev(conj Kv(Yh2I _ _ _ _(YEq u v E)A)))).
Qed.
Theorem Yh2N input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret(X:word 64->N->Prop)prefix(fence0:word 64)(len0:N)(sources:word 64->N->Prop)(b0:state 64 HostMemory.HostMemory):let Carry:=fun u=>YjZ b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources in let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(YqP false)s ->FLOOKUP(globals s)YaG=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Tables s ->Ya s(strlit "addr")addr ->Yl s tx 16=Word aw ->YiE s aw addr ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbI s msg ->Ye7 s bs arr ->88<=w2n(YD bs) ->w2n(YD bs)+24<=w2n bo ->w2n bo<=w2n arr+128 ->w2n arr+128<=w2n buf ->X(n2w 88)prefix ->lo<=88+prefix -> (forall h r,Yn s h ->YaD s h r ->Yl s bs 72=Word(Yq r) ->forall b len,YV r b len ->X b len) ->YdZ s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ymz X s dir packet) ->YOG s dir buf ->Ys4 s bs -> (forall p k,sources p k ->w2n buf+64<=w2n p) ->Carry s ->evaluate(YqP false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Carry t.
Proof.
intros Carry owns Tables D start Root At Nib lo L F I U P Init Arg Slot Row KB Low Hi Align Stable R0 K88 KBo BoArr ArrBuf Old EndPrefix Block Indexed Span InitialSep Above Cs Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(C:code s=Yi)by exact(YJ _ _(proj1 M)_ _ Full).
assert(Frame:forall u v,Yj v=Yj u ->Tables u ->Tables v).
{ intros u v Eq;exact(Yr5 u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
destruct(Ye5F false _ s s t addr buf ret C(reached_root _ _)Arg KB Run)as(g&m&a&z&v&G&En&Ga&Read&A&After&Key&Alloc&Exit&Cl&Time).
assert(Sg:Yl g tx 16=Word aw)by(change(Yl(Yj g)tx 16=Word aw);now rewrite En).
assert(Rg:YiE g aw addr)by(change(YiE(Yj g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)YaG=Some(ValWord nib))by(change(FLOOKUP(globals(Yj g))YaG=Some(ValWord nib));now rewrite En).
pose proof(YfpG input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init) (YnT s g msg En Stable)Low Hi Ga Sg Rg Read ltac:(lia))as Safe.
pose proof(YnT m a msg After Safe)as Sa.
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n YG)with 2701132496 in L;unfold sourceBase;lia).
pose proof(reached_trans _ _ _ _ _ _ Full A)as AR.
destruct(Yh21 input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init)Ga Sg Rg Read ltac:(lia)(YqJ s g bs _ En R0)K88 KBo BoArr)as(RowsM&XM).
assert(SgT:=YJY s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X En Indexed).
assert(BlockG:forall h r,Yn g h ->YaD g h r ->Yl g bs 72=Word(Yq r) ->forall b len,YV r b len ->X b len).
{ intros hp r Hp R S;apply(Block hp r);[change(Yn(Yj g)hp)in Hp;now rewrite En in Hp|change(YaD(Yj g)hp r)in R;now rewrite En in R|change(Yl(Yj g)bs 72=Word(Yq r))in S;now rewrite En in S]. }
destruct(YezQ input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P Old EndPrefix BlockG SgT Ga Sg Rg(YezB s g dir buf En Span)(YM5 s g bs En InitialSep)Read ltac:(lia))as(OriginM&SpanM&SepM&WM&Y&Ext&Track&Origin&BlockM&Reg).
destruct(Yh2M s g b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources En Cs)as(Sl&Ex&Ke&Ka).
destruct(Yh2D input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v fence0 len0 sources b0 D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P(conj Sl(conj Ex Ke))Ga Sg Rg ltac:(intros p k1 Seg;specialize(Above p k1 Seg);lia)Read ltac:(lia))as(Sm&Em&Km).
assert(Cm:Carry m)by exact(conj Sm(conj Em(conj Km(Yh2I _ _ _ _ Origin Ka)))).
destruct(Yh2M m a b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources After Cm)as(SlA&Ea&Ka0&Ka1).
destruct(allocation_carry start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret fence0 len0 sources b0 M(Yac _ _ _ D)AR B Low Hi Align Key SlA Sa(YqJ m a bs _ After RowsM)Ea Ka0 Ka1 Above Alloc)as(Sz&_&Ez&Kz&Iz).
exact(Yh2M z t b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources Exit(conj Sz(conj Ez(conj Kz Iz)))).
Qed.
End QCz.
Module Qbpk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaC QoA QqT Qzh QbpN QbpO Qas Qfy QZ Qag QbU Qaa QcP QAG QQ QbG QJ Qat Qau Qoq QlP Qcz Qa8.
Open Scope N_scope.
Import alignment.
Import Parameters.
Lemma Yh2O {F}(s t:state 64 F)ws bs pl msg X item:88<=w2n pl ->memaddrs t=memaddrs s ->be t=be s ->Ycd X s t ->(forall a,w2n pl+64<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->YhB s ws bs pl msg X item ->YhB t ws bs pl msg X item.
Proof.
intros Low Dom Byte Keep Early(PW&Placed& (D&Slot) &Size&Older& (h&L&W&Wide&Live) &Loc&High).
pose proof Placed as(lo&hi&Min&Forest).
pose proof Forest as(tab&bound&kinds&live&child&At&End&_).
unfold Yl in Slot;rewrite Slot in At;injection At as<-.
split;[exact PW|split].
- exists lo,hi;split;[exact Min|].
refine(YrL s t ws bs lo hi _ Forest Slot Older _).
intros a A B;apply Early;lia.
- split;[split;[now rewrite Dom|unfold Yl;rewrite Early;[exact Slot|rewrite Yo by(pose proof(w2n_lt bs);lia);lia|rewrite Yo by(pose proof(w2n_lt bs);lia);lia]]|].
refine(conj Size(conj Older(conj _(conj Loc High)))).
exists h;refine(conj L(conj W(conj Wide _))).
refine(Yf8 s t h h _ _ _(table_lanes item)_ Live(N.le_refl _)W eq_refl Dom Byte _).
intros b len a J C;destruct(Loc b len J)as[(P&E)|A].
+unfold YC in C;apply Early;lia.
+exact(Keep b len a(High b len(conj J A))C).
Qed.
Definition Yh2P(pl bs a:word 64):=w2n pl+64<=w2n a/\w2n a+8<=w2n bs.
Lemma Yh2Q bs pl rows n bo arr tx log buf fence first packet stop lo a:let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in 88<=w2n a ->lo<=w2n a ->w2n bs<=w2n buf ->Yh2P pl bs a ->Yfh owns lo bs arr buf a.
Proof.
intros owns L A B(Start&End);split;[lia|split;[lia|split;[now left|split;[left;lia|]]]].
exists(n2w 88),(w2n bs+80-88);split.
- unfold owns,Yaj,YS,YdF,YbC.
left;left;left;right;right;right;right;right;auto.
- unfold YC;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Lemma Yh2R {F}(s t:state 64 F)bs pl msg X tx:Yh1r s s bs pl msg X ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->Ym3 s t tx(Yh2P pl bs) -> (forall ws item,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->YhB s ws bs pl msg X item ->Ycd(YdL msg item)s t) ->Yh1r t t bs pl msg X.
Proof.
intros(L&ws&item&W&Data)Dom Byte G(_&Keep)Fields.
split;[exact L|exists ws,item;split;[now rewrite G|]].
pose proof Data as(_&_&_&_&_&_&_&High).
refine(YwY t ws bs pl msg(YdL msg item)X item _(fun b len J _=>High b len J)).
refine(Yh2O s t ws bs pl msg _ item L Dom Byte(Fields ws item W Data) (fun a A E=>Keep a(conj A E)) (YwY s ws bs pl msg X _ item Data(fun b len J _=>J))).
Qed.
Lemma payload_at_tail {F}(s t:state 64 F)bs pl msg X tx:mapped s ->reached Ybs s YbB t ->Yh1r s s bs pl msg X ->memaddrs t=memaddrs s ->be t=be s ->Ym3 s t tx(Yh2P pl bs) -> (forall ws item,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->YhB s ws bs pl msg X item ->Ycd(YdL msg item)s t) ->Yh1r t t bs pl msg X.
Proof.
intros M At Payload D B Obs Fields.
refine(Yh2R s t bs pl msg X tx Payload D B _ Obs Fields).
exact(proj2(Yai _ _(proj1 decoder_keeps_ws)Ybs s _ _(proj1 M)ltac:(vm_compute;reflexivity)At)).
Qed.
End Qbpk.
Module Qbpl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QaQ QN Qae.
Open Scope N_scope.
Import Ast.
Import QeP Qzh QqT QbpO QCz QlP Qau Qb2 QaC QbU Qas.
Local Opaque guestAst Yi.
Definition Yh2S {F}(s:state 64 F)bs pl tx msg fence first X:=88<=w2n pl/\exists ws item,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\ YhB s ws bs pl msg X item/\ Y7 s bs tx msg fence first(YdL msg item).
Definition Yh2T {F}(s:state 64 F)(fence:word 64):=forall h ix,Yn s h ->YaD s h ix ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq ix)) ->forall p k,YV ix p k ->w2n p+k<=w2n fence.
Lemma Yh2U {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first len0 X R(Used:Prop):YjZ s s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0 R ->Yh2T s fence ->(forall hp,Yn s hp ->w2n hp<=w2n fence+len0) -> (Used ->Yh2S s bs pl tx msg fence first X) ->exists Y:word 64->N->Prop,YjZ s s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0(fun b len=>R b len \/Y b len) /\ (forall p k,Y p k ->w2n fence<=w2n p/\w2n p+k<=w2n fence+len0) /\ (Used ->exists ws item,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\ YhB s ws bs pl msg X item/\Y=YdL msg item).
Proof.
intros(Slab&RT&Keep&Kai)Ceiling Limit Seed.
set(owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
assert(Choose:exists Y:word 64->N->Prop,Y7 s bs tx msg fence first Y/\ (forall p k,Y p k ->w2n msg+176<=w2n p) /\ (Used ->exists ws item,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\ YhB s ws bs pl msg X item/\Y=YdL msg item)).
{ destruct(classic Used)as[A|No].
- destruct(Seed A)as(_&ws&item&W&Data&Live).
exists(YdL msg item);split;[exact Live|split;[intros p k J;exact(proj2 J)|]].
intros _;exists ws,item;auto.
- exists(fun _ _=>False);split;[exact(Yey s bs tx msg fence first(fun _ _=>False)_ RT ltac:(intros p k C;contradiction))|].
split;[intros p k C;contradiction|contradiction]. }
destruct Choose as(Y&Live&Start&Bind).
pose proof Live as(h&os&fs&ws&H&_&_&_&_&FM&_&_&_&_&_&_&_&_&_&Bounds).
exists Y;split;[|split;[|exact Bind]].
- refine(conj Slab(conj(YId s bs tx msg fence first owns R Y RT Live)(conj(fun _ _ _ _ _=>eq_refl)_))).
intros hp ix P Ready Named b len c k[[S|Z]|B]J.
+exact(Kai hp ix P Ready Named b len c k(or_introl S)J).
+right;pose proof(Ceiling hp ix P Ready Named c k J);pose proof(Start b len Z);lia.
+exact(Kai hp ix P Ready Named b len c k(or_intror B)J).
- intros p k Z;pose proof(Start p k Z);pose proof(Bounds p k Z);pose proof(Limit h H);lia.
Qed.
Import Qab Qnl QayE Qcy QcA QBU Qbpk QAG.
Lemma Yh2V {F}(s t:state 64 F)bs pl tx msg fence first X:Yj t=Yj s ->Yh2S s bs pl tx msg fence first X ->Yh2S t bs pl tx msg fence first X.
Proof.
intros E(L&ws&item&W&Data&RT).
assert(G:globals t=globals s)by exact(f_equal(@globals 64 F)E).
split;[exact L|exists ws,item;split;[now rewrite G|]].
split;[exact(YQ8 s t ws bs pl msg X item L E Data)|].
refine(Yje s t bs tx msg fence first _ RT(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)_ _).
- intros k _;now rewrite G.
- intros a _;exact(f_equal(fun z=>memory z a)E).
Qed.
Lemma Yh2W {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor fence:Yj t=Yj s ->YFL s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->Yh2T t fence.
Proof.
intros E(hp&segments&records&zones&old&fresh&index&H&Dir&B&T&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&SepI&Floor&FB&Regions&Reads)h ix P R N.
rewrite(f_equal(@globals 64 F)E:globals t=globals s),Name in N;injection N as A.
assert(ix=index)by exact(Ya9 s h hp ix index(YaQ _ _ _(QayE.ready_frame t s h ix(eq_sym E)R)) (YaQ _ _ _ Ready)(eq_sym A)).
subst ix;exact(proj2 Reads index Name Ready).
Qed.
Import QbpN QQ QJ Qfy Qcz Qag Qoq.
Lemma Yh2X {F}(s t:state 64 F)bs pl tx msg X ws item:mapped s ->reached Ybs s YbB t ->88<=w2n pl ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->YhB s ws bs pl msg X item ->memaddrs t=memaddrs s ->be t=be s ->Ym3 s t tx(Yh2P pl bs) ->Ycd(YdL msg item)s t ->Yh1r t t bs pl msg X.
Proof.
intros M At L W Data Dom Byte(_&Keep)High.
split;[exact L|exists ws,item;split].
- rewrite(proj2(Yai _ _(proj1 decoder_keeps_ws)Ybs s _ _(proj1 M)ltac:(vm_compute;reflexivity)At));exact W.
- pose proof Data as(_&_&_&_&_&_&_&InX).
refine(YwY t ws bs pl msg(YdL msg item)X item _(fun b len J _=>InX b len J)).
exact(Yh2O s t ws bs pl msg _ item L Dom Byte High(fun a A E=>Keep a(conj A E))(YwY s ws bs pl msg X _ item Data(fun b len J _=>J))).
Qed.
End Qbpl.
Module Qbpm.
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
Import Qat Qaa Qau QaP QT QJ Qab QdB Qav4 Qeg.
Open Scope N_scope.
Import QaQ QaT Qfy.
Import SiteTracker.
Import Qb7l Q0d Qa8 Qas.
Import QboK QNh Qau Qat Qaa.
  Lemma Yh2Y {F}(s:state 64 F)bs tx msg(owns:word 64->N->Prop)(packet:word 64)(len:N):owns packet len ->96<=len ->w2n bs+80<=w2n packet ->w2n tx+72<=w2n packet ->w2n msg+176<=w2n packet ->Yj5 s bs tx msg owns(fun b n=>YU b n packet 96).
Proof.
intros Own Len Bs Tx Msg hp old fresh warm _ _ _ _(Ready&_)a Cell.
destruct Cell as[C|[C|[C|(r&b&k&I&S&W)]]].
- exists bs,80;split;[unfold YU;lia|exact C].
- exists tx,72;split;[unfold YU;lia|exact C].
- exists msg,176;split;[unfold YU;lia|exact C].
- exists b,k;split;[|exact W].
destruct(Ready r I)as(_&Ap);specialize(Ap packet len b k Own S);unfold YU in*;lia.
Qed.
  Theorem Yh2Z {F}(tailfin before:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)(packet:word 64)(len:N):Y7 tailfin bs tx msg fence first owns ->owns packet len ->96<=len ->w2n bs+80<=w2n packet ->w2n tx+72<=w2n packet ->w2n msg+176<=w2n packet ->w2n packet+96<=dimword 64 -> (forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) ->YRg tailfin before tx.
Proof.
intros Tables Own Len Bs Tx Msg Fit0 Keep.
apply(Ygzf tailfin before bs tx msg fence first owns _ Tables(Yh2Y tailfin bs tx msg owns packet len Own Len Bs Tx Msg)).
intros b n a Ap(Lo&Hi);apply Keep;intros i Li E;subst a.
rewrite Yo in Lo,Hi by lia;unfold YU in Ap;lia.
Qed.
End Qbpm.
Module Qbpn.
Import list.
Import pan_commonProps.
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
Import QaQ QaT Qfy.
Import SiteTracker.
Import Qb7l Q0d Qa8 Qas.
Import Qau Qat Qaa.
Import Qbpm QVG Qae.
  Theorem Yh2a {F}(tailfin before:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)(packet:word 64)(len:N):Y7 tailfin bs tx msg fence first owns ->owns packet len ->96<=len ->w2n bs+80<=w2n packet ->w2n tx+72<=w2n packet ->w2n msg+176<=w2n packet ->w2n packet+96<=dimword 64 ->FLOOKUP(globals before)(strlit "heap_ptr")=FLOOKUP(globals tailfin)(strlit "heap_ptr") ->FLOOKUP(globals before)(strlit "bs")=FLOOKUP(globals tailfin)(strlit "bs") ->FLOOKUP(globals before)(strlit "ts")=FLOOKUP(globals tailfin)(strlit "ts") ->memaddrs before=memaddrs tailfin ->be before=be tailfin -> (forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) ->Y7 before bs tx msg fence first owns.
Proof.
intros Tables Own Len Bs Tx Msg Fit0 Kh Kbs Kts Dom Byte Keep.
pose proof Tables as(h&os&fs&ws&H&Ah&Hi&_).
destruct(YAr tailfin bs tx msg fence first h owns Tables H)as(old&fresh&warm&Bl&Tr&Wa&G&Rec).
assert(Hb:Yn before h)by(unfold Yn in*;rewrite Kh;exact H).
apply(Rec before h Hb Ah(conj(N.le_refl _)Hi)Kbs Kts Dom Byte).
intros a C;destruct(Yh2Y tailfin bs tx msg owns packet len Own Len Bs Tx Msg h old fresh warm H Bl Tr Wa G a C)as(b&k&Ap&W).
apply Keep;intros i Li E;subst a;destruct W as(Lo&Up);rewrite Yo in Lo,Up by lia;unfold YU in Ap;lia.
Qed.
End Qbpn.
Module Qbpo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaC Qjo Qhc QeP QqT Qzh QbpN Qbpl QbOH Qas QT Qag QbU Qb7a Qaa QQ Qbpn QKn Qaf QJ Qfv QaQ Qat Qoq QbV Qae Qa8.
Open Scope N_scope.
Import lemmas.
Import list.
Import extra.
Definition Yh2b {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet:=exists ws item kb,w2n pl+64<=w2n ws/\YbS s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Ych s ws bs/\Ylc pl bs msg item/\ forall b len,YdL msg item b len ->YU b len packet 96.
Lemma Yh2c {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet(stop dir:word 64):let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in Y7 s bs tx msg fence first owns ->88<=w2n pl ->w2n buf+64<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory s a) -> (forall k,List.In k YrY ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->Yh2b s bs pl rows n bo arr tx log buf msg fence first packet ->Yh2S t bs pl tx msg fence first(YW3 t dir buf packet).
Proof.
intros owns RT L B Packet End D Byte Keep Keys World(ws&item&kb&PW& (Live&_&_&hp&old&fresh&warm&Layout&Away) &Placed&Loc&Gap).
pose proof Live as(h&Ptr&_&_&_&W&Slot&Width&Older&Ready).
destruct Layout as(H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Bl&Tr&Wa&G&ND&_).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
assert(Bounds:forall b len,YdL msg item b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ destruct Ready as(Base&_&Wide&R).
intros b len(J&_);exact(YhM s hp _ _ _ _ R Base Wide b len J). }
assert(RH:Y7 s bs tx msg fence first(YdL msg item)).
{ exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact(proj2 G)]|exact(conj ND Bounds)].
intros r I;split;[exact(proj1(proj1 G r I))|].
intros b len c k(J&_)C;exact(Away r I b len c k(or_intror J)C). }
assert(Fit:w2n packet+96<=dimword 64)by(pose proof(w2n_lt stop);lia).
assert(RU:=YId s bs tx msg fence first owns(fun _ _=>False) (YdL msg item) (Yey s bs tx msg fence first(fun p k=>owns p k \/False)_ RT ltac:(intros b k[J|[]];exact J))RH).
pose proof(Yh2a s t bs tx msg fence first _ packet(w2n stop-w2n packet)RU(or_introl(or_intror(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)ltac:(lia)Packet Fit(Keys(strlit "heap_ptr")ltac:(cbn;tauto)) (Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))D Byte Keep)as After.
split;[exact L|exists ws,item;split;[now rewrite World|split]].
- assert(Data:YhB s ws bs pl msg(YdL msg item)item).
{ exact(conj PW(conj Placed(conj Slot(conj Width(conj Older(conj(ex_intro _ hp Ready)(conj Loc(fun _ _ J=>J)))))))). }
refine(YwY t ws bs pl msg(YdL msg item)_ item _ _).
+refine(Yh1i s t ws bs pl msg _ item L D Byte _ _ Data).
*intros b len a J C;apply Keep;intros i I E;subst a.
pose proof(Gap b len J)as Apart;unfold YC in C;unfold YU in Apart.
rewrite Yo in C by lia;lia.
*intros a _ E;apply Keep;intros i I Eq;subst a;rewrite Yo in E by lia;lia.
+intros b len J _;destruct(Bounds b len J)as(Start&Size&Top).
left;refine(conj Start(conj Size(conj _(conj(Gap b len J)_)))).
*intros q Q;unfold Yn in Q,H;rewrite Keys in Q by(cbn;tauto);rewrite H in Q;injection Q as<-;exact Top.
*right;pose proof(proj2 J);lia.
- exact(Yey t bs tx msg fence first _ _ After(fun _ _ J=>or_intror(or_intror J))).
Qed.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Lemma Yh2d {F}(sys after tailfin before:state 64 F)child:mapped sys ->reached sys_body sys YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),tailfin) ->reached sys_body sys YeJ before ->FLOOKUP(globals before)(strlit "ws")=FLOOKUP(globals tailfin)(strlit "ws").
Proof.
intros M At Child Tail.
destruct(Yai _ _(proj1 decoder_keeps_ws)sys_body sys _ _(proj1 M)ltac:(vm_compute;reflexivity)At)as(Safe&Key).
rewrite(Yap _ _(proj1 decoder_keeps_ws)(YaA,after) (YJ _ _(proj1 M)_ _ At)Safe _ _ Child);cbn[snd];rewrite Key.
exact(proj2(Yai _ _(proj1 decoder_keeps_ws)sys_body sys _ _(proj1 M)ltac:(vm_compute;reflexivity)Tail)).
Qed.
End Qbpo.
Module Qbpp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas QT Qag QQ QJ Qfv Qa8.
Open Scope N_scope.
Import lemmas.
Import list.
Import extra.
Import Qbpo QY2 QoA Qds Qag QlE Qnp Qab QQ.
Lemma Yh2e {F}(s t last:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet:mapped s ->evaluate(YoT,s)=(None,t) ->Yj last=Yj t ->Yh2b s bs pl rows n bo arr tx log buf msg fence first packet ->Yh2b last bs pl rows n bo arr tx log buf msg fence first packet.
Proof.
intros M Run E(ws&item&kb&PW&Prefix&Placed&Loc&Gap).
pose proof(eq_trans(f_equal(@memory 64 F)E)(YN0 s t Run))as Mem.
change(memory last=memory s)in Mem.
assert(Key:forall k,List.In k YmU \/k=strlit "ws" ->FLOOKUP(globals last)k=FLOOKUP(globals s)k).
{ intros k I;rewrite(f_equal(@globals 64 F)E:globals last=globals t).
refine(Yap k(fun _=>false)_(YoT,s)(proj1 M)_ _ _ Run).
- apply forallb_forall;intros row _;reflexivity.
- change(keeps_key k(fun _=>false)YoT=true).
destruct I as[[<-|[<-|[<-|[]]]]| ->];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exists ws,item,kb;split;[exact PW|split;[|split;[|exact(conj Loc Gap)]]].
- refine(Yy1 ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s last(fun k I=>Key k(or_introl I))(Key _(or_intror eq_refl))_ _ _ Prefix).
+exact(eq_trans(f_equal(@memaddrs 64 F)E)D).
+exact(eq_trans(f_equal(@be 64 F)E)B).
+intros a _;now rewrite Mem.
- destruct Placed as(lo&hi&L&Forest).
destruct Prefix as((_&_&_&_&_&_& (_&Slot) &_&Older&_) &_).
exists lo,hi;split;[exact L|].
refine(YrL s last ws bs lo hi _ Forest Slot Older _).
intros a _ _;now rewrite Mem.
Qed.
End Qbpp.
Module Qbpq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qlk QT Qaqz QaF QcR FrameIterationWork QaX Qaz QaB QJ Qab QbF QN Qap.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation system_body:= (Yh guestFn_process_unchecked_system_transaction).
Section Resume.
Context {F:Type}.
Definition resumed(p:prog 64)(x t:state 64 F):Prop:=exists y,evaluate(p,x)=(None,y) /\Yj y=Yj t/\clock y=clock t/\ forall name,name=strlit "done" \/name=strlit "go" ->FLOOKUP(locals y)name=FLOOKUP(locals x)name.
Lemma Yh2f g p q x z t:child_run(If g p q)x q z ->resumed q z t ->resumed(If g p q)x t.
Proof.
intros Edge(y&Eval&Fr&T&Keys).
inversion Edge;subst;exists y;split;[|auto].
rewrite evaluate_eqn;cbn[evaluate_body].
match goal with H:eval _ _=_|- _=>rewrite H end.
cbn;destruct(negb _);congruence.
Qed.
Lemma Yh2g key sh e p x z t:key<>strlit "done" ->key<>strlit "go" ->child_run(Dec key sh e p)x p z ->resumed p z t ->resumed(Dec key sh e p)x t.
Proof.
intros D G Edge(y&Eval&Fr&T&Keys).
inversion Edge;subst;exists(YcU x y key);split.
- rewrite evaluate_eqn;cbn[evaluate_body].
match goal with H:eval _ _=_|- _=>rewrite H end.
match goal with|- context[bool_decide ?D]=>rewrite(proj2(bool_decide_spec D)eq_refl)end.
unfold set_var in Eval;now rewrite Eval.
- split;[exact Fr|split;[exact T|]].
intros name I;assert(N:key<>name)by(destruct I as[-> | ->];assumption).
specialize(Keys name I);unfold YcU;cbn[set_locals locals res_var].
destruct(FLOOKUP(locals x)key);rewrite FLOOKUP_UPDATE||rewrite DOMSUB_FLOOKUP_THM;rewrite Keys;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
Lemma resume_dispatch(x t:state 64 F):code x=Yi ->evaluate(Yz,x)=(None,t) ->resumed Yz x t.
Proof.
intros C Run;exists t;split;[exact Run|split;[reflexivity|split;[reflexivity|]]].
intros key I.
destruct(YaB YE Yz x)as(k&W).
destruct(YUb x t Run)as(b&B).
destruct(Yg2 _ _ _ _ C B Run W)as(z&j&J& [(rv&R& -> &_)|(exn&h&R&Handler&H&_)]).
- reflexivity.
- destruct(YBE _ _ _ _ _ Handler H)as(vs&pc&ls&sh&rv&fin&n&_&_&_&_& -> &_).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct I as[-> | ->];reflexivity.
Qed.
End Resume.
Lemma Yh2h {F}(x z:state 64 F)p:child_run(Dec(strlit "done")One(Const(n2w 0))p)x p z ->z=YaX x.
Proof. intros Edge;inversion Edge;subst;match goal with H:eval _ _=_|- _=>injection H as<-;reflexivity end. Qed.
Lemma Yh2i {F}(u x y:state 64 F):follows_route dispatch_edges YR u Yz x ->code x=Yi ->evaluate(Yz,x)=(None,y) ->resumed YeC(YaX u)y.
Proof.
intros R Code Run.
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
pose proof(resume_dispatch _ _ Code Run)as L0.
pose proof(Yh2g(strlit "err")_ _ _ _ _ y ltac:(discriminate)ltac:(discriminate)G L0)as L1.
pose proof(Yh2f _ _ _ _ _ y F0 L1)as L2.
pose proof(Yh2g(strlit "pc")_ _ _ _ _ y ltac:(discriminate)ltac:(discriminate)E L2)as L3.
pose proof(Yh2f _ _ _ _ _ y D L3)as L4.
exact(Yh2f _ _ _ _ _ y C L4).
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
Import Qcm QaV Qbpq QT QU Qbe Qaqz QaF QcR FrameIterationWork Qa4 QaX Qbq QaR QaH Qb6 Qaz QaB Qaf QJ Qab QahV QY QN QG Qap QbHi Q1U.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation system_body:= (Yh guestFn_process_unchecked_system_transaction).
Lemma Yh2j {F}(u x y:state 64 F):follows_route dispatch_edges YR u Yz x ->code x=Yi ->evaluate(Yz,x)=(None,y) ->exists z,evaluate(YR,u)=(None,z) /\Yj z=Yj y/\ clock z=clock y/\eval z Yar=eval u Yar.
Proof.
intros Path Code Call.
destruct(Yh2i u x y Path Code Call)as(v&Step&Frame&T&Keys).
assert(Done:Ya v(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(Keys _(or_introl eq_refl));apply YaT. }
assert(Skip:evaluate(Ybo,v)=(None,v)).
{ cbv[Ybo YR Yh guestFn_run_frames body].
rewrite evaluate_eqn;cbn[evaluate_body].
lazymatch goal with|- context[eval v ?g]=>assert(Off:eval v g=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Done;reflexivity);rewrite Off end.
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false.
rewrite evaluate_eqn;reflexivity. }
exists(YcU u v(strlit "done"));split.
- change(evaluate(Dec(strlit "done")One(Const(n2w 0))(Seq YeC Ybo),u)=(None,YcU u v(strlit "done"))).
assert(Both:evaluate(Seq YeC Ybo,YaX u)=(None,v)).
{ rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Step;exact Skip. }
rewrite evaluate_eqn;cbn[evaluate_body eval].
unfold YaX,set_var in Both;rewrite Both;match goal with|- context[bool_decide ?D]=>rewrite(proj2(bool_decide_spec D)eq_refl)end;reflexivity.
- split;[exact Frame|split;[exact T|]].
cbn[Yar eval];unfold YcU;cbn[set_locals locals res_var].
destruct(FLOOKUP(locals u)(strlit "done"));rewrite FLOOKUP_UPDATE||rewrite DOMSUB_FLOOKUP_THM;rewrite(Keys _(or_intror eq_refl));cbn[YaX set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Yh2k {F}(head last x:state 64 F)j:frame_trace(Yc9 head)last j ->Qbq.driver_prefix head x ->exists k,frame_trace x last k.
Proof.
intros Trace P;induction P as[|a b P IH On Step];[now exists j|].
destruct IH as(k&T);inversion T;subst.
- unfold Yan in On.
match goal with H:eval _ Yar=_|- _=>rewrite H in On end;discriminate On.
- match goal with H:frame_trace ?u _ _|- _=>assert(u=b)by congruence;subst u;eauto end.
Qed.
Theorem Yh2l {F}(start sys head x y last:state 64 F)rv:code start=Yi ->reached QG.entry_call start system_body sys ->reached system_body sys driver head ->evaluate(driver,head)=(Some(panSem.Return rv),last) ->reached driver head Yz x ->evaluate(Yz,x)=(None,y) ->exists z,Qbq.driver_prefix head z/\Yan Yar z=true/\Yj z=Yj y/\clock z=clock y.
Proof.
intros C Base Hd Drive At Run.
destruct(YdXe _ _ _ _ system_body start sys x dispatch_iteration_route ltac:(vm_compute;reflexivity)C Base(reached_trans _ _ _ _ _ _ Hd At))as(iter&I&R).
destruct(Yfdu start sys iter C Base I)as(h&pre&Visit&Past&On&Eq).
assert(h=head)by(exact(YXI sys h head(YJ _ _ C _ _ Base)Visit Hd)).
subst h iter.
destruct(Yh2j _ x y R(YJ _ _ C _ _(reached_trans _ _ _ _ _ _ Base(reached_trans _ _ _ _ _ _ Hd At)))Run)as(z&Step&Frame&T&Guard).
pose proof(prefix_next head pre z Past On Step)as Next.
exists z;split;[exact Next|split;[|auto]].
destruct(YaB YE driver head)as(k&Work).
destruct(Yai8 _ _ _ _ Drive Work)as(fin&j&Trace&_).
destruct(Yh2k head fin z j Trace Next)as(cost&Rest).
inversion Rest;subst;try assumption.
destruct(Yfe pre On)as(w&G&Pos&_).
change(eval(dec_clock pre)Yar=Some(ValWord w))in G.
match goal with H:eval _ Yar=Some(ValWord(n2w 0)) |- _=>rewrite Guard,G in H;injection H as EqW;contradiction end.
Qed.
Lemma Yh2m {F}(head z:state 64 F)lower:lower<=clock(snd(evaluate(driver,head))) ->Qbq.driver_prefix head z ->Yan Yar z=true ->lower<clock z.
Proof.
intros Time Prefix On.
destruct(Yfe z On)as(w&G&Pos&Tick).
pose proof(reached_child _ _ _ _ _ _(Ycl head z Prefix)(while_body_run _ _ _ w G Pos Tick))as Iter.
pose proof(YaP _ _ _ _ Iter)as End.
destruct(evaluate(YR,dec_clock z))as[r last]eqn:Run.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock last<=clock z-1)in Le.
change(clock(snd(evaluate(driver,head)))<=clock last)in End;lia.
Qed.
End Qbpr.
Module Qbps.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qb5U Qbq Qa4 FrameIterationWork QaR QcR QaH QJ QT QN Qav QTJ SiteTracker Qd2 Qb9 Qcf QjN Qab.
Open Scope N_scope.
Definition finish_header(p:prog 64):bool:=match p with|If(Cmp NotEqual(Var Local x)(panLang.Const _))(Seq panLang.Skip(Seq(panLang.Call _ f[])_))_=>bool_decide(x=strlit "done" /\f=strlit "frame_epilogue") |_=>false end.
Definition Yh2n:=Eval vm_compute in call_closure 5000[](Qd2.callees YR).
Definition Yh2o:=YdB Yh2n.
Local Example iteration_scope:forallb(YaF finish_header Yh2o)(functions guestAst)=true/\ forallb(YaF(fun _=>false)Yh2o)(functions guestAst)=true/\ excludes_site(fun _=>false)Yh2o YR=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Lemma Yh2p {F} p(s t:state 64 F):forallb(fun q=>negb(finish_header q))(subs p)=true ->lreach p s Ybo t ->False.
Proof.
intros Check L;pose proof(proj1(forallb_forall _ _)Check _(lreach_sub _ _ _ _ L))as Bad;discriminate Bad.
Qed.
Theorem Yh2q {F}(head mid:state 64 F):code head=Yi ->reached driver head Ybo mid ->exists x,Qbq.driver_prefix head x/\Yan Yar x=true/\ evaluate(YeC,YaX(dec_clock x))=(None,mid).
Proof.
intros C At;destruct(YetB head _ mid At)as[(Bad&_)|[(Bad&_)|[Bad|[(Bad&_)|(x&Past&On&Inside)]]]];try discriminate Bad.
destruct iteration_scope as(Marks&Calls&Safe).
assert(Cx:code(dec_clock x)=Yi).
{ change(code x=Yi);clear Inside On At;induction Past as[|a b P IH G E];[exact C|].
exact(eq_trans(evaluate_code_invariant _ _ _ _ E)IH). }
pose proof(YNU _ _ _ _ _ _ Marks Calls Safe Cx Inside eq_refl)as L.
change(lreach(Dec(strlit "done")One(panLang.Const(n2w 0))(Seq YeC Ybo))(dec_clock x)Ybo mid)in L.
apply YmH in L as[(Bad&_)|(v&V&_&L)];[discriminate Bad|].
change(Some(ValWord(n2w 0))=Some v)in V;injection V as<-.
apply YeE in L as[(Bad&_)|[Wrong|(u&Step&End)]];[discriminate Bad|exfalso;eapply Yh2p;[|exact Wrong];vm_compute;reflexivity|].
apply YE4 in End as[(_& ->)|(w&Guard&Child)].
- exists x;auto.
- destruct(negb(bool_decide(w=n2w 0)));exfalso;refine(Yh2p _ _ _ _ Child);vm_compute;reflexivity.
Qed.
End Qbps.
Module Qbpt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao QfG QaH QJ Qa4 FrameIterationWork QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao FrameIterationWork.
Import Parameters.
Import Qbq.
Lemma Yh2r {F}(s x z:state 64 F)j:frame_trace x z j ->driver_prefix s x ->driver_prefix s z.
Proof.
intros T;induction T;intro P;[exact P|apply IHT;eapply prefix_next;eassumption].
Qed.
End Qbpt.
Module Qbpu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbpr Qgj QT QdE QcR FrameIterationWork Qa4 Qbq Q6i QaR QaH Qb6 Qaz QaB QJ Qab QN Qap.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation system_body:= (Yh guestFn_process_unchecked_system_transaction).
Import QaF Qbpt QlE QaV Qcm Qtc QbT Qkr Qaf.
Lemma Yh2s {F}(s t:state 64 F)k:k<>strlit "go" ->FLOOKUP(locals(YcU s t k))(strlit "go")=FLOOKUP(locals t)(strlit "go").
Proof.
intros D;unfold YcU;cbn[set_locals locals res_var].
destruct(FLOOKUP(locals s)k);[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];repeat match goal with|- context[decide ?P]=>destruct(decide P);[congruence|]end;reflexivity.
Qed.
Lemma Yh2t {F}(head last:state 64 F)rv:code head=Yi ->evaluate(driver,head)=(Some(panSem.Return rv),last) ->exists x mid ep fin,Qbq.driver_prefix head x/\Yan Yar x=true/\ clock last<clock x/\Yj mid=Yj x/\ evaluate(QdE.epilogue_call,mid)=(None,ep) /\ evaluate(YoT,ep)=(None,fin) /\Yj last=Yj fin.
Proof.
intros C Run;destruct(YaB YE driver head)as(k&Work).
destruct(Yai8 _ _ _ _ Run Work)as(z&j&Trace&E&_).
assert(Off:eval z Yar=Some(ValWord(n2w 0))).
{ clear E;induction Trace;assumption. }
pose proof(Yh2r head(Yc9 head)z j Trace(prefix_entry head))as Past.
clear Trace;inversion Past as[|x v Prefix On Step];subst.
- cbn[Yar eval Yc9 set_var set_locals locals]in Off.
rewrite FLOOKUP_UPDATE in Off;discriminate Off.
- destruct(Yfe x On)as(w&Guard&Pos&Cl).
pose proof(Ycl head _ Past)as Here.
pose proof(YaP _ _ _ _ Here)as Time;rewrite Run in Time.
destruct(evaluate(Yb9,z))as[res final]eqn:Loop;cbn[snd]in Time.
pose proof(evaluate_clock _ _ _ _ Loop).
pose proof(evaluate_clock _ _ _ _ Step)as Clock;change(clock z<=clock x-1)in Clock.
assert(Cx:code(dec_clock x)=Yi)by exact(YJ _ _ C _ _(Ycl head x Prefix)).
assert(NotGo:FLOOKUP(locals z)(strlit "go")<>FLOOKUP(locals x)(strlit "go")).
{ intros Q;cbn[Yar eval]in Off,Guard;rewrite Q,Guard in Off;injection Off as Eq;contradiction. }
destruct(YbMt(dec_clock x)z Cx Step)as[(mid&fin&Sel&Done&Frame&Finish&Eq)|(pc&u&_&Call&Eq)].
+destruct(Yetv mid fin Done Finish)as(ep&_&Epi& [(_&Root)|(_&_&Arm)]).
*exists x,mid,ep,fin;split;[exact Prefix|split;[exact On|split;[lia|]]].
refine(conj Frame(conj Epi(conj Root _)));rewrite Eq in E;exact E.
*exfalso;apply NotGo;rewrite Eq;unfold YcU;cbn[set_locals locals res_var].
destruct(FLOOKUP(locals(dec_clock x))(strlit "done"));[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];rewrite(YfQ6(strlit "go")Ygg eq_refl _ _ _ Arm Logic.I), (YfQ6(strlit "go")QdE.epilogue_call eq_refl _ _ _ Epi Logic.I), (YfQ6(strlit "go")YeC eq_refl _ _ _ Sel Logic.I);cbn[YaX set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+exfalso;apply NotGo;rewrite Eq;unfold Yku.
do 3(rewrite Yh2s by discriminate).
rewrite(YfQ6(strlit "go")Yz eq_refl _ _ _ Call Logic.I);cbn[Ybj YaX set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qbpu.
Module Qbpv.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qau Qd6 QnE Ql0 Qa8 Qat QJ Qab QT.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QaK Q0X QAq QaL QZ QeM QIz.
Import lemmas.
Import Qbi Qaa.
Lemma indexed_row_key_segment_frame {F}(s t:state 64 F)hp r key:Ybi s hp r ->YiE s(Yq r)key ->memaddrs t=memaddrs s ->(forall b n a,YV r b n ->YC b n a ->memory t a=memory s a) ->YiE t(Yq r)key.
Proof.
intros(Base&Width&Wide&Rep)(i&count&keys&stride&ord&j&C&I&K&S&O&L& ->)Dom Keep.
pose proof(YcI s hp _ _ _ _ Rep Base Wide(Yq r)88(or_introl(conj eq_refl eq_refl)))as(_&_&Head).
destruct Rep as(Min&Ak&An&Ao&End&pos&next&live&slots&Lay&_).
destruct Lay as((_&_&_) &_&_&Pc&_&_&_&_&_&Count&Ord).
pose proof(proj2 Count)as Count';rewrite(proj2 C)in Count';injection Count' as<-.
pose proof(proj2 Ord)as Ord';rewrite(proj2 O)in Ord';injection Ord' as Eq.
assert(Slot:forall off v,off<=48 ->Yao s(Yq r)off v ->Yao t(Yq r)off v).
{ intros off v Off[D V];split;[rewrite Dom;exact D|unfold Yl;rewrite(Keep(Yq r)88 _(or_introl(conj eq_refl eq_refl)));[exact V|unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia]]. }
exists i,count,keys,stride,ord,j;split;[exact(Slot 24 _ ltac:(lia)C)|split;[exact I|split;[exact(Slot 32 _ ltac:(lia)K)|split;[exact(Slot 8 _ ltac:(lia)S)|split;[exact(Slot 48 _ ltac:(lia)O)|split;[|reflexivity]]]]]].
rewrite(Keep(array_order(table_arrays_at r)) ((Yc5(table_arrays_at r)+1)*8)_(or_intror(or_intror(or_intror(conj eq_refl eq_refl)))));[exact L|]. unfold YC,YfR;rewrite Eq;split;rewrite<-(n2w_w2n i)at 1;rewrite word_mul_n2w,Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
Import panLang.
Import Qfy.
End Qbpv.
Module Qxc.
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
Import Qfy Qau Qa8 QaL Qab QT QJ.
Open Scope N_scope.
Import Qbpv QaL QboJ QboK QboU QaQ Qaxz.
Definition Ykb {F}(s t:state 64 F)tx:=memaddrs t=memaddrs s/\be t=be s/\YRg s t tx.
Lemma YTA {F}(s:state 64 F)tx:Ykb s s tx.
Proof. split;[reflexivity|split;[reflexivity|split;[reflexivity|intros h r R B p n a S W;reflexivity]]]. Qed.
Lemma YEJ {F}(s u v:state 64 F)tx:Yj v=Yj u ->Ykb s u tx ->Ykb s v tx.
Proof. intros E(D&B&Field&Keep);split;[exact(eq_trans(f_equal(@memaddrs 64 F)E)D)|split;[exact(eq_trans(f_equal(@be 64 F)E)B)|split]].
- exact(eq_trans(f_equal(fun z=>Yl z tx 32)E)Field).
- intros hp src R Slot p n a Seg W;exact(eq_trans(f_equal(fun z=>memory z a)E)(Keep hp src R Slot p n a Seg W)).
Qed.
Lemma YJB {F}(s u v:state 64 F)p res tx:Ykb s u tx ->evaluate(p,u)=(res,v) ->YRg u v tx ->Ykb s v tx.
Proof. intros(D&B&O)Run Next;destruct(evaluate_invariants _ _ _ _ Run)as(Dv&_&Bv&_);exact(conj(eq_trans Dv D)(conj(eq_trans Bv B)(Ygzh s u v tx O D B Next))). Qed.
Lemma Yh2u {F}(s u v:state 64 F)bs tx msg fence first owns addr:Y7 s bs tx msg fence first owns ->Ykb s u tx ->Ykb s v tx ->YnK u tx addr ->YnK v tx addr.
Proof.
intros(hp&os&fs&ws&H&Al&Lim&Block&Tx&Bound&Top&Fit&Bs&Ts&Bl&Tr&Wa&G&_) (Du&Bu&U) (Dv&Bv&V) (tab&Slot&Key).
destruct(YET _ _ _ 3%nat(Build_record_table 32 20 24 8)Tr eq_refl)as(src&J& (Cell&_)).
assert(Member:List.In src((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact J).
change(Yao s tx 32(Yq src))in Cell;pose proof(proj2 Cell)as Fld.
assert(tab=Yq src)by(rewrite(proj1 U),Fld in Slot;now injection Slot);subst tab.
pose proof(proj1(proj1 G src Member))as Ready.
exists(Yq src);split;[exact(eq_trans(proj1 V)Fld)|].
apply(QboJ.indexed_row_key_segment_frame u v hp src addr(Ygzg s u tx hp src U Du Bu Ready Fld)Key(eq_trans Dv(eq_sym Du))).
intros b n a R W;exact(eq_trans(proj2 V hp src Ready Fld b n a R W)(eq_sym(proj2 U hp src Ready Fld b n a R W))).
Qed.
End Qxc.
Module Qbpw.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfy QaX QJ QT Qab QU QayQ QIz Qa8 Qau QaK QaDv.
Open Scope N_scope.
Lemma reusable_item_returns_indexed_address {F}(s t:state 64 F)hp item index addr value:Ybi s hp item ->Ya s(strlit "t")(Yq item) ->Ya s(strlit "ordinal")index ->evaluate(Yh guestFn_htab_item,s)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);addr;value])),t) ->exists key,addr=ValWord key/\YiE s(Yq item)key.
Proof.
intros Ready T I Run;destruct Ready as(_&_&_&_&_&_&_&_&count&next&live&slots&Lay&_&_&_&_&_&Shape).
destruct Lay as(_&_&_&_&_&_&Stride&Keys&Nodes&Count&Order).
destruct(YblE _ _ _ _ _ _ T I Count Run)as[Bad|(Below&Tail)];[discriminate Bad|].
destruct Shape as[(-> &_)|(_&root&tag&Tree&_)];[change(w2n index<0)in Below;lia|].
destruct Tree as(_&_&_&_&_&_&_&_&Rows).
destruct(Rows index Below)as(leaf&Selected&Live).
destruct(YeMz _ _ _ _ _ _ _ _ _ _ _ T I Count Keys Stride Order Selected Nodes Run)as[Bad|(_&Values)];[discriminate Bad|].
injection Values as Key Value;exists(array_keys(table_arrays_at item)+leaf*n2w(Qau.table_stride item))%w;split;[exact Key|].
exists index,count,(array_keys(table_arrays_at item)),(n2w(Qau.table_stride item)),(array_order(table_arrays_at item)),leaf.
exact(conj Count(conj Below(conj Keys(conj Stride(conj Order(conj Selected eq_refl)))))).
Qed.
End Qbpw.
Module Qbpx.
Import QaT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Q3w QayP QayR Qfy QiD Qau Qa8 QaL Qab QG QN QT Qaf QJ.
Open Scope N_scope.
Import QaK QalG QIz QaL Qxc QboK QboU QaQ Qaxz Qbpw.
Definition reusable_item_returns_indexed_address {F}:=@Qbpw.reusable_item_returns_indexed_address F.
Theorem Yh2v {F}(initial s scan:state 64 F)bs tx msg fence first owns:code initial=Yi ->reached QG.entry_call initial YbB s ->reached YbB s YgE scan ->Y7 s bs tx msg fence first owns ->Ykb s scan tx ->exists addr,eval scan(RField 1(Var Local(strlit "s2")))=Some(ValWord addr) /\YnK scan tx addr.
Proof.
intros Code Root At(hp&os&fs&ws&H&Al&Lim&Block&Tx&Bound&Top&Fit&Bs&Ts&Bl&Tr&Wa&G&_) (D&B&Snapshot).
destruct(YET _ _ _ 3%nat(Build_record_table 32 20 24 8)Tr eq_refl)as(src&J& (Slot&_)).
assert(Member:List.In src((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact J).
change(Yao s tx 32(Yq src))in Slot.
pose proof(Ygzg s scan tx hp src Snapshot D B(proj1(proj1 G src Member))(proj2 Slot))as R.
pose proof(YJ _ _ Code _ _ Root)as C.
destruct(YeMs YbB initial s scan storage_outer_scan_scope Code Root At)as(y&en&done_&a&ptr&Y& (ls&rt&Call& ->) &Row&Address&Ptr&Frame).
pose proof(YeMw s y tx(Yq src)C Ts Slot Y)as Tab.
destruct(YeN1 y(strlit "outer")(strlit "i")ls rt(Yq src) (YJ _ _ C _ _ Y)Tab Call)as(i&Arg&Ord).
assert(View:Ybi(set_locals ls(dec_clock y))hp src).
{ apply(YdgJ scan _ hp src R);[exact(f_equal(@memaddrs 64 F)(eq_sym Frame))|exact(f_equal(@be 64 F)(eq_sym Frame))|exact(f_equal(@memory 64 F)(eq_sym Frame))]. }
destruct(reusable_item_returns_indexed_address _ _ hp src i a ptr View Arg Ord Row)as(addr& -> &Indexed).
exists addr;split;[exact Address|exists(Yq src);split;[exact(eq_trans(proj1 Snapshot)(proj2 Slot))|]].
change(YiE(Yj scan)(Yq src)addr);rewrite Frame;exact Indexed.
Qed.
End Qbpx.
Module QvH.
Import Qor QcN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Q3w QayP QayR Qfy QiD Qau Qa8 QaL QeM Qe2 Qab QU QG QN QT Qaf QJ.
Open Scope N_scope.
Import QayS Qb5a QaK QalG QaL Qbpx Qxc QAQ Qj1 Qfk Qxr QaQ.
Definition Yh5 {F}(s:state 64 F)tx hp outer sources:=FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\Yao s tx 32(Yq outer) /\ YaS s hp outer/\YhN s(Yq outer)(n2w(Yau outer)*n2w 8)%w(Ygu sources).
Lemma Yh2w {F}(s:state 64 F)tx hp log kbuf outer sources:YnB s tx hp log kbuf outer sources ->Yh5 s tx hp outer sources.
Proof.
intros(Ts&Slot&_&_&_&_&_&_& (R&_) &T).
exact(conj Ts(conj Slot(conj R T))).
Qed.
Lemma YMg {F}(s t:state 64 F)tx hp outer sources:Yh5 s tx hp outer sources ->Ykb s t tx ->FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) ->Yh5 t tx hp outer sources.
Proof.
intros(_&Slot&R&Terminal)(Dom&Byte&Outer)Ts.
pose proof(proj2 Outer hp outer(proj1 R)(proj2 Slot))as Words.
split;[exact Ts|split].
- destruct Slot as(D&Field);split;[rewrite Dom;exact D|exact(eq_trans(proj1 Outer)Field)].
- exact(conj(YeU s t hp outer R Dom Byte Words)(YYJ s t hp outer _ _ R Dom Words Terminal)).
Qed.
Theorem Yh2x {F}(initial s scan:state 64 F)bs tx msg fence first owns hp outer sources inner:code initial=Yi ->reached QG.entry_call initial YbB s ->reached YbB s YgE scan ->Y7 s bs tx msg fence first owns ->Yh5 s tx hp outer sources ->Ykb s scan tx ->Ya scan(strlit "inner")inner ->exists row,List.In row sources/\Yq row=inner/\Yau row=32.
Proof.
intros Code Root At Runtime Directory Snap Inner.
destruct(Yh2v initial s scan bs tx msg fence first owns Code Root At Runtime Snap)as(addr&Addr&_).
destruct Directory as(Ts&Slot&Row0&Terminal).
destruct Snap as(Dom&Endian&Kept).
pose proof(proj2 Kept hp outer(proj1 Row0)(proj2 Slot))as Words.
pose proof(YeU s scan hp outer Row0 Dom Endian Words)as Trunc.
pose proof(YYJ s scan hp outer _ _ Row0 Dom Words Terminal)as Values.
pose proof(YeHD scan hp outer sources Trunc Values)as Which.
pose proof(proj1 Trunc)as Ready.
pose proof(YJ _ _ Code _ _ Root)as C.
destruct(YeMs YbB initial s scan storage_outer_scan_scope Code Root At)as(y&en&done_&a&ptr&Y& (ls&rt&Call& ->) &Row&Address&Ptr&Frame).
rewrite Addr in Address;injection Address as<-;unfold Ya in Inner;rewrite Inner in Ptr;injection Ptr as<-.
pose proof(YeMw s y tx(Yq outer)C Ts Slot Y)as Tab.
destruct(YeN1 y(strlit "outer")(strlit "i")ls rt(Yq outer) (YJ _ _ C _ _ Y)Tab Call)as(i&Arg&Ord).
assert(View:Ybi(set_locals ls(dec_clock y))hp outer).
{ apply(YdgJ scan _ hp outer Ready);[exact(f_equal(@memaddrs 64 F)(eq_sym Frame))|exact(f_equal(@be 64 F)(eq_sym Frame))|exact(f_equal(@memory 64 F)(eq_sym Frame))]. }
destruct(Yetl _ _ hp outer i addr inner View Arg Ord Row)as(count&leaf&Count&Ix&Selected&Key&Value&_).
assert(Entry:exists count i leaf,Yao scan(Yq outer)24 count/\w2n i<w2n count/\memory scan(YfR(array_order(table_arrays_at outer))i)=Word leaf/\memory scan(Yb1(array_nodes(table_arrays_at outer))leaf(n2w 8))=Word inner).
{ change(YeN2(Yj scan)outer inner);rewrite Frame;exists count,i,leaf;auto. }
destruct Entry as(cnt&ord&j&Rd&Lt&Order&V).
destruct(Which ord cnt j inner Rd Lt Order V)as(row&Member&Place&Width).
exists row;exact(conj Member(conj Place Width)).
Qed.
End QvH.
Module Qbpy.
Import Qbd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcB FrameIterationWork Qao Qbs Qab.
Import QJ.
Open Scope N_scope.
Import RegisteredStackPhrase.
Import Ast.
Import QN QT.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qas Qzt Qex.
Import ProtectedGlobal.
Import Qb5W QAJ Qb5T Qbq Qa4 QaR QaH FrameIterationWork.
Import panLang.
Import QT QN QfG QaH QJ Qa4 QaR Qab.
Import Qao FrameIterationWork Qbd.
Import Qa3.
Import finite_map alist.
Import extra.
Import QN QT QJ.
Import asm.
Import QPa QPO Qoz Qtb Q8v QbL Qcu.
Import FrameIterationWork Qex Qa4.
Import Qab Qkt Qb5i Qb5j Qb5h.
Import Base.
Import panSem.
Import QAJ QaP Qas Qfy Qau Qa8 Qab QN QT QJ.
Import panProps.
Import QaT.
Import list.
Import pan_commonProps.
Import lemmas.
Import alignment.
Import Qau QaP QdB Qav4 Qeg QaT Qfy.
Import Qawh SiteTracker.
Import Qb7l Q0d Qa8 Qas Qbb QT Qao QN Qa6 QuX Qbd QbZ Qab.
Import FrameIterationWork QfR QaR.
Import Qa4.
Import ProtectedGlobal QvO QJ.
Import Qb5l.
Section DriverReturnLive.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YsU x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
    End DriverReturnLive.
End Qbpy.
Module Qbpz.
Import Qbd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcB FrameIterationWork Qao Qbs QaC Qab.
Import QJ QaK.
Open Scope N_scope.
Import RegisteredStackPhrase.
Import Ast.
Import QN QT.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qas Qex.
Import ProtectedGlobal.
Import Qb5W Qb5T Qbq Qa4 QaR QaH FrameIterationWork.
Import panLang.
Import QT QN QfG QaH QJ Qa4 QaR Qab QaC.
Import Qao FrameIterationWork Qbd.
Import Qa3.
Import finite_map alist.
Import extra.
Import QN QT QJ.
Import asm.
Import QPa QPO Qoz Qtb Q8v QbL Qcu.
Import FrameIterationWork Qex Qa4.
Import Qab Qkt Qb5i Qb5j Qb5h.
Import Base.
Import panSem.
Import QDO QeG QaP Qas QaC Qcy Qu3 Qb9F Qb5O Qfy Qau Qa8 Qab QN QT QJ QaK QAQ Qxr.
Import panProps.
Import QaT.
Import list.
Import pan_commonProps.
Import QeG.
Import lemmas.
Import alignment.
Import Qau QaP QdB Qav4 Qeg QaT QaK Qcy Qfy QaC.
Import Qawh SiteTracker.
Import Qb7l Q0d Qa8 Qas Qbb QT Qao QN Qa6 QuX Qbd QbZ Qab.
Import FrameIterationWork QfR QaR.
Import Qa4.
Import ProtectedGlobal QvO QJ.
Import Qb5l Qb5O Qko QkC.
Import alist.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import QT QN Qbd QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs ProtectedGlobal.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhS QaK QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import words alignment.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Import QbL Qkm QeL Qo3.
Import Qv8 Qo7 QDD Qao Qow QL7 Qbb QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import QAQ QaC Qcy.
Import Qit QSM QaP Qxr QDO Qu3 QeG QjN QCF QRz Qbs Qa8 Qau QaK QT QN Qhl Qab QaT QJ Qeg.
Import SiteTracker.
Import Permutation.
Import Qit QaP.
Import Qxr Qbpy Qb5O.
  Theorem Yh2y {F}(s:state 64 F)bs pl rows count bo arr tx floor log kbuf address builder msg fence first rn prior L heap old0 fresh0 warm0:Yet0 s bs pl rows count bo arr tx floor log kbuf address builder msg fence first rn prior L heap old0 fresh0 warm0 ->exists hp outer sources,YnB s tx hp log kbuf outer sources/\ (forall ptr,Ygu sources ptr<->Ygu prior ptr) /\ (forall row,List.In row sources ->Yau row=32 ->List.In row L) /\ (forall row,List.In row sources ->w2n tx+72<=w2n(Yq row)) /\ (forall r q,List.In r sources ->List.In q sources ->Yq r<>Yq q ->Yav(YV r)q) /\ forall h old fresh warm,Yg0 s bs pl rows count bo arr tx log builder msg fence first h old fresh warm ->forall row,List.In row sources ->Yau row=32 ->Ybi s h row/\ Yav(YHp(YS bs pl rows count bo arr tx log builder fence first)((old++fresh)++warm))row/\ forall b len,YV row b len ->w2n bs+80<=w2n b.
Proof.
intros(_&_& (hp&outer&sources&Reg&_&_&Dir&_&_&Hist) &_&Lay0&_&Ext&Cv).
exists hp,outer,sources;split;[exact Dir|split;[exact Reg|split;[|split;[intros row I;exact(proj1(Hist row I))|split;[pose proof Dir as(_&_&_&_&_&_&_&_& (_&_&_&Pw) &_);exact Pw|]]]]].
- intros row I Width;destruct(Cv _(proj1(Reg _)(ex_intro _ row(conj I(conj eq_refl Width)))))as(q&J&Addr).
pose proof Dir as(_&_&_&_&_&_&_&_& (_&_&Rows&_) &_).
destruct(YD0 s bs pl rows count bo arr tx log builder msg fence first L q Ext J heap old0 fresh0 warm0 Lay0)as(Rq&_).
assert(q=row)by exact(Ya9 s heap hp q row Rq(proj1(proj1(Rows row I)))Addr);now subst q.
- intros h old fresh warm Lay row I Width.
destruct Dir as(_&_&_&_&_&_&_&_& (_&_&Rows&_) &_).
assert(Registered:Ygu prior(Yq row)).
{ apply(proj1(Reg _));exists row;auto. }
destruct(Cv _ Registered)as(q&J&Addr).
destruct(YD0 s bs pl rows count bo arr tx log builder msg fence first L q Ext J h old fresh warm Lay)as(Rq&Aq).
pose proof(proj1(proj1(Rows row I)))as R.
assert(q=row)by exact(Ya9 s h hp q row Rq R Addr);subst q.
split;[exact Rq|split;[exact Aq|]].
intros b len Seg;exact(Yf2X s bs pl rows count bo arr tx log builder msg fence first h old fresh warm L row b len Lay Ext(in_or_app _ _ _(or_introl J))Seg).
Qed.
Section FlooredReturnLive.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
  End FlooredReturnLive.
End Qbpz.
Module Qbq0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QZ QeG Qnp Qu3 Qab QlP Qbpz Qvx QvH QtF Qxc Qb5O Qas QlE Qae QJ Qag QQ QaC Qau Qbpy.
Open Scope N_scope.
  Section FlooredReturnLive.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Variable Good:table_instance ->Prop.
Definition Yh2z(live:state 64 F)(lo:N):=exists L,YbL live bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L/\ forall r,List.In r L ->Good r.
Theorem Yh30(t live:state 64 F)(lo:N):Yh2z live lo ->memory t=memory live ->memaddrs t=memaddrs live ->be t=be live ->FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) ->exists hp0 outer sources hp old fresh warm,Yn live hp0/\Yh5 t tx hp0 outer sources/\YhG t hp0 sources(Yde sources) /\ (forall row,List.In row sources ->Yau row=32 ->Good row) /\ (forall row,List.In row sources ->w2n tx+72<=w2n(Yq row)) /\ (forall r q,List.In r sources ->List.In q sources ->Yq r<>Yq q ->Yav(YV r)q) /\ Yg0 live bs pl rows n bo arr tx log builder msg fence first hp old fresh warm/\ forall row,List.In row sources ->Yau row=32 ->lo<=w2n(Yq row) /\ Yav(YHp(YS bs pl rows n bo arr tx log builder fence first)((old++fresh)++warm))row/\ forall b len,YV row b len ->w2n bs+80<=w2n b.
Proof.
intros(L& (prior& (rn&Nk&Cap&D&Tg& (hp&old&fresh&warm&Lay0) &O&E&Cv) &Fl) &All)Mem Dom Byte Ts.
assert(W:Yet0 live bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L hp old fresh warm)by exact(conj Nk(conj Cap(conj D(conj Tg(conj Lay0(conj O(conj E Cv))))))).
pose proof W as W2.
destruct(Yh2y live bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L hp old fresh warm W)as(hp0&outer&sources&Dir&Reg&Included&Floor&Pair&Sep).
destruct W2 as(_&_&_&_&Lay&_).
exists hp0,outer,sources,hp,old,fresh,warm.
assert(Kept:forall X:word 64->N->Prop,Ycd X live t)by(intros X b len a _ _;rewrite Mem;reflexivity).
assert(Snap:Ykb live t tx).
{ split;[exact Dom|split;[exact Byte|split]].
- unfold Yl;rewrite Mem;reflexivity.
- intros hq src _ _;exact(Kept _). }
split;[pose proof Dir as(_&_&_&_&HpL&_);exact HpL|].
split;[exact(YMg live t tx hp0 outer sources(Yh2w _ _ _ _ _ _ _ Dir)Snap Ts)|].
split;[exact(YgHb live t hp0 sources _(YgHZ live tx hp0 log kbuf outer sources _ Dir(fun row I B b len S=>ex_intro _ row(conj I(conj B S))))Dom Byte(Kept _))|].
split;[intros r I B;exact(All r(Included r I B))|].
split;[exact Floor|split;[exact Pair|split;[exact Lay|]]].
intros row I B;destruct(Sep hp old fresh warm Lay row I B)as(_&A&Lo);split;[|exact(conj A Lo)].
apply Fl;apply(proj1(Reg _));exists row;auto.
Qed.
Lemma Yh31(t:state 64 F) (lo:BinNums.N): (Yh2z t lo \/exists ep fin,mapped ep/\Yh2z ep lo/\evaluate(YoT,ep)=(None,fin) /\Yj t=Yj fin) ->exists live:state 64 F,Yh2z live lo/\memory t=memory live/\memaddrs t=memaddrs live/\be t=be live/\ FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals live)(strlit "heap_ptr").
Proof.
intros[Pt|(ep&fin&Me&Pe&RunR&E)];[exists t;split;[exact Pt|split;[reflexivity|split;[reflexivity|split;reflexivity]]]|exists ep;split;[exact Pe|]].
destruct(evaluate_invariants _ _ _ _ RunR)as(Dom&_&Byte&_).
assert(KK:keeps_key(strlit "heap_ptr")(fun _=>false)YoT=true)by reflexivity.
assert(Hk:FLOOKUP(globals fin)(strlit "heap_ptr")=FLOOKUP(globals ep)(strlit "heap_ptr")).
{ refine(Yap(strlit "heap_ptr")(fun _=>false)_(YoT,ep)(proj1 Me)KK _ _ RunR).
apply forallb_forall;intros item _;reflexivity. }
split;[exact(eq_trans(f_equal(@memory 64 F)E)(YN0 _ _ RunR))|split;[|split]].
- refine(eq_trans(f_equal(@memaddrs 64 F)E)_);first[exact Dom|exact(eq_sym Dom)].
- refine(eq_trans(f_equal(@be 64 F)E)_);first[exact Byte|exact(eq_sym Byte)].
- exact(eq_trans(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))(f_equal(@globals 64 F)E))Hk).
Qed.
End FlooredReturnLive.
End Qbq0.
Module Qbq1.
Import Q2I.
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
Import QN QQ QzT Qas QT Qcu Qds.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QbRb Qui QnK QaE Qab QJ QAx QcF FrameIterationWork.
Import QbRq QDp QbWT QbbN QbbY QbRv QaP Qbpp Qbpu Qbpo Qzh Qfg QcD Qat Qbq QaH Qcm Qac QaR Qa4.
Import Qbq0 Qau QY2 Qag Qnp Qds QlE Qjo.
Definition cache_safe_row {F}(last:state 64 F)row:=forall ws item,Yaz last ws item ->Yav(YV row)item.
Lemma Yh32 {F}(s t last:state 64 F)ws item kb bs pl rows n bo arr tx log buf msg fence first:mapped s ->evaluate(YoT,s)=(None,t) ->Yj last=Yj t ->YbS s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Yaz last ws item.
Proof.
intros M Run E Prefix.
pose proof(eq_trans(f_equal(@memory 64 F)E)(YN0 s t Run))as Mem.
change(memory last=memory s)in Mem.
assert(Key:forall k,List.In k YmU \/k=strlit "ws" ->FLOOKUP(globals last)k=FLOOKUP(globals s)k).
{ intros k I;rewrite(f_equal(@globals 64 F)E:globals last=globals t).
refine(Yap k(fun _=>false)_(YoT,s)(proj1 M)_ _ _ Run).
- apply forallb_forall;intros row _;reflexivity.
- change(keeps_key k(fun _=>false)YoT=true).
destruct I as[[<-|[<-|[<-|[]]]]| ->];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(proj1(Yy1 ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s last(fun k I=>Key k(or_introl I))(Key _(or_intror eq_refl))_ _ _ Prefix)).
- exact(eq_trans(f_equal(@memaddrs 64 F)E)D).
- exact(eq_trans(f_equal(@be 64 F)E)B).
- intros a _;now rewrite Mem.
Qed.
Section Exit.
Context {F:Type}(start head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Layout:= (fun x kb=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb).
Theorem Yh33 endrun tailfin ret lower:mapped head ->evaluate(driver,head)=(Some(panSem.Return ret),endrun) ->Yj tailfin=Yj endrun ->lower<=clock endrun ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->lower<clock x ->G x/\YhL bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x/\exists kb,Layout x kb) -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->lower<clock x ->forall ws item,Yaz x ws item ->forall b len,YdL msg item b len ->YU b len packet 96) ->Yh2b tailfin bs pl rows n bo arr tx log buf msg fence first packet/\ exists ep fin,mapped ep/\ Yh2z bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(cache_safe_row tailfin)ep(w2n packet+96) /\ evaluate(YoT,ep)=(None,fin) /\Yj tailfin=Yj fin.
Proof.
intros Mh Run Exit Time Fit Before After Low Addr Ready Away.
destruct(Yh2t head endrun ret(proj1 Mh)Run)as(x&mid&ep&fin&Pr&On&Lt&Frame&Epi&Root&End).
destruct(Ready x Pr On ltac:(lia))as(Gx&Live&kb&Cx).
pose proof(path_mapped _ _ _ _ Mh(Ycl head x Pr))as Mx.
assert(M:mapped mid)by(change(mapped(Yj mid));rewrite Frame;exact Mx).
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Frame Gx)as Gm.
assert(Lm:YhL bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)mid).
{ eapply YyZ;[exact Frame|exact Live]. }
pose proof(YjO start x mid bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After Frame Cx)as Cm.
destruct(Yf1X head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address mid ep M Gm Lm Fit Before After Low Addr Epi)as((Ge&Pres) &High&Replay&Words&Pass).
destruct(YgVz start mid ep bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb M Low Before After Addr Epi High Pass Pres Cm)as(Ce&ws&item&Old&New&Loc).
pose proof(YI _ _ _ _ Epi M)as Me.
split.
2:{ exists ep,fin;split;[exact Me|split;[|exact(conj Root(eq_trans Exit End))]].
destruct Ce as(w&q&L&_&_&_&_&Prefix&Gap&Rows).
exists L;split;[exact Rows|].
intros r I w' q' Fresh.
pose proof(Yh32 ep fin tailfin w q kb bs pl rows n bo arr tx log buf msg fence first Me Root(eq_trans Exit End)Prefix)as Here.
destruct(live_cache_unique tailfin w q w' q' Here Fresh)as(-> & ->).
intros p l c m S T;apply(Gap p l c m);[|exact T].
do 7 right;exists r;exact(conj I S). }
apply(Yh2e ep fin tailfin bs pl rows n bo arr tx log buf msg fence first packet(YI _ _ _ _ Epi M)Root(eq_trans Exit End)).
destruct Ce as(w&q&_&_&PW&Placed&Location&Prefix&_).
destruct(live_cache_unique ep ws item w q New(proj1 Prefix))as(-> & ->).
exists ws,item,kb;refine(conj PW(conj Prefix(conj Placed(conj Loc _)))).
apply(Away x Pr On ltac:(lia)ws item).
change(Yaz(Yj x)ws item);rewrite<-Frame;exact Old.
Qed.
End Exit.
End Qbq1.
Module Qbq2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QavJ QnS Qaau Qat Qdl QaC Qas QKn ProtectedGlobal Qa2 Qae QU Qaa QQ QN QT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QavM Qb4y Qb55 Qb56 Qb57 Qb5v.
  Theorem Yh34 {F}(s t:state 64 F)packet rv bs pl rows n bo arr tx log buf cell directory floor msg fence first owns protected bytes: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->owns protected bytes ->w2n protected<=w2n packet ->w2n packet+96<=w2n protected+bytes ->mapped s ->Ya s(strlit "out")packet ->w2n msg+176<=w2n packet ->YaW s bs tx msg fence first owns ->YoW s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(Yk1,s)=(Some(panSem.Return rv),t) ->YaW t bs tx msg fence first owns/\ YoW t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover Owned Low End M Out AfterMsg Tables Catalog Run.
pose proof Tables as(hp&os&fs&ws&Ptr&Align&High&BsEnd&TxEnd&Fence&_&FirstEnd&_&_&_&_&_&_&_&Bounds).
assert(Keys:forall k,List.In k YrY ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof result_catalog_keys as Check;rewrite forallb_forall in Check.
exact(YbN k _(YbK k 5)Yk1(Check k K)s t _(proj1 M)Run). }
assert(Top:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
pose proof(proj2(proj2(Bounds protected bytes Owned)))as Region.
assert(Keep:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+96<=w2n a) ->memory t a=memory s a).
{ intros a Bound Apart;refine(YeDg s t packet a rv(proj1 M)Out _ Run).
intros i I E;subst a;rewrite Yo in*by(pose proof(w2n_lt hp);lia);lia. }
split.
- refine(Yd3u s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover hp hp packet 96 protected bytes Tables Ptr Top Align(conj(N.le_refl _)High)_ _ Domain Byte Owned Low End _ _ _ _).
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+unfold YU;right;lia.
+unfold YU;right;lia.
+unfold YU;right;lia.
+intros a _;exact(Keep a).
- refine(YeuL s t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns packet protected 96 bytes Cover M Tables Catalog Ptr Top Domain Byte _ _ _ Owned ltac:(lia)Low End Keep).
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+exact(YbN(Qb2.Yag true)_(YbK _ 5)Yk1 ltac:(vm_compute;reflexivity)s t _(proj1 M)Run).
Qed.
End Qbq2.
Module Qbq3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qdl Qacc Qb2 Qcq Qas QaL QEU QaC Qbs Qmm QfG Qnh QhA Qlh Qfv QaH QDm QET QxQ Qbm QwB QhN Qa2 Qdg Qca QaG Qaj QTX Qba Qae QZ QN QT QJ QQ Qac QY Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb4y Qb55 Qb56 Qb57 Qb5s Qb5u.
  Theorem Yh35 {F}(s t:state 64 F)child msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns:mapped s ->opened_child_layout s child ->Yl s child 112=Word msg ->Yhv s msg te ->Ygt s msg bs ->Ydu s child msg -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaW s bs tx msg fence first owns ->YoW s bs pl rows n bo arr tx log buf cell directory floor ceiling ->evaluate(YaA,s)=(Some(panSem.Return(ValWord child)),t) ->YC1 false s s t(ValWord child) \/exists raised dispatch ended val finish, (reached YaA s YaM dispatch/\ evaluate(YaM,dispatch)=(YdN raised val,ended) /\Yj finish=Yj ended/\ YC1 raised s finish t(ValWord child) /\ FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) /\Yl dispatch child 112=Word msg/\ Ygt dispatch msg bs/\Ydu dispatch child msg/\ Ya3 dispatch bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YaW dispatch bs tx msg fence first owns/\ YoW dispatch bs pl rows n bo arr tx log buf cell directory floor ceiling/\ (Yao s msg 152 first ->Yao dispatch msg 152 first) /\ YF finish child/\ FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n") /\ (exists depth,reached YaA s preparation s/\ reached preparation s Ya1 depth/\Yx depth=Yx s/\ reached Ya1 depth YaM dispatch/\Yj dispatch=Yj depth)) /\ (raised=true ->evaluate(preparation,s)=(Some(panSem.Return(ValWord child)),t)).
Proof.
intros M(Rec&Ev&_)Link(Size&Gap&Env&Zero)Inputs Handle Cover Warm C Run.
destruct(Yd83 s t(ValWord child)(proj1 M)Run)as[Skip|(raised&depth&finish&rv&Prep&Visit&Eq&PrepRun&Exit&Outcome)];[now left|right].
pose proof(reached_trans _ _ _ _ _ _ Prep Visit)as Depth.
pose proof(path_mapped _ _ _ _ M Depth)as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem.
pose proof(f_equal snd Eq:globals depth=globals s)as Globals.
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycn depth child 112 Md Rec);[lia|reflexivity]).
assert(Ed:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(now rewrite Globals).
assert(L:Yl depth child 112=Word msg)by(unfold Yl;now rewrite Mem).
assert(E:Yl depth msg 8=Word te)by(unfold Yl;now rewrite Mem).
assert(Z:Yl depth te 152=Word(n2w 0))by(unfold Yl;now rewrite Mem).
destruct(YRE raised depth finish child msg te rv(proj1 Md)Ed Dom L E Z PrepRun)as(dispatch&ended&val&At&Frame&Eval&End).
pose proof Warm as(hp&old&fresh&warm&Ptr&Align&Hi&_).
assert(Top:Yn depth hp)by(unfold Yn;now rewrite Globals).
pose proof(YbJ _ _ _ _ Depth)as Domain.
pose proof(QTX.reached_byte_order _ _ _ _ Depth)as Byte.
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
pose proof(YeuG s depth hp hp bs pl rows n bo arr tx log buf cell directory floor msg fence first ceiling owns Cover M Warm C Fr(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Globals) (f_equal(fun g=>FLOOKUP g(Yag false))Globals) (f_equal(fun g=>FLOOKUP g(Yag true))Globals))as Kept.
destruct(@YeuI F bs pl rows n bo arr tx log buf cell directory msg fence first floor owns ceiling depth dispatch Frame Kept)as(WarmE&Bound).
pose proof(Yph dispatch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover WarmE)as Active.
assert(Ready:Ygt dispatch msg bs).
{ change(Ygt(Yj dispatch)msg bs);rewrite Frame;change(Ygt depth msg bs).
unfold Ygt,Yl in*;now rewrite Mem. }
assert(WarmHandle:Ydu dispatch child msg).
{ change(Ydu(Yj dispatch)child msg);rewrite Frame;change(Ydu depth child msg).
unfold Ydu,Yl in*;now rewrite Globals,Mem. }
assert(De:FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child))by(change(FLOOKUP(globals(Yj dispatch))(strlit "ev")=Some(ValWord child));rewrite Frame;assumption).
assert(Dl:Yl dispatch child 112=Word msg)by(change(Yl(Yj dispatch)child 112=Word msg);now rewrite Frame).
assert(FirstAtDispatch:Yao s msg 152 first ->Yao dispatch msg 152 first).
{ intros Slot;change(Yao(Yj dispatch)msg 152 first);rewrite Frame.
change(Yao depth msg 152 first).
destruct Slot as[D F'];split;[now rewrite Domain|unfold Yl in*;now rewrite Mem]. }
assert(ChildFinish:YF finish child).
{ unfold YF.
rewrite(YbN _ _(@YnJ F _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)PrepRun);exact Ed. }
assert(DepthSlots:Yd9 child).
{ apply Ylw;rewrite<-(proj2 Md);apply(Ycn depth child _ Md Rec);[lia|reflexivity|lia|reflexivity]. }
assert(Journal:FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n")).
{ rewrite<-Globals;apply(Yd85 depth finish child msg te _ Md Ed Rec DepthSlots L Size E Z PrepRun).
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
End Qbq3.
Module Qbq4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QavR QqP Qas Qb2 QLQ QjY QaX QN QT QJ Qab Qt8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import QavS Qb55 Qb56 Qb57.
  Example system_constructor_catalog_globals_keys5:forallb(fun k=>tail_key_check k 6 YHt Yl5) [strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true]=true.
Proof. vm_compute;reflexivity. Qed.
End Qbq4.
Module Qbq5.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QY Qgy QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qhf Qan QbY Qb8 Qfz QcJ QdW QdG Qab Qay QfU Qau Qcg Qfw QbG.
Import alignment.
Import QhY QoN QdB Qeu QeN Qay Qan.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QcJ Qfz QG QdW Qb8 QdG Qai1 Qcg QJ QN QT Qab QY Qai Qan Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb5B Qb59 Qb4s.
  Theorem Yh36 input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->exists b first bo arr pl rows n bs,reached QG.entry_call start YaO b/\ reached YaO b(Yh guestFn_process_unchecked_system_transaction)first/\ Yj first=Yj b/\(first=sys \/Y3b Yk7 b Yon first sys) /\ YFx first bo arr(n2w 0) /\withdrawal_inputs b pl rows n bs/\ YIA first bs pl rows n bo arr/\ Yesb first bs arr/\builder_indices_apart first/\ exists hp directory parts buf,Yesd first hp parts(fun _=>False)(fun _ _ _ _=>False) /\ YcW first hp directory parts(fun _=>False)(fun _ _ _ _=>False) /\ Yw3 directory(fun _=>False)(fun _ _ _ _=>False)(w2n arr+128) /\ w2n arr+128<=w2n hp/\ FLOOKUP(globals first)(strlit "bal_key_buf")=Some(ValWord buf) /\ Y5h first hp bs parts(fun _=>False)(fun _ _ _ _=>False) /\ YcL parts(fun _=>False)(fun _ _ _ _=>False)bs 80/\ YcL parts(fun _=>False)(fun _ _ _ _=>False)buf 64/\ YcL parts(fun _=>False)(fun _ _ _ _=>False)(YD bs)52/\ forall cell,w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->YcL parts(fun _=>False)(fun _ _ _ _=>False)cell 8.
Proof.
intros D start Sys Cut U P.
destruct(Ycxi input ctxt s0 k sys lower D Sys Cut U P)as(b&first&hdr&bo&arr&pl&rows&n&bs&Visit&At&Frame&Which&J&W&KeyEnd&Low&Group&Builder).
pose proof(Ym4 input ctxt s0 k first _ first D(reached_trans _ _ _ _ _ _ Visit At)(reached_root _ _))as Key.
pose proof(Ycxr b first hdr bs pl rows n bo arr Frame W Group KeyEnd Low Key J Builder)as Prepared.
pose proof W as(_&_&_&_&Rlow&Rhi&_);pose proof(proj1(proj2 Group))as Gap.
pose proof J as(hp&key&log&owner&tab&_&_&_&_&_&_&_&After&_).
pose proof(Ye4d first bs pl rows n bo arr ltac:(lia)ltac:(lia)Builder Prepared)as Indexed.
destruct(Yesf first bs pl rows n bo arr ltac:(lia)Gap ltac:(lia)Prepared)as(front&directory&last&buf&Catalog).
exists b,first,bo,arr,pl,rows,n,bs;split;[exact Visit|split;[exact At|split;[exact Frame|split;[exact Which|split;[exact J|split;[exact W|split;[exact Indexed|]]]]]]].
split;[exact(proj1(Yesc first bs pl rows n bo arr ltac:(lia)ltac:(lia)Prepared))|].
split;[exact(proj2(Yesc first bs pl rows n bo arr ltac:(lia)ltac:(lia)Prepared))|].
exists front,directory,(Q4L.Y7M directory last front),buf;exact Catalog.
Qed.
End Qbq5.
Module Qbq6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qcq Qau Qas Qkv Qay QhV QbC QcP QbG Qa0 QaT Qcw Qat QeF Qab QZ QU QN QT QJ QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qb4y Qb4z Qb55 Qb56 Qb57.
  Theorem Yh37 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:let builder:=BuilderKeyBuffer buf in let addr:=YD bs in mapped s ->Ya3 s bs pl rows n bo arr tx log builder ->YoW s bs pl rows n bo arr tx log buf cell directory floor ceiling ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n addr+64<=w2n tx ->Ya s(strlit "k")addr ->evaluate(Yec 40 "k",s)=(None,t) ->Ya3 t bs pl rows n bo arr tx log builder/\ YoW t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros builder addr M Group Catalog Cell Buf Key Addr Run.
pose proof Group as(hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&_).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybq s tx tx_rows fresh row Tr Member)as(pre&item&post&Cut& (Slot&_)).
destruct(Yl4 s t 40 "k" tx(Yq item)addr(proj1 M)Ts Slot Addr Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:Ya3 en bs pl rows n bo arr tx log builder)by(change(Ya3(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
assert(Se:Yl en tx(record_offset row)=Word(Yq item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Fit:w2n addr+record_key_size row<=dimword 64).
{ change(w2n addr+52<=dimword 64);pose proof(w2n_lt tx);lia. }
set(owns:=YdF(YbC bs pl rows n log bo arr builder tx)tx).
assert(Query:forall a,YcM addr(record_key_size row)a ->exists b len,owns b len/\YC b len a).
{ intros a(j&J& ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold YC;rewrite(YoB addr 52 j ltac:(pose proof(w2n_lt tx);lia)J).
assert(Al:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in Al;change(w2n addr mod 8=0)in Al.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
pose proof(YesJ s en bs pl rows n bo arr tx log buf cell directory floor ceiling Entry Catalog)as Before.
pose proof(proj1(Ycyu en fin bs pl rows n bo arr tx log builder false row _ addr(n2w 1)rv Ge Member Se Me T K V Fit Query Body))as Updated.
destruct(YesK en fin bs pl rows n bo arr tx log buf cell directory floor false row(Yq item)addr(n2w 1)rv(fun _ _=>False)ceiling Ge Before Cell Buf ltac:(change(w2n addr+52<=w2n tx);lia)Member Se Me T K V Fit ltac:(intros h os fs Bo Tx All a Q;destruct(Query a Q)as(b&len&R&W);exists b,len;exact(conj(or_introl R)W))ltac:(intros;contradiction)ltac:(intros h os fs H Bo Tx All r I b l c k FalsePiece;contradiction)Body)as(Final&_).
split.
- change(Ya3(Yj t)bs pl rows n bo arr tx log builder);now rewrite Exit.
- exact(YesJ fin t bs pl rows n bo arr tx log buf cell directory floor ceiling Exit Final).
Qed.
End Qbq6.
Module Qbq7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QfN QUE Qd7 Qdl QaC Qas Qb2 Qbs Qao QbK QQ QN QT QJ ProtectedGlobal Qa2 Qhy.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb4y Qb5w.
Definition Yh38:= [strlit "bs";strlit "ts";strlit "heap_ptr";strlit "bal_accounts";Yag false;Yag true].
Example handler_catalog_keys_pair:forallb(fun k=>call_global_check k(preserves_key k 5)Yns)Yh38=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yh39 {F}(s t:state 64 F)child rec ret bs pl rows n bo arr tx log buf cell directory floor msg fence first owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ykt s child ->YaW s bs tx msg fence first owns ->YoW s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->YaW t bs tx msg fence first owns/\ YoW t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M Empty Ev Cur Fr Floor Gap Q Group Catalog Run.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_).
destruct(YeDj s t child rec ret hp Yh38 handler_catalog_keys_pair ltac:(intros k I;cbn[Yd8j Yh38 List.In List.map]in*;tauto)M Empty Ev Cur Fr Floor Gap Q Ptr Align High Run)as(Frame&Keys).
apply(YeuM s t hp hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns Cover M Group Catalog Frame);apply Keys;cbn;tauto.
Qed.
End Qbq7.
Module Qbq8.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QawI Qcd QaM QaD Qdl Qb2 QaC Qas Qbs Qfv QaH Qah Qac QN QT QJ QQ QG Qab Qai.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qb4y Qb5w.
Theorem Yh3A input ctxt s0 k lower s u bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->reached QG.entry_call start prepared s ->lower<=clock s ->caller_path(YkZ "frame_start")Yce u prepared s -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaW s bs tx msg fence first owns ->YoW s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->globals u=globals s/\ YaW u bs tx msg fence first owns/\ YoW u bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros D start U P Site Time Path Cover Group Catalog.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_).
destruct(YeFW input ctxt s0 k lower s u hp D U P Site Time Path Ptr Align High)as(Gl&Frame).
split;[exact Gl|].
exact(YeuM s u hp hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns Cover Ms Group Catalog Frame(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Gl) (f_equal(fun g=>FLOOKUP g(Yag false))Gl) (f_equal(fun g=>FLOOKUP g(Yag true))Gl)).
Qed.
End Qbq8.
Module Qbq9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qas Qb2 QadX Qao Qa2 ProtectedGlobal QT QJ Qab.
Open Scope N_scope.
Local Opaque evaluate.
Definition Yh3B:=[strlit "heap_ptr";strlit "bal_accounts";Yag false;Yag true].
Example cleanup_checks_catalog_pair:forallb(fun k=>call_global_check k(preserves_key k 4)YyE)Yh3B=true.
Proof. vm_compute;reflexivity. Qed.
End Qbq9.
Module QbqA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QacD QZs Qcq Qas Qao Qaa Qae QQ QJ.
Open Scope N_scope.
Local Opaque evaluate.
Import Qb4y Qb54 Qb55 Qb56 Qb57 Qb5t.
  Theorem Yh3C {F}(s t:state 64 F)child fee bs pl rows n bo arr tx log buf cell directory floor ceiling:mapped s ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Ya3 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YoW s bs pl rows n bo arr tx log buf cell directory floor ceiling ->evaluate(Yd6q fee,s)=(None,t) ->Ya3 t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YoW t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros M Fr Ev G C Run.
destruct(returning_delegation_fee s t child fee M Ev Run)as(_&Globals&Words).
pose proof G as(hp&old&fresh&Ptr&A&Limit&_).
assert(Top:Yn t hp)by(unfold Yn;now rewrite Globals).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
refine(YesW s t hp hp bs pl rows n bo arr tx log buf cell directory floor ceiling M G C Ptr Top A(conj(N.le_refl _)Limit)Domain Byte _ ltac:(intros;now rewrite Globals)).
intros a _ Bound;change(w2n hp<=scratchStart)in Limit.
apply Words;intro Eq;apply(f_equal w2n)in Eq;pose proof(proj1 Fr)as Below;pose proof(proj1(proj2 Fr))as FrameEnd;change scratchEnd with 2965299200 in FrameEnd;rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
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
Import Parameters.
Import Qb2 QacK QacM Qace QacC QhA Qca Qao Qaa Q2s ProtectedGlobal Qa2 QZ Qdl QaC Qas Qae Qab Qai QaP Qac QN QT QJ Qaf QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qavo Qb4y Qb55 Qb56 Qb57 Qb5t Qb5w.
  Local Definition catalog_keys:=[strlit "heap_ptr";strlit "bal_accounts";Yag false;Yag true].
Example delegated_catalog_globals:forallb(fun k=>call_global_check k(preserves_key k 0)Ype)catalog_keys=true.
Proof. vm_compute;reflexivity. Qed.
Example final_catalog_globals:forallb(fun k=>call_global_check k(preserves_key k 6)Yf1)catalog_keys=true.
Proof. vm_compute;reflexivity. Qed.
Section DispatchCatalog.
Context {F} (en:state 64 F) (child msg bs pl rows n bo arr tx log buf cell directory:word 64) (floor:N) (fence first:word 64).
Context(owns:word 64->N->Prop).
Hypothesis Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis M:mapped en.
Hypothesis Ev:FLOOKUP(globals en)(strlit "ev")=Some(ValWord child).
Hypothesis Cells:Yd9 child.
Hypothesis Fr:YH child.
Hypothesis Link:Yl en child 112=Word msg.
Local Lemma dispatch_catalog_message_frame(s t:state 64 F)p res depth:forallb(fun k=>call_global_check k(preserves_key k depth)p)catalog_keys=true ->reached YaM en p s ->YaW s bs tx msg fence first owns ->YoW s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(p,s)=(res,t) -> (forall a,w2n a<scratchStart ->(forall i,i<=168 ->a<>(msg+n2w i)%w) -> (forall i,i<=192 ->a<>(child+n2w i)%w) ->memory t a=memory s a) ->YoW t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Check At G Bound Run Keep.
pose proof G as(hp&old&fresh&warm&Ptr&A&Hi&_&_&_&MsgEnd&End&_).
assert(Names:forall k,List.In k catalog_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;rewrite forallb_forall in Check.
exact(YbN k _(YbK k depth)p(Check k In)s t _(YJ _ _(proj1 M)_ _ At)Run). }
assert(Top:Yn t hp)by(unfold Yn;rewrite Names by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
apply(YeuN s t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns Cover(path_mapped _ _ _ _ M At)G Bound Ptr Top Domain Byte(Names _(or_intror(or_introl eq_refl))) (Names _(or_intror(or_intror(or_introl eq_refl)))) (Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))).
intros a Old Outside;change(w2n hp<=scratchStart)in Hi.
apply Keep;[lia| |].
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia.
Qed.
Theorem Yh3D(s t:state 64 F):reached YaM en Ype s ->YaW s bs tx msg fence first owns ->YoW s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(Ype,s)=(None,t) ->YaW t bs tx msg fence first owns/\ YoW t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros At G Bound Run.
assert(Region:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split;[exact(Yd7N en s t child bs tx msg fence first owns M Ev Cells Fr Link At Region G Run)|].
refine(dispatch_catalog_message_frame s t _ _ 0 delegated_catalog_globals At G Bound Run _).
intros a Below Outside Above;refine(delegated_result_away en child msg a(memory s a)M Ev Cells Link _ Above s _ t At eq_refl Run Logic.I).
intros i[<-|[<-|[<-|[<-|[]]]]];apply Outside;lia.
Qed.
Theorem Yh3E(start s t:state 64 F)lower rv:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YaM en ->reached YaM en Yf1 s ->YaW s bs tx msg fence first owns ->YoW s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(Yf1,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YaW t bs tx msg fence first owns/\ YoW t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Mapped Base Un Saved AtDispatch At G Bound Run Time.
assert(Region:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split.
- exact(Yd7Q start en s t lower child bs tx msg fence first owns rv Mapped Base Un Saved AtDispatch Ev Cells Fr Link At Region G Run Time).
- refine(dispatch_catalog_message_frame s t _ _ 6 final_catalog_globals At G Bound Run _).
intros a Low Outside _.
exact(YT9 start en s t lower child msg rv a Mapped Base Un Saved AtDispatch Ev Cells Fr Link At Low(Outside 112 ltac:(lia)) (Outside 120 ltac:(lia))Run Time).
Qed.
End DispatchCatalog.
End QbqB.
Module QbqC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QauV QqP QtZ Qf5 Qel QdB QhV Qcq Qas Qay QbO Qa8 Qau Qat Qbb Qae Qun Qcb Qah QN QT QJ QQ QG Qac QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb4t Qb4u Qb4y Qb55 Qb56 Qb57 Qbq6 Qb5t QbqB.
  Lemma Yh3F {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:let builder:=BuilderKeyBuffer buf in let key:=YD bs in mapped s ->Ya3 s bs pl rows n bo arr tx log builder ->YoW s bs pl rows n bo arr tx log buf cell directory floor ceiling ->w2n bs+80<=w2n key ->w2n key+64<=w2n tx ->w2n key+64<=w2n arr+128 ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdV s t(w2n key)52 ->Ya3 t bs pl rows n bo arr tx log builder/\ YoW t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros builder key M Group(hp&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads)Low End Early Globals Domain Byte Around.
pose proof Group as(h&old&fresh&Ptr&_&_&_&TxFit&_).
unfold Yn in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
pose proof Regions as(_&_&_&_&Covered&Disjoint).
assert(DirKeep:forall b len,YeK s hp directory parts records zones b len ->forall a,YC b len a ->memory t a=memory s a).
{ intros b len D a(L&H).
pose proof(YCT s hp directory parts records zones key 52(proj2(proj2(proj2(proj2(proj2 Dir)))))Covered(proj1 Disjoint) (proj2 Disjoint)b len D)as Away.
apply Around;destruct Away;lia. }
split;[exact(Y7a s t bs pl rows n bo arr tx log builder Group Low End Globals Domain Byte Around)|].
exists hp,parts,records,zones;split.
- exact(Ye9q s t hp directory parts records zones key M Dir Globals Domain Byte Around Covered Disjoint).
- split;[exact(YeA0 s t hp bs pl rows n bo arr tx log builder parts records zones Snap Low End TxFit Domain Byte Around)|].
split;[exact(Yes6 s t bs pl rows n bo arr tx log builder buf parts records zones Low End Early Group Ix Globals Domain Byte Around)|].
split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
destruct Snap as(os&fs&Bs&Tx&Full&_).
destruct(proj1 Ix hp os fs(proj1 Dir)Bs Tx Full)as(item&Name&_&Order&Ready&_).
destruct(proj1(proj2 Ix)hp os fs(proj1 Dir)Bs Tx Full)as(sitem&SName&_&SOrder&SReady&_).
refine(YesD s t hp hp directory parts parts records zones ceiling item sitem Dir Reads DirKeep Name ltac:(now rewrite Globals)Ready _ SName ltac:(now rewrite Globals)SReady _).
{ pose proof Ready as(Base&Width&Wide&Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yf8 s t hp hp _ _ _(table_lanes item)_ Content(N.le_refl _)Width eq_refl Domain Byte).
intros b len a Seg(Lo&Hi);pose proof(Ydo s hp item b len Ready Seg)as(L&H).
apply Around;right;lia. }
{ pose proof SReady as(Base&Width&Wide&Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yf8 s t hp hp _ _ _(table_lanes sitem)_ Content(N.le_refl _)Width eq_refl Domain Byte).
intros b len a Seg(Lo&Hi);pose proof(Ydo s hp sitem b len SReady Seg)as(L&H).
apply Around;right;lia. }
Qed.
Theorem Yh3G input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell directory floor ceiling:w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_get_code)s ->Ya3 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YoW s bs pl rows n bo arr tx log buf cell directory floor ceiling ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return rv),t) ->Ya3 t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YoW t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Cell Buf Early End D start Out Site Group Catalog Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
destruct(Yo1 input ctxt s0 k out _ s D Out Site)as(owner&Bs&Sk).
pose proof Group as(h&old&fresh&Ptr&A&Max&BsEnd&TxEnd&B&_).
rewrite B in Bs;injection Bs as<-.
pose proof(Ywd input ctxt s0 k out _ s _ _ D Out Site B Sk)as KeyLow.
assert(Fit:w2n(YD bs)+52<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(YeBQ s t(YD bs)rv Ms Sk Fit Run)as[(Data&Domain&Byte)|(u&mid&At&Key&Globals&Domain&Byte&Around&Mark&Final&DomainFinal&ByteFinal)].
- exact(Yh3F s t bs pl rows n bo arr tx log buf cell directory floor ceiling Ms Group Catalog ltac:(lia)ltac:(lia)Early(f_equal snd Data)Domain Byte(fun a _=>f_equal(fun m=>m a)(f_equal fst Data))).
- destruct(Yh3F s u bs pl rows n bo arr tx log buf cell directory floor ceiling Ms Group Catalog ltac:(lia)ltac:(lia)Early Globals Domain Byte Around)as(Gr&Before).
pose proof(path_mapped _ _ _ _ Ms At)as Mu.
destruct(Yh37 u mid bs pl rows n bo arr tx log buf cell directory floor ceiling Mu Gr Before Cell Buf ltac:(lia)Key Mark)as(Marked&Done).
pose proof(YI _ _ _ _ Mark Mu)as Mm.
exact(Yh3F mid t bs pl rows n bo arr tx log buf cell directory floor ceiling Mm Marked Done ltac:(lia)ltac:(lia)Early(f_equal snd Final)DomainFinal ByteFinal(fun a _=>f_equal(fun m=>m a)(f_equal fst Final))).
Qed.
End QbqC.
Module QbqD.
Import Base Classical.
Import words.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qwt Qeu Qel QdB Qb2 Qcq Qas Qau Qat Qa8 Qae QcY Qhp QhG QcX QFq Qan Qah Qai QN QT Qaf QJ QQ QG Qag.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb4p Qb4u Qb4y Qb55 Qb56 Qb57 Qb4w Qb5t QbqB.
  Theorem Yh3H input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor ceiling nib rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->w2n nib+64<=w2n bs ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya3 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->w2n YG<=w2n bs ->w2n bs<=floor ->YoW en bs pl rows n bo arr tx log buf cell directory floor ceiling ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YoW last bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros D start At Nib Nlo U P G Front Floor C Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(YJ _ _(proj1 M)_ _ At)as Code.
destruct C as(hp&parts&records&zones&Dir&Snap&Ix&Address&Bound&Regions&Reads).
pose proof G as(h&old&fresh&Ptr&_&Hi&_).
unfold Yn in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(Geo:forall b len,YeK en hp directory parts records zones b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b).
{ intros b len Piece.
pose proof(Yvw en hp directory parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Address b len Piece);lia. }
destruct(YeCz input ctxt s0 k en last lower hp directory parts records zones bs pl rows n bo arr tx log(BuilderKeyBuffer buf)nib rv D At Nib Nlo U P G Front Dir Snap Geo Run Time)as(top&Span&Final&Snapshot&_).
pose proof(YesF input ctxt s0 k en last lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)nib rv buf parts records zones D At Nib Nlo U P G Ix Front Run Time)as Index.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(YkG en last a rv Code);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At(proj1 Dir)Hi Top Nib A B U P Run Time). }
assert(DirKeep:forall b len,YeK en hp directory parts records zones b len ->forall a,YC b len a ->memory last a=memory en a).
{ intros b len Piece a(Lo&End).
destruct(Geo b len Piece)as(Nibble&Sponge).
pose proof(Yn1 en hp directory parts records zones Dir b len Piece)as(_&_&Cap).
apply Keep;lia. }
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[exact Index|]]].
split;[exact Address|split;[lia|split;[exact Regions|]]].
destruct Snap as(os&fs&Bs&Tx&Group&_).
destruct(proj1 Ix hp os fs(proj1 Dir)Bs Tx Group)as(item&Name&_&_&Ready&Apart&_).
destruct(proj1(proj2 Ix)hp os fs(proj1 Dir)Bs Tx Group)as(sitem&SName&_&_&SReady&SApart&_).
assert(SameName:FLOOKUP(globals last)(Yag false)=FLOOKUP(globals en)(Yag false)).
{ exact(Yap _ _(proj1 witness_preserves_index)(after_block_read,en)Code(proj2 witness_preserves_index)_ _ Run). }
assert(SameNameS:FLOOKUP(globals last)(Yag true)=FLOOKUP(globals en)(Yag true)).
{ exact(Yap _ _(proj1 witness_preserves_storage_index)(after_block_read,en)Code(proj2 witness_preserves_storage_index)_ _ Run). }
refine(YesD en last hp top directory parts parts records zones ceiling item sitem Dir Reads DirKeep Name SameName Ready _ SName SameNameS SReady _).
{ pose proof Ready as(Base&Width&Wide&Content).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yf8 en last hp top _ _ _(table_lanes item)_ Content Span Width eq_refl Domain Byte).
intros b len a Seg(Lo&End).
pose proof(YhM _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin&_&Cap).
pose proof(Apart(n2w 88)(w2n bs+80-88)b len(or_introl(conj eq_refl eq_refl))Seg)as Away.
unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away.
destruct Away;apply Keep;unfold sourceBase in Base;lia. }
{ pose proof SReady as(Base&Width&Wide&Content).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yf8 en last hp top _ _ _(table_lanes sitem)_ Content Span Width eq_refl Domain Byte).
intros b len a Seg(Lo&End).
pose proof(YhM _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin&_&Cap).
pose proof(SApart(n2w 88)(w2n bs+80-88)b len(or_introl(conj eq_refl eq_refl))Seg)as Away.
unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away.
destruct Away;apply Keep;unfold sourceBase in Base;lia. }
Qed.
End QbqD.
Module QbqE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QJC QaC Qas QeF Qay QGh QcX Qj9 QaD QaV Qab QaY QN QT QJ QU QQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Qava Qb55 Qb56 Qb57 Qb5u QbqB Qb5t.
  Section OwnedAccountLookup.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YD bs)+52<=w2n tx.
Lemma owned_catalog_optional_observer(Catalog:state 64 F->Prop) (AtFrame:forall s t,Yj t=Yj s ->Catalog s ->Catalog t) (TransactionMark:forall s t addr,mapped s ->Catalog s ->query_owned owns addr ->Ya s(strlit "addr")addr ->evaluate(Yec 8 "addr",s)=(None,t) ->Catalog t) (BlockMark:forall s t addr ret,mapped s ->Catalog s ->query_owned owns addr ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Catalog t) (s t:state 64 F)addr rv:mapped s ->Catalog s ->query_owned owns addr ->Ya s(strlit "addr")addr -> (forall en last v,reached opt s after_block_read en ->Catalog en ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->Catalog last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->Catalog t.
Proof.
intros M W Ticket A Witness Run.
destruct(YaE(Yec 8 "addr")_ s t rv eq_refl Run)as(u&Mark&Tail).
pose proof(TransactionMark s u addr M W Ticket A Mark)as U.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yig _ _ _ _ Mark);exact A).
assert(Here:reached opt s(YnI opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YI _ _ _ _ Mark M)as Mu.
destruct(Yd3N _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m&z&fin&v&Frame&Key&Again&Block&Rest&Final)].
- exact(AtFrame u t Frame U).
- assert(Mm:mapped m)by(change(mapped(Yj m));rewrite Frame;exact Mu).
pose proof(TransactionMark m z addr Mm(AtFrame u m Frame U)Ticket Key Again)as Zt.
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(Yig _ _ _ _ Again);exact Key).
pose proof(YI _ _ _ _ Again Mm)as Mz.
destruct(Yqn _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en&f&before&last&r&Site&Entry&Ae&Record&Exit&Ab&Visit&End&Last)].
+exact(AtFrame z t(eq_trans Final Same)Zt).
+assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mz).
pose proof(BlockMark en f addr r Me(AtFrame z en Entry Zt)Ticket Ae Record)as Ft.
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,End in Time.
exact(AtFrame last t(eq_trans Final Last)(Witness before last v Visit(AtFrame f before Exit Ft)End Time)).
Qed.
Theorem Yh3I ceiling(s t:state 64 F)addr rv:mapped s ->YVe bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->query_owned owns addr ->Ya s(strlit "addr")addr -> (forall en last v,reached opt s after_block_read en ->YVe bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling en ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->YVe bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->YVe bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t.
Proof.
exact(owned_catalog_optional_observer(YVe bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling) (YeuI bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling) (YeuJ bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling) (YeuK bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling)s t addr rv).
Qed.
End OwnedAccountLookup.
End QbqE.
Module QbqF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJC Qava QaC Qacc QWe QdB Qas Qay QxO Qcb Qah Qan Qai QN QT QJ QU QQ QG Qac QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qavc Qb55 Qb56 Qb57 Qb5u QbqB QbqD Qb5t QbqE.
  Theorem Yh3J input ctxt s0 k out sys s t addr lower rv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling: (forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out opt s ->reached QG.entry_call start sys_body sys ->reached sys_body sys opt s ->YVe bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YVe bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Site Sys Path St CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
refine(Yh3I bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling s t addr rv(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))St Query A _ Run).
intros en last v Here(Warm&Catalog)End Ct.
pose proof(Yph en bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(YFB input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(owner&nib&B&Nib&Above).
pose proof Group as(h&old&fresh&H&Al&Size&_&_&Bs&_);rewrite Bs in B;injection B as<-.
assert(Ct':lower<=clock last)by(lia).
split.
- exact(Yd74 input ctxt s0 k sys en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover v D Sys(reached_trans _ _ _ _ _ _ Path Here)U P Warm Front End Ct').
- exact(Yh3H input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor ceiling nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.
End QbqF.
Module QbqG.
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
Import Qavc QJC QtL Qfn Qaw QaC QDg Qbs Qacc Qas Qay Qcb Qah Qan QbB Qab QhJ Qai QaD QN QT QJ QU QQ QG Qac QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qavd Qb54 Qb55 Qb56 Qb57 Qb5u QbqB QbqE QbqF QbjK Qb5t.
  Theorem Yh3K input ctxt s0 k out sys s t addr lower rv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling: (forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out sys_body sys ->reached sys_body sys(Yh guestFn_get_account)s ->YVe bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YVe bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Sys Site W CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ SysRoot Site))as Ms.
set(Catalog:=YVe bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in*.
pose proof(@YeuI HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
rewrite YwS in Run,Site.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Z:Catalog z).
{ apply(Yh3J input ctxt s0 k out sys en z addr lower v bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling Cover CellFit BufFit KeyFit D Out(reached_trans _ _ _ _ _ _ Sys Here)SysRoot Here(AtFrame s en eq_refl W)CatalogFloor Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof(AtFrame z b eq_refl Z)as B.
destruct(YaE(If Yro YgN Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
apply(AtFrame mid t(eq_trans Exit(Yke _ _ _ _ End))).
destruct(Yq9 _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact B].
assert(E:reached sys_body sys YgN b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ YgN Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(proj1 B)as Warm.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ SysRoot E))as Mb.
pose proof(Yph b bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof Group as(hp&old&fresh&Ptr&Align&Hi&BsFit&TxFit&_).
destruct(Ygq9 start b mid hp M(Yac _ _ _ D) (reached_trans _ _ _ _ _ _ SysRoot E)Ptr Align Hi ltac:(lia)Call)as(top& [Hp Top AlignStop Span Bg Tg Dom Byte Keep] &Keys).
split.
- exact(YIF b mid bs tx msg fence first owns hp top Warm Hp Top AlignStop Span Bg Tg Dom Byte Keep).
- exact(proj2(YesW b mid hp top bs pl rows count bo arr tx log buf cell directory floor ceiling Mb Group(proj2 B)Hp Top AlignStop Span Dom Byte(fun a _ H=>Keep a H)Keys)).
Qed.
End QbqG.
Module QbqH.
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
Import Qavd QJC QZU QaC Qa9 Q6h QhA Qacc Qas Qay Qcb Qah Qan Qfn QhJ Qab Qai QN QT QJ QU QQ QG Qac QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation YsY:=(Yh guestFn_get_code).
Import Qavg Qb4y Qb55 Qb56 Qb57 Qb5u Qbq4 QbqB QbqC QbqE QbqF QbqG Qb5t.
  Theorem Yh3L input ctxt s0 k out sys dispatch s t addr lower rv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling: (forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->Yal bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out sys_body sys ->reached sys_body sys YaM dispatch ->reached YaM dispatch ext s ->lower<=clock(snd(evaluate(sys_body,sys))) ->YVe bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YVe bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t/\ (forall a,Yll dispatch msg a ->memory t a=memory s a).
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(reached_trans _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=YVe bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in*.
pose proof(@YeuI HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo(reached_trans _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Entry Run)as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mid:Catalog mid).
{ apply(Yh3K input ctxt s0 k out sys account_entry mid addr lower a bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling Cover CellFit BufFit ltac:(lia)D Out Sys Account(AtFrame s account_entry eq_refl C)Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(Yff _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(YsY,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo(reached_trans _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm&Cc).
pose proof(Yph code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(Yh3G input ctxt s0 k out code_entry post v bs pl rows count bo arr tx log buf cell directory floor ceiling CellFit BufFit KeyEarly ArrEnd D Out(reached_trans _ _ _ _ _ _ Sys CodeSite)Active Cc CodeRun)as Done.
destruct Query as(Fit&Words).
pose proof(Yd81 input ctxt s0 k sys dispatch s t addr rv lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover D SysRoot Scope Site U P SysTime(proj1 C)Order Front Addr Fit Words Run)as(WarmT&Keep).
split;[split;[exact WarmT|]|exact Keep].
exact(YesJ post t bs pl rows count bo arr tx log buf cell directory floor ceiling(eq_trans Exit(eq_trans Exit'(Yke _ _ _ _ Ret)))(proj2 Done)).
Qed.
End QbqH.
Module QbqI.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q5x QacF Qavj Qacc Qdl QaC Qcq Qas Qe3 QdB QkK Qel QjQ QUf QcA Qbl QbG Qa0 QcP QbC Qau Qa8 Qcw Qat Qae QaL QZs Qjq QaS Qag Qb2 Qab QU QZ QN QJ QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qavk Qb4t Qb4u Qb4x Qb4y Qb55 Qb56 Qb57 QbqB QbqE Qb5t.
  Example warm_catalog_globals_checked:forallb(fun k=>forallb(Qag.entry_ok k YeEa)(functions guestAst) &&keeps_key k YeEa delegated_warm) [strlit "bal_accounts";Yag false;Yag true]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yh3M {F}(s t:state 64 F)child tab key bs pl rows n bo arr tx log buf cell floor msg fence first owns directory ceiling: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaW s bs tx msg fence first owns ->YoW s bs pl rows n bo arr tx log buf cell directory floor ceiling ->ceiling<=w2n tab ->mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yao s child 168 tab ->Yl s msg 152=Word tab ->w2n key+20<=dimword 64 -> (forall a,YcM key 20 a ->exists b len,owns b len/\YC b len a) ->evaluate(delegated_warm,s)=(None,t) ->YaW t bs tx msg fence first owns/\ YoW t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Cover G(hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads)Fence M K Ev Frame Slot Fit Query Run.
set(builder:=BuilderKeyBuffer buf)in*.
set(base:=YS bs pl rows n bo arr tx log builder fence first)in*.
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
destruct(Yd6s s t child tab key bs tx msg fence first owns M K Ev Frame Slot G BsO TxO MsgO Fit Query Run)as(_&Updated&Kept).
split;[exact Updated|].
destruct(Yd6r s t child tab key M K Ev Frame Run)as(setter&last&rv&Input&Output&_&T&Key&V&SetRun).
assert(Ms:mapped setter)by(change(mapped(Yj setter));rewrite Input;exact M).
pose proof(proj1 Dir)as Hp.
assert(Front:YaK(w2n hp)(globals setter)).
{ pose proof G as(h&os&fs&ws&H&A&Limit&_).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
exists hp;split;[change(Yn(Yj setter)hp);rewrite Input;exact Hp|lia]. }
destruct(YHF(w2n hp)setter last _ Ms Front SetRun Logic.I)as(top&Pt&Span).
assert(Top:Yn t top)by(change(Yn(Yj t)top);rewrite Output;exact Pt).
assert(Names:forall name,List.In name[strlit "bal_accounts";Yag false;Yag true] ->FLOOKUP(globals t)name=FLOOKUP(globals s)name).
{ intros name In;pose proof warm_catalog_globals_checked as Checked.
rewrite List.forallb_forall in Checked;specialize(Checked name In).
apply Bool.andb_true_iff in Checked as(C&P).
exact(Yap _ _ C(delegated_warm,s)(proj1 M)P _ _ Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(Observe:forall b len,88<=w2n b ->24<=len ->w2n b+len<=w2n tab ->forall a,YC b len a ->memory t a=memory s a)by(intros b len Low Length Below;exact(Yd7B s t child tab key bs tx msg fence first owns hp b len M K Ev Frame Slot G Hp Low Length Below Run)).
destruct(YeEZ s t child tab key bs tx msg fence first owns M K Ev Frame Slot G Run)as(h&os&fs&ws&H&Bl&Tr&Warm&Full&Unique&Peers).
unfold Yn in H;rewrite Hp in H;injection H as<-.
destruct Snap as(old&fresh&Bo&Tx&Group&Sep).
assert(Active:Ya3 s bs pl rows n bo arr tx log builder)by(exact(Yph s bs pl rows n bo arr tx log builder msg fence first owns Cover G)).
set(regular:=YdF(YbC bs pl rows n log bo arr builder tx)tx).
assert(RegularGroup:Yd6 s hp regular(os++fs)).
{ split.
- intros item In;destruct(proj1 Full item(in_or_app _ _ _(or_introl In)))as(R&A).
split;[exact R|intros b len c bytes O Region;apply(A b len c bytes);[apply Cover;left;exact O|exact Region]].
- intros r q R Q Ne;exact(proj2 Full r q(in_or_app _ _ _(or_introl R)) (in_or_app _ _ _(or_introl Q))Ne). }
destruct(YqU s hp hp bs tx _ _ old fresh os fs _ _ Bo Tx Group Bl Tr RegularGroup)as(<- & <-).
assert(OldPeers:forall r,List.In r(old++fresh) ->Yq r<>tab).
{ destruct(Ybq _ _ _ _ _ Warm(or_introl eq_refl))as(pre&selected&post&Where& ((_&Field) &_)).
change(Yl s msg 152=Word(Yq selected))in Field;rewrite Slot in Field;injection Field as Addr.
rewrite Where,map_app in Unique;rewrite(map_app Yq pre)in Unique;cbn[map]in Unique.
intros r In Eq;apply(List.NoDup_remove_2(map Yq(old++fresh)++map Yq pre) (map Yq post)(Yq selected)).
- now rewrite<-List.app_assoc.
- apply in_or_app;left;apply in_or_app;left;rewrite<-Addr,<-Eq;apply in_map;exact In. }
pose proof Active as(h&oq&fq&H&_&_&BoundsBs&BoundsTx&_).
unfold Yn in H;rewrite Hp in H;injection H as<-.
destruct(Ye9v s t hp top bs pl rows n bo arr tx log builder old fresh Bo Tx Group(proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Domain Byte(conj Domain(fun a=>Kept bs 80 a BsO)) (conj Domain(fun a=>Kept tx 72 a TxO)) (fun r b len a In Seg C=>Peers r b len a(in_or_app _ _ _(or_introl In)) (OldPeers r In)Seg C))as(AfterBlock&AfterTx&AfterGroup).
assert(DirectoryKeep:forall b len,YeK s hp directory segments records zones b len ->forall a,YC b len a ->memory t a=memory s a).
{ intros b len D a C;destruct(Yn1 s hp directory segments records zones Dir b len D)as(L&Size&_).
apply(Observe b len L Size);[pose proof(proj1(proj1 Reads)b len D);lia|exact C]. }
destruct(proj1 Ix hp old fresh Hp Bo Tx Group)as(item&Index&Width&Order&Ready&Apart&Scratch&Separated).
assert(IndexName:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))by(apply Names;right;left;reflexivity).
assert(IndexReady:YaD t top item).
{ pose proof Ready as(B&W&Stride&Content).
split;[exact B|split;[exact W|split;[exact Stride|]]].
apply(Yf8 s t hp top _ _ _(table_lanes item)_ Content(proj1 Span)W eq_refl Domain Byte).
intros b len a S C;destruct(YhM _ _ _ _ _ _ Content B Stride b len S)as(L&Size&_).
apply(Observe b len L Size);[pose proof(proj2(proj1 Reads)item Index Ready b len S);lia|exact C]. }
destruct(proj1(proj2 Ix)hp old fresh Hp Bo Tx Group)as(sitem&SIndex&SWidth&SOrder&SReady&SApart&SScratch&SSeparated).
assert(SIndexName:FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true))by(apply Names;right;right;left;reflexivity).
assert(SIndexReady:YaD t top sitem).
{ pose proof SReady as(B&W&Stride&Content).
split;[exact B|split;[exact W|split;[exact Stride|]]].
apply(Yf8 s t hp top _ _ _(table_lanes sitem)_ Content(proj1 Span)W eq_refl Domain Byte).
intros b len a S C;destruct(YhM _ _ _ _ _ _ Content B Stride b len S)as(L&Size&_).
apply(Observe b len L Size);[pose proof(proj2 Reads sitem SIndex SReady b len S);lia|exact C]. }
exists top,segments,records,zones;split.
- exact(Yp8 s t hp top directory segments segments records zones Dir M Domain Byte Top(proj1 Span)(or_introl eq_refl)(Names _(or_introl eq_refl))DirectoryKeep).
- split;[exists old,fresh;exact(conj AfterBlock(conj AfterTx(conj AfterGroup Sep)))|].
split.
+refine(conj _(conj _ _));[intros high post fresh' H' B' T' G'..|].
3:{ exact(Yes2 s t item sitem hp hp top top(proj2(proj2 Ix))Index Ready SIndex SReady IndexName SIndexName IndexReady SIndexReady). }
all:unfold Yn in H';unfold Yn in Top;rewrite Top in H';injection H' as<-;destruct(YqU t top top bs tx _ _ old fresh post fresh' _ _ AfterBlock AfterTx AfterGroup B' T' G')as(<- & <-).
*exists item;split;[now rewrite IndexName|].
exact(conj Width(conj Order(conj IndexReady(conj Apart(conj Scratch Separated))))).
*exists sitem;split;[now rewrite SIndexName|].
exact(conj SWidth(conj SOrder(conj SIndexReady(conj SApart(conj SScratch SSeparated))))).
+split;[exact Floor|split;[lia|split;[exact Regions|]]].
exact(YesD s t hp top directory segments segments records zones ceiling item sitem Dir Reads DirectoryKeep Index IndexName Ready IndexReady SIndex SIndexName SReady SIndexReady).
Qed.
End QbqI.
Module QbqJ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qavh Qcq Qas QaL Qmm Qao QMu QZs QacH Qac7 QbU Qlh QxD Qbb Qab QJ QT Qdl QU.
Open Scope N_scope.
Local Opaque evaluate.
Import Qb4y Qb55 Qb56 Qb57 QbqB QbqE Qb5t.
  Definition Yh3N {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:=exists gate ended,reached Yxo s YfL gate/\Yj t=Yj ended/\ Ya gate(strlit "msg")msg/\Yao gate msg 152 first/\ YaW gate bs tx msg fence first owns/\ evaluate(YfL,gate)=(YdN raised rv,ended) /\ ((raised=false/\Yd7F gate ended gate false rv/\ Ya3 gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YoW gate bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) \/exists end_arm key stop copied last,reached YfL gate Yld copied/\ evaluate(Yld,copied)=(delegation_outcome(if raised then Some rv else None),last) /\ Yj end_arm=Yj last/\Ya copied(strlit "daddr")key/\aligned 3 key/\ w2n key+24<=w2n stop/\ YaW copied bs tx msg fence first(Yaj owns key stop) /\ Ya3 copied bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YoW copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yao copied msg 152 first/\Ydu copied child msg/\Yd7F gate ended end_arm raised rv/\ (raised=false ->exists warmed fin,reached Yld copied YjU warmed/\evaluate(YjU,warmed)=(None,fin) /\ Yj last=Yj fin/\Ya warmed(strlit "daddr")key/\ YaW warmed bs tx msg fence first(Yaj owns key stop) /\ YoW warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence))).
End QbqJ.
Module QbqK.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import QacI Q7e QxD QaC Qas Qdl Qae Qac QQ QT QJ Qab.
Open Scope N_scope.
Local Opaque evaluate.
Import Qb4y Qb54 Qb55 Qb56 Qb57 QbqB QbqE Qb5t QbqJ.
  Theorem Yh3O {F}(s t:state 64 F)rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->Yh3N s t true rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns ->YaW t bs tx msg fence first owns/\ YoW t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M(gate&ended&Here&Exit&Name&First&Warm&Guard&Cases).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
split.
- change(YaW(Yj t)bs tx msg fence first owns).
rewrite Exit;exact(Yd7K gate ended rv bs tx msg fence first owns Mg Warm Guard).
- destruct Cases as[(Bad&_)|(end_arm&key&stop&copied&last&At&Tail&End&Addr&Align&Room&Group&Block&Catalog&_&_&Back&_)];[discriminate|].
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
change(evaluate(Yld,copied)=(Some(Exception(strlit "EvmErr")rv),last))in Tail.
pose proof(Yd7J copied last rv(proj1 Mc)Tail)as Data.
pose proof(f_equal fst Data:memory last=memory copied)as Memory.
pose proof(f_equal snd Data:globals last=globals copied)as Globals.
destruct(evaluate_invariants _ _ _ _ Tail)as(Dom&_&Byte&_).
pose proof Group as(h&old&fresh&ws&Ptr&Al&High&_).
assert(Top:Yn last h)by(unfold Yn;rewrite Globals;exact Ptr).
pose proof(proj2(YesW copied last h h bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Mc Block Catalog Ptr Top Al(conj(N.le_refl _)High)Dom Byte(fun a _ _=>f_equal(fun m=>m a)Memory) (fun k _=>f_equal(fun g=>FLOOKUP g k)Globals)))as Last.
change(end_arm=ended)in Back;subst end_arm.
exact(YesJ last t bs pl rows n bo arr tx log buf cell directory floor _(eq_trans Exit End)Last).
Qed.
End QbqK.
Module QbqL.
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
Import Qavd QawD QIk QqP Qavc Qbs QawC Qava QdB Qcq Qay QaD Qac QawB QbG QcP Qas QN QT QJ QQ QeF QaT Qab QU Qat Qh7 Qhx.
Import lemmas.
Import QaD Qax.
Import Parameters.
Import alignment.
Import QaX Qat Qbe Qak Q6t Qbc Qaj Qac Qec QcU QbL QQu Qbb QaYU Q9V QhV Qabu Qcq Qay QDn QawE QawD QawC QIk QcP QbG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation YsY:=(Yh guestFn_get_code).
Local Abbreviation getcode:=(Yh guestFn_get_code).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
  Theorem Yh3P {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret(a:word 64):let buf:=YD bs in mapped s ->Ya3 s bs pl rows n bo arr tx log builder ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->forall base bytes,YdF(YbC bs pl rows n log bo arr builder tx)tx base bytes ->YC base bytes a -> (w2n a+8<=w2n buf \/w2n buf+52<=w2n a) ->memory t a=memory s a.
Proof.
intros buf M G Buf Lo Floor Run base bytes Region Own Apart.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YPZ _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- exact(f_equal(fun pair=>fst pair a)Data).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(active_same_data s en bs pl rows n bo arr tx log builder G Before De Be)as Ge0.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybc _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfD val(YpH _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YRf entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);destruct(YjT entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz&Around);pose proof(Y7a entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaE(Yec 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaT).
destruct(Yd6M u mid bs pl rows n bo arr tx log builder Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia)Key Write)as(Gm&Keep).
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdD _(Yb3 8)YI0(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
rewrite Mem,(Keep base bytes a Region Own).
change(memory z a=memory s a);rewrite(Around a Apart);exact(f_equal(fun pair=>fst pair a)Before).
Qed.
End QbqL.
Module QbqM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qdl Qas Qao Qat QT QJ Qab.
Open Scope N_scope.
Local Opaque evaluate.
Import Qb55 Qb56 Qb57 QbqB QbqE Qb5t.
  Import Parameters.
Import Qat Qao QNf Qaa.
  Lemma Yh3Q {F}(s:state 64 F)bs tx msg fence first owns child a off:YaW s bs tx msg fence first owns ->YH child ->YC tx 72 a ->off<=280 ->a<>(child+n2w off)%w.
Proof.
intros(hp&old&fresh&warm&_&_&Lim&_&TF&FM&MF&FH&_)(Lo&Hi&_)(In1&In2)Off Eq.
apply(f_equal w2n)in Eq;pose proof YeTL;change scratchEnd with 2965299200 in Hi.
rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbqM.
Module QbqN.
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
Import Qavg Qvz Qas Qdl QJ QN QT Qab Qavn Qb4y Qb55 Qb56 Qb57 Qbq4 QbqB QbqE Qb5t QbqH.
Import words.
Import Qavn Qavo Qavh Qdl Qas Qab QN QT QJ Qavp Qb55 Qb56 Qb57 Qbq4 QbqB QbqE QbqH Qb5t QbqL Qat Qao QNf Qaa Qad Qvz Qb4y.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
  Lemma Yh3R {F}(s:state 64 F)bs tx msg fence first owns a off:YaW s bs tx msg fence first owns ->YC tx 72 a ->off<=176 ->w2n a<scratchStart/\a<>(msg+n2w off)%w.
Proof.
intros(hp&old&fresh&warm&_&_&Lim&_&TF&FM&MF&FH&_)(In1&In2)Off.
pose proof YeTL;pose proof(w2n_lt(Yy:word 64)).
split;[lia|intro Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by lia;lia].
Qed.
Lemma Yh3S {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:YoW s bs pl rows n bo arr tx log buf cell directory floor ceiling ->YgD s bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros(hp&segs&recs&zns&Dir&Snap&Ix&Floor&Bound&Regions&Reads).
exists hp,segs,recs,zns;exact(conj Dir(conj Snap(conj(proj1 Ix)(conj Floor(conj Bound(conj Regions(proj1 Reads))))))).
Qed.
End QbqN.
Module QbqO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QFJ Qdg QaG Qai Qao ProtectedGlobal QU QG QQ Qac QT QJ Qab.
Open Scope N_scope.
Local Opaque evaluate.
Import QnO Qaa Qdl Qavu Q9I QMu QacI QacH QxD Qlh Qavh QZ Qae.
Lemma Yh3T {F}(s t:state 64 F)msg: (forall i:N,152<=i<=160 ->Yl t msg i=Yl s msg i) ->YbG s msg ->YbG t msg.
Proof.
intros Keep Order.
change(w2n msg+176<=w2n(theWord(Yl t msg 152)) /\w2n(theWord(Yl t msg 152))+88<=w2n(theWord(Yl t msg 160))).
rewrite !Keep by lia;exact Order.
Qed.
Lemma Yh3U {F}(s t:state 64 F)rv bs tx msg fence first owns:mapped s ->Ya s(strlit "msg")msg ->YaW s bs tx msg fence first owns ->evaluate(Yxo,s)=(YdN true rv,t) ->YbG s msg ->YbG t msg.
Proof.
intros M Msg Group Run Order.
destruct(Yd6j _ s s t msg rv(proj1 M)(reached_root Yd2f s)Msg Run)as(gate&ended&Here&Name&Frame&Eval&Exit).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
assert(Gate:YaW gate bs tx msg fence first owns).
{ change(YaW(Yj gate)bs tx msg fence first owns);now rewrite Frame. }
destruct(YIv gate ended true rv bs tx msg fence first owns Mg Gate Eval)as[(Bad&_)|(end_arm&hp&stop&copied&last&At&Tail&End&Key& (Al&Room&Ptr&Gl&Keep) &New&Back)];[discriminate|].
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
change(evaluate(Yld,copied)=(Some(Exception(strlit "EvmErr")rv),last))in Tail.
pose proof(Yd7J copied last rv(proj1 Mc)Tail)as Data.
pose proof(f_equal fst Data:memory last=memory copied)as Memory.
change(end_arm=ended)in Back;subst end_arm.
pose proof Gate as(h0&os&fs&ws&H&_&_&_&_&_&Fit&End0&_).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
change(YbG(Yj t)msg);rewrite Exit,End.
refine(Yh3T gate last msg _ _).
- intros i R;unfold Yl;rewrite Memory;apply Keep;left.
rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- change(YbG(Yj gate)msg);now rewrite Frame.
Qed.
Lemma Yh3V {F}(start h t:state 64 F)lower child msg rv bs tx fence first owns:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->reached QG.entry_call start YkQ h ->lower<=clock h ->YH child ->YF h child ->Ya h(strlit "msg")msg ->YBm h ->YaW h bs tx msg fence first owns ->evaluate(YkQ,h)=(Some(panSem.Return rv),t) ->YbG h msg ->YbG t msg.
Proof.
intros M Base U P At Time Fr Ev Msg Snap Group Run.
destruct(YeEq start h t lower child msg rv[]eq_refl M Base U P At Time Fr Ev Msg Snap Run)as(_&Words).
pose proof Group as(hp&old&fresh&warm&Ptr&_&Hi&_&_&_&MsgTop&FirstEnd&_).
change(w2n hp<=scratchStart)in Hi.
apply Yh3T;intros i R;unfold Yl;apply Words.
- rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intro E;apply(f_equal w2n)in E;rewrite !Yo in E by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QbqO.
Module QbqP.
Import QbqO QnO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QqP QEU Qcq Qas QDm Q7l QhA Qlh Qod Qao QaL Qbm Qcb Qan Qay QZ Qab Qai QaV Qah QU QN QT QJ QQ QG Qac QY QaC QZU Qavg Qacc Qaa Qow Qmm QkG QEC Qck Qag Qdl Qa9 Qba Qcw Qat QbC.
Open Scope N_scope.
Import Qb5M Qb51 Qat.
Local Opaque evaluate Yi guestAst.
Local Abbreviation ext:= (Yh guestFn_ext_code_of).
Import Qavh Qb4y Qb55 Qb56 Qb57 QbqB QbqE Qb5t QbqH.
    Theorem Yh3W input ctxt s0 k out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out YaM s ->reached Yas out(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM s ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yl s child 112=Word msg ->Ygt s msg bs ->Ydu s child msg ->YgG s(child+n2w 168)%w ->Yal bs tx ->w2n bs<=floor ->w2n YG<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaW s bs tx msg fence first owns ->YoW s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yao s msg 152 first ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(YaM,s)=(YdN raised rv,t) ->lower<=clock t ->exists post last YJQ,reached YaM s Yxo post/\ evaluate(Yxo,post)=(YdN raised rv,last) /\Yj t=Yj last/\ Ya post(strlit "msg")msg/\FLOOKUP(locals post)(strlit "rcode")=Some YJQ/\ Ya3 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YoW post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yao post msg 152 first/\Ydu post child msg/\ YaW post bs tx msg fence first owns/\ (YbG s msg ->YbG post msg) /\ (forall a,YC tx 72 a \/journal_header s tx a ->memory post a=memory s a).
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:Yao s child 112 msg)by(split;[apply(Ycn s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(YFq raised _ _ s t child msg rv(reached_root _ _) (proj1 Ms)Ev Slot(YFX s msg bs Inputs)Run)as(call&end_&target&Here&Same&Key&Match&Msg&Exit&R).
pose proof Inputs as(ptr&Lo&Hi&Word&_);rewrite Word in Match;injection Match as<-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]Yxo,call)=(YdN raised rv,end_))in R.
destruct(YFY raised YaM s call end_ _ _ _ _ _ _ _ ptr rv(proj1 Mc) (Yis(strlit "ext_code_of")eq_refl)Here Fn Key R)as(ent&ef&val&post&last&Visit&Addr&En&Call&Next&Tail&Frame&End&Code&Names).
assert(Cut:lower<=clock ef).
{ pose proof(YaP _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Msg|discriminate]).
exists post,last,val;split;[exact Next|split;[exact Tail|split;[now rewrite Exit|split;[exact Message|split;[exact Code|]]]]].
assert(Operand:YaW ent bs tx msg fence first owns).
{ change(YaW(Yj ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp&old&fresh&warm&_&_&_&BsFit&_).
assert(Query:forall a,YcM ptr 20 a ->exists b len,owns b len/\YC b len a).
{ intros a A;destruct(Yyw bs pl rows n log bo arr(BuilderKeyBuffer buf)tx ptr 20 ltac:(unfold sourceBase in Lo;lia)ltac:(lia)ltac:(pose proof(w2n_lt tx);lia)a A)as(b&len&Region&W).
exists b,len;exact(conj(Cover b len(or_introl Region))W). }
assert(Before:YoW ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ exact(YesJ s ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence) (eq_trans En Same)C). }
assert(CopyFit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(Yh3L input ctxt s0 k out sys s ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime(conj Operand Before)Base Front(conj CopyFit Query)Addr U P Call Cut)as((WarmEnd&Catalog) &Keep).
assert(FinalTables:YaW post bs tx msg fence first owns).
{ change(YaW(Yj post)bs tx msg fence first owns);now rewrite Frame. }
split;[exact(Yph post bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover FinalTables)|].
split;[exact(YesJ ef post bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame Catalog)|].
assert(TxRecip:forall a,YC tx 72 a \/journal_header s tx a ->memory post a=memory s a).
{ pose proof(Yph ent bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Operand)as TablesEnt.
pose proof(YesH _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)as ScanEnt.
destruct(Yesw input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ArrEnd D Out(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Dispatch Visit))TablesEnt ScanEnt Base Front Lo ltac:(lia)Addr U P Call Cut)as(_&TxK).
intros a In;change(memory(Yj post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
assert(In':YC tx 72 a \/journal_header ent tx a).
{ destruct In as[In|Ha];[left;exact In|right;change(journal_header(Yj ent)tx a);rewrite En,Same;exact Ha]. }
rewrite(TxK a In');change(memory(Yj ent)a=memory s a);now rewrite En,Same. }
assert(Observed:forall a,Yll s msg a ->memory post a=memory s a).
{ intros a A;change(memory(Yj post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
rewrite(Keep a A);change(memory(Yj ent)a=memory s a);now rewrite En,Same. }
split.
- destruct First as[Domain Value];split.
+now rewrite(YbJ _ _ _ _ Next).
+unfold Yl in*;rewrite Observed;[exact Value|left;unfold YC].
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
rewrite Yo by(pose proof(w2n_lt first);lia);lia.
- assert(Ordered:YbG s msg ->YbG post msg).
{ apply Yh3T;intros i RangeI;unfold Yl;apply Observed;left.
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
unfold YC;rewrite Yo by(pose proof(w2n_lt first);lia);lia. }
split;[|exact(conj FinalTables(conj Ordered TxRecip))].
destruct Handle as(tab&_&WarmChild&WarmMessage).
exists tab;split.
+rewrite(proj2(Yai _ _(proj1 active_writer_table)_ s _ _(proj1 Ms)dispatch_keeps_ev Next));exact Ev.
+split;unfold Yl in*;rewrite Observed;try assumption.
*right;split;[|exact SlotOrder].
destruct(YtQ child Fr)as(High&Low);change scratchEnd with 2965299200 in High.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
*left;unfold YC.
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
rewrite Yo by(pose proof(w2n_lt first);lia);lia.
Qed.
End QbqP.
Module QbqQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QacG QaC Qdl Qacc Qas Qao QaL QZs QxD Qae Qcw Qat QZ QT QJ QQ QU Qab.
Open Scope N_scope.
Local Opaque evaluate.
Import Qb4y Qb54 Qb55 Qb56 Qb57 QbqA QbqB QbqE QbqI Qb5t.
  Import Parameters.
Import QbqM Qb51 Qb53 Qb5M Qavj Qa0 QaC QbC Qau QaT Qat Qao QbqA QbqI Qaij QacD Q5x.
  Theorem Yh3X {F}(copied last:state 64 F)child key bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:let builder:=BuilderKeyBuffer buf in(forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->Yao copied child 168 first ->Yao copied msg 152 first ->YaW copied bs tx msg fence first owns ->YoW copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->w2n key+20<=dimword 64 -> (forall a,YcM key 20 a ->exists b len,owns b len/\YC b len a) ->evaluate(Yld,copied)=(None,last) ->exists warmed fin,reached Yld copied YjU warmed/\evaluate(YjU,warmed)=(None,fin) /\Yj last=Yj fin/\ Ya warmed(strlit "daddr")key/\YaW warmed bs tx msg fence first owns/\ YoW warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ (forall a,YC tx 72 a \/journal_header copied tx a ->memory warmed a=memory copied a).
Proof.
intros builder Cover M Fr K Ev Slot Msg Warm Bound Fit Query Run.
pose proof(Yph copied bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Group.
pose proof Warm as(h&old&fresh&ws&Hp&Align&High&_&TxFit&Mf&Top&_).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(FitW:w2n tx+72<dimword 64)by(pose proof(w2n_lt first);lia).
refine(Yd7C copied last child first key bs tx msg fence first owns(fun s=>YoW s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\(forall a,YC tx 72 a \/journal_header copied tx a ->memory s a=memory copied a)) (fun s=>YoW s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\(forall a,YC tx 72 a \/journal_header copied tx a ->memory s a=memory copied a))M Fr K Ev Slot(proj2 Msg)Warm BsO TxO MsgO Fit Query _ _ _ _ Run).
- intros mid Mem Globals Domain Byte.
assert(TopPtr:Yn mid h)by(unfold Yn;now rewrite Globals).
split;[|intros a _;now rewrite Mem].
exact(proj2(YesW copied mid h h bs pl rows n bo arr tx log buf cell directory floor(w2n fence)M Group Bound Hp TopPtr Align(conj(N.le_refl _)High)Domain Byte(fun a _ _=>f_equal(fun m=>m a)Mem) (fun name _=>f_equal(fun g=>FLOOKUP g name)Globals))).
- intros s t fee Ms Es Tables Charge(Before&Kept).
pose proof(Yph s bs pl rows n bo arr tx log builder msg fence first owns Cover Tables)as G.
split;[exact(proj2(Yh3C s t child fee bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Ms Fr Es G Before Charge))|].
destruct(returning_delegation_fee s t child fee Ms Es Charge)as(_&_&Words).
intros a[In|Ha];rewrite Words;[exact(Kept a(or_introl In))|exact(Yh3Q s bs tx msg fence first owns child a 64 Tables Fr In ltac:(lia))|exact(Yh3Q s bs tx msg fence first owns child a 184 Tables Fr In ltac:(lia))|exact(Kept a(or_intror Ha))| |].
+exact(YesV s bs pl rows n bo arr tx log builder msg fence first owns a child Cover Tables(Yesv s copied tx a FitW(fun b B=>Kept b(or_introl B))Ha)Fr 64 ltac:(lia)).
+exact(YesV s bs pl rows n bo arr tx log builder msg fence first owns a child Cover Tables(Yesv s copied tx a FitW(fun b B=>Kept b(or_introl B))Ha)Fr 184 ltac:(lia)).
- intros s t Ms Name Es Ss Field Tables Write(Before&Kept).
split;[exact(proj2(Yh3M s t child first key bs pl rows n bo arr tx log buf cell floor msg fence first owns directory(w2n fence)Cover Tables Before ltac:(lia)Ms Name Es Ss Field Fit Query Write))|].
destruct(Yd6s s t child first key bs tx msg fence first owns Ms Name Es Ss Field Tables BsO TxO MsgO Fit Query Write)as(_&_&Words).
intros a[In|Ha];[rewrite(Words tx 72 a TxO In);exact(Kept a(or_introl In))|].
pose proof(Yesv s copied tx a FitW(fun b B=>Kept b(or_introl B))Ha)as(j&tb&Ij&Gj&Ca).
destruct(YeEZ s t child first key bs tx msg fence first owns Ms Name Es Ss Field Tables Write)as(hq&oq&fq&wq&Hq&Blq&Trq&Wmq&Grq&NDq&Peer).
destruct(journal_row j Ij)as(r&Ir&Or).
destruct(Ybq s tx tx_rows fq r Trq Ir)as(xs&q&ys&Eq& ((_&Gq) &_)).
change(Yl s tx(record_offset r)=Word(Yq q))in Gq;rewrite Or,Gj in Gq;injection Gq as Tq.
destruct(Ybq s msg message_access_rows wq(Build_record_table 152 20 24 4)Wmq ltac:(left;reflexivity))as(xs' &w0&ys' &Eq' & ((_&Gw) &_)).
change(Yl s msg 152=Word(Yq w0))in Gw;rewrite Field in Gw;injection Gw as Tw.
assert(Iq:List.In q((oq++fq)++wq))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
rewrite(Peer q(Yq q)88 a Iq);[exact(Kept a(or_intror Ha))| |left;split;reflexivity|rewrite<-Tq;exact Ca].
intro Same;rewrite map_app in NDq.
apply(YesP _ _(Yq q)NDq).
+rewrite map_app;apply List.in_or_app;right;apply in_map;rewrite Eq;apply List.in_elt.
+rewrite Same,Tw,Eq';apply in_map;apply List.in_elt.
- intros s Before;exact Before.
Qed.
End QbqQ.
Module QbqR.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qavh Qcq Qas QaL Qaa Qmm Qao Qbm Qb2 QMu Q9I QZs QacN QacH Qac7 QbU Qlh QxD Qbb Qab QJ QQ QT Qdl QaC QZ Qae QTX Qba QU Qac.
Open Scope N_scope.
Local Opaque evaluate.
Import Qb4y Qb54 Qb55 Qb56 Qb57 QbqB QbqE Qb5t.
  Import QbqQ Qb51 Qb5M Qat.
  Definition Yh3Y {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:=exists gate ended,reached Yxo s YfL gate/\(forall a,YC tx 72 a \/journal_header s tx a ->memory gate a=memory s a) /\Yj t=Yj ended/\ Ya gate(strlit "msg")msg/\Yao gate msg 152 first/\ YaW gate bs tx msg fence first owns/\ evaluate(YfL,gate)=(YdN raised rv,ended) /\ ((raised=false/\Yd7F gate ended gate false rv/\ Ya3 gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YoW gate bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) \/exists end_arm key stop copied last,reached YfL gate Yld copied/\(forall a,YC tx 72 a \/journal_header gate tx a ->memory copied a=memory gate a) /\ evaluate(Yld,copied)=(delegation_outcome(if raised then Some rv else None),last) /\ Yj end_arm=Yj last/\Ya copied(strlit "daddr")key/\aligned 3 key/\ w2n key+24<=w2n stop/\ YaW copied bs tx msg fence first(Yaj owns key stop) /\ Ya3 copied bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YoW copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yao copied msg 152 first/\Ydu copied child msg/\Yd7F gate ended end_arm raised rv/\ (raised=false ->exists warmed fin,reached Yld copied YjU warmed/\evaluate(YjU,warmed)=(None,fin) /\ Yj last=Yj fin/\Ya warmed(strlit "daddr")key/\ YaW warmed bs tx msg fence first(Yaj owns key stop) /\ YoW warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ (forall a,YC tx 72 a \/journal_header copied tx a ->memory warmed a=memory copied a))).
Theorem Yh3Z {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->Ya s(strlit "msg")msg ->YH child ->Ydu s child msg ->Ya3 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YoW s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yao s msg 152 first ->YaW s bs tx msg fence first owns ->evaluate(Yxo,s)=(YdN raised rv,t) ->Yh3Y s t raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns.
Proof.
intros Cover M Msg Fr Handle G C First Warm Run.
unfold Yh3Y.
change(evaluate(Yd2f,s)=(YdN raised rv,t))in Run.
assert(Guard:exists gate ended,reached Yd2f s YfL gate/\ Ya gate(strlit "msg")msg/\Yj gate=Yj s/\ evaluate(YfL,gate)=(YdN raised rv,ended) /\Yj t=Yj ended).
{ destruct raised;[eapply Yd6j|eapply YLf]; [exact(proj1 M)|apply reached_root|exact Msg|exact Run|exact(proj1 M)|apply reached_root|exact Msg|exact Run]. }
destruct Guard as(gate&ended&Here&Name&Frame&Eval&Exit).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
assert(Gate:Ya3 gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ change(Ya3(Yj gate)bs pl rows n bo arr tx log(BuilderKeyBuffer buf));now rewrite Frame. }
pose proof(YesJ s gate bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame C)as Catalog.
assert(FirstGate:Yao gate msg 152 first).
{ change(Yao(Yj gate)msg 152 first);now rewrite Frame. }
assert(HandleGate:Ydu gate child msg).
{ change(Ydu(Yj gate)child msg);now rewrite Frame. }
assert(WarmGate:YaW gate bs tx msg fence first owns)by(change(YaW(Yj gate)bs tx msg fence first owns);rewrite Frame;exact Warm).
assert(TxGate:forall a,YC tx 72 a \/journal_header s tx a ->memory gate a=memory s a)by(intros a _;change(memory(Yj gate)a=memory s a);now rewrite Frame).
exists gate,ended;split;[exact Here|split;[exact TxGate|split;[exact Exit|split;[exact Name|split;[exact FirstGate|split;[exact WarmGate|split;[exact Eval|]]]]]]].
destruct(YIv gate ended raised rv bs tx msg fence first owns Mg WarmGate Eval)as[(Normal&Skip)|(end_arm&hp&stop&copied&last&At&Tail&End&Key& (Al&Room&Ptr&Gl&Keep) &New&Back)].
{ left;exact(conj Normal(conj Skip(conj Gate Catalog))). }
right.
pose proof New as(h&old&fresh&warm&Ptr0&Aa&Hi&_).
assert(Top:Yn copied stop)by(unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
unfold Yn in Ptr0;rewrite Top in Ptr0;injection Ptr0 as<-.
pose proof(YbJ _ _ _ _ At)as Domain.
pose proof(QTX.reached_byte_order _ _ _ _ At)as Byte.
assert(Keys:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true] ->FLOOKUP(globals copied)k=FLOOKUP(globals gate)k).
{ intros k In;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct(YesW gate copied hp stop bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Mg Gate Catalog Ptr Top Aa ltac:(lia)Domain Byte(fun a _ H=>Keep a(or_introl H))Keys)as(Gc&Cc).
assert(FirstCopied:Yao copied msg 152 first).
{ destruct FirstGate as[D V];split;[now rewrite Domain|].
unfold Yl;rewrite Keep;[exact V|left].
pose proof WarmGate as(h0&os&fs&ws&H&_&_&_&_&_&Fit&End0&_).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
pose proof(YMt gate copied child bs tx msg fence first owns hp stop Fr WarmGate HandleGate(conj Ptr(conj Gl Keep)))as WarmHandle.
assert(TxCopied:forall a,YC tx 72 a \/journal_header gate tx a ->memory copied a=memory gate a).
{ intros a[In|Ha];apply Keep;left.
- pose proof WarmGate as(h0&os0&fs0&ws0&H0&_&_&_&TF0&FM0&MF0&FH0&_).
unfold Yn in H0;rewrite Ptr in H0;injection H0 as<-;destruct In;lia.
- destruct(Yest gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)a Gate Ha)as(h1&H1&_&Hi1).
unfold Yn in H1;rewrite Ptr in H1;injection H1 as<-;exact Hi1. }
exists end_arm,hp,stop,copied,last.
split;[exact At|split;[exact TxCopied|split;[exact Tail|split;[exact End|split;[exact Key|split;[exact Al|split;[exact Room|]]]]]]].
split;[exact New|split;[exact Gc|split;[exact Cc|split;[exact FirstCopied|split;[exact WarmHandle|split;[exact Back|]]]]]].
intro Normal;subst raised.
destruct WarmHandle as(tab&Ev&WarmCell&MsgCell).
rewrite(proj2 FirstCopied)in MsgCell;injection MsgCell as<-.
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
assert(Slot:Yao copied child 168 first).
{ split;[exact(Ycn copied child 168 Mc Fr ltac:(lia)eq_refl)|exact WarmCell]. }
refine(Yh3X copied last child hp bs pl rows n bo arr tx log buf cell directory floor msg fence first(Yaj owns hp stop) (fun b len Own=>or_introl(Cover b len Own))Mc Fr Key Ev Slot FirstCopied New Cc ltac:(pose proof(w2n_lt stop);lia)_ Tail).
exact(YsX hp stop owns Al Room).
Qed.
End QbqR.
Module QbqS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX.
Import SourceSemantics.
Import Qbl QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qhf QbY Qab Qbh Qau Qfw Qa0 Qa8 Qcw Qat.
Import alignment.
Import Qhk QbC QhE Qdi Qy6.
Inductive message_table_owner:=block_fields|transaction_fields|warm_fields.
Import Qg7 Qat Qdl Qbh Qhk Qau Qa0.
  Theorem Yh3a {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)o row tab key value ret:owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->YaW s bs tx msg fence first owns ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 ->(forall a,YcM key(record_key_size row)a ->exists b len,owns b len/\YC b len a) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaW t bs tx msg fence first owns/\ (forall b len a,owns b len ->YC b len a ->memory t a=memory s a) /\ (forall row' tab' x,List.In row' tx_rows ->Yl s tx(record_offset row')=Word tab' ->tab'<>tab ->YC tab' 88 x ->memory t x=memory s x).
Proof.
intros BsR TxR MsgR(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)Member Slot M T K V Fit Query Run.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post/\YaV s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(Ybq _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybq _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybq _ _ _ _ _ Warm Member)as(pre&item&post& -> &Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite<-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&item&post&ListEq& ((_&Field) &Size&Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(Arg:Ya s(strlit "t")(Yq item))by(congruence).
destruct(Ycxt s t hp owns pre item post key value ret Group Unique Bounds ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b&len&O&C);exists b,len;split;[left;exact O|exact C])ltac:(rewrite Size;exact Fit)H Al Limit M Arg K V Run)as(stop&a&P&Align&Span&Kept&Keep).
assert(W:forall b len x,owns b len ->YC b len x ->memory t x=memory s x)by(intros;apply(Keep b len x);[left;assumption|assumption]).
assert(Peer:forall row' tab' x,List.In row' tx_rows ->Yl s tx(record_offset row')=Word tab' ->tab'<>tab ->YC tab' 88 x ->memory t x=memory s x).
{ intros row' tab' x InR G' Ne Cx.
destruct(Ybq s tx tx_rows fresh row' Tx InR)as(xs&q&ys&Eq& ((_&Gq) &_)).
change(Yl s tx(record_offset row')=Word(Yq q))in Gq;rewrite G' in Gq;injection Gq as Tq.
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply List.in_elt).
rewrite ListEq in Iq.
assert(Iq':List.In q(pre++post)).
{ apply in_app_or in Iq as[A|[B|B]];[apply in_or_app;left;exact A| |apply in_or_app;right;exact B].
exfalso;subst q;apply Ne;rewrite Tq;exact(eq_sym Addr). }
apply(Keep(Yq q)88 x);[right;exists q;split;[exact Iq'|left;split;reflexivity]|now rewrite<-Tq]. }
split;[|exact(conj W Peer)].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YcyJ s t ret(proj1 M)Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold YxH;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold YxH;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:YoL s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:YoL s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:YoL s t msg 176).
{ split;[exact Dom|intros c[L E];apply(W fence(w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
pose proof(YcyP pre item post a)as Same;rewrite<-ListEq in Same.
destruct(YcyQ(old++fresh)warm _ Same)as(both&warm' &NewList&BothSame&WarmSame).
destruct(YcyQ old fresh _ BothSame)as(old' &fresh' &MidList&OldSame&TxSame).
exists stop,old',fresh',warm';split;[exact P|split;[exact Align|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|split;[exact Bt|split;[exact Tt|]]]]]]]]]].
split.
- refine(YcyR t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ Old)|reflexivity].
- split.
+refine(YcyR t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*refine(YcyR t msg _ warm _ warm' WarmSame).
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|exact Warm].
intros r[<-|[<-|[]]];vm_compute;discriminate.
*rewrite<-MidList,<-NewList;split;[exact Kept|split;[rewrite map_app in Unique|-*;exact Unique|]].
intros b len O;specialize(Bounds b len O);lia.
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
Import QFw Qcq Qvz QaC Qdl Qg7 Qacc Qau QdQ QcA QbC QcP QbG Qa0 Qbh Qbl QaT Qas Qay QZ QU QN QT QJ QQ Qae Qcw Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QavN QbqS Qb51 Qb50 Qg7 Qat Qcq Qbh Qa0 Qbl.
  Lemma Yh3b {F}(s:state 64 F)bs pl rows n bo arr tx log builder row j a b:Ya3 s bs pl rows n bo arr tx log builder ->List.In row(block_rows++[YaJ]) ->List.In j[16;32;48;64;24;56] ->Yl s bs(record_offset row)=Word a ->Yl s tx j=Word b ->a<>b.
Proof.
intros(hp&old&fresh&_&_&_&_&_&_&_&Bl&Tx&Unique&_)Ir Ij Ga Gb Eq;subst b.
destruct(Ybq s bs _ old row Bl Ir)as(xs&q&ys&Eq1& ((_&Gq) &_)).
destruct(journal_row j Ij)as(r&Itx&Or).
destruct(Ybq s tx tx_rows fresh r Tx Itx)as(xs' &q' &ys' &Eq2& ((_&Gq') &_)).
change(Yl s bs(record_offset row)=Word(Yq q))in Gq.
change(Yl s tx(record_offset r)=Word(Yq q'))in Gq';rewrite Or in Gq'.
rewrite Ga in Gq;rewrite Gb in Gq';injection Gq as Hq;injection Gq' as Hq'.
rewrite map_app in Unique;apply(YesP _ _ a Unique).
- rewrite Hq,Eq1;apply in_map;apply List.in_elt.
- rewrite Hq',Eq2;apply in_map;apply List.in_elt.
Qed.
Theorem Yh3c {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first(owns:word 64->N->Prop) (block:bool)row tab key value ret ceiling:let builder:=BuilderKeyBuffer buf in let base:=YS bs pl rows n bo arr tx log builder fence first in(forall b len,base b len ->owns b len) ->YaW s bs tx msg fence first owns ->YgD s bs pl rows n bo arr tx log buf cell directory floor ceiling ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->List.In row(if block then block_rows++[YaJ]else tx_rows) ->Yl s(if block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall a,YcM key(record_key_size row)a ->exists b len,owns b len/\YC b len a) -> (block=false ->List.In(record_offset row)[8;40]) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaW t bs tx msg fence first owns/\ YgD t bs pl rows n bo arr tx log buf cell directory floor ceiling/\ (forall b len a,owns b len ->YC b len a ->memory t a=memory s a) /\ (forall a,journal_header s tx a ->memory t a=memory s a).
Proof.
intros builder base Cover Warm Catalog Cell Buf Key Member Slot M T K V Fit Query Mark Run.
pose proof(Yph s bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Active.
pose proof Warm as(hp&old&fresh&warm&Ptr&A&Hi&Bf&Tf&Mf&Top&Hf&B&X&Block&Tx&W&Group&ND&Bounds).
assert(Extent:forall h,Yn s h ->forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h).
{ intros h P;unfold Yn in Ptr,P;rewrite Ptr in P;injection P as<-;exact Bounds. }
set(regular:=YdF(YbC bs pl rows n log bo arr builder tx)tx).
assert(Ready:Yd6 s hp owns(old++fresh))by(eapply Ycxl;[|exact Group];intros item I;apply in_or_app;now left).
assert(Apart:forall h os fs,Yn s h ->List.Forall2(YaV s bs)(block_rows++[YaJ])os ->List.Forall2(YaV s tx)tx_rows fs ->Yd6 s h regular(os++fs) ->forall item,List.In item(os++fs) ->Yav owns item).
{ intros h os fs P Bl Tr All item I.
destruct(YqU s hp h bs tx _ _ old fresh os fs owns regular Block Tx Ready Bl Tr All)as(<- & <-).
exact(proj2(proj1 Ready item I)). }
assert(Record:owns bs 80)by(apply Cover;left;left;left;auto).
assert(Trans:owns tx 72)by(apply Cover;left;right;auto).
assert(Message:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(Updated:YaW t bs tx msg fence first owns/\ (forall b len a,owns b len ->YC b len a ->memory t a=memory s a) /\ (forall a,journal_header s tx a ->memory t a=memory s a)).
{ destruct block.
- destruct(Yh3a s t bs tx msg fence first owns block_fields row tab key value ret Record Trans Message Warm Member Slot M T K V Fit Query Run)as(T1&W1&P1).
split;[exact T1|split;[exact W1|]].
intros a(j&tb&Ij&Gj&Ca);destruct(journal_row j Ij)as(r' &Ir&Or).
apply(P1 r' tb a Ir);[rewrite Or;exact Gj| |exact Ca].
intro E;subst tb;exact(Yh3b s bs pl rows n bo arr tx log builder row j _ _ Active Member Ij Slot Gj eq_refl).
- destruct(Yh3a s t bs tx msg fence first owns transaction_fields row tab key value ret Record Trans Message Warm Member Slot M T K V Fit Query Run)as(T1&W1&P1).
split;[exact T1|split;[exact W1|]].
intros a(j&tb&Ij&Gj&Ca);destruct(journal_row j Ij)as(r' &Ir&Or).
apply(P1 r' tb a Ir);[rewrite Or;exact Gj| |exact Ca].
intro E;subst tb;exact(YesN s bs pl rows n bo arr tx log builder(record_offset row)j _ _ Active(Mark eq_refl)Ij Slot Gj eq_refl). }
destruct(Updated)as(Tables&Words&Hd).
split;[exact Tables|].
refine(conj _(conj Words Hd)).
exact(proj1(YeDo s t bs pl rows n bo arr tx log buf cell directory floor block row tab key value ret owns ceiling Active Catalog Cell Buf Key Member Slot M T K V Fit ltac:(intros h os fs Bl Tr G a Q;destruct(Query a Q)as(b&len&R&Wd);exists b,len;exact(conj(or_intror(or_introl R))Wd))Extent Apart Run)).
Qed.
End QbqT.
Module QbqU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QavN Qas QaC Qau QeF QqS QbC Qa0 QaT Qbl Qay QZ QU Qab QN QT QJ QQ Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QJC QawA QbqT Qb51.
Section CatalogMessageMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YD bs)+52<=w2n tx.
Local Abbreviation CBefore:= (Yt0 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns).
  Theorem Yh3d ceiling(s t:state 64 F)addr:mapped s ->CBefore ceiling s ->query_owned owns addr ->Ya s(strlit "addr")addr ->evaluate(Yec 8 "addr",s)=(None,t) ->CBefore ceiling t/\ (forall b len a,owns b len ->YC b len a ->memory t a=memory s a) /\ (forall a,journal_header s tx a ->memory t a=memory s a).
Proof.
intros M C(Fit&Query)Addr Run.
pose proof C as(Tables&Catalog).
pose proof Tables as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(Ybq s tx tx_rows fresh row Tx In)as(pre&item&post&_& (Slot&_)).
destruct(Yl4 s t 8 "addr" tx(Yq item)addr(proj1 M)Ts Slot Addr Run)as(ent&fin&ret&T&K&V&En&Body&Exit).
pose proof(YFl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ent En C)as(Te&Ce).
assert(Me:mapped ent)by(change(mapped(Yj ent));rewrite En;exact M).
assert(SlotE:Yl ent tx 8=Word(Yq item))by(change(Yl(Yj ent)tx 8=Word(Yq item));rewrite En;exact(proj2 Slot)).
destruct(Yh3c ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns false row(Yq item)addr(n2w 1)ret ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query(fun _=>or_introl eq_refl)Body)as(Warm&Final&Words&Hd).
split.
2:{ split;[intros b len a Owned Cell;change(memory(Yj t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Words b len a Owned Cell);change(memory(Yj ent)a=memory s a);now rewrite En|].
intros a Ha;assert(Ha':journal_header ent tx a)by(change(journal_header(Yj ent)tx a);rewrite En;exact Ha).
change(memory(Yj t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Hd a Ha');change(memory(Yj ent)a=memory s a);now rewrite En. }
exact(YFl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling fin t Exit(conj Warm Final)).
Qed.
Theorem Yh3e ceiling(s t:state 64 F)addr ret:mapped s ->CBefore ceiling s ->query_owned owns addr ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->CBefore ceiling t/\ (forall b len a,owns b len ->YC b len a ->memory t a=memory s a) /\ (forall a,journal_header s tx a ->memory t a=memory s a).
Proof.
intros M C(Fit&Query)Addr Run.
pose proof C as(Tables&Catalog).
pose proof Tables as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(In:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq s bs _ old YaJ Block In)as(pre&item&post&_& (Slot&_)).
destruct(YpW s t bs(Yq item)ret(proj1 M)Bs Slot Run)as(ent&fin&val&key&En&Exit&Bind&T&K&V&Body).
unfold Ya in Bind,Addr;rewrite Addr in Bind;injection Bind as<-.
pose proof(YFl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ent En C)as(Te&Ce).
assert(Me:mapped ent)by(change(mapped(Yj ent));rewrite En;exact M).
assert(SlotE:Yl ent bs 72=Word(Yq item))by(change(Yl(Yj ent)bs 72=Word(Yq item));rewrite En;exact(proj2 Slot)).
destruct(Yh3c ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns true YaJ(Yq item)addr(n2w 1)val ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query(fun E=>False_ind _(Bool.diff_true_false E))Body)as(Warm&Final&Words&Hd).
split.
2:{ split;[intros b len a Owned Cell;change(memory(Yj t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Words b len a Owned Cell);change(memory(Yj ent)a=memory s a);now rewrite En|].
intros a Ha;assert(Ha':journal_header ent tx a)by(change(journal_header(Yj ent)tx a);rewrite En;exact Ha).
change(memory(Yj t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Hd a Ha');change(memory(Yj ent)a=memory s a);now rewrite En. }
exact(YFl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling fin t Exit(conj Warm Final)).
Qed.
End CatalogMessageMarks.
End QbqU.
Module QbqV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QJC QaC Qas Qay QcX Qab QN QT QJ QU QQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Qava QawA Qat QbqU Qb51 Qb5M QawB.
Section OwnedAccountLookup.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YD bs)+52<=w2n tx.
Local Abbreviation CBefore:= (Yt0 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns).
  Theorem Yh3f ceiling(s t:state 64 F)addr rv:mapped s ->CBefore ceiling s ->query_owned owns addr ->Ya s(strlit "addr")addr -> (forall en last v,reached opt s after_block_read en ->CBefore ceiling en ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->CBefore ceiling last/\forall a,YC tx 72 a \/journal_header en tx a ->memory last a=memory en a) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->CBefore ceiling t/\forall a,YC tx 72 a \/journal_header s tx a ->memory t a=memory s a.
Proof.
intros M Cat Q Addr Witness Run.
pose proof Cat as((hp&old&fresh&warm&_&_&Lim&_&TF&FM&MF&FH&_) &_).
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(TxOwned:owns tx 72)by(apply Cover;left;right;auto).
set(P:=fun u:state 64 F=>forall a,YC tx 72 a \/journal_header s tx a ->memory u a=memory s a).
assert(Lift:forall u a,P u ->journal_header s tx a ->journal_header u tx a)by(intros u a Pu Ha;exact(Yesv u s tx a Fit(fun b B=>Pu b(or_introl B))Ha)).
refine(owned_catalog_optional_observer owns(fun u=>CBefore ceiling u/\ P u)_ _ _ s t addr rv M(conj Cat(fun _ _=>eq_refl))Q Addr _ Run).
- intros u v Frame[Cu Pu];split;[exact(YFl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling u v Frame Cu)|].
intros a A;change(memory(Yj v)a=memory s a);rewrite Frame;exact(Pu a A).
- intros u v key Mu[Cu Pu]Query Key Mark.
destruct(Yh3d bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling u v key Mu Cu Query Key Mark)as(Cv&Keep&Hd).
split;[exact Cv|intros a[In|Ha];[exact(eq_trans(Keep tx 72 a TxOwned In)(Pu a(or_introl In)))|exact(eq_trans(Hd a(Lift u a Pu Ha))(Pu a(or_intror Ha)))]].
- intros u v key r Mu[Cu Pu]Query Key Mark.
destruct(Yh3e bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling u v key r Mu Cu Query Key Mark)as(Cv&Keep&Hd).
split;[exact Cv|intros a[In|Ha];[exact(eq_trans(Keep tx 72 a TxOwned In)(Pu a(or_introl In)))|exact(eq_trans(Hd a(Lift u a Pu Ha))(Pu a(or_intror Ha)))]].
- intros u v r Here[Cu Pu]End Time;destruct(Witness u v r Here Cu End Time)as(Cv&Keep).
split;[exact Cv|intros a[In|Ha];[exact(eq_trans(Keep a(or_introl In))(Pu a(or_introl In)))|exact(eq_trans(Keep a(or_intror(Lift u a Pu Ha)))(Pu a(or_intror Ha)))]].
Qed.
End OwnedAccountLookup.
End QbqV.
Module QbqW.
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
Import Qavd Qa9 QhA QawD QIk QqP Qun Qavc QwH QtL Qfn Qaw QDg Qbs QbB QhJ QawC QJC Qava Qavb QaC Qacc QWe QdB Qcq Qay QxO Qcb Qah Qan Qai QaD Qac QY QawB Qaw4 QaJ Qas QN QT QJ QG QQ QeF QaT Qae Qab QU Qat Qaa QZ Qh7 Qhx.
Import lemmas.
Import QaD Qax.
Import Parameters.
Import alignment.
Import QaX Qbe Qak Q6t Qbc Qaj Qac Qec QcU QbL QhJ QQu Qbb QaYU Q9V Qcq Qay QDn QbqL QbqV Qb5H QhV Qaa Qat Qb5G Qb5M Qb51 Qb52 Qae QawE QawD QawC QIk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation YsY:=(Yh guestFn_get_code).
Local Abbreviation getcode:=(Yh guestFn_get_code).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
  Theorem Yh3g input ctxt s0 k out sys s t addr lower rv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling: (forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out opt s ->reached QG.entry_call start sys_body sys ->reached sys_body sys opt s ->Yt0 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yt0 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t/\ forall a,YC tx 72 a \/journal_header s tx a ->memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Site Sys Path St CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
refine(Yh3f bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling s t addr rv(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))St Query A _ Run).
intros en last v Here(Warm&Catalog)End Ct.
pose proof(Yph en bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(YFB input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(owner&nib&B&Nib&Above).
pose proof Group as(h&old&fresh&H&Al&Size&_&_&Bs&_);rewrite Bs in B;injection B as<-.
assert(Ct':lower<=clock last)by(lia).
split.
2:{ pose proof(reached_trans _ _ _ _ _ _ Path Here)as AtW.
assert(Tsys:lower<=clock sys)by(pose proof(Yay _ _ _ _ AtW);pose proof(evaluate_clock _ _ _ _ End);lia).
pose proof(Yph en bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as GroupA.
intros a[In|Ha].
- exact(Yesl input ctxt s0 k out en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v D Out(reached_trans _ _ _ _ _ _ Site Here)GroupA Front U P End Ct' a In).
- exact(Yesu input ctxt s0 k out en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v D Out(reached_trans _ _ _ _ _ _ Site Here)GroupA Front U P End Ct' a Ha). }
split.
- exact(Yd74 input ctxt s0 k sys en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover v D Sys(reached_trans _ _ _ _ _ _ Path Here)U P Warm Front End Ct').
- exact(YeEQ input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor ceiling nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.
Theorem Yh3h input ctxt s0 k out sys s t addr lower rv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling: (forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out sys_body sys ->reached sys_body sys(Yh guestFn_get_account)s ->Yt0 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yt0 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t/\ forall a,YC tx 72 a \/journal_header s tx a ->memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Sys Site W CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ SysRoot Site))as Ms.
set(Catalog:=Yt0 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in*.
pose proof(@YFl HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
rewrite YwS in Run,Site.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Zw:Catalog z/\forall a,YC tx 72 a \/journal_header s tx a ->memory z a=memory s a).
{ apply(Yh3g input ctxt s0 k out sys en z addr lower v bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling Cover CellFit BufFit KeyFit D Out(reached_trans _ _ _ _ _ _ Sys Here)SysRoot Here(AtFrame s en eq_refl W)CatalogFloor Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct Zw as(Z&Saved).
pose proof(AtFrame z b eq_refl Z)as B.
destruct(YaE(If Yro YgN Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
pose proof(eq_trans Exit(Yke _ _ _ _ End))as Result.
assert(Lift:Catalog mid/\(forall a,YC tx 72 a \/journal_header s tx a ->memory mid a=memory b a) ->Catalog t/\forall a,YC tx 72 a \/journal_header s tx a ->memory t a=memory s a).
{ intros[Cm Keep];split;[exact(AtFrame mid t Result Cm)|].
intros a Sa;change(memory(Yj t)a=memory s a);rewrite Result;change(memory mid a=memory s a);rewrite(Keep a Sa);exact(Saved a Sa). }
apply Lift.
destruct(Yq9 _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact(conj B(fun _ _=>eq_refl))].
assert(E:reached sys_body sys YgN b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ YgN Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(proj1 B)as Warm.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ SysRoot E))as Mb.
pose proof(Yph b bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof Group as(hp&old&fresh&Ptr&Align&Hi&BsFit&TxFit&_).
destruct(returning_empty_account_heap_frame start b mid hp M(Yac _ _ _ D) (reached_trans _ _ _ _ _ _ SysRoot E)Ptr Align Hi ltac:(lia)Call)as(top& [Hp Top AlignStop Span Bg Tg Dom Byte Keep] &Keys).
split.
2:{ assert(FitB:w2n tx+72<dimword 64)by(pose proof(w2n_lt hp);lia).
intros a[In|Ha];apply Keep;[destruct In;lia|].
destruct(Yest b bs pl rows count bo arr tx log(BuilderKeyBuffer buf)a Group(Yesv b s tx a FitB(fun c C0=>Saved c(or_introl C0))Ha))as(h1&H1&_&Hi1).
unfold Qae.Yn in Ptr,H1;rewrite Ptr in H1;injection H1 as<-;exact Hi1. }
split.
- exact(YIF b mid bs tx msg fence first owns hp top Warm Hp Top AlignStop Span Bg Tg Dom Byte Keep).
- exact(proj2(YeDb b mid hp top bs pl rows count bo arr tx log buf cell directory floor ceiling Mb Group(proj2 B)Hp Top AlignStop Span Dom Byte(fun a _ H=>Keep a H)Keys)).
Qed.
Theorem Yh3i {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret:let buf:=YD bs in mapped s ->Ya3 s bs pl rows n bo arr tx log builder ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->forall a,journal_header s tx a ->memory t a=memory s a.
Proof.
intros buf M G Buf Lo Floor Run a Ha.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YPZ _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- exact(f_equal(fun pair=>fst pair a)Data).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(active_same_data s en bs pl rows n bo arr tx log builder G Before De Be)as Ge0.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybc _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfD val(YpH _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YRf entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);destruct(YjT entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz&Around);pose proof(Y7a entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaE(Yec 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaT).
destruct(Yesm u mid bs pl rows n bo arr tx log builder Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia)Key Write)as(Gm&Keep&Hd).
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdD _(Yb3 8)YI0(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
destruct Ha as(j&tb&Ij&Gj&Ca).
destruct(YesT s bs pl rows n bo arr tx log builder j tb G Ij Gj)as(hp1&_&Lo1&Hi1&Ap1).
pose proof(Ap1 _ _(active_key_region bs pl rows n bo arr tx log builder))as Sep;unfold YU in Sep.
pose proof G as(hg&og&fg&Hg&_&_&_&TxG&_).
assert(Ij':j<=64)by(cbn[List.In]in Ij;lia).
assert(MemS:forall x,(w2n x+8<=w2n buf \/w2n buf+52<=w2n x) ->memory z x=memory s x).
{ intros x X;rewrite(Around x X);exact(f_equal(fun pair=>fst pair x)Before). }
assert(Gju:Yl u tx j=Word tb).
{ unfold Yl in*;change(memory z(tx+n2w j)%w=Word tb);rewrite MemS;[exact Gj|right;rewrite Yo by(pose proof(w2n_lt hg);lia);unfold buf in*;lia]. }
rewrite Mem,(Hd a(ex_intro _ j(ex_intro _ tb(conj Ij(conj Gju Ca))))).
change(memory z a=memory s a);apply MemS;unfold buf in*;destruct Ca,Sep;[right|left];lia.
Qed.
Theorem Yh3j input ctxt s0 k out sys dispatch s t addr lower rv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling: (forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->Yal bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out sys_body sys ->reached sys_body sys YaM dispatch ->reached YaM dispatch ext s ->lower<=clock(snd(evaluate(sys_body,sys))) ->Yt0 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->forall a,YC tx 72 a \/journal_header s tx a ->memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(reached_trans _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=Yt0 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in*.
pose proof(@YFl HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo(reached_trans _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Entry Run)as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(MidWord:Catalog mid/\forall a,YC tx 72 a \/journal_header s tx a ->memory mid a=memory s a).
{ apply(Yh3h input ctxt s0 k out sys account_entry mid addr lower a bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling Cover CellFit BufFit ltac:(lia)D Out Sys Account(AtFrame s account_entry eq_refl C)Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct MidWord as(Mid&Saved).
destruct(Yff _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(YsY,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo(reached_trans _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm&Cc).
pose proof(Yph code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(reached_trans _ _ _ _ _ _ Sys CodeSite)as Full.
destruct(Yo1 input ctxt s0 k out _ code_entry D Out Full)as(owner&Bs&Sk).
pose proof Active as(hp&os&fs&Ptr&A1&Max&BsEnd&TxEnd&B&_).
rewrite B in Bs;injection Bs as<-.
pose proof(Ywd input ctxt s0 k out _ code_entry _ _ D Out Full B Sk)as KeyLow.
pose proof(eq_trans Exit(eq_trans Exit'(Yke _ _ _ _ Ret)))as Result.
assert(FitC:w2n tx+72<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(BkLo:w2n bs+80<=w2n(YD bs))by lia.
assert(BkHi:w2n(YD bs)+64<=w2n tx)by lia.
intros a0 Sa;change(memory(Yj t)a0=memory s a0);rewrite Result;change(memory post a0=memory s a0).
assert(Kc:memory post a0=memory code_entry a0).
{ destruct Sa as[In|Ha].
- assert(Ap0:w2n a0+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a0)by(right;destruct In;lia).
exact(Yh3P code_entry post bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v a0(path_mapped _ _ _ _ Mo Full)Active Sk BkLo BkHi CodeRun tx 72(or_intror(conj eq_refl eq_refl))In Ap0).
- exact(Yh3i code_entry post bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v(path_mapped _ _ _ _ Mo Full)Active Sk BkLo BkHi CodeRun a0(Yesv code_entry s tx a0 FitC(fun c C0=>Saved c(or_introl C0))Ha)). }
rewrite Kc;exact(Saved a0 Sa).
Qed.
End QbqW.
Module QbqX.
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
Import Qavg QJC QacC QacN QER QZs QaC QbU Qas Qay QhA Qa9 Qcb Qah QaV QJ Qac QN QT QU QQ QG QY Qab Qai Qan Qavn Qb55 Qb56 Qb57 Qb5u Qbq4 QbqB QbqE Qb5t QbqH.
Import words.
Import Qavn Qavo Qavh QacC QZs QhA QaC QbU Qas Qa9 Qay Qcb Qah Qan Qai QaV Qab Qac QN QT QJ QQ QG QY QU Qavp Qb55 Qb56 Qb57 Qb5u Qbq4 QbqB QbqE QbqH Qb5t QbqN QbqW Qb51 QbqL Qat Qao QJC.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
  Theorem Yh3k input ctxt s0 k out sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log buf cell directory floor msg fence first base:w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n bs<=floor ->w2n YG<=w2n bs ->Yal bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->reached body sys YaM dispatch ->reached YaM dispatch YjU warmed ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(body,sys))) ->lower<=clock fin -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->let owns:=Yaj base key stop in YVe bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)warmed ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(YjU,warmed)=(None,fin) ->exists post last,reached YjU warmed Ype post/\ evaluate(Ype,post)=(None,last) /\Yj fin=Yj last/\clock fin=clock last/\ YVe bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)post/\ (forall a,YC tx 72 a \/journal_header warmed tx a ->memory post a=memory warmed a).
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active At U P Time FinTime Cover owns Catalog Key Al Room Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active At)))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mw.
pose proof(reached_root YjU warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YBz _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Query:query_owned owns key).
{ split;[pose proof(w2n_lt stop);lia|exact(YsX key stop base Al Room)]. }
assert(Cut:lower<=clock ef).
{ pose proof(YaP _ _ _ _ Entry)as Cl;rewrite Run,Call in Cl;cbn[snd]in Cl;lia. }
lazymatch type of Call with evaluate(_,?st)=_=>set(ex:=st)in*end.
pose proof(YeuI bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)warmed ex eq_refl Catalog)as Before.
destruct(Yh3L input ctxt s0 k out sys dispatch ex ef key lower val bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence) (fun b len Own=>or_introl(Cover b len Own))Cell Buf KeyEarly ArrEnd Order D Out Sys Active(reached_trans _ _ _ _ _ _ At Entry)Time Before Bound Front Query eq_refl U P Call Cut)as(Done&_).
assert(TxEf:forall a0,YC tx 72 a0 \/journal_header warmed tx a0 ->memory ef a0=memory warmed a0).
{ intros a0 In.
change(memory ef a0=memory ex a0).
refine(Yh3j input ctxt s0 k out sys dispatch ex ef key lower val bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence) (fun b len Own=>or_introl(Cover b len Own))Cell Buf KeyEarly ArrEnd Order D Out Sys Active(reached_trans _ _ _ _ _ _ At Entry)Time(conj(proj1 Before)(Yh3S _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj2 Before)))Bound Front Query eq_refl U P Call Cut a0 In). }
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[reflexivity|]]]].
split;[|exact TxEf].
exact(YeuI bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)ef(set_var(strlit "dcode")val(set_locals(locals warmed)ef))eq_refl Done).
Qed.
End QbqX.
Module QbqY.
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
Import Qavg QaC QbU Qas Qdl Qay QhA Qa9 Qcb Qah QaV QJ Qac QN QT QQ QG QY Qab Qai Qan Qavn Qb4y Qb55 Qb56 Qb57 Qbq4 QbqB QbqE Qb5t QbqH.
Import words.
Import Qavn Qavo Qavh Q2s Qca Qbm QhA QaC Qdl QbU Qas Qa9 Qay Qcb Qah Qaw QZ Qan Qai QaV Qab Qac QN QT QJ QQ QG QY Qavp Qb55 Qb56 Qb57 Qbq4 QbqB QbqE QbqH Qb5t QbqX QbqR Qb5N Qb53 QbqN QbqW QbqL Qao QbqM Qb4y Qace QacK Q7e.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
  Theorem Yh3l input ctxt s0 k out sys dispatch ended post resumed lower rv child msg bs pl rows n bo arr tx log buf cell directory floor fence first base:w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n bs<=floor ->w2n YG<=w2n bs ->Yal bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->reached body sys YaM dispatch ->reached YaM dispatch Yxo post ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(body,sys))) ->lower<=clock ended ->YH child ->FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) ->Yl dispatch child 112=Word msg ->evaluate(YaM,dispatch)=(Some(panSem.Return rv),ended) ->Yj ended=Yj resumed -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->Yh3Y post resumed false rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor base ->YaW ended bs tx msg fence first base/\ YoW ended bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ YLt post ended tx.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active Post U P SysTime Time Fr Ev Link Run Return CoverBase Copy.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys Active))as Dispatch.
pose proof(path_mapped _ _ _ _ M Dispatch)as Md.
assert(Cells:Yd9 child).
{ apply Ylw;rewrite<-(proj2 Md);apply(Ycn dispatch child _ Md Fr);[lia|reflexivity|lia|reflexivity]. }
destruct Copy as(gate&last&Gate&TxGate&Exit&Name&First&WarmGate&Guard&Cases).
pose proof(reached_trans _ _ _ _ _ _ Post Gate)as AtGate.
assert(LastTime:lower<=clock last).
{ pose proof(YaP _ _ _ _ AtGate)as Cl;rewrite Run,Guard in Cl;cbn[snd]in Cl;lia. }
assert(Observe:forall s,reached YaM dispatch Yf1 s ->YaW s bs tx msg fence first base ->YoW s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(Yf1,s)=(Some(panSem.Return rv),last) ->YaW ended bs tx msg fence first base/\ YoW ended bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ YLt s ended tx).
{ intros s At Tables Catalog Final.
destruct(Yh3E dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first base CoverBase Md Ev Cells Fr Link start s last lower rv M Base U P Dispatch At Tables Catalog Final LastTime)as(After&Before).
pose proof(eq_trans Return Exit)as Frame.
split;[|split].
- change(YaW(Yj ended)bs tx msg fence first base);now rewrite Frame.
- exact(YesJ last ended bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame Before).
- intros a H0;change(memory(Yj ended)a=memory s a);rewrite Frame;change(memory last a=memory s a).
assert(LN:w2n a<scratchStart/\a<>(msg+n2w 112)%w/\a<>(msg+n2w 120)%w).
{ destruct H0 as[In|Ha].
- destruct(Yh3R s bs tx msg fence first base a 112 Tables In ltac:(lia))as(Low&N1).
destruct(Yh3R s bs tx msg fence first base a 120 Tables In ltac:(lia))as(_&N2);auto.
- destruct(YesU s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a CoverBase Tables Ha)as(Sc&Nm).
split;[lia|split;apply Nm;lia]. }
destruct LN as(Low&N1&N2).
exact(YT9 start dispatch s last lower child msg rv a M Base U P Dispatch Ev Cells Fr Link At Low N1 N2 Final LastTime). }
pose proof WarmGate as(hG&oG&fG&wG&_&_&_&_&TFG&FMG&MFG&_).
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt first);lia).
destruct Cases as[(_& (At&Eval) &Group&Catalog)| (end_arm&key&stop&copied&result&Copied&TxCopied&CopyRun&ArmFrame&Key&Al&Room&WarmCopy&Group&Catalog&Message&Handle& (AfterArm&Eval) &Warm)].
- destruct(Observe gate(reached_trans _ _ _ _ _ _ AtGate At)WarmGate Catalog Eval)as(T1&C1&K1).
exact(conj T1(conj C1(YLu post gate ended tx Fit TxGate K1))).
- destruct(Warm eq_refl)as(warmed&fin&Warmed&WarmRun&FinFrame&Address&WarmTables&Before&TxWarm).
pose proof(reached_trans _ _ _ _ _ _ AtGate(reached_trans _ _ _ _ _ _ Copied Warmed))as AtWarm.
assert(FinTime:lower<=clock fin).
{ pose proof(YaP _ _ _ _ AtWarm)as Cl;rewrite Run,WarmRun in Cl;cbn[snd]in Cl;lia. }
destruct(Yh3k input ctxt s0 k out sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log buf cell directory floor msg fence first base Cell Buf KeyEarly ArrEnd Bound Front Order D Out Sys Active AtWarm U P SysTime FinTime CoverBase(conj WarmTables Before)Address Al Room WarmRun)as(done_&tail&At&Tail&TailFrame&_& (Tables&Code) &TxDone).
pose proof(reached_trans _ _ _ _ _ _ AtWarm At)as AtTail.
set(owns:=Yaj base key stop)in*.
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
destruct(Yh3D dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns(fun b len Own=>or_introl(CoverBase b len Own))Md Ev Cells Fr Link done_ tail AtTail Tables Code Tail)as(AfterTables&AfterCatalog).
pose proof(eq_trans ArmFrame(eq_trans FinFrame TailFrame))as Frame.
assert(TxTail:YLt done_ tail tx).
{ intros a H0.
pose proof(YB8 done_ bs tx msg fence first owns base Cover Tables)as TD.
refine(delegated_result_away dispatch child msg a(memory done_ a)Md Ev Cells Link _ _ done_ _ tail AtTail eq_refl Tail Logic.I).
- intros i Hi;assert(Hle:i+8<=176)by(destruct Hi as[<-|[<-|[<-|[<-|[]]]]];lia).
destruct H0 as[In|Ha];[exact(proj2(Yh3R done_ bs tx msg fence first base a i TD In ltac:(lia)))|].
exact(proj2(YesU done_ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a CoverBase TD Ha)i Hle).
- intros i Hi;assert(Hle:i<=280)by lia.
destruct H0 as[In|Ha];[exact(Yh3Q done_ bs tx msg fence first base child a i TD Fr In Hle)|].
exact(YesV done_ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a child CoverBase TD Ha Fr i Hle). }
destruct(Observe end_arm(reached_trans _ _ _ _ _ _ AtGate AfterArm))as(T1&C1&K1);[| |exact Eval|].
+change(YaW(Yj end_arm)bs tx msg fence first base);rewrite Frame.
exact(YB8 tail bs tx msg fence first owns base Cover AfterTables).
+exact(YesJ tail end_arm bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame AfterCatalog).
+split;[exact T1|split;[exact C1|]].
exact(YLu post gate ended tx Fit TxGate(YLu gate copied ended tx Fit TxCopied(YLu copied warmed ended tx Fit TxWarm(YLu warmed done_ ended tx Fit TxDone(YLu done_ tail ended tx Fit TxTail(YLu tail end_arm ended tx Fit(Yesx tail end_arm tx Frame)K1)))))).
Qed.
End QbqY.
Module QbqZ.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import QacI QxD QaC Qas Qdl Qae QG Qac QQ QN QT QJ Qab Qb4y Qb55 Qb56 Qb57 QbqB QbqE Qb5t Qb5w Qbq9 QbqJ.
Import Parameters.
Import Qavt Qavu QaC Qas Qai QaG Qdg QFJ Qae Qao Qaa Qdl ProtectedGlobal QU QG QQ Qac QN QT QJ Qab.
Import Qb4y Qb5w.
Import words alignment.
Import extra.
Import panLang.
Import Ast.
Import SourceSemantics Parameters.
Import QxD.
Import Qavo QaC Qdl Qas Qai Qab Qac QN QT QJ QQ QG QU Qb55 Qb56 Qb57 QbqB QbqE Qb5t Qb5w QbqJ Qao Qaa Qb4y QbqK Qbq9 QbqN Qavu QbqR Qb5N Qb53.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma Yh3m {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:Yh3Y s t raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns ->Yh3N s t raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns.
Proof.
intros(gate&ended&Here&_&Exit&Name&First&Warm&Guard&Cases).
exists gate,ended;refine(conj Here(conj Exit(conj Name(conj First(conj Warm(conj Guard _)))))).
destruct Cases as[L|(end_arm&key&stop&copied&last&At&_&Tail&End&Addr&Al&Room&Group&Block&Catalog&Slot&Handle&Back&W)];[left;exact L|right].
exists end_arm,key,stop,copied,last.
refine(conj At(conj Tail(conj End(conj Addr(conj Al(conj Room(conj Group(conj Block(conj Catalog(conj Slot(conj Handle(conj Back _)))))))))))).
intro Normal;destruct(W Normal)as(warmed&fin&R&E&Fr&K&T&C&_).
exists warmed,fin;exact(conj R(conj E(conj Fr(conj K(conj T C))))).
Qed.
Theorem Yh3n {F}(s t:state 64 F)rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->Yh3Y s t true rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns -> (YaW t bs tx msg fence first owns/\ YoW t bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\ YLt s t tx.
Proof.
intros Cover M Copy.
split;[exact(Yh3O s t rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns Cover M(Yh3m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Copy))|].
destruct Copy as(gate&ended&Here&TxGate&Exit&Name&First&Warm&Guard&Cases).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
destruct Cases as[(Bad&_)|(end_arm&key&stop&copied&last&At&TxCopied&Tail&End&Addr&Align&Room&Group&Block&Catalog&_&_&Back&_)];[discriminate|].
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
change(evaluate(Yld,copied)=(Some(Exception(strlit "EvmErr")rv),last))in Tail.
pose proof(Yd7J copied last rv(proj1 Mc)Tail)as Data.
pose proof(f_equal fst Data:memory last=memory copied)as Memory.
change(end_arm=ended)in Back;subst end_arm.
pose proof Warm as(hG&oG&fG&wG&_&_&_&_&TFG&FMG&MFG&_).
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt first);lia).
refine(YLu s gate t tx Fit TxGate(YLu gate copied t tx Fit TxCopied(YLu copied last t tx Fit(Yesy copied last tx Memory)_))).
exact(Yesx last t tx(eq_trans Exit End)).
Qed.
Theorem Yh3o {F}(start h t:state 64 F)lower child bs pl rows n bo arr tx log buf cell directory floor msg fence first rv owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->reached QG.entry_call start YkQ h ->lower<=clock h ->YH child ->YF h child ->Ya h(strlit "msg")msg ->YBm h ->YaW h bs tx msg fence first owns ->YoW h bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(YkQ,h)=(Some(panSem.Return rv),t) ->YaW t bs tx msg fence first owns/\ YoW t bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ YLt h t tx.
Proof.
intros Cover M B U P At Time Fr Ev Msg Snap Group Catalog Run.
assert(Reg:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split.
- exact(YeEp start h t lower child bs tx msg fence first owns rv M B U P At Time Fr Ev Msg Snap Reg Group Run).
- destruct(YeEq start h t lower child msg rv Yh3B cleanup_checks_catalog_pair M B U P At Time Fr Ev Msg Snap Run)as(Keys&Words).
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof Group as(hp&old&fresh&warm&Ptr&_&Hi&_&_&_&MsgTop&FirstEnd&_).
assert(Top:Yn t hp)by(unfold Yn;rewrite Keys by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[|intros a[In|Ha];[destruct(Yh3R h bs tx msg fence first owns a 48 Group In ltac:(lia))as(Lo&Ne);exact(Words a Lo Ne)|]].
2:{ destruct(YesU h bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns a Cover Group Ha)as(Sc&Nm).
exact(Words a ltac:(lia)(Nm 48 ltac:(lia))). }
refine(YeuN h t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns Cover Mh Group Catalog Ptr Top Dom Byte(Keys _ ltac:(right;now left)) (Keys _ ltac:(right;right;now left)) (Keys _ ltac:(right;right;right;now left))_).
intros a Older Away;apply Words.
+change(w2n hp<=scratchStart)in Hi;lia.
+intro Eq;subst a;rewrite Yo in Away by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QbqZ.
Module Qbqa.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QavT Qas QfG Qfv QaH Qab QN QT QJ Qavp Qow Qt8.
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
Import QavS Qas QaH Qab QN QT QJ Qbs QbL Qt8.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import QawP Qb55 Qb56 Qb57 Qbq4 QbqB QbqE Qb5t.
  Import Qc4 QbqN QbqY Qb5N.
  Definition fresh_keep_h {F}(sys x:state 64 F)(tx:word 64):=forall m,evaluate(Qc4.fresh_tx_call,sys)=(None,m) ->YLt m x tx.
End Qbqa.
Module Qbqb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QavR QqP Qas Qb2 QLQ QjY QaX QN QT QJ Qab Qt8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import QavS Qb55 Qb56 Qb57.
  Example system_constructor_catalog_globals_keys5:forallb(fun k=>tail_key_check k 6 YHt Yl5) [strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true]=true.
Proof. vm_compute;reflexivity. Qed.
  End Qbqb.
Module Qbqc.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QavR QqP Qas Qb2 QLQ QjY QaX QN QT QJ Qab Qt8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import QavS Qb55 Qb56 Qb57.
  Example system_constructor_catalog_globals_keys5:forallb(fun k=>tail_key_check k 6 YHt Yl5) [strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qb5M Qbqb.
  End Qbqc.
Module Qbqd.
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
Import Qoy QqP QEU Qe3 Qcq Qas Qai1 QHK QjY Qc4 Qy0 Qfn QavP QavQ QaY Qan Qcb QG QN QT QJ Qaf QQ Qac QY Qai QU Qab Qah Qaw Qun Qa9 Qt8 QwB QazU QazX Qag Qa7 QZ Qazh Qayu Qee Qdi Qa0 QaE Qez Qdj QaL QaT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yh guestFn_ext_code_of).
Local Abbreviation Yy5:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of") [Var Local(strlit "target")]Yl5).
Import QavR Qb4x Qb55 Qb56 Qb57 Qb5C.
  Import Qb5F Qb5L Qb5M Qb51 QxO Qat Qc4 Qhp QhG.
  Lemma Yh3p {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:YWu s bs pl rows n bo arr tx log buf cell directory floor ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor.
Proof. intros(hp&sg&rc&zn&A&B& (C&_) &E);exists hp,sg,rc,zn;exact(conj A(conj B(conj C E))). Qed.
Theorem Yh3q input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->Y8K sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists ready last tx log buf directory floor, (w2n log+YP<=w2n tx/\ FLOOKUP(globals ready)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals ready)(strlit "journal_cap")=Some(ValWord(n2w YbO)) /\ (forall i spec,List.nth_error tx_rows i=Some spec ->i<>0%nat ->i<>4%nat ->exists p,w2n tx+72<=w2n p/\Yl ready tx(record_offset spec)=Word p/\ Yep ready p/\Yao ready p 24(n2w 0)) /\ FLOOKUP(globals ready)journal_key=Some(ValWord(n2w 0))) /\ FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ (forall m,evaluate(Qc4.fresh_tx_call,sys)=(None,m) ->forall a,YC tx 72 a \/journal_header m tx a ->memory ready a=memory m a) /\ reached body sys Yl5 ready/\ evaluate(Yl5,ready)=(Some(panSem.Return rv),last) /\ Yj fin=Yj last/\clock fin=clock last/\ lower<=clock ready/\w2n YG<=w2n bs/\Yal bs tx/\w2n arr+128<=floor/\ w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\ Ya3 ready bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YWu ready bs pl rows n bo arr tx log buf cell directory floor/\ system_builder_geometry sys bs tx arr buf floor/\ exists target,Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\memory ready target=memory sys target.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(Yesk start sys fin true lower bo arr pl rows n bs cell rv M Base U P Cut At Run S CellFit)as(mid&tx&log&buf&directory&floor&JournalName&Mid&Fresh&Rest&Time&Prior&ArrFloor&Early&Al&BufFit&Group&Catalog&BufferName).
change(evaluate(Yy5,mid)=(Some(panSem.Return rv),fin))in Rest.
change(reached body sys Yy5 mid)in Mid.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At Mid))as Mm.
destruct(returning_ext_target mid fin rv(proj1 Mm)Rest)as(target&Target).
assert(Origin:Ya sys(strlit "target")target).
{ unfold Ya in*;rewrite(Yig _ _ _ _ Fresh)in Target;exact Target. }
destruct(Ycup input ctxt s0 k sys target D At Origin)as(owner&Bs&Near).
pose proof(proj1(proj1 S))as Stored.
rewrite Stored in Bs;injection Bs as<-.
destruct(Y7b start sys target M Base At Origin)as(prev&nib&Ordered&Nib&Nlo&Sp&_).
assert(Lo:sourceBase<=w2n target)by(assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia).
destruct(Yff _ _ _ _ _ _ _ _ _ _ Mid Rest)as(vs&pc&ls&rt&ev&post&last&Args&Look&Visit&Call&Next&Tail&Frame&Clock).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Target;rewrite Target in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext_body,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(ent:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(ready:=st)in*end.
assert(Addr:Ya ent(strlit "addr")target)by reflexivity.
assert(PostTime:lower<=clock post).
{ pose proof(evaluate_clock _ _ _ _ Tail)as Le;change(clock last<=clock post)in Le;lia. }
destruct(Yo1 input ctxt s0 k out body sys D Out Site)as(owner&B&Sk).
rewrite Stored in B;injection B as<-.
pose proof(Ywd input ctxt s0 k out body sys _ _ D Out Site Stored Sk)as KeyLow.
pose proof Prior as(_&_&_&h&dir&parts&records&zones&keybuf&top&_&_&_&_&_&KeyEarly&_).
assert(TargetLow:88<=w2n target)by(assert(88<=sourceBase)by(vm_compute;discriminate);lia).
assert(FreshWord:memory mid target=memory sys target).
{ assert(FreshSite:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ pose proof At as FreshRoot;change(reached QG.entry_call start(YTB true)sys)in FreshRoot.
rewrite checked_transaction_fresh_prefix in FreshRoot.
eapply reached_child;[exact FreshRoot|apply seq_left_run]. }
pose proof(evaluate_clock _ _ _ _ Fresh)as Earlier.
apply(YeE9 start sys mid lower bs pl rows n bo arr M Base FreshSite U P ltac:(lia) (proj1(proj2(proj2 S)))Fresh).
- exact TargetLow.
- lia. }
assert(TgtB:w2n target+8<=w2n bs)by lia.
pose proof Group as(hM&oM&fM&HM&_&HighM&_&TxM&_).
assert(FitM:w2n tx+72<dimword 64)by(pose proof(w2n_lt hM);lia).
assert(Observed: (Ya3 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YWu post bs pl rows n bo arr tx log buf cell directory floor) /\ (memory post target=memory sys target/\forall a,YC tx 72 a \/journal_header mid tx a ->memory post a=memory mid a)).
{ refine(Yess bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ltac:(lia)input ctxt s0 k out ent post target lower ev(fun st=>memory st target=memory sys target/\forall a,YC tx 72 a \/journal_header mid tx a ->memory st a=memory mid a)D Out(reached_trans _ _ _ _ _ _ Site Visit) (active_catalog_at_frame_pair bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl(conj Group Catalog))ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P(fun x y Keep Seen=>conj(eq_trans(Keep target(or_introl(conj TargetLow TgtB)))(proj1 Seen))(fun a H=>match H with or_introl In=>eq_trans(Keep a(or_intror(or_introl In)))(proj2 Seen a H) |or_intror Ha=>eq_trans(Keep a(or_intror(or_intror(Yesv x mid tx a FitM(fun b B=>proj2 Seen b(or_introl B))Ha))))(proj2 Seen a H)end)) (conj FreshWord(fun a _=>eq_refl))_ Call PostTime).
intros u finish res AtWitness(Tables&_)WTime Witness Seen.
pose proof Tables as(hp&os&fs&Hp&_&High&BsFit&TxFit&BsG&_).
split;[exact(eq_trans(YeEA input ctxt s0 k sys u finish hp target lower res D At(reached_trans _ _ _ _ _ _ Visit AtWitness)Origin Hp ltac:(lia)High U P Witness WTime)(proj1 Seen))|].
intros a0 H0;rewrite<-(proj2 Seen a0 H0).
pose proof(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Visit AtWitness))as WOut.
destruct H0 as[In|Ha];[|exact(Yesu input ctxt s0 k out u finish lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)res D Out WOut Tables ltac:(lia)U P Witness WTime a0(Yesv u mid tx a0 FitM(fun b B=>proj2 Seen b(or_introl B))Ha))].
destruct(YFB input ctxt s0 k out _ u D Out WOut)as(bs' &nib0&Bs' &Nib0&Nfit).
rewrite BsG in Bs';injection Bs' as<-.
pose proof(reached_trans _ _ _ _ _ _ Out WOut)as WRoot.
destruct In as[InL InH].
apply(YkG u finish a0 res(YJ _ _(proj1 M)_ _ WRoot));[|exact Witness].
exact(initialized_witness_word input ctxt s0 k u finish hp nib0 a0 lower res D WRoot Hp High ltac:(lia)Nib0 ltac:(lia)ltac:(lia)U P Witness WTime). }
destruct Observed as(Done&SeenPost&TxPost).
assert(Zero:FLOOKUP(globals ready)journal_key=Some(ValWord(n2w 0))).
{ change(FLOOKUP(globals post)journal_key=Some(ValWord(n2w 0))).
rewrite(YeZQ ent post _(proj1 Mm)Call).
exact(YeZh sys mid(YJ _ _(proj1 M)_ _ At)Fresh). }
assert(FreshSite:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ pose proof At as Root;change(reached QG.entry_call start(YTB true)sys)in Root.
rewrite checked_transaction_fresh_prefix in Root;eapply reached_child;[exact Root|apply seq_left_run]. }
pose proof Group as(groupHeap&groupOld&groupFresh&_&_&_&GroupOrder&_&_&TxName&_).
destruct(YPK start sys mid M Base FreshSite Fresh)as(tx0&stop&_&Begin&Tname&_&_&_&Rows0).
rewrite TxName in Tname;injection Tname as<-.
destruct(YeWF start sys mid M Base FreshSite Fresh)as(key0&tx0&endp&log0&outer0&_&_&_&_&LogOrder&_&_& (Tname&_&_&_&_&_&J0&Cap0&_) &_).
rewrite TxName in Tname;injection Tname as<-.
destruct journal_globals_fixed as[(_&Fixed)_].
assert(Jmid:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log)).
{ rewrite(Yap _ _ Fixed(_,sys)(YJ _ _(proj1 M)_ _ At) (eq_refl:keeps_key(strlit "journal")Ydx Qc4.fresh_tx_call=true)_ _ Fresh);exact JournalName. }
rewrite Jmid in J0.
injection J0 as<-.
exists ready,last,tx,log,buf,directory,floor.
split.
{ split;[exact LogOrder|].
split.
{ change(FLOOKUP(globals post)(strlit "journal")=Some(ValWord log)).
rewrite(YeZP ent post _(strlit "journal") (proj1 Mm)Call ltac:(cbn;tauto)).
exact Jmid. }
split.
{ change(FLOOKUP(globals post)(strlit "journal_cap")=Some(ValWord(n2w YbO))).
rewrite(YeZP ent post _(strlit "journal_cap") (proj1 Mm)Call ltac:(cbn;tauto));exact Cap0. }
split;[|exact Zero].
exact(YeZt bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ltac:(lia)input ctxt s0 k out ent post target lower ev _ stop D Out(reached_trans _ _ _ _ _ _ Site Visit) (YHL bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl(conj Group(Yh3p mid bs pl rows n bo arr tx log buf cell directory floor Catalog)))ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P ltac:(lia)ltac:(rewrite Begin;lia) (Ybo3 mid ent tx _ stop tx_rows eq_refl Rows0)Call PostTime). }
split;[exact JournalName|];split;[intros m Fm a0 In;rewrite Fresh in Fm;injection Fm as<-;exact(TxPost a0 In)|];split;[exact Next|split;[exact Tail|split;[exact Frame|split;[exact Clock|]]]].
assert(T:lower<=clock ready)by(pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Front:w2n YG<=w2n bs)by lia.
assert(Order:Yal bs tx)by(unfold Yal;lia).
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
Import SourceSemantics Parameters.
Import QavR QqP Qcq Qas QaC QEI Qb2 Qa9 Qcb QR6 QLQ QQi QQ5 Qbx QjY QdV QaX Qba QTX QG QN QT QJ QQ Qac QY Qah Qai QU Qab Qae Qaw Qan QaL QZ QahV QdW QbH QaiV Qt8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import QavS Qb4y Qb54 Qb55 Qb56 Qb57 Qb5C.
  Example system_constructor_catalog_globals_keys5:forallb(fun k=>tail_key_check k 6 YHt Yl5) [strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qb5M Qb51 Qae Qc4 Qbqb.
  Import QazR QaE QwB Qdj Qa0 QaT QazQ Qaa Qat Qbqd.
Local Example system_constructor_rollback_globals_h:forallb(fun k=>tail_key_check k 6 YHt Yl5) [journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yh3r input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->Y8K sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists wrapper last msg tx log buf directory floor fence first, (exists address,w2n tx+72<=w2n address/\w2n log+YP<=w2n tx/\ FLOOKUP(globals wrapper)journal_key=Some(ValWord(n2w 0)) /\FLOOKUP(globals wrapper)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals wrapper)(strlit "journal_cap")=Some(ValWord(n2w YbO)) /\ Yl wrapper tx 32=Word address/\Yao wrapper address 24(n2w 0) /\ forall off,List.In off[16;24;48;64] ->exists p,Yl wrapper tx off=Word p/\Yep wrapper p) /\ FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ (forall m,evaluate(Qc4.fresh_tx_call,sys)=(None,m) ->forall a,YC tx 72 a \/journal_header m tx a ->memory wrapper a=memory m a) /\ (forall m,evaluate(Qc4.fresh_tx_call,sys)=(None,m) ->forall a,journal_header m tx a ->w2n a+8<=w2n msg) /\ reached body sys YhS wrapper/\ evaluate(YhS,wrapper)=(Some(panSem.Return rv),last) /\ Yj fin=Yj last/\clock fin=clock last/\ lower<=clock wrapper/\Ya wrapper(strlit "m")msg/\ w2n YG<=w2n bs/\Yal bs tx/\ w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\ Ya3 wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Yc8 wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ YoW wrapper bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yao wrapper msg 152 first/\ system_builder_geometry sys bs tx arr buf floor/\ exists target,Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\ Yl wrapper msg 24=Word target/\memory wrapper target=memory sys target.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Yh3q input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(ready&extlast&tx&log&buf&directory&floor& (LogOrder&Journal&Cap&Headers&Zero) &JournalName&TxReady&Ready&Ext&Exit&Cl&_&Front&KeyOrder&Floor&ArrBuf&Align&BufFit&Group&Catalog&Builder&target&Origin&TargetLow&TargetNear&TargetWord).
pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
destruct(Yd6H YHt Yl5 YhS ready extlast rv returning_system_constructor_path Ext)as(wrapper&last&Route&Wrap&Frames&Times).
pose proof(YdH _ _ _ _ _ Route)as From.
pose proof(reached_trans _ _ _ _ _ _ Ready From)as W.
pose proof(reached_trans _ _ _ _ _ _ At W)as Full.
pose proof Group as(hp&old&fresh&Ptr&A&Hi&BsFit&TxFit&Bs&_).
assert(FitR:w2n tx+72<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(HdHp:forall m,evaluate(Qc4.fresh_tx_call,sys)=(None,m) ->forall a,journal_header m tx a ->w2n a+8<=w2n hp).
{ intros m Fm a0 Ha.
destruct(Yest ready bs pl rows n bo arr tx log(BuilderKeyBuffer buf)a0 Group(Yesv ready m tx a0 FitR(fun b B=>TxReady m Fm b(or_introl B))Ha))as(hp1&Hp1&_&Hi1).
unfold Qae.Yn in Ptr,Hp1;rewrite Ptr in Hp1;injection Hp1 as<-;exact Hi1. }
destruct(Y3y sys ready wrapper hp Ms Mr Ptr Hi Ready Route)as(msg&Name&LowMsg& (next&Hn&Span) &Keep).
pose proof(Yd6L start wrapper next M Base Full Hn)as Aln.
assert(Time:lower<=clock wrapper)by(pose proof(evaluate_clock _ _ _ _ Wrap);lia).
destruct(Ycxw input ctxt s0 k wrapper msg lower D Full U P Time Name)as(first&ak&stop&P1&P2&BaseF&BeforeF&GapF&Cold&Storage).
pose proof(proj1 Storage)as Hs;unfold Yn in Hs;rewrite Hn in Hs;injection Hs as<-.
assert(Dom:memaddrs wrapper=memaddrs ready)by exact(YbJ _ _ _ _ From).
pose proof(QTX.reached_byte_order _ _ _ _ From)as Byte.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true] ->FLOOKUP(globals wrapper)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_catalog_globals_keys5 as Reflected.
rewrite List.forallb_forall in Reflected.
exact(YIS _ _ _ _ _ _ _(proj1 Mr)(Reflected key In)Route). }
pose proof(YesI ready hp bs pl rows n bo arr tx log buf cell directory floor(w2n hp)Catalog Ptr(N.le_refl _))as Before.
destruct(YesW ready wrapper hp next bs pl rows n bo arr tx log buf cell directory floor(w2n hp)Mr Group Before Ptr Hn Aln ltac:(lia)Dom Byte(fun a _ H=>Keep a H)Keys)as(WGroup&WCatalog).
pose proof(Ycy1 ready wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg hp first ak next Group Ptr LowMsg Dom Byte Keep(Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))P1 P2 BaseF BeforeF GapF Cold Storage)as Active.
destruct(YdXe _ _ _ _ body start sys wrapper system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 M)At W)as(parent&Self&Path).
pose proof(Yctp sys parent(proj1 Ms)Self)as<-.
assert(Target:Ya wrapper(strlit "target")target).
{ unfold Ya;rewrite(Ym5 _ _ _ _(strlit "target")_ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 Ms)Path);exact Origin. }
pose proof(YdZS start wrapper msg target lower M Base Full U P Time Name Target)as Address.
assert(Js:forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals wrapper)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_rollback_globals_h as Checks;rewrite List.forallb_forall in Checks.
exact(YIS _ _ _ _ _ _ _(proj1 Mr)(Checks key In)Route). }
assert(Empty:forall i spec,List.nth_error tx_rows i=Some spec ->i<>0%nat ->i<>4%nat ->exists p,w2n tx+72<=w2n p/\Yl wrapper tx(record_offset spec)=Word p/\Yep wrapper p/\Yao wrapper p 24(n2w 0)).
{ intros i spec Ix Nr Nc;destruct(Headers i spec Ix Nr Nc)as(p&Pos&Slot&Root&Count).
pose proof(List.nth_error_In _ _ Ix)as Mem.
destruct(YeZJ ready bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp spec p Group Ptr Mem Slot)as(_&Limit).
assert(KeepField:forall off,off+8<=88 ->Yl wrapper p off=Yl ready p off).
{ intros off H;unfold Yl;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
exists p;split;[exact Pos|split].
- unfold Yl in*;rewrite Keep;[exact Slot|pose proof(YNf spec Mem);rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
- split;[unfold Yep in*;rewrite KeepField by lia;exact Root|split].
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
End Qbqe.
Module Qbqf.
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
Import Qbv QCZ QxA QnS QjV Qd8 Qpl Qul QDX Qgq QaX QaM Qgb Qba Qae Qbs Qb2 QjP QaH QZ QTX QU Qad QN QT QJ Qaf QY Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QavI QwB Qag.
Example wrapper_catalog_globals_keys8:forallb(fun k=>forallb(Qag.entry_ok k YdMK)(functions guestAst)) [strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true;journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.
  Theorem Yh3s {F}(s t:state 64 F)msg ptr packet:code s=Yi ->Ya s(strlit "msg")msg ->YpK s msg ->Yl s msg 24=Word ptr ->sourceBase<=w2n ptr ->evaluate(Ybe,s)=(Some(panSem.Return(ValWord packet)),t) ->exists en mid frame post last stop,reached Ybe s Yco en/\evaluate(Yco,en)=(Some(panSem.Return(ValWord frame)),mid) /\ reached Ybe s Yk1 post/\Yj post=Yj mid/\ Ya post(strlit "out")packet/\evaluate(Yk1,post)=(Some(panSem.Return(ValWord packet)),last) /\ Yj t=Yj last/\Ya en(strlit "msg")msg/\w2n msg+176<=w2n packet/\ table_heap_frame s en packet stop/\w2n packet+96<=w2n stop/\ (forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true;journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key).
Proof.
intros C Msg Region Cell Low Run.
destruct(Yhd _ _ _ _(proj1 YrZ)_ _ _ _ _(reached_root Ybe s)Run)as(route&last&Path&Visit&Slots&E).
pose proof(Y7p _ _ _ _ _ Path)as Steps;change(follows_route Ypo YhK s YdR route)in Steps.
destruct(YR1 s route YdR msg ptr C Msg Region Cell Steps)as(_&Arg&Read&out&Out&Fit).
assert(Ret:ValWord packet=ValWord out).
{ exact(YbQi(strlit "out")YdR ltac:(vm_compute;reflexivity)route last _ out Out E). }
injection Ret as<-.
destruct(YeDd route last packet msg(YJ _ _ C _ _ Visit)Out Arg(Ycz1 route last msg ptr _ Arg Read Low E)E)as(en&mid&frame&post&Enter&Body&EnFrame&Message&At&Frame&Bind&Results).
destruct(Ykr _ _ _ _ _ Path _ _ E)as(z&Full&Final);rewrite Run in Full;injection Full as<-.
destruct(Yzc s t(ValWord packet)C Run)as(base&V&Heap&_);injection V as<-.
destruct Region as(hp&fp&sp&Arena&Ordered&Room).
assert(Eq:hp=packet).
{ pose proof(proj1 Arena)as H;unfold Yn in H;rewrite Heap in H;now injection H. }
subst hp.
destruct(YMQ s route YdR packet fp sp C Arena Ordered Steps)as(Ptrs&Order&Span&Keep).
set(stop:=Yab packet(n2w 96))in*.
pose proof(reached_trans _ _ _ _ _ _ Visit Enter)as Full.
assert(Top:Yn en stop)by(change(Yn(Yj en)stop);rewrite EnFrame;exact(proj1 Ptrs)).
destruct Order as(_&Max&_&_&_&Align&_).
assert(Bound:w2n packet<=w2n stop<=w2n Yy)by(change(w2n stop<=w2n Yy)in Max;lia).
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true;journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key).
{ intros key In;pose proof wrapper_catalog_globals_keys8 as Reflected;rewrite List.forallb_forall in Reflected.
change(FLOOKUP(globals(Yj en))key=FLOOKUP(globals s)key);rewrite EnFrame.
exact(YBi key(Reflected key In)s route YdR packet fp sp C Arena Ordered Steps). }
assert(Layout:table_heap_frame s en packet stop).
{ constructor;try assumption.
- apply Keys;left;reflexivity.
- apply Keys;right;left;reflexivity.
- exact(YbJ _ _ _ _ Full).
- exact(QTX.reached_byte_order _ _ _ _ Full).
- intros a End;change(memory(Yj en)a=memory s a);rewrite EnFrame;exact(Keep a End). }
exists en,mid,frame,post,last,stop.
refine(conj Full(conj Body(conj(reached_trans _ _ _ _ _ _ Visit At) (conj Frame(conj Bind(conj Results(conj Final(conj Message(conj Room(conj Layout(conj Span Keys))))))))))).
Qed.
End Qbqf.
Module Qbqg.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QaX QaH Qbv QjV Qas Qbs Qdl QbU Qacc QaC QZ QU Qab Qac Qaa QQ Qaf QJ.
Open Scope N_scope.
Import Qb4y Qb54 Qb55 Qb56 Qb57 Qbq2.
  Import QavJ Qat Qaa.
  Import Qbqf Q6W.
  Theorem Yh3t {F}(s t:state 64 F)msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns address: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->Ya s(strlit "msg")msg ->YpK s msg ->Yl s msg 24=Word ptr ->sourceBase<=w2n ptr ->YaW s bs tx msg fence first owns ->YoW s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YNC s tx log address ->evaluate(Ybe,s)=(Some(panSem.Return(ValWord packet)),t) ->exists en mid frame stop,YNC en tx log address/\ reached Ybe s Yco en/\evaluate(Yco,en)=(Some(panSem.Return(ValWord frame)),mid) /\ Ya en(strlit "msg")msg/\table_heap_frame s en packet stop/\w2n packet+96<=w2n stop/\ YaW en bs tx msg fence first(Yaj owns packet stop) /\ YoW en bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ (YaW mid bs tx msg fence first(Yaj owns packet stop) ->YoW mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YaW t bs tx msg fence first(Yaj owns packet stop) /\ YoW t bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\ (forall a,YC tx 72 a ->memory t a=memory mid a).
Proof.
intros Cover M Msg Region Cell Low Tables Catalog Old Run.
destruct(Yh3s s t msg ptr packet(proj1 M)Msg Region Cell Low Run)as(en&mid&frame&post&last&stop&At&Body&ResultAt&Post&Out&Result&Final&Message&Room&Layout&Span96&Keys).
pose proof Layout as[Heap Top Align Span Bs Ts Dom Byte Keep].
pose proof(Yph s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(proj2(YesW s en packet stop bs pl rows n bo arr tx log buf cell directory floor(w2n fence)M Group Catalog Heap Top Align Span Dom Byte(fun a _=>Keep a) (fun key In=>Keys key ltac:(cbn in In|-*;tauto))))as Retained.
pose proof(YcyT s en bs tx msg fence first packet stop owns Tables Heap Top Align ltac:(lia)Bs Ts Dom Byte Keep)as Reservation.
exists en,mid,frame,stop;split.
{ exact(YeZK s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet address Group Heap Dom Keep(fun key In=>Keys key ltac:(cbn in In|-*;tauto))Old). }
split;[exact At|split;[exact Body|split;[exact Message|split;[exact Layout|split;[exact Span96|split;[exact Reservation|split;[exact Retained|]]]]]]].
split;cycle 1.
{ intros a(Lo&Hi).
pose proof Tables as(h0&os0&fs0&ws0&H0&_&_&_&TxF&FM&MF&_).
change(memory(Yj t)a=memory mid a);rewrite Final;change(memory last a=memory mid a).
assert(Away:forall i,i<96 ->a<>(packet+n2w i)%w).
{ intros i I E;subst a;rewrite Yo in Hi,Lo by(pose proof(w2n_lt stop);lia);lia. }
rewrite(YeDg post last packet a(ValWord packet)(YJ _ _(proj1 M)_ _ ResultAt)Out Away Result).
change(memory(Yj post)a=memory(Yj mid)a);now rewrite Post. }
intros Mt Mc.
assert(Pt:YaW post bs tx msg fence first(Yaj owns packet stop)).
{ change(YaW(Yj post)bs tx msg fence first(Yaj owns packet stop));rewrite Post;exact Mt. }
pose proof(YesJ mid post bs pl rows n bo arr tx log buf cell directory floor _ Post Mc)as Pc.
pose proof(Yh34 post last packet(ValWord packet)bs pl rows n bo arr tx log buf cell directory floor msg fence first(Yaj owns packet stop)packet(w2n stop-w2n packet) (fun b len Own=>or_introl(Cover b len Own)) (or_intror(conj eq_refl eq_refl)) (N.le_refl _)ltac:(lia) (path_mapped _ _ _ _ M ResultAt)Out Room Pt Pc Result)as(Lt&Lc).
split.
- change(YaW(Yj t)bs tx msg fence first(Yaj owns packet stop));rewrite Final;exact Lt.
- exact(YesJ last t bs pl rows n bo arr tx log buf cell directory floor _ Final Lc).
Qed.
End Qbqg.
Module Qbqh.
Import QnO.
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
Import Qat Qdl QbU QavS QaC Qcq Qas QqK QKv Qnh QDm Qa9 QAw QbV Qbv QaH QfV QcU Qfn Qbe Qan Qcb Qai QaD Qab QU QN QT QJ QQ QG Qac QY Qah Qaw QZ Qbs Qaa QbL QaV QaL Qt8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import QavT Qb4y Qb55 Qb56 Qb57 Qb5C Qbq4.
  Import Qbqb Qc4 Qbs Qae.
  Import Qbqc Qb51.
  Import Qbqe Qbqg Q6W.
Theorem Yh3u input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->Y8K sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first, (exists address,YNC process tx log address) /\ FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ (forall m,evaluate(Qc4.fresh_tx_call,sys)=(None,m) ->forall a,YC tx 72 a \/journal_header m tx a ->memory process a=memory m a) /\ (forall m,evaluate(Qc4.fresh_tx_call,sys)=(None,m) ->forall a,journal_header m tx a ->w2n a+8<=w2n msg) /\ reached body sys Ybe wrapper/\ evaluate(Ybe,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\ reached Ybe wrapper Yco process/\ evaluate(Yco,process)=(Some(panSem.Return(ValWord frame)),mid) /\ reached body sys YeJ before/\ evaluate(YeJ,before)=(Some(panSem.Return rv),last) /\ Yj before=Yj returned/\Yj fin=Yj last/\clock fin=clock last/\ lower<=clock mid/\ YbG process msg/\Ya before(strlit "out")packet/\Ya process(strlit "msg")msg/\Yhv process msg te/\ Yal bs tx/\w2n YG<=w2n bs/\ w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\ Ya3 process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Yc8 process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Ygt process msg bs/\ YoW process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yao process msg 152 first/\ system_builder_geometry sys bs tx arr buf floor/\ (exists target,Ya sys(strlit "target")target/\Yl process msg 24=Word target/\memory process target=memory sys target) /\ exists stop,let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YaW process bs tx msg fence first owns/\ (YaW mid bs tx msg fence first owns ->YoW mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YaW returned bs tx msg fence first owns/\ YoW returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\ (forall a,YC tx 72 a ->memory returned a=memory mid a) /\w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(Yh3r input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(call&end_&msg&tx&log&buf&directory&floor&fence&first& (address&AddrFit&LogFit&FZero&FJ&FCap&FSlot&FLeaf&FRoots) &JournalName&TxW&HdMsg&CallSite&Wrap&Frame&Clock&Time&Msg&Front&Order&Floor&ArrBuf&Align&BufFit&G&Warm&C&First&Builder&target&Target&TargetLow&TargetNear&TargetWord&TargetRead).
pose proof(reached_trans _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
pose proof(Yevk input ctxt s0 k call msg lower D Full U P Time Msg)as WarmCall.
destruct(YJC start call msg lower M Base Full U P Time Msg)as(ptr&Lo&Region&Field).
destruct(Yd25 input ctxt s0 k call msg lower D Full U P Time Msg)as(te&_&Gap&Sized&Link&Zero).
pose proof G as(h&old&fresh&_&_&_&_&_&Bs&_).
pose proof(Yd6U input ctxt s0 k call msg lower bs D Full U P Time Msg Bs)as Inputs.
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(Yff _ _ _ _ _ _ _ _ _ _ CallSite Wrap)as(vs&pc&ls&rt&val&returned&last&Args&Lookup&E&R&Post&Tail&Exit&Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])by(cbn[extra.OPT_MMAP eval];unfold Ya in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as<-.
pose proof(YpH _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
destruct(YfD val Shape)as(packet& ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in*end.
assert(Message:Ya wrapper(strlit "msg")msg)by reflexivity.
set(owns:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
destruct(Yh3t wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns address(fun _ _ Own=>Own)Mw Message Region Field Lo Warm(YesJ call wrapper bs pl rows n bo arr tx log buf cell directory floor _ eq_refl C) (conj AddrFit(conj LogFit(conj FZero(conj FJ(conj FCap(conj FSlot(conj FLeaf FRoots)))))))R)as(process&mid&frame&top&Preserved&Process&Body&Name&Prefix&Span96&Reservation&Pc&Finish&TxKeep).
pose proof(Y7T wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet top G Prefix)as Pg.
assert(TxProcess:forall m,evaluate(Qc4.fresh_tx_call,sys)=(None,m) ->forall a,YC tx 72 a \/journal_header m tx a ->memory process a=memory m a).
{ intros m Fm a0 In.
pose proof G as(h0&old0&fresh0&Ptr0&_&_&_&TxFit0&_).
pose proof(table_heap_before _ _ _ _ Prefix)as Pw.
assert(h0=packet)by(unfold Qae.Yn in Ptr0,Pw;change(FLOOKUP(globals call)(strlit "heap_ptr")=Some(ValWord packet))in Pw;rewrite Ptr0 in Pw;now injection Pw);subst h0.
pose proof Warm as(hW&oW&fW&wW&HW&_&_&_&_&_&MF&FH&_).
assert(hW=packet)by(unfold Qae.Yn in Ptr0,HW;rewrite Ptr0 in HW;now injection HW);subst hW.
assert(Low0:w2n a0+8<=w2n packet)by(destruct In as[In|Ha];[destruct In;lia|pose proof(HdMsg m Fm a0 Ha);lia]).
rewrite(table_older_words _ _ _ _ Prefix a0 Low0).
exact(TxW m Fm a0 In). }
pose proof(YDs wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as W.
pose proof(YQO wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as Fit.
pose proof(Y2Z wrapper process msg bs packet top Inputs Prefix Fit)as Recipients.
assert(FirstAtProcess:Yao process msg 152 first).
{ destruct Prefix as[_ _ _ _ _ _ Domain _ Keep].
destruct First as[DomainOld CellOld];split;[now rewrite Domain|].
unfold Yl in*;rewrite Keep;[exact CellOld|].
rewrite Yo by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTarget:Yl process msg 24=Word target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
unfold Yl in*;rewrite Keep;[exact TargetWord|].
rewrite Yo by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTargetRead:memory process target=memory sys target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
pose proof Warm as(hp&os&fs&ws&_&_&_&BsFit&TxFit&Fence&_).
now rewrite Keep by lia. }
assert(Empty:Yhv process msg te).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
split;[exact Sized|split;[exact Gap|]].
split;unfold Yl in*;rewrite Keep;first[assumption|rewrite Yo by(pose proof(w2n_lt packet);lia);lia]. }
rewrite system_tail_shape in Post,Tail.
destruct(YaE panLang.Skip _ _ _ _ eq_refl Tail)as(before&Skip&Remaining).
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
{ refine(Yr2 wrapper process msg ltac:(pose proof(w2n_lt packet);lia)_ WarmCall).
destruct Prefix as[_ _ _ _ _ _ _ _ KeepPrefix];intros a[Lw Hw];apply KeepPrefix;lia. }
assert(TargetData:exists target,Ya sys(strlit "target")target/\Yl process msg 24=Word target/\ memory process target=memory sys target)by(exists target;exact(conj Target(conj AtTarget AtTargetRead))).
exact(conj(YaT _ _ _)(conj Name(conj Empty(conj Order(conj Front(conj Floor(conj ArrBuf(conj Align(conj BufFit(conj Pg(conj W(conj Recipients(conj Pc(conj FirstAtProcess(conj Builder(conj TargetData(ex_intro _ top(conj Reservation(conj Finish(conj TxKeep(conj Fit Span96))))))))))))))))))))).
Qed.
End Qbqh.
Module Qbqi.
Import QacA QaC Qac9 Qbu Qp4 Qk6 Qaw QBa Qfn QjP Qmm Qbs Qad Qaa Qae QPp.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QfR Qgn Qa6 QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnS Qak Qbv QfB QY QaM QQ QaH QJ Qgb.
Local Opaque Ybe YdR Yk1 evaluate Yi guestAst.
Import QbL Qao QcU QCQ QdR Qj2 Qaf QfG Qeo QY Qah Qai QaH Qf0 Qfv Qab.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import Qnh QxA QaX QZ Qcq QLQ Qa2 Qac QavW.
Local Opaque evaluate Yi.
Local Opaque Ybe YdR Yk1 evaluate Yi guestAst.
Local Opaque Yi guestAst evaluate.
  Definition Y58:=map strlit["bs";"ts";"heap_ptr";"bal_accounts";"bal_idx_accts";"bal_idx_stor";"journal_n";"journal";"journal_cap"].
Example opening_catalog_names_kept_jstor:forallb opening_group_key Y58=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yh3v input ctxt s0 k lower s t frame msg hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->reached QG.entry_call start Yco s ->Ya s(strlit "msg")msg ->w2n msg+176<=scratchStart ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->evaluate(Yco,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->exists after last,reached Yco s YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\ lower<=clock last/\Yj t=Yj last/\(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) /\(Ya after(strlit "child")frame/\Ya after(strlit "msg")msg) /\opened_child_layout after frame/\YmY after frame/\ Yl after frame 112=panSem.Word msg/\(forall a,w2n a<scratchStart ->memory after a=memory s a) /\table_heap_frame s after hp hp/\(forall key,List.In key Y58 ->FLOOKUP(globals after)key=FLOOKUP(globals s)key) /\((forall i,i=152 \/i=160 ->exists tab,Yl s msg i=Word tab/\w2n tab+88<=scratchStart) ->Ydu after frame msg).
Proof.
intros D start Prior Saved Site Msg Sized H Al Hi Run Time;rename frame into child.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Yhd _ _ _ _ process_open_site _ _ _ _ _(reached_root Yco s)Run)as(b&z&Path&At&_&E).
destruct(Ysl _ _ _ _ _ Path _ _ E)as(post&Same&Data);rewrite Run in Same;injection Same as<-.
destruct(Ykr _ _ _ _ _ Path _ _ E)as(post2&Same2&Frame2);rewrite Run in Same2;injection Same2 as<-.
destruct(Yff _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&sh&v&mid&last&A&L&Reach&Body&TailSite&Exec&ReturnFrame&ReturnClock).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root;pose proof(YJ _ _ C _ _ Root)as Cb;pose proof(Yak _ _ _ _ _ _ _ _ _ Cb YbqP L)as ->.
destruct(YfD v(YpH _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(rv& ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Ptr:Ya after(strlit "child")rv)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YbQl 12(strlit "child")_(proj2 child_return_checks)after last _ rv Ptr Exec)as Value;injection Value as<-.
assert(Tick:clock b<>0)by(pose proof(Y0x _ _ _ _ _ _ _ _ E);lia).
assert(Enter:QJ.entry_call b(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]YfN ls sh)by(exists vs;auto).
pose proof(f_equal fst Data:memory t=memory z)as Exit;rewrite(YbSF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body Exec)in Exit.
pose proof(evaluate_clock _ _ _ _ Exec)as Tm.
pose proof(YCv _ _ _ _ TailSite)as Clock;rewrite Run,Exec in Clock;cbn[snd]in Clock;assert(Tl:lower<=clock last)by lia.
destruct(Y17 input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)))as(Packet&Layout).
destruct(Yd24 s b msg Path Msg)as(Bm&Mem).
destruct(YTc input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm))msg Bm Sized)as(Link&Heap).
assert(M:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
assert(CurBound:exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64).
{ set(e:=set_locals ls(dec_clock b))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as AtOpen.
pose proof(YXd e mid _ Body)as Spent.
pose proof(Y59 start e(lower+1)M(Yac _ _ _ D)Prior Saved AtOpen ltac:(unfold after in Tm;cbn[set_var set_locals clock]in Tm;lia))as Arena.
destruct(YH2 e mid _(path_mapped _ _ _ _ M AtOpen)Arena Body Logic.I)as(h&fp&sp& (_&_&S) &_&_&Lo&Bound&ScratchHi&_).
pose proof(proj1(Ybq9 e mid _ Cb Body))as Same.
exists sp;split;[change(FLOOKUP(globals mid)(strlit "cur_cont")=Some(ValWord sp));rewrite Same;exact S|].
change scratchEnd with 2965299200 in ScratchHi;change(dimword 64)with 18446744073709551616;lia. }
pose proof(Y7p _ _ _ _ _ Path)as Steps;change(follows_route[seq_second;seq_second;declaration_tail;declaration_tail]Yco s root_open b)in Steps.
assert(Keys:forall key,List.In key Y58 ->FLOOKUP(globals after)key=FLOOKUP(globals s)key).
{ intros key I;pose proof opening_catalog_names_kept_jstor as Checks;rewrite forallb_forall in Checks;specialize(Checks key I);unfold opening_group_key in Checks;apply Bool.andb_true_iff in Checks as[Prefix Open].
change(FLOOKUP(globals mid)key=FLOOKUP(globals s)key);rewrite(YbN key _(YbK key 10)YfN Open(set_locals ls(dec_clock b))mid _ Cb Body).
exact(YIS _ _ _ _ _ _ _(YJ _ _ C _ _ Site)Prefix Steps). }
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
assert(Tabs:forall i,i=152 \/i=160 ->w2n(Y8(memory b)msg i)+32<=scratchStart).
{ intros i I;destruct(Handles i I)as(q&Slot&Fit);unfold Y8;rewrite Mem;unfold Yl in Slot;rewrite Slot;change(w2n q+32<=scratchStart);lia. }
assert(Slot:Yl b msg 152=Word tab)by(unfold Yl;rewrite Mem;exact Addr).
exact(Yd71 input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm))msg tab Sized Bm Slot Tabs).
Qed.
Lemma Yh3w input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log builder:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->reached QG.entry_call start Yco s ->Ya s(strlit "msg")msg ->Yhv s msg te ->Ya3 s bs pl rows n bo arr tx log builder ->evaluate(Yco,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->exists after last,reached Yco s YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\ Yj t=Yj last/\(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) /\(Ya after(strlit "child")frame/\Ya after(strlit "msg")msg) /\opened_child_layout after frame/\YmY after frame/\ Yl after frame 112=panSem.Word msg/\Yhv after msg te/\Ya3 after bs pl rows n bo arr tx log builder/\exists hp,table_heap_frame s after hp hp/\(forall key,List.In key Y58 ->FLOOKUP(globals after)key=FLOOKUP(globals s)key) /\forall fence first,Yc8 s bs pl rows n bo arr tx log builder msg fence first ->Ydu after frame msg.
Proof.
intros D start Prior Saved Site Msg Fields G Run Time.
pose proof G as(hp&old&fresh&H&Al&Hi&_).
destruct(Yh3v input ctxt s0 k lower s t frame msg hp D Prior Saved Site Msg(proj1 Fields)H Al Hi Run Time)as(after&last&At&Ev&Cut&Exit&Cur&Names&Layout&Packet&Link&Keep&Fr&Keys&Handles).
assert(Env:Yhv after msg te).
{ destruct Fields as(Sized&OrderEnv&Cell&Zero);split;[exact Sized|split;[exact OrderEnv|]].
split;unfold Yl;rewrite Keep;[exact Cell|rewrite Yo by(unfold scratchStart in Sized;change(dimword 64)with 18446744073709551616;lia);lia|exact Zero|rewrite Yo by(pose proof(w2n_lt msg);lia);lia]. }
exists after,last;split;[exact At|split;[exact Ev|split;[exact Exit|split;[exact Cur|split;[exact Names|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact Env|]]]]]]]]].
split;[exact(Y7T s after bs pl rows n bo arr tx log builder hp hp G Fr)|].
exists hp;split;[exact Fr|split;[exact Keys|intros fence first Warm;apply Handles;exact(Yd72 s bs tx msg fence first _ Warm)]].
Qed.
End Qbqi.
Module Qbqj.
Import Base Classical.
Import words.
Import finite_map.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q7e Qdl Qacc Qcq Qas QaL Qaa QaC Qbs Qmm QfG Qeo Qnh Qfv QaH QDm Qb2 Qai Qab QU QZ Qah QN QT QJ QQ QG Qac.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb4y Qb55 Qb56 Qb57 Qb5s QbqB QbqE Qb5t.
  Import Qbqi Q6W.
  Theorem Yh3x input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns address:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->reached QG.entry_call start Yco s ->Ya s(strlit "msg")msg ->Yhv s msg te ->YaW s bs tx msg fence first owns ->Ygt s msg bs ->YoW s bs pl rows n bo arr tx log buf cell directory floor ceiling ->YNC s tx log address ->evaluate(Yco,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->exists after last,YNC after tx log address/\ reached Yco s YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\ Yj t=Yj last/\ (exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) /\ Ya after(strlit "child")frame/\Ya after(strlit "msg")msg/\ opened_child_layout after frame/\YmY after frame/\Yl after frame 112=panSem.Word msg/\ Yhv after msg te/\Ydu after frame msg/\Ygt after msg bs/\ Ya3 after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YaW after bs tx msg fence first owns/\ YoW after bs pl rows n bo arr tx log buf cell directory floor ceiling/\ (Yao s msg 152 first ->Yao after msg 152 first) /\ (forall i,i<=168 ->Yl after msg i=Yl s msg i) /\ (forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
Proof.
intros D start U P Cover Site Name Empty Tables Recipient Catalog Old Run Time.
pose proof(Yph s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(YB8 s bs tx msg fence first owns _ Cover Tables)as Warm.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Yh3w input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)D U P Site Name Empty Group Run Time)as(after&last&At&Body&Exit&Cur& (Child&Message) &Layout&Packet&Field&Env&Active&hp&Frame&Keys&Handles).
pose proof(YQO s after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp Warm Frame)as Fit.
pose proof(Y2Z s after msg bs hp hp Recipient Frame Fit)as Recipients.
assert(Account:FLOOKUP(globals after)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(apply Keys;cbn;tauto).
assert(Index:FLOOKUP(globals after)(Yag false)=FLOOKUP(globals s)(Yag false))by(apply Keys;cbn;tauto).
assert(IndexS:FLOOKUP(globals after)(Yag true)=FLOOKUP(globals s)(Yag true))by(apply Keys;cbn;tauto).
pose proof(YeuG s after hp hp bs pl rows n bo arr tx log buf cell directory floor msg fence first ceiling owns Cover Ms Tables Catalog Frame Account Index IndexS)as Owned.
destruct Frame as[Hp Top Align Span _ _ Domain Byte Keep].
assert(FirstAtChild:Yao s msg 152 first ->Yao after msg 152 first).
{ intros[MappedSlot W];split;[now rewrite Domain|].
unfold Yl in*;rewrite Keep;[exact W|].
rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct Owned as(WarmAfter&Final).
assert(MessageFields:forall i,i<=168 ->Yl after msg i=Yl s msg i).
{ intros i Offset;unfold Yl;apply Keep.
rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(BeforeBlock:forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
{ intros a Early;apply Keep;lia. }
assert(Kept:YNC after tx log address).
{ apply(YeZK s after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp address Group Hp Domain Keep);[|exact Old].
intros key I;apply Keys;cbn in I|-*;tauto. }
exists after,last;split;[exact Kept|];split;[exact At|split;[exact Body|split;[exact Exit|split;[exact Cur|]]]].
exact(conj Child(conj Message(conj Layout(conj Packet(conj Field(conj Env(conj(Handles fence first Warm) (conj Recipients(conj Active(conj WarmAfter(conj Final(conj FirstAtChild(conj MessageFields BeforeBlock))))))))))))).
Qed.
Theorem Yh3y input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns address:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->reached QG.entry_call start Yco s ->Ya s(strlit "msg")msg ->Yhv s msg te ->YaW s bs tx msg fence first owns ->Ygt s msg bs ->YoW s bs pl rows n bo arr tx log buf cell directory floor ceiling ->YNC s tx log address ->evaluate(Yco,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->exists after last,YNC after tx log address/\ reached Yco s YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\ Yj t=Yj last/\ (exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) /\ Ya after(strlit "child")frame/\Ya after(strlit "msg")msg/\ opened_child_layout after frame/\YmY after frame/\Yl after frame 112=panSem.Word msg/\ Yhv after msg te/\Ydu after frame msg/\Ygt after msg bs/\ Ya3 after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YaW after bs tx msg fence first owns/\ YoW after bs pl rows n bo arr tx log buf cell directory floor ceiling/\ (Yao s msg 152 first ->Yao after msg 152 first) /\ (forall i,i<=168 ->Yl after msg i=Yl s msg i) /\ (forall a,w2n a+8<=w2n bs ->memory after a=memory s a) /\ (forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
Proof.
intros D start U P Cover Site Name Empty Tables Recipient Catalog Old Run Time.
destruct(Yh3x input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns address D U P Cover Site Name Empty Tables Recipient Catalog Old Run Time)as(after&last&Kept&At&E&Exit&Cur&Child&Msg&Layout&Packet&Slot&Env&Handle&Inputs&Group&Warm&Scans&Leaf&Fields&Keep).
exists after,last;split;[exact Kept|];split;[exact At|split;[exact E|split;[exact Exit|split;[exact Cur|]]]].
refine(conj Child(conj Msg(conj Layout(conj Packet(conj Slot(conj Env(conj Handle(conj Inputs(conj Group(conj Warm(conj Scans(conj Leaf(conj Fields _))))))))))))).
destruct Tables as(hp&os&fs&ws&_&_&_&L&R&Fence&_);split;[intros a Bound;apply Keep;lia|exact Keep].
Qed.
End Qbqj.
Module Q4f.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem.
Import QET Qdl Qb2 QaC Qas QaG Qbs Qae Qfv QaH QTX Qab Qba QN QT QJ Qaf QQ QG.
Open Scope N_scope.
Local Opaque evaluate.
Import Qb4y Qb5w Qez Qag QG Qcb QJ.
  Theorem Yh3z {F}(after finish final:state 64 F)child bs pl rows n bo arr tx log buf cell directory floor msg fence first owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YC1 false after finish final(ValWord child) ->YF finish child ->mapped finish ->memaddrs finish=memaddrs after ->be finish=be after ->YaW finish bs tx msg fence first owns ->YoW finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->exists launch,reached YaA after prepared launch/\ evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),final) /\ YF launch child/\ YaW launch bs tx msg fence first owns/\ YoW launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\memory launch=memory finish/\globals launch=globals finish.
Proof.
intros Cover(launch&At&Data&Run)Child M Domain Byte Tables Catalog.
pose proof(f_equal fst Data:memory launch=memory finish)as Mem.
pose proof(f_equal snd Data:globals launch=globals finish)as Names.
assert(Dom:memaddrs launch=memaddrs finish)by(rewrite(YbJ _ _ _ _ At);symmetry;exact Domain).
assert(Order:be launch=be finish)by(rewrite(QTX.reached_byte_order _ _ _ _ At);symmetry;exact Byte).
pose proof Tables as(hp&old&fresh&warm&Ptr&Align&High&_).
assert(Top:Yn launch hp)by(unfold Yn;now rewrite Names).
assert(Frame:table_heap_frame finish launch hp hp).
{ constructor;try assumption;try lia;try now rewrite Names.
intros;now rewrite Mem. }
destruct(YeuM finish launch hp hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns Cover M Tables Catalog Frame(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Names) (f_equal(fun g=>FLOOKUP g(Yag false))Names) (f_equal(fun g=>FLOOKUP g(Yag true))Names))as(Warm&Before).
exists launch;split;[exact At|split;[exact Run|split;[unfold YF;now rewrite Names|]]].
exact(conj Warm(conj Before(conj Mem Names))).
Qed.
Lemma YQB {F}(start out x y:state 64 F)p q:code start=Yi ->reached QG.entry_call start Yas out ->reached Yas out p x ->reached Yas out q y ->FLOOKUP(globals x)(strlit "journal")=FLOOKUP(globals y)(strlit "journal") /\FLOOKUP(globals x)(strlit "journal_cap")=FLOOKUP(globals y)(strlit "journal_cap").
Proof.
intros C Out X Y;pose proof(YJ _ _ C _ _ Out)as Co.
destruct journal_globals_fixed as[(_&CJ)(_&CC)].
split.
- rewrite(proj2(Yai _ _ CJ Yas out _ x Co ltac:(vm_compute;reflexivity)X)).
rewrite(proj2(Yai _ _ CJ Yas out _ y Co ltac:(vm_compute;reflexivity)Y));reflexivity.
- rewrite(proj2(Yai _ _ CC Yas out _ x Co ltac:(vm_compute;reflexivity)X)).
rewrite(proj2(Yai _ _ CC Yas out _ y Co ltac:(vm_compute;reflexivity)Y));reflexivity.
Qed.
End Q4f.
Module Qbqk.
Import QbqO QnO.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QavT Qavh Qcq Qas QDm QfG Qfv QhA Qlh QET Qacn Qacm Qaih QZ Qbm Qca QbV Qbv QaH Qa9 Qcb Qai QaD Qab QaV Qah QU QN QT QJ QQ QG Qac QY Qavp QaG Qaw Qba QTX QaC Qdl QbU Q7e QaL Qmm QA0 QkG Qow Qaa Qt8.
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
Import Qdl QbU QavS QaC Qcq Qas Qnh QDm Qa9 QbV Qbv QaH Qan Qcb Qai QaD Qab QU QN QT QJ QQ QG Qac QY Qah Qaw QZ Qbs Qaa QbL QaV QaL Qt8.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import QawP Qb4y Qb55 Qb56 Qb57 Qb5C Qbq3 Qbq4 QbqB QbqE QbqJ Qb5t.
  Import Qc4 QbqN QbqP QbqR QbqY QbqZ Qb5N Qb51.
  Definition fresh_keep_h {F}(sys x:state 64 F)(tx:word 64):=forall m,evaluate(Qc4.fresh_tx_call,sys)=(None,m) ->YLt m x tx.
Import Qbqh Qbqj Q4f Q9E Qoy QaD Qba Q6W Qcb.
Theorem Yh40 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv(Publish:word 64 ->word 64 ->word 64 ->word 64 ->word 64 ->word 64 ->word 64 ->N ->word 64 ->word 64 ->state 64 HostMemory.HostMemory ->state 64 HostMemory.HostMemory ->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->Y8K sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs -> (exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first, (exists address,YNC process tx log address) /\ FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ fresh_keep_h sys process tx/\ (forall m,evaluate(Qc4.fresh_tx_call,sys)=(None,m) ->forall a,journal_header m tx a ->w2n a+8<=w2n msg) /\ reached body sys Ybe wrapper/\ evaluate(Ybe,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\ reached Ybe wrapper Yco process/\ evaluate(Yco,process)=(Some(panSem.Return(ValWord frame)),mid) /\ reached body sys YeJ before/\ evaluate(YeJ,before)=(Some(panSem.Return rv),last) /\ Yj before=Yj returned/\Yj fin=Yj last/\clock fin=clock last/\ lower<=clock mid/\ YbG process msg/\Ya before(strlit "out")packet/\Ya process(strlit "msg")msg/\Yhv process msg te/\ Yal bs tx/\w2n YG<=w2n bs/\ w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\ Ya3 process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Yc8 process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Ygt process msg bs/\ YoW process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yao process msg 152 first/\ system_builder_geometry sys bs tx arr buf floor/\ (exists target,Ya sys(strlit "target")target/\Yl process msg 24=Word target/\memory process target=memory sys target) /\ exists stop,let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YaW process bs tx msg fence first owns/\ Publish tx log buf directory msg fence first floor packet stop mid returned) ->exists after tailfin child msg before last packet tx log buf directory floor fence first target stop address,YNC after tx log address/\fresh_keep_h sys after tx/\ Ya after(strlit "msg")msg/\YbG after msg/\ FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ reached body sys YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),tailfin) /\ reached body sys YeJ before/\Ya before(strlit "out")packet/\ evaluate(YeJ,before)=(Some(panSem.Return rv),last) /\ Yj fin=Yj last/\clock fin=clock last/\ Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\ Yl after msg 24=Word target/\memory after target=memory sys target/\ system_builder_geometry sys bs tx arr buf floor/\ let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(exists mid returned,Yj mid=Yj tailfin/\Yj before=Yj returned/\Publish tx log buf directory msg fence first floor packet stop mid returned) /\ (YC1 false after after tailfin(ValWord child) /\ Ya3 after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YoW after bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ (exists launch,reached YaA after prepared launch/\YGN launch tx log address/\fresh_keep_h sys launch tx/\ evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\ YF launch child/\ YaW launch bs tx msg fence first owns/\ YoW launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ dispatch_startup_fields after launch child msg/\ (Yl launch msg 168=Word(n2w 1) \/memory launch target=memory after target)) \/exists raised dispatch ended val finish post end_ YJQ, (raised=true ->evaluate(preparation,after)=(Some(panSem.Return(ValWord child)),tailfin)) /\ reached YaA after YaM dispatch/\ YoW dispatch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yao dispatch msg 152 first/\ reached YaM dispatch Yxo post/\ evaluate(Yxo,post)=(YdN raised val,end_) /\ Yj ended=Yj end_/\Yj finish=Yj ended/\ YC1 raised after finish tailfin(ValWord child) /\ Ya post(strlit "msg")msg/\FLOOKUP(locals post)(strlit "rcode")=Some YJQ/\ Ya3 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YoW post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\Yao post msg 152 first/\ Ydu post child msg/\ YaW post bs tx msg fence first owns/\ Yh3N post end_ raised val child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns/\ (raised=false ->YaW finish bs tx msg fence first owns/\ YoW finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ exists launch,reached YaA after prepared launch/\YGN launch tx log address/\fresh_keep_h sys launch tx/\ evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\ YF launch child/\ YaW launch bs tx msg fence first owns/\ YoW launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ dispatch_startup_fields after launch child msg/\ (Yl launch msg 168=Word(n2w 1) \/memory launch target=memory after target)) /\ (raised=true ->YaW tailfin bs tx msg fence first owns/\ YoW tailfin bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ YbG tailfin msg/\fresh_keep_h sys tailfin tx)).
Proof.
intros D start Out Site U P Cut Run S CellFit ProcessData.
assert(FreshRun:exists m,evaluate(Qc4.fresh_tx_call,sys)=(None,m)).
{ pose proof Run as R0;change(evaluate(YTB true,sys)=(Some(panSem.Return rv),fin))in R0;rewrite checked_transaction_fresh_prefix in R0.
destruct(YaE Qc4.fresh_tx_call _ _ _ _ eq_refl R0)as(m&Fm&_);exists m;exact Fm. }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct ProcessData as(process&mid&child&msg&te&wrapper&returned&before&last&packet&tx&log&buf&directory&floor&fence&first& (address&PFields) &JournalName&TxP&HdMsg&WSite&Wrap&PSite&Process&Before&Remain&WrapperFrame&Exit&Cl&Time&WarmProcess&Result&Name&Empty&Order&Front&Floor&ArrBuf&Align&BufFit&G&Warm&Inputs&C&First&Builder& (target&Target&TargetWord&TargetRead) &stop&Reservation&Results).
set(owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len H;now left).
pose proof(reached_trans _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached Yas out Yco process)by(exact(reached_trans _ _ _ _ _ _ Site Body)).
assert(Un:YB QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YA QG.entry_call start(lower+1))by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(Yh3y input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns address D Un Pn Cover(reached_trans _ _ _ _ _ _ Out At)Name Empty Reservation Inputs C PFields Process Time)as(after&tailfin&AFields&TailAt&Tail&MidFrame&_&Child&Msg&Layout&_&Link&Env&Handle&Recipient&Ga&Wa&Ca&FirstChild&MessageFields&BeforeBlock&BelowMsg).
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
assert(WarmA:YbG after msg).
{ change(w2n msg+176<=w2n(theWord(Yl after msg 152)) /\w2n(theWord(Yl after msg 152))+88<=w2n(theWord(Yl after msg 160))).
rewrite !MessageFields by lia;exact WarmProcess. }
exists after,tailfin,child,msg,before,last,packet,tx,log,buf,directory,floor,fence,first,target,stop,address;split;[exact AFields|];split;[exact TxAfter|];split;[exact Msg|];split;[exact WarmA|split;[exact JournalName|]].
split;[exact(reached_trans _ _ _ _ _ _ Body TailAt)|split;[exact Tail|split;[exact Before|split;[exact Result|]]]].
split;[exact Remain|split;[exact Exit|split;[exact Cl|]]].
split;[exact Target|split;[exact(proj1 TargetBounds)|split;[exact(proj2 TargetBounds)|split;[exact TargetAtChild|]]]].
split;[now rewrite BeforeBlock by(pose proof(proj2 TargetBounds);lia)|split;[exact Builder|]].
split.
{ exists mid,returned;exact(conj MidFrame(conj WrapperFrame Results)). }
destruct(Yh35 after tailfin child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns Ma Layout Link Env Recipient Handle Cover Wa Ca Tail)as[Skip|(raised&dispatch&ended&val&finish& (Dispatch&Eval&End&Journal&Ev&Field&Recipients&W&Group&Gr&Catalog&FirstDispatch&FinishChild&JournalStable& (depth&Prep&Depth&DepthData&DepthDispatch&DispatchFrame)) &RaisedReturn)].
{ left;split;[exact Skip|split;[exact Ga|split;[exact Ca|]]].
destruct(Yh3z after after tailfin child bs pl rows n bo arr tx log buf cell directory floor msg fence first owns Cover Skip(proj1(proj2 Layout))Ma eq_refl eq_refl Wa Ca)as(launch&AtLaunch&LaunchRun&ActiveChild&Tables&Bound&Memory&LNames).
assert(Fields:dispatch_startup_fields after after child msg).
{ destruct Recipient as(ptr&_&_&To&_&CodeAt&Flag&_).
exact(conj Link(conj Flag(or_intror(eq_trans CodeAt(eq_sym To))))). }
assert(LJ:Yet6 launch log).
{ destruct(YQB start out launch after _ _(proj1 M)Out(reached_trans _ _ _ _ _ _ After AtLaunch)After)as(EJ&EC).
unfold Yet6;rewrite EJ,EC;split;[rewrite LNames;exact AZ|exact(conj AJ AC)]. }
assert(KL:fresh_keep_h sys launch tx)by(intros m Fm a In;rewrite Memory;exact(TxAfter m Fm a In)).
assert(LS:YGN launch tx log address).
{ destruct FreshRun as(m0&Fm0).
exact(Yet7 m0 after launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns address Cover Wa Ga AFields(TxAfter m0 Fm0)(KL m0 Fm0)(YbJ _ _ _ _ AtLaunch)LJ). }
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
assert(DispatchSlots:forall off,off<=168 ->YgG dispatch(child+n2w off)%w).
{ intros off Fits;pose proof(YaP _ _ _ _ TailAt)as TailTime;rewrite Process,Tail in TailTime;cbn[snd]in TailTime.
pose proof(evaluate_clock _ _ _ _ Tail)as TimeAfter.
apply(Yu1 start after depth dispatch lower child _ M(Yac _ _ _ D)Un Pn(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ After Prep))ltac:(lia)Layout Depth DepthData DepthDispatch).
destruct(YtQ child(proj1 Layout))as(High&Low);change scratchEnd with 2965299200 in High.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(DispatchSlots 168(N.le_refl _))as SlotOrder.
destruct(Yh3W input ctxt s0 k out sys dispatch ended raised val child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns D Out(reached_trans _ _ _ _ _ _ After Dispatch)Site AtDispatch ltac:(rewrite Run;exact Cut) (proj1 Layout)Ev Field Recipients W SlotOrder Order ltac:(lia)Front CellFit BufFit KeyEarly ltac:(lia)Cover Gr Catalog(FirstDispatch(FirstChild First))U P Eval DispatchTime)as(post&end_&YJQ&Post&Continue&Return&Message&Code&New&NewCatalog&FirstPost&HandlePost&WarmPost&KeepOrder&TxRecip).
pose proof(path_mapped _ _ _ _ Ma(reached_trans _ _ _ _ _ _ Dispatch Post))as MapPost.
assert(TxPost:fresh_keep_h sys post tx).
{ intros m Fm.
refine(YLu m after post tx Fit(TxAfter m Fm)(YLu after dispatch post tx Fit(Yesy after dispatch tx _)TxRecip)).
rewrite(f_equal(@memory _ _)DispatchFrame:memory dispatch=memory depth),(f_equal fst DepthData:memory depth=memory after);reflexivity. }
pose proof(Yh3Z post end_ raised val child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns Cover MapPost Message(proj1 Layout)HandlePost New NewCatalog FirstPost WarmPost Continue)as Copy.
assert(Finished:raised=false ->YaW finish bs tx msg fence first owns/\ YoW finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ exists launch,reached YaA after prepared launch/\YGN launch tx log address/\fresh_keep_h sys launch tx/\ evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\ YF launch child/\ YaW launch bs tx msg fence first owns/\ YoW launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ dispatch_startup_fields after launch child msg/\ (Yl launch msg 168=Word(n2w 1) \/memory launch target=memory after target)).
{ intro Normal;subst raised.
destruct(Yh3l input ctxt s0 k out sys dispatch ended post end_ lower val child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns CellFit BufFit KeyEarly ltac:(lia)ltac:(lia)Front Order D Out Site AtDispatch Post U P ltac:(rewrite Run;exact Cut)DispatchTime(proj1 Layout)Ev Field Eval Return Cover Copy)as(Tables&Final&TxEnded).
assert(TablesFinish:YaW finish bs tx msg fence first owns).
{ change(YaW(Yj finish)bs tx msg fence first owns).
now rewrite End. }
pose proof(YesJ ended finish bs pl rows n bo arr tx log buf cell directory floor _ End Final)as CatalogFinish.
split;[exact TablesFinish|split;[exact CatalogFinish|]].
pose proof(path_mapped _ _ _ _ Ma Dispatch)as Md.
assert(Mf:mapped finish)by(change(mapped(Yj finish));rewrite End;exact(YI _ _ _ _ Eval Md)).
destruct(evaluate_invariants _ _ _ _ Eval)as(Domain&_&Byte&_).
assert(Dom:memaddrs finish=memaddrs after).
{ change(memaddrs(Yj finish)=memaddrs after);rewrite End;change(memaddrs ended=memaddrs after);rewrite Domain;exact(YbJ _ _ _ _ Dispatch). }
assert(Bytes:be finish=be after).
{ change(be(Yj finish)=be after);rewrite End;change(be ended=be after);rewrite Byte;exact(QTX.reached_byte_order _ _ _ _ Dispatch). }
destruct(Yh3z after finish tailfin child bs pl rows n bo arr tx log buf cell directory floor msg fence first owns Cover Journal FinishChild Mf Dom Bytes TablesFinish CatalogFinish)as(launch&AtLaunch&LaunchRun&ActiveChild&LaunchTables&LaunchCatalog&Memory&LNames).
assert(Cells:Yd9 child).
{ apply Ylw;rewrite<-(proj2 Md);apply(Ycn dispatch child _ Md(proj1 Layout));[lia|reflexivity|lia|reflexivity]. }
pose proof(YB8 dispatch bs tx msg fence first owns _ Cover Gr)as WarmDispatch.
assert(LinkSlot:Yao dispatch child 112 msg).
{ split;[exact(Ycn dispatch child 112 Md(proj1 Layout)ltac:(lia)eq_refl)|exact Field]. }
destruct(Yd8O input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D(reached_trans _ _ _ _ _ _ Out Site)AtDispatch U P ltac:(rewrite Run;exact Cut)Cells(proj1 Layout)LinkSlot W Recipients WarmDispatch Order Front SlotOrder(DispatchSlots 112 ltac:(lia))Eval)as(ChildPtr&Transfer&CodeField).
assert(SameOperand:Yl dispatch msg 104=Yl after msg 24).
{ destruct Recipient as(ptr&_&_&To&_&CodeAt&_).
unfold Yl in*.
rewrite(f_equal(@memory _ _)DispatchFrame:memory dispatch=memory depth), (f_equal fst DepthData:memory depth=memory after).
exact(eq_trans CodeAt(eq_sym To)). }
assert(Fields:dispatch_startup_fields after ended child msg).
{ destruct Recipients as(ptr&_&_&_&_&_&Flag&_).
split;[exact ChildPtr|split;[exact(eq_trans Transfer Flag)|now rewrite<-SameOperand]]. }
assert(LJ:Yet6 launch log).
{ destruct(YQB start out launch after _ _(proj1 M)Out(reached_trans _ _ _ _ _ _ After AtLaunch)After)as(EJ&EC).
unfold Yet6;rewrite EJ,EC;split;[rewrite LNames;change(FLOOKUP(globals finish)(strlit "journal_n")=Some(ValWord(n2w 0)));rewrite JournalStable;exact AZ|exact(conj AJ AC)]. }
assert(KL:fresh_keep_h sys launch tx)by(intros m Fm a H0;rewrite Memory,(f_equal(@memory _ _)End:memory finish=memory ended);exact(YLu m post ended tx Fit(TxPost m Fm)TxEnded a H0)).
assert(LS:YGN launch tx log address).
{ destruct FreshRun as(m0&Fm0).
exact(Yet7 m0 after launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns address Cover Wa Ga AFields(TxAfter m0 Fm0)(KL m0 Fm0)(YbJ _ _ _ _ AtLaunch)LJ). }
exists launch;split;[exact AtLaunch|split;[exact LS|split;[intros m Fm a H0;rewrite Memory,(f_equal(@memory _ _)End:memory finish=memory ended);exact(YLu m post ended tx Fit(TxPost m Fm)TxEnded a H0)|split;[exact LaunchRun|split;[exact ActiveChild|split;[exact LaunchTables|split;[exact LaunchCatalog|]]]]]]].
split.
- unfold dispatch_startup_fields,Yl in*;rewrite Memory,(f_equal(@memory _ _)End:memory finish=memory ended);exact Fields.
- assert(DispatchTarget:Yl dispatch msg 104=Word target)by(now rewrite SameOperand).
pose proof(YdZm input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first target D(reached_trans _ _ _ _ _ _ Out Site)AtDispatch U P ltac:(rewrite Run;exact Cut)Cells(proj1 Layout)LinkSlot W Recipients WarmDispatch Order Front SlotOrder(DispatchSlots 112 ltac:(lia))Eval Target DispatchTarget)as Operand.
unfold Yl in*;rewrite Memory,(f_equal(@memory _ _)End:memory finish=memory ended).
destruct Operand as[Disabled|Preserved];[now left|right].
rewrite Preserved,(f_equal(@memory _ _)DispatchFrame:memory dispatch=memory depth), (f_equal fst DepthData:memory depth=memory after);reflexivity. }
assert(Exceptional:raised=true ->YaW tailfin bs tx msg fence first owns/\ YoW tailfin bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ YbG tailfin msg/\fresh_keep_h sys tailfin tx).
{ intro Exn;subst raised.
destruct(Yh3n post end_ val child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns Cover MapPost Copy)as((Tables&Bound) &TxE).
pose proof(eq_trans End Return)as ToFinish.
destruct Journal as(handler&done_&H&HandlerFrame&Handler&EndTail&Names&Snap).
pose proof(eq_trans HandlerFrame ToFinish)as FromCode.
assert(HandlerGroup:YaW handler bs tx msg fence first owns).
{ change(YaW(Yj handler)bs tx msg fence first owns).
now rewrite FromCode. }
pose proof(YesJ end_ handler bs pl rows n bo arr tx log buf cell directory floor _ FromCode Bound)as HandlerCatalog.
assert(HandlerChild:YF handler child)by(change(YF(Yj handler)child);now rewrite HandlerFrame).
assert(HandlerMsg:Ya handler(strlit "msg")msg)by(unfold Ya;now rewrite Names).
pose proof(reached_trans _ _ _ _ _ _ AtTail H)as AtHandler.
pose proof(YaP _ _ _ _ AtHandler)as Clock;rewrite Run,Handler in Clock;cbn[snd]in Clock.
pose proof(evaluate_clock _ _ _ _ Handler)as BeforeHandler.
destruct(Yh3o start handler done_ lower child bs pl rows n bo arr tx log buf cell directory floor msg fence first(ValWord child)owns Cover M(Yac _ _ _ D)Un Pn(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site AtHandler))ltac:(lia) (proj1 Layout)HandlerChild HandlerMsg(Snap JournalStable)HandlerGroup HandlerCatalog Handler)as(AfterHandler&AfterCatalog&TxH).
split.
- change(YaW(Yj tailfin)bs tx msg fence first owns).
now rewrite EndTail.
- split;[exact(YesJ done_ tailfin bs pl rows n bo arr tx log buf cell directory floor _ EndTail AfterCatalog)|].
split.
{ assert(OrderD:YbG dispatch msg).
{ apply(Yh3T after dispatch msg);[|exact WarmA].
intros i _;unfold Yl;rewrite(f_equal(@memory _ _)DispatchFrame:memory dispatch=memory depth), (f_equal fst DepthData:memory depth=memory after);reflexivity. }
pose proof(Yh3U post end_ val bs tx msg fence first owns MapPost Message WarmPost Continue(KeepOrder OrderD))as OrderE.
assert(OrderH:YbG handler msg).
{ change(YbG(Yj handler)msg);now rewrite FromCode. }
change(YbG(Yj tailfin)msg);rewrite EndTail.
exact(Yh3V start handler done_ lower child msg(ValWord child)bs tx fence first owns M(Yac _ _ _ D)Un Pn(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site AtHandler))ltac:(lia) (proj1 Layout)HandlerChild HandlerMsg(Snap JournalStable)HandlerGroup Handler OrderH). }
intros m Fm;exact(YLu m post tailfin tx Fit(TxPost m Fm)(YLu post end_ tailfin tx Fit TxE(YLu end_ handler tailfin tx Fit(Yesx end_ handler tx FromCode)(YLu handler done_ tailfin tx Fit TxH(Yesx done_ tailfin tx EndTail))))). }
exists raised,dispatch,ended,val,finish,post,end_,YJQ;split;[exact RaisedReturn|].
split;[exact Dispatch|split;[exact Catalog|split;[exact(FirstDispatch(FirstChild First))|]]].
split;[exact Post|split;[exact Continue|split;[exact Return|split;[exact End|split;[exact Journal|]]]]].
split;[exact Message|].
split;[exact Code|].
split;[exact New|].
split;[exact NewCatalog|].
split;[exact FirstPost|].
split;[exact HandlePost|].
split;[exact WarmPost|].
exact(conj(Yh3m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Copy)(conj Finished Exceptional)).
Qed.
End Qbqk.
Module Qbql.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QavM QaX QaH Qbv QjV Qas Qbs Qdl QbU Qacc QaC QZ QU Qab Qac Qaa QQ Qaf QJ.
Open Scope N_scope.
Import Qb4y Qb54 Qb55 Qb56 Qb57 Qbq2.
  Import QavJ Qat Qaa.
  Import Qbqf Q6W.
  Import panProps.
Import finite_map.
Import QavM QKn Qa2 QnS.
  Theorem Yh41 {F}(s t:state 64 F)msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns address: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->Ya s(strlit "msg")msg ->YpK s msg ->Yl s msg 24=Word ptr ->sourceBase<=w2n ptr ->YaW s bs tx msg fence first owns ->YoW s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YNC s tx log address ->evaluate(Ybe,s)=(Some(panSem.Return(ValWord packet)),t) ->exists en mid frame stop,YNC en tx log address/\ reached Ybe s Yco en/\evaluate(Yco,en)=(Some(panSem.Return(ValWord frame)),mid) /\ Ya en(strlit "msg")msg/\table_heap_frame s en packet stop/\ YaW en bs tx msg fence first(Yaj owns packet stop) /\ YoW en bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ (YaW mid bs tx msg fence first(Yaj owns packet stop) ->YoW mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YaW t bs tx msg fence first(Yaj owns packet stop) /\ YoW t bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\ (forall a,YC tx 72 a ->memory t a=memory mid a) /\ memaddrs t=memaddrs mid/\be t=be mid/\(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory mid a) /\ (forall k,List.In k YrY ->FLOOKUP(globals t)k=FLOOKUP(globals mid)k).
Proof.
intros Cover M Msg Region Cell Low Tables Catalog Old Run.
destruct(Yh3s s t msg ptr packet(proj1 M)Msg Region Cell Low Run)as(en&mid&frame&post&last&stop&At&Body&ResultAt&Post&Out&Result&Final&Message&Room&Layout&Span96&Keys).
pose proof Layout as[Heap Top Align Span Bs Ts Dom Byte Keep].
pose proof(Yph s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(proj2(YesW s en packet stop bs pl rows n bo arr tx log buf cell directory floor(w2n fence)M Group Catalog Heap Top Align Span Dom Byte(fun a _=>Keep a) (fun key In=>Keys key ltac:(cbn in In|-*;tauto))))as Retained.
pose proof(YcyT s en bs tx msg fence first packet stop owns Tables Heap Top Align ltac:(lia)Bs Ts Dom Byte Keep)as Reservation.
exists en,mid,frame,stop;split.
{ exact(YeZK s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet address Group Heap Dom Keep(fun key In=>Keys key ltac:(cbn in In|-*;tauto))Old). }
split;[exact At|split;[exact Body|split;[exact Message|split;[exact Layout|split;[exact Reservation|split;[exact Retained|]]]]]].
assert(AllKeep:forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory mid a).
{ intros a Away.
change(memory(Yj t)a=memory mid a);rewrite Final;change(memory last a=memory mid a).
rewrite(YeDg post last packet a(ValWord packet)(YJ _ _(proj1 M)_ _ ResultAt)Out Away Result).
change(memory(Yj post)a=memory(Yj mid)a);now rewrite Post. }
assert(DomT:memaddrs t=memaddrs mid/\be t=be mid).
{ destruct(evaluate_invariants _ _ _ _ Result)as(D1&_&E1&_);split.
- change(memaddrs(Yj t)=memaddrs(Yj mid));rewrite Final;first[rewrite<-Post|rewrite Post];change(memaddrs last=memaddrs post);first[exact D1|exact(eq_sym D1)].
- change(be(Yj t)=be(Yj mid));rewrite Final;first[rewrite<-Post|rewrite Post];change(be last=be post);first[exact E1|exact(eq_sym E1)]. }
assert(KeysT:(forall k,List.In k YrY ->FLOOKUP(globals t)k=FLOOKUP(globals mid)k)).
{ intros k K;pose proof result_catalog_keys as Check;rewrite forallb_forall in Check.
change(FLOOKUP(globals(Yj t))k=FLOOKUP(globals(Yj mid))k);rewrite Final;first[rewrite<-Post|rewrite Post];change(FLOOKUP(globals last)k=FLOOKUP(globals post)k).
exact(YbN k _(YbK k 5)Yk1(Check k K)post last _(YJ _ _(proj1 M)_ _ ResultAt)Result). }
split;cycle 1.
{ split;[|exact(conj(proj1 DomT)(conj(proj2 DomT)(conj AllKeep KeysT)))].
intros a(Lo&Hi).
pose proof Tables as(h0&os0&fs0&ws0&H0&_&_&_&TxF&FM&MF&_).
change(memory(Yj t)a=memory mid a);rewrite Final;change(memory last a=memory mid a).
assert(Away:forall i,i<96 ->a<>(packet+n2w i)%w).
{ intros i I E;subst a;rewrite Yo in Hi,Lo by(pose proof(w2n_lt stop);lia);lia. }
rewrite(YeDg post last packet a(ValWord packet)(YJ _ _(proj1 M)_ _ ResultAt)Out Away Result).
change(memory(Yj post)a=memory(Yj mid)a);now rewrite Post. }
intros Mt Mc.
assert(Pt:YaW post bs tx msg fence first(Yaj owns packet stop)).
{ change(YaW(Yj post)bs tx msg fence first(Yaj owns packet stop));rewrite Post;exact Mt. }
pose proof(YesJ mid post bs pl rows n bo arr tx log buf cell directory floor _ Post Mc)as Pc.
pose proof(Yh34 post last packet(ValWord packet)bs pl rows n bo arr tx log buf cell directory floor msg fence first(Yaj owns packet stop)packet(w2n stop-w2n packet) (fun b len Own=>or_introl(Cover b len Own)) (or_intror(conj eq_refl eq_refl)) (N.le_refl _)ltac:(lia) (path_mapped _ _ _ _ M ResultAt)Out Room Pt Pc Result)as(Lt&Lc).
split.
- change(YaW(Yj t)bs tx msg fence first(Yaj owns packet stop));rewrite Final;exact Lt.
- exact(YesJ last t bs pl rows n bo arr tx log buf cell directory floor _ Final Lc).
Qed.
End Qbql.
Module Qbqm.
Import QnO.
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
Import Qat Qdl QbU QavS QaC Qcq Qas QqK QKv Qnh QDm Qa9 QAw QbV Qbv QaH QfV QcU Qfn Qbe Qan Qcb Qai QaD Qab QU QN QT QJ QQ QG Qac QY Qah Qaw QZ Qbs Qaa QbL QaV QaL Qt8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import QavT Qb4y Qb55 Qb56 Qb57 Qb5C Qbq4.
  Import Qbqb Qc4 Qbs Qae.
  Import Qbqc Qb51.
  Import Qbqe Q6W Qbqh Qbql.
Import finite_map.
Import QKn.
  Theorem Yh42 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->Y8K sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first, (exists address,YNC process tx log address) /\ FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ (forall m,evaluate(Qc4.fresh_tx_call,sys)=(None,m) ->forall a,YC tx 72 a \/journal_header m tx a ->memory process a=memory m a) /\ (forall m,evaluate(Qc4.fresh_tx_call,sys)=(None,m) ->forall a,journal_header m tx a ->w2n a+8<=w2n msg) /\ reached body sys Ybe wrapper/\ evaluate(Ybe,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\ reached Ybe wrapper Yco process/\ evaluate(Yco,process)=(Some(panSem.Return(ValWord frame)),mid) /\ reached body sys YeJ before/\ evaluate(YeJ,before)=(Some(panSem.Return rv),last) /\ Yj before=Yj returned/\Yj fin=Yj last/\clock fin=clock last/\ lower<=clock mid/\ YbG process msg/\Ya before(strlit "out")packet/\Ya process(strlit "msg")msg/\Yhv process msg te/\ Yal bs tx/\w2n YG<=w2n bs/\ w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\ Ya3 process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Yc8 process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Ygt process msg bs/\ YoW process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yao process msg 152 first/\ system_builder_geometry sys bs tx arr buf floor/\ (exists target,Ya sys(strlit "target")target/\Yl process msg 24=Word target/\memory process target=memory sys target) /\ exists stop,let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YaW process bs tx msg fence first owns/\ (YaW mid bs tx msg fence first owns ->YoW mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YaW returned bs tx msg fence first owns/\ YoW returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\ (forall a,YC tx 72 a ->memory returned a=memory mid a) /\ memaddrs returned=memaddrs mid/\be returned=be mid/\(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory returned a=memory mid a) /\ (forall k,List.In k YrY ->FLOOKUP(globals returned)k=FLOOKUP(globals mid)k).
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(Yh3r input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(call&end_&msg&tx&log&buf&directory&floor&fence&first& (address&AddrFit&LogFit&FZero&FJ&FCap&FSlot&FLeaf&FRoots) &JournalName&TxW&HdMsg&CallSite&Wrap&Frame&Clock&Time&Msg&Front&Order&Floor&ArrBuf&Align&BufFit&G&Warm&C&First&Builder&target&Target&TargetLow&TargetNear&TargetWord&TargetRead).
pose proof(reached_trans _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
pose proof(Yevk input ctxt s0 k call msg lower D Full U P Time Msg)as WarmCall.
destruct(YJC start call msg lower M Base Full U P Time Msg)as(ptr&Lo&Region&Field).
destruct(Yd25 input ctxt s0 k call msg lower D Full U P Time Msg)as(te&_&Gap&Sized&Link&Zero).
pose proof G as(h&old&fresh&_&_&_&_&_&Bs&_).
pose proof(Yd6U input ctxt s0 k call msg lower bs D Full U P Time Msg Bs)as Inputs.
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(Yff _ _ _ _ _ _ _ _ _ _ CallSite Wrap)as(vs&pc&ls&rt&val&returned&last&Args&Lookup&E&R&Post&Tail&Exit&Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])by(cbn[extra.OPT_MMAP eval];unfold Ya in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as<-.
pose proof(YpH _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
destruct(YfD val Shape)as(packet& ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in*end.
assert(Message:Ya wrapper(strlit "msg")msg)by reflexivity.
set(owns:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
destruct(Yh41 wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns address(fun _ _ Own=>Own)Mw Message Region Field Lo Warm(YesJ call wrapper bs pl rows n bo arr tx log buf cell directory floor _ eq_refl C) (conj AddrFit(conj LogFit(conj FZero(conj FJ(conj FCap(conj FSlot(conj FLeaf FRoots)))))))R)as(process&mid&frame&top&Preserved&Process&Body&Name&Prefix&Reservation&Pc&Finish&TxKeep&KeepAll).
pose proof(Y7T wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet top G Prefix)as Pg.
assert(TxProcess:forall m,evaluate(Qc4.fresh_tx_call,sys)=(None,m) ->forall a,YC tx 72 a \/journal_header m tx a ->memory process a=memory m a).
{ intros m Fm a0 In.
pose proof G as(h0&old0&fresh0&Ptr0&_&_&_&TxFit0&_).
pose proof(table_heap_before _ _ _ _ Prefix)as Pw.
assert(h0=packet)by(unfold Qae.Yn in Ptr0,Pw;change(FLOOKUP(globals call)(strlit "heap_ptr")=Some(ValWord packet))in Pw;rewrite Ptr0 in Pw;now injection Pw);subst h0.
pose proof Warm as(hW&oW&fW&wW&HW&_&_&_&_&_&MF&FH&_).
assert(hW=packet)by(unfold Qae.Yn in Ptr0,HW;rewrite Ptr0 in HW;now injection HW);subst hW.
assert(Low0:w2n a0+8<=w2n packet)by(destruct In as[In|Ha];[destruct In;lia|pose proof(HdMsg m Fm a0 Ha);lia]).
rewrite(table_older_words _ _ _ _ Prefix a0 Low0).
exact(TxW m Fm a0 In). }
pose proof(YDs wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as W.
pose proof(YQO wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as Fit.
pose proof(Y2Z wrapper process msg bs packet top Inputs Prefix Fit)as Recipients.
assert(FirstAtProcess:Yao process msg 152 first).
{ destruct Prefix as[_ _ _ _ _ _ Domain _ Keep].
destruct First as[DomainOld CellOld];split;[now rewrite Domain|].
unfold Yl in*;rewrite Keep;[exact CellOld|].
rewrite Yo by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTarget:Yl process msg 24=Word target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
unfold Yl in*;rewrite Keep;[exact TargetWord|].
rewrite Yo by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTargetRead:memory process target=memory sys target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
pose proof Warm as(hp&os&fs&ws&_&_&_&BsFit&TxFit&Fence&_).
now rewrite Keep by lia. }
assert(Empty:Yhv process msg te).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
split;[exact Sized|split;[exact Gap|]].
split;unfold Yl in*;rewrite Keep;first[assumption|rewrite Yo by(pose proof(w2n_lt packet);lia);lia]. }
rewrite system_tail_shape in Post,Tail.
destruct(YaE panLang.Skip _ _ _ _ eq_refl Tail)as(before&Skip&Remaining).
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
{ refine(Yr2 wrapper process msg ltac:(pose proof(w2n_lt packet);lia)_ WarmCall).
destruct Prefix as[_ _ _ _ _ _ _ _ KeepPrefix];intros a[Lw Hw];apply KeepPrefix;lia. }
assert(TargetData:exists target,Ya sys(strlit "target")target/\Yl process msg 24=Word target/\ memory process target=memory sys target)by(exists target;exact(conj Target(conj AtTarget AtTargetRead))).
exact(conj(YaT _ _ _)(conj Name(conj Empty(conj Order(conj Front(conj Floor(conj ArrBuf(conj Align(conj BufFit(conj Pg(conj W(conj Recipients(conj Pc(conj FirstAtProcess(conj Builder(conj TargetData(ex_intro _ top(conj Reservation(conj Finish(conj TxKeep KeepAll)))))))))))))))))))).
Qed.
End Qbqm.
Module Qbqn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QavT Qas QfG Qfv QbV QaH Qcb Qai Qab QU QN QT QJ QG Qavp QaC Qdl QbU Qow Qt8.
Open Scope N_scope.
Import Qbqa.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import QawP QawQ Qb4y Qb55 Qb56 Qb57 Qb5C Qbq4 QbqB QbqE Qb5t.
  Import Qat.
  Import Qbqk Qbqh.
Import Qbqm.
Import finite_map.
Import QKn.
  Theorem Yh43 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->Y8K sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists after tailfin child before packet,reached body sys YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),tailfin) /\ reached body sys YeJ before/\Ya before(strlit "out")packet/\ memaddrs before=memaddrs tailfin/\be before=be tailfin/\ (forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) /\ (forall k,List.In k YrY ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k).
Proof.
intros D start Out Site U U2 Cut Run S CellFit.
set(P:=fun(tx log buf directory msg fence first:word 64)(floor:N)(packet stop:word 64)(mid returned:state 64 HostMemory.HostMemory)=>let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(YaW mid bs tx msg fence first owns ->YoW mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YaW returned bs tx msg fence first owns/\ YoW returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\ (forall a,YC tx 72 a ->memory returned a=memory mid a) /\ memaddrs returned=memaddrs mid/\be returned=be mid/\(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory returned a=memory mid a) /\ (forall k,List.In k YrY ->FLOOKUP(globals returned)k=FLOOKUP(globals mid)k)).
destruct(Yh40 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv P D Out Site U U2 Cut Run S CellFit(Yh42 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U U2 Cut Run S CellFit))as(after&tailfin&child&msg&before&last&packet&tx&log&buf&dir&floor&fence&first&target&stop&address&AF&TA&MsgA&WarmA&Journal&A&T&B&OutWord&R&Ef&Cl&Target&Lo&Hi&Op&Saved&Geo& (mid&returned&Mid&Frame&Result&_&Dom&Byte&Keep&KeysR) &Cases).
exists after,tailfin,child,before,packet.
refine(conj A(conj T(conj B(conj OutWord _)))).
split;[|split;[|split]].
- change(memaddrs(Yj before)=memaddrs(Yj tailfin));rewrite Frame,<-Mid;exact Dom.
- change(be(Yj before)=be(Yj tailfin));rewrite Frame,<-Mid;exact Byte.
- intros a0 A0;change(memory(Yj before)a0=memory(Yj tailfin)a0);rewrite Frame,<-Mid;exact(Keep a0 A0).
- intros key K;change(FLOOKUP(globals(Yj before))key=FLOOKUP(globals(Yj tailfin))key);rewrite Frame,<-Mid;exact(KeysR key K).
Qed.
End Qbqn.
Module Q5U.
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
Import QbL QhS QaM QaX.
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
Import QbL QhS QaM QbH Qav Qdy QaX Qbp.
  Import QLe QbV QIS.
  Example inc_closed:forallb(YaF YKu sys_allowed)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Fixpoint inc_check(ds:list lexical_edge)(p:prog 64):bool:=match ds,p with|[],Seq a b=>YKu p&&excludes_site YKu sys_allowed a&&excludes_site YKu sys_allowed b|seq_first::r,Seq a b=>negb(YKu p) &&excludes_site YKu sys_allowed b&&inc_check r a|seq_second::r,Seq a b=>negb(YKu p) &&excludes_site YKu sys_allowed a&&inc_check r b|declaration_tail::r,Dec _ _ _ b=>negb(YKu p) &&inc_check r b|binding_tail::r,DecCall _ _ f _ b=>negb(YKu p) &&sys_allowed f&&inc_check r b|_,_=>false end.
Definition Yh44:=spine_route YKu(Yh guestFn_process_unchecked_system_transaction).
Example inc_route_checked:inc_check Yh44(Yh guestFn_process_unchecked_system_transaction)=true/\ route_distinct Yh44(Yh guestFn_process_unchecked_system_transaction)=true/\YKu YeJ=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yh45 {F} ds:forall p(s w:state 64 F)q,inc_check ds p=true ->code s=Yi ->reached p s q w ->YKu q=true ->follows_route ds p s q w.
Proof.
induction ds as[|d r IH];intros p s w q Chk C R M.
- destruct p;cbn[inc_check]in Chk;try discriminate Chk.
repeat match goal with H:(_&&_)%bool=true|- _=>apply andb_true_iff in H as[?H1 ?H2]end.
destruct(Ya5 _ _ _ _ R)as[(-> & ->)|(a&t&Step&More)];[split;reflexivity|exfalso].
pose proof(YfB _ _ _ _ C Step)as Ct.
inversion Step;subst;match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _|- _=>pose proof(YaU _ _ inc_closed _ _ _ _ Ct Ex R0)as Bad;congruence end.
- destruct(Ya5 _ _ _ _ R)as[(<- & <-)|(a&t&Step&More)].
{ exfalso;destruct d,p;cbn[inc_check]in Chk;try discriminate Chk;apply andb_true_iff in Chk as[Chk _];repeat match type of Chk with(_&&_)%bool=true=>apply andb_true_iff in Chk as[Chk _]end;apply negb_true_iff in Chk;congruence. }
pose proof(YfB _ _ _ _ C Step)as Ct.
destruct d,p;cbn[inc_check]in Chk;try discriminate Chk;repeat match goal with H:(_&&_)%bool=true|- _=>apply andb_true_iff in H as[?H1 ?H2]end;inversion Step;subst;try(exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP _ _ inc_closed _ _ _ _ _ _ C E ltac:(eassumption))as Ex;pose proof(YaU _ _ inc_closed _ _ _ _ Ct Ex More)as Bad;congruence end);try(exfalso;match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _|- _=>pose proof(YaU _ _ inc_closed _ _ _ _ Ct Ex R0)as Bad;congruence end);eexists;eexists;(split;[reflexivity|split;[eassumption|apply IH;[eassumption|exact Ct|exact More|exact M]]]).
Qed.
Theorem YDY {F}(sys w1 w2:state 64 F):code sys=Yi ->reached(Yh guestFn_process_unchecked_system_transaction)sys YeJ w1 ->reached(Yh guestFn_process_unchecked_system_transaction)sys YeJ w2 ->w1=w2.
Proof.
intros C R1 R2;destruct inc_route_checked as(Chk&Dst&Mk).
exact(Yed6 _ _ _ _ _ _ C Dst(Yh45 _ _ _ _ _ Chk C R1 Mk)(Yh45 _ _ _ _ _ Chk C R2 Mk)).
Qed.
End Q5U.
Module Qbqo.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QavT Qas QfG Qfv QbV QaH Qab QU QN QT QJ QY Qavp Qow Qt8.
Open Scope N_scope.
Import Qbqa.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import QawP QawQ Qb55 Qb56 Qb57 Qbq4 QbqB QbqE Qb5t.
    Import Qbqk Qbqh.
Import Qbqm.
Import Q5U QXB Qbo5.
Import finite_map.
Import QKn.
  Theorem Yh46 {F}(sys after tailfin before after2 tailfin2 before2:state 64 F)(child child2 packet packet2:word 64):code sys=Yi ->reached body sys YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),tailfin) ->reached body sys YeJ before ->Ya before(strlit "out")packet ->reached body sys YaA after2 ->evaluate(YaA,after2)=(Some(panSem.Return(ValWord child2)),tailfin2) ->reached body sys YeJ before2 ->Ya before2(strlit "out")packet2 ->memaddrs before2=memaddrs tailfin2 ->be before2=be tailfin2 -> (forall a,(forall i,i<96 ->a<>(packet2+n2w i)%w) ->memory before2 a=memory tailfin2 a) -> (forall k,List.In k YrY ->FLOOKUP(globals before2)k=FLOOKUP(globals tailfin2)k) ->memaddrs before=memaddrs tailfin/\be before=be tailfin/\ (forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) /\ (forall k,List.In k YrY ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k).
Proof.
intros Code A T B O A2 T2 B2 O2 D2 E2 K2 G2.
assert(Ea:after2=after)by exact(YPc sys after2 after Code(reached_trans _ _ _ _ _ _ A2(Yrl after2))(reached_trans _ _ _ _ _ _ A(Yrl after))).
subst after2;rewrite T in T2;injection T2 as Ec Et;subst tailfin2.
assert(Eb:before2=before)by exact(YDY sys before2 before Code B2 B);subst before2.
unfold Ya in O,O2;rewrite O in O2;injection O2 as Ep;subst packet2.
exact(conj D2(conj E2(conj K2 G2))).
Qed.
End Qbqo.
Module QOG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaC QqT Qzh Q7g Qb2 Qas QeN QbU Qbou QzW QCV Qlt QaQ Qat Qau Qae.
Open Scope N_scope.
Import alignment.
Import Parameters.
  Definition Yh47 {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources item:=let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall p k,YdL msg item p k -> (forall b len,YvH s sources b len ->YU b len p k) /\ forall h ix,Yn s h ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq ix)) ->YaD s h ix ->forall b len,YV ix b len ->YU b len p k) /\ Y7 s bs tx msg fence first(YdL msg item) /\ YdZ s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun h ps rs zs=>Ymz X s dir packet h ps rs zs/\ forall p k,YdL msg item p k ->YcL ps rs zs p k).
Lemma Yh48 {F}(s:state 64 F)ws bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources item:let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YkN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->YhB s ws bs pl msg X item ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) -> ((exists p k,YdL msg item p k) ->Yh47 s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item) ->Yh1f s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources.
Proof.
intros owns Loop Data Name Check.
refine(Yh1l s ws bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item Loop Data Name _ _).
- intros b len H;exact(proj1(Check(ex_intro _ b(ex_intro _ len H)))b len H).
- intros Hit;exact(proj2(Check Hit)).
Qed.
End QOG.
Module Qbqp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QqT Qzh Qb2 QzR QU QQ QJ QN Qat Qau QG QlP Qae Qa8 Qad Qct.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Theorem Yh49 {F}(initial s t:state 64 F)hp buf ret bs msg ix ws pl X item:mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial(Yh1 true)s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->sourceBase<=w2n hp ->88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n buf ->w2n buf+64<=w2n msg ->w2n msg+176<=w2n hp ->aligned 3 buf ->Ya s(strlit "kb")buf ->YhB s ws bs pl msg X item ->Yb0 s hp ws item ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yq ix)) ->Yau ix=60 ->YaD s hp ix -> (forall b len,YV ix b len ->w2n bs<=w2n b/\ YU buf 64 b len) ->Yav(YV ix)item ->evaluate(Yh1 true,s)=(Some(panSem.Return ret),t) ->YhB t ws bs pl msg X item/\ (forall top,Yn t top ->w2n hp<=w2n top).
Proof.
intros M Base Root H Al Limit Low L PL B T MH Align K Data Cache Named Size Live Floor Gap Run.
set(Z:=fun(b:word 64)len=>(b=n2w 88/\len=w2n bs-88) \/YdL msg item b len).
assert(Valid:forall b n,Z b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b n[(-> & ->)|(J&_)];[change(w2n(n2w 88:word 64))with 88;lia|].
destruct Cache as(_&_&_&_&Start&_&Str&R).
exact(YhM s hp _ _ _ _ R Start Str b n J). }
assert(Work:forall b n,Z b n ->YU b n buf 64).
{ intros b n[(-> & ->)|(_&A)];[left;change(w2n(n2w 88:word 64))with 88;lia|right;lia]. }
assert(Index:YBn s hp buf Z).
{ exists ix;refine(conj Named(conj Size(conj Live _))).
intros b len c w[[(-> & ->)|(J&_)]|(-> & ->)]S.
- left;change(w2n(n2w 88:word 64))with 88;pose proof(proj1(Floor c w S));lia.
- exact(YCO _ _ Gap b len c w J S).
- exact(proj2(Floor c w S)). }
assert(Entry:YeLz hp buf Z s)by(exists hp;exact(conj H(conj Al(conj(conj(N.le_refl _)Limit)Index)))).
destruct(YeM4 initial(Yh1 true)s hp buf Z M Base Root Valid Work ltac:(lia)ltac:(lia)Align Low s t ret(reached_root _ _)K Entry Run)as(Final&Keep).
split.
2:{ intros top Ptr;destruct Final as(q&Q&_&Grow&_).
unfold Yn in Ptr,Q;rewrite Ptr in Q;injection Q as<-;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Early:forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a).
{ intros a A E;apply(Keep(n2w 88)(w2n bs-88)a);[left;auto|unfold YC;change(w2n(n2w 88:word 64))with 88;lia]. }
destruct Data as(PW&Placed&Slot&Width&Older&Ready&Loc&High).
assert(Dz:YhB s ws bs pl msg Z item).
{ refine(conj PW(conj Placed(conj Slot(conj Width(conj Older(conj Ready(conj Loc _))))))).
intros b len J;now right. }
destruct(Yh1i s t ws bs pl msg Z item L D Byte Keep Early Dz)as(_&New&S1&_&_&R1&_).
exact(conj PW(conj New(conj S1(conj Width(conj Older(conj R1(conj Loc High))))))).
Qed.
End Qbqp.
Module Qbqq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QbpA QbpN QqT Qzh Qat Qae QayL Qct.
Open Scope N_scope.
Lemma Yh4A {F}(s t:state 64 F)ws bs pl msg X item h top:88<=w2n pl ->w2n ws+40<=w2n bs ->Yn s h ->Yn t top ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->YhB s ws bs pl msg X item ->Yb0 s h ws item ->scan_words s t bs msg item ->YhB t ws bs pl msg X item/\Yb0 t top ws item.
Proof.
intros L End Ptr Now G Data Cache(Dom&Byte&Early&Words&Grow).
pose proof Data as(PW&_&_&_&_&_&Loc&High).
split.
- refine(YwY t ws bs pl msg(YdL msg item)X item _(fun b len J _=>High b len J)).
refine(Yh1i s t ws bs pl msg _ item L Dom Byte _ Early(YwY s ws bs pl msg X(YdL msg item)item Data(fun b len J _=>J))).
intros b len a(J&A);exact(Words b len a J A).
- refine(YeMR s t h top ws item Cache(Grow h top Ptr Now)Dom Byte G _).
intros b len a[(-> & ->)|J]C.
+unfold YC in C;apply Early;lia.
+destruct(Loc b len J)as[(P&E)|A].
*unfold YC in C;apply Early;lia.
*exact(Words b len a J A C).
Qed.
End Qbqq.
Module Qbqr.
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
Import Qb2 Qas Qcj QT Qag Qaw Qan Qah Qg0 QQ QcY Qac Qai Q6U Qaq QJ Qab Qcv QY Qau QG Qb9d Qae Qad.
Open Scope N_scope.
Import QbO9 QbX QayC Qbo9 QqT Qb7X Qa8 Qct.
Theorem Yh4B input ctxt s0 k sys s t bs pl msg hp nib lower ret ws item X st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ycu s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yn s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)YaG=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n msg ->w2n msg+176<=w2n hp ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yq st)) ->YaD s hp st ->(forall b len,YV st b len ->w2n bs<=w2n b) ->Ya6 start ws ->Yb0 s hp ws item ->YhB s ws bs pl msg X item ->Yav(YV st)item ->evaluate(Ycu,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists top next,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ FLOOKUP(globals t)(Yag true)=Some(ValWord(Yq st)) /\ YaD t top st/\Yav(YV st)next/\ Yb0 t top ws next/\YhB t ws bs pl msg(Yg3 s t X)next.
Proof.
intros Decl start Sys At U Pair H Al Low Limit Nib NB SB Bs BM MH Named Live Floor Work Ready(PW&Placed&_&_&_&_&Loc&High)Gap Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(YQ guestAst _ s0 Decl)).
pose proof(Yac _ _ _ Decl)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(Yh2 Ycu s t(w2n hp)ret(proj1 Ms)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top&P&Span).
assert(Range:YgH s)by(exists hp;split;[exact H|exact(conj Low(conj Limit Al))]).
destruct(Yw8 QG.entry_call start 0(proj1 M)Base(Ywo start M Base)(Ycu,s)Root eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Al').
unfold Yn in P;rewrite P in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
destruct(YgzU input ctxt s0 k sys s t lower hp ws item ret pl bs msg X Decl Sys At U Pair Work H Ready Bs Limit PW BM MH Placed Loc High Run Time)as(Pt&h&next&Hp&New&Locations&Carry&Updated).
unfold Yn in Hp;rewrite P in Hp;injection Hp as<-.
destruct Live as(BaseSt&W&Wide&Live).
pose proof(YhM s hp _ _ _ _ Live BaseSt Wide)as Bounds.
exists top,next;refine(conj P(conj Al'(conj Span(conj _(conj _(conj(Carry _ Gap Bounds)(conj New _))))))).
- rewrite(Yap _ _(proj1 storage_index_global_closed)(Ycu,s)(proj1 Ms)ltac:(vm_compute;reflexivity)_ _ Run);exact Named.
- refine(conj BaseSt(conj W(conj Wide _))).
refine(Yf8 s t hp top _ _ _(table_lanes st)_ Live(proj1 Span)W eq_refl D Byte _).
pose proof(YDR input ctxt s0 k sys s hp ws item lower _ Decl Sys At U Pair H Limit Work Ready Gap ltac:(rewrite Run;exact Time))as Sites.
intros b len a Part C;pose proof(Bounds b len Part);pose proof(Floor b len Part);pose proof C as(L&E).
apply(Yf3Z input ctxt s0 k sys s t ret nib hp a lower(YV st)Decl Sys At U Pair H Limit Nib ltac:(lia)ltac:(lia));[exists b,len;auto|exact Sites|exact Run|exact Time].
- destruct New as(_&Slot&Width&Older&R).
exact(conj PW(conj Pt(conj Slot(conj Width(conj Older(conj(ex_intro _ top R)(conj Locations Updated))))))).
Qed.
End Qbqr.
Module Qbqs.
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
Import QqT QbpN Qbqp Qbqq Qbqr Qbp9 QbpC QbpA QeD QT Qag Qb7X QU Qaw Qan Qah QboU Qno QQ Qac Qai Q6U QJ QaV QbX Qab QY QN Qat Qau QG Qoq QayL QayE Qae Qd3 Qct.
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
Theorem Yh4C input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X ws item st addr hp rv t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let root:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start root sys ->reached root sys index_body en ->lower<=clock(snd(evaluate(root,sys))) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->FLOOKUP(globals en)Ybw=Some(ValWord buf) ->Ya en(strlit "addr")addr ->YnK en tx addr ->Yh19 en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->YhB en ws bs pl msg X item ->Yn en hp ->Yb0 en hp ws item ->w2n ws+40<=w2n bs ->Ya6 start ws ->evaluate(index_body,en)=(Some(panSem.Return rv),t) ->exists next,YhB t ws bs pl msg(Yg3 en t X)next.
Proof.
intros D start root Sys At Time U Pair Nib Front PL B O A K Align KB Key ArgIx R Data Ptr Cache End Work Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Me.
pose proof(Yac _ _ _ D)as Base.
assert(L:88<=w2n pl)by(change(w2n YG)with 2701132496 in Front;lia).
assert(BM:w2n buf+64<=w2n msg).
{ destruct R as(_&_&_&_&_&_& (_&_&_&_&_&_&_&_&Tf&Fm&_) &_);lia. }
refine(Yh1q en t ws bs pl msg X item addr buf rv Me L ltac:(lia)BM Data Key KB Run _).
intros u last Hit LocalK Ev E Cl.
pose proof(reached_trans _ _ _ _ _ _ Origin Hit)as Root.
assert(Prefix:forall p z h,reached index_body en p z ->Yn z h ->scan_words en z bs msg item ->YhB z ws bs pl msg X item/\Yb0 z h ws item).
{ intros p z h Site H Words.
refine(Yh4A en z ws bs pl msg X item hp h L End Ptr H _ Data Cache Words).
exact(proj2(Yai _ _(proj1 decoder_keeps_ws)index_body en p z(proj1 Me)ltac:(vm_compute;reflexivity)Site)). }
destruct(Yh1J en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item Me Key KB ltac:(lia)K ArgIx R Hit)as[(R1&Words)|(before&mid&val&Seen& (R1&Words) &Mark&Exit)];destruct R1 as(Named&Size&Live&Loc&Gap&Order& (h&os&fs&ws0&H&Al&Lim&Bt&Tf&Fm&Mf&Fh&Bs&_) &_);assert(Low:sourceBase<=w2n h)by(unfold sourceBase;change(w2n YG)with 2701132496 in Front;lia);assert(Floor:forall b len,YV st b len ->w2n bs<=w2n b/\YU buf 64 b len)by(intros b len J;destruct(Order b len(or_introl J))as(A0&_&_&Away);split;[lia|exact Away]).
- destruct(Prefix _ _ _ Hit H Words)as(DataU&CacheU).
destruct(Yh49 start u last h buf rv bs msg st ws pl X item M Base Root H Al Lim Low L PL ltac:(lia)BM ltac:(lia)Align LocalK DataU CacheU Named Size(Live h H)Floor Gap Ev)as(Final&_).
exists item;exact(YwY last ws bs pl msg X _ item Final(fun b len _ J=>or_introl J)).
- destruct(Prefix _ _ _ Seen H Words)as(DataB&CacheB).
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Site.
pose proof(Yka input ctxt s0 k sys Ycu before D Sys Site)as Eq.
pose proof Work as(_&_&_&nib&N&_).
pose proof(Nib nib N).
pose proof(YaP _ _ _ _ Site)as Clock;rewrite Mark in Clock;cbn[snd]in Clock.
destruct(Yh4B input ctxt s0 k sys before mid bs pl msg h nib lower val ws item X st D Sys Site U Pair H Al Low Lim ltac:(now rewrite Eq)ltac:(lia)ltac:(lia)Bs ltac:(lia)ltac:(lia)Named(Live h H) (fun b len J=>proj1(Floor b len J))Work CacheB DataB Gap Mark ltac:(lia))as(top&next&P&Al' &Grow&Name' &Live' &Gap' &WC&DM).
assert(Pu:Yn u top)by(change(Yn(Yj u)top);rewrite Exit;exact P).
assert(Gu:globals u=globals mid)by exact(f_equal(@globals 64 _)Exit);rewrite<-Gu in Name'.
destruct(Yh49 start u last top buf rv bs msg st ws pl(Yg3 before mid X)next M Base Root Pu Al' (proj2 Grow)ltac:(lia)L PL ltac:(lia)BM ltac:(lia)Align LocalK(YQ8 mid u ws bs pl msg _ next L Exit DM)(YxI mid u top ws next Exit WC)Name' Size(QayE.ready_frame mid u top st Exit Live')Floor Gap' Ev)as(Final&G).
exists next;refine(YwY last ws bs pl msg _ _ next Final _).
intros b len _[J|(J&Wide&From&To)];[now left|right].
split;[exact J|split;[exact Wide|split]].
+intros q Q;exact(N.le_trans _ _ _(proj2(proj2(proj2(proj2 Words)))q h Q H)(From h H)).
+intros q Q;apply(N.le_trans _ _ _(To top P));apply G.
change(Yn(Yj last)q);rewrite<-E;exact Q.
Qed.
End Qbqs.
Module Qbqt.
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
Import QqT Qbqs Qbp0 Q7g Qas QT Qbos QJ Qcy QN QcA Qct.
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
Lemma Yh4D {F}(en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item:FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->YhB en ws bs pl msg X item ->Yh1f en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->Yh0u en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item.
Proof.
intros Name(_&_& (_&Slot) &_&_& (h&Live) &_) (w&r&Geometry).
assert(Ready:exists top,Yb0 en top w r).
{ destruct Geometry as[(_&W)|( (top&_&W) &_)];[exists bs|exists top];exact W. }
destruct Ready as(top&N& (_&SlotR) &_&_&R).
rewrite Name in N;injection N as<-.
assert(item=r).
{ apply(Ya9 en h top item r(YaQ _ _ _ Live)(YaQ _ _ _ R)).
rewrite Slot in SlotR;now injection SlotR. }
now subst r.
Qed.
End Qbqt.
Module QUy.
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
Import QaC Qb2 QZ Qbh QVG Q0d Qat Qau Qboq QaT Qae QcA QIN.
Open Scope N_scope.
Import QHd QzW Qxk QlP Qab Qaa QPu QnO QVU.
Lemma Yh4E {F}(s t:state 64 F)msg:Yj t=Yj s ->Ymp s msg ->Ymp t msg.
Proof.
intros E H hp ix P N R.
change(Yn(Yj t)hp)in P;change(YaD(Yj t)hp ix)in R.
change(FLOOKUP(globals(Yj t))(Yag true)=Some(ValWord(Yq ix)))in N.
rewrite E in P,N,R;destruct(H hp ix P N R)as(A&M&W).
split;[change(Yh1W(Yj t)msg ix);rewrite E;exact A|split;[exact M|]].
intros ws q Bind J Q.
change(List.Forall2(YaV(Yj t)msg)message_access_rows ws)in Bind.
rewrite E in Bind;exact(W ws q Bind J(YyS t s hp q(eq_sym E)Q)).
Qed.
Lemma Yh4F {F}(s:state 64 F)msg dir buf:YOG s dir buf ->w2n buf<=w2n msg ->YbG s msg ->Ymp s msg.
Proof.
intros Span B(M&K)hp ix H N R;split;split.
- intros p w S;right;pose proof(Span hp ix H N R p w S);lia.
- intros ws q Bind J p w S;right;pose proof(Span hp ix H N R p w S).
pose proof(YCj s msg ws Bind M K q J);lia.
- intros p w S;right;pose proof(Span hp ix H N R p w S);lia.
- intros ws q Bind J Q b n p w I S;right;pose proof(Span hp ix H N R p w S).
pose proof(YCj s msg ws Bind M K q J);pose proof(YnV s hp q b n Q I);lia.
Qed.
Lemma Yh4G {F}(s t:state 64 F)msg:w2n msg+176<=dimword 64 -> (forall a,YC msg 176 a ->memory t a=memory s a) ->forall spec,List.In spec message_access_rows ->Yl t msg(record_offset spec)=Yl s msg(record_offset spec).
Proof.
intros Fit W spec[<-|[<-|[]]];unfold Yl;apply W;unfold YC;cbn[record_offset];rewrite Yo by lia;lia.
Qed.
Lemma Yh4H {F}(u v:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X:Ycd X u v ->YkN u bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->Ydg u bs tx buf arr msg owns X ->FLOOKUP(globals v)(Yag true)=FLOOKUP(globals u)(Yag true) ->Ymp u msg ->Ymp v msg.
Proof.
intros Keep(Initial&Cov&_&_)(_&_&_&_&Cover)Nt P hp' ix H' G' I'.
destruct Initial as(Runtime&hu&parts&records&zones&o0&f0&ix0&Hu&Dir&B0&T0&G0&Strong&Span&Name&Width&Start&Ready&Rest).
destruct Rest as(_&_&_&_&_&_& (_&_&st&Nx&Size&Rst&Cst) &_).
assert(Eix:ix=st).
{ apply(YG8 u v hu hp' st ix(YaQ u hu st Rst)(YaQ v hp' ix I')).
- rewrite Nt,Nx in G';unfold ValWord in G';congruence.
- intros a C;exact(Keep _ _ a(Cov hu st Hu Nx Rst _ _(or_introl(conj eq_refl eq_refl)))C). }
subst ix.
destruct(P hu st Hu Nx Rst)as((M&W) &_&Whole).
destruct(YAr u bs tx msg fence first hu owns Runtime Hu)as(os&fs&ws&Bl&Tr&Warm&Gr&_).
pose proof Runtime as(h1&o1&f1&w1&Ph1&_&Max&BsFit&TxFit&FM&MF&FH&_).
assert(WordEq:forall a,YC msg 176 a ->memory v a=memory u a).
{ intros a C;destruct(Cover hu os fs ws Hu Bl Tr Warm Gr a(or_intror(or_intror(or_introl C))))as(b&n&Xb&D);exact(Keep b n a Xb D). }
split;split;[exact M| |exact M|].
intros warm q Bind J b len S.
destruct(YeyU u v msg _ _ _ Warm Bind(Yh4G u v msg ltac:(pose proof(w2n_lt h1);lia)WordEq)q J)as(r&I&E).
rewrite E;exact(W ws r Warm I b len S).
intros warm q Bind J Q b len p w Iq S.
destruct(YeyU u v msg _ _ _ Warm Bind(Yh4G u v msg ltac:(pose proof(w2n_lt h1);lia)WordEq)q J)as(r&I&E).
assert(InR:List.In r((os++fs)++ws))by(apply in_or_app;now right).
pose proof(proj1(proj1 Gr r InR))as R.
assert(q=r).
{ apply(YG8 u v hu hp' r q R Q E).
intros a C;destruct(Cover hu os fs ws Hu Bl Tr Warm Gr a(or_intror(or_intror(or_intror(ex_intro _ r(ex_intro _(Yq r)(ex_intro _ 88(conj InR(conj(or_introl(conj eq_refl eq_refl))C)))))))))as(z&k&Jz&D).
exact(Keep z k a Jz D). }
subst q;exact(Whole ws r Warm I R b len p w Iq S).
Qed.
End QUy.
Module Qbqu.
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
Import Qbkj QAV Qbkk QbY2 QbmS Qas QT QdZ QaF Qaa Qao QaG QaE QQ Qbd Qac Qcn Qaq QJ QaV Qab QN SiteTracker.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi dispatcher guestAst.
Section Layout.
Context {F:Type}(s:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:state 64 F=>Yof s x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Definition Yh4I main(start:state 64 F)lower ws:Prop:=forall h site f args x body ls rt v z,reached main start opcode h ->Yj h=Yj s ->List.In f YOo ->lreach opcode h site x ->YN site f args ->Step x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yr8 x z ws bs.
Theorem Yh4J main(start t:state 64 F)lower ev rec ws:mapped start ->Ya7 s ev rec ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->w2n bs<=scratchStart ->lower<=clock(snd(evaluate(main,start))) ->YgsQ s bs pl rows n bo arr tx log buf address msg fence first lo kb main start lower ->Yh4I main start lower ws ->evaluate(Yz,s)=(None,t) ->Yr8 s t ws bs.
Proof.
intros Map Live Site Fetch Fe Gap Lo Roof Time Writers Keep Call q Lq Hq.
pose proof(path_mapped _ _ _ _ Map Site)as M.
assert(Outside:Ye9 ev rec q).
{ pose proof Fe as(Base&End&_).
change(w2n ev+280<=2965299200)in End.
split;[intros i I Eq|intro Eq];apply(f_equal w2n)in Eq;rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;try cbn in I;lia); [cbn in I|];lia. }
refine(proj2(YgPJ 255(or_intror(or_introl eq_refl))main start s t ev rec q Live Site Fetch M Fe Gap Outside _ Call)).
intros h y r Hit Eq Run Good.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Hit))as End;rewrite Run in End.
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1 Live)).
set(P:=fun x:state 64 F=>Step x/\memory x q=memory s q).
enough(Done:P y)by exact(proj2 Done).
refine(YgPr h y ev P r lower(path_mapped _ _ _ _ Map Hit)Ev Fe _ _ _ Run Good End).
- intros x z _ Move(Old&Q);split.
+exact(YgsP s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z Move Old).
+exact(eq_trans(proj2(proj2(proj2 Move))q ltac:(lia))Q).
- intros site f args x p ls rt v z Name At Here(Old&Q)En Eval Bound;split.
+exact(Writers h site f args x p ls rt v z Hit Eq Name At Here Old En Eval Bound).
+exact(eq_trans(Keep h site f args x p ls rt v z Hit Eq Name At Here Old En Eval Bound q Lq Hq)Q).
- split;[|exact(f_equal(fun x:state 64 F=>memory x q)Eq)].
apply(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s h Eq).
intros w item L _ _ Rows Cache;exact(conj Rows Cache).
Qed.
End Layout.
End Qbqu.
Module Qbqv.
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
Import QcD Qnd Qbkj QblF Qhc Qb8R Qfg QbWX Qbfu QDp Qas QT Qan QaF QaG Qzy QaE Qos QQ QaH Qai QJ QY QN QG QbTj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yh4K {F}(s t:state 64 F)bs:=forall ws item,Yaz s ws item ->Ych s ws bs ->Ych t ws bs.
Theorem Yh4L input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yvk start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->eval s Yaq=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->Ysd msg tx s ->Ye2 bs tx msg fence first s ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->Yh4K s t bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders(Loc&Marks&_)Good Keep Layout.
destruct(YYz start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfP input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(YgtN s bs pl rows n bo arr tx log buf address msg fence first lo kb input ctxt s0 k sys t lower root stack ev rec tail l aa ak D Root Site U P Time Floor Before After Orders Marks Good Layout(conj N(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj(proj1(proj1 X))L)Ix))) (Loc ev E)Order Fetch Call)as Step.
destruct(Y9Z s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Good E)as(ws&item&items&Placed&Gap0&Common&Prefix).
destruct(Step ws item items Placed Gap0 Common Prefix)as(PostRows&PostCache).
destruct Layout as(w&row&_&Work&PW&_&Position&Original&_).
destruct(live_cache_unique s ws item w row(proj1 Prefix)(proj1 Original))as(-> & ->).
exists ws,item,items;exact(conj Work(conj PW(conj(Keep ws item(proj1 Prefix)Placed) (conj Position(conj PostCache(conj(proj1 Gap0)PostRows)))))).
Qed.
End Qbqv.
Module Qbqw.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjc Qbkl Qbqu Qbkj QblE QblB Qbkm Qbl4 Qbqv Qbkn Qb8R Qfg QbWX Qyu QdA QDp Qro Qas QZ QT Qe0 Qan QaF Qah QaE QQ Qa9 Qbz Qac Qai QJ QbX QN QG.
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
Local Abbreviation Step:=(fun x:S=>Yof s x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Theorem Yh4M input ctxt s0 k sys t lower root stack ev rec tail l a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ysd msg tx s ->Ygm s tx ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcC bs tx msg fence first s ev ->Yal bs tx ->eval s Yaq=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) -> (forall ws,88<=w2n ws ->w2n ws+40<=w2n bs ->Ya6 start ws ->Yh4I s bs pl rows n bo arr tx log buf address msg fence first lo kb main sys lower ws) ->Yh4K s t bs.
Proof.
intros D start main Sys Site U P Time Floor Before After Orders Marks Packet Layout B Loc Order Fetch Run Band ws item Live Placed.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Sys)as M.
destruct(YaL _ _ _(proj1 B))as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1(proj2 B))))as St.
pose proof Layout as(w&row&_&Work&_&_&_&Prefix&_).
destruct(live_cache_unique s ws item w row Live(proj1 Prefix))as(-> & ->).
apply(Yhn s t ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
assert(Bounds:88<=w2n ws/\w2n ws+40<=w2n bs).
{ destruct Live as(hp&_&_&_&Base&_& (_&Sl) &_&A&_).
destruct Placed as(u&v&_&tab&_&_&_&_&SlotWs&Bound&_).
unfold Yl in Sl;rewrite SlotWs in Sl;injection Sl as Id;rewrite Id in Bound.
change sourceBase with 2701131776 in Base;lia. }
assert(Roof:w2n bs<=scratchStart).
{ destruct Prefix as(_&_&_&h&old&fresh&warm& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
change(w2n h<=scratchStart)in Max;lia. }
intros q Lq Hq.
refine(Yh4J s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After main sys t lower ev rec ws M(proj1 St)Site Fetch Fr Gap(YcS s ev rec St)Roof Time _(Band ws(proj1 Bounds)(proj2 Bounds)Work)Run q ltac:(lia)Hq).
intros h site f args x body ls rt v z Hit Eq Name At Here Old En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Ygq s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
destruct(YfyU start s bs pl rows n bo arr tx log buf address msg fence first lo kb Layout(proj1(proj2(proj2(proj2 B))))Orders Marks)as(Init&Journal).
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exact(YgsV s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After h x z root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Old).
- exact(YgsT input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh At Here En Call Old).
- exact(YgsU input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh Eq Loc Order At Here En Call Bound Old).
- exact(YgtB input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old).
- exact(YgtJ input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old).
- exact(YgtM input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Orders Marks Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old).
Qed.
End Sites.
End Qbqw.
Module Qbqx.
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
Import Qjc Qbkj QbYR QbmS Qas QZ QT QU Qcl Qaa QaE QQ Qbz Qac Qbm Qaq QJ Qcy QkQ QN Qat Qau SiteTracker Qbmx Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.
Import alignment.
Section Warm.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:state 64 F=>Yof o x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Lemma Yh4N ws(h x z:state 64 F)root stack ev rec tail l a b site args body ls rt v:mapped h ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->lreach opcode h site x ->YN site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->88<=w2n ws ->w2n ws+40<=w2n bs ->Yr8 x z ws bs.
Proof.
intros M B At Here En Run Low End.
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Ygq o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)as(N&Ix&LF&LH).
destruct(YaL _ _ _ N)as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YyR y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yl y ev 168=Word(Yq a))by(rewrite TA;apply Ybt).
assert(S152:Yl y msg 152=Word(Yq a))by(rewrite TA,(proj1 Links);apply Ybt).
assert(Key:Ya y(strlit "addr")(ev+n2w 240)%w)by reflexivity.
pose proof Lay as(_&_&_&BT&TF&FM&MF&FH&_&_&_&_&Warm&Gr&_).
inversion Warm as[|spec peer specs peers Pair Rest];subst warm.
pose proof Pair as((_&Slot) &_).
change(Yl y msg 152=Word(Yq peer))in Slot.
assert(I:List.In peer((old++fresh)++(peer::peers))).
{ apply in_or_app;right;now left. }
rewrite S152 in Slot;injection Slot as Eq.
pose proof(Ya9 y hp hp a peer(proj1 Row)(proj1(proj1 Gr _ I))Eq)as Id.
subst peer.
assert(Away:Yav(fun c len=>c=(n2w 88:word 64) /\len=w2n bs+80-88)a).
{ intros c len d n0(-> & ->)Seg;refine(proj2(proj1 Gr _ I)_ _ _ _ _ Seg).
left;left;right;right;right;right;right;split;reflexivity. }
intros q L U.
refine(YgxB y z ev hp a _ v(n2w 88)(w2n bs+80-88)Mx Act(conj(Ycn y ev 168 Mx Fr ltac:(lia)eq_refl)S168)Key(proj1 Row)Hp Lim Run ltac:(now change(w2n(n2w 88:word 64))with 88)ltac:(lia)ltac:(change(w2n(n2w 88:word 64))with 88;lia) (proj1(YfK _ _)Away _ _(conj eq_refl eq_refl))q _).
unfold YC;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Warm.
End Qbqx.
Module Qbqy.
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
Import QBJ Qjc Qbkj QzY QGb QFW QdA Qb3 QbmS QDp QbnI Qh1 Qf7 Qez Qas QT Qag QU Qaw Qan QaF QaW Qah Qa7 Qm2 QaE QwL Qcg Qbg QQ Qa9 Qac Qai Qdh Qaf Qaq QsE QJ QbX Qab Qaj QY QN Qdf SiteTracker QG Qay Qby.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem Yh4O ws input ctxt s0 k sys origin address lo kb lower en v t bs pl rows n bo arr tx log buf msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Step:=fun y=>Yof origin y bs pl rows n bo arr tx log buf address msg fence first lo kb in reached QG.entry_call start main sys ->reached main sys move en ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return v),t) ->lower<=clock t ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Yct bs tx msg fence first en sender ->YcG bs recipient ->88<=w2n ws ->w2n ws+40<=w2n bs ->Ya6 start ws ->Yr8 en t ws bs.
Proof.
intros D start main builder Step Sys Site Layout U P Whole Cut Live Journal Sender Recipient SR RR Low Top Work.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0087.QsE.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Good move_initialized Pro)as(q&st&Q&Init&Path).
pose proof(Yc3 Yea _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YJ _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YA3 input ctxt s0 k st move en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yai _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YFw input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(YzB start st M(Yac _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YD block))by(apply YlI;lia).
assert(Order:Yal block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YD block)))by(rewrite(proj2(Yai _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yai _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)))by(rewrite(proj2(Yai _ _ CK _ _ _ _ C CapStable Path));exact Cap).
exact(proj2(proj2(Ygxs ws sys input ctxt s0 k en t v lower block pl rows n bo arr tx j builder msg fence first sender recipient D Sys Site Low Top Work Live U P Whole Cut Sponge Sender Recipient SR(or_introl RR)Order Buf Before BeforeTx Log Cap0))).
Qed.
Theorem Yh4P ws input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Step:=fun y=>Yof s y bs pl rows n bo arr tx log buf address msg fence first lo kb in storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcC bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yj h=Yj s ->lreach opcode h site x ->YN site(strlit "move_ether")args ->QJ.entry_call x(strlit "move_ether")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->88<=w2n ws ->w2n ws+40<=w2n bs ->Ya6 boot ws ->Yr8 x z ws bs.
Proof.
intros D boot main builder Step Layout Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Low Top Work.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yef s h bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)as Ih.
destruct(Ygnn input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower D Sys Hit U P Mh Eq(Ygq s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)Loc Floor Order Time Ih At Here)as(Ix&key&Sender&SR&Recipient&RR& ->).
pose proof(Yaa _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(YeX _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")Ydx opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(Yai _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 Mh)Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
exact(Yh4O ws input ctxt initial k start s address lo kb lower y v z bs pl rows n bo arr tx log buf msg fence first key(ev+n2w 240)%w D Sys(reached_trans _ _ _ _ _ _ Hit Into)Layout U P Call Bound(Yef x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)Jx eq_refl eq_refl(YgL x y bs tx msg fence first key(Ya4 x y bs tx msg fence first eq_refl)SR)RR Low Top Work).
Qed.
End Qbqy.
Module Qbqz.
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
Import Qjc Qbkj QAV QbZ1 Qbl6 QbXE QbYJ QbWX Qbi9 QdA QbmS QDp Qh1 Qas QZ QT Qag Qck Qan QaF QfC QaG Qah QaE QQ Qa9 Qbz Qac Qai Qaq QJ Qab QY QN Qdf SiteTracker QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem Yh4Q ws input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Step:=fun y=>Yof s y bs pl rows n bo arr tx log buf address msg fence first lo kb in storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcC bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yj h=Yj s ->lreach opcode h site x ->YN site(strlit "emit_transfer_log")args ->QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step x ->Yr8 x z ws bs.
Proof.
intros D boot main builder Step Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcF s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaL _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(YLc input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDT h x site args At Here))as Prefix.
assert(Slot:Yl s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YG9 s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yaa _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeX _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(Yai _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yv8 Trail))Eh)as Ex.
destruct En as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(Y9Z s bs pl rows n bo arr tx log buf address msg fence first lo boot ev kb Layout Good Ev)as(w&item&L0&Placed&Gap0&Seed&Pref0).
destruct(Old w item L0 Placed Gap0 Seed Pref0)as(_&_&_&_&hp&old&fresh&warm& (H&_&Max&BT&TF&FM&MF&FH&_) &_).
intros q Low Top.
refine(Y1q input ctxt initial k y z ev hp v q D M0(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Into))Fr Ex H Max ltac:(lia)_ Call).
refine(YgtD s y ev rec l q Packet Fr Slot Header _ _).
- change(w2n hp<=scratchStart)in Max;lia.
- intros data cap Data Size Small Heap.
destruct(proj1(proj1 Good)ev Ev l data cap Slot Data Size Small Heap)as(Above&_);left;lia.
Qed.
End Qbqz.
Module Qbr0.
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
Import Qjc QbY9 QbZ5 QbZ2 Qbkh Qbkj QAV QbZ1 Qbl5 QbYJ Qb8R QbWX QbiD Qbi9 QbiB QdA Qb3 QbiH QbmS QDp Qro Qh1 Qey Qas Qcj QZ QT Qag QG3 Qck Qan QaF Qao QfC QaG Qah QaE QzL QQ QjA Qa9 Qbz Qac Qai Qbm Qaq QJ Qab QeC QY Qnl QN Qdf SiteTracker QG Qc2 QiF Qae Qak.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem Yh4R {F} ws(start s h x t:state 64 F)pl rows n bo arr log buf address lo kb ev rec tail bs tx msg fence first hp site args body ls rt ret:let Q:=fun u=>Yof s u bs pl rows n bo arr tx log buf address msg fence first lo kb in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->YF s ev ->Ycb s x bs tx msg fence first ->Q x ->mapped h ->YF h ev ->YH ev ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yn s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->YcF s ev rec ->covered_step s x tx msg ->memaddrs x=memaddrs s -> (forall tab,Yl s ev 136=Word tab ->forall a,Yy3 s tab ev a ->memory x a=memory s a) ->YgH x ->lreach opcode h site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->Yr8 x t ws bs.
Proof.
intros Q Before After Layout Packet Es Pres Old M Ev Fr Res H Msg Tx(tab&ok&on&oo&oc&size&stride&Pub&R&Order&_&BoundRec&_)Step Dom Keep Heap At Here(vs&Args&Look&Tick)Run.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(YpE _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Yv8 At))Ev)as Eu.
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mu)setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(Y2N _ _ _ Look)as(d&key&val& -> &T&K&V).
pose proof(Yf2 _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(Qey.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w& [= <-] &Arg).
assert(Slot:Yl x ev 136=Word tab).
{ unfold Yl;rewrite(Keep tab Pub _(or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(YgZ 136)=Some(ValWord d))in Arg.
rewrite(Ye4 x ev 136 tab Eu(Ycn x ev 136 Mu Fr ltac:(lia)eq_refl)Slot)in Arg.
injection Arg as<-.
set(y:=set_locals ls(dec_clock x)).
pose proof(YHg s x y tx msg Step(YOk x y tx msg eq_refl eq_refl eq_refl))as Sy.
assert(My:mapped y)by exact Mu.
pose proof Heap as(cursor&P&Lo&Max&A).
assert(Py:Yn y cursor)by exact P.
destruct(Y9Z s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet Es)as(w&item&L0&Placed&Gap0&Seed&Prefix).
destruct(Old w item L0 Placed Gap0 Seed Prefix)as(_&_&_&_&ptr&old&fresh&warm& (Now&_&_&BT&TF&FM&MF&FH&_) &_).
intros a Low Top.
refine(YgsL s y t ev tx msg hp a tab ok on oo oc size stride key(Word val)ret H Pub Order R Sy Dom(fun p B=>Keep tab Pub p(or_intror(or_intror B)))My Heap T K V Run _ _).
- exists ptr;split;[exact Now|lia].
- intros base len Seg;destruct Res as(owns&Rt&Tickets).
destruct(Tickets ev rec(or_introl eq_refl)base len Seg)as(Own&Above);left;lia.
Qed.
Theorem Yh4S ws input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Step:=fun y=>Yof s y bs pl rows n bo arr tx log buf address msg fence first lo kb in Ysd msg tx s ->Ygm s tx ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcC bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yj h=Yj s ->lreach opcode h site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step x ->Yr8 x z ws bs.
Proof.
intros D boot main builder Step Orders Links Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcF s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaL _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(proj1(proj1 Good)ev Ev)as Log.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:Ycb s x bs tx msg fence first).
{ refine(YgSN h x site args(fun u=>Ycb s u bs tx msg fence first)Mh _ _ _ At Here).
- intros u w Data Dm By Pre owns Rt.
refine(Yje u w bs tx msg fence first owns(Pre owns Rt)Dm By _ _).
+intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path owns Rt.
exact(proj1(YgtC input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path owns Rt)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(YLc input ctxt initial k main start h u s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDT h u q argv A C))as Prefix.
assert(Slot:Yl s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YG9 s u ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).
pose proof(Yaa _ _ _ _ A)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeX _ _ _ _ _ _ _ _ _ Trail C Ent)as Into.
pose proof(eq_trans(proj2(Yai _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yv8 Trail))Eh)as Ex.
destruct Ent as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>set(y:=st)in*end.
exact(YgoI input ctxt initial k s y w ev rec bs tx msg fence first val D M0(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Into))Fr Ex Packet Log Header(Yfc s u y _ _ _ _ _ Pre(Ya4 u y _ _ _ _ _ eq_refl))R). }
destruct(Ygo6 input ctxt initial k main start s boot address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log(fun h' mid H E Path=>Y2q input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
exact(Yh4R ws boot s h x z pl rows n bo arr log buf address lo kb ev rec tail bs tx msg fence first hp site args body ls rt v Before After Layout Good Ev Prev Old Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call).
Qed.
End Qbr0.
Module Qbr1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjc Qbkl Qbqu Qbkj QblE QblB Qbkm Qbl4 Qbqv Qbkn Qb8R QbWX QdA QDp Qro Qas QT Qan QaF Qah QaE QQ Qa9 Qbz Qac Qai QJ QN QG Qbqw Qbqx Qbn7 Qbqy Qbqz Qbr0.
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
Local Abbreviation Step:=(fun x:S=>Yof s x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Theorem Yh4T input ctxt s0 k sys t lower root stack ev rec tail l a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ysd msg tx s ->Ygm s tx ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcC bs tx msg fence first s ev ->Yal bs tx ->eval s Yaq=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->Yh4K s t bs.
Proof.
intros D start main Sys Site U P Time Floor Before After Orders Marks Packet Layout B Loc Order Fetch Run.
refine(Yh4M s bs pl rows n bo arr tx log buf address msg fence first lo kb input ctxt s0 k sys t lower root stack ev rec tail l a b D Sys Site U P Time Floor Before After Orders Marks Packet Layout B Loc Order Fetch Run _).
intros ws Low Top Work.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Sys)as M.
intros h site f args x body ls rt v z Hit Eq Name At Here Old En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Ygq s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
destruct(YfyU start s bs pl rows n bo arr tx log buf address msg fence first lo kb Layout(proj1(proj2(proj2(proj2 B))))Orders Marks)as(Init&Journal).
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exact(Yh4N s bs pl rows n bo arr tx log buf msg fence first Before After ws h x z root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Low Top).
- exact(Ygxa ws input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh At Here En Call Low Top Work).
- exact(YgxY ws input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh Eq Loc Order At Here En Call Bound Low Top Work).
- exact(Yh4P ws input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Low Top Work).
- exact(Yh4Q ws input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old).
- exact(Yh4S ws input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Orders Marks Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old).
Qed.
End Sites.
End Qbr1.
Module Qbr2.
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
Import QaC QZ QT Qit Qcy QaK QN Qau QaT QbC Qa0 Qbh Qab Qbl QcN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Definition Y0k(bs tx msg base:word 64)off:Prop:= (base=bs/\off=72) \/ (base=tx/\ (off=8 \/off=40)) \/ (base=msg/\ (off=152 \/off=160)).
Definition Yh4U {F}(s t:state 64 F)bs tx msg:Prop:=forall base off,Y0k bs tx msg base off ->Yl t base off=Yl s base off/\ forall h r,Yl s base off=Word(Yq r) ->YaS s h r ->YaS t h r.
Lemma Yh4V {F}(s u t:state 64 F)bs tx msg:Yh4U s u bs tx msg ->Yh4U u t bs tx msg ->Yh4U s t bs tx msg.
Proof.
intros A B b i P;destruct(A b i P)as(E&H);destruct(B b i P)as(D&G).
split;[now rewrite D|intros h r Slot R;apply G;[now rewrite E|exact(H h r Slot R)]].
Qed.
Lemma Yh4W {F}(s t:state 64 F)bs tx msg:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->Yh4U s t bs tx msg.
Proof.
intros E D B b i _;split;[unfold Yl;now rewrite E|].
intros h r _;exact(Yij s t h r E D B).
Qed.
Lemma Yh4X {F}(s t:state 64 F)bs tx msg:Yj t=Yj s ->Yh4U s t bs tx msg.
Proof.
intro E;apply Yh4W;[exact(f_equal(@memory _ _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)].
Qed.
Lemma Yh4Y {F}(s:state 64 F)bs tx msg old fresh warm base off h r hp owns:List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->List.Forall2(YaV s msg)message_access_rows warm ->Ydd s hp owns((old++fresh)++warm) ->Y0k bs tx msg base off ->Yl s base off=Word(Yq r) ->YaS s h r ->List.In r old \/ (List.In r fresh/\exists spec,List.In spec tx_rows/\record_offset spec=off/\base=tx) \/List.In r warm.
Proof.
intros B T W G P Slot Tr.
assert(Find:forall specs items spec,List.Forall2(YaV s base)specs items ->List.In spec specs ->record_offset spec=off -> (forall q,List.In q items ->List.In q((old++fresh)++warm)) ->List.In r items).
{ intros specs items spec Bind Member Off Inc.
destruct(Ybq _ _ _ _ spec Bind Member)as(pre&q&rest&Eq&Binding).
assert(I:List.In q items)by(rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read;rewrite Off,Slot in Read;injection Read as Same.
now rewrite(Ya9 s h hp r q(proj1 Tr) (proj1(proj1 G q(Inc q I)))Same). }
destruct P as[(-> & ->)|[(-> &D)|(-> &D)]].
- left;apply(Find _ _ YaJ B);[apply in_or_app;right;now left|reflexivity|].
intros;apply in_or_app;left;apply in_or_app;auto.
- right;left.
assert(Spec:exists spec,List.In spec tx_rows/\record_offset spec=off).
{ destruct D as[->| ->];[exists(Build_record_table 8 20 24 32)|exists(Build_record_table 40 52 56 8)];split;[cbn;auto 10|reflexivity|cbn;auto 10|reflexivity]. }
destruct Spec as(spec&I&E);split;[|exists spec;auto].
apply(Find _ _ spec T I E);intros;apply in_or_app;left;apply in_or_app;auto.
- right;right;destruct D as[->| ->]; [apply(Find _ _(Build_record_table 152 20 24 4)W)|apply(Find _ _(Build_record_table 160 52 56 4)W)]; [cbn;auto|reflexivity|intros;apply in_or_app;auto|cbn;auto|reflexivity|intros;apply in_or_app;auto].
Qed.
End Qbr2.
Module Qbr3.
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
Import QZ QT Qaa Qit QaK Qat Qau QaT Qbr2 Qbb Qfk QbYM QNq Qas Qao Qab Qbi QN Qae Qb9F QbNM.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Section Steps.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:= (fun s:state 64 F=>Yam s bs pl rows n bo arr tx log builder msg fence first).
Definition Yh4Z(s t:state 64 F):=RM t/\Yh4U s t bs tx msg.
Lemma Yh4a(s t:state 64 F):RM s ->Yj t=Yj s ->Yh4Z s t.
Proof. intros R E;exact(conj(proj1(Yfvs bs pl rows n bo arr tx log builder msg fence first s t R E))(Yh4X s t bs tx msg E)). Qed.
Lemma Yh4b(s u t:state 64 F):Yh4Z s u ->Yh4Z u t ->Yh4Z s t.
Proof. intros(_&A)(B&C);exact(conj B(Yh4V s u t bs tx msg A C)). Qed.
Lemma Yh4c(s t:state 64 F)hp:RM s ->RM t ->Yn s hp ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yh4Z s t.
Proof.
intros(top&old&fresh&warm&Ptr&_&_&BT&TF&FM&MF&FH&_&_&Bl&Tx&W&Group&_)R H D B Keep;split;[exact R|intros base off P].
unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
split.
- unfold Yl;apply Keep;destruct P as[(-> & ->)|[(-> & [->| ->])|(-> & [->| ->])]];rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros h r Slot Tr;apply(YeU s t h r Tr D B).
pose proof(Yh4Y s bs tx msg old fresh warm base off h r hp _ Bl Tx W Group P Slot Tr)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I&_)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
intros b size x Seg Cell.
destruct(proj1(proj1 Group r I))as(Base&_&Str&Rep).
destruct(YcI s hp _ _ _ _ Rep Base Str b size Seg)as(_&_&End).
pose proof(Yf2W s bs pl rows n bo arr tx log builder fence first hp _ r b size Group I Seg)as Low.
unfold YC in Cell;apply Keep;lia.
Qed.
End Steps.
Import ListNotations.
Section Steps.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation E:=(@Yh4Z F bs pl rows n bo arr tx log builder msg fence first).
Lemma Yh4d(o s t:state 64 F):Yj t=Yj s ->E o s ->E o t.
Proof.
intros Frame A.
exact(Yh4b bs pl rows n bo arr tx log builder msg fence first o s t A(Yh4a bs pl rows n bo arr tx log builder msg fence first s t(proj1 A)Frame)).
Qed.
Lemma Yh4e(o s t:state 64 F):E o s ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k(map strlit["heap_ptr";"bs";"ts"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->E o t.
Proof.
intros A D B K W.
pose proof(proj1 A)as(hp&_&_&_&H&Al&Max&_).
assert(Keep:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros;apply W;change(w2n hp<=scratchStart)in Max;lia).
pose proof(YXt s t bs pl rows n bo arr tx log builder msg fence first hp hp(proj1 A)H ltac:(unfold Yn;rewrite K by(cbn;tauto);exact H)Al(conj(N.le_refl _)Max) (K(strlit "bs")ltac:(cbn;tauto)) (K(strlit "ts")ltac:(cbn;tauto))D B Keep)as R.
refine(Yh4b bs pl rows n bo arr tx log builder msg fence first o s t A(Yh4c bs pl rows n bo arr tx log builder msg fence first s t hp(proj1 A)R H D B _)).
intros a _;exact(Keep a).
Qed.
Lemma Yh4f(o s t:state 64 F):YlS s t ->E o s ->E o t.
Proof.
intros(G&D&B&W)A;refine(Yh4e o s t A D B _ W);intros;now rewrite G.
Qed.
End Steps.
End Qbr3.
Module Qbr4.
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
Import QZ QT Qit QaK QN Qau QaT Qae Qab QcN Qbr2 Qbr3 Qb8t QkJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma Yh4g {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yam t bs pl rows n bo arr tx log builder msg fence first ->Yh4U s t bs tx msg ->memaddrs t=memaddrs s ->YLD s bs tx msg ->YLD t bs tx msg.
Proof.
intros(h0&_&_&_&H0&_)R P Dom((hc&c&_&Sc&Rc&Wc) & ((ha&a&_&Sa&Ra&Wa) & (hb&b&_&Sb&Rb&Wb)) &Aa&Ak).
pose proof R as(hp&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&Bl&Tx&W&Group&_).
assert(Move:forall base off h r,Y0k bs tx msg base off ->Yl s base off=Word(Yq r) ->YaS s h r ->Yl t base off=Word(Yq r) /\YaS t hp r).
{ intros base off h r Kind Slot Tr.
destruct(P base off Kind)as(E&Transfer).
pose proof(Transfer h r Slot Tr)as Post.
rewrite<-E in Slot.
pose proof(Yh4Y t bs tx msg old fresh warm base off h r hp _ Bl Tx W Group Kind Slot Post)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I&_)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
exact(conj Slot(conj(proj1(proj1 Group r I))(proj2 Post))). }
assert(Link:forall off,Y0k bs tx msg msg off ->Yky s msg off ->Yky t msg off).
{ intros off K L stop Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(L h0 H0)as(r&Slot&Tr);exists r;exact(Move msg off h0 r K Slot Tr). }
split;[|split;[|split]].
- destruct(Move tx 40 hc c ltac:(unfold Y0k;auto 6) (proj2 Sc)Rc)as(S&T).
exists hp,c;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sc)|exact S]|exact(conj T Wc)]].
- split.
+destruct(Move tx 8 ha a ltac:(unfold Y0k;auto 6) (proj2 Sa)Ra)as(S&T).
exists hp,a;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sa)|exact S]|exact(conj T Wa)]].
+destruct(Move bs 72 hb b ltac:(unfold Y0k;auto 6) (proj2 Sb)Rb)as(S&T).
exists hp,b;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sb)|exact S]|exact(conj T Wb)]].
- apply Link;[unfold Y0k;auto 6|exact Aa].
- apply Link;[unfold Y0k;auto 6|exact Ak].
Qed.
End Qbr4.
Module Qbr5.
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
Import QZ QT Qit QaK QN Qau QaT Qab Qbr2 Qbr3 Qb8t Qbr4 Qb8v.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition Ypq {F}(origin x:state 64 F)bs tx msg:Prop:=YLD x bs tx msg/\ forall off,off=152 \/off=160 ->Yl x msg off=Yl origin msg off.
Lemma pinned_frame {F}(origin x y:state 64 F)bs tx msg:Yj y=Yj x ->Ypq origin x bs tx msg ->Ypq origin y bs tx msg.
Proof.
intros E(R&K);split;[exact(Yf1T x y bs tx msg E R)|].
intros off I;change(Yl(Yj y)msg off=Yl origin msg off);rewrite E;exact(K off I).
Qed.
Lemma Y8F {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yam t bs pl rows n bo arr tx log builder msg fence first ->Yh4U s t bs tx msg ->memaddrs t=memaddrs s ->Ypq origin s bs tx msg ->Ypq origin t bs tx msg.
Proof.
intros A B P D(R&K);split;[exact(Qbr4.Yh4g s t bs pl rows n bo arr tx log builder msg fence first A B P D R)|].
intros off I;rewrite(proj1(P msg off(or_intror(or_intror(conj eq_refl I)))));exact(K off I).
Qed.
End Qbr5.
Module Qbr6.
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
Import QT Qag QU QSA Qf6 Qck QaF QbK Qao QaG QaU QQ Qbd Qaz Qcn QJ QgT Qab QsB QgH QaK QN QKi QbFX Qap QfN Qbr5 Qbr3.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Lemma Yh4h {F} (op:N) (Kind:List.In op YfZK)main(start a out:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:Ya7 a ev rec ->reached main start Yz a ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->let Q:=fun y=>(Yam y bs pl rows n bo arr tx log builder msg fence first/\Ypq a y bs tx msg) /\YF y ev/\ FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\empty_word y in(forall h y r,reached main start(Yh(Yvs op))h ->Yj h=Yj a ->evaluate(Yh(Yvs op),h)=(r,y) ->Yah r -> (Yam y bs pl rows n bo arr tx log builder msg fence first/\Ypq a y bs tx msg)) ->evaluate(Yz,a)=(None,out) ->Ypq a out bs tx msg/\YF out ev/\FLOOKUP(globals out)(strlit "cur_cont")=Some(ValWord rec).
Proof.
intros Live Site Fetch M Fe Gap Low Q Body Call.
set(en:=YaY a(n2w op)).
pose proof(YiG main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yj y=Yj x ->Q x ->Q y).
{ intros x y SF(I&St).
split.
{ exact(conj(Ycs x y bs pl rows n bo arr tx log builder msg fence first SF(proj1 I)) (pinned_frame a x y bs tx msg SF(proj2 I))). }
unfold YF,empty_word in*;now rewrite(f_equal(@globals 64 _)SF:globals y=globals x). }
assert(Post:forall h y r,reached main start(Yh(Yvs op))h ->Yj h=Yj a ->evaluate(Yh(Yvs op),h)=(r,y) ->Yah r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(Body h y r Visit Eq Eval Good)|].
destruct Live as(Ev&Cur& (w&W) &_).
pose proof(f_equal(@globals 64 _)Eq:globals h=globals a)as G.
assert(Code:code h=Yi)by(rewrite(f_equal(@code 64 _)Eq:code h=code a);exact(proj1 M)).
unfold YF in*.
assert(Keep:forall(key:mlstring)allow,List.forallb(entry_ok key allow)(functions guestAst)=true ->keeps_key key allow(Yh(Yvs op))=true ->FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(Yap _ _ Table(Yh(Yvs op),h)Code Ok r y Eval). }
split;[rewrite(Keep _ _(proj1 active_writer_table)ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _(proj2 active_writer_table)ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->Q z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YAR main start en z op _ _ ret(YWg op Kind) (YWf op Kind)(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YAQ main start en z op _ _ exn(YWg op Kind) (YWf op Kind)(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(YaB YE Yz a)as(k&W).
destruct(Yg2 a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Pcl z(set_locals(locals a)z)eq_refl(Act z _ Run Logic.I))as(I&E&C&_);exact(conj(proj2 I)(conj E C)).
- destruct(Act z _ Run eq_refl)as(Qz&Ez&Cz&Bz).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Yux entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
assert(Qu:Q u).
{ split.
- destruct(Yh4e bs pl rows n bo arr tx log builder msg fence first z z u(Yh4a bs pl rows n bo arr tx log builder msg fence first z z(proj1 Qz)eq_refl)D B ltac:(intros name I;apply Keys;cbn in I;cbn;tauto)ltac:(intros p H0;apply Words;lia))as(Ru&Peers).
exact(conj Ru(Y8F a z u bs pl rows n bo arr tx log builder msg fence first(proj1 Qz)Ru Peers D(proj2 Qz))).
- destruct(YoY entry u ev rec err v[strlit "ev";strlit "cur_cont";strlit "evm_empty"]ltac:(vm_compute;reflexivity)Mz Bz Ez Cz Fe Gap Arg Exec)as(K&_).
split;[unfold YF;rewrite K by(cbn;auto);exact Ez|].
split;[rewrite K by(cbn;auto);exact Cz|].
destruct Bz as(w&W0);exists w;rewrite K by(cbn;auto);exact W0. }
destruct(Pcl u out End Qu)as(I&E&C&_);exact(conj(proj2 I)(conj E C)).
Qed.
End Qbr6.
Module Qbr7.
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
Import QbNO Qbkj QAV Qbkk QzT Qui Qb2 Qas QT Qag QU QSA Qf6 Qhy Qck QaF QbK Qao QaG QaE QaU QQ Qbd Qac Qaz Qcn Qaq QJ QaV Qab QsB QgH QN QKi QbFX SiteTracker Qap.
Import Qbr5 Qbr3 Qbr6 QaK.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi dispatcher guestAst.
Section Layout.
Context {F:Type}(s:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:state 64 F=>Yof s x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Context(head:state 64 F)(cell dir:word 64)(floor:N)(packet stop:word 64).
Local Abbreviation Inv:=(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(F:=F)).
Local Abbreviation Both:=(fun x=>Inv x/\Step x).
Definition Yh4i main(start:state 64 F)lower:Prop:=forall h site f args x body ls rt v z,reached main start opcode h ->Yj h=Yj s ->List.In f YOo ->lreach opcode h site x ->YN site f args ->Both x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Both z/\YrV x z bs tx msg.
Theorem Yh4j main(start t:state 64 F)lower ev rec:mapped start ->Ya7 s ev rec ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->lower<=clock(snd(evaluate(main,start))) ->Yh4i main start lower -> (forall x,Step x ->Yam x bs pl rows n bo arr tx log builder msg fence first) ->Inv s ->evaluate(Yz,s)=(None,t) ->Inv t/\YrV s t bs tx msg.
Proof.
intros Map Live Site Fetch Fe Gap Lo Time Writers Tables Initial Call.
pose proof(path_mapped _ _ _ _ Map Site)as M.
assert(Body:forall h y r,reached main start opcode h ->Yj h=Yj s ->evaluate(opcode,h)=(r,y) ->Yah r ->Both y/\YrV s y bs tx msg).
{ intros h y r Hit Eq Run Good.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Hit))as End;rewrite Run in End.
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1 Live)).
refine(YgPr h y ev(fun u=>Both u/\YrV s u bs tx msg)r lower(path_mapped _ _ _ _ Map Hit)Ev Fe _ _ _ Run Good End).
- intros x z Mx Move((Gx&Old) &Re);split.
2:{ refine(YAX s x z bs tx msg Re _).
pose proof(Yh4f bs pl rows n bo arr tx log builder msg fence first x x z Move(Yh4a bs pl rows n bo arr tx log builder msg fence first x x(Tables x Old)eq_refl))as(Rz&Peers).
intros Rx;exact(Y8F x x z bs pl rows n bo arr tx log builder msg fence first(Tables x Old)Rz Peers(proj1(proj2 Move)) (conj Rx(fun _ _=>eq_refl))). }
split.
+exact(YPv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Move Gx).
+exact(YgsP s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z Move Old).
- intros site f args x p ls rt v z Name At Here(Px&Re)En Call0 Bound.
destruct(Writers h site f args x p ls rt v z Hit Eq Name At Here Px En Call0 Bound)as(Pz&Ext).
exact(conj Pz(YAX s x z bs tx msg Re Ext)).
- split;[|exact(Yz1 s h bs tx msg Eq)].
split;[exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Initial)|].
apply(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s h Eq);intros ws item L _ _ Rows Cache;exact(conj Rows Cache). }
set(op:=255)in Fetch.
assert(Kind:List.In op YfZK)by(right;now left).
split.
2:{ intros Rs.
refine(proj1(Yh4h op Kind main start s t ev rec bs pl rows n bo arr tx log builder msg fence first Live Site Fetch M Fe Gap Lo _ Call)).
intros h y r Hit Eq Run Good.
destruct(Body h y r Hit Eq Run Good)as((_&Old) &Ext).
exact(conj(Tables y Old)(Ext Rs)). }
set(Q:=fun y:state 64 F=>Inv y/\YF y ev/\ FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\empty_word y).
set(en:=YaY s(n2w op)).
pose proof(YiG main start s t _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yj y=Yj x ->Q x ->Q y).
{ intros x y SF(W&St).
split;[exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y SF W)|].
unfold YF,empty_word in*;now rewrite(f_equal(@globals 64 _)SF:globals y=globals x). }
assert(Post:forall h y r,reached main start(Yh(Yvs op))h ->Yj h=Yj s ->evaluate(Yh(Yvs op),h)=(r,y) ->Yah r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(proj1(proj1(Body h y r Visit Eq Eval Good)))|].
destruct Live as(Ev&Cur& (w&W) &_).
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(Code:code h=Yi)by(rewrite(f_equal(@code 64 _)Eq:code h=code s);exact(proj1 M)).
unfold YF in*.
assert(Keep:forall(key:mlstring)allow,List.forallb(entry_ok key allow)(functions guestAst)=true ->keeps_key key allow(Yh(Yvs op))=true ->FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(Yap _ _ Table(Yh(Yvs op),h)Code Ok r y Eval). }
split;[rewrite(Keep _ _(proj1 active_writer_table)ltac:(reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _(proj2 active_writer_table)ltac:(reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->Q z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YAR main start en z op _ _ ret(YWg op Kind) (YWf op Kind)(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YAQ main start en z op _ _ exn(YWg op Kind) (YWf op Kind)(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(YaB YE Yz s)as(k&W).
destruct(Yg2 s t _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Act z _ Run Logic.I)as(Wz&Ez&_);exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z(set_locals(locals s)z)eq_refl Wz).
- destruct(Act z _ Run eq_refl)as(Qz&Ez&Cz&Bz).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Exec&Fin).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Yux entry last ev rec err v Mz Bz Ez Fe Cz Lo Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Be&_).
apply(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last t Fin).
refine(Yv2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z last Mz Dom Be Keys _ _ Qz).
+set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap(Yag true)allow _(Yns,entry)(proj1 Mz)_ _ _ Exec);vm_compute;reflexivity.
+intros q Bound;apply Words;lia.
Qed.
End Layout.
End Qbr7.
Module Qbr8.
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
Import Qlk QaD Qjc QzT Qui QbNo QbHy Qas QZ QT QU QCb Qcl Qaa Qao QaG QQ Qbz Qbm Qab Qbu Qbk QkQ QN Qau Qc2 QiF Qae QcN Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.
Import alignment.
Lemma Yh4k {F}(head s t:state 64 F)ev r hp addr ret bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:YH ev ->mapped s ->YF s ev ->Yl s ev 168=Word(Yq r) ->YaS s hp r ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Yl s msg 152=Word(Yq r) ->w2n Yy<=w2n addr ->w2n addr+Yau r<=dimword 64 ->w2n bs+80<=w2n log ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr Run S152 High Fit Before Low O After Init.
set(tab:=Yq r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycn s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yl s ev 168=Word(Y8(memory s)ev 168))by apply Ybt.
assert(Tab:Y8(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaE warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yj t=Yj mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydi s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[YgZ 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Ye4 s ev 168(Y8(memory s)ev 168)Ev D(Ybt s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Men:mapped en)by exact M.
apply(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t(eq_trans EndFrame Inner)).
exact(Yfwi head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first r hp addr(n2w 1)rv Men(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en eq_refl Init)Before Low O After(or_introl S152) (Yij s en hp r eq_refl eq_refl eq_refl Row)Hp(or_intror(conj High Fit))eq_refl eq_refl eq_refl SetCall).
Qed.
Lemma Yh4l {F}(head s t:state 64 F)ev r hp addr c ret bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:YH ev ->mapped s ->YF s ev ->Yl s ev 168=Word(Yq r) ->YaS s hp r ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->evaluate(Yh guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->Yl s msg 152=Word(Yq r) ->w2n Yy<=w2n addr ->w2n addr+Yau r<=dimword 64 ->w2n bs+80<=w2n log ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr C Run S152 High Fit Before Low O After Init.
change(evaluate(Seq(If YKz Y08 panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaE(If YKz Y08 panLang.Skip)_ s t ret eq_refl Run)as(u&Guard&End).
assert(EndFrame:Yj t=Yj u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
apply(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u t EndFrame).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YKz eval]in Guard;unfold Ya in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(Ydi s u None _ _ Guard)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &WCall&Inner&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in*end.
apply(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin u Inner).
exact(Yh4k head en fin ev r hp addr rv bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Fr M Ev S168(Yij s en hp r eq_refl eq_refl eq_refl Row)Hp Lim eq_refl WCall S152 High Fit Before Low O After(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en eq_refl Init)).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as<-;exact Init.
Qed.
Lemma Yh4m {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)msg fence first a b c ck head buf cell dir floor packet stop:mapped s ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(YzM ck,s)=(None,t) ->w2n bs+80<=w2n log ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros M(N&Ix&LF&LH)Addr C E Before Low O After Init.
destruct(YaL _ _ _ N)as((Fr&_&_) &_).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YyR s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yl s ev 168=Word(Yq a))by(rewrite TA;apply Ybt).
assert(S152:Yl s msg 152=Word(Yq a))by(rewrite TA,(proj1 Links);apply Ybt).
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
apply(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z t Ft).
exact(Yh4l head en z ev a hp(ev+n2w 240)%w c rv bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Fr M Act S168(Yij s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body S152 Hi ltac:(now rewrite Bytes)Before Low O After(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en eq_refl Init)).
Qed.
End Qbr8.
Module Qbr9.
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
Import Qjc QbYR QzT Qui Qbr8 Qas QZ QT QU Qcl Qaa QaE QQ Qbz Qac Qaq QJ QkQ QN Qau SiteTracker Qad.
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
Lemma Yh4n(head h x z:state 64 F)cell dir floor packet stop root stack ev rec tail l a b site args body ls rt v:mapped h ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->lreach opcode h site x ->YN site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->w2n log<=floor ->w2n log<=w2n arr+128 ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros M B At Here En Run Low Ord Old.
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Ygq o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)as(N&Ix&LF&LH).
destruct(YaL _ _ _ N)as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YyR y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yl y ev 168=Word(Yq a))by(rewrite TA;apply Ybt).
assert(S152:Yl y msg 152=Word(Yq a))by(rewrite TA,(proj1 Links);apply Ybt).
assert(Key:Ya y(strlit "addr")(ev+n2w 240)%w)by reflexivity.
exact(Yh4k head y z ev a hp _ v bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Fr Mx Act S168 Row Hp Lim Key Run S152 Hi ltac:(rewrite Bytes;exact Fit)Before Low Ord ltac:(lia) (Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Old)).
Qed.
End Warm.
End Qbr9.
Module QbrA.
Import QcY Qd1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjI Qjc QgL Qbkj Qbkk Qbi0 QbjL QbWX QFG QzT QdA Qb3 QbjT Qui QDp Qh1 Qas QT QU Qan QaG Qah QaE Qgo QQ Qa9 Qac Qai Qaq QJ Qab QY QN SiteTracker QG Qd3.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem Yh4o input ctxt s0 k sys head cell dir floor packet stop(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=fun y:S=>Yof o y bs pl rows n bo arr tx log buf address msg fence first lo kb in reached QG.entry_call start main sys ->reached main sys opcode h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped h ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->Yj h=Yj o ->YcC bs tx msg fence first o ev ->Yal bs tx ->lreach opcode h site x ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->C x ->YfY o bs pl rows n bo arr tx log buf address msg fence first lo ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Layout M B Eq Loc Order At Here En Run Bound Old.
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Into.
destruct(Ygni input ctxt s0 k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z D(reached_trans _ _ _ _ _ _ Sys Hit)U P M Eq B Loc Sponge Order At Here En Run Bound)as(key&Key&Ix&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(reached_trans _ _ _ _ _ _ Hit Into)as Path.
pose proof(Yi1 x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
assert(A:Ya y(strlit "addr")key)by reflexivity.
intros Packet PL O BA Low SP Nib OriginHead Gx.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)as Gy.
destruct(Y9Z o bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet ltac:(unfold YF;rewrite<-(f_equal(@globals 64 _)Eq:globals h=globals o);exact(proj1(proj1(proj1(proj1(proj1(proj2 B))))))))as(ws&item&items&Placed&Gap&Seed&Prefix).
destruct(layout_same o bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old ws item items Placed Gap Seed Prefix)as(Rows&Cache).
destruct Key as[Sep|New].
- assert(Mode:Yem y bs tx key).
{ destruct Sep as[LowKey|Hi];[exact(YpT y bs pl rows n bo arr tx log builder msg fence first key I LowKey)|now left]. }
destruct(Ygr y bs tx key(proj2(proj2 I))Mode)as(Kp&Kb).
exact(YgqA input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key v D M0 Sys Path U P Gy PL Before ltac:(lia)O BA Low SP Nib OriginHead Kp Kb A Run Bound).
- destruct(YlY y bs tx msg fence first key(Yci x y _ _ _ _ _ _(Ya4 x y _ _ _ _ _ eq_refl)New)(proj2(proj2 I)))as(Tx&Bl).
refine(proj1(YgqK input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo key v D M0 Sys Path U P Gy _ PL Before After O BA Low SP Nib OriginHead Tx Bl A Run Bound)).
destruct Rows as(prior& (rn&State) &Floor);exists prior;split;[exists rn,items;exact State|exact Floor].
Qed.
End QbrA.
Module QbrB.
Import QcY Qd1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjI Qbc Qjc Qjo QbNO Qbkj Qbkk QbYR Qhc QbWX QbUS QzT Qui QDp Qh1 Qas QT QU Qan Qvx Qaa QaG Qah QaE Qgo QQ Qbz Qac Qai Qaq QJ QaV Qab QY QN SiteTracker QG Qd3 Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem Yh4p input ctxt s0 k sys head cell dir floor packet stop(en z o:S)ret lower kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=fun x:S=>Yof o x bs pl rows n bo arr tx log buf address msg fence first lo kb in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yd7 en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->(w2n Yy<=w2n target/\w2n target+20<=dimword 64) ->C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) -> (exists ws item items,Ych o ws bs/\YgsO o bs pl bo tx log msg fence items item/\ YbL o bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items/\ YbS o ws item kb bs pl rows n bo arr tx log builder msg fence first) ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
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
pose proof(Yi1 en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(Ygr x bs tx target(proj2(proj2 I))(or_introl Mode))as(Kp&Kb).
intros(ws&item&items&Placed&Gap&Seed&Prefix)PL O BA Low SP Nib OriginHead Init.
assert(Mid:Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y).
{
destruct(layout_same o bs pl rows n bo arr tx log buf address msg fence first lo kb Before After en x eq_refl Live ws item items Placed Gap Seed Prefix)as(Rows&Cache).
exact(proj1(YgI6 input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first(n2w 0)address lo items target _ D M0 Sys At U P(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en x eq_refl Init)Rows PL Before After O BA Low SP Nib OriginHead Kp Kb eq_refl B ltac:(lia))). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdD _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
apply(YPv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y _ My);[|exact Mid].
refine(conj(f_equal snd Data)(conj Dom(conj Byte _))).
intros q _;exact(f_equal(fun g=>fst g q)Data).
Qed.
Theorem Yh4q input ctxt s0 k sys head cell dir floor packet stop(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=fun y:S=>Yof o y bs pl rows n bo arr tx log buf address msg fence first lo kb in reached QG.entry_call start main sys ->reached main sys opcode h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped h ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->Yj h=Yj o ->lreach opcode h site x ->YN site(strlit "is_account_alive")args ->QJ.entry_call x(strlit "is_account_alive")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->C x ->YfY o bs pl rows n bo arr tx log buf address msg fence first lo ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Layout M B Eq At Here En Run Old Packet PL O BA Low SP Nib OriginHead Init.
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Into.
destruct(YVk h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Sponge At Here)as(Ix&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(YaL _ _ _(proj1 B))as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(Yh4p input ctxt s0 k sys head cell dir floor packet stop y z o v lower kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w D Sys(reached_trans _ _ _ _ _ _ Hit Into)U P Time Sponge Before After Layout(Yi1 x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)eq_refl(conj Hi Fit) (layout_same o bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old)Run(Y9Z o bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet ltac:(unfold YF;rewrite<-(f_equal(@globals 64 _)Eq:globals h=globals o);exact(proj1(proj1(proj1(proj1(proj1(proj2 B))))))))PL O BA Low SP Nib OriginHead(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Init)).
Qed.
End QbrB.
Module QbrC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QaT Qae Qat Qaa QZ Qbjh Qui QeG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qat.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import Qau.
Import QtD Qbh QeG Qat Qb8t.
Lemma Yh4r {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yn t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall a,YiJ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->YrV s t bs tx msg.
Proof.
intros Lay Pt Grow D B K Reads;split.
- refine(Ygqg s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt Grow D B Reads _).
intros a[I|[I|[I|(r&b&len&In&Peer&Seg&C)]]];apply K; [now left|right;now left|right;right;now left|right;right;right;exists r,b,len;auto].
- pose proof Lay as(_&_&_&_&_&_&Fit&Top&_).
pose proof(w2n_lt hp).
intros i I;unfold Yl;apply K;right;right;left;unfold YC.
destruct I as[->| ->];rewrite Yo by lia;lia.
Qed.
End QbrC.
Module QbrD.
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
Import Qbkj QbY6 QbXC Qbl8 Qbl6 QbSt QbWX Qbhc QDp Qas QZ QT Qa2 Qao QfC QaG QaE QeG QQ Qac QJ QN Qat QG Qaa QzT Qb8j QbXE QnO QdJ Qw1 QbrC Qui.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Theorem Yh4s input ctxt s0 k head cell dir floor packet stop s x t ev rec l ret bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let Step:=fun y=>Yof s y bs pl rows n bo arr tx log buf address msg fence first lo kb in mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->YH ev ->YF s ev ->YF x ev ->YcF s ev rec ->Yl s ev 88=panSem.Word l ->YgPT s x ev ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->Y2g s x bs pl rows n bo arr tx log builder msg fence first ->Step x ->evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return ret),t) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t/\YrV x t bs tx msg.
Proof.
intros D start builder Step M Visit Fr E Ex Live Slot Head After Layout Packet Pres Old Run PL BO(Pair& (Warm&Fields) &Early).
destruct(Y9Z s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet E)as(ws&item&L&Placed&Gap&Seed&Prefix).
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows&Cache).
pose proof Cache as(Cx&Apart&KeyBuf&hp&old&fresh&warm&Lay&Sep).
pose proof Lay as(H&Align&Lim&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
destruct(YgMv x t _ hp ret(or_introl eq_refl)Mx H Align Lim Run)as(top&Pt&Al&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))by exact(YbN _ _(YbK(strlit "bs")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
assert(Ts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))by exact(YbN _ _(YbK(strlit "ts")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
assert(Keep:forall a,YgDA bs tx msg log((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a Cell;exact(YgtG input ctxt s0 k s x t ev rec l hp ret a bs pl rows n bo arr tx log builder msg fence first old fresh warm D M Visit Fr E Ex Live Slot Head After(proj1(proj1 Packet)ev E) (Pres(ex_intro _ hp(ex_intro _ old(ex_intro _ fresh(ex_intro _ warm Lay)))))Lay Cell Run). }
assert(Low:forall a,w2n a+8<=w2n fence ->memory t a=memory x a).
{ intros a Small;refine(Y1q input ctxt s0 k x t ev hp ret a D M Visit Fr Ex H Lim ltac:(lia)_ Run).
refine(YgtD s x ev rec l a Live Fr Slot Head _ _).
- change(w2n hp<=scratchStart)in Lim;lia.
- intros data cap Data Size SmallCap Heap.
pose proof(proj1(proj1 Packet)ev E l data cap Slot Data Size SmallCap Heap)as(Above&_);left;lia. }
assert(LK:forall a,YiJ bs tx msg((old++fresh)++warm)a ->memory t a=memory x a)by(intros a I;exact(Keep a(or_introl I))).
split;[|exact(Yh4r x t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Lay Pt(proj1 Span)Dom Byte LK)].
split.
- refine(Yf11 x t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm Mx Pair Lay Pt Al Span Bs Ts _ _ Dom Byte Low LK).
+exact(YbN _ _(YbK(strlit "bal_accounts")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
+intros[].
*exact(YbN _ _(YbK(strlit "bal_idx_stor")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
*exact(YbN _ _(YbK(strlit "bal_idx_accts")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
- pose proof(w2n_lt hp);split.
+split.
*apply(Yr2 x t msg ltac:(lia));[intros a K;apply LK;right;right;now left|exact Warm].
*apply(Yih x t tx Fields);intros spec I;pose proof(YDe spec I).
unfold Yl;apply LK;right;left;unfold YC;rewrite Yo by lia;lia.
+intros a Hit;rewrite<-(Early a Hit);apply Low.
destruct Hit as[[<-|[<-|[<-|[<-|[]]]]]|[Lword _]];try rewrite Yo by lia;lia.
Qed.
End QbrD.
Module QbrE.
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
Import Qjc Qbkj QAV Qbkk QbZ1 Qbl5 QbrD QzT QbYJ QbWX Qbi9 QdA Qb3 QDp Qh1 Qas QZ QT Qag Qck Qan QaF QfC QaG Qah QaE QQ Qa9 Qbz Qac Qai Qaq QJ Qab QY QN Qdf SiteTracker QG.
Import Qui.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem Yh4t input ctxt initial k head cell dir floor packet stop address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Step:=fun y=>Yof s y bs pl rows n bo arr tx log buf address msg fence first lo kb in storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcC bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yj h=Yj s ->lreach opcode h site x ->YN site(strlit "emit_transfer_log")args ->QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step x ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\YrV x z bs tx msg.
Proof.
intros D boot main builder Step Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old PL BO Gx.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcF s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaL _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(YLc input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDT h x site args At Here))as Prefix.
assert(Slot:Yl s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YG9 s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yaa _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeX _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(Yai _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yv8 Trail))Eh)as Ex.
destruct En as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(YgtC input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDT h x site args At Here))as Rel.
refine((fun result=>conj(proj1 result)(YAX x y z bs tx msg(Yz1 x y bs tx msg eq_refl)(proj2 result))) (Yh4s input ctxt initial k head cell dir floor packet stop s y z ev rec l v bs pl rows n bo arr tx log buf address msg fence first lo kb D M0(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Into))Fr Ev Ex Packet Slot Header After Layout Good _(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old)Call PL BO(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx))).
intros _ owns Rt;exact(Ya4 x y _ _ _ _ _ eq_refl owns(proj1(Rel owns Rt))).
Qed.
End QbrE.
Module QbrF.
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
Import Qbkj QbSt QbWX QJD QDp Qas QmN QaG QaE QeG QeC QaK QaQ QN Qat Qae QZ Qaa QzT Qb8j Qb2 QnO QdJ Qw1 QQ QbrC Qui.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
  Theorem Yh4u {F} head cell dir floor packet stop(start s x t:state 64 F)ev bs pl rows n bo arr tx log buf address msg fence first lo kb(X:word 64->N->Prop)cursor top:let builder:=BuilderKeyBuffer buf in let Step:=fun y=>Yof s y bs pl rows n bo arr tx log buf address msg fence first lo kb in YF s ev ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->Step x ->Yn x cursor ->Yn t top ->aligned 3 top ->w2n cursor<=w2n top<=scratchStart ->memaddrs t=memaddrs x ->be t=be x -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag true;Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals x)k) -> (forall base len,X base len ->YcH s ev base len/\w2n msg+176<=w2n base/\ exists owns,Y7 x bs tx msg fence first owns/\owns base len) -> (forall a,w2n a+8<=w2n cursor ->(forall base len,X base len ->w2n a+8<=w2n base \/w2n base+len<=w2n a) ->memory t a=memory x a) ->mapped x ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t/\YrV x t bs tx msg.
Proof.
intros builder Step E After Layout Packet Old Ptr Pt Al Span Dom Byte Keys Owned Frame Mx PL BO(Pair& (Warm&Fields) &Early).
destruct(Y9Z s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet E)as(ws&item&L&Placed&Gap&Seed&Prefix).
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows&Cache).
pose proof Cache as(Cx&Apart&KeyBuf&hp&old&fresh&warm&Lay&Sep).
pose proof Lay as(Hp&Align&Lim&BT&TF&FM&F4&F5&BG&TG&L1&L2&L3&Gr&_).
assert(cursor=hp)by(unfold Yn in Ptr,Hp;rewrite Ptr in Hp;now injection Hp);subst cursor.
pose proof(Keys(strlit "bs")ltac:(cbn;tauto))as Bs.
pose proof(Keys(strlit "ts")ltac:(cbn;tauto))as Ts.
assert(Keep:forall a,YgDA bs tx msg log((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a A.
pose proof(Yt4 x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as Below.
apply Frame;[destruct A as[Cell|J];[now apply Below|unfold YC in J;lia]|].
intros data len Hit.
destruct(Owned _ _ Hit)as(_&Above&owns&Rt&O).
destruct A as[A|J];[|unfold YC in J;lia].
destruct(YfGi x bs tx msg fence first owns data _ Rt O Above)as(h&old' &fresh' &warm' &H&B1&B2&B3&Ready&Off).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->Ybi x hp r)by(intros r I;exact(proj1(proj1 Gr r I))).
assert(E1:old=old').
{ apply(Y3z x x hp h bs _ _ _ eq_refl L1 B1);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact I. }
assert(E2:fresh=fresh').
{ apply(Y3z x x hp h tx _ _ _ eq_refl L2 B2);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact I. }
assert(E3:warm=warm').
{ apply(Y3z x x hp h msg _ _ _ eq_refl L3 B3);intros r I;[apply Rl|apply Ready];apply in_or_app;right;exact I. }
subst old' fresh' warm'.
exact(Off a A). }
assert(Low:forall a,w2n a+8<=w2n fence ->memory t a=memory x a).
{ intros a Small;apply Frame;[lia|intros b k Seg;destruct(Owned b k Seg)as(_&Above&_);left;lia]. }
assert(LK:forall a,YiJ bs tx msg((old++fresh)++warm)a ->memory t a=memory x a)by(intros a I;exact(Keep a(or_introl I))).
split;[|exact(Yh4r x t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Lay Pt(proj1 Span)Dom Byte LK)].
split.
- refine(Yf11 x t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm Mx Pair Lay Pt Al Span Bs Ts _ _ Dom Byte Low LK).
+apply Keys;cbn;tauto.
+intros[];apply Keys;cbn;tauto.
- pose proof(w2n_lt hp);split.
+split.
*apply(Yr2 x t msg ltac:(lia));[intros a K;apply LK;right;right;now left|exact Warm].
*apply(Yih x t tx Fields);intros spec I;pose proof(YDe spec I).
unfold Yl;apply LK;right;left;unfold YC;rewrite Yo by lia;lia.
+intros a Hit;rewrite<-(Early a Hit);apply Low.
destruct Hit as[[<-|[<-|[<-|[<-|[]]]]]|[Lword _]];try rewrite Yo by lia;lia.
Qed.
End QbrF.
Module QbrG.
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
Import QbY9 QbZ5 Qbkh Qbkj QAV Qbkk QbWX QbrF QzT Qb3 QDp Qey Qcj QZ QT Qa2 QG3 Qck Qao QfC QaG QaE QzL QQ QjA Qac Qbm Qaq QJ QeC Qma QN Qjq SiteTracker Qc2 QiF Qae Qak.
Import Qui.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem Yh4v {F} head cell dir floor packet stop(start s h x t:state 64 F)pl rows n bo arr log buf address lo kb ev rec tail bs tx msg fence first hp site args body ls rt ret:let Q:=fun u=>Yof s u bs pl rows n bo arr tx log buf address msg fence first lo kb in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->YF s ev ->Ycb s x bs tx msg fence first ->Q x ->mapped h ->YF h ev ->YH ev ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yn s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->YcF s ev rec ->covered_step s x tx msg ->memaddrs x=memaddrs s -> (forall tab,Yl s ev 136=Word tab ->forall a,Yy3 s tab ev a ->memory x a=memory s a) ->YgH x ->lreach opcode h site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t/\YrV x t bs tx msg.
Proof.
intros Q Before After Layout Packet Es Pres Old M Ev Fr Res H Msg Tx(tab&ok&on&oo&oc&size&stride&Pub&R&Order&_&BoundRec&_)Step Dom Keep Heap At Here(vs&Args&Look&Tick)Run PL BO Gx.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(YpE _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Yv8 At))Ev)as Eu.
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mu)setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(Y2N _ _ _ Look)as(d&key&val& -> &T&K&V).
pose proof(Yf2 _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(Qey.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w& [= <-] &Arg).
assert(Slot:Yl x ev 136=Word tab).
{ unfold Yl;rewrite(Keep tab Pub _(or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(YgZ 136)=Some(ValWord d))in Arg.
rewrite(Ye4 x ev 136 tab Eu(Ycn x ev 136 Mu Fr ltac:(lia)eq_refl)Slot)in Arg.
injection Arg as<-.
set(y:=set_locals ls(dec_clock x)).
pose proof(YHg s x y tx msg Step(YOk x y tx msg eq_refl eq_refl eq_refl))as Sy.
assert(My:mapped y)by exact Mu.
pose proof Heap as(cursor&P&Lo&Max&A).
assert(Py:Yn y cursor)by exact P.
destruct(YHF(w2n cursor)y t _ My(ex_intro _ cursor(conj Py(conj(N.le_refl _)Max)))Run Logic.I)as(top&Pt&More&Cap).
destruct(Y0L y t _ My(ex_intro _ cursor(conj Py A))Run Logic.I)as(q&Qp&Al);rewrite Pt in Qp;injection Qp as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
refine((fun result=>conj(proj1 result)(YAX x y t bs tx msg(Yz1 x y bs tx msg eq_refl)(proj2 result))) (Yh4u head cell dir floor packet stop start s y t ev bs pl rows n bo arr tx log buf address msg fence first lo kb(YeO s ev)cursor top Es After Layout Packet(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old)Py Pt Al(conj More Cap)D Byte _ _ _ My PL BO(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx))).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(YbN _ _(YbK(strlit "bs")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+exact(YbN _ _(YbK(strlit "ts")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+exact(YbN _ _(YbK(strlit "bal_accounts")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+exact(YbN _ _(YbK(strlit "bal_idx_stor")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+exact(YbN _ _(YbK(strlit "bal_idx_accts")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
- intros base len Seg;destruct Res as(owns&Rt&Tickets).
destruct(Tickets ev rec(or_introl eq_refl)base len Seg)as(Own&Above).
split;[now left|split;[exact Above|exists owns]].
exact(conj(Ya4 x y _ _ _ _ _ eq_refl owns(Pres owns Rt))Own).
- intros a Low Clear.
exact(YgsL s y t ev tx msg hp a tab ok on oo oc size stride key(Word val)ret H Pub Order R Sy Dom(fun p B=>Keep tab Pub p(or_intror(or_intror B)))My Heap T K V Run(ex_intro _ cursor(conj Py Low))Clear).
Qed.
End QbrG.
Module QbrH.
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
Import Qjc QbrG QzT QbZ2 Qbkj QAV QbZ1 Qbl5 QbYJ Qb8R QbWX QbiD Qbi9 QbiB QdA Qb3 QbiH QDp Qro Qh1 Qas QZ QT Qag Qck Qan QaF QfC QaG Qah QaE QQ Qa9 Qbz Qac Qai Qaq QJ Qab QY Qnl QN Qdf SiteTracker QG.
Import Qui.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem Yh4w input ctxt initial k head cell dir floor packet stop address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Step:=fun y=>Yof s y bs pl rows n bo arr tx log buf address msg fence first lo kb in Ysd msg tx s ->Ygm s tx ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcC bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yj h=Yj s ->lreach opcode h site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step x ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\YrV x z bs tx msg.
Proof.
intros D boot main builder Step Orders Links Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old PL BO Gx.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcF s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaL _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(proj1(proj1 Good)ev Ev)as Log.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:Ycb s x bs tx msg fence first).
{ refine(YgSN h x site args(fun u=>Ycb s u bs tx msg fence first)Mh _ _ _ At Here).
- intros u w Data Dm By Pre owns Rt.
refine(Yje u w bs tx msg fence first owns(Pre owns Rt)Dm By _ _).
+intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path owns Rt.
exact(proj1(YgtC input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path owns Rt)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(YLc input ctxt initial k main start h u s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDT h u q argv A C))as Prefix.
assert(Slot:Yl s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YG9 s u ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).
pose proof(Yaa _ _ _ _ A)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeX _ _ _ _ _ _ _ _ _ Trail C Ent)as Into.
pose proof(eq_trans(proj2(Yai _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yv8 Trail))Eh)as Ex.
destruct Ent as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>set(y:=st)in*end.
exact(YgoI input ctxt initial k s y w ev rec bs tx msg fence first val D M0(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Into))Fr Ex Packet Log Header(Yfc s u y _ _ _ _ _ Pre(Ya4 u y _ _ _ _ _ eq_refl))R). }
destruct(Ygo6 input ctxt initial k main start s boot address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log(fun h' mid H E Path=>Y2q input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
exact(Yh4v head cell dir floor packet stop boot s h x z pl rows n bo arr log buf address lo kb ev rec tail bs tx msg fence first hp site args body ls rt v Before After Layout Good Ev Prev Old Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call PL BO Gx).
Qed.
End QbrH.
Module QbrI.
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
Import QaC QZ QT QU Qaa Qit QQ Qcy QsM Qbi QaK QN Qat Qau QaT QbC Qa0 QcN Qfk Qbl Qbh Qab QqS QgT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma Yh4x {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->forall base off, (base=tx/\ (off=8 \/off=40)) \/ (base=msg/\ (off=152 \/off=160)) ->Yl t base off=Yl s base off/\ forall h r,Yl s base off=Word(Yq r) ->YaS s h r ->YaS t h r.
Proof.
intros R M Run base off Peer.
pose proof R as(h&os&fs&ws&_&_&_&_&_&_&_&_&BG&_&Bl&_).
assert(Mem:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq s bs _ os YaJ Bl Mem)as(pre0&item0&post0&_& (Slot&_)).
destruct(YpW s t bs _ ret(proj1 M)BG Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
pose proof(Ycs s en bs pl rows n bo arr tx log builder msg fence first Entry R)as(hp&old&fresh&warm&H&Al&Lim&BT&TF&FM&Top&Fit&Bs&Ts&Block&Tx&Warm&Group&ND&Bounds).
destruct(Ybq en bs _ old YaJ Block Mem)as(pre&item&post&Eo& ((_&Cell) &_)).
unfold Yl in Cell;rewrite(f_equal(@memory _ _)Entry:memory en=memory s)in Cell.
pose proof(proj2 Slot)as Field;unfold Yl in Field;rewrite Field in Cell;injection Cell as Id.
unfold Ya in T;rewrite Id in T.
assert(It:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Eo;apply in_elt).
destruct(proj1 Group item It)as(Ready&Away).
pose proof(Yla en fin hp item key(n2w 1)rv Ready H Lim Me T K V Body)as W.
assert(Keep:forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YC b len a ->memory t a=memory s a).
{ intros b len a Own C;destruct(Bounds b len Own)as(L&Size&End).
rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<- (f_equal(@memory _ _)Entry:memory en=memory s).
exact(W b len a L Size End(proj1(YfK _ _)Away b len Own)C). }
split.
- unfold Yl;destruct Peer as[(-> & [->| ->])|(-> & [->| ->])].
+apply(Keep tx 72);[left;right;split;reflexivity|unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
+apply(Keep tx 72);[left;right;split;reflexivity|unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
+apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
+apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
- intros floor r S Tr.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(YeU s t floor r Tr D B).
assert(Bind:Yl en base off=Word(Yq r)).
{ unfold Yl;rewrite(f_equal(@memory _ _)Entry:memory en=memory s);exact S. }
assert(Side:List.In r fresh \/List.In r warm).
{
  assert(Side:exists spec items, (items=fresh \/items=warm) /\record_offset spec=off/\ exists specs,List.In spec specs/\List.Forall2(YaV en base)specs items).
{ destruct Peer as[(-> & [->| ->])|(-> & [->| ->])].
- exists(Build_record_table 8 20 24 32),fresh;split;[auto|split;[reflexivity|exists tx_rows;split;[now left|exact Tx]]].
- exists(Build_record_table 40 52 56 8),fresh;split;[auto|split;[reflexivity|exists tx_rows;split;[cbn;auto 10|exact Tx]]].
- exists(Build_record_table 152 20 24 4),warm;split;[auto|split;[reflexivity|exists message_access_rows;split;[now left|exact Warm]]].
- exists(Build_record_table 160 52 56 4),warm;split;[auto|split;[reflexivity|exists message_access_rows;split;[right;now left|exact Warm]]]. }
destruct Side as(sp&items&Which&Off&specs&Member&Rows).
destruct(Ybq _ _ _ _ sp Rows Member)as(p&q&rest&E& ((_&Read) &_)).
assert(I:List.In q fresh \/List.In q warm)by(destruct Which as[->| ->];[left|right];rewrite E;apply in_elt).
assert(Iq:List.In q((old++fresh)++warm))by(destruct I;apply in_or_app;[left;apply in_or_app;auto|auto]).
rewrite Off,Bind in Read;injection Read as Eq.
rewrite(Ya9 en floor hp r q(proj1(YiL s en _ _ Entry Tr)) (proj1(proj1 Group q Iq))Eq);exact I. }
assert(Ir:List.In r((old++fresh)++warm))by(destruct Side;apply in_or_app;[left;apply in_or_app;auto|auto]).
assert(Ne:Yq item<>Yq r).
{ intro Same.
assert(Cut:(old++fresh)++warm=pre++item::(post++fresh++warm))by(rewrite Eo;repeat rewrite<-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yq pre)(map Yq(post++fresh++warm))(Yq item)ND).
apply in_or_app;right;rewrite Same;apply in_map;apply in_or_app;right;apply in_or_app;auto. }
intros b len x Seg C.
destruct(proj1(proj1 Group r Ir))as(L&_&St&Rep).
destruct(YcI en hp _ _ _ _ Rep L St b len Seg)as(Low&Size&End).
rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<- (f_equal(@memory _ _)Entry:memory en=memory s).
exact(W b len x Low Size End(proj1(YfK _ _)(proj2 Group item r It Ir Ne)b len Seg)C).
Qed.
End QbrI.
Module QbrJ.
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
Import QaC QZ QT QU QKh Qaa Qit QQ QmE QsM Qbi QaK QN Qat Qau Qb9O QaT QbC Qa0 Qbr2 QcN Qfk.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Lemma Yh4y {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sp tab ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In sp tx_rows ->Yl s tx(record_offset sp)=Word tab ->mapped s ->Ya s(strlit "t")tab -> ((exists key value,Ya s(strlit "key")key/\Ya s(strlit "value")value/\ evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->forall base off,Y0k bs tx msg base off ->(off=8 \/off=40 ->record_offset sp<>off) ->Yl t base off=Yl s base off/\ forall h r,Yl s base off=Word(Yq r) ->YaS s h r ->YaS t h r.
Proof.
intros(hp&old&fresh&warm&H&Al&Lim&BT&TF&FM&Top&Fit&BG&TG&Block&Tx&Warm&Group&ND&Bounds)Sp Field M T Body.
destruct(Ybq _ _ _ _ sp Tx Sp)as(pre0&item&rest0&Eq0&Sl&_).
pose proof(proj2 Sl)as Read0;rewrite Field in Read0;injection Read0 as ->.
assert(It:List.In item fresh)by(rewrite Eq0;apply in_elt).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj1(proj1 Group item In))as Ready.
assert(Effect:memaddrs t=memaddrs s/\be t=be s/\ forall b len a,88<=w2n b ->24<=len ->w2n b+len<=w2n hp -> (forall c k,YV item c k ->YU b len c k) ->YC b len a ->memory t a=memory s a).
{ destruct Body as[(key&value&K&V&Run)|Run];destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);split;[exact D|split;[exact B|]|exact D|split;[exact B|]].
- intros b len a Low Size End Apart Cell.
assert(A:Yav(fun x n=>x=b/\n=len)item).
{ intros x nn c k(-> & ->);apply Apart. }
exact(Yla s t hp item key value ret Ready H Lim M T K V Run b len a Low Size End(proj1(YfK _ _)A b len(conj eq_refl eq_refl))Cell).
- intros b len a Low Size End Apart Cell.
apply(YwH s t item hp ret Ready(proj1 M)T Run).
intros(c&k&Seg&C);pose proof(Apart c k Seg);unfold YC,YU in*;lia. }
destruct Effect as(D&B&Keep).
set(O:=YS bs pl rows n bo arr tx log builder fence first).
assert(Owned:forall b len a,O b len ->YC b len a ->memory t a=memory s a).
{ intros b len a Ob Cell;destruct(Bounds b len Ob)as(Low&Size&End).
exact(Keep b len a Low Size End(fun c k=>proj2(proj1 Group item In)b len c k Ob)Cell). }
intros base off P Apart;split.
- unfold Yl;destruct P as[(-> & ->)|[(-> & [->| ->])|(-> & [->| ->])]].
+apply(Owned bs 80);[left;left;left;auto|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+apply(Owned tx 72);[left;right;split;reflexivity|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+apply(Owned tx 72);[left;right;split;reflexivity|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+apply(Owned fence(w2n first-w2n fence));[right;split;reflexivity|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+apply(Owned fence(w2n first-w2n fence));[right;split;reflexivity|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros h r Slot Tr;apply(YeU s t h r Tr D B).
pose proof(Yh4Y s bs tx msg old fresh warm base off h r hp _ Block Tx Warm Group P Slot Tr)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I&_)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
assert(Ne:Yq item<>Yq r).
{ destruct Loc as[Old|[(Fresh&spec&Member&E& ->)|Hot]].
- rewrite map_app in ND;pose proof(proj1(YOH _ _ ND))as Dist.
rewrite Eq0,app_assoc,map_app in Dist;cbn[map]in Dist.
intro Same;apply(List.NoDup_remove_2(map Yq(old++pre0))(map Yq rest0)(Yq item)Dist).
apply in_or_app;left;rewrite Same;apply in_map;apply in_or_app;auto.
- assert(Diff:record_offset sp<>record_offset spec).
{ rewrite E;apply Apart;destruct P as[(Q&_)|[(_&A)|(Q&_)]];try rewrite Q in*;lia. }
destruct(Ybq _ _ _ _ spec Tx Member)as(pre&q&rest&Eq&Binding).
rewrite map_app in ND;pose proof(proj1(YOH _ _ ND))as Dist;rewrite map_app in Dist.
apply(Yf3F s tx _ _ Tx(proj2(YOH _ _ Dist))sp spec _ _ Sp Member Diff Sl).
split;[exact(proj1(proj1 Binding))|now rewrite E].
- assert(Cut:(old++fresh)++warm=(old++pre0)++item::(rest0++warm))by(rewrite Eq0;repeat rewrite<-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND.
intro Same;apply(List.NoDup_remove_2(map Yq(old++pre0))(map Yq(rest0++warm))(Yq item)ND).
apply in_or_app;right;rewrite Same;apply in_map;apply in_or_app;auto. }
intros b len a Seg Cell.
pose proof(proj2 Group item r In I Ne)as Peer.
destruct(proj1(proj1 Group r I))as(Base&_&Str&Rep).
destruct(YcI s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
exact(Keep b len a Low Size End(fun c k=>Peer b len c k Seg)Cell).
Qed.
Lemma Yh4z {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sp tab ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In sp tx_rows ->record_offset sp<>8 ->record_offset sp<>40 ->Yl s tx(record_offset sp)=Word tab ->mapped s ->Ya s(strlit "t")tab -> ((exists key value,Ya s(strlit "key")key/\Ya s(strlit "value")value/\ evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->Yh4U s t bs tx msg.
Proof.
intros R Sp Not8 Not40 Field M T Body base off Peer.
refine(Yh4y s t bs pl rows n bo arr tx log builder msg fence first sp tab ret R Sp Field M T Body base off Peer _).
intros[->| ->];assumption.
Qed.
Lemma Yh50 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sp tab ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yam t bs pl rows n bo arr tx log builder msg fence first ->List.In sp tx_rows ->record_offset sp=64 ->Yl s tx(record_offset sp)=Word tab ->mapped s ->Ya s(strlit "t")tab -> ((exists key value,Ya s(strlit "key")key/\Ya s(strlit "value")value/\ evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->Yh4U s t bs tx msg.
Proof.
intros R _ Sp Off.
exact(Yh4z s t bs pl rows n bo arr tx log builder msg fence first sp tab ret R Sp ltac:(lia)ltac:(lia)).
Qed.
End QbrJ.
Module QbrK.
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
Import QZ QT QU Qit QQ QaK QN Qau QaT Qae QbC Qa0 Qab QcN Qbr2 Qbr3 QkJ Qbr5 QbrJ QeF QTC QR0 Qn9 QgT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma Yh51 {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr phase:let RM:=fun x=>Yam x bs pl rows n bo arr tx log builder msg fence first in RM s ->account_key_phase phase s tx addr ->mapped s ->Ya s(strlit "addr")addr ->evaluate(Yec 8 "addr",s)=(None,t) ->Ypq origin s bs tx msg -> (RM t/\Ypq origin t bs tx msg) /\(phase=true ->account_key_phase false t tx addr).
Proof.
intros RM R0 Ready M K Run(Reads&Pins).
assert(Post:RM t/\Y1V t tx/\(phase=true ->account_key_phase false t tx addr)).
{ destruct Ready as[(A&Hi&Fit)|Heap].
- destruct(Yda2 s t bs pl rows n bo arr tx log builder msg fence first addr R0 A Hi Fit M K Run)as(Rt&At).
exact(conj Rt(conj At(fun _=>or_introl(conj At(conj Hi Fit))))).
- destruct(Ydaf phase s t bs pl rows n bo arr tx log builder msg fence first addr R0 Heap M K Run)as(Rt&At).
split;[exact Rt|destruct phase].
+split;[|intro E;right;exact At]. destruct At as(h&r&H&S&Tr&W&_);exists h,r;auto.
+split;[exact At|discriminate]. }
destruct Post as(R&PostIndex&Repeat).
refine(conj(conj R _)Repeat).
pose proof R0 as(h0&os&fs&ws&H0&_&_&_&_&_&_&_&_&TG&_&Tx0&_).
destruct(Ybq s tx tx_rows fs(Build_record_table 8 20 24 32)Tx0(or_introl eq_refl))as(pre&item&post&Eq& (Slot&_)).
destruct(Yl4 s t 8 "addr" tx(Yq item)addr(proj1 M)TG Slot K Run)as(en&fin&rv&Tab&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Cell:Yl en tx 8=Word(Yq item)).
{ change(Yl(Yj en)tx 8=Word(Yq item));rewrite Entry;exact(proj2 Slot). }
pose proof(Yh4y en fin bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)_ rv(Ycs s en bs pl rows n bo arr tx log builder msg fence first Entry R0) (or_introl eq_refl)Cell Me Tab(or_introl(ex_intro _ addr(ex_intro _(n2w 1)(conj Key(conj V Body))))))as Keep.
assert(P:forall base off,Y0k bs tx msg base off ->off<>8 ->Yl t base off=Yl s base off/\ forall h r,Yl s base off=Word(Yq r) ->YaS s h r ->YaS t h r).
{ intros base off Kind N.
destruct(Yh4X s en bs tx msg Entry base off Kind)as(E&A).
destruct(Keep base off Kind ltac:(cbn[record_offset];intros;lia))as(B&C).
destruct(Yh4X fin t bs tx msg Exit base off Kind)as(D&F0).
split;[now rewrite D,B,E|].
intros h r Sl Tr;apply(F0 h r);[now rewrite B,E|apply(C h r);[now rewrite E|exact(A h r Sl Tr)]]. }
split.
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_).
destruct Reads as((hc&c&_&Sc&Rc&Wc) & ((ha&a&_&Sa&Ra&Wa) & (hb&b&_&Sb&Rb&Wb)) &Aa&Ak).
pose proof R as(hp&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&Bl&Tx&W&Group&_).
assert(Move:forall base off h r,Y0k bs tx msg base off ->off<>8 ->Yl s base off=Word(Yq r) ->YaS s h r ->Yl t base off=Word(Yq r) /\YaS t hp r).
{ intros base off h r Kind Ne Sl Tr.
destruct(P base off Kind Ne)as(E&Transfer).
pose proof(Transfer h r Sl Tr)as Post.
rewrite<-E in Sl.
pose proof(Yh4Y t bs tx msg old fresh warm base off h r hp _ Bl Tx W Group Kind Sl Post)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I&_)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
exact(conj Sl(conj(proj1(proj1 Group r I))(proj2 Post))). }
assert(Link:forall off,(off=152 \/off=160) ->Yky s msg off ->Yky t msg off).
{ intros off Km L stop Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(L h0 H0)as(r&Sl&Tr);exists r;exact(Move msg off h0 r(or_intror(or_intror(conj eq_refl Km)))ltac:(destruct Km;lia)Sl Tr). }
split;[|split;[|split]].
- destruct(Move tx 40 hc c ltac:(unfold Y0k;auto 7)ltac:(lia) (proj2 Sc)Rc)as(S&T).
exists hp,c;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sc)|exact S]|exact(conj T Wc)]].
- split.
+exact PostIndex.
+destruct(Move bs 72 hb b ltac:(unfold Y0k;auto 6)ltac:(lia) (proj2 Sb)Rb)as(S&T).
exists hp,b;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sb)|exact S]|exact(conj T Wb)]].
- apply Link;[auto 6|exact Aa].
- apply Link;[auto 6|exact Ak]. }
intros off I;rewrite(proj1(P msg off(or_intror(or_intror(conj eq_refl I)))ltac:(destruct I;lia)));exact(Pins off I).
Qed.
End QbrK.
Module QbrL.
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
Import QZ QT QU Qit QQ QaK QN Qau QaT Qae Qab QcN Qbr2 Qbr3 QkJ QbrI QbhZ QbhI Qbr5.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma Yh52 {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yam t bs pl rows n bo arr tx log builder msg fence first ->Yhe s bs addr ->mapped s ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Ypq origin s bs tx msg ->Ypq origin t bs tx msg.
Proof.
intros R0 R Ready M K Run(Reads&Pins).
pose proof(Yh4x s t bs pl rows n bo arr tx log builder msg fence first ret R0 M Run)as P.
split.
{ pose proof(Ygmt s t bs pl rows n bo arr tx log builder msg fence first addr ret R0 Ready M K Run)as PostIndex.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_).
pose proof R0 as(h0&_&_&_&H0&_).
destruct Reads as((hc&c&_&Sc&Rc&Wc) & ((ha&a&_&Sa&Ra&Wa) & (hb&b&_&Sb&Rb&Wb)) &Aa&Ak).
pose proof R as(hp&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&Bl&Tx&W&Group&_).
assert(Move:forall base off h r,((base=tx/\ (off=8 \/off=40)) \/ (base=msg/\ (off=152 \/off=160))) ->Yl s base off=Word(Yq r) ->YaS s h r ->Yl t base off=Word(Yq r) /\YaS t hp r).
{ intros base off h r Kind Slot Tr.
destruct(P base off Kind)as(E&Transfer).
pose proof(Transfer h r Slot Tr)as Post.
rewrite<-E in Slot.
pose proof(Yh4Y t bs tx msg old fresh warm base off h r hp _ Bl Tx W Group(or_intror Kind)Slot Post)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I&_)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
exact(conj Slot(conj(proj1(proj1 Group r I))(proj2 Post))). }
assert(Link:forall off,(off=152 \/off=160) ->Yky s msg off ->Yky t msg off).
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
End QbrL.
Module QbrM.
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
Import QeF QaD QbYW QcX Qas Q1u Qg2 QQf Qj9 Qab QT QU Qan Qah QSQ QQ QbM QtS Qn9 Qb9j Qac Qai QJ QY QaK QQ8 QN QG QbrK QbrL Qbr5 Qbr3 QbNK Qcy QbhI QgT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>Yam x bs pl rows n bo arr tx log builder msg fence first).
Variable origin:state 64 F.
Local Abbreviation Pin:=(fun x:state 64 F=>Ypq origin x bs tx msg).
Variables(root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->RM en ->evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->Pin en ->RM t/\Pin t.
Lemma Yh53(s t:state 64 F)key ret:reached root start block_lookup_tail s ->RM s ->Yfn s bs key ->Ya s(strlit "addr")key ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Pin s ->Pin t.
Proof.
intros Visit Tables Phase Addr Run Init.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(Yqn _ _ s t key ret Visit(proj1 Ms)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&Key&Write&Next&_&AtWitness&Read&Exit)].
- exact(pinned_frame origin s t bs tx msg Frame Init).
- assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Ms).
pose proof(Ycs s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
assert(Tz:RM marked).
{ destruct(YiX s mark bs key Entry Phase)as[(Linked&Lo&Hi)|Heap].
- exact(proj1(Yda1 mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Linked Lo Hi Mm Key Write)).
- exact(Ydaa mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Heap Mm Key Write). }
pose proof(pinned_frame origin s mark bs tx msg Entry Init)as Pm.
assert(Ready:Yhe mark bs key).
{ pose proof(proj1(proj2(proj1 Pm)))as Reads.
pose proof Tm as(hp&_&_&_&H&Al&_).
destruct(Yfvn mark bs key hp H Al(YiX s mark bs key Entry Phase))as(tab&Slot&h&r&Ph&Addr0&Row&K).
destruct(proj2 Reads)as(h0&r0&P0&Slot0&Row0&Size).
assert(r=r0)by(apply(Ya9 mark h h0 r r0(proj1 Row)(proj1 Row0));pose proof(proj2 Slot);pose proof(proj2 Slot0);congruence).
subst tab r0;exists h,r;auto 7.
}
pose proof(Yh52 origin mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Tz Ready Mm Key Write Pm)as Pz.
destruct(Witness before done_ ret AtWitness(Ycs marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)Read(pinned_frame origin marked before bs tx msg Next Pz))as(_&End).
exact(pinned_frame origin done_ t bs tx msg Exit End).
Qed.
Lemma Yh54(s t:state 64 F)key ret:reached root start(Yh guestFn_get_account_optional)s ->RM s ->account_key_phase true s tx key ->Yfn s bs key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->Pin s ->Pin t.
Proof.
intros Visit Tables Phase Block Addr Run Init.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=YnI(Yh guestFn_get_account_optional)).
destruct(YaE(Yec 8 "addr")tail s t ret eq_refl Run)as(u&Mark&Tail).
destruct(Yh51 origin s u bs pl rows n bo arr tx log builder msg fence first key true Tables Phase Ms Addr Mark Init)as(A&PhaseU).
pose proof(proj1 A)as Ru.
pose proof(Y10 s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YEQ s u key Addr Mark)as Au.
destruct(Yze _ _ u t key ret AtTail(proj1 Mu)Au Tail)as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(pinned_frame origin u t bs tx msg Same(proj2 A)).
- assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Mu).
pose proof(Ycs u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
destruct(Yh51 origin mark marked bs pl rows n bo arr tx log builder msg fence first key false Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM(pinned_frame origin u mark bs tx msg Entry(proj2 A)))as(C&_).
pose proof(Y10 mark marked bs pl rows n bo arr tx log builder msg fence first key Rm(YiX u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
pose proof(Yh53 marked last key value AtBlock(proj1 C)BlockZ(YEQ mark marked key AddrM MarkM)Read(proj2 C))as D.
exact(pinned_frame origin last t bs tx msg Exit D).
Qed.
End Account.
Theorem Yh55 origin input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account_optional)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,account_key_phase true s tx key ->Yfn s bs key ->Ya s(strlit "addr")key ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Ypq origin s bs tx msg ->Ypq origin t bs tx msg.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Init.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(Yh54 bs pl rows n bo arr tx log builder msg fence first origin(Yh guestFn_get_account_optional)s Ms _ s t key ret(reached_root _ _)RM Kp Kb Ka Run Init).
- intros x y rv AtW Rm Read I.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya8 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yyh input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
pose proof(YXr input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv D Where U P ltac:(lia)Rm Sponge Nib Before Read)as Ry.
split;[exact Ry|].
exact(Y8F origin x y bs pl rows n bo arr tx log builder msg fence first Rm Ry(proj2(Yh4c bs pl rows n bo arr tx log builder msg fence first x y hp Rm Ry H Dom Be Keep))Dom I).
Qed.
End QbrM.
Module QbrN.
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
Import Qbc QbrM Qbr5 Qbr2 QbZI QFl QT QU Qan Qah QQ QbM QtS Qn9 Qb9j Qac Qai QJ QY Q3H QaK QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Theorem Yh56 origin input ctxt initial k en t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_is_account_alive)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,account_key_phase true en tx key ->Yfn en bs key ->Ya en(strlit "addr")key ->Yam en bs pl rows n bo arr tx log builder msg fence first ->Ypq origin en bs tx msg ->Ypq origin t bs tx msg.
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
assert(Mid:YsS en y bs tx msg fence first).
{ refine(Yq2 en x y bs tx msg fence first(YwG en x _ _ _ _ _ eq_refl)_).
pose proof(Ya8 _ _ _ _ _ _ _ _ At Whole B)as Tl.
exact(YgSp input ctxt initial k x y _ lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Visit At)U P B ltac:(lia)Sponge key(account_key_phase_frame true en x tx key eq_refl Kp) (YiX en x bs key eq_refl Kb)eq_refl(YTs en x bs pl rows n bo arr tx log builder msg fence first RM eq_refl eq_refl eq_refl)). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdD _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
intros Pins.
pose proof(proj1(Mid _ RM))as Ry.
pose proof(Ya8 _ _ _ _ _ _ _ _ At Whole B)as Tl.
pose proof(Yh55 origin input ctxt initial k x y _ lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Visit At)U P B ltac:(lia)Sponge key(account_key_phase_frame true en x tx key eq_refl Kp) (YiX en x bs key eq_refl Kb)eq_refl(YTs en x bs pl rows n bo arr tx log builder msg fence first RM eq_refl eq_refl eq_refl) (pinned_frame origin en x bs tx msg eq_refl Pins))as Py.
lazymatch goal with|- Ypq _ ?fin _ _ _=>exact(Y8F origin y fin bs pl rows n bo arr tx log builder msg fence first Ry(YTs y fin bs pl rows n bo arr tx log builder msg fence first Ry Data Dom Byte) (Yh4W y fin bs tx msg(f_equal fst Data)Dom Byte)Dom Py)end.
Qed.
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
Import QaC QZ QT QU Qaa Qit QQ Qcy QsM Qbi QN Qat Qau QaT Qae Qab QcN Qfk Qbr2 Qbr3 QkJ Qa8 Qajc QoK QeG Qbr5 Qb91 QbjY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma Yh57 {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r key value ret:Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->List.In r((old++fresh)++warm) ->YaS s hp r ->Y0l hp r key ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ypq origin s bs tx msg ->Ypq origin t bs tx msg.
Proof.
intros(H&Al&Lim&BT&TF&FM&MF&FH&_&_&Bl&Tx&W&Gr&_&Bnd)IrG Tr RQ M T K V Run(((hc&c&_&Sc&Rc&Wc) & ((ha&a&_&Sa&Ra&Wa) & (hb&b&_&Sb&Rb&Wb)) &Aa&Ak) &Pins).
set(owns:=YS bs pl rows n bo arr tx log builder fence first)in*.
set(G:=(old++fresh)++warm)in*.
destruct(YgqR s t r hp key value ret Tr H Al Lim RQ M T K V Run)as(stop&r' &Pt&At' &Span&Ea&Eb&Es&Tr' &ApT).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byt&_).
assert(Rq:forall q,List.In q G ->forall segbase k,YV q segbase k ->88<=w2n segbase/\24<=k/\w2n segbase+k<=w2n hp).
{ intros q I segbase k Sg;destruct(proj1(proj1 Gr q I))as(Bq&Wq&Wide&Rep);exact(YcI s hp _ _ _ _ Rep Bq Wide segbase k Sg). }
assert(SF:forall segb len x,88<=w2n segb ->24<=len ->w2n segb+len<=w2n hp ->Yav(fun segbase k=>segbase=segb/\k=len)r ->YC segb len x ->memory t x=memory s x).
{ intros segb len x B1 B2 B3 Ap C.
exact(Yla s t hp r key value ret(proj1 Tr)H Lim M T K V Run segb len x B1 B2 B3(proj1(YfK _ _)Ap segb len(conj eq_refl eq_refl))C). }
assert(OwnK:forall segb len x,owns segb len ->YC segb len x ->memory t x=memory s x).
{ intros segb len x Ow C;destruct(Bnd segb len Ow)as(B1&B2&B3);apply(SF segb len x B1 B2 B3);[|exact C].
intros segbase k c0 k0[-> ->]Sr;exact(proj2(proj1 Gr r IrG)segb len c0 k0 Ow Sr). }
assert(RowK:forall q segb len x,List.In q G ->Yq q<>Yq r ->YV q segb len ->YC segb len x ->memory t x=memory s x).
{ intros q segb len x Iq Nq Sg C;destruct(Rq q Iq segb len Sg)as(B1&B2&B3);apply(SF segb len x B1 B2 B3);[|exact C].
intros segbase k c0 k0[-> ->]Sr;exact(proj2 Gr r q IrG Iq(fun E0=>Nq(eq_sym E0))segb len c0 k0 Sg Sr). }
split.
2:{ intros off I;rewrite<-(Pins off I);unfold Yl;apply(OwnK fence(w2n first-w2n fence));[right;auto|].
unfold YC;destruct I as[->| ->];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(Move:forall base off h q,Y0k bs tx msg base off ->Yl s base off=Word(Yq q) ->YaS s h q ->exists z,Yl t base off=Word(Yq z) /\YaS t stop z/\ Yq z=Yq q/\Yau z=Yau q).
{ intros base off h q Kind Slot Row.
assert(Cell:Yl t base off=Yl s base off).
{ unfold Yl;pose proof(w2n_lt hp);destruct Kind as[(-> & ->)|[(-> & [->| ->])|(-> & [->| ->])]].
- apply(OwnK bs 80);[left;left;left;auto|unfold YC;rewrite Yo by lia;lia].
- apply(OwnK tx 72);[left;right;auto|unfold YC;rewrite Yo by lia;lia].
- apply(OwnK tx 72);[left;right;auto|unfold YC;rewrite Yo by lia;lia].
- apply(OwnK fence(w2n first-w2n fence));[right;auto|unfold YC;rewrite Yo by lia;lia].
- apply(OwnK fence(w2n first-w2n fence));[right;auto|unfold YC;rewrite Yo by lia;lia]. }
pose proof(Yh4Y s bs tx msg old fresh warm base off h q hp _ Bl Tx W Gr Kind Slot Row)as Loc.
assert(Iq:List.In q G).
{ destruct Loc as[J|[(J&_)|J]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
destruct(classic(Yq q=Yq r))as[E|Ne].
- assert(q=r)by exact(Ya9 s h hp q r(proj1 Row)(proj1 Tr)E).
subst q;exists r';rewrite Cell,Slot,Ea;auto.
- exists q;split;[now rewrite Cell|split;[|auto]].
apply(YY9 t hp stop q);[|exact(proj1 Span)].
apply(YeU s t hp q(conj(proj1(proj1 Gr q Iq))(proj2 Row))Dom Byt).
intros x len y Seg C;exact(RowK q x len y Iq Ne Seg C). }
assert(Link:forall off,Y0k bs tx msg msg off ->Yky s msg off ->Yky t msg off).
{ intros off Kind L top Ptr;unfold Yn in Ptr,Pt;rewrite Pt in Ptr;injection Ptr as<-.
destruct(L hp H)as(z&Slot&R);destruct(Move msg off hp z Kind Slot R)as(q&S&P&_);exists q;auto. }
split;[|split;[|split]].
- destruct(Move tx 40 hc c ltac:(unfold Y0k;auto 6) (proj2 Sc)Rc)as(q&S&P&E&D).
exists stop,q;split;[exact Pt|split;[split;[rewrite Dom;exact(proj1 Sc)|exact S]|split;[exact P|]]].
rewrite D,E;exact Wc.
- split.
+destruct(Move tx 8 ha a ltac:(unfold Y0k;auto 6) (proj2 Sa)Ra)as(q&S&P&E&D).
exists stop,q;split;[exact Pt|split;[split;[rewrite Dom;exact(proj1 Sa)|exact S]|split;[exact P|]]].
rewrite D;exact Wa.
+destruct(Move bs 72 hb b ltac:(unfold Y0k;auto 6) (proj2 Sb)Rb)as(q&S&P&E&D).
exists stop,q;split;[exact Pt|split;[split;[rewrite Dom;exact(proj1 Sb)|exact S]|split;[exact P|]]].
rewrite D;exact Wb.
- apply Link;[unfold Y0k;auto 6|exact Aa].
- apply Link;[unfold Y0k;auto 6|exact Ak].
Qed.
Lemma Yh58 {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r key value ret:Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->List.In r((old++fresh)++warm) ->YaS s hp r ->YpV(Yq r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r)) (Yc5(table_arrays_at r))(table_stride r)key(Yau r) ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ypq origin s bs tx msg ->Ypq origin t bs tx msg.
Proof.
intros Lay Member Tr Key.
exact(Yh57 origin s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r key value ret Lay Member Tr(or_intror Key)).
Qed.
End QbrO.
Module QbrP.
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
Import Qjc QbYP Qas QZ QT QU Qcl Qaa QQ Qbz Qab QkQ QN Qau Qae QcN Qad.
Import Qbr2 Qbr5 QbrO QaK FirstDirectRows.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.
Import alignment.
Lemma Yh59 {F}(origin s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b rv:mapped s ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return rv),t) ->Ypq origin s bs tx msg ->Ypq origin t bs tx msg.
Proof.
intros M(N&Ix&LF&LH)Addr E.
destruct(YaL _ _ _ N)as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YyR s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yl s ev 168=Word(Yq a))by(rewrite TA;apply Ybt).
assert(S152:Yl s msg 152=Word(Yq a))by(rewrite TA,(proj1 Links);apply Ybt).
destruct(YgQL s t ev a _ rv Fr M Act S168 Addr E)as[Frame|(entry&fin&ret&Start&End&T&K&V&SetCall)].
- exact(pinned_frame origin s t bs tx msg Frame).
- intros Pins;apply(pinned_frame origin fin t bs tx msg End).
assert(Me:mapped entry)by(change(mapped(Yj entry));rewrite Start;exact M).
assert(Pe:Yn entry hp)by(change(Yn(Yj entry)hp);rewrite Start;exact Hp).
assert(Slot:Yl entry msg 152=Word(Yq a))by(change(Yl(Yj entry)msg 152=Word(Yq a));rewrite Start;exact S152).
pose proof(Yij s entry hp a(f_equal(@memory 64 _)Start)(f_equal(@memaddrs 64 _)Start)(f_equal(@be 64 _)Start)Row)as Re.
assert(Width:w2n(ev+n2w 240)%w+Yau a<=dimword 64)by(now rewrite Bytes).
assert(Rt:Yam entry bs pl rows n bo arr tx log builder msg fence first)by(exact(Yhb s entry _ _ _ _ _ _ _ _ _ _ _ _ RM(f_equal(@memory 64 _)Start)(f_equal(@globals 64 _)Start)(f_equal(@memaddrs 64 _)Start)(f_equal(@be 64 _)Start))).
destruct Rt as(h&u&v&w&L).
pose proof L as(H&_&_&_&_&_&_&_&_&_&Bl&Tx&W&Gr&_).
unfold Yn in Pe,H;rewrite Pe in H;injection H as<-.
refine(Yh57 origin entry fin bs pl rows n bo arr tx log builder msg fence first hp u v w a _ _ ret L _ Re(or_introl(conj Hi Width))Me T K V SetCall(pinned_frame origin s entry bs tx msg Start Pins)).
destruct(Yh4Y entry bs tx msg u v w msg 152 hp a hp _ Bl Tx W Gr(or_intror(or_intror(conj eq_refl(or_introl eq_refl))))Slot Re)as[I|[(I&_)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto].
Qed.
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
Import QeF QbYW QbcE QT QU Qan Qah QSQ QQ QbM Qac Qai QJ QnN QY QaK QQ8 QN Qau QG QaT QZ Qae Qbr2 Qbr3 QbrL Qbr5 QbrO QgT Qab.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem Yh5A origin input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account_optional)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Yfr s tx 8 20 key ->Yfr s bs 72 20 key ->Ya s(strlit "addr")key ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Ypq origin s bs tx msg ->Ypq origin t bs tx msg.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Init.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(proj2(YgYh bs pl rows n bo arr tx log builder msg fence first(Yh guestFn_get_account_optional)s Ms(fun x=>Ypq origin x bs tx msg)_ _ _ _ s t key ret(reached_root _ _)RM Kp Kb Ka Run Init)).
- intros x y R E I;exact(pinned_frame origin x y bs tx msg E I).
- intros x y addr R T Mx Kx A Mark I.
pose proof R as(_&_&_&_&_&_&_&_&_&_&_&_&_&TG&_).
pose proof Kx as(_&item&_&Slot&_).
destruct(Yl4 x y 8 "addr" tx(Yq item)addr(proj1 Mx)TG Slot A Mark)as(en&fin&ret0&Tab&Key&V&Entry&Body&Exit).
destruct(Ycs x en bs pl rows n bo arr tx log builder msg fence first Entry R)as(hp&old&fresh&warm&Lay).
destruct(YoN x en tx 8 20 addr Entry Kx)as(h&q&H&Sq&Tr&Wq&Q).
pose proof Lay as(Ptr&_&_&_&_&_&_&_&_&_&Bl&Tx&Wa&Gr&_).
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
pose proof(proj2 Sq)as Fld;change(Yl(Yj en)tx 8=Word(Yq q))in Fld.
rewrite Entry in Fld;change(Yl x tx 8=Word(Yq q))in Fld.
rewrite(proj2 Slot)in Fld;injection Fld as Same;rewrite Same in Tab.
apply(pinned_frame origin fin y bs tx msg Exit).
refine(Yh58 origin en fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm q addr(n2w 1)ret0 Lay _ Tr Q _ Tab Key V Body(pinned_frame origin x en bs tx msg Entry I)).
+pose proof(Yh4Y en bs tx msg old fresh warm tx 8 hp q hp _ Bl Tx Wa Gr(or_intror(or_introl(conj eq_refl(or_introl eq_refl)))) (proj2 Sq)Tr)as L.
destruct L as[L|[(L&_)|L]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto].
+change(mapped(Yj en));now rewrite Entry.
- intros x y addr v R T Mx(hp&q&H&Sq&Tr&Wq&Q)A Mark I.
refine(Yh52 origin x y bs pl rows n bo arr tx log builder msg fence first addr v R T _ Mx A Mark I).
exists hp,q;exact(conj H(conj Sq(conj Tr(conj Wq(or_intror Q))))).
- intros x y rv AtW Rm Read I.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya8 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yyh input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
pose proof(YXr input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv D Where U P ltac:(lia)Rm Sponge Nib Before Read)as Ry.
split;[exact Ry|].
exact(Y8F origin x y bs pl rows n bo arr tx log builder msg fence first Rm Ry(proj2(Yh4c bs pl rows n bo arr tx log builder msg fence first x y hp Rm Ry H Dom Be Keep))Dom I).
Qed.
End QbrQ.
Module QbrR.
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
Import QjI QgL QbrM QFG Qbr3 Qbr5 QdA QbZI QFl Qbi2 QbrQ QT QU Qan Qgo QbM Qai QJ QY Qbi QaK QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yh5B(origin:S)input ctxt initial k(s t:S)key lower bs pl rows n bo arr tx log builder msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let getter:=Yh guestFn_get_account in let Tables:=fun u:S=>Yam u bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call boot getter s ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->Tables s ->Ya s(strlit "addr")key ->Yct bs tx msg fence first s key ->w2n YG<=w2n bs ->evaluate(getter,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ypq origin s bs tx msg ->Tables t/\Ypq origin t bs tx msg.
Proof.
intros D boot getter Tables Site U P I Addr Key Floor Call Time Pins.
set(R:=fun u:S=>Tables u/\Ypq origin u bs tx msg).
refine(YNY input ctxt initial k getter s s t ret R D Site(reached_root _ _)(conj I Pins)_ _ _ _ Call).
- intros u w Frame(L&Read).
exact(conj(proj1(Yh4a bs pl rows n bo arr tx log builder msg fence first u w L Frame)) (pinned_frame origin u w bs tx msg Frame Read)).
- intros u((hp&_&_&_&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_) &_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next(Live&Read)F.
pose proof(YJu u w bs pl rows n bo arr tx log builder msg fence first hp next Live F)as Post.
destruct F as[Before _ _ _ _ _ Dom Byte Keep].
split;[exact Post|].
exact(Y8F origin u w bs pl rows n bo arr tx log builder msg fence first Live Post(proj2(Yh4c bs pl rows n bo arr tx log builder msg fence first u w hp Live Post Before Dom Byte(fun a _=>Keep a)))Dom Read).
- intros en last rv At Fr Ad(L&Read)Opt.
pose proof(Ya8 _ _ _ _ _ _ _ _ At Call Opt)as Tl.
pose proof(QY.reached_trans _ _ _ _ _ _ Site At)as Visit.
pose proof(proj1 Read)as(Cache&Ix&_).
destruct Key as[Key|Created].
+assert(Mode:Yem en bs tx key).
{ destruct Key as[Low|Hi];[exact(YpT en bs pl rows n bo arr tx log builder msg fence first key(conj L(conj Cache Ix))Low)|now left]. }
destruct(Ygr en bs tx key Ix Mode)as(Tx&Bl).
split.
*exact(proj1(YgSp input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Opt ltac:(lia)Floor key Tx Bl(Ad key Addr)L _ L)).
*exact(Yh55 origin input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Opt ltac:(lia)Floor key Tx Bl(Ad key Addr)L Read).
+destruct(YlY en bs tx msg fence first key(Yci s en _ _ _ _ _ _(fun X V=>proj1(YwG s en bs tx msg fence first Fr X V))Created)Ix)as(Tx&Bl).
split.
*exact(proj1(Ygnp input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Opt ltac:(lia)Floor key Tx Bl(Ad key Addr)L _ L)).
*exact(Yh5A origin input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Opt ltac:(lia)Floor key Tx Bl(Ad key Addr)L Read).
Qed.
End QbrR.
Module QbrS.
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
Import extra.
Import alignment.
Import Ast HostMemory.
Import QjI Qjc QbrN QbYR QzY Qbi0 QbrP QbrR Qbr5 QdA Qb3 Qh1 Qas QT QU Qan Qaa Qgo QQ Qa9 Qbz Qac Qai Qaq QJ Qab QY QN SiteTracker QG Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Section WarmRead.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Lemma Yh5C origin(h x z:state 64 F)root stack ev rec tail l a b site args body ls rt v:mapped h ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->lreach opcode h site x ->YN site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Ypq origin x bs tx msg ->Ypq origin z bs tx msg.
Proof.
intros M B At Here En Run Old.
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
exact(Yh59 origin y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v Mx(Ygq o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)eq_refl Run(pinned_frame origin x y bs tx msg eq_refl Old)).
Qed.
End WarmRead.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem Yh5D origin input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start main sys ->reached main sys opcode h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n bs ->mapped h ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->lreach opcode h site x ->YN site(strlit "is_account_alive")args ->QJ.entry_call x(strlit "is_account_alive")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ypq origin x bs tx msg ->Ypq origin z bs tx msg.
Proof.
intros D start main builder Sys Hit U P Sponge M B At Here En Run Bound Old.
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Into.
destruct(YVk h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Sponge At Here)as(Ix&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(YaL _ _ _(proj1 B))as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof(Yi1 x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(Ygr y bs tx(ev+n2w 240)%w(proj2(proj2 I))(or_introl(conj Hi Fit)))as(Tx&Bl).
exact(Yh56 origin input ctxt s0 k y z v lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Into))U P Run Bound Sponge _ Tx Bl eq_refl(proj1 I) (pinned_frame origin x y bs tx msg eq_refl Old)).
Qed.
Theorem Yh5E origin input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start main sys ->reached main sys opcode h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n bs ->mapped h ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->Yj h=Yj o ->YcC bs tx msg fence first o ev ->Yal bs tx ->lreach opcode h site x ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ypq origin x bs tx msg ->Ypq origin z bs tx msg.
Proof.
intros D start main builder Sys Hit U P Sponge M B Eq Loc Order At Here En Run Bound Old.
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Into.
destruct(Ygni input ctxt s0 k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z D(reached_trans _ _ _ _ _ _ Sys Hit)U P M Eq B Loc Sponge Order At Here En Run Bound)as(key&Key&Ix&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(reached_trans _ _ _ _ _ _ Hit Into)as Path.
pose proof(Yi1 x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
assert(A:Ya y(strlit "addr")key)by reflexivity.
exact(proj2(Yh5B origin input ctxt s0 k y z key lower bs pl rows n bo arr tx log builder msg fence first v D(reached_trans _ _ _ _ _ _ Sys Path)U P(proj1 I)A(YgL x y bs tx msg fence first key(Ya4 x y bs tx msg fence first eq_refl)Key)Sponge Run Bound(pinned_frame origin x y bs tx msg eq_refl Old))).
Qed.
End QbrS.
Module QbrT.
Import QcY Qd1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjc Qbki Qbkl Qbkm Qbkk Qbkn QdA QDp Qas QT Qe0 Qan QaF Qah QaE QQ Qa9 Qbz Qac Qai Qaq QJ Qab QN SiteTracker QG.
Import Qbl4 Qro Qb8R Qbkj QblB QbWX QblE Qbr7 Qbr9 QbrA QbrB QzT Qd3 QbrE QbrH QbrS Qui.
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
Local Abbreviation Step:=(fun x:S=>Yof s x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Context(head:S)(cell dir:word 64)(floor:N)(packet stop:word 64).
Local Abbreviation G:=(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Definition destruct_move_site sys lower:Prop:=forall h site args x body ls rt v z,reached(Yh guestFn_process_unchecked_system_transaction)sys opcode h ->Yj h=Yj s ->lreach opcode h site x ->YN site(strlit "move_ether")args ->G x ->Step x ->QJ.entry_call x(strlit "move_ether")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->G z/\YrV x z bs tx msg.
Theorem Yh5F input ctxt s0 k sys t lower root stack ev rec tail l a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ysd msg tx s ->Ygm s tx ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcC bs tx msg fence first s ev ->Yal bs tx ->eval s Yaq=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G s ->destruct_move_site sys lower ->G t/\YrV s t bs tx msg.
Proof.
intros D start main Sys Site U P Time Floor Before After Orders Marks Packet Layout B Loc Order Fetch Run PL O BA Low SP Nib OriginHead FP FB Gs Mut.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Sys)as M.
destruct(YaL _ _ _(proj1 B))as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1(proj2 B))))as St.
refine(Yh4j s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After head cell dir floor packet stop main sys t lower ev rec M(proj1 St)Site Fetch Fr Gap(YcS s ev rec St)Time _ _ Gs Run).
2:{ intros x Old.
destruct(Y9Z s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet(proj1(proj1 St)))as(ws&item&items&Placed&Gap0&Seed&Prefix).
destruct(Old ws item items Placed Gap0 Seed Prefix)as(_&_&_&_&hp&o&f&w&Lay&_).
exists hp,o,f,w;exact Lay. }
intros h site f args x body ls rt v z Hit Eq Name At Here(Gx&Old)En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Ygq s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
destruct(YfyU start s bs pl rows n bo arr tx log buf address msg fence first lo kb Layout(proj1(proj2(proj2(proj2 B))))Orders Marks)as(Init&Journal).
assert(Post:G z/\YrV x z bs tx msg).
{ destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- split.
2:{ intros R;exact(Yh5C s bs pl rows n bo arr tx log buf msg fence first x h x z root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call(conj R(fun _ _=>eq_refl))). }
exact(Yh4n s bs pl rows n bo arr tx log buf msg fence first Before After head h x z cell dir floor packet stop root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Low ltac:(lia)Gx).
- split.
2:{ intros R;exact(Yh5D x input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower bs pl rows n bo arr tx log buf msg fence first D Sys Hit U P Floor Mh Bh At Here En Call Bound(conj R(fun _ _=>eq_refl))). }
exact(Yh4q input ctxt s0 k sys head cell dir floor packet stop h x z s root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh Eq At Here En Call Old Packet PL O BA Low SP Nib OriginHead Gx).
- split.
2:{ intros R;exact(Yh5E x input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower bs pl rows n bo arr tx log buf msg fence first D Sys Hit U P Floor Mh Bh Eq Loc Order At Here En Call Bound(conj R(fun _ _=>eq_refl))). }
exact(Yh4o input ctxt s0 k sys head cell dir floor packet stop h x z s root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh Eq Loc Order At Here En Call Bound Old Packet PL O BA Low SP Nib OriginHead Gx).
- exact(Mut h site args x body ls rt v z Hit Eq At Here Gx Old En Call Bound).
- exact(Yh4t input ctxt s0 k head cell dir floor packet stop address lo kb sys s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old FP FB Gx).
- exact(Yh4w input ctxt s0 k head cell dir floor packet stop address lo kb sys s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Orders Marks Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old FP FB Gx). }
split;[split;[exact(proj1 Post)|]|exact(proj2 Post)].
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exact(YgsV s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After h x z root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Old).
- exact(YgsT input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh At Here En Call Old).
- exact(YgsU input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh Eq Loc Order At Here En Call Bound Old).
- exact(YgtB input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old).
- exact(YgtJ input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old).
- exact(YgtM input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Orders Marks Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old).
Qed.
End Sites.
End QbrT.
Module QbrU.
Import QcY Qd1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjI QgL QdA Qas QT QU Qan Qvx Qah QaE Qgo QQ Qai QJ QN Qdf Qau QG QaT QXr QzT QbjL QbjT Qd3.
Import Parameters SourceSemantics.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.
Theorem Yh5G input ctxt s0 k head cell dir floor packet stop sys y z v lower bs pl rows n bo arr tx log buf address msg fence first lo items key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let R:=fun x=>YbL x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account)y ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account,y)=(Some(panSem.Return v),z) ->lower<=clock z ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ybu y bs pl rows n bo arr tx log builder msg fence first ->Ya y(strlit "addr")key ->Yct bs tx msg fence first y key ->R y ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros D start main builder R Sys Path U P Run Bound Sponge Before After(Tables&Ix&_)A Key Rows PL O BA Low SP Nib OriginHead Gy.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct Key as[Sep|New].
- assert(Mode:Yem y bs tx key).
{ destruct Sep as[Small|Hi];[exact(transfer_low_key y bs pl rows n bo arr tx log builder msg fence first key(conj Tables Ix)Small)|now left]. }
destruct(Ygr y bs tx key Ix Mode)as(Kp&Kb).
exact(YgqA input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key v D M0 Sys Path U P Gy PL Before ltac:(lia)O BA Low SP Nib OriginHead Kp Kb A Run Bound).
- destruct(YlY y bs tx msg fence first key New Ix)as(Tx&Bl).
refine(proj1(YgqK input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo key v D M0 Sys Path U P Gy _ PL Before After O BA Low SP Nib OriginHead Tx Bl A Run Bound)).
destruct Rows as(prior& (rn&State) &Floor);exists prior;split;[exists rn,items;exact State|exact Floor].
Qed.
End QbrU.
Module QbrV.
Import QcY Qd1.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.
Import Qjo QbYC QbZE QbY9 Qbi3 QgL Qbi5 Qbkz Qbl0 Qbki Qbfg Qbkk QTy Qfg QdA QbY8 QbZI QFl Qb3 QDp QXr Qbl2 QEj QE4 Qas QT QEd QU QcF Qan Qah Quh Qm2 QaE QQ QbM Qa9 QfP Qac Qai QdK Qaf QJ QbX QY QN Qdf QG Qay Qby Qak QE7 QbMW Q2Q Qbkj Qaj QaG QzT QbrU QbrF QbWX Qui Qd3.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).
Local Example get_declaration:FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeZ get=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import Qui Qbr2 Qbr5 Qbr3 QbrR Qbi QaK Qab.
Lemma Yh5H {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yam x bs pl rows n bo arr tx log builder msg fence first ->Yam y bs pl rows n bo arr tx log builder msg fence first ->Yh4U x y bs tx msg ->memaddrs y=memaddrs x ->YrV x y bs tx msg.
Proof.
intros Rx Ry Peers D R.
exact(Y8F x x y bs pl rows n bo arr tx log builder msg fence first Rx Ry Peers D(conj R(fun _ _=>eq_refl))).
Qed.
Theorem Yh5I head cell dir floor packet stop ev input ctxt initial k sys origin en fin value lower buf address lo kb bs pl rows n bo arr tx log msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Step:=fun y=>Yof origin y bs pl rows n bo arr tx log buf address msg fence first lo kb in let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start main sys ->reached main sys move en ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n(YD bs)+64<=w2n log ->Step en ->R en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient -> (YcG bs sender \/Ycj en bs tx msg fence first sender) -> (YcG bs recipient \/Ycj en bs tx msg fence first recipient) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in YF origin ev ->YfY origin bs pl rows n bo arr tx log buf address msg fence first lo ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G en -> (forall u last rv key,reached move en(Yh guestFn_modify_state_commit)u ->Step u ->R u ->G u ->Ya u(strlit "addr")key ->Yct bs tx msg fence first u key ->evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return rv),last) ->G last/\YrV u last bs tx msg) ->G fin/\YrV en fin bs tx msg.
Proof.
intros D start main builder Step R Sys FromSys Layout High Initial Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap G Ev Packet PL O BA LowFloor SP Nib OriginHead FP FB Ge Commit.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys FromSys)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(Q:=fun x:state 64 HostMemory=>forall y:state 64 HostMemory,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->G y).
assert(LiftG:forall x,mapped x ->G x ->Q x).
{ intros x Mx Gx y Same Dom Byte.
refine(Yv2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Dom Byte _ _ _ Gx).
- intros;now rewrite(f_equal snd Same:globals y=globals x).
- now rewrite(f_equal snd Same:globals y=globals x).
- intros;now rewrite(f_equal fst Same:memory y=memory x). }
set(P:=fun x=>YrV en x bs tx msg/\ Q x/\ Step x/\ R x/\ YNe en x bs tx msg fence first).
assert(Range:forall addr,YcG bs addr ->Yos tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
assert(Work:forall ws item,Qjo.YbS origin ws item kb bs pl rows n bo arr tx log builder msg fence first ->QbX.Ya6 start ws).
{ intros ws item Prefix;destruct Layout as(w&row&_&W&_&_&_&C&_).
destruct(live_cache_unique origin ws item w row(proj1 Prefix)(proj1 C))as(-> & ->);exact W. }
assert(Done:P fin ->G fin/\YrV en fin bs tx msg)by(intros(E&Qf&_);exact(conj(Qf fin eq_refl eq_refl eq_refl)E)).
apply Done.
apply(Ygt8 en fin P value M(conj(Yz1 en en bs tx msg eq_refl)(conj(LiftG _ M Ge)(conj Initial(conj Live(YtW en en bs tx msg fence first eq_refl eq_refl eq_refl))))));[| | | | |exact Whole].
- intros x y Same Domain Byte(Replay&Qx&Old&Tables&Word);split.
{ refine(YAX en x y bs tx msg Replay _).
exact(Yh5H x y bs pl rows n bo arr tx log builder msg fence first(proj1 Tables) (proj1(Yef x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables)) (Yh4W x y bs tx msg(f_equal fst Same)Domain Byte)Domain). }
split.
{ intros z A B C;exact(Qx z(eq_trans A Same)(eq_trans B Domain)(eq_trans C Byte)). }
split.
{ apply(YgsP origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y);[|exact Old].
exact(conj(f_equal snd Same)(conj Domain(conj Byte(fun a _=>f_equal(fun p=>fst p a)Same)))). }
split.
+exact(Yef x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+exact(YEN en x y bs tx msg fence first Word(YtW x y bs tx msg fence first Same Domain Byte)).
- intros x(_&_&_& (Tables&_) &_);destruct Tables as(hp&old&fresh&warm&Ptr&Al&Max&_);exists hp;auto.
- intros x y hp top Mx My(Replay&Qx&Old& (Tables&Idx&Floor&Links) &Word)Frame Upper Keys;split.
{ pose proof(YJu x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Frame)as Post.
destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
exact(YAX en x y bs tx msg Replay(Yh5H x y bs pl rows n bo arr tx log builder msg fence first Tables Post(proj2(Yh4c bs pl rows n bo arr tx log builder msg fence first x y hp Tables Post Ptr Dom Byte(fun a _=>Below a)))Dom)). }
split.
{ apply(LiftG _ My).
destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
refine(proj1(Yh4u head cell dir floor packet stop start origin x y ev bs pl rows n bo arr tx log buf address msg fence first lo kb(fun _ _=>False)hp top Ev After Layout Packet Old Ptr Pt Al Span Dom Byte _ _ _ Mx FP FB(Qx x eq_refl eq_refl eq_refl))).
- intros name Hit;apply Keys;destruct Hit as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- intros b len Bad;contradiction.
- intros a Small _;exact(Below a Small). }
split.
{ intros ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows&Cache).
destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
exact(fresh_layout x y hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb(@Build_fresh_output _ _ _ _ _ Ptr Pt Al Span Keys Dom Byte(fun a _=>Below a)Upper)Sponge(proj1(Work ws item Prefix))Before After Rows Cache). }
split.
+exact(Ysm x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+pose proof(Ysm x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame)as Post.
refine(YEN en x y bs tx msg fence first Word(conj _(Yxh x y bs tx msg fence first hp top Frame))).
destruct Frame as[Ptr Pt Al Span _ _ Dom Byte Early].
refine(Y7D x y tx msg hp top Ptr Pt(proj1 Span)Dom Byte(marked_links x tx Links)_).
exact(YgPc x y bs pl rows n bo arr tx log builder msg fence first hp Tables(proj1 Post)Ptr Dom Byte(fun a _=>Early a)).
- intros site args Here x body ls rt r y At(Replay&Qx&Old&Tables&Word)Enter Run Flow.
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YcN x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs&_&Lookup&_);pose proof(Yak x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in*.
pose proof(YbD _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(Ya8 _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(Yef x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:Ycb en z bs tx msg fence first).
{ intros X V;exact(Ya4 x z _ _ _ _ _ eq_refl X(proj1(proj2 Word X V))). }
assert(Case:exists key,Ya z(strlit "addr")key/\ (YcG bs key \/Ycj z bs tx msg fence first key)).
{ destruct(YO7 en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(Yci en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(Yci en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key&Addr&Safe).
assert(Out:R y/\YNe z y bs tx msg fence first).
{ destruct Safe as[K|K].
- split.
+exact(proj1(YWd input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v D Visit Releases Saved Tz Addr K Sponge Run Time)).
+exact(conj(YgSj input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key D Visit Releases Saved Run Time Sponge Addr K Tz) (Y7X input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key D Visit Releases Saved Run Time Sponge Addr K Tz)).
- exact(Ygnr input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key D Visit Releases Saved Run Time Sponge Addr K Tz). }
split.
{ refine(YAX en x y bs tx msg Replay _).
intros Rx.
exact(proj2(Yh5B x input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v D Visit Releases Saved(proj1 Tz)Addr Safe Sponge Run Time(pinned_frame x x z bs tx msg eq_refl(conj Rx(fun _ _=>eq_refl))))). }
split.
{ pose proof(path_mapped _ _ _ _ Map Visit)as Mz.
apply(LiftG _(YI _ _ _ _ Run Mz)).
destruct(Y9Z origin bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet Ev)as(ws&item&items&Placed&Gap&Seed&Prefix).
exact(Yh5G input ctxt initial k head cell dir floor packet stop sys z y v lower bs pl rows n bo arr tx log buf address msg fence first lo items key D Sys(reached_trans _ _ _ _ _ _ FromSys Seen)Releases Saved Run Time Sponge Before After Tz Addr Safe(proj1(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z eq_refl Old ws item items Placed Gap Seed Prefix))PL O BA LowFloor SP Nib OriginHead(Qx z eq_refl eq_refl eq_refl)). }
split.
{ intros ws item L Placed Gap Seed Prefix.
destruct(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z eq_refl Old ws item L Placed Gap Seed Prefix)as(Rows&Cache).
exact(Ygt6 input ctxt initial k sys z y v lower ws item kb bs pl rows n bo arr tx log buf address msg fence first lo L key D Sys(reached_trans _ _ _ _ _ _ FromSys Seen)Releases Saved Run Time(Work ws item Prefix)Sponge Before After Tz Addr Safe Rows Cache). }
exact(conj(proj1 Out)(YEN en x y bs tx msg fence first Word(YEN x z y bs tx msg fence first(YtW x z bs tx msg fence first eq_refl eq_refl eq_refl)(proj2 Out)))).
- intros u last rv Seen(Replay&Qu&Old&Ready&Word)Run.
assert(Lift:forall key,YcG bs key \/Ycj en bs tx msg fence first key ->Yos tx key \/Ycj u bs tx msg fence first key).
{ intros key[K|K];[left;exact(Range key K)|right;exact(Yci en u _ _ _ _ _ _(fun X V=>proj1(proj2 Word X V))K)]. }
destruct(Ygnu en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready Sender Recipient(Lift _ SenderRange) (Lift _ RecipientRange)Order Buffer Before After Log Cap Seen Run)as(New&Upper).
assert(Addr:exists key,Ya u(strlit "addr")key/\Yct bs tx msg fence first u key).
{ destruct(YLr en u sender recipient(proj1 M)Sender Recipient Seen)as[From|To].
- exists sender;split;[exact From|];destruct SenderRange as[K0|K0];[now left|right;exact(Yci en u _ _ _ _ _ _(fun X V=>proj1(proj2 Word X V))K0)].
- exists recipient;split;[exact To|];destruct RecipientRange as[K0|K0];[now left|right;exact(Yci en u _ _ _ _ _ _(fun X V=>proj1(proj2 Word X V))K0)]. }
destruct Addr as(key&A&Read).
pose proof(path_mapped _ _ _ _ M Seen)as Mu.
destruct(Commit u last rv key Seen Old Ready(Qu u eq_refl eq_refl eq_refl)A Read Run)as(Gl&Repl).
split;[exact(YAX en u last bs tx msg Replay Repl)|].
split.
{ exact(LiftG _(YI _ _ _ _ Run Mu)Gl). }
split.
{ pose proof(YnC en u move(Yh guestFn_modify_state_commit) (or_intror(or_intror eq_refl))(proj1 M)Seen)as Bind.
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)))by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
intros ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows&Cache).
destruct(Ylq origin ws bs item(proj1 Prefix)Placed)as(Base&Span).
exact(commit_layout bs pl rows n bo arr tx log buf address msg fence first lo start u last rv key L ws item kb Map(reached_trans _ _ _ _ _ _ Root Seen)Base Span(proj1 Gap)Order High After Ready K Rows Cache A Read Run). }
exact(conj New(YEN en u last bs tx msg fence first Word Upper)).
Qed.
End QbrV.
Module QbrW.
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
Import QnK Qbj4 QzT QbjE QbgI QT QU Qao Qm2 QaE QQ Qa9 QJ QY QN QG QbjF QgL Qbja Qbji Qbjl Qac Qbjg Qui.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yh5J input ctxt s0 k head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address key rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in mapped start ->reached QG.entry_call start(Yh guestFn_modify_state_commit)en ->G en ->Live en ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Yal bs tx -> (YcG bs key \/Ycj en bs tx msg fence first key) ->Ya en(strlit "addr")key ->evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return rv),fin) ->G fin/\YrV en fin bs tx msg.
Proof.
intros D start G Live Map Site Ge Le PL Before After Output Array Floor Order Sep Ke Run.
pose proof(path_mapped _ _ _ _ Map Site)as Me.
refine((fun result=>conj(proj1(proj1 result))(proj2(proj2(proj2(proj2(proj2(proj1 result))))))) (commit_rule head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After ltac:(lia)Array ltac:(lia)en fin key rv Me Ge Le Ke Run _ _)).
- intros x y v tab value Hit Mx Sx Slot T K V Eval.
pose proof Sx as(Gx&Lx&_&ToJournal&_).
assert(Ready:YcG bs key \/Ycj x bs tx msg fence first key).
{ destruct Sep as[K0|K0];[now left|right;exact(Yci en x bs tx msg fence first key ToJournal K0)]. }
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Here.
destruct(YgqU start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value v Map Gx Lx Ready PL Before After Output Array Floor Slot T K V Here Eval)as(Gy&Ly&Regions&Records).
destruct(Ygpk start x y bs pl rows n bo arr tx log buf msg fence first packet address 16 tab key value v Map Lx Before After ltac:(cbn;tauto)Slot T K V Here Eval)as(Safe&Replay&Preserved).
split;[|exact Preserved].
exact(conj Gy(conj Ly(conj(YM9 x y Safe)(conj Regions(conj Records Replay))))).
- intros x y v Hit Mx Sx Eval;pose proof Sx as(Gx&Lx&_).
refine(Ygqa input ctxt s0 k head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v D Mx(reached_trans _ _ _ _ _ _ Site Hit)Gx Lx PL Before After ltac:(lia)Array ltac:(lia)Order Eval _ _).
+intros a b Ma Ga La K Ev.
exact(clear_mark head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address Ma Ga La After Order K Ev).
+intros a b r tab q Visit _ Ga La Sl T K Ev.
exact(Ygqo start head a b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab q r Map Ga La PL Before After Output Array Floor Sl T K Visit Ev).
Qed.
End QbrW.
Module QbrX.
Import QcY Qd1.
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
Import QBJ Qjc Qbki Qbkk QzY QGb QFW QdA Qb3 QDp QbrV QbrW QzT QbWX QaG Qd3 Qh1 Qf7 Qez Qas QT Qag QU Qaw Qan QaF QaW Qah Qa7 Qm2 QaE QwL Qcg Qbg QQ Qa9 Qac Qai Qdh Qaf Qaq QsE QJ Qab Qaj QY QN Qdf SiteTracker QG Qay Qby.
Import Qbkj Qui.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem Yh5K input ctxt s0 k head cell dir floor packet stop ev sys origin address lo kb lower en v t bs pl rows n bo arr tx log buf msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Step:=fun y=>Yof origin y bs pl rows n bo arr tx log buf address msg fence first lo kb in reached QG.entry_call start main sys ->reached main sys move en ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return v),t) ->lower<=clock t ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Yct bs tx msg fence first en sender ->YcG bs recipient ->Step en ->YF origin ev ->YfY origin bs pl rows n bo arr tx log buf address msg fence first lo ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t/\YrV en t bs tx msg.
Proof.
intros D start main builder Step Sys Site Layout U P Whole Cut Live Journal Sender Recipient SR RR Old Ev Packet L0 PL Out BA Low SP Nib OriginHead FP FB Ge.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0087.QsE.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Good move_initialized Pro)as(q&st&Q&Init&Path).
pose proof(Yc3 Yea _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YJ _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YA3 input ctxt s0 k st move en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yai _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YFw input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(YzB start st M(Yac _ _ _ D)Init)as(buf' &log' &limit& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YD block))by(apply YlI;lia).
assert(Order:Yal block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YD block)))by(rewrite(proj2(Yai _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yai _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)))by(rewrite(proj2(Yai _ _ CK _ _ _ _ C CapStable Path));exact Cap).
refine(Yh5I head cell dir floor packet stop ev input ctxt s0 k sys origin en t v lower buf address lo kb block pl rows n bo arr tx j msg fence first sender recipient D Sys Site Layout AfterKey Old Live U P Whole Cut Sponge Sender Recipient SR(or_introl RR)Order Buf Before BeforeTx Log Cap0 Ev Packet PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead FP FB Ge _).
intros u last rv key Seen Su Ready Gu A Read Run.
destruct(Y9Z origin block pl rows n bo arr tx j buf address msg fence first lo start ev kb Layout Packet Ev)as(ws&item&items&Placed&Gap&Seed&Prefix).
destruct(Su ws item items Placed Gap Seed Prefix)as((prior& (rn&State) &Fl) &_).
refine(Yh5J input ctxt s0 k head u last block pl rows n bo arr tx j buf cell dir floor packet stop msg fence first address key rv D M(reached_trans _ _ _ _ _ _ Pro Seen)Gu _ PL Before BeforeTx Out BA Low Order Read A Run).
subst lo;exists prior;split;[exists rn,items;exact State|exact Fl].
Qed.
Theorem Yh5L input ctxt initial k head cell dir floor packet stop address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Step:=fun y=>Yof s y bs pl rows n bo arr tx log buf address msg fence first lo kb in storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcC bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yj h=Yj s ->lreach opcode h site x ->YN site(strlit "move_ether")args ->QJ.entry_call x(strlit "move_ether")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step x ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd boot pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ boot))YaG ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\YrV x z bs tx msg.
Proof.
intros D boot main builder Step Layout Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old Packet L0 PL Out BA Low SP Nib OriginHead FP FB Gx.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yef s h bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)as Ih.
destruct(Ygnn input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower D Sys Hit U P Mh Eq(Ygq s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)Loc Floor Order Time Ih At Here)as(Ix&key&Sender&SR&Recipient&RR& ->).
pose proof(Yaa _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(YeX _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")Ydx opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(Yai _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 Mh)Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(Yh5K input ctxt initial k head cell dir floor packet stop ev start s address lo kb lower y v z bs pl rows n bo arr tx log buf msg fence first key(ev+n2w 240)%w D Sys(reached_trans _ _ _ _ _ _ Hit Into)Layout U P Call Bound(Yef x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)Jx eq_refl eq_refl(YgL x y bs tx msg fence first key(Ya4 x y bs tx msg fence first eq_refl)SR)RR(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old) (proj1(proj1(proj1(proj2(proj2 B)))))Packet L0 PL Out BA Low SP Nib OriginHead FP FB(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx))as(Gz&E).
exact(conj Gz(YAX x y z bs tx msg(Yz1 x y bs tx msg eq_refl)E)).
Qed.
End QbrX.
