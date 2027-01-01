From Candidate Require Import ProofBatch0085 ProofBatch0095 ProofBatch0104 ProofBatch0067 ProofBatch0006 ProofBatch0002 ProofBatch0057 ProofBatch0114 ProofBatch0000 ProofBatch0040 ProofBatch0047 ProofBatch0080 ProofBatch0011 ProofBatch0068 ProofBatch0090 ProofBatch0012 ProofBatch0051 ProofBatch0115 ProofBatch0054 ProofBatch0077 ProofBatch0071 ProofBatch0073 ProofBatch0055 ProofBatch0072 ProofBatch0044 ProofBatch0126 ProofBatch0125 ProofBatch0128 ProofBatch0082 ProofBatch0091 ProofBatch0089 ProofBatch0039 ProofBatch0043 ProofBatch0007 ProofBatch0021 ProofBatch0013 ProofBatch0022 ProofBatch0118 ProofBatch0078 ProofBatch0134 ProofBatch0076 ProofBatch0136 ProofBatch0135 ProofBatch0087 ProofBatch0130 ProofBatch0132 ProofBatch0069 ProofBatch0003 ProofBatch0036 ProofBatch0056 ProofBatch0028 ProofBatch0131 ProofBatch0034 ProofBatch0075 ProofBatch0029 ProofBatch0074 ProofBatch0025 ProofBatch0035 ProofBatch0105 ProofBatch0053 ProofBatch0088 ProofBatch0070 ProofBatch0024 ProofBatch0001 ProofBatch0023 ProofBatch0046 ProofBatch0133 ProofBatch0103 ProofBatch0041 ProofBatch0065 ProofBatch0119 ProofBatch0060 ProofBatch0059 ProofBatch0004 ProofBatch0026 ProofBatch0032 ProofBatch0018 ProofBatch0093 ProofBatch0079 ProofBatch0063 ProofBatch0094 ProofBatch0098 ProofBatch0120 ProofBatch0014 ProofBatch0045 ProofBatch0081 ProofBatch0092 ProofBatch0062 ProofBatch0061 ProofBatch0052 ProofBatch0049 ProofBatch0058 ProofBatch0010 ProofBatch0005 ProofBatch0038 ProofBatch0020 ProofBatch0050 ProofBatch0037 ProofBatch0112 ProofBatch0042 ProofBatch0066 ProofBatch0064 ProofBatch0009 ProofBatch0008 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0116 ProofBatch0129 ProofBatch0111 ProofBatch0113 ProofBatch0083 ProofBatch0086.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.pancake.semantics Require pan_commonProps panSem panProps.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.semantics.ffi Require ffi.
Module QcmK.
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
Import QcD QZ Qab QcF Q4x QN Qat Qa9 QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qhe Qaa QmO.
Lemma Yiw4(s:S)w bs item:Yay s w item ->Ycm s w bs ->w2n w+40<=w2n(Yo item) /\w2n(Yo item)+88<=w2n bs.
Proof.
intros(h&_&_&_&_&_& (_&Slot) &_&Low&_) (lo&hi&_&tab&bound&kinds&live&child&Cell&End&_).
unfold Yl in Slot;rewrite Slot in Cell;injection Cell as<-;auto.
Qed.
Lemma Yiw5(s t:S)w bs item:Yay s w item ->Ycm s w bs ->FLOOKUP(globals t)(strlit "ws")=Some(ValWord w) -> (forall a,w2n w<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->forall v q,Yay t v q ->v=w/\q=item.
Proof.
intros L P Key Keep v q T.
destruct(Yiw4 s w bs item L P)as(Low&High).
destruct L as(h&_&_&_&_&_& (_&Slot) &_&_&R).
destruct T as(k&_&_&_&_&K& (_&Q) &_&_&Ready).
rewrite Key in K;injection K as<-;split;[reflexivity|].
assert(E:forall b i,w2n w<=w2n b ->w2n b+i+8<=w2n bs ->Yl t b i=Yl s b i).
{ intros b i A B;unfold Yl;apply Keep;rewrite Yq by(pose proof(w2n_lt bs);lia);lia. }
rewrite E,Slot in Q by lia;injection Q as Addr.
rewrite<-(YrX t k q(YaQ t k q Ready)), <-(YrX s h item(YaQ s h item R)).
unfold YEc,YQU.
rewrite<-Addr;now rewrite !E by lia.
Qed.
End QcmK.
Module QcmL.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import ListNotations.
Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import Qat QaT.
Import Ast HostMemory.
Import SourceSemantics.
Import QcU1 QfI QLN QJ QaH Qek QaR Qau.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qclk Qckt Qcjf QcJ QJm Qx9 Qqg QmH QSR Qa2.
Import Qclm QfF QQt QcbK.
Import lemmas.
Local Opaque evaluate guestAst.
Import QclD Qcln Qcm3 Qcm2 Qas QkY Q22 Qcm9 QbKo Qgk Qb1c Qap QcmA QcmF QcD Qby Qa9 Qau Qat QcmG QcmH QcmJ.
Import QcmK QmO Qhe Qab QSE.
Lemma Yiw6(s:S)bs tx msg fence first(wide:word 64->N->Prop)world item:Y7 s bs tx msg fence first wide ->wide(n2w 88)(w2n bs+80-88) ->Yay s world item ->Ycm s world bs ->Y7 s bs tx msg fence first(fun b len=>wide b len \/ (b=world/\len=w2n bs-w2n world)).
Proof.
intros(h&old&fresh&warm&H&A&Cap&BT&TF&FM&MF&FH&B&T&O&F&M& (Rows&Pairs) &ND&Size)Prefix L P.
destruct(Yiw4 s world bs item L P)as(Low&High).
destruct L as(_&_&_&_&W&_).
assert(Min:88<=w2n world)by(assert(88<=sourceBase)by(vm_compute;discriminate);lia).
exists h,old,fresh,warm.
refine(conj H(conj A(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj B(conj T(conj O(conj F(conj M(conj(conj _ Pairs)(conj ND _))))))))))))))).
- intros r I;destruct(Rows r I)as(R&Q);split;[exact R|].
intros b len c k[X|[-> ->]]Seg;[exact(Q b len c k X Seg)|].
specialize(Q _ _ c k Prefix Seg);unfold YU in*;change(w2n(n2w 88:word 64))with 88 in Q;lia.
- intros b len[X|[-> ->]];[exact(Size b len X)|lia].
Qed.
Lemma Yiw7(s:S)msg tx fence frame(wide ext:word 64->N->Prop): (forall b len,wide b len ->ext b len) ->transfer_fields s msg tx fence frame wide ->transfer_fields s msg tx fence frame ext.
Proof.
intros Sub(Rows&Slot&Src&Dst).
assert(G:forall addr,Ycg 20 wide addr ->Ycg 20 ext addr).
{ intros addr(B&K);split;[exact B|];intros a W;destruct(K a W)as(b&len&O&C);exists b,len;exact(conj(Sub b len O)C). }
split;[exact Rows|split;[exact Slot|]];destruct Src as(x&X&LX);destruct Dst as(y&Y&LY).
split;[exists x;exact(conj X(G x LX))|exists y;exact(conj Y(G y LY))].
Qed.
End QcmL.
Module QcmM.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import ListNotations.
Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QaD Qdv QaE Qat QaT.
Import Ast HostMemory.
Import SourceSemantics.
Import QcU1 QfI QLN Qai QJ QaH QG QY Qau.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qclk Qckt Qcjf QcJ QJm Qx9 Qqg QmH QSR Qa2 Qaz.
Import Qclm QfF QQt QcbK.
Import lemmas.
Local Opaque evaluate guestAst.
Import QclD Qcln Qcm3 Qcm2 Qb3 Qas QkY Qan QdZ Q22 Qcm9 QbKo Qgk Qb1c Qap QcmA QcmF QclO Qby QY Qa9 Qau QaE Qat QcmG QcmH QcmJ Qcm1 QcmL QcmK QmO.
Section Replay.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (wide:word 64->N->Prop) (after last:S) (frame:word 64).
Theorem creation_directory_from_cache input ctxt s0 k(piece:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YbI start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->YbW bs tx log bo arr floor ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len) ->wrapper_packet_origin start lower YaA after msg packet -> (forall p q,reached YaA after p q ->YbC q log) ->reached QG.entry_call start YaA after ->lower<=clock last -> (forall b len,piece b len ->wide b len) -> (forall b len,piece b len ->w2n log+YP<=w2n b/\w2n b+len<=w2n tx) -> (forall b len,piece b len ->YhD after b len) ->creation_directory_steps start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last frame piece.
Proof.
intros D Init U P Seeds Nib Sp Pl Geo BK KL Room Cover O Names Root Cut Sub Span Layout post To Run Active Live Ready head finish out Visit Body Time AtHead NS NM.
pose proof(reached_trans _ _ _ _ _ _ Root To)as Rp.
destruct(creation_start_origin start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last frame input ctxt s0 k post head D Init U P Rp Cut Active ltac:(apply Cover;right;auto)ltac:(apply Cover;left;right;auto)Room ltac:(destruct Geo as(_& ? & ? & ? &_);lia)Run Live Ready Visit)as(x&en&mid&rv&PX&Tx&In&At&Ev&T&H&Geometry&Initial& (Fee&St) &Fields&Words&Same&Saved).
assert(Origin:wrapper_packet_origin start lower prepared post msg packet).
{ destruct O as(o&l&ret&V&E&Ex&C&N&Hp&Earlier);exists o,l,ret.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier To))))))). }
pose proof(proj1(proj1 Initial))as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&_).
pose proof(proj1(proj2 Initial))as(world&item&_&Place&Cache&_).
pose proof Cache as(_&_&_&_&_&W&_).
destruct(Yiw4 en world bs item Cache Place)as(Low&High).
set(zone:=fun(b:word 64)(len:N)=>b=world/\len=w2n bs-w2n world).
set(ext:=fun b len=>wide b len \/zone b len).
set(R:=Build_ReadPieces(fun b len=>piece b len \/zone b len) (fun a v=>v=memory en a)world bs).
assert(K:@reads_kept R log ext tx en).
{ split;[|exact(conj(fun b len a _ _=>eq_refl)(conj W Bs))].
intros b len[I|[-> ->]].
- destruct(Span b len I)as(Lo&Hi);exact(conj(or_introl(Sub b len I))(conj(or_introl Lo)Hi)).
- pose proof(proj1(proj1 Initial))as(_&_&_&_&_&_&_&BT&_).
split;[right;split;reflexivity|split;[right;cbn;split;lia|lia]]. }
assert(Prefix:wide(n2w 88)(w2n bs+80-88))by(apply Cover;left;left;left;right;right;right;right;right;auto).
pose proof(Yiw6 en bs tx msg fence first wide world item(proj1(proj1 Initial))Prefix Cache Place)as Large.
pose proof(@creation_started_reads R input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop ext post x en mid head frame rv D)as Step.
rewrite<-Init in Step.
destruct(Step U P Seeds Nib Sp Pl Geo BK KL Room(fun b len I=>or_introl(Cover b len I))Origin(fun q R0=>Names _ q(reached_trans _ _ _ _ _ _ To R0))Rp PX Tx In At Ev T H Geometry(conj(conj Large(proj2(proj1 Initial)))(proj2 Initial)) (Yiw7 en msg tx fence frame wide ext(fun b len I=>or_introl I)Fields) (conj Fee(conj St K)))as(_&_&_&_&Final&Key&_).
split.
- intros b len I a A;destruct Ready as(_&_&_&_&Kept).
destruct(Span b len I)as(Lo&Hi);unfold YD in A.
assert(Band:Yiv4 tx log wide a)by(split;[lia|split;[lia|exists b,len;exact(conj(Sub b len I)A)]]).
exact(eq_trans(Final b len a(or_introl I)A)(eq_trans(Saved a Band)(eq_sym(Kept a Band)))).
- intros v q L b len I.
assert(LowKeep:forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->memory head a=memory en a).
{ intros a A B;apply(Final world(w2n bs-w2n world)a(or_intror(conj eq_refl eq_refl)));unfold YD;lia. }
destruct(Yiw5 en head world bs item Cache Place Key LowKeep v q L)as(-> & ->).
exact(Layout b len I world item(Same world item Cache)).
Qed.
End Replay.
End QcmM.
Module QcmN.
Import panLang.
Import Qcjf Qzq Qceg Qced QcdM Qb6g Qb6c Qcjx Qbz Qcjt Qh5 QfK Qcji Qcjy QJ QfF Qcjz Qbr4 QchB QfL QTI Q5T QSR QOt QkM QaJ Qck0 QcdH QaH Qcp Qx9 QaG Qas Qck1 Qw2 Qgn Qcks Qckm QdZ Qan Qaz QEs QLH Qcjw QGS Qt5 QTr QSj QVV QJm Qdv QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qaf QJ Qab QY QQ QfF Qez Qgk QaH QkY QaR Qk3 QaD Qb3 Qas Qae QZ Qac Qaa Qby Qai QbL Qah QT QN QU QaT Qat QaJ Qm6 QcG.
Open Scope N_scope.
Import HostMemory.
Import QbKo QSE QsP QAm Qcje Qag Qo3 Qav.
Local Opaque evaluate Yi guestAst.
Local Example open_process_keeps_cache_pointer:keeps_key(strlit "ws")YmX Ycq=true.
Proof. vm_compute;reflexivity. Qed.
Theorem process_cache_from_tail(Post:state 64 HostMemory.HostMemory->Prop)input ctxt s0 k lower bo arr pl rows n bs ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->forall en mid frame msg tx log buf dir floor fence first packet stop(base:word 64->N->Prop),let owns:=Yai base packet stop in let registered:=fun s=>Y7 s bs tx msg fence first owns/\ YnC s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in wrapper_packet_origin start lower Ycq en msg packet ->reached QG.entry_call start Ycq en ->evaluate(Ycq,en)=(Some(panSem.Return(ValWord frame)),mid) ->lower<=clock mid ->Ya en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered en ->Yow en bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start en bs arr tx msg fence first packet -> (forall after last hp,reached Ycq en YaA after ->table_heap_frame en after hp hp -> (forall key,List.In key Y8c ->FLOOKUP(globals after)key=FLOOKUP(globals en)key) ->wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last -> (exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->Ynz after frame ->Yl after frame 112=panSem.Word msg ->YdH after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->Yow after bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start after bs arr tx msg fence first packet ->Post last) -> (forall x y,Yj y=Yj x ->Post x ->Post y) ->Post mid.
Proof.
intros D start U P en mid frame msg tx log buf dir floor fence first packet stop base owns registered Origin Root Run Cut Name MsgEnd Span(Group&Catalog)Seed Live Tail PostFrame.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_&_&_&Room&First&_&_&_&_&_&_&_&Fits).
destruct(Ycd _ _ _ U P)as(U' &P').
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yh4M input ctxt s0 k lower en mid frame msg hp D U' P' Root Name ltac:(change(w2n hp<=scratchStart)in High;lia)Ptr Align High Run Cut)as(after&last&Visit&Exec&Time&Exit&Cur& (Child&Named) &Layout&Saved&Link&Low&Frame&Keys&Handles).
assert(OriginAfter:wrapper_packet_origin start lower YaA after msg packet).
{ destruct Origin as(site&ls&ret&R&E&V&T&Local&Heap&To).
exists site,ls,ret;exact(conj R(conj E(conj V(conj T(conj Local(conj Heap(reached_trans _ _ _ _ _ _ To Visit))))))). }
assert(PacketOwned:owns packet(w2n stop-w2n packet))by(right;auto).
assert(After:registered after).
{ refine(YhJ en after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp(path_mapped _ _ _ _ M Root) (conj Group Catalog)PacketOwned MsgEnd Frame _ _);apply Keys;cbn;tauto. }
pose proof(proj2(Yaf _ _(proj1 decoder_keeps_ws)_ _ _ _(YN _ _(proj1 M)_ _ Root)open_process_keeps_cache_pointer Visit))as WsAfter.
destruct(packet_cache_open start en after hp hp bs pl rows n bo arr tx log buf msg fence first packet Frame WsAfter Seed Live)as(Cold&Current).
apply(PostFrame last mid Exit).
exact(Tail after last hp Visit Frame Keys OriginAfter(reached_trans _ _ _ _ _ _ Root Visit)Exec Time Cur Child Named Layout Saved Link(Handles(Yfnl en bs tx msg fence first owns Group))MsgEnd Span After Cold Current).
Qed.
Import QZR QeF Qb5.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcbK Q60 QcX8 Qcfq Qcdy Qcdz Qckt Qcku QVe QPu QclB QceP QclE Qckz QbP Qaw QclH QcXy QWG QTx QQp QlZ QLN Qfb QoQ QbB Qxd QaX QGI QfL Qdv QclL QcK QcZ QclM Qcp QkM Qb4c QaH QclN Qclo QJm QFo.
Import QcH6 QFu QaM QeK QclD Qcly Qcli Qcln QcmA Qqg QnJ QcmC QcmB QcmD QcmE QcmG Qla QlT QcmM Qcm1 QmO.
Section Children.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws:word 64).
Definition Yiw8(entry:S)msg tx log buf dir floor fence first(regions:word 64->N->Prop):=forall en mid frame packet stop,let owns:=Yai regions packet stop in let registered:=fun s=>Y7 s bs tx msg fence first owns/\ YnC s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in wrapper_packet_origin start lower Ycq en msg packet ->reached QG.entry_call start Ycq en ->evaluate(Ycq,en)=(Some(panSem.Return(ValWord frame)),mid) ->lower<=clock mid ->Ya en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->table_heap_frame entry en packet stop ->(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)key=FLOOKUP(globals entry)key) ->registered en ->Yow en bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start en bs arr tx msg fence first packet ->forall after last hp,reached Ycq en YaA after ->table_heap_frame en after hp hp -> (forall key,List.In key Y8c ->FLOOKUP(globals after)key=FLOOKUP(globals en)key) ->wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last -> (exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->Ynz after frame ->Yl after frame 112=panSem.Word msg ->YdH after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->Yow after bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start after bs arr tx msg fence first packet ->YeV tx log after ->YqH after tx fence -> (depth_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame ->child_replay_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after last frame).
Definition Yiw9 site ls ret val:=Yir0 start lower bo arr pl rows n bs ws site ls ret val(fun entry ptr msg tx log buf dir floor fence first owns watch=>Yow site bs pl rows n bo arr tx log buf msg fence first ->YdM start entry bs arr ->YeV tx log entry -> (sourceBase<=w2n ptr ->Yiw8 entry msg tx log buf dir floor fence first owns) /\ (ptr=n2w 0 ->Ydp entry dir(Yc0(YhD entry)tx) /\YbF entry msg/\ ordinary_range_roots start(lower+1) /\ordinary_range_debits start(lower+1))).
End Children.
Theorem prepared_both_from_replay input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop(more:word 64->N->Prop) (after last:S)frame(ready:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YbI start lower ->Yis start pl ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->YbW bs tx log bo arr floor -> (forall p s,reached YaA after p s ->YbC s log) ->wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->more b len) ->replay_sites_for start lower bo arr pl rows n bs ws ready msg tx log buf dir floor fence first packet stop more after last frame ->forall post,reached YaA after prepared post ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->YF post frame ->Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more start post ->ready post ->forall head finish out,reached prepared post driver head ->evaluate(driver,head)=(Some(panSem.Return out),finish) ->lower<=clock finish ->Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more start head ->process_cache_exit start finish bs arr tx msg fence first packet/\ ((YB2 head \/YCI head ->QclA.YHn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop more head) ->QclA.YHn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop more finish).
Proof.
intros D start M U P Seeds DigBefore NibOrder Sponge PlBs KeyLog Geo JournalAt AfterOrigin AtAfter Before Protect Drive.
intros post AtPost RunPost ActPost Post Ready head finish out VisitHead DriveBody DriveCut LiveHead.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ AtAfter(reached_trans _ _ _ _ _ _ AtPost VisitHead)))as HeadMap.
destruct(wrapper_under_output input ctxt s0 k lower YaA after msg packet D AfterOrigin)as(output&InitOut&FromOut).
pose proof(reached_trans _ _ _ _ _ _ AtPost VisitHead)as DriverAt.
assert(Sites:forall wide:word 64->N->Prop, (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len) ->ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide head ->ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide head).
{
clear Protect;intros wide Protect HeadInputs.
assert(Publish:forall en,reached driver head Qcs.finish_body en ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en lower Yq0).
{ intros e Here x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY(Rx&Lx).
pose proof(reached_trans _ _ _ _ _ _ DriverAt Here)as Hit.
pose proof(Geo)as(BL&LB&BA&AT&AF).
refine(YYW input ctxt s0 k lower Qcs.finish_body e bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide D U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)Protect ltac:(lia) (Geo) (JournalAt _ _ Hit)_(ex_intro _ output(conj InitOut(reached_trans _ _ _ _ _ _ FromOut Hit))) (reached_trans _ _ _ _ _ _ AtAfter Hit)Before x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY Rx Lx).
split;reflexivity. }
assert(HeapPublish:forall en,reached driver head Qcs.finish_body en ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en lower(history_setter_heap bs arr tx msg fence first)).
{ intros e Here x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY(Rx&Lx).
pose proof(reached_trans _ _ _ _ _ _ DriverAt Here)as Hit.
pose proof(Geo)as(BL&LB&BA&AT&AF).
refine(history_publication_heap input ctxt s0 k lower Qcs.finish_body e bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide D U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)Protect ltac:(lia) (Geo) (JournalAt _ _ Hit)_(ex_intro _ output(conj InitOut(reached_trans _ _ _ _ _ _ FromOut Hit))) (reached_trans _ _ _ _ _ _ AtAfter Hit)Before x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY Rx Lx).
split;reflexivity. }
assert(LowPublish:forall en,reached driver head Qcs.finish_body en ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en lower(Yikp start bs)).
{ intros e Here x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY(Rx&Lx).
pose proof(reached_trans _ _ _ _ _ _ DriverAt Here)as Hit.
pose proof(Geo)as(BL&LB&BA&AT&AF).
refine(Yikq input ctxt s0 k lower e bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide D U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)Protect ltac:(lia) (Geo) (JournalAt _ _ Hit) (ex_intro _ output(conj InitOut(reached_trans _ _ _ _ _ _ FromOut Hit))) (reached_trans _ _ _ _ _ _ AtAfter Hit)Before x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY(conj Rx Lx)). }
refine(ordinary_cache_from_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide(Protect _ _(or_intror(conj eq_refl eq_refl)))Before head input ctxt s0 k finish out D eq_refl U P NibOrder Sponge ltac:(lia) (ex_intro _ output(conj InitOut(reached_trans _ _ _ _ _ _ FromOut DriverAt))) (fun p st Hit=>JournalAt p st(reached_trans _ _ _ _ _ _ DriverAt Hit))M Seeds(reached_trans _ _ _ _ _ _ AtAfter(reached_trans _ _ _ _ _ _ AtPost VisitHead))DriveBody DriveCut HeadMap _ KeyLog ltac:(pose proof(Geo)as(_&LBound&_);lia) (Geo) (ordinary_head_adapter start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide head HeadMap(Geo) (Protect _ _(or_intror(conj eq_refl eq_refl)))Before Publish HeapPublish LowPublish(fun b len R=>Protect b len(or_introl R))ltac:(pose proof(Geo)as(_&LB&BA&AT&_);lia)HeadInputs)).
exact Protect.
}
split.
refine(ordinary_reserved_return lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k head finish out D M(reached_trans _ _ _ _ _ _ AtAfter DriverAt) (ex_intro _ output(conj InitOut(reached_trans _ _ _ _ _ _ FromOut DriverAt)))U P Seeds DigBefore ltac:(pose proof(Geo)as(_&LB&BA&AT&_);lia)NibOrder Sponge ltac:(lia) (Geo) (fun st Hit=>JournalAt _ st(reached_trans _ _ _ _ _ _ DriverAt Hit))Before Protect LiveHead DriveBody DriveCut(Drive post AtPost RunPost ActPost Post Ready head finish out VisitHead DriveBody DriveCut LiveHead)Sites).
refine(Qclv.reserved_root_data lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k head finish out D M(reached_trans _ _ _ _ _ _ AtAfter DriverAt) (ex_intro _ output(conj InitOut(reached_trans _ _ _ _ _ _ FromOut DriverAt)))U P Seeds DigBefore ltac:(pose proof(Geo)as(_&LB&BA&AT&_);lia)NibOrder Sponge ltac:(lia) (Geo) (fun st Hit=>JournalAt _ st(reached_trans _ _ _ _ _ _ DriverAt Hit))Before Protect LiveHead DriveBody DriveCut(Drive post AtPost RunPost ActPost Post Ready head finish out VisitHead DriveBody DriveCut LiveHead)Sites).
Qed.
Theorem prepared_from_replay input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop(more:word 64->N->Prop) (after last:S)frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YbI start lower ->Yis start pl ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->YbW bs tx log bo arr floor -> (forall p s,reached YaA after p s ->YbC s log) ->wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->more b len) ->child_replay_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after last frame ->forall post,reached YaA after prepared post ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->YF post frame ->Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more start post ->prepared_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more post frame.
Proof.
intros D start M U P Seeds Digit Nib Sponge PlBs KeyLog Geo Journal Origin At Before Protect Drive post To Run Active Live head finish out Visit Body Cut Current.
exact(proj1(prepared_both_from_replay input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after last frame(fun _=>True)D M U P Seeds Digit Nib Sponge PlBs KeyLog Geo Journal Origin At Before Protect Drive post To Run Active Live Logic.I head finish out Visit Body Cut Current)).
Qed.
Import Qaa QcG.
Lemma matched_return_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop(base wide:word 64->N->Prop)frame(x h t:S)hp:YbW bs tx log bo arr floor -> (forall b len,base b len ->wide b len) ->wide packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start x ->transfer_fields x msg tx fence frame wide ->Yav x ->Yrb x bs pl rows n bo arr tx log buf msg fence first ->mapped h ->Yj h=Yj x ->table_heap_frame h t hp hp -> (forall k,List.In k QclQ.Yiv7 ->FLOOKUP(globals t)k=FLOOKUP(globals h)k) ->QclA.YHn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base t.
Proof.
intros Geo Inc Own Room Live(_&_&_&key&Field&Query)Links Bag M Eq Heap Names.
pose proof(proj1(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide x h Eq Live))as R.
pose proof(YhJ h t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M R Own Room Heap(Names _ ltac:(right;right;right;left;reflexivity)) (Names _ ltac:(right;right;right;right;left;reflexivity)))as(Tables&Reg).
split.
- refine(Qcl5.Yiuh _ _ _ _ _ _ _ _ _ _ _ _ _ Geo h t hp hp Heap _(Qcl5.Yiug _ _ _ _ _ _ _ _ _ _ _ _ _ Geo x h Eq(conj Links Bag))).
intros k K;apply Names;do 5 right;exact K.
- split;[exact(conj(YeA t bs tx msg fence first base wide Tables Inc)Reg)|].
exists key,wide;split;[|exact(conj Tables Query)].
pose proof(proj1 R)as(top&_&_&_&Ptr&_&_&_&_&_&Fit&EndHeap&_).
pose proof(table_heap_before _ _ _ _ Heap)as H;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
unfold Yl;rewrite(table_older_words _ _ _ _ Heap)by(rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
now rewrite(f_equal(@memory _ _)Eq:memory h=memory x).
Qed.
Theorem tail_cache_children input ctxt s0 k lower bo arr pl rows n bs ws site ls ret val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YbI start lower ->Yis start pl ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->YlW bo arr pl rows n bs(fun c=>c=ws)site ->YIu site ->Yiw9 start lower bo arr pl rows n bs ws site ls ret val ->wrapper_cache_children start lower bo arr pl rows n bs ws site ls ret val.
Proof.
intros D start U P Seeds DigBefore NibOrder Sponge PlBs KeyBo Inv FeeSite Steps key msg ptr tx log buf dir floor fence first s owns Sender SendCell Al At Enter Run Cut Layout Journal Tables Cold Storage Pos Seed Warm SenderRegion Empty Dest Safe Owned Cache.
assert(FeeStart:YeV tx log s).
{ pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
pose proof(proj2 Journal)as(BsLog&LogBo&BoArr&ArrTx&_).
destruct(FeeSite bs tx log Bs Ts(proj1(proj1 Journal))ltac:(lia)ltac:(lia))as(Ln&OwnJ).
exact(conj(Ycc site s eq_refl Ln)(YDj site s tx log eq_refl OwnJ)). }
destruct(Steps key msg ptr tx log buf dir floor fence first Sender SendCell Al At Enter Run Cut Layout Journal Tables Cold Storage Pos Seed Warm SenderRegion Empty Dest Safe Owned Cache FeeStart)as(Process&Create).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof Layout as(_&_&_&_&_&Sk0&Log0&_).
assert(KeyLog:w2n(YE bs)+64<=w2n log).
{ pose proof Inv as(_&All).
destruct(All ws eq_refl)as(_&idxJ&_).
destruct idxJ as(idx&heap0&sk&j&owner&tab&_&SK&J&Cap&_&After&_).
change(FLOOKUP(globals site)sk_key=Some(ValWord(YE bs)))in Sk0.
change(FLOOKUP(globals site)(strlit "journal")=Some(ValWord log))in Log0.
rewrite Sk0 in SK;injection SK as<-;rewrite Log0 in J;injection J as<-;exact After. }
split.
2:{ intro Zero;pose proof(proj2 Journal)as(BL0&LB0&BA0&AX0&_).
destruct(Create Zero)as(Limit&Order&Roots&Debits).
intros route last packet stop small reg0 Origin Visit Body Time Named Null Out Room Span Prefix Keys GKeep ToRoute Init0 Cold0 Live.
pose proof Tables as(_&_&_&_&_&_&_&_&TxFit&Fence&_).
pose proof Layout as(_&_&_&_&_&_&_&_&EntryCatalog).
assert(RouteLimit:Ydp route dir(Yc0(YhD s)tx)).
{ refine(Yiw0 s route bs pl rows n bo arr tx log buf ws dir floor(w2n fence)packet stop(YhD s) (path_mapped _ _ _ _ M At)EntryCatalog Limit ltac:(lia)Prefix _ _);apply Keys;cbn;tauto. }
assert(SiteFrame:table_heap_frame site route packet stop)by(destruct Prefix;constructor;assumption).
destruct(Yiw1 site route bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(YhD s)Seed Warm(proj2 Journal)Tables SiteFrame Span(fun k I=>Keys k(or_intror(or_intror I)))RouteLimit)as(parts&records&zones&index&Frozen&PieceBounds&Protected&Big&Group0).
assert(ApartRoute:forall b len,frozen_piece route dir parts records zones index b len ->YhD route b len).
{ intros b len I w q Z;apply(Protected b len I w q).
destruct Owned as(world&item&_&Place&L0&_).
refine(Yivr s route bs packet stop world item Prefix ltac:(lia)_ L0 Place w q Z).
apply GKeep;unfold Yr3;cbn;tauto. }
set(extended:=fun b len=>owns b len \/frozen_piece route dir parts records zones index b len)in*.
set(base:=Yai extended packet stop)in*.
pose proof(conj Group0(proj2 Init0))as Init.
clear Tables Create;rename Big into Tables.
refine(creation_cache_from_calls input ctxt s0 k lower bo arr pl rows n bs ws s msg tx log buf dir floor fence first extended D M BL0 ltac:(lia)route last packet stop Origin Visit Body Time Named Null Out Room Span Prefix Keys GKeep ToRoute Init Cold0 Live _).
intros cold exit.
assert(Outer:reached Yd9 route create_branch route).
{ rewrite(proj2 Ysu);eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
exact(branch_run _ _ _ _ _(YeqV route last msg _ Named Null Body)). }
split.
2:{ intros en mid v To Ex T Name Reg Prior Before DeployBack(FeeCreation&J0&DeployKeep)Ln Bag.
pose proof(reached_trans _ _ _ _ _ _ Outer To)as Path.
pose proof(reached_trans _ _ _ _ _ _ Visit Path)as Root.
assert(Src:wrapper_packet_origin start lower(Yh guestFn_process_create_message)en msg packet).
{ destruct Origin as(o&ol&ret0&V&E&R&C&N&Hp&J).
exists o,ol,ret0;exact(conj V(conj E(conj R(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ J Path))))))). }
assert(Nm:YbC en log).
{ assert(Ms:mapped s)by exact(path_mapped _ _ _ _ M At).
exact(Yl8 Ybk s _ en log(proj1 Ms)ltac:(split;vm_compute;reflexivity) (reached_trans _ _ _ _ _ _ ToRoute Path) (proj1 Journal)). }
pose proof(proj2 Journal)as(BL&LB&BA&AX&AF).
assert(Writers:creation_exit_steps start en lower bs arr tx msg fence first packet).
{ refine(root_exit_steps start en lower bs arr tx msg fence first packet pl rows n bo log buf ws dir floor stop base M(Yaa _ _ _ D)U P Root(proj2 Journal) (or_intror(conj eq_refl eq_refl))Room _ _).
2:{ intros st ls0 rt0 fr z AtBind Rst Ent call LocalMsg Eval Tz.
pose proof(Ybz _ en _ st(strlit "process_message")_ Ycq ls0 rt0 Rst ltac:(split;reflexivity)Ent)as VisitCall.
assert(OriginCall:wrapper_packet_origin start lower Ycq call msg packet).
{ destruct Src as(o&ol&ret0&V&E&R&C&N&Hp&J).
exists o,ol,ret0;exact(conj V(conj E(conj R(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ J VisitCall))))))). }
assert(SiteTime:lower<=clock st).
{ pose proof(evaluate_clock _ _ _ _ Eval)as Ct;change(clock z<=clock st-1)in Ct;lia. }
assert(ProtectBase:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->base b len).
{ intros p l[R|R];[left;left;left;left;exact R|right;exact R]. }
destruct(creation_prefix_registered input ctxt s0 k lower en st call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base D M U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)ProtectBase(proj2 Journal)Src Root Room Name J0 Ln AtBind SiteTime eq_refl Reg)as(TablesCall&LinksCall).
destruct(creation_prefix_caches input ctxt s0 k lower en st call msg packet bs pl rows n bo arr tx log buf fence first base stop D U P Src Name J0 Ln BL ltac:(lia)ltac:(lia)ltac:(lia)AtBind SiteTime eq_refl Bag(proj1 TablesCall) (or_intror(conj eq_refl eq_refl))Span Before)as(BagCall&CC&PC&PrefixBack).
set(Post:=fun x:S=>process_cache_exit start x bs arr tx msg fence first packet/\ QclA.YHn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base x).
assert(FrPost:forall x y,Yj y=Yj x ->Post x ->Post y).
{ intros x y Eq(Q&R).
exact(conj(process_exit_frame start x y bs arr tx msg fence first packet Eq Q) (Qclt.root_return_frame bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base(proj2 Journal)x y Eq R)). }
refine(process_cache_from_tail Post input ctxt s0 k lower bo arr pl rows n bs ws D U P call z fr msg tx log buf dir floor fence first packet stop extended OriginCall(reached_trans _ _ _ _ _ _ Root VisitCall)Eval Tz LocalMsg Room Span TablesCall CC PC _ FrPost).
intros after last0 hp Visit0 HF Keys0 Orig0 At0 Run0 Cut0 Cur Child Named0 Layout0 Captured Link Handles Before0 Size Reg0 Cold1 Current.
destruct(creation_transfer_origin input ctxt s0 k lower en st call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base D M U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)ProtectBase(proj2 Journal)Src Root Room Name J0 Ln AtBind SiteTime eq_refl Reg after hp fr HF Link)as(wide&Inc&Group&Env&Empty0&Zero0&Placement&Transfer&MsgKeep&ReadKeep).
assert(WrapperKeep:forall a,Qau.YD msg 176 a ->memory after a=memory s a).
{ intros a W;rewrite(MsgKeep a W),(DeployKeep a(or_introl W)).
destruct Prefix as[_ _ _ _ _ _ _ _ Older];apply Older;unfold Qau.YD in W;lia. }
assert(BK:w2n bs+80<=w2n(YE bs)).
{ apply Yk3;destruct(proj1 Reg)as(hcap&_&_&_&_&_&Cap&Bl&Tr&Fm&Mf&End&_);lia. }
pose proof(creation_prefix_fee input ctxt s0 k lower en st call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base D M U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)ProtectBase(proj2 Journal)BK KeyLog Src Root Room Name J0 AtBind SiteTime eq_refl Reg FeeCreation)as FeeCall.
assert(FeeOpened:nonce_fee tx log fence after).
{ refine(Qclf.fee_rows_growth call after bs tx log msg fence first base hp hp(proj1 TablesCall)_ HF ltac:(lia)_ FeeCall).
- apply ProtectBase;left;right;auto.
- apply Keys0;unfold Y8c;cbn;tauto. }
assert(Protect:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len)by(intros b len H;apply Inc,ProtectBase,H).
assert(Names0:forall p a,reached YaA after p a ->YbC a log).
{ intros p a Hit;refine(Yl8 QcZ.creation_body en p a log(YN _ _(proj1 M)_ _ Root)ltac:(split;reflexivity) (reached_trans _ _ _ _ _ _ VisitCall(reached_trans _ _ _ _ _ _ Visit0 Hit))Nm). }
assert(ApartHead:forall b len,frozen_piece route dir parts records zones index b len ->YhD after b len).
{ intros b len I w q Z.
apply(ApartRoute b len I w q),DeployBack,PrefixBack.
destruct CC as(world&item&_&Place&L0&_).
pose proof(proj1 TablesCall)as(g&_&_&_&Ptr&_&_&BT&TF&FM&MF&FH&_).
pose proof(table_heap_before _ _ _ _ HF)as P0.
unfold Yn in Ptr,P0;rewrite P0 in Ptr;injection Ptr as<-.
refine(Yivr call after bs hp hp world item HF ltac:(lia)_ L0 Place w q Z).
exact(proj2(Yaf _ _(proj1 decoder_keeps_ws)_ _ _ _(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root VisitCall))open_process_keeps_cache_pointer Visit0)). }
pose proof(creation_directory_from_cache start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last0 fr input ctxt s0 k(frozen_piece route dir parts records zones index)D eq_refl U P Seeds NibOrder Sponge PlBs(proj2 Journal)BK KeyLog Room Protect Orig0 Names0 At0 Cut0(fun b len W=>Inc b len(or_introl(or_intror W)))PieceBounds ApartHead)as LayoutSteps.
assert(LayoutLaunch:creation_launch_layout start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last0 fr).
{ refine(creation_layout_from_steps start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last0 fr route parts records zones index(path_mapped _ _ _ _ M Visit) (reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ VisitCall Visit0)) (table_heap_after _ _ _ _ Prefix)ltac:(lia)ltac:(lia)Frozen PieceBounds(fun b len W=>Inc b len(or_introl(or_intror W))) (Inc _ _(or_intror(conj eq_refl eq_refl)))_ LayoutSteps).
intros b len W a A0.
destruct(PieceBounds b len W)as(Lo&Hi);unfold Qau.YD in A0.
assert(R:base b len)by(left;right;exact W).
rewrite(ReadKeep b len a R A0 ltac:(lia)ltac:(lia)).
apply DeployKeep;right;split;[lia|split;[lia|exists b,len;exact(conj R A0)]]. }
assert(SrcBs:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate) (N.le_trans _ _(w2n bs)Sponge ltac:(lia))).
pose proof(creation_launch_with_layout start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last0 fr input ctxt s0 k D eq_refl U P Seeds NibOrder Sponge PlBs(proj2 Journal)BK KeyLog Room Protect Orig0 Names0 At0 Cut0 Layout0 Child Named0 Link Group LayoutLaunch)as Launch.
pose proof(creation_replay_from_heads start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last0 fr input ctxt s0 k s D eq_refl At0 U P Seeds Roots Debits Room SrcBs BL ltac:(lia)Names0 Order WrapperKeep Placement Transfer Launch)as(Drive&Inactive).
assert(Bundle:Yrb after bs pl rows n bo arr tx log buf msg fence first).
{ destruct BagCall as(world&kb&X&Old);exists world,kb,X.
pose proof(proj2(Yaf _ _(proj1 decoder_keeps_ws)_ _ _ _(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root VisitCall))open_process_keeps_cache_pointer Visit0))as WsAfter.
destruct HF as[Ptr0 Ptr1 Align0 Span0 _ _ Dom Byte Older].
refine(YiSM call after hp hp bs pl rows n bo arr tx log buf msg fence first world kb X Ptr0 Ptr1 Align0 Span0 Dom Byte _ BL ltac:(lia) (fun a _=>Older a)Old).
intros g[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];try exact WsAfter;apply Keys0;cbn;tauto. }
refine(creation_child_return start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide Post input ctxt s0 k after last0 fr D eq_refl U P Seeds(proj2 Journal)Orig0(Names0 _)At0 Layout0 Link(path_mapped _ _ _ _ M At0)Named0(proj1(proj2 Layout0))Run0 Cut0(Inc _ _(or_intror(conj eq_refl eq_refl)))Before0(conj(conj Group(proj2 Reg0))(conj Cold1 Current))Transfer Size NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Protect Env Empty0 Zero0 Placement(YtH call after bs tx msg fence first base hp hp(proj1 TablesCall)HF LinksCall)Bundle BK KeyLog FeeOpened _ FrPost _).
- intros post ToPost RunPost ActPost PostLive Ready head finish out VisitHead DriveBody DriveCut LiveHead.
destruct(prepared_both_from_replay input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last0 fr(creation_prepared after msg tx log fence fr wide)D M U P Seeds DigBefore NibOrder Sponge PlBs KeyLog(proj2 Journal)Names0 Orig0 At0 Before0 Protect Drive post ToPost RunPost ActPost PostLive Ready head finish out VisitHead DriveBody DriveCut LiveHead)as(Exit&Result).
assert(Early:YB2 head \/YCI head ->QclA.YHn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide head).
{ intro Short.
destruct(Inactive post ToPost RunPost ActPost PostLive Ready head finish out VisitHead DriveBody DriveCut LiveHead Short)as((Caller&JournalH) &Untouched&SameTarget).
pose proof(Names0 _ head(reached_trans _ _ _ _ _ _ ToPost VisitHead))as NamesH.
pose proof(proj1(proj1 LiveHead))as(hcap&_&_&_&_&_&Cap&Bl&Tr&Fm&Mf&End&_).
assert(SB:sourceBase<=w2n YG)by(vm_compute;discriminate).
split.
- exact(conj Caller(Yitk head bs pl rows n bo arr tx log buf msg fence first ltac:(lia) (Yk3 bs ltac:(lia))ltac:(lia)NamesH Untouched JournalH(proj1(proj2 LiveHead)))).
- split;[exact(proj1 LiveHead)|].
destruct Transfer as(_&_&_&dst&WordAt&Read).
exists dst,wide;exact(conj(eq_trans SameTarget WordAt)(conj(proj1(proj1 LiveHead))Read)). }
destruct(Result Early)as(Pre& (Rt&Ct) &Key).
exact(conj Exit(conj Pre(conj(conj(YeA finish bs tx msg fence first base wide Rt Inc)Ct)Key))).
- intros x h t top Lx Fields Links BagX Mh Eq Frame Names CacheEnd.
exact(conj CacheEnd(matched_return_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base wide fr x h t top(proj2 Journal)Inc(Inc _ _(or_intror(conj eq_refl eq_refl)))Before0 Lx Fields Links BagX Mh Eq Frame Names)). }
intros call Hit.
destruct(wrapper_under_output input ctxt s0 k lower _ _ _ _ D Src)as(output&Out0&Sub).
assert(J:YbC call log).
{ refine(Yl8 QcZ.creation_body en _ call log(YN _ _(proj1 M)_ _ Root)_ Hit Nm).
split;vm_compute;reflexivity. }
refine(ordinary_code_from_inputs input ctxt s0 k lower call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base D U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)_ ltac:(lia) (proj2 Journal)J(ex_intro _ output(conj Out0(reached_trans _ _ _ _ _ _ Sub Hit))) (reached_trans _ _ _ _ _ _ Root Hit)Room).
intros p l[R|R];[left;left;left;left;exact R|right;exact R]. }
exact(creation_packet_exit start lower en mid v bs arr tx msg fence first packet M(Yaa _ _ _ D) (Ye8 input ctxt s0 k _ _ en _ D Root(or_introl eq_refl))U P Root Ex ltac:(lia)Name Writers). }
intros lc rt mid v en Call To Ex T Reg _ Prior.
destruct Journal as(Jnames&Geometry).
destruct Layout as(_&_&Target&_&Geo&_);destruct Geo as[? [KeyStart KeyEnd]KeyArray Buf ? Fit Floor].
assert(Path:reached Yd9 route(Yh guestFn_account_deployable)en)by exact(reached_trans _ _ _ _ _ _ Outer To).
split.
{ pose proof Tables as(_&_&_&_&_&_&_&Bt&Tf&Fm&Mf&_).
assert(Saved:forall a,creation_watch msg log packet base a ->exists b len,extended b len/\Qau.YD b len a).
{ intros a[W|(_&Hi&b&len&R&W)].
- exists fence,(w2n first-w2n fence);split;[left;left;left;right;auto|unfold Qau.YD in*;lia].
- destruct R as[R|[->_]];[now exists b,len|unfold Qau.YD in W;lia]. }
split.
1:{ pose proof(Yho6 site route ls ptr bs tx msg fence first packet stop extended(YN _ _(proj1 M)_ _ Visit)ltac:(left;left;left;left;left;left;auto)Cold Tables Target(proj2 Dest)Prefix Room ltac:(lia)Named Null lc rt Call)as Operand.
destruct Geometry as(BL&LB&BA&AX&_).
refine(creation_read_region_fee(Yh guestFn_account_deployable) (or_introl eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base en mid v D U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)_(reached_trans _ _ _ _ _ _ Visit Path)Room _ KeyStart KeyLog ltac:(lia) (proj1 Operand)Reg Ex ltac:(lia)_).
- destruct Origin as(o&ol&ret0&V&E&R&C&N&Hp&J).
exists o,ol,ret0;exact(conj V(conj E(conj R(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ J Path))))))).
- intros p l[R|R];[left;left;left;left;exact R|right;exact R].
- destruct Owned as(world&item&_&_&_&_&G).
assert(SFrame:table_heap_frame site route packet stop)by(destruct Prefix;constructor;assumption).
refine(YMl _ _ _ route en eq_refl _).
refine(Qclf.fee_rows_growth site route bs tx log msg fence first _ packet stop G _ SFrame ltac:(lia)_ _).
+left;right;auto.
+apply GKeep;unfold Yr3;cbn;tauto.
+exact(YMl _ _ _ s site eq_refl(conj FeeStart(Yitq s bs tx fence Cold Storage))). }
refine(deployment_journal_seed input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first extended(creation_watch msg log packet base)D U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)ltac:(intros a[[L H]|[L[H _]]];lia) (fun b len R=>or_introl(or_introl(or_introl R)))Saved en mid v packet stop _ _ _ _ Null _ _ _(reached_trans _ _ _ _ _ _ Visit Path)Ex ltac:(lia)Room Span ltac:(intros a[[L H]|[L[H _]]];lia)Reg).
- exact(Yho6 site route ls ptr bs tx msg fence first packet stop extended(YN _ _(proj1 M)_ _ Visit)ltac:(left;left;left;left;left;left;auto)Cold Tables Target(proj2 Dest)Prefix Room ltac:(lia)Named Null lc rt Call).
- exact(YenT site route ls tx msg bs fence first packet stop extended Storage Cold Tables ltac:(left;left;left;left;left;right;right;right;right;right;auto)Prefix Room).
- unfold YbC;change(YbC route log).
destruct Jnames as(J&Cap);unfold YbC;rewrite !GKeep by(unfold Yr3;cbn;tauto);exact(conj J Cap).
- exact(YhoA site route ls ptr msg fence packet stop Target(proj2 Dest)Empty Prefix Room Null).
- exact(YhoB site route ls ptr msg packet stop Target(proj2 Dest)Prefix Room Null).
- assert(SFrame:table_heap_frame site route packet stop)by(destruct Prefix;constructor;assumption).
exact(Yhnx route en _ _ _ _ _ eq_refl(Yg43 site route bs tx msg fence first packet stop SenderRegion SFrame Room)).
- destruct Origin as(o&ol&ret0&V&E&R&C&N&Hp&J).
exists o,ol,ret0;exact(conj V(conj E(conj R(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ J Path))))))).
}
refine(deploy_keeps_caches input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first extended en mid v packet stop D U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia) (fun b len R=>or_introl(or_introl(or_introl R)))_ _ _ _(reached_trans _ _ _ _ _ _ Visit Path)Ex ltac:(lia)Room Span Reg _ _ Prior).
- exact(Yho6 site route ls ptr bs tx msg fence first packet stop extended(YN _ _(proj1 M)_ _ Visit)ltac:(left;left;left;left;left;left;auto)Cold Tables Target(proj2 Dest)Prefix Room ltac:(lia)Named Null lc rt Call).
- unfold YbC;change(YbC route log).
destruct Jnames as(J&Cap);unfold YbC;rewrite !GKeep by(unfold Yr3;cbn;tauto);exact(conj J Cap).
- exact(YhoB site route ls ptr msg packet stop Target(proj2 Dest)Prefix Room Null).
- destruct Origin as(o&ol&ret0&V&E&R&C&N&Hp&J).
exists o,ol,ret0;exact(conj V(conj E(conj R(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ J Path))))))).
- exact(Ycc route en eq_refl(Yib5 s route bs tx msg fence first packet stop extended Tables Prefix(proj1 FeeStart))).
- assert(LowBs:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate) (N.le_trans _ _(w2n bs)Sponge ltac:(lia))).
destruct(YibB s bs pl rows n bo arr tx log buf msg fence first extended Tables(fun b len R=>or_introl(or_introl(or_introl R)))LowBs KeyStart ltac:(destruct Geometry as(_&LB&BA&AX&_);lia)Jnames Storage(proj2 FeeStart) (creation_cache_frame site s _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Owned))as(world&kb&X&Old).
exists world,kb,X.
destruct Prefix as[Hp New Align Span0 _ _ Dom Byte Older].
destruct Geometry as(BL&LB&BA&AX&_).
exact(YiSM s en packet stop bs pl rows n bo arr tx log buf msg fence first world kb X Hp New Align Span0 Dom Byte GKeep BL ltac:(lia) (fun a _=>Older a)Old). }
intros Low en mid frame packet stop more registered Count JournalAt Origin Root Body Time Name Room Span Heap Keys Init Prior Live.
refine(process_cache_from_tail(fun x=>process_cache_exit start x bs arr tx msg fence first packet)input ctxt s0 k lower bo arr pl rows n bs ws D U P en mid frame msg tx log buf dir floor fence first packet stop owns Origin Root Body Time Name Room Span Init Prior Live _(fun x y=>process_exit_frame start x y bs arr tx msg fence first packet)).
intros after last hp Visit HF OpenKeys AfterOrigin AtAfter Exec T Cur Child Named Layout0 Captured Link Handles Before Size Reg Cold0 Current.
pose proof(Process Low en mid frame packet stop Origin Root Body Time Name Room Span Heap Keys Init Prior Live after last hp Visit HF OpenKeys AfterOrigin AtAfter Exec T Cur Child Named Layout0 Captured Link Handles Before Size Reg Cold0 Current)as Sites.
assert(NZ:ptr<>n2w 0).
{ intros E;rewrite E in Low;change(w2n(n2w 0:word 64))with 0 in Low;unfold sourceBase in Low;lia. }
destruct Safe as[Bad|(PtrLow&PtrEnd)];[contradiction|].
assert(Fields:transfer_fields after msg tx fence frame more).
{ refine(Yihp s en after bs pl rows n bo arr tx log buf msg fence first packet stop hp frame key ptr more(creation_cache_frame site s bs pl rows n bo arr tx log buf msg fence first eq_refl Owned)Cold Storage SendCell Al(or_introl(or_intror(conj eq_refl eq_refl))) (proj1 Dest NZ)PtrLow PtrEnd _ Heap(proj1 Init)HF Link).
intros b len Seg;exact(or_introl(or_introl(or_introl Seg))). }
assert(Names:forall k,List.In k[strlit "bal_accounts";Yag false] ->FLOOKUP(globals after)k=FLOOKUP(globals en)k).
{ intros name[<-|[<-|[]]];apply OpenKeys;cbn;tauto. }
assert(SiteFrame:table_heap_frame site en packet stop)by(destruct Heap;constructor;assumption).
destruct(Yfo6 site en after bs pl rows n bo arr tx log buf ws dir floor fence msg first packet stop hp more Seed Warm SiteFrame HF(fun name I=>Keys name(or_intror(or_intror I)))Names(proj1 Reg) (or_intror(conj eq_refl eq_refl)))as(Scan0&_).
pose proof Layout as(_&_&Ptr24&_&Geom&SkSite&LogSite&_).
assert(BSKey:w2n bs+80<=w2n(YE bs)).
{ apply Yk3;destruct(proj1 Init)as(hcap&_&_&_&_&_&Cap&Bl&Tr&Fm&Mf&End&_);lia. }
assert(Recipient:Ytl site msg bs)by(exists ptr;exact(conj PtrLow(conj PtrEnd(conj Ptr24(proj1 Dest NZ))))).
pose proof(YeoK site en msg bs packet stop Recipient SiteFrame Room)as InEn.
pose proof(table_heap_after _ _ _ _ SiteFrame)as HpStop;pose proof(table_heap_before _ _ _ _ HF)as HpBefore.
unfold Yn in HpStop,HpBefore;rewrite HpStop in HpBefore;injection HpBefore as<-.
pose proof(YeoK en after msg bs stop stop InEn HF ltac:(lia))as InAfter.
pose proof(Yfo7 site msg fence first packet Warm(table_heap_before _ _ _ _ SiteFrame))as SeedHead.
pose proof(Yfo8 site en msg packet stop SeedHead SiteFrame)as EntryHead.
pose proof(Yfo8 en after msg stop stop EntryHead HF)as AfterHead.
assert(Limit:w2n stop<=scratchStart).
{ destruct(proj1 Init)as(h&_&_&_&PtrH&_&Max&_).
unfold Yn in PtrH;rewrite HpStop in PtrH;injection PtrH as<-;exact Max. }
pose proof(proj2 Journal)as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
pose proof(dispatch_loop_from_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k after frame D eq_refl U P NibOrder DigBefore Sponge(or_introl(or_introl(or_introl(Ylb _ _ _ _ _ _ _ _ _ _ _))))ltac:(lia)ltac:(lia)FloorBound KeyBo(system_builder_storage_key_bound _ _ _ _ _ _ Geom)ArrTx AfterOrigin ltac:(intros b len[I|I];[left;left;now left|now right])M AtAfter Layout0 InAfter AfterHead(or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))) (or_intror(conj eq_refl eq_refl))PlBs ltac:(pose proof(proj2 Journal)as(_&_&_&BoundTx&_);lia)Scan0 Current(proj2 Journal)Before(fun p z R=>JournalAt p z(reached_trans _ _ _ _ _ _ Visit R)) (Yity s en after bs tx msg fence first packet stop stop owns Tables Cold Heap HF))as Joint.
destruct(split_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after frame BSKey KeyLog ltac:(pose proof(proj2 Journal)as(_&LB&BA&AT&_);lia)Joint)as(Loop&ReplayLoop).
pose proof(dispatch_from_cache_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after frame M AtAfter(proj1 Layout0)InAfter AfterHead Handles(or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))) (or_intror(conj eq_refl eq_refl))PlBs ltac:(pose proof(proj2 Journal)as(_&_&_&BoundTx&_);lia)Loop)as Dispatch.
pose proof(initialized_dispatch_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k after last frame D eq_refl U P NibOrder Sponge PlBs KeyBo ltac:(lia) (system_builder_storage_key_bound _ _ _ _ _ _ Geom) (system_builder_buffer_order _ _ _ _ _ _ Geom) (system_builder_buffer_bound _ _ _ _ _ _ Geom)FloorBound AfterOrigin AtAfter Layout0(fun b len I=>or_introl(or_introl(or_introl I))) (or_introl(or_introl(or_intror(conj eq_refl eq_refl)))) (or_intror(conj eq_refl eq_refl)) (path_mapped _ _ _ _ M AtAfter)(proj1 Layout0)Link Handles InAfter AfterHead Limit Exec T(or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))) (conj Scan0(conj(conj Cold0 Current)Fields))Dispatch)as Depth.
assert(InitialStorage:YqH after tx fence).
{ refine(Yitr s en after bs tx fence packet stop stop Cold Storage _ Heap HF).
pose proof Tables as(h0&_&_&_&Ph&_&_&_&_&Fm&Mf&End0&_).
pose proof(eq_trans(eq_sym Ph)(table_heap_before _ _ _ _ Heap))as E0;injection E0 as ->;lia. }
assert(FeeAfter:YeV tx log after).
{ destruct Owned as(world&item&_&_&_&_&G).
pose proof(Yitx site en bs tx log msg fence first packet stop _ G SiteFrame ltac:(lia)Count(conj(Ycc s site eq_refl(proj1 FeeStart))(YDj s site tx log eq_refl(proj2 FeeStart))))as FeeEn.
refine(Yitx en after bs tx log msg fence first stop stop more(proj1 Init)HF ltac:(lia)_ FeeEn).
apply OpenKeys;unfold Y8c;cbn;tauto. }
pose proof(Sites FeeAfter InitialStorage Depth)as Drive.
pose proof(delegation_from_journal_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after frame M AtAfter(proj1 Layout0)InAfter AfterHead Handles(or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))) (or_intror(conj eq_refl eq_refl))ltac:(lia)ReplayLoop)as Replay.
assert(Children:child_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after last frame).
{ split;[exact Depth|split].
1:{ refine(prepared_from_replay input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after last frame D M U P Seeds DigBefore NibOrder Sponge PlBs KeyLog(proj2 Journal) (fun p st Hit=>JournalAt p st(reached_trans _ _ _ _ _ _ Visit Hit))AfterOrigin AtAfter Before _ Drive).
intros b len[Region|Packet];[left;left;left;exact Region|right;exact Packet]. }
intros handler done To Eval TimeH MsgH EvH Saved Changed Nonempty RegH.
intros depth finish v Hit Same Md Active Rec Cells Data DepthBody DepthCut DepthFr Order.
pose proof(proj2 Journal)as(_&LogEnd&BoEnd&ArrEnd&_).
destruct(depth_replay start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more frame more ltac:(lia)after depth finish handler v(proj1 Reg)FeeAfter InitialStorage Hit Same Md Active Rec Cells Data(or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))))DepthBody DepthCut DepthFr(journal_helpers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k after depth frame D eq_refl AtAfter AfterOrigin ltac:(intros b len[I|I];[left;left;now left|now right]) (system_builder_storage_key_bound _ _ _ _ _ _ Geom)ArrTx U P ltac:(lia)FloorBound(system_builder_buffer_order _ _ _ _ _ _ Geom) (system_builder_buffer_bound _ _ _ _ _ _ Geom)Layout0(proj1(proj2 Layout0))Md Hit Same BSKey KeyLog ltac:(lia) (or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))))Order Depth Replay Nonempty))as((Links&Owner) &StH).
pose proof(Yito handler bs arr tx log Owner)as Clear.
assert(ActiveH:Yak handler bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(Yen handler bs tx msg fence first more _(fun b len I=>or_introl(or_introl(or_introl I))) (proj1(proj1 RegH))). }
destruct(Yitp handler bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ActiveH ltac:(lia)ltac:(lia) (JournalAt _ _(reached_trans _ _ _ _ _ _ Visit To))StH Owner)as(address&LiveH).
destruct Saved as(bank&Bank&_).
exact(replay_handler_cache start handler done frame msg bank _ bs pl rows n bo arr tx log buf address fence first floor packet(path_mapped _ _ _ _(path_mapped _ _ _ _ M AtAfter)To) (proj1 Layout0)EvH MsgH Bank Links(proj2 Journal)LiveH Clear Eval(proj2(proj2 RegH))). }
refine(child_cache_return start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k after last frame D eq_refl U P Seeds(proj2 Journal)AfterOrigin(fun z R=>JournalAt _ z(reached_trans _ _ _ _ _ _ Visit R))AtAfter Layout0 Link(path_mapped _ _ _ _ M AtAfter)Named(proj1(proj2 Layout0))Exec T(or_intror(conj eq_refl eq_refl))Before(conj Reg(conj Cold0 Current))Fields(or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))))Scan0 _(system_builder_storage_key_bound _ _ _ _ _ _ Geom) (system_builder_buffer_order _ _ _ _ _ _ Geom) (system_builder_buffer_bound _ _ _ _ _ _ Geom)Children).
intros b len[I|I];[left;left;now left|now right].
Qed.
End QcmN.
Module QcmO.
Import alist.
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
Import QT QaQ QJ Qab QN.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation clear_body:=(Yh guestFn_clear_account_preserving_balance).
Import HostMemory.
Import Qagt Qcb0 QeF QN.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Clear.
Context(root:prog 64)(initial start:S)(bs arr:word 64).
Local Abbreviation Live:=(fun x:S=>YdM start x bs arr).
Local Abbreviation Found:=(YihY start bs arr).
End Clear.
End QcmO.
Module QcmP.
Import alist.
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
Import QT QaQ QJ Qab QN.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation lookup_body:=(Yh guestFn_get_account).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import HostMemory.
Import Qags QN.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcb0 QcmO.
End QcmP.
Module QcmQ.
Import alist.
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
Import QT QaQ Qab QN.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation empty_body:=(Yh guestFn_acct_empty).
Local Abbreviation YqM:=(Yh guestFn_get_account).
Import HostMemory.
Import Qagu Qcb0 QeF ProtectedGlobal.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Lookup.
Context(start:S)(bs arr:word 64).
Local Abbreviation Live:=(fun x:S=>YdM start x bs arr).
Local Abbreviation Found:=(YihY start bs arr).
End Lookup.
End QcmQ.
Module QcmR.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaQ Qfc Qbf Qab Qqb.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Section Effects.
Variable writer:funname->bool.
Fixpoint pure_callee(fuel:nat)(f:funname):bool:=writer f||bool_decide(f=strlit "trap_with") ||arithmetic_reader 8 f||match fuel with O=>false|S d=>match FLOOKUP Yi f with|Some(_, (b,_))=>checked_frame_control(fun _=>false)(pure_callee d)b|None=>false end end.
End Effects.
End QcmR.
Module QcmS.
Import alist.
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
Import QT QaQ QJ Qab QN.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation lookup_body:=(Yh guestFn_get_account).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import HostMemory.
Import Qags QeF QN.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcb0 QcmO.
Import QcmP QcmQ.
Section Mutations.
Context(start caller:S)(bs arr:word 64).
Local Abbreviation Live:=(fun x:S=>YdM start x bs arr).
End Mutations.
End QcmS.
Module QcmT.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import QT Qtp QlG Qqh QJ QN Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import Qr1.
Import QaQ.
Import ListNotations.
  End QcmT.
Module QcmU.
Import QAc Qat.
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
Import Qju Qhe QT Qag QU Qan QbF QtJ Qnz Qai Qaf QJ QbR Qnu QY QN QG Qc1.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QQN Q7A Qa5 Qa6 Qbd QaW QcT Qh0 Qkx Qjp QkH QnM QaM.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Theorem YiwA input ctxt initial k caller s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start Yee caller ->reached Yb9 caller(Yh guestFn_get_account_optional)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ya1 start ws ->w2n YG<=w2n bs ->forall key,(account_key_phase true s tx key/\Yfv s bs key \/Yfp s tx 8 20 key/\Yfp s bs 72 20 key) ->Ya s(strlit "addr")key ->YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ycm s ws bs ->Ycm t ws bs/\YbV t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Root At.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst initial D).
destruct system_tail_dominance_checked as(Closed&Safe&_).
assert(Bad:YfA Yeg YcQm YP4 Yee=false)by(vm_compute;reflexivity).
destruct(Yfu _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q&st&K&Visit&From).
pose proof(Yc7 Yeg _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
refine(YiRn input ctxt initial k Yev st s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first D _ Visit _).
- intros p u Route.
assert(Stable:keeps_key YaF YsS Yev=true)by(vm_compute;reflexivity).
rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)_ _ _ _(YN _ _ C _ _ Visit)Stable Route)).
exact(Y3s input ctxt initial k st D Visit).
- destruct optional_query_origin as(Decl&Parents&Mark&Good&Off).
pose proof(YN _ _ C _ _ Root)as Cc.
destruct(Ygm YdVM(fun _=>false)YdVN Decl Parents Yb9 caller s query Cc Good Off At Mark)as(p&u&Seen&_& [No|(f&args&ls&rt&_&Here&Enter& ->)]);[discriminate No|].
exact(reached_trans _ _ _ _ _ _ From(Y63 YKe Yee caller p u f args query ls rt Seen Here Enter)).
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End QcmU.
Module QcmV.
Import Qat.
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
Import QT QbF QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q7A QaM.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import QcmU Qcb0 QaT Qa9 QaQ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End QcmV.
Module QcmW.
Import Qat.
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
Import QT QbF QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q7A QaM.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import QcmU Qcb0 QcmV.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End QcmW.
Module QcmX.
Import Qat.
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
Import QT QbF QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q7A QaM.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import QcmU Qcb0 QaT Qa9 QaQ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcmV Qhl.
Import Qy6 QpN.
Definition YiwB r hp key:=let a:=table_arrays_at r in let tab:=Yo r in let size:=Yaw r in YMH tab(array_order a)(Yde a)key hp size \/YpU tab hp(array_keys a)(array_nodes a)(array_order a)(Yde a)(table_stride r)key size.
End QcmX.
Module QcmY.
Import Qat.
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
Import QT QbF QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q7A QaM.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import QcmU Qcb0 QaT Qa9 QaQ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcmV Qhl.
End QcmY.
Module QcmZ.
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
Import QN QT QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj Qha QgV Qaem Qow.
Import alignment.
Import QhI QaM Qdx Qkx Qbe Qab.
Local Opaque guestAst Yb9.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition journal_increment(p:prog 64):bool:=match p with Assign Global k _=>bool_decide(k=strlit "journal_n")|_=>false end.
End QcmZ.
Module Qcma.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import QT Qtp QlG Qqh QJ QN Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import Qr1.
Import QaQ.
Import ListNotations.
Import QiN.
End Qcma.
Module Qcmb.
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
Import QN QT QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj Qha QgV Qaem Qow.
Import alignment.
Import QhI QaM Qdx Qkx Qbe Qab.
Local Opaque guestAst Yb9.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcmZ Qcb0 QiN.
End Qcmb.
Module Qcmc.
Import Qat.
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
Import QT QbF QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q7A QaM.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import QcmU Qcb0 QaT Qa9 QaQ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcmV Qhl.
Import QcmX QcmY Qcmb Qcb0 Qab QcmW.
End Qcmc.
Module Qcmd.
Import alist.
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
Import QT QaQ QJ Qab QN.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation lookup_body:=(Yh guestFn_get_account).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import HostMemory.
Import Qags QN.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcb0 QcmO.
Import QcmP QcmQ.
Import SourceSemantics.
Import QcmS.
Import QcmW QaM Qcmc Qcmb.
End Qcmd.
Module Q5G.
Import Qdq.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import QcD QnY QZ QT Qcb Qan Qtp QlG Qqh QJ QeF QN Qat Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import Qr1.
Import QqB Qlf QhN QbE QcC Qbi QdY Qau Qbm QbV QaQ Qqm.
Import ListNotations.
  Lemma YiwC {F}(s t:state 64 F)bs pl rows n bo arr c hp property:YbR s bo arr pl rows n bs c ->Yn s hp ->Yql s bs bo arr ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n bo+88 \/w2n arr<=w2n a) ->memory t a=memory s a) ->YvE s bs property ->YvE t bs property.
Proof.
intros(_&_&Ix&_)H Sep Before Bound D B Keep Previous.
destruct Ix as(h&journal&buf&items&r&Ptr&_&_&_&BufLo&Hi&Bl&Gr&ND&Bounds&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(Bm:List.Forall2(YaU t bs)(block_rows++[YaL])items).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|intros a[L R];apply Keep;lia]|exact Bl].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity]. }
assert(R:forall r,List.In r items ->YaB s hp r)by(intros row I;exact(proj1(proj1 Gr row I))).
specialize(Sep hp items Bl R).
assert(Gm:Yeq t hp(YDn bs pl rows n journal bo arr buf)items).
{ refine(YyO s t hp hp _ items Gr(N.le_refl _)D B _).
intros item base len a I Seg[Left Right].
destruct(Ydw s hp item base len(R item I)Seg).
pose proof(Sep item I base len Seg)as Apart.
unfold YU,Yds in Apart;apply Keep;lia. }
intros h' xs Bl' Ready.
assert(Eq:xs=items).
{ apply(Yv9 t h' hp bs _ xs items Bl' Bm Ready).
intros item I;exact(proj1(proj1 Gm item I)). }
subst xs;exact(Previous hp items Bl R).
Qed.
Theorem YiwD(start s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr c hp top:YbR s bo arr pl rows n bs c ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->Yql s bs bo arr ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") -> (forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n bo+88 \/w2n arr<=w2n a) ->memory t a=memory s a) ->YdM start s bs arr ->YdM start t bs arr.
Proof.
intros Cat H T Grow Rows Before Bound D B Name Keep(h&world&item&Ptr&Work&Cache&Place&Gap).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof Work as(Low&_).
pose proof(Yl7 s hp world item(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Low)Cache)as Fit.
pose proof Cache as(_& (_&Slot) &_&Room&Ready).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&End&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
exists top,world,item;refine(conj T(conj Work(conj _(conj _ _)))).
- refine(Yjd s t hp top world item Cache Grow Name D B _).
intros b len a Reg[L R];specialize(Fit b len Reg).
apply Keep;[lia|destruct Reg as[(-> & ->)|Seg];[left;lia|destruct(Gap b len Seg)as[Early|[Late _]];lia]].
- exists lo,hi;split;[exact Min|].
apply(Yr7 s t world bs lo hi(Yo item)Forest Eq Room).
pose proof(Fit(Yo item)88(or_intror(or_introl(conj eq_refl eq_refl))))as Span.
intros;apply Keep;lia.
- intros b len Seg;destruct(Gap b len Seg)as[Early|[Late R]];[now left|right].
split;[exact Late|exact(YiwC s t bs pl rows n bo arr c hp _ Cat H Rows Before Bound D B Keep R)].
Qed.
End Q5G.
Module Qcme.
Import Qab.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import QT Qtp QlG Qqh QJ QN Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import Qr1.
Import ListNotations.
Import Q5G QeP.
Import QvP.
  End Qcme.
Module Qcmf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QqW Qzj QqB Qwm QbR Qab QN Qau Qat QlC QcA0 QeF Qag Qo3 QbU QT QJ Qwv Qcv Qa9.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.
Import Qav.
  Theorem YiwE(start before mark:state 64 HostMemory.HostMemory)bs arr:code before=Yi ->evaluate(YaY,before)=(None,mark) ->88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=dimword 64 ->YdM start before bs arr -> (forall world,FLOOKUP(globals before)(strlit "ws")=Some(ValWord world) ->Ya1 start world ->forall build mid,reached YaY before Ybb build ->Yj build=Yj before ->evaluate(Ybb,build)=(None,mid) ->exists next,YhF mid world bs(n2w 88) (n2w(w2n arr-48)) (YdL(n2w(w2n arr-48))next)next/\ forall en z ret,reached YaY before(Yh guestFn_merge_tx_into_block)en ->Yj en=Yj mid ->evaluate(Yh guestFn_merge_tx_into_block,en)=(Some(panSem.Return ret),z) ->Yj mark=Yj z ->clock mark=clock z ->exists w hp old others region tx,region(n2w 88:word 64)(w2n bs+80-88) /\ (forall c k,YdL(n2w(w2n arr-48))next c k ->region c k) /\ Ycf region en z/\Yj w=Yj z/\Yh7 w hp region bs tx arr old others) ->YdM start mark bs arr.
Proof.
intros M Inc Low BA Fit(_&world&q&_&Work& (Name&_) &_)Merge.
assert(W:FLOOKUP(globals mark)(strlit "ws")=Some(ValWord world)).
{ rewrite(Yao _ _(proj1 decoder_keeps_ws)(YaY,before)M(eq_refl:keeps_key(strlit "ws")YmX YaY=true)_ _ Inc);exact Name. }
destruct(YXM before mark M Inc)as(build&mid&en&z&ret&Br&Run&Fb&Er&Fe&Done&Fz&Time).
destruct(Merge world Name Work build mid Br Fb Run)as(next&Data&Finish).
destruct(Finish en z ret Er Fe Done Fz Time)as(w&hp&old&others&region&tx&Early&Late&Keep&Fw&Top).
assert(Frame:Ycf region mid mark).
{ intros c k a J K;exact(eq_trans(f_equal(fun x=>memory x a)Fz)(eq_trans(Keep c k a J K)(f_equal(fun x=>memory x a)Fe))). }
destruct(evaluate_invariants _ _ _ _ Done)as(D&_&E&_).
assert(Dom:memaddrs mark=memaddrs mid)by exact(eq_trans(f_equal(@memaddrs 64 HostMemory.HostMemory)Fz)(eq_trans D(f_equal(@memaddrs 64 HostMemory.HostMemory)Fe))).
assert(Byte:be mark=be mid)by exact(eq_trans(f_equal(@be 64 HostMemory.HostMemory)Fz)(eq_trans E(f_equal(@be 64 HostMemory.HostMemory)Fe))).
assert(Bound:w2n(n2w(w2n arr-48):word 64)+176=w2n arr+128).
{ rewrite w2n_n2w,N.mod_small by lia;lia. }
refine(proj1(YhcE start mid mark w bs(n2w 88) (n2w(w2n arr-48))tx arr hp old others region world next arr(N.le_refl 88)ltac:(lia)BA ltac:(lia)Work W Data _ Early Late Dom Byte Frame(eq_trans Fw(eq_sym Fz))Top)).
intros c k(_&L);unfold YU;lia.
Qed.
End Qcmf.
Module QFx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QqW Qzj QqB Qwm QbR Qab QN Qau Qat QlC Qae Qcr QeF QbU QT QJ Qcv Qa9.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.
Import QbV Qcmf.
  Definition YiwF(s:state 64 HostMemory.HostMemory)world bs(arr:word 64)item:=YhF s world bs(n2w 88) (n2w(w2n arr-48)) (YdL(n2w(w2n arr-48))item)item/\ forall p k,YdL(n2w(w2n arr-48))item p k ->YvE s bs(fun old=>forall r,List.In r old ->forall c n,YV r c n ->YU p k c n).
Lemma Y27(start s:state 64 HostMemory.HostMemory)world bs arr:88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=dimword 64 ->YdM start s bs arr ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord world) ->exists hp item,Yn s hp/\YbY s hp world item/\YiwF s world bs arr item.
Proof.
intros Low BA Fit(hp&w&item&Ptr& (Floor&_) &Cache&Place&Gap)Name.
pose proof Cache as(W&Slot&Size&Older&Ready).
rewrite Name in W;injection W as<-.
assert(Cut:w2n(n2w(w2n arr-48):word 64)+176=w2n arr+128).
{ rewrite w2n_n2w,N.mod_small by lia;lia. }
change(2701132496<=w2n world)in Floor.
exists hp,item;refine(conj Ptr(conj Cache(conj _ _))).
- refine(conj _(conj Place(conj Slot(conj Size(conj Older(conj(ex_intro _ hp Ready)(conj _ _))))))).
+change(w2n(n2w 88:word 64))with 88;lia.
+intros c k Seg;pose proof(Ydw s hp item c k Ready Seg).
specialize(Gap c k Seg);change(w2n(n2w 88:word 64))with 88;lia.
+exact(fun _ _ J=>J).
- intros p k(Seg&High);destruct(Gap p k Seg)as[Early|[_ Rows]];[lia|exact Rows].
Qed.
Definition YiwG(start before mark:state 64 HostMemory.HostMemory)bs arr:=forall world,FLOOKUP(globals before)(strlit "ws")=Some(ValWord world) ->Ya1 start world ->forall build mid,reached YaY before Ybb build ->Yj build=Yj before ->evaluate(Ybb,build)=(None,mid) ->forall hp item,Yn build hp ->YbY build hp world item ->YiwF build world bs arr item ->exists next,YhF mid world bs(n2w 88) (n2w(w2n arr-48)) (YdL(n2w(w2n arr-48))next)next/\ forall en z ret,reached YaY before(Yh guestFn_merge_tx_into_block)en ->Yj en=Yj mid ->evaluate(Yh guestFn_merge_tx_into_block,en)=(Some(panSem.Return ret),z) ->Yj mark=Yj z ->clock mark=clock z ->exists w hp old others region tx,region(n2w 88:word 64)(w2n bs+80-88) /\ (forall c k,YdL(n2w(w2n arr-48))next c k ->region c k) /\ Ycf region en z/\Yj w=Yj z/\Yh7 w hp region bs tx arr old others.
Theorem YiwH(start before mark:state 64 HostMemory.HostMemory)bs arr:code before=Yi ->evaluate(YaY,before)=(None,mark) ->88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=dimword 64 ->YiwG start before mark bs arr ->YdM start before bs arr ->YdM start mark bs arr.
Proof.
intros M Inc Low BA Fit Steps Cache.
refine(YiwE start before mark bs arr M Inc Low BA Fit Cache _).
intros world Key Work build mid Br Fb Run.
destruct(Y27 start before world bs arr Low BA Fit Cache Key)as(hp&item&H&Ready&Seed).
refine(Steps world Key Work build mid Br Fb Run hp item _ _ _).
- change(Yn(Yj build)hp);rewrite Fb;exact H.
- change(YbY(Yj build)hp world item);rewrite Fb;exact Ready.
- change(YiwF(Yj build)world bs arr item);rewrite Fb;exact Seed.
Qed.
End QFx.
Module Qcmg.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QaM QbF QbB QJ Qvi Qa5 QN QrS Qak QUY.
Open Scope N_scope.
Local Example receipt_invoke_path:prefix_target Yol[]Yae=Some YcT.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst Ybk YuZ.
Import HostMemory.
Import Qab.
Local Example wrapper_lookup:FLOOKUP Yi(strlit "process_message_call")=Some([(strlit "msg",One)],(Ybk,One)).
Proof. vm_compute;reflexivity. Qed.
End Qcmg.
Module Q5H.
Import Qdq.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import QcD QnY QZ QT Qcb Qan Qtp QlG Qqh QJ QeF QN Qat Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import Qr1.
Import QqB QbE QcC Qbi QdY Qau Qbm QbV QaQ Qqm QbO.
Import ListNotations.
Import Qp9.
  Lemma YiwI {F}(s t:state 64 F)bs pl rows n bo arr c hp property:YbR s bo arr pl rows n bs c ->Yn s hp ->w2n YG<=w2n bs ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YvE s bs property ->YvE t bs property.
Proof.
intros(_&_&Ix&_)H Before D B Keep Previous.
destruct Ix as(h&journal&buf&items&r&Ptr&_&_&_&BufLo&Hi&Bl&Gr&ND&Bounds&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl)))as HB.
assert(Bm:List.Forall2(YaU t bs)(block_rows++[YaL])items).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|intros a[L R];apply Keep;lia]|exact Bl].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity]. }
assert(R:forall r,List.In r items ->YaB s hp r)by(intros row I;exact(proj1(proj1 Gr row I))).
assert(Gm:Yeq t hp(YDn bs pl rows n journal bo arr buf)items).
{ refine(YyO s t hp hp _ items Gr(N.le_refl _)D B _).
intros item base len a I Seg[Left Right].
destruct(Ydw s hp item base len(R item I)Seg).
assert(Apart:YU(n2w 88)(w2n bs+80-88)base len).
{ apply(proj2(proj1 Gr item I));[unfold YDn,YbE;right;right;right;right;right;auto|exact Seg]. }
unfold YU in Apart;change(w2n(n2w 88:word 64))with 88 in Apart.
assert(88<=w2n YG)by(vm_compute;discriminate).
pose proof(proj1(R item I))as Min;unfold sourceBase in Min.
apply Keep;lia. }
intros h' xs Bl' Ready.
assert(Eq:xs=items).
{ apply(Yv9 t h' hp bs _ xs items Bl' Bm Ready).
intros item I;exact(proj1(proj1 Gm item I)). }
subst xs;exact(Previous hp items Bl R).
Qed.
Lemma YiwJ(start s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr c hp top:YbR s bo arr pl rows n bs c ->w2n YG<=w2n bs ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") -> (forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YdM start s bs arr ->YdM start t bs arr.
Proof.
intros Cat Before H T Grow Dom Byte Name Keep(h&world&item&Ptr&Work&Cache&Place&Gap).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof Work as(Low&_).
pose proof(Yl7 s hp world item(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Low)Cache)as Fit.
pose proof Cache as(_& (_&Slot) &_&Room&Ready).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&End&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
exists top,world,item;refine(conj T(conj Work(conj _(conj _ _)))).
- refine(Yjd s t hp top world item Cache Grow Name Dom Byte _).
intros b len a Reg[L R];specialize(Fit b len Reg).
apply Keep;[|lia].
destruct Reg as[(-> & ->)|Seg];[lia|].
pose proof(YuG s hp item Ready b len Seg);lia.
- exists lo,hi;split;[exact Min|].
apply(Yr7 s t world bs lo hi(Yo item)Forest Eq Room).
specialize(Fit world 40(or_introl(conj eq_refl eq_refl))).
pose proof Cat as(_&_& (h&log&buf&items&r&H0&_&_&_&_&_&_&_&_&Bounds&_) &_).
unfold Yn in H0;rewrite H in H0;injection H0 as<-.
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl))).
intros a L R;apply Keep;lia.
- intros b len Seg;destruct(Gap b len Seg)as[Early|[Late Sep]];[now left|right;split;[exact Late|]].
exact(YiwI s t bs pl rows n bo arr c hp _ Cat H Before Dom Byte Keep Sep).
Qed.
End Q5H.
Module Q5U.
Import QhJ Qdq.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import QcD QnY QZ QT Qcb Qan Qtp QlG Qqh QJ QeF QN Qat Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import Qr1.
Import QqB QbE QcC Qbi QdY Qau Qbm QbV QaQ Qqm QbO.
Import ListNotations.
Import Q2E QPN Qkx QE8 Qaa QcM.
  Lemma YiwK {F}(s t:state 64 F)bs pl rows n bo arr c hp property:YbR s bo arr pl rows n bs c ->Yn s hp ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n bo \/w2n bo+72<=w2n a) ->memory t a=memory s a) ->YvE s bs property ->YvE t bs property.
Proof.
intros(_&_&Ix&_)H Before Bound D B Keep Previous.
destruct Ix as(h&journal&buf&items&r&Ptr&_&_&_&BufLo&Hi&Bl&Gr&ND&Bounds&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(Bm:List.Forall2(YaU t bs)(block_rows++[YaL])items).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|intros a[L R];apply Keep;lia]|exact Bl].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity]. }
assert(R:forall r,List.In r items ->YaB s hp r)by(intros row I;exact(proj1(proj1 Gr row I))).
assert(BoR:YDn bs pl rows n journal bo arr buf bo 72)by(unfold YDn,YbE,journal_output_regions,YLt;auto 12).
assert(Gm:Yeq t hp(YDn bs pl rows n journal bo arr buf)items).
{ refine(YyO s t hp hp _ items Gr(N.le_refl _)D B _).
intros item base len a I Seg[Left Right].
destruct(Ydw s hp item base len(R item I)Seg).
pose proof(proj2(proj1 Gr item I)bo 72 base len BoR Seg)as Apart.
unfold YU in Apart;apply Keep;lia. }
intros h' xs Bl' Ready.
assert(Eq:xs=items).
{ apply(Yv9 t h' hp bs _ xs items Bl' Bm Ready).
intros item I;exact(proj1(proj1 Gm item I)). }
subst xs;exact(Previous hp items Bl R).
Qed.
Theorem YiwL(start s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr c hp top:YbR s bo arr pl rows n bs c ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") -> (forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n bo \/w2n bo+72<=w2n a) ->memory t a=memory s a) ->YdM start s bs arr ->YdM start t bs arr.
Proof.
intros Cat H T Grow Before Bound D B Name Keep(h&world&item&Ptr&Work&Cache&Place&Gap).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof Work as(Low&_).
pose proof(Yl7 s hp world item(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Low)Cache)as Fit.
pose proof Cache as(_& (_&Slot) &_&Room&Ready).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&End&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
exists top,world,item;refine(conj T(conj Work(conj _(conj _ _)))).
- refine(Yjd s t hp top world item Cache Grow Name D B _).
intros b len a Reg[L R];specialize(Fit b len Reg).
apply Keep;[lia|destruct Reg as[(-> & ->)|Seg];[left;lia|destruct(Gap b len Seg)as[Early|[Late _]];lia]].
- exists lo,hi;split;[exact Min|].
apply(Yr7 s t world bs lo hi(Yo item)Forest Eq Room).
pose proof(Fit(Yo item)88(or_intror(or_introl(conj eq_refl eq_refl))))as Span.
intros;apply Keep;lia.
- intros b len Seg;destruct(Gap b len Seg)as[Early|[Late R]];[now left|right].
split;[exact Late|exact(YiwK s t bs pl rows n bo arr c hp _ Cat H Before Bound D B Keep R)].
Qed.
Theorem YiwM(start s t:state 64 HostMemory.HostMemory)bo arr pl rows n bs c p r:List.In p(invariant_sites YNn Yb9) ->YdKF p=true ->YbR s bo arr pl rows n bs c ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr ->evaluate(p,s)=(r,t) ->YdM start s bs arr ->YdM start t bs arr.
Proof.
intros In Site Cat Before Bound Run.
assert(Member:List.In p(filter YdKF(invariant_sites YNn Yb9)))by(apply filter_In;auto).
rewrite receipt_counter_sites_checked in Member;apply in_map_iff in Member as([off name] & <- &Choice).
assert(Small:off<=48)by(cbn[YdKE List.In]in Choice;destruct Choice as[E|[E|[E|[E|[]]]]];injection E as<- <-;lia).
pose proof Cat as(_& (idx&Journal) & (hp&log&buf&items&tab&H&_) &_).
destruct Journal as(h&key&log0&hdr&tab0&_&_&_&_&_&_&_&_&Fields&_).
destruct(YeeJ s t bo off name r(proj1 Fields)Run)as(G&Word).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YiwL start s t bs pl rows n bo arr c hp hp Cat H _(N.le_refl _)Before Bound D B _ _).
- unfold Yn;now rewrite G.
- now rewrite G.
- intros a High Away;apply Word;intro Eq;subst a;rewrite Yq in Away by(pose proof(w2n_lt arr);lia);lia.
Qed.
End Q5U.
Module Q5V.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT QdK QbY Qp1 QlG QtR QAV QeV.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yg5:=(Yh guestFn_process_general_purpose_requests).
Import Qag ProtectedGlobal QxA Qh5.
Import extra.
Import Qagm.
Import Qb2N QXz.
Local Abbreviation body:=(Yh guestFn_encode_receipt).
Import HostMemory.
Import Q2F Q5H Q36 Qr1 Q5U.
Example encoder_cache_key:forallb(Qag.entry_ok(strlit "ws")Yeim)(functions guestAst) &&keeps_key(strlit "ws")Yeim body=true.
Proof. vm_compute;reflexivity. Qed.
End Q5V.
Module Qcmh.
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
Import QN QT QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj Qha QgV Qaem Qow.
Import alignment.
Import QhI QaM Qdx Qkx Qha Qagm Qh5 QUB QvP Qbl Qdh.
Definition stable_push:=match find_binding(strlit "rl")Yb9 with Some p=>p|None=>Skip end.
Definition receipt_before_stable:=before_mark YdJt Yb9.
Import HostMemory.
Import Qcb0 QUY.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End Qcmh.
Module Q5w.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import QT Qtp QlG Qqh QJ QN Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import Qr1.
Import Qat Qa9 QaQ QaM QJ Qab Qkx QvP.
Import ProtectedGlobal QxA Qh5.
Import extra.
Import Qkx Qagm.
Import Qdx.
Import QUB QUl Q36.
Definition YiwN p:=YdJt p||YNn p.
Definition outside_copy p:=negb(YdJr p||YdTj p).
End Q5w.
Module Qcmi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT QdK QbY Qp1 QlG QtR QAV QeV.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yg5:=(Yh guestFn_process_general_purpose_requests).
Import ProtectedGlobal QxA Qh5.
Import extra.
Import Qagm.
Import Qb2N QXz.
Import Q2F Qdx.
Local Abbreviation encoder:=(Yh guestFn_encode_receipt).
Import Q0Y Qagm Qb2O Qb2P Qb2Q QCB.
Import HostMemory.
Import QvP Qcb0 Q0N.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End Qcmi.
Module Q2Y.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qe0 QJ SiteTracker QN QT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qbs QbY Qdc QgI QaM Qab QY6.
Import QUl.
Import QRB Qav QbN Q2f QaQ Q3D.
Import Q0x ProtectedGlobal.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma at_raw_binding {F}(s u:state 64 F)q:code s=Yi ->reached Yxs s q u ->YTj q=true ->u=s.
Proof.
intros C At Mark;destruct(Ya3 _ _ _ _ At)as[(_&Eq)|(child&v&E&Next)];[congruence|].
exfalso;enough(Off:excludes_site YTj outside_transaction child=true).
{ pose proof(YaR _ _(proj1 raw_push_closed)child v q u(YfE _ _ _ _ C E)Off Next);congruence. }
unfold Yxs in E;inversion E;subst;[eapply YeI;[exact(proj1 raw_push_closed)|exact C|eassumption|reflexivity]|reflexivity].
Qed.
End Q2Y.
Module Q4k.
Import Qdq.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import QT Qcb Qtp QlG Qqh QJ QN Qat Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import Qr1.
Import QqB QbE QcC Qbi QdY Qau Qbm QaQ Qqm.
Import ListNotations.
Import QCB.
  Inductive cache_row_read {F}(s:state 64 F)hp bs pl rows n bo arr:word 64 ->Prop:= |cache_block a:YD bs 80 a ->cache_row_read s hp bs pl rows n bo arr a|cache_segment log buf items tab b len a:Yeq s hp(YDn bs pl rows n log bo arr buf)items ->List.Forall2(YaU s bs)(block_rows++[YaL])items ->List.In tab items ->YV tab b len ->YD b len a ->cache_row_read s hp bs pl rows n bo arr a.
Lemma YiwO {F}(s t:state 64 F)bs pl rows n bo arr c hp property:YbR s bo arr pl rows n bs c ->Yn s hp ->memaddrs t=memaddrs s ->be t=be s -> (forall a,cache_row_read s hp bs pl rows n bo arr a ->memory t a=memory s a) ->YvE s bs property ->YvE t bs property.
Proof.
intros(_&_&Ix&_)H D B Keep Previous.
destruct Ix as(h&journal&buf&items&r&Ptr&_&_&_&BufLo&Hi&Bl&Gr&ND&Bounds&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl)))as HB.
assert(Bm:List.Forall2(YaU t bs)(block_rows++[YaL])items).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|intros a R;apply Keep;now apply cache_block]|exact Bl].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity]. }
assert(R:forall r,List.In r items ->YaB s hp r)by(intros row I;exact(proj1(proj1 Gr row I))).
assert(Gm:Yeq t hp(YDn bs pl rows n journal bo arr buf)items).
{ refine(YyO s t hp hp _ items Gr(N.le_refl _)D B _).
intros item base len a I Seg[Left Right].
apply Keep;exact(cache_segment s hp bs pl rows n bo arr journal buf items item base len a Gr Bl I Seg(conj Left Right)). }
intros h' xs Bl' Ready.
assert(Eq:xs=items).
{ apply(Yv9 t h' hp bs _ xs items Bl' Bm Ready).
intros item I;exact(proj1(proj1 Gm item I)). }
subst xs;exact(Previous hp items Bl R).
Qed.
End Q4k.
Module QDX.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qe0 QJ SiteTracker QN QT Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QbY Qdc QgI QaM Qab QY6.
Import QRB QaQ Q0Y.
Import QPZ Q0x QE9 ProtectedGlobal.
Import HostMemory.
Import QeF.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q2Y Q4k Qau Qat QeF Qcr QCB.
Definition YiwP(s:S)hp bs pl rows n bo arr a:=cache_row_read s hp bs pl rows n bo arr a \/w2n a+8<=w2n bs \/exists world item b len,YbY s hp world item/\YV item b len/\ w2n arr+128<=w2n b/\YD b len a.
Definition YiwQ(start caller:S)bo arr pl rows n bs:=forall s,caller_path Yuy(Seq Yuf YhqV)s(Yein false)caller ->exists c raw stable read hp,YhqN s bo arr pl rows n bs c raw stable read/\ Yn s hp/\YdM start s bs arr/\ forall a,YiwP s hp bs pl rows n bo arr a ->read a.
End QDX.
Module Q37.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import QT Qtp QlG Qqh QJ QeF QN Qat Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import Qr1.
Import Qat Qa9 QaQ QaM QJ Qab Qkx QvP.
Import ProtectedGlobal QxA Qh5.
Import extra.
Import Qkx QE8 Qagm.
Import Qdx.
Import Q36 Qcmh.
Import Q0N Qcmi Q5w QTU Q0Y.
Definition before_leaf p:=YdU8 p||YiwN p.
Import Q0z QFu Qcb0 QPZ QDX Q2Y Q2s QRB.
Definition YiwR f:=receipt_callee f&&negb(bool_decide(f=strlit "lst_push")).
Definition YiwS p:=negb(before_leaf p) ||YNn p.
Fixpoint before_loop_check(p:prog 64):bool:=if Yuy p then true else negb(before_leaf p) &&match p with|Seq a b=>Yfm before_leaf YiwR a&&forallb YiwS(invariant_sites before_leaf a) &&before_loop_check b|Dec _ _ _ b=>before_loop_check b|DecCall _ _ f _ b=>YiwR f&&before_loop_check b|_=>false end.
Example checked_loop_prefix:before_loop_check Yb9=true/\ replace_spine Yuy(Seq Yuf YCv)(Yein false)=Some Yb9.
Proof. vm_compute;split;reflexivity. Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiwT(start caller:S)bo arr pl rows n bs:=forall s,caller_path Yuy(Seq Yuf YhqV)s(Yein false)caller ->YdM start s bs arr ->exists c raw stable read hp,QE9.YhqN s bo arr pl rows n bs c raw stable read/\ Yn s hp/\forall a,YiwP s hp bs pl rows n bo arr a ->read a.
End Q37.
Module Qcmj.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import QT Qtp QlG Qqh QJ QN Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import Qr1.
Import Qat Qa9 QaQ QaM QJ Qab Qkx QvP.
Import ProtectedGlobal QxA Qh5.
Import extra.
Import Qkx QE8 Qagm.
Import Qdx.
Import Q36.
Import Q0N Qcmi Q5w Q0Y Q37.
Definition tail_sites b:=invariant_sites YNn(YhqR b).
End Qcmj.
Module Qcmk.
Import alist.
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
Import QT QaQ QJ Qab QN.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation lookup_body:=(Yh guestFn_get_account).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import HostMemory.
Import Qags QN.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcb0 QcmO.
Import QcmP QcmQ.
Import SourceSemantics.
Import QcmS.
Import QcmW QaM Qcmc Qcmb.
Import Qcmd.
  End Qcmk.
Module Qcml.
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
Import SourceSemantics Parameters.
Import panLang.
Import Qb8 Qev QT Qag QfS Qb5 Qai QJ Qab Qqw QN QG.
Open Scope N_scope.
Import Qvy QnE Qak QPJ Qi5 QaX QaM QbY QQ QgC Qac QY QdO Qbw QaI.
Local Example setup_route:unique_route[seq_second;seq_second]YK1 YwC YlK.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example keys_ok:forallb(fun k=>forallb(Qag.entry_ok k Yht)(functions guestAst) &&keeps_key k Yht YlK) [strlit "bal_accounts";Ybm;Yag true;Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Lemma YiwU {F}(start en:state 64 F):mapped start ->reached QG.entry_call start Yae en ->exists s b,reached QG.entry_call start YwC s/\ evaluate(YPr,s)=(None,b) /\reached YlK b Yae en.
Proof.
intros M At.
destruct(YJp start en M At)as(init&head&ordinal&ls&val&last&Seen&ToEn&_).
destruct(YLH start init M Seen)as(call&Root&ToInit).
destruct(YeX _ _ _ _ start call setup_route(proj1 M)Root)as(s&Visit&Path).
exists s,call;split;[exact Visit|split].
- rewrite bal_site_shape in Path.
cbn[QaX.follows_route descend]in Path.
destruct Path as(p&u&Eq&First&Rest);injection Eq as<-.
cbn[QaX.follows_route descend]in Rest.
destruct Rest as(q&v&Eq&Second&_& ->);injection Eq as<-.
inversion First;subst;inversion Second;subst.
match goal with H:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as<- end;assumption.
- exact(reached_trans _ _ _ _ _ _(YdD _ _ _ _ _ ToInit)ToEn).
Qed.
Lemma Y4H {F}(start en:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yae en ->lower<=clock en ->exists b floor,YVT b floor/\reached YlK b Yae en/\code b=Yi.
Proof.
intros M Base U P R Time.
destruct(YiwU start en M R)as(s&b&Visit&Run&To).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(evaluate_clock _ _ _ _ Run)as T.
pose proof(Yctu start s lower M Base U P Visit ltac:(pose proof(Yas _ _ _ _ To);lia))as A.
pose proof A as(h&fp&sp& (H&_) &_&Hi&_).
exists b,(w2n h);refine(conj _(conj To(proj1(YI _ _ _ _ Run Ms)))).
exact(proj1(YcxS s b(w2n h)Ms A(ex_intro _ h(conj H(conj(N.le_refl _)Hi)))Run)).
Qed.
Definition Y2v:=[strlit "bal_accounts";Ybm;Yag true;Yag false].
Lemma YDD {F}(s t:state 64 F)p:code s=Yi ->reached YlK s p t ->forall key,List.In key Y2v ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C To key I.
pose proof keys_ok as K;apply forallb_forall with(x:=key)in K;[|exact I].
apply andb_true_iff in K;exact(proj2(Yaf _ _(proj1 K)_ _ _ _ C(proj2 K)To)).
Qed.
Lemma Y6K {F}(start en:state 64 F)lower p(t:state 64 F)dir buf:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yae en ->lower<=clock en ->reached Yae en p t ->FLOOKUP(globals en)(strlit "bal_accounts")=Some(ValWord dir) ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->w2n dir<=w2n buf/\ (forall ix,FLOOKUP(globals en)(Yag true)=Some(ValWord ix) ->w2n dir+176<=w2n ix/\w2n ix+88<=w2n buf) /\ forall key,List.In key Y2v ->FLOOKUP(globals t)key=FLOOKUP(globals en)key.
Proof.
intros M B U P R Time To Name Key.
destruct(Y4H start en lower M B U P R Time)as(b&floor& (tab&key&hp&_&_&_&_&Buf&Init) &Path&Code).
cbn[initialized_builder_tables builder_rows builder_name builder_size builder_stride]in Init.
destruct Init as(next&Tab&T&_&stor&_&Nxt&_&last&Stor&Len&_&High).
pose proof(YDD _ _ _ Code Path)as Keep.
rewrite(Keep _(or_introl eq_refl))in Name.
rewrite(Keep _(or_intror(or_introl eq_refl)))in Key.
change(FLOOKUP(globals b)Ybm=Some(ValWord key))in Buf.
change(FLOOKUP(globals b)(Yag true)=Some(ValWord stor))in Stor.
rewrite Name in Tab;injection Tab as<-;rewrite Key in Buf;injection Buf as<-.
split;[lia|split].
- intros ix Ix;rewrite(Keep _(or_intror(or_intror(or_introl eq_refl))))in Ix.
rewrite Ix in Stor;injection Stor as<-;lia.
- intros k I;rewrite(Keep k I);exact(YDD _ _ _ Code(reached_trans _ _ _ _ _ _ Path To)k I).
Qed.
End Qcml.
Module Q4l.
Import Q4x QZv Qab.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import QaD QbV QcD Qas QZ QT Qdr Qb3 Qaa QQ Qc9i QJ Q2N Q4x QN Qau Qat Qc5p QvS Qyq Qtz Qr3 QuJ Q3k QTJ QIe QsF QPp QQL QcP Qc9E Qac QeB QcjC QSi Qc9y.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q7m QqW QqU QtM Qya Qae.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q2O Qc9j Qwm Qa9 Q4x.
Import Q2B QIe Qcj8 QaD QAW Qc4w QuN QlC.
  Definition scan_reserved {F}(s:state 64 F)hp tab rows R X(packet p:word 64)len:=Ynj s hp tab rows R X p len \/(p=packet/\len=96).
Lemma YiwV {F} X(origin s:state 64 F)hp rows R out tab:Yd6 X origin s hp rows R out ->YgV s hp tab rows R X ->forall p len,scan_reserved s hp tab rows R X out p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n hp/\forall c k,X c k ->YU c k p len.
Proof.
intros G A p len[P|(-> & ->)];[exact(YTw X origin s hp rows R out tab G A p len P)|].
destruct G as((_&Sep&_) & (Below&_&_&_&Out&_)).
destruct(Below out 96 Out)as(B1&B2&B3);do 3(split;[lia|]).
intros c k I;exact(proj1(proj2(proj2(proj2(Sep c k I))))out 96 Out).
Qed.
Lemma YiwW {F} X(s:state 64 F)hp rows R out tab(sys:state 64 HostMemory.HostMemory)bs tx arr:YgV s hp tab rows R X ->Y2U sys bs tx arr(scan_reserved s hp tab rows R X out) ->Y2U sys bs tx arr(Ynj s hp tab rows R X).
Proof.
intros A(C1&_& (w&q&Live&C3) &C4).
split;[intros c l J;exact(C1 c l(or_introl J))|split;[|split]].
- destruct(YGp _ _ _ _ _(proj2(proj2 A)))as(ks&ns&ord&half&AT).
exists ns,((2*half+1)*32);split.
+right;exact(YYj _ _ _ _ _ _ _ _ _ _ _ AT(or_intror(or_intror(or_introl(conj eq_refl eq_refl))))).
+destruct AT as[(_&_&_&Min&_)|(pos&next&_&_&_&_&Min&_)];lia.
- exists w,q;split;[exact Live|intros b k c l Seg J;exact(C3 b k c l Seg(or_introl J))].
- intros u Q h old Rows Ready r I b k c l Seg J;exact(C4 u Q h old Rows Ready r I b k c l Seg(or_introl J)).
Qed.
Theorem YiwX(last origin z sys:S)bs arr tx packet hp dir registry regions X ws pl msg item h0 previous prior oldOwn oldTx world:Yd6 X origin last hp registry regions packet ->YgV last hp dir registry regions X ->YhF last ws bs pl msg X item ->X(n2w 88)(w2n arr+128-88) ->w2n bs+80<=w2n arr+128 ->88<=w2n bs ->w2n bs+80<=w2n packet ->w2n hp<=w2n h0 ->w2n h0<=w2n tx ->Yh7 z h0 oldOwn bs oldTx arr previous prior ->oldOwn packet 96 -> (forall b k,Ynj last hp dir registry regions X b k ->oldOwn b k) ->Yay sys world item -> (forall a,w2n a+8<=w2n h0 ->a<>(packet+n2w 40)%w ->memory sys a=memory z a) ->Y2U sys bs tx arr(scan_reserved last hp dir registry regions X packet).
Proof.
intros Group0 Accounts Data Prefix Order Low Floor Age Upper Top Packet Inc0 Live Write.
assert(Inc:forall c len,scan_reserved last hp dir registry regions X packet c len ->oldOwn c len)by(intros c len[J|(-> & ->)];[exact(Inc0 c len J)|exact Packet]).
assert(Span:forall c len,scan_reserved last hp dir registry regions X packet c len ->w2n arr+128<=w2n c/\24<=len/\w2n c+len<=w2n tx).
{ intros c len Part.
destruct(YiwV X origin last hp registry regions packet dir Group0 Accounts c len Part)as(A&B&C&Away).
specialize(Away _ _ Prefix);unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia. }
split;[exact Span|split].
- destruct(YGp _ _ _ _ _(proj2(proj2 Accounts)))as(ks&ns&ord&half&AT).
exists ns,((2*half+1)*32);split.
+left;right;exact(YYj _ _ _ _ _ _ _ _ _ _ _ AT(or_intror(or_intror(or_introl(conj eq_refl eq_refl))))).
+destruct AT as[(_&_&_&Min&_)|(pos&next&_&_&_&_&Min&_)];lia.
- split.
+exists world,item;split;[exact Live|].
intros b k c len Seg Part;destruct Data as(_&_&_&_&_&_&Loc&High).
destruct(Loc b k Seg)as[(_&End)|Late].
*left;specialize(Span c len Part);lia.
*exact(proj2(proj2(proj2(YiwV X origin last hp registry regions packet dir Group0 Accounts c len Part)))b k(High b k(conj Seg Late))).
+intros build FromSys ht old Table Fresh r I b k c len Seg Part.
pose proof Top as(_&_&_&_&_&Rows&_&Ready& (Group&_) &_&Gap&Bounds&_&Key&_).
pose proof(proj2(proj2(Bounds packet 96 Packet)))as Limit.
pose proof(w2n_lt h0)as Cap.
assert(Slots:forall i,i<=72 ->Yl sys bs i=Yl z bs i).
{ intros i Bound;unfold Yl;apply Write.
- rewrite Yq by lia;lia.
- intros Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
assert(Kept:forall q,List.In q(previous++prior) ->YaB z h0 q ->Ycf(YV q)z sys).
{ intros q In R p width a Piece0 Cell.
pose proof(proj2(Ydw z h0 q p width R Piece0))as Fit.
pose proof(proj2(Group q In)packet 96 p width Packet Piece0)as Away.
unfold YD in Cell;unfold YU in Away.
apply Write;[lia|]. intros ->;rewrite Yq in Cell by lia;lia. }
pose proof(Yilp z sys bs tx h0 previous Rows Ready Slots(fun r I=>Kept r(in_or_app _ _ _(or_introl I))(Ready r I)))as Seed.
destruct(N.lt_ge_cases(w2n b) (w2n tx))as[Early|Late].
*destruct(Y6T z build bs tx h0 previous Rows Ready(Ych z sys build bs tx Seed FromSys)ht old Table Fresh r I b k Seg Early)as(q&Q&Piece).
destruct(proj2(Group q(in_or_app _ _ _(or_introl Q)))c len b k(Inc c len Part)Piece);[now right|now left].
*right;specialize(Span c len Part);lia.
Qed.
Theorem YiwY(sys:S)bs arr buf item world txNow:Yay sys world item ->Yn sys txNow ->w2n bs+80<=w2n arr+128 ->YhbH sys bs arr buf item ->exists last hp dir origin packet registry regions records zones X,Yit5 sys bs arr item last hp dir origin packet registry regions records zones X/\ Yit7 last sys hp dir packet bs arr buf records zones X/\ Y2U sys bs txNow arr(scan_reserved last hp dir registry regions X packet).
Proof.
intros Live Current FrontNow(initial&last&en&z&finish&ret&pl&rows&n&bo&tx&log&cell&dir&floor&packet&stop&msg&fence&first&hp0&outer&sources&X&ws0&h&Facts).
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
cbv zeta in Facts.
destruct Facts as(M&At&E&Run&Loop&W&Data&R&D&St&Peer&Protected&Rows&FieldsE&Room&Size&Order&Front&Low&Before&Fit&K&L&T&Floor&Pair&Late&Empty&S0&Ptr&IxFinish&StoreLayout&Header&SameFinish&Key&Grow&High&Dom&Byte&Mark).
pose proof Loop as((Runtime&hp&parts&records&zones&old&fresh&index&A&Directory&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& (origin&registry&regions&Group&Accounts&Private) &Named) &IX) &Covered&_).
pose proof(YYZ last en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Loop)as En.
pose proof(proj1(proj1 En))as(hp1&os&fs&ws&_&_&_&_&TF&_&_&_&_&Ts&_).
assert(OB:owns bs 80)by(left;left;left;left;split;reflexivity).
assert(OT:owns tx 72)by(left;left;right;split;reflexivity).
assert(EmptyEn:forall bw,Yl en bs 32=panSem.Word bw ->YeB en bw).
{ change(forall bw,Yl(Yj en)bs 32=panSem.Word bw ->YeB(Yj en)bw);now rewrite E. }
assert(Ac:YgV en hp dir registry regions X)by(change(YgV(Yj en)hp dir registry regions X);now rewrite E).
pose proof(proj1 En)as(Reg&_).
pose proof(Yisv X origin en hp registry regions packet dir bs tx msg fence first owns(Yl0 X origin last en hp registry regions packet E Group)Ac Reg(proj2(proj2(proj2(proj2(Yvh last en bs tx buf arr msg owns X E W))))))as Scan.
assert(Away:forall r,List.In r sources ->Yaw r=32 ->Yau(Ynj en hp dir registry regions X)r).
{ intros r I Width c k p len PrivatePart Part.
change(Ynj(Yj en)hp dir registry regions X c k)in PrivatePart;rewrite E in PrivatePart.
destruct(YTw X origin last hp registry regions packet dir Group Accounts c k PrivatePart)as(_&_&_&Apart).
pose proof(Apart p len(proj2(R r I Width)p len Part));unfold YU in*;tauto. }
destruct(Yhaq initial en z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X(Ynj en hp dir registry regions X)Room M At(proj1 En) (Yvh last en bs tx buf arr msg owns X E W) (YhUe last en bs tx sources E St)(YWN last en bs bo buf _ E Peer)Order Front Low Before Fit OB OT K L T(YqR last en bs _ E Rows)FieldsE(YME last en tx hp0 outer sources D(YER last last en tx E(YQ7 last tx))Ts) (YTC last en hp0 sources X E R)Floor Pair EmptyEn Run Scan Away)as(_& (region&Inc&Keep&_) &_&_&_& (_&Catalog) &Carry&_).
assert(Kept:Ycf(Ynj en hp dir registry regions X)en z).
{ intros b k a Part Word;exact(Keep b k a(Inc b k(or_intror(or_intror Part)))Word). }
assert(Final:Y69 last sys dir).
{ destruct Catalog as(top&ps&rs&zs&os1&fs1&ix&Pt&Cat&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Gap&_).
unfold Yn in Pt;rewrite Ptr in Pt;injection Pt as<-.
assert(Pfinish:Yn finish txNow).
{ change(Yn(Yj sys)txNow)in Current;now rewrite S0 in Current. }
assert(G:w2n h<=w2n txNow)by exact(High txNow Pfinish).
intros area Resident.
apply(YhZu finish sys dir S0 area).
refine(YhZv z finish h txNow dir ps rs zs Cat(YI _ _ _ _ Run(path_mapped _ _ _ _ M At))Dom Byte Pfinish G _ _ area(Carry area(YhZu last en dir E area Resident))).
- rewrite Key;exact(eq_sym(proj1(proj2 Cat))).
- intros p n0 P a0 C;apply Mark.
+pose proof(Yon z h dir ps rs zs Cat p n0 P)as(_&_&U);unfold YD in C;lia.
+specialize(Gap p n0 P);unfold YU in Gap;unfold YD in C;intros ->.
rewrite Yq in C by(pose proof(w2n_lt stop);lia);lia. }
change(Ycf(Ynj(Yj en)hp dir registry regions X)en z)in Kept.
rewrite E in Kept.
destruct(Grow hp A)as(Dir&Bound).
exists last,hp,dir,origin,packet,registry,regions,records,zones,X.
split.
2:{ split.
{ assert(IxOrigin:YOA last sys)by exact(Yyw last finish sys IxFinish(YAG finish sys S0)).
pose proof(Yhb9 last finish sys SameFinish(YhbF finish sys S0))as Same.
exists pl,rows,n,bo,tx,log,cell,floor,stop,msg,fence,first,parts.
refine(conj Loop(conj W(conj Directory(conj Protected(conj Final(conj IxOrigin(conj StoreLayout(conj Header(conj Same(conj Named _)))))))))).
intros bound HBound Cache.
destruct(evaluate_invariants _ _ _ _ Run)as(DomZ&_&ByteZ&_).
pose proof Reg as(_&_&_&_&_&_&_&_&Tx&Fence&_).
refine(Yit4 initial en z sys ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X h bound world item Room M At(proj1 En) (Yvh last en bs tx buf arr msg owns X E W) (YhUe last en bs tx sources E St)(YWN last en bs bo buf _ E Peer)Order Front Low Before Fit OB OT K L T(YqR last en bs _ E Rows)FieldsE(YME last en tx hp0 outer sources D(YER last last en tx E(YQ7 last tx))Ts) (YTC last en hp0 sources X E R)Floor Pair EmptyEn Run(YKS last en bs tx buf arr E Protected) (Yh4f last en msg E Header) (proj1(proj2 En))Size Late FrontNow ltac:(lia)Ptr _ _ _ _ Cache Live _).
- apply High;change(Yn(Yj sys)bound)in HBound;now rewrite S0 in HBound.
- change(memaddrs(Yj sys)=memaddrs en);rewrite S0;change(memaddrs finish=memaddrs en);now rewrite Dom,DomZ.
- change(be(Yj sys)=be en);rewrite S0;change(be finish=be en);now rewrite Byte,ByteZ.
- rewrite(f_equal(@globals 64 HostMemory.HostMemory)E:globals en=globals last);exact(proj1 Same).
- intros a End AwayWord;exact(eq_trans(f_equal(fun x=>memory x a)S0)(Mark a End AwayWord)). }
destruct(Yhc3 initial en z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X(Ynj en hp dir registry regions X)Room M At(proj1 En) (Yvh last en bs tx buf arr msg owns X E W) (YhUe last en bs tx sources E St)(YWN last en bs bo buf _ E Peer)Order Front Low Before Fit OB OT K L T(YqR last en bs _ E Rows)FieldsE(YME last en tx hp0 outer sources D(YER last last en tx E(YQ7 last tx))Ts) (YTC last en hp0 sources X E R)Floor Pair EmptyEn Run Scan Away Size Late)as(top&previous&prior&oldOwn&Top&_&Packet&More&_).
assert(top=h)by(pose proof(proj1 Top)as H;unfold Yn in H,Ptr;rewrite Ptr in H;now injection H);subst top.
pose proof Reg as(_&_&_&_&_&_&_&_&Tx&Fence&_).
refine(YiwX last origin z sys bs arr txNow packet hp dir registry regions X ws0 pl msg item h previous prior oldOwn tx world Group Accounts Data(proj1(proj2(proj2 W)))FrontNow Low ltac:(lia)Bound _ Top Packet _ Live _).
- apply High;change(Yn(Yj sys)txNow)in Current;now rewrite S0 in Current.
- intros b k J;apply More;change(Ynj(Yj en)hp dir registry regions X b k);now rewrite E.
- intros a End AwayWord;exact(eq_trans(f_equal(fun x=>memory x a)S0)(Mark a End AwayWord)). }
exists ws0,pl,msg.
refine(conj Group(conj Accounts(conj Private(conj Data(conj(proj1(proj2(proj2 W)))_))))).
destruct(evaluate_invariants _ _ _ _ Run)as(DomZ&_&ByteZ&_).
split;[change(FLOOKUP(globals(Yj sys))(strlit "bal_accounts")=Some(ValWord dir));now rewrite S0|].
split;[change(Yhb3(Yj sys)bs hp);now rewrite S0|].
split.
- intros top H;apply(N.le_trans _ _ _ Bound);apply High;change(Yn(Yj sys)top)in H;now rewrite S0 in H.
- split;[change(memaddrs(Yj sys)=memaddrs(Yj last));rewrite S0,<-E;change(memaddrs finish=memaddrs en);now rewrite Dom,DomZ|].
split;[change(be(Yj sys)=be(Yj last));rewrite S0,<-E;change(be finish=be en);now rewrite Byte,ByteZ|].
exact(Yisz X origin last en z finish sys hp registry regions packet dir h Group Accounts E Kept S0 Bound Mark).
Qed.
End Q4l.
Module Qcmm.
Import Base.
Import words.
Import panSem.
Import Qat QcC QaT Qae QdB.
Open Scope N_scope.
Import finite_map.
Import Qyq Qb5 QBD Qa9.
Import QcP QtP QfO QQy QVy QH0.
  Lemma YiwZ {F}(s t:state 64 F)bs tx h:account_snapshot s t bs tx ->w2n h<=w2n tx ->account_snapshot s t bs h.
Proof.
intros(S&Mark)L;split;[exact S|].
intros X Old hp r R Name b len Seg Early.
refine(Mark(fun c k=>w2n c<w2n h ->X c k)_ hp r R Name b len Seg ltac:(lia)Early).
intros top q Ready Field c k Piece _ H;exact(Old top q Ready Field c k Piece H).
Qed.
Definition Yiwa(s:state 64 HostMemory.HostMemory)bs arr buf:=forall h ix,Yn s h ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo ix)) ->YaB s h ix ->target_clear s bs h arr ix/\w2n arr+128<=w2n(Yo ix) /\ Yau(fun b len=>b=buf/\len=64)ix.
Lemma Y6A(s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->Yb7 t tx ->Yiwa s bs arr buf ->YrP s t ->(forall h,Yn s h ->w2n h<=w2n tx) ->account_snapshot s t bs tx ->Yjp t bs tx buf arr.
Proof.
intros(_&top&ps&rs&zs&os&fs&index&Top&_&Bl&_&Group&Fresh&_)Fields Archive Origin Limit Snap hp old fresh ix Ptr Block Tr Members Name Ready.
destruct(Origin hp ix Ptr Name Ready)as(h&H&N&R).
destruct(Archive h ix H N R)as((Bounds&_&_&Old) &Low&Gap).
specialize(Limit h H).
refine(conj Low(conj _ Gap)).
intros b k c len J Seg;destruct(Bounds c len Seg)as(B&_&U).
destruct J as[(-> & ->)|[(-> & ->)|(r&I&Part)]].
- pose proof(Ymk t hp ix c len(YaQ t hp ix Ready)Seg).
left;change(w2n(n2w 88:word 64))with 88;lia.
- right;lia.
- destruct(in_app_or _ _ _ I)as[A|A].
+assert(E:old=os).
{ apply(Yz4 t bs _ hp top old os Block Bl).
- intros q K;exact(Members q(in_or_app _ _ _(or_introl K))).
- intros q K;exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl K)))). }
subst old.
exact(Old t(YiwZ s t bs tx h Snap Limit)top os Bl(fun q K=>Fresh q(in_or_app _ _ _(or_introl K))(or_introl K))r A b k c len Part Seg).
+destruct(YhSA _ _ _ _ Tr A)as(spec&J& (_&Field) &_).
pose proof(Fields spec _ J Field).
pose proof(Ymk t hp r b k(Members r I)Part).
right;lia.
Qed.
End Qcmm.
Module QNB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas Qat Qa9 Qau Qae Qc2 QbO QaT Qcx QQ QJ Qab QU QT QQ8.
Open Scope N_scope.
Import alignment.
Import Q3o ProtectedGlobal QaQ.
Import Qab QCf Qgq Qauq QiL Qmu QdO QWe Qkv.
  Definition Yiwb(b:word 64)(n:N):=True.
Definition Yiwc(a:word 64):=a=(n2w 88:word 64).
Definition Yiwd(X:word 64->N->Prop):YAR:=fun _ _ b n=>X b n.
Lemma YUP X r:YvK Yiwb Yiwc(Yiwd X)r ->Yau X r.
Proof.
intros Sep b n c k In Seg;destruct(Sep c k Seg)as(_&_&Zone).
exact(Zone _ BalanceList b n eq_refl In).
Qed.
Definition Yiwe {F}(X:word 64->N->Prop)(m0:word 64->word_lab 64)(s:state 64 F):=forall b n a,X b n ->YD b n a ->memory s a=m0 a.
Definition YtV {F}(X:word 64->N->Prop)m0(s:state 64 F)bs pl rows n bo arr tx log buf:=Yiwe X m0 s/\(forall b k,X b k ->YU b k buf 64) /\ Yrl s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf Yiwb Yiwc(Yiwd X) /\ exists hp,Yn s hp/\(forall b k,X b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n hp) /\ Ymp s hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)Yiwb Yiwc(Yiwd X).
  Theorem Yiwf {F}X m0(s t:state 64 F)p buf bs pl rows n bo arr tx log:YvZ p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->Ya6 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->evaluate(p,s)=(None,t) ->YtV X m0 s bs pl rows n bo arr tx log buf ->YtV X m0 t bs pl rows n bo arr tx log buf.
Proof.
intros Piece M K Low Hi Group Run(Words&Away&Index&hp&H&Fits&Snap).
destruct(YKo s t buf p Piece(proj1 M)K ltac:(pose proof(w2n_lt tx);lia)Run)as(_&Around).
split;[|split;[exact Away|split;[exact(YeC3 s t p buf bs pl rows n bo arr tx log _ _ _ Piece M K Low Hi Group Index Run)|]]].
- intros b k a In Cell;rewrite Around;[exact(Words b k a In Cell)|].
pose proof(Away b k In);unfold YU,YD in*;lia.
- pose proof Group as(front&xs&ys&Ph&_&_&_&TxFit&_).
unfold Yn in Ph;rewrite H in Ph;injection Ph as<-.
assert(Same:forall k,FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intro k;refine(ProtectedGlobal.globals_check_sound k _(Yuj k 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(active_key_region bs pl rows n log bo arr(BuilderKeyBuffer buf)tx buf eq_refl Hi)as(base0&size0&Cover&Bl&Bh).
assert(Region:YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx base0 size0)by(left;exact Cover).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
exists hp;split;[unfold Yn;rewrite Same;exact H|split;[exact Fits|]].
refine(proj1(YeBz s t hp hp bs pl rows n bo arr tx log _ _ _ _ _ _ _ Snap(Y7t hp _ _ _) (N.le_refl _)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)D Byte _ _ _)).
+split;[exact D|intros a Cell;apply Around;unfold YD in Cell;lia].
+split;[exact D|intros a Cell;apply Around;unfold YD in Cell;lia].
+intros old fresh B T Gr q b len a In Seg Cell;apply Around.
pose proof(proj2(proj1 Gr q In)_ _ _ _ Region Seg);unfold YU in*;unfold YD in Cell;lia.
Qed.
End QNB.
Module QYU.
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
Import SourceSemantics.
Import Qas QDG Qat QbV Qa9 Qau Qae Qaa Qc2 QbO Qa0 Qbi Qdq QbE QaT Qbm Qcx QZ QQ QG QJ Qaf Qab QU QT Qag QpZ Qas8 QM4 Qef QaQ Qcw Qan QzS Qnr QWr QatU QatW Qpl QatX Qaum Qaun Qfi Qlc Qkl Qaup Qaue QdO QEf QiL Qmu QTm QcH QeO QED QKI Qrz Qai QaM Qdc ProtectedGlobal QaX Qah Qfq Qcq QeZ Qde Qdn QhI QbY Qaz QfS Qc1 Qc7 QWS QWW QW7 QWX QavK QavM Qkv QavO Qw5 QavP QavQ QauW Qaus Qh9 QhW QcC Qkt Qauq QNB.
Open Scope N_scope.
Local Abbreviation YhH:=(YhT false).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Lemma Yiwg {F}X m0(s t:state 64 F)bs pl rows n bo arr tx log buf:Yj t=Yj s ->YtV X m0 s bs pl rows n bo arr tx log buf ->YtV X m0 t bs pl rows n bo arr tx log buf.
Proof. intros E R;change(YtV X m0(Yj t)bs pl rows n bo arr tx log buf);rewrite E;exact R. Qed.
Lemma Yiwh(X:word 64->N->Prop)r(owns:word 64->N->Prop)k:40<=k ->owns(n2w 88)k ->Yau owns r ->Yau X r ->YvK Yiwb Yiwc(Yiwd X)r.
Proof.
intros Wide Own Away Beside b len Seg;split;[exists b,len;split;[exact Logic.I|lia]|split].
- intros ad ->;pose proof(Away _ _ b len Own Seg);unfold YU in*;lia.
- intros ad kind p m _ In;exact(Beside p m b len In Seg).
Qed.
  Theorem Yiwi {F}X m0(s t:state 64 F)bs pl rows n bo arr tx log buf(in_block:bool)row tab key value ret:let owns:=YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in 88<=w2n bs ->Ya6 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->List.In row(if in_block then block_rows++[YaL]else tx_rows) ->Yl s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall hp old fresh,List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yeq s hp owns(old++fresh) ->forall a,YcI key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\Yo q<>tab/\YV q b len) /\YD b len a) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YtV X m0 s bs pl rows n bo arr tx log buf ->YtV X m0 t bs pl rows n bo arr tx log buf.
Proof.
intros owns Low G Member Slot M T K V Fit Query Run(Words&Away&Index&hp&H&Fits&Snap).
destruct Snap as(os&fs&B&Y&Group&Sep).
destruct(YeA8 s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)in_block row tab key value ret X G Member Slot M T K V Fit)as(top&old&fresh&P&_&_&Bl&Tx&New&Grow&Keep&_).
- intros h xs ys X1 Y1 Gr a Q;destruct(Query h xs ys X1 Y1 Gr a Q)as(b&len&In&C);exists b,len;split;[tauto|exact C].
- intros h Ph b len In;unfold Yn in H,Ph;rewrite H in Ph;injection Ph as<-;exact(Fits b len In).
- intros h xs ys _ X1 Y1 Gr q In.
destruct(Yrs s hp h bs tx _ _ os fs xs ys _ _ B Y Group X1 Y1 Gr)as(<- & <-).
exact(YUP X q(Sep q In)).
- exact Run.
- split;[|split;[exact Away|split]].
+intros b len a In C;rewrite(Keep b len a(or_intror In)C);exact(Words b len a In C).
+exact(YeC6 s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)in_block row tab key value ret buf Yiwb Yiwb Yiwc(Yiwd X)G Member Slot M T K V Fit Query Index(fun _ _ I=>I)Run).
+exists top;split;[exact P|split;[intros b len In;pose proof(Fits b len In);pose proof(Grow hp H);lia|]].
exists old,fresh;split;[exact Bl|split;[exact Tx|split]].
*split;[|exact(proj2 New)];intros q In;destruct(proj1 New q In)as(Rd&Ap);split;[exact Rd|intros b len c k O Sg;exact(Ap b len c k(or_introl O)Sg)].
*intros q In;pose proof(proj2(proj1 New q In))as Ap.
apply(Yiwh X q owns(w2n bs+80-88));[lia|left;unfold YbE;auto 12| |];intros b len c k O Sg;[exact(Ap b len c k(or_introl O)Sg)|exact(Ap b len c k(or_intror O)Sg)].
Qed.
  Theorem Yiwj {F}X m0(s t:state 64 F)bs pl rows n bo arr tx log buf addr ret:let builder:=BuilderKeyBuffer buf in 88<=w2n bs ->mapped s ->Ya6 s bs pl rows n bo arr tx log builder ->Ya s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->Yxz s bs pl rows n bo arr tx log builder addr 20 ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YtV X m0 s bs pl rows n bo arr tx log buf ->YtV X m0 t bs pl rows n bo arr tx log buf.
Proof.
intros builder Low M G Addr Fit Query Run Beside.
pose proof Beside as(_&_&_&hp&Hp&_).
pose proof G as(front&old&fresh&H&Al&End&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
unfold Yn in H;rewrite Hp in H;injection H as<-.
set(row:=YaL).
assert(Member:List.In row(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ old row Block Member)as(pre&item&post&Cut& (Slot&_)).
destruct(Yp7 s t bs(Yo item)ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Ge:Ya6 en bs pl rows n bo arr tx log builder)by(change(Ya6(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yl en bs(record_offset row)=Word(Yo item))by(change(Yl(Yj en)bs(record_offset row)=Word(Yo item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Q:Yxz en bs pl rows n bo arr tx log builder addr 20)by(change(Yxz(Yj en)bs pl rows n bo arr tx log builder addr 20);rewrite Entry;exact Query).
assert(Cover:forall h xs ys,List.Forall2(YaU en bs)(block_rows++[YaL])xs ->List.Forall2(YaU en tx)tx_rows ys ->Yeq en h(YdP(YbE bs pl rows n log bo arr builder tx)tx)(xs++ys) ->forall x,YcI addr(record_key_size row)x ->exists b len, (YdP(YbE bs pl rows n log bo arr builder tx)tx b len \/exists q,List.In q(xs++ys) /\Yo q<>Yo item/\YV q b len) /\YD b len x).
{ intros h xs ys B' T' Gr' x Key.
destruct(Q h xs ys B' T' Gr' x Key)as(q&b&len&InQ&Seg&Cell).
assert(Gr0:Yeq en hp(YdP(YbE bs pl rows n log bo arr builder tx)tx)(old++fresh))by(change(Yeq(Yj en)hp(YdP(YbE bs pl rows n log bo arr builder tx)tx) (old++fresh));rewrite Entry;exact Gr).
assert(B0:List.Forall2(YaU en bs)(block_rows++[YaL])old)by(change(List.Forall2(YaU(Yj en)bs)(block_rows++[YaL])old);rewrite Entry;exact Block).
assert(T0:List.Forall2(YaU en tx)tx_rows fresh)by(change(List.Forall2(YaU(Yj en)tx)tx_rows fresh);rewrite Entry;exact Tx).
destruct(Yrs en hp h bs tx _ _ old fresh xs ys _ _ B0 T0 Gr0 B' T' Gr')as(<- & <-).
exists b,len;split;[right;exists q;split;[apply in_or_app;right;exact InQ|split;[|exact Seg]]|exact Cell].
intros Eq;rewrite Cut,<-app_assoc,map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2(map Yo pre)(map Yo(post++fresh))(Yo item)Unique).
apply in_or_app;right;rewrite<-Eq;apply in_map;apply in_or_app;right;exact InQ.
}
apply(Yiwg X m0 fin t);[exact Exit|].
exact(Yiwi X m0 en fin bs pl rows n bo arr tx log buf true row(Yo item)addr(n2w 1)rv Low Ge Member Se Me T K V Fit Cover Body(Yiwg X m0 s en bs pl rows n bo arr tx log buf Entry Beside)).
Qed.
  Theorem Yiwk X m0 input ctxt s0 k en last lower bs pl rows n bo arr tx log buf nib rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya6 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->w2n YG<=w2n bs -> (forall b len,X b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YtV X m0 en bs pl rows n bo arr tx log buf ->YtV X m0 last bs pl rows n bo arr tx log buf.
Proof.
intros D start At Nib Nlo U P G Floor High Run Time(Words&Away&Index&hp&Hp&Fits&Snap).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof G as(front&_&_&Ph&_&Hi&BsFit&TxFit&_).
unfold Yn in Ph;rewrite Hp in Ph;injection Ph as<-.
assert(Low:88<=w2n bs)by(change(w2n YG)with 2701132496 in Floor;lia).
assert(Old:forall x,w2n nib+64<=w2n x ->w2n YG<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L L' H;apply(YkW en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(Yie after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[|split;[exact Away|split;[exact(YeDN input ctxt s0 k en last lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)nib rv buf _ _ _ D At Nib Nlo U P G Index Floor Run Time)|]]].
- intros b len a In Cell;pose proof(High b len In);pose proof(Fits b len In);unfold YD in Cell.
rewrite Old;[exact(Words b len a In Cell)|lia|lia|lia].
- exists next;split;[exact H|split;[intros b len In;pose proof(Fits b len In);lia|]].
refine(proj1(YeBz en last hp next bs pl rows n bo arr tx log _ _ _ _ _ _ _ Snap(Y7t hp _ _ _) (proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Dom Byte _ _ _)).
+split;[exact Dom|intros a Cell;unfold YD in Cell;apply Old;lia].
+split;[exact Dom|intros a Cell;unfold YD in Cell;apply Old;lia].
+intros old fresh B T Gr q b len a In Seg Cell.
destruct(proj1 Gr q In)as(Ready&Ap);pose proof(Ydw en hp q b len Ready Seg)as Sp.
destruct Ready as(Base&Wd&Wide&Content);pose proof(Yh1 en hp _ _ _ _ Content Base Wide b len Seg)as Sz.
pose proof(Ap(n2w 88)(w2n bs+80-88)b len ltac:(left;unfold YbE;auto 12)Seg)as Aw.
unfold YU in Aw;change(w2n(n2w 88:word 64))with 88 in Aw;unfold YD in Cell;apply Old;lia.
Qed.
  Theorem Yiwl {F}X m0(initial s t:state 64 F)bs pl rows n bo arr tx log buf rv:let region:=BuilderKeyBuffer buf in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial YhH s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->Ya6 s bs pl rows n bo arr tx log region ->evaluate(YhH,s)=(Some(panSem.Return rv),t) ->YtV X m0 s bs pl rows n bo arr tx log buf ->YtV X m0 t bs pl rows n bo arr tx log buf.
Proof.
intros region M Base Root Low Before Hi Align KB Group Run(Words0&Gap&Index&hp&Hp&Fits&Snapshot).
destruct Group as(h&old&fresh&H&A&Max&BL&TL&_&_&B&T&_&Gr&Bounds).
unfold Yn in H;rewrite Hp in H;injection H as<-.
destruct(Index hp old fresh Hp B T Gr)as(r&Global&Width&Order&Ready&Apart&Scratch&SeparatedRanges).
set(pinned:=YPu bs tx(old++fresh)).
set(owns:=fun b len=>pinned b len \/X b len).
assert(Sep:Yau(YuR owns buf)r).
{ intros b k c len[[O|Piece]|O]Seg.
- exact(Apart b k c len O Seg).
- exact(YUP X r SeparatedRanges b k c len Piece Seg).
- exact(Scratch b k c len O Seg). }
assert(Range:forall b k,YuR owns buf b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n hp).
{ intros b k[[[(-> & ->)|[(-> & ->)|(q&In&Seg)]]|Piece]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 Gr q In))as(L&W&Wide&Content);exact(Yh1 s hp _ _ _ _ Content L Wide b k Seg).
- exact(Fits b k Piece).
- unfold sourceBase in Low;lia. }
destruct(YeBx initial s t hp r buf rv owns M Base Root Hp A ltac:(lia)Max Width Ready Sep Range Align ltac:(pose proof(w2n_lt hp);lia)KB Global Run)as(top&arrays&Ptr&Al&Span&New&Away&Origin&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Keep:forall x,active_record_cells bs tx(old++fresh)x ->memory t x=memory s x).
{ intros x[Bcell|[Tcell|(q&b&k&In&Seg&Cell)]].
- apply(Words(n2w 88)(w2n bs+80-88)x);[left;left;auto|unfold YD in*;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia|unfold YD in Bcell;lia].
- apply(Words tx 72 x);[left;right;left;auto|exact Tcell|unfold YD in Tcell;lia].
- apply(Words b k x);[left;right;right;exists q;auto|exact Cell|].
assert(Buf:YdP(YbE bs pl rows n log bo arr region tx)tx buf 64).
{ left;unfold YbE,region;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
pose proof(proj2(proj1 Gr q In)buf 64 b k Buf Seg);unfold YU in*;unfold YD in Cell;lia. }
split;[|split;[exact Gap|split]].
- intros b len a In Cell;rewrite(Words b len a(or_intror In)Cell);[exact(Words0 b len a In Cell)|].
pose proof(Gap b len In);unfold YU,YD in*;lia.
- intros h xs ys Ph B' T' Gr';unfold Yn in Ph;rewrite Ptr in Ph;injection Ph as<-.
destruct(YeBe s t bs tx hp top _ old fresh xs ys ltac:(lia)TL(proj1 Span)B T Gr D Byte Keep B' T' Gr')as(<- & <-).
exists(Yd7 r arrays);split.
{ rewrite(Yao _ _(proj1 fill_preserves_builder_index)(YhH,s)(YN _ _(proj1 M)_ _ Root)(proj2 fill_preserves_builder_index)_ _ Run);exact Global. }
split;[exact Width|split;[exact Order|split;[exact New|split;[|split]]]].
+intros b len c k O Seg;exact(Away b len c k(or_introl(or_introl O))Seg).
+intros b len c k O Seg;exact(Away b len c k(or_intror O)Seg).
+apply(Yiwh X _ pinned(w2n bs+80-88));[unfold sourceBase in Low;lia|left;split;reflexivity| |].
*intros b len c k O Seg;exact(Away b len c k(or_introl(or_introl O))Seg).
*intros b len c k O Seg;exact(Away b len c k(or_introl(or_intror O))Seg).
- exists top;split;[exact Ptr|split;[intros b len In;pose proof(Fits b len In);lia|]].
refine(proj1(YeBz s t hp top bs pl rows n bo arr tx log region _ _ _ _ _ _ Snapshot(Y7t hp _ _ _) (proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)D Byte _ _ _)).
+split;[exact D|intros a C;apply Keep;left;exact C].
+split;[exact D|intros a C;apply Keep;right;left;exact C].
+intros xs ys X1 Y1 All q b len a In Seg Cell.
destruct(Yrs s hp hp bs tx _ _ old fresh xs ys _ _ B T Gr X1 Y1 All)as(<- & <-).
apply Keep;right;right;exists q,b,len;auto.
Qed.
End QYU.
Module QY8.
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
Import SourceSemantics.
Import QDG Qat QbV Qa9 Qau Qae Qc2 QbO Qa0 Qdq QbE QaT Qbm Qcx QZ QQ QG QJ Qaf QY Qab Qac QU Qad QT QN Qag QpZ Qas8 QM4 Qef QatG QaQ QbH Qe3 Qex QhB Qaq Qci Qcw Qce Qan Qfd Qcv Qy0 Qav Qa6 Qasg QatS QbU QGx Qaue Qm5 Qb5 QUC Qas Qav8 QeX QiL QdO QavI Qauw Qav2 Qav7 Q2p Qatr Qats QKI QTm QeO Qcq Qde QiP QhA QcH QaX QkI Qc7 QbX QQJ Qbe QaYg Qio Qac7 Qaz QD1 QuW QrT Qaul QaM Qdc ProtectedGlobal Qfq QeZ Qdn QhI QbY QfS Qfi QQ8 Qav9 QzS QWr QatU QatW Qpl QatX Qaum Qaun Qlc Qkl Qaup QEf QED QWS QWW QW7 QWX QavK QavM Qkv QavO QavP QavQ QcC Qkt Qauq Qgq QNB Qx6 Qaur Qauj Qapu QYU.
Open Scope N_scope.
Local Abbreviation YhH:=(YhT false).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Local Abbreviation getcode:=(Yh guestFn_get_code).
  Theorem Yiwm {F}X m0(s t:state 64 F)bs pl rows n bo arr tx log kb:let buf:=YE bs in w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->(forall b k,X b k ->YU b k buf 52) ->Ya6 s bs pl rows n bo arr tx log(BuilderKeyBuffer kb) ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Yeh s t(w2n buf)52 ->YtV X m0 s bs pl rows n bo arr tx log kb ->YtV X m0 t bs pl rows n bo arr tx log kb.
Proof.
intros buf Lo End Early Apart G Gl Dom Byte W(Words&Away&Index&hp&Hp&Fits&Snap).
pose proof G as(front&_&_&Ph&_&_&_&TxFit&_).
unfold Yn in Ph;rewrite Hp in Ph;injection Ph as<-.
split;[|split;[exact Away|split;[exact(YeC1 s t bs pl rows n bo arr tx log(BuilderKeyBuffer kb)kb _ _ _ Lo End Early G Index Gl Dom Byte W)|]]].
- intros b k a In Cell;rewrite W;[exact(Words b k a In Cell)|].
pose proof(Apart b k In);unfold YU,YD in*;lia.
- exists hp;split;[unfold Yn;rewrite Gl;exact Hp|split;[exact Fits|]].
exact(proj1(YeAM s t hp bs pl rows n bo arr tx log(BuilderKeyBuffer kb)_ _ _ Snap Lo End TxFit Dom Byte W)).
Qed.
  Theorem Yiwn {F}X m0(s t:state 64 F)bs pl rows n bo arr tx log kb:let builder:=BuilderKeyBuffer kb in 88<=w2n bs ->mapped s ->Ya6 s bs pl rows n bo arr tx log builder ->let addr:=YE bs in w2n addr+64<=dimword 64 ->Ya s(strlit "k")addr ->evaluate(Yep 40 "k",s)=(None,t) ->YtV X m0 s bs pl rows n bo arr tx log kb ->YtV X m0 t bs pl rows n bo arr tx log kb.
Proof.
intros builder Low M G addr FitKey Addr Run Beside.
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
{ intros cell(j&J& ->);change(j<52)in J;exists addr,64;split;[apply Qio.active_key_region|].
unfold YD;rewrite(YoW addr 52 j ltac:(lia)J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
apply(Yiwg X m0 fin t);[exact Exit|].
refine(Yiwi X m0 en fin bs pl rows n bo arr tx log kb false row(Yo item)addr(n2w 1)rv Low Ge Member Se Me T K V ltac:(change(w2n addr+52<=dimword 64);lia)_ Body(Yiwg X m0 s en bs pl rows n bo arr tx log kb Entry Beside)).
intros h xs ys B Y Group a Q;destruct(Covered a Q)as(b&len&R&C);exists b,len;auto.
Qed.
Theorem Yiwo {F}X m0(s t:state 64 F)hp tab segments records zones bs pl rows n bo arr tx log kb rv:let buf:=YE bs in let builder:=BuilderKeyBuffer kb in 88<=w2n bs ->mapped s ->YcW s hp tab segments records zones ->Ya6 s bs pl rows n bo arr tx log builder ->Ymp s hp bs pl rows n bo arr tx log builder segments records zones ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->Yyy segments buf 52 ->YeAC records zones buf 52 ->(forall b k,X b k ->YU b k buf 52) ->evaluate(getcode,s)=(Some(panSem.Return rv),t) ->YtV X m0 s bs pl rows n bo arr tx log kb ->YtV X m0 t bs pl rows n bo arr tx log kb.
Proof.
intros buf builder Low M Dir G Snapshot Sk Lo End Early Covered Away Apart Run Beside.
pose proof Dir as(P&_);pose proof G as(h&old&fresh&H&Al&High&BsFit&TxFit&Rest);unfold Yn in H;rewrite P in H;injection H as<-.
destruct(YeBn s t hp tab segments records zones buf rv(fun x stop more=>Ya6 x bs pl rows n bo arr tx log builder/\YtV X m0 x bs pl rows n bo arr tx log kb)M Dir Sk ltac:(pose proof(w2n_lt tx);lia)Covered Away(conj G Beside))as(_&_&_&_&_&_&Out).
- intros x y stop more Grow Data Dom Byte(Gr&Be).
assert(Keep:Yeh x y(w2n buf)52)by(intros a _;rewrite(f_equal fst Data:memory y=memory x);reflexivity).
assert(Gl:globals y=globals x)by(exact(f_equal snd Data)).
split;[exact(Y9m x y bs pl rows n bo arr tx log builder Gr Lo End Gl Dom Byte Keep)|].
exact(Yiwm X m0 x y bs pl rows n bo arr tx log kb Lo End Early Apart Gr Gl Dom Byte Keep Be).
- intros u mid At Key D Gl Dom Byte W Mark.
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof(Y9m s u bs pl rows n bo arr tx log builder G Lo End Gl Dom Byte W)as Gu.
assert(Fit:w2n buf+64<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(YeAM s u hp bs pl rows n bo arr tx log builder segments records zones Snapshot Lo End TxFit Dom Byte W)as(TablesU&Retained).
destruct(YeBq u mid hp tab segments records zones bs pl rows n bo arr tx log builder Me D Gu TablesU Fit Key Mark)as(top&more&Grow&Progress&Final&Tables&Retains).
exists top,more;split;[exact Grow|split;[exact Progress|split;[exact Final|split]]].
+exact(proj1(Yd6Z u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)).
+refine(Yiwn X m0 u mid bs pl rows n bo arr tx log kb Low Me Gu Fit Key Mark _).
exact(Yiwm X m0 s u bs pl rows n bo arr tx log kb Lo End Early Apart G Gl Dom Byte W Beside).
- exact Run.
- exact Out.
Qed.
  Theorem Yiwp {F}X m0(start en b u z:state 64 F)bs pl rows n bo arr tx log buf cell pins hp directory segments records zones f(vs:list(panSem.v 64))cmd ls rt rv:let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaY en ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->Y57 pins ->List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YaY en Ybb b ->reached Ybb b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Ya6 u bs pl rows n bo arr tx log builder ->Yrl u bs pl rows n bo arr tx log builder buf segments records zones ->Yvp u tx pins ->YcW u hp directory segments records zones ->Ymp u hp bs pl rows n bo arr tx log builder segments records zones ->YcP segments records zones bs 80 ->YcP segments records zones tx 72 ->YcP segments records zones cell 8 -> (forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\Yxz u bs pl rows n bo arr tx log builder key 20) -> (forall b len,X b len ->YcP segments records zones b len) ->YtV X m0 u bs pl rows n bo arr tx log buf ->YtV X m0 z bs pl rows n bo arr tx log buf.
Proof.
intros builder M Base Root Floor Before Off Names Look Bsite At Run Group Index Pin Dir Snapshot BlockOwned TxOwned CellOwned Operand Guard(Words0&Gap&IndexX&front0&Hp0&Fits&SnapX).
pose proof(reached_trans _ _ _ _ _ _ Root Bsite)as ToB;pose proof(path_mapped _ _ _ _ M ToB)as Mb;pose proof(YN _ _(proj1 Mb)_ _ At)as C.
assert(Vec:List.In f Ye5m)by(change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"add_storage_write";"bal_remove_change";"remove_storage_write"]));cbn[map List.In]in*;tauto).
assert(Full:List.In f QGx.YLL)by(cbn[QGx.YLL map List.In]in*;tauto).
pose proof(Ye7b f vs cmd ls rt Full Vec Look)as Vbody.
assert(Safe:check_marks[]cmd=true/\Yg8 cmd=true/\excludes_site Ynb Yno cmd=true/\ keeps_key(strlit "bs")YdE cmd=true/\keeps_key(strlit "ts")YBV cmd=true).
{ destruct Vec as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];first[lookup_merge_table_body Look(Yh guestFn_add_balance_change) |lookup_merge_table_body Look(Yh guestFn_add_nonce_change) |lookup_merge_table_body Look(Yh guestFn_add_code_change) |lookup_merge_table_body Look(Yh guestFn_add_storage_write) |lookup_merge_table_body Look(Yh guestFn_bal_remove_change) |lookup_merge_table_body Look(Yh guestFn_remove_storage_write)];repeat split;reflexivity. }
destruct Safe as(Marks&Pure&NoInit&Block&Tx).
pose proof Group as(front&old&fresh&H&A&Hi&BL&TL&_&_&B&T&_&Gr&_).
unfold Yn in H;rewrite(proj1 Dir)in H;injection H as<-;pose proof(proj1 Dir)as H.
destruct(Yie cmd u z(w2n hp)rv C Marks Pure NoInit(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))Run)as(stop&Ptr&Grow).
assert(Range:YgZ u).
{ exists hp;split;[exact H|unfold Yt2;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi A)]]. }
destruct(YxZ QG.entry_call start 0(proj1 M)Base(Yxd start M Base)(cmd,u) (reached_trans _ _ _ _ _ _ ToB At)Pure _ _ Run Logic.I(N.le_0_l _)Range)as(h&P&_&_&Align).
rewrite Ptr in P;injection P as<-;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(Index hp old fresh H B T Gr)as(r&Name&Width&Order&Ready&Apart&Scratch&SeparatedRanges).
destruct(IndexX hp old fresh H B T Gr)as(r' &Name' &_&_&Ready' &Apart' &Scratch' &SepX).
assert(Er:r=r').
{ apply(Ydw8 u hp hp);[exact(YaQ u hp r Ready)|exact(YaQ u hp r' Ready')|].
rewrite Name in Name';injection Name' as E;exact E. }
subst r'.
unfold Yn in Hp0;rewrite H in Hp0;injection Hp0 as<-.
set(held:=fun a=>active_record_cells bs tx(old++fresh)a \/YE8 r a \/exists b len,X b len/\YD b len a).
set(frame:=Ye84 held(memory u)).
pose proof Snapshot as(os&fs&O&Fs&Both&SepC).
destruct(Yrs u hp hp bs tx _ _ os fs old fresh _ _ O Fs Both B T Gr)as(-> & ->).
assert(SafeWord:owned_below frame hp).
{ intros a[Inside|[(q&len&Seg&Cell)|(q&len&In&Cell)]].
- destruct Inside as[[_ Bound]|[[_ Bound]|(peer&base&len&R&Seg&_&Bound)]];try lia.
pose proof(Ydw u hp peer base len(proj1(proj1 Gr peer R))Seg);lia.
- pose proof(Ydw u hp r q len Ready Seg);unfold YD in Cell;lia.
- pose proof(Fits q len In);unfold YD in Cell;lia. }
assert(Keep:forall a,cells frame a ->memory z a=memory u a).
{ assert(Key:exists key,Ya u(strlit "addr")key).
{ destruct Vbody as[<-|[<-|[<-|[<-|[]]]]].
- destruct(YeD4 en u(YN _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key&_&K&_&_);eauto.
- destruct(YeD5 en u(YN _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key&_&_&K&_&_);eauto.
- destruct(YeD6 en u(YN _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key&_&K&_&_);eauto.
- destruct(YeD7 en u(YN _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key&_&K&_);eauto. }
destruct Key as(key&K);destruct(Operand key K)as(Fit&Words).
assert(Bound:96<=w2n hp<=w2n Yy)by(change(w2n YG)with 2701132496 in Floor;lia).
assert(Geometry:forall a,cells frame a ->exists b len,YcP segments records zones b len/\YD b len a).
{ intros a[[Bcell|[Tcell|(q&b' &len&R&Seg&Cw)]]|[(b' &len&Seg&Cw)|(b' &len&In&Cw)]].
- exists bs,80;auto.
- exists tx,72;auto.
- exists b',len;exact(conj(SepC q R b' len Seg)Cw).
- exists b',len;exact(conj(SeparatedRanges b' len Seg)Cw).
- exists b',len;exact(conj(Guard b' len In)Cw). }
assert(EntryDir:Ye8z u frame).
{ refine(YeCr u hp directory key segments(YNG records zones)frame bs pl rows n bo arr tx log builder old fresh(Ye94 u hp directory segments records zones Dir)A Bound K Fit Words B T Gr _ _ _).
- intros peer b' len In Sg;assert(R:List.In peer(old++fresh))by(apply in_or_app;right;exact In);exact(proj1(SepC peer R b' len Sg)).
- intros a Ac;destruct(Geometry a Ac)as(b' &len&Pr&C0);exact(proj1(YeAP segments records zones b' len a Pr C0)).
- intros a Ac;destruct(Geometry a Ac)as(b' &len&Pr&C0);exact(proj2(YeAP segments records zones b' len a Pr C0)). }
assert(Setup:forall x,reached cmd u(Yh guestFn_bal_ensure_account)x ->Ye8z x frame)by(intros x Here;exact(YeCT cmd u x _ frame Vbody C EntryDir Here(or_introl eq_refl))).
assert(Removal:forall x,reached cmd u(YeCM false)x ->Ye8x x frame)by(intros x Here;apply Ye90;exact(YeCT cmd u x _ frame Vbody C EntryDir Here(or_intror eq_refl))).
refine(YeCb start b u z frame f vs cmd ls rt rv hp M Base ToB Names Look At H Hi Setup _ Run).
intros x Here;exact(YeCn cmd start en u x frame Vbody(proj1 M)Root(reached_trans _ _ _ _ _ _ Bsite At)Removal Here). }
split;[|split;[exact Gap|split]].
- intros q len a In Cell;rewrite Keep;[exact(Words0 q len a In Cell)|right;right;exists q,len;auto].
- intros h xs ys Ph B' T' Gr';unfold Yn in Ph;rewrite Ptr in Ph;injection Ph as<-.
destruct(YeBe u z bs tx hp stop _ old fresh xs ys ltac:(lia)TL(proj1 Grow)B T Gr Dom Byte(fun a Ow=>Keep a(or_introl Ow))B' T' Gr')as(<- & <-).
exists r;split.
+assert(KeyI:keeps_key(Yag false)YeCq cmd=true).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Look(Yh guestFn_add_balance_change)|lookup_merge_table_body Look(Yh guestFn_add_nonce_change)|lookup_merge_table_body Look(Yh guestFn_add_code_change)|lookup_merge_table_body Look(Yh guestFn_bal_remove_change)];reflexivity. }
rewrite(Yao _ _ vector_index_closed(cmd,u)C KeyI _ _ Run);exact Name.
+split;[exact Width|split;[exact Order|split;[|split;[exact Apart|split;[exact Scratch|exact SepX]]]]].
destruct Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Ygu u z hp stop _ _ _(table_lanes r)_ Content(proj1 Grow)W eq_refl Dom Byte _).
intros base len a Seg Cell;apply Keep;right;left;exists base,len;auto.
- exists stop;split;[exact Ptr|split;[intros q len In;pose proof(Fits q len In);lia|]].
refine(proj1(YeBz u z hp stop bs pl rows n bo arr tx log builder _ _ _ _ _ _ SnapX(Y7t hp _ _ _) (proj1 Grow)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Dom Byte _ _ _)).
+split;[exact Dom|intros a Own;apply Keep;left;left;exact Own].
+split;[exact Dom|intros a Own;apply Keep;left;right;left;exact Own].
+intros xs ys X1 Y1 All peer base len a Inside Seg Own.
destruct(Yrs u hp hp bs tx _ _ old fresh xs ys _ _ B T Gr X1 Y1 All)as(<- & <-).
apply Keep;left;right;right;exists peer,base,len;auto.
Qed.
End QY8.
Module QZq.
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
Import words alignment.
Import Parameters.
Import SourceSemantics.
Import Qat Qa9 Qau Qae Qc2 QbO Qa0 Qbi Qdq QbE QaT Qbm Qzz Qcx QZ QQ QG QJ Qaf Qab QU QT Qag QpZ QGd QUI QV6 QVv Qe2 QdO Qas Qb5 Qawo QEf Qas8 QM4 Qef QatR QaQ QWr QatU Qpl QatX Qfi Qlc Qkl Qaup Qaue QTm QeO QED QKI QaM Qdc ProtectedGlobal Qhy QaX Qfq Qcq QeZ Qde Qdn QhI QbY Qaz QfS Qc7 QWS QW7 QWX QavL QavM QavN Qkv QavO QavP QavQ QWe QcC Qkt QNB QJq QYT QDG QYU.
Open Scope N_scope.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation Yid:=(Yh guestFn_merge_tx_into_block).
  Theorem Yiwq {F}X m0(initial s t:state 64 F)bs pl rows n bo arr tx log buf br tr dst src ret:let builder:=BuilderKeyBuffer buf in let owns:=YdP(YbE bs pl rows n log bo arr builder tx)tx in 88<=w2n bs ->mapped initial ->reached QG.entry_call initial union_body s ->Ya6 s bs pl rows n bo arr tx log builder ->List.In br(block_rows++[YaL]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->Yl s bs(record_offset br)=Word dst ->Yl s tx(record_offset tr)=Word src ->Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->evaluate(union_body,s)=(Some(panSem.Return ret),t) ->YtV X m0 s bs pl rows n bo arr tx log buf ->YtV X m0 t bs pl rows n bo arr tx log buf.
Proof.
intros builder owns Low88 M At(h&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique0&Group&Bounds)Bin Tin Sizes D S Dst Src Run(Words0&Gap&IX&hp&H' &Fits& (bx&by_&BR&TR&GR&SX)).
unfold Yn in H,H';rewrite H' in H;injection H as<-.
destruct(Yrs s hp hp bs tx _ _ old fresh bx by_ owns owns Block Tx Group BR TR GR)as(<- & <-).
destruct(IX hp old fresh H' Block Tx Group)as(index&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog).
set(extended:=fun b len=>owns b len \/(YV index b len \/X b len)).
assert(WithIndex:Yeq s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Ready&Apart).
split;[exact Ready|intros b len p bytes[O|[IndexPart|InX]]Part].
- exact(Apart b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))IndexPart)as Away.
unfold YU in Away|-*;tauto.
- exact(YUP X r(SX r I)b len p bytes InX Part). }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|[Part|InX]];[exact(Bounds b len O)| |exact(Fits b len InX)].
destruct IndexReady as(L&W&Wide&Live);exact(Yh1 _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybv s bs _ _ br Block Bin)as(pre&item&post&OldEq& ((_&Dptr) &Dsize&_)).
destruct(Ybv s tx _ _ tr Tx Tin)as(before&other&after&FreshEq& ((_&Sptr) &Ssize&_)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Peer:List.In other(pre++(post++fresh)))by(apply in_or_app;right;apply in_or_app;right;rewrite FreshEq;apply in_elt).
pose proof Unique0 as Unique;rewrite ListEq in WithIndex,Unique.
destruct(YeGG initial s hp extended pre item(post++fresh)other M At ltac:(congruence)ltac:(congruence)Peer ltac:(congruence)Unique ExtBounds t ret H' Al Limit WithIndex Run)as(stop&arrays&Ptr&Align&Span&WideGroup&_&Keep).
assert(W:forall b len a,owns b len ->YD b len a ->memory t a=memory s a).
{ intros b len a R W;exact(Keep b len a(or_introl(or_introl R))W). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(YN _ _(proj1 M)_ _ At)as Code.
pose proof(YeGJ s t ret Code Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(cbn;tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(cbn;tauto);exact Ts).
assert(Bframe:Ypp s t bs 80).
{ split;[exact Dom|intros c K;apply(W bs 80 c);[left;left;auto|exact K]]. }
assert(Tframe:Ypp s t tx 72).
{ split;[exact Dom|intros c K;apply(W tx 72 c);[right;auto|exact K]]. }
pose proof(Ycyd pre item(post++fresh)arrays)as Same;rewrite<-ListEq in Same.
destruct(Ycye old fresh _ Same)as(old' &fresh' &NewList&OldSame&TxSame).
assert(B':List.Forall2(YaU t bs)(block_rows++[YaL])old').
{ refine(Ycyf t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(YjB _ _ block_rows_checked _ Old)|reflexivity]. }
assert(T':List.Forall2(YaU t tx)tx_rows fresh').
{ refine(Ycyf t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate). }
rewrite NewList in WideGroup.
assert(Group':Yeq t stop owns(old'++fresh')).
{ split;[|exact(proj2 WideGroup)].
intros r I;destruct(proj1 WideGroup r I)as(Ready&Away).
exact(conj Ready(fun b len p bytes O R=>Away b len p bytes(or_introl O)R)). }
assert(ND:List.NoDup(map Yo(old'++fresh'))).
{ rewrite<-NewList,map_app;rewrite map_app in Unique;exact Unique. }
assert(Active:Ya6 t bs pl rows n bo arr tx log builder).
{ exists stop,old',fresh';split;[exact Ptr|split;[exact Align|split;[lia|split;[exact BsFit|split;[lia|split;[exact Bt|split;[exact Tt|]]]]]]].
split;[exact B'|split;[exact T'|split;[exact ND|split;[exact Group'|]]]].
intros b len R;specialize(Bounds b len R);lia. }
assert(IndexReady':YaB t stop index).
{ destruct IndexReady as(Lo&Width&Wide&Live);split;[exact Lo|split;[exact Width|split;[exact Wide|]]].
refine(Ygu s t hp stop _ _ _(table_lanes index)_ Live(proj1 Span)Width eq_refl Dom Byte _).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror(or_introl Seg)))Cell). }
assert(IndexName':FLOOKUP(globals t)(Yag false)=Some(ValWord(Yo index))).
{ rewrite(Yao _ _(proj1 union_preserves_builder_index)(union_body,s)Code(proj2 union_preserves_builder_index)_ _ Run).
exact IndexName. }
split;[|split;[exact Gap|split]].
- intros b len a In Cell;rewrite(Keep b len a(or_introl(or_intror(or_intror In)))Cell);exact(Words0 b len a In Cell).
- intros top xs ys Ht Bx Tx' Gx;unfold Yn in Ht,Ptr;rewrite Ptr in Ht;injection Ht as<-.
destruct(Yrs t stop stop bs tx _ _ old' fresh' xs ys owns owns B' T' Group' Bx Tx' Gx)as(<- & <-).
exists index;split;[exact IndexName'|split;[exact IndexWidth|split;[exact IndexOrder|split;[exact IndexReady'|split;[|split;[exact IndexBuf|exact IndexCatalog]]]]]].
intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
+exact(IndexApart b len p bytes(or_introl Prefix)Part).
+exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
+pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror(or_introl Part))R)as A.
unfold YU in*;tauto.
- exists stop;split;[exact Ptr|split;[intros b len In;pose proof(Fits b len In);lia|]].
exists old',fresh';split;[exact B'|split;[exact T'|split;[exact Group'|]]].
intros r I;pose proof(proj2(proj1 WideGroup r I))as Away.
apply(Yiwh X r owns(w2n bs+80-88));[lia|left;unfold YbE;auto 12| |];intros b len p bytes O R; [exact(Away b len p bytes(or_introl O)R)|exact(Away b len p bytes(or_intror(or_intror O))R)].
Qed.
Theorem Yiwr {F}X m0(initial s t:state 64 F)bs pl rows n bo arr tx log buf off:let builder:=BuilderKeyBuffer buf in 88<=w2n bs ->mapped initial ->reached QG.entry_call initial(YNB off)s ->List.In off[24;8;40;16;48] ->Ya6 s bs pl rows n bo arr tx log builder ->evaluate(YNB off,s)=(None,t) ->YtV X m0 s bs pl rows n bo arr tx log buf ->YtV X m0 t bs pl rows n bo arr tx log buf.
Proof.
intros builder Low M At In G Run Beside.
pose proof G as(hp&old&fresh&Ptr&A&Max&BFit&TFit&B&T&Block&Tx&ND&Rest).
destruct(YeGX off In)as(br&tr&Br&Tr&Bo&To&Width).
assert(Brow:List.In br(block_rows++[YaL]))by(apply in_or_app;auto).
destruct(Ybv s bs _ _ br Block Brow)as(pre&target&post&_& (DS&_)).
destruct(Ybv s tx _ _ tr Tx Tr)as(pre1&source&post1&_& (SS&_)).
rewrite Bo in DS;rewrite To in SS.
destruct(YcQW s t off bs tx(Yo source)(Yo target)(YN _ _(proj1 M)_ _ At)B T DS SS Run)as(en&end_&val&Edge&Dst&Src&Entry&Body&Exit).
assert(Ge:Ya6 en bs pl rows n bo arr tx log builder)by(change(Ya6(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(De:Yl en bs(record_offset br)=Word(Yo target))by(change(Yl(Yj en)bs(record_offset br)=Word(Yo target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:Yl en tx(record_offset tr)=Word(Yo source))by(change(Yl(Yj en)tx(record_offset tr)=Word(Yo source));rewrite Entry,To;exact(proj2 SS)).
apply(Yiwg X m0 end_ t);[exact Exit|].
exact(Yiwq X m0 initial en end_ bs pl rows n bo arr tx log buf br tr _ _ val Low M(reached_child _ _ _ _ _ _ At Edge)Ge Brow Tr Width De Se Dst Src Body(Yiwg X m0 s en bs pl rows n bo arr tx log buf Entry Beside)).
Qed.
End QZq.
Module QZS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import SourceSemantics.
Import alignment.
Import Parameters.
Import Qat Qa9 QaT Qcx QZ QQ QG QJ Qaf QY Qab Qac QU QT QN Qag QED QKI QM4 QWS QUC QWW Qc7 Qai Qan Qc1 Qah QaU Qaw QW7 Qev QYk QU5 QUP QVj QkH Qjp Qef QbU Qcv Qki QeN QavM QTG Qas QdO QeX QeH QGx QYj QBZ Qwv QXB QKV QUI QV6 QavK QatR QaQ Qasg Qlc Qkl QaM Qdc ProtectedGlobal QaX QhI QbY QfS Qkv Qkt Qgq QNB QYr Qe2 QYT QavP QavQ QYU QY8 QZq.
Open Scope N_scope.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Local Abbreviation Yid:=(Yh guestFn_merge_tx_into_block).
  Theorem Yiws(X:word 64->N->Prop)m0 input ctxt s0 k entry s t bs pl rows n bo arr tx log buf addr nib lower rv:let builder:=BuilderKeyBuffer buf in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start index_body entry ->reached index_body entry block_lookup_tail s ->FLOOKUP(globals entry)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs -> (forall b len,X b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->Ya6 s bs pl rows n bo arr tx log builder ->Ya s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->Yxz s bs pl rows n bo arr tx log builder addr 20 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(block_lookup_tail,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YtV X m0 s bs pl rows n bo arr tx log buf ->YtV X m0 t bs pl rows n bo arr tx log buf.
Proof.
intros builder D start Root At Nib Nlo Floor High G Addr Fit Query U P Run Cut Be.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ Root)as Ce;pose proof(YN _ _ Ce _ _ At)as Cs.
assert(Low:88<=w2n bs)by(change(w2n YG)with 2701132496 in Floor;lia).
destruct(YqK block_lookup_tail s s t addr rv(reached_root _ _)Cs Addr Run)as[Fr|(en&fin&before&last&val&Visit&Eq&Arg&Mark&Back&_&Reach&Read&Exit)];[exact(Yiwg X m0 s t bs pl rows n bo arr tx log buf Fr Be)|].
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Visit)))as Me.
assert(Ge:Ya6 en bs pl rows n bo arr tx log builder)by(change(Ya6(Yj en)bs pl rows n bo arr tx log builder);rewrite Eq;exact G).
assert(Q:Yxz en bs pl rows n bo arr tx log builder addr 20)by(change(Yxz(Yj en)bs pl rows n bo arr tx log builder addr 20);rewrite Eq;exact Query).
destruct(YeAm en fin bs pl rows n bo arr tx log builder addr(n2w 88)[]val Me Ge ltac:(change(w2n(n2w 88:word 64))with 88;lia)ltac:(change(w2n(n2w 88:word 64))with 88;change(w2n YG)with 2701132496 in Floor;lia)ltac:(intros off tab[])ltac:(intros off tab[])Arg Fit Q Mark)as(New&_).
pose proof(Yiwj X m0 en fin bs pl rows n bo arr tx log buf addr val Low Me Ge Arg Fit Q Mark(Yiwg X m0 s en bs pl rows n bo arr tx log buf Eq Be))as Bf.
assert(Gb:Ya6 before bs pl rows n bo arr tx log builder)by(change(Ya6(Yj before)bs pl rows n bo arr tx log builder);rewrite Back;exact New).
pose proof(reached_trans _ _ _ _ _ _ At Reach)as A;pose proof(reached_trans _ _ _ _ _ _ Root A)as Full.
destruct index_witness_checked as(_&_&_&Closed&Key).
assert(Nb:FLOOKUP(globals before)YaF=Some(ValWord nib))by(rewrite(proj2(Yaf _ _ Closed _ _ _ _ Ce Key A));exact Nib).
assert(Time:lower<=clock last)by(pose proof(YaP _ _ _ _ Reach)as T;rewrite Run,Read in T;cbn[snd]in T;lia).
apply(Yiwg X m0 last t bs pl rows n bo arr tx log buf Exit).
exact(Yiwk X m0 input ctxt s0 k before last lower bs pl rows n bo arr tx log buf nib rv D Full Nb Nlo U P Gb Floor High Read Time(Yiwg X m0 fin before bs pl rows n bo arr tx log buf Back Bf)).
Qed.
Theorem Yiwt(X:word 64->N->Prop)m0 input ctxt s0 k body en fin w pl rows n bo arr idx buf(cell:word 64)pins(nib:word 64)lower b x u z val hp directory segments records zones floor: (forall b len,X b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->YtV X m0 u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_withdrawals)body ->reached(Yh guestFn_process_withdrawals)body YaY en ->withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(YaY,en)=(None,fin) ->lower<=clock fin ->reached YaY en Ybb b ->reached Ybb b YbX x ->reached YbX x index_body u -> (forall aw,Ya x(strlit "aw")aw ->Yl x(w_ts w)16=Word aw) ->evaluate(index_body,u)=(Some(panSem.Return val),z) ->Ya6 u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->Yvp u(w_ts w)pins ->Yrl u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf segments records zones ->YcW u hp directory segments records zones ->Ymp u hp(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)segments records zones ->YcP segments records zones buf 64 ->YxE directory records zones floor ->w2n nib+64<=floor ->w2n YG<=floor ->YtV X m0 z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf.
Proof.
intros High Be D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run G Pin Index Dir Snap Owned HeapFloor NibFloor SpongeFloor.
pose proof(reached_trans _ _ _ _ _ _ It Visit)as Site.
pose proof(reached_trans _ _ _ _ _ _ B Site)as Hit;pose proof(reached_trans _ _ _ _ _ _ At Hit)as Full.
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ Cs _ _ Root)as Ce;pose proof(YN _ _ Ce _ _ At)as Cm.
assert(Key:FLOOKUP(globals u)Ybm=Some(ValWord buf)).
{ rewrite(YeB7 body u _ Ce Full),<-(YeB7 body en _ Ce At);exact KB. }
assert(Ni:FLOOKUP(globals u)YaF=Some(ValWord nib)).
{ rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)_ _ _ _ Cm(eq_refl:keeps_key YaF YsS YaY=true)Hit));exact Nib. }
destruct(Y2G en bo arr idx w W(YIt input ctxt s0 k body _ en D Root At))as(Id&First&Last).
destruct W as(frontier&aa&dd&ee&_&_&_&_&_&_&_&_&_&KeyEnd&LogEnd&OutEnd&_).
rewrite<-Id in First.
assert(M0:mapped start)by(split;[exact Cs|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Root Full)as AtU.
assert(CutU:lower<=clock z).
{ pose proof(YaP _ _ _ _ Hit)as T;rewrite Merge,Run in T;cbn[snd]in T;lia. }
assert(LowBs:w2n YG<=w2n(w_bs w))by lia.
assert(Low88:88<=w2n(w_bs w))by(change(w2n YG)with 2701132496 in LowBs;lia).
refine(proj1(YeDP input ctxt s0 k u z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf nib cell pins lower val hp directory segments records zones floor(fun x=>YtV X m0 x(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf)D(reached_trans _ _ _ _ _ _ Root Full)Key Ni NL Floor Before ltac:(lia)Align Hi(Ye4t pins Off)G Pin Index Dir Snap Owned HeapFloor NibFloor SpongeFloor _ U P Run _ Be _ _ _)).
- intros pre HH;pose proof G as(h&xs&ys&_&_&_&_&Fit&_).
assert(M:mapped start)by(split;[exact Cs|exact(YQ guestAst _ s0 D)]).
exact(YeBc start x u pre(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf M(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ B It)))Visit Aw Key eq_refl Hi ltac:(pose proof(w2n_lt h);lia)HH).
- exact CutU.
- intros p x1 y1 Piece Mx Kb Gx Do Ix.
exact(Yiwf X m0 x1 y1 p buf(w_bs w)pl rows n bo arr(w_ts w)(w_log w)Piece Mx Kb ltac:(lia)Hi Gx Do Ix).
- intros x1 y1 addr rv AtX Gx Addr Fit Q Do Ix.
refine(Yiws X m0 input ctxt s0 k u x1 y1(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf addr nib lower rv D AtU AtX Ni ltac:(lia)LowBs High Gx Addr Fit Q U P Do _ Ix).
pose proof(YaP _ _ _ _ AtX)as T;rewrite Run,Do in T;cbn[snd]in T;lia.
- intros x1 y1 rv AtX Kb Gx _ Do Ix.
refine(Yiwl X m0 start x1 y1(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf rv M0(Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ AtU AtX)_ ltac:(lia)Hi Align Kb Gx Do Ix).
change(w2n YG)with 2701132496 in LowBs;unfold sourceBase;lia.
Qed.
End QZS.
Module QO2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qaax QhX QED QT QU QQ Qae QdY Qat Qau QaQ QaT.
Open Scope N_scope.
Import QasA QaZg QiN QcM QaE.
  Definition Yiwu w bo arr(X:word 64->N->Prop)b n:=Y0Y w bo arr b n \/X b n.
Definition Y3u {F}(X:word 64->N->Prop)(m0:word 64->word_lab 64)(s:state 64 F)w bo arr:= (forall b n,X b n ->YU(w_log w)YP b n) /\ (forall b n cell,X b n ->YD b n cell ->memory s cell=m0 cell) /\ exists hp a d e,Yn s hp/\(forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) /\ Yeq s hp(Yiwu w bo arr X)(Ycya w a d e).
Theorem Yiwv {F} X m0(s t:state 64 F)bo arr idx w dest key val ret:mapped s ->withdrawal_tables s bo arr idx w ->Y3u X m0 s w bo arr -> (dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Y3u X m0 t w bo arr.
Proof.
intros M State(Away&Same&hp&a&d&e&H&Fit&Group)Select L Bound T K V Run.
pose proof(Yd3B s bo arr idx w hp State H)as Size.
destruct(Ye4h s t bo arr idx w dest key val ret hp a d e(Yiwu w bo arr X)M State H Group ltac:(intros;left;assumption)ltac:(intros b n[Old|New];[exact(Size _ _ Old)|exact(Fit _ _ New)])Select L Bound T K V Run)as(next&a' &d' &e' &N&Al&Span&G&Fm).
split;[exact Away|split].
- intros b n cell R C;rewrite(Fm b n cell(or_intror R)C);exact(Same b n cell R C).
- exists next,a',d',e';split;[exact N|split;[|exact G]].
intros b n R;destruct(Fit b n R)as(Lo&Len&Top);split;[exact Lo|split;[exact Len|lia]].
Qed.
Theorem Yiww {F} X m0(s t:state 64 F)w bo arr hp next:Y3u X m0 s w bo arr ->Yn s hp ->Yn t next ->w2n hp<=w2n next ->memaddrs t=memaddrs s ->be t=be s ->Yy8 s t hp(w_log w) ->Y3u X m0 t w bo arr.
Proof.
intros(Away&Same&h&a&d&e&Ph&Fit&Group)Hp Next Grow D B Frame.
unfold Yn in Ph;rewrite Hp in Ph;injection Ph as<-.
split;[exact Away|split].
- intros b n cell R C;rewrite<-(Same b n cell R C);destruct(Fit b n R)as(_&_&Top);destruct C as(L&H).
apply Frame;[lia|intros(J1&J2);destruct(Away b n R)as[Before|After];lia].
- exists next,a,d,e;split;[exact Next|split].
+intros b n R;destruct(Fit b n R)as(Lo&Len&Top);split;[exact Lo|split;[exact Len|lia]].
+eapply(Ycy0 s t hp next _ _ Group Grow D B);intros x Bound Out;apply(Frame x Bound).
apply(Out(w_log w)YP);left;unfold Y0Y,YcyU,journal_output_regions;auto 8.
Qed.
End QO2.
Module QPH.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import HostMemory.
Import Qp1 QbY QdO Qab QaQ QnY QT Qqh QJ QED QbV Qat Qau QdY QcC Qcx Qc2 QbO Qa0 Qbm Qbi QiN QaE QcM QZ Qaa Qas QbR Qcr Qhe QcD QeF QqB Qa9 Qae QaT QO2.
Open Scope N_scope.
  Definition Yiwx(world bs:word 64)item(rows:list table_instance)b n:= (b=world/\n=w2n bs-w2n world) \/(b=bs/\n=80) \/YV item b n \/exists r,List.In r rows/\YV r b n.
Definition Yiwy(start s:state 64 HostMemory.HostMemory)(bs arr top:word 64)hp world item:=Yn s hp/\Ya1 start world/\YbY s hp world item/\ Ycm s world bs/\ (forall b n,YV item b n ->w2n b+n<=w2n top) /\ forall b len,YV item b len ->w2n b+len<=w2n bs \/(w2n arr+128<=w2n b/\ YvE s bs(fun old=>forall r,List.In r old ->forall c k,YV r c k ->YU b len c k)).
Definition Yiwz {F}(s:state 64 F)bs pl rows n bo arr ts log builder six index:=exists hp fresh,Yn s hp/\ List.Forall2(YaU s bs)block_rows six/\YaU s bs YaL index/\ List.Forall2(YaU s ts)tx_rows fresh/\List.NoDup(map Yo((six++[index])++fresh)) /\ Yeq s hp(YdP(YbE bs pl rows n log bo arr builder ts)ts)((six++[index])++fresh).
Lemma Yix0 {F}(s:state 64 F)bs pl rows n bo arr ts log builder:Ya6 s bs pl rows n bo arr ts log builder ->exists six index,Yiwz s bs pl rows n bo arr ts log builder six index.
Proof.
intros(hp&old&fresh&H&_&_&_&_&_&_&Old&Fresh&Dup&Group&_).
destruct(List.Forall2_app_inv_l _ _ Old)as(six&last&Six&Last& ->).
inversion Last as[|x index y rest Ix Nil];subst;inversion Nil;subst.
exists six,index,hp,fresh;exact(conj H(conj Six(conj Ix(conj Fresh(conj Dup Group))))).
Qed.
Lemma Yix1(xs:list table_instance)r q:List.NoDup(map Yo xs) ->forall ys zs,xs=ys++zs ->List.In r ys ->List.In q zs ->Yo r<>Yo q.
Proof.
intros Dup ys zs ->R Q Eq;rewrite map_app in Dup;revert Dup R;induction ys as[|y ys IH];cbn[map List.app List.In];[tauto|].
intros Dup;inversion Dup as[|? ? Out Rest];subst;intros[->|R];[|exact(IH Rest R)].
apply Out;apply in_or_app;right;rewrite Eq;exact(List.in_map Yo zs q Q).
Qed.
Lemma Yix2(start s:state 64 HostMemory.HostMemory)bo arr idx w pl rows n builder hp world item six index:withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n(w_log w) ->sourceBase<=w2n world ->Yiwz s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder six index ->Yiwy start s(w_bs w)arr(w_ts w)hp world item ->Y3u(Yiwx world(w_bs w)item six)(memory s)s w bo arr.
Proof.
intros St LogBs Base(h&fresh&H&Six&Ix&Fresh&Dup&Group)(Hp&Work&Cache&Place&Top&Gap).
unfold Yn in H;rewrite Hp in H;injection H as<-.
pose proof St as(h&a&d&e&H&_&_&_&_&_&_&_&Low&Key&Past&Out&Fit&Floor&Bgap&Btend&Lr&Lw&Ls&End&_&Bslot&Rd&Wr&_&_&Sep&Gr).
unfold Yn in H;rewrite Hp in H;injection H as<-.
pose proof Cache as(_& (_&Slot) &_&Room&Ready).
destruct Place as(lo&hi&_&tab&_&_&_&_&Eq&Edge&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(WB:w2n world+40<=w2n(w_bs w))by lia.
assert(SixSpan:forall r b len,List.In r six ->YV r b len ->w2n b+len<=w2n hp/\88<=w2n b/\24<=len).
{ intros r b len In Seg;pose proof(proj1(proj1 Group r ltac:(apply in_or_app;left;apply in_or_app;left;exact In)))as Rr.
destruct Rr as(Lo&_&Wide&Contents);destruct(Yh1 _ _ _ _ _ _ Contents Lo Wide b len Seg)as(L&Z&R).
unfold sourceBase in Lo;lia. }
split;[|split].
- intros b len[(-> & ->)|[(-> & ->)|[Seg|(r&In&Seg)]]];unfold YU.
+right;lia.
+destruct(Sep(w_log w)YP ltac:(unfold journal_output_regions;auto 8));unfold YU in*;lia.
+destruct(Gap b len Seg)as[Early|(Late&_)];[right;lia|left;lia].
+refine(proj2(proj1 Group r ltac:(apply in_or_app;left;apply in_or_app;left;exact In))(w_log w)YP b len _ Seg).
left;unfold YbE,journal_output_regions;auto 12.
- intros b len cell _ _;reflexivity.
- exists hp,a,d,e;split;[exact Hp|split].
+intros b len[(-> & ->)|[(-> & ->)|[Seg|(r&In&Seg)]]].
*unfold sourceBase in Base;lia.
*unfold sourceBase in Base;lia.
*destruct Ready as(Lo&_&Wide&Contents);destruct(Yh1 _ _ _ _ _ _ Contents Lo Wide b len Seg)as(L&Z&R);unfold sourceBase in Lo;lia.
*destruct(SixSpan r b len In Seg);lia.
+split;[|exact(proj2 Gr)].
intros q Q;split;[exact(proj1(proj1 Gr q Q))|].
intros b len c k[Old|New]SegQ;[exact(proj2(proj1 Gr q Q)b len c k Old SegQ)|].
pose proof(Ydw s hp q c k(proj1(proj1 Gr q Q))SegQ)as(Lq&Rq).
assert(Index:index=YnT(w_bt w)a).
{ assert(E:[index]=[YnT(w_bt w)a]);[|injection E as E;exact E].
eapply(Yv9 s hp hp(w_bs w)[YaL]); [constructor;[exact Ix|constructor]|constructor;[split;[exact Bslot|split;reflexivity]|constructor]| |].
- intros r[<-|[]];exact(proj1(proj1 Group index ltac:(apply in_or_app;left;apply in_or_app;right;left;reflexivity))).
- intros r[<-|[]];exact(proj1(proj1 Gr _ ltac:(left;reflexivity))). }
assert(QLow:w2n(w_bs w)+80<=w2n(Yo q))by(destruct Q as[<-|[<-|[<-|[]]]];cbn[Yo YnT];lia).
destruct New as[(-> & ->)|[(-> & ->)|[Seg|(r&In&Seg)]]].
*left;lia.
*left;lia.
*destruct(Gap b len Seg)as[Early|(Late&Rows)];[left;lia|].
destruct Q as[<-|Q];[|left;specialize(Top b len Seg);destruct Q as[<-|[<-|[]]];cbn[Yo YnT]in Lq;lia].
rewrite<-Index in SegQ.
refine(Rows hp(six++[index])_ _ index ltac:(apply in_or_app;right;left;reflexivity)c k SegQ).
{ apply List.Forall2_app;[exact Six|constructor;[exact Ix|constructor]]. }
{ intros z Z;exact(proj1(proj1 Group z ltac:(apply in_or_app;left;exact Z))). }
*destruct Q as[<-|Q].
{ rewrite<-Index in SegQ.
refine(proj2 Group index r ltac:(apply in_or_app;left;apply in_or_app;right;left;reflexivity)ltac:(apply in_or_app;left;apply in_or_app;left;exact In)_ b len c k Seg SegQ).
intro E;symmetry in E;revert E;apply(Yix1 _ r index Dup six([index]++fresh)ltac:(now rewrite<-app_assoc)In);left;reflexivity. }
assert(Which:exists z,List.In z fresh/\Yo z=Yo q/\z=q).
{ assert(Two:List.Forall2(YaU s(w_ts w))(List.firstn 2 tx_rows)[YnT(w_rd w)d;YnT(w_wr w)e]).
{ constructor;[split;[exact Rd|split;reflexivity]|constructor;[split;[exact Wr|split;reflexivity]|constructor]]. }
rewrite<-(List.firstn_skipn 2 tx_rows)in Fresh.
destruct(List.Forall2_app_inv_l _ _ Fresh)as(two&more&Fr2&_& ->).
assert(E:two=[YnT(w_rd w)d;YnT(w_wr w)e]).
{ refine(Yv9 s hp hp(w_ts w)_ _ _ Fr2 Two _ _).
- intros z Z;exact(proj1(proj1 Group z ltac:(apply in_or_app;right;apply in_or_app;left;exact Z))).
- intros z Z;exact(proj1(proj1 Gr z ltac:(right;exact Z))). }
subst two;exists q;split;[apply in_or_app;left;exact Q|split;reflexivity]. }
destruct Which as(z&Z&_& ->).
refine(proj2 Group q r ltac:(apply in_or_app;right;exact Z)ltac:(apply in_or_app;left;apply in_or_app;left;exact In)_ b len c k Seg SegQ).
intro E;symmetry in E;revert E;exact(Yix1 _ r q Dup(six++[index])fresh eq_refl ltac:(apply in_or_app;left;exact In)Z).
Qed.
  Lemma Yix3(start s t:state 64 HostMemory.HostMemory)bo arr idx w pl rows n builder hp top world item six index:withdrawal_tables t bo arr idx w ->sourceBase<=w2n world ->Yiwz s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder six index ->Yiwy start s(w_bs w)arr(w_ts w)hp world item ->Y3u(Yiwx world(w_bs w)item six)(memory s)t w bo arr ->Yn t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->YdM start t(w_bs w)arr.
Proof.
intros Tt Base(h&fresh&H&Six&Ix&Fresh&Dup&Group)(Hp&Work&Cache&Place&Top&Gap)(_&Same&h' &a&d&e&Ht&Fit&Gt)Ptr Grow Dom Byte Name.
unfold Yn in H;rewrite Hp in H;injection H as<-.
unfold Yn in Ht;rewrite Ptr in Ht;injection Ht as<-.
pose proof Tt as(h&at_&dt&et&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bgap&_&_&_&_&_&_&Bslot&_).
pose proof Cache as(_& (_&Slot) &_&Room&Ready).
pose proof Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Edge&_).
pose proof Slot as Slot0;unfold Yl in Slot0;rewrite Eq in Slot0;injection Slot0 as Et.
assert(WB:w2n world+40<=w2n(w_bs w))by(rewrite Et in Edge;lia).
pose proof(w2n_lt(w_bs w))as BsMax.
assert(Sixt:forall r b len x,List.In r six ->YV r b len ->YD b len x ->memory t x=memory s x).
{ intros r b len x In Seg C;apply(Same b len x);[right;right;right;exists r;exact(conj In Seg)|exact C]. }
assert(HeadT:forall off,off+8<=80 ->Yl t(w_bs w)off=Yl s(w_bs w)off).
{ intros off B;unfold Yl;apply(Same(w_bs w)80);[right;left;split;reflexivity|].
destruct(Fit(w_bs w)80 ltac:(right;left;split;reflexivity))as(_&_&R).
unfold YD;rewrite Yq by(pose proof(w2n_lt top);lia);lia. }
exists top,world,item;split;[exact Ptr|split;[exact Work|split;[|split]]].
- refine(Yjd s t hp top world item Cache Grow Name Dom Byte _).
intros b len x[(-> & ->)|Seg]C.
+apply(Same world(w2n(w_bs w)-w2n world));[left;split;reflexivity|unfold YD in*;lia].
+apply(Same b len);[right;right;left;exact Seg|exact C].
- exists lo,hi;split;[exact Min|].
refine(Yr7 s t world(w_bs w)lo hi tab Forest Eq ltac:(rewrite Et;lia)_).
intros x L R;apply(Same world(w2n(w_bs w)-w2n world));[left;split;reflexivity|unfold YD;lia].
- intros b len Seg;destruct(Gap b len Seg)as[Early|(Late&Rows)];[left;exact Early|right;split;[exact Late|]].
assert(SixRep:List.Forall2(YaU t(w_bs w))block_rows six).
{ assert(Offs:forall row,List.In row block_rows ->record_offset row+8<=80).
{ intros row In;cbn[block_rows List.In]in In;repeat destruct In as[<-|In];cbn[record_offset];try lia;contradiction. }
clear -Six HeadT Dom Offs;revert Offs;induction Six as[|row r rs xs R Rest IH];intro Offs;constructor.
- destruct R as((D&W) &By&St);split;[split;[rewrite Dom;exact D|rewrite HeadT by(apply Offs;left;reflexivity);exact W]|exact(conj By St)].
- apply IH;intros q Q;apply Offs;right;exact Q. }
assert(SixReady:Yeq t top(fun _ _=>False)six).
{ refine(YyO s t hp top _ six _ Grow Dom Byte _).
- split;[intros r In;split;[exact(proj1(proj1 Group r ltac:(apply in_or_app;left;apply in_or_app;left;exact In)))|intros ? ? ? ? []]|].
intros r q R Q;apply(proj2 Group);apply in_or_app;left;apply in_or_app;left;assumption.
- intros r c k x In SegR C;exact(Sixt r c k x In SegR C). }
intros top' items Rep ItemsReady.
assert(E:items=six++[YnT(w_bt w)a]).
{ refine(Yv9 t top' top(w_bs w)_ items _ Rep _ ItemsReady _).
- apply List.Forall2_app;[exact SixRep|constructor;[split;[exact Bslot|split;reflexivity]|constructor]].
- intros r R;apply in_app_or in R as[R|[<-|[]]];[exact(proj1(proj1 SixReady r R))|exact(proj1(proj1 Gt _ ltac:(left;reflexivity)))]. }
subst items;intros r R c k SegR;apply in_app_or in R as[R|[<-|[]]].
+refine(Rows hp(six++[index])_ _ r ltac:(apply in_or_app;left;exact R)c k SegR).
*apply List.Forall2_app;[exact Six|constructor;[exact Ix|constructor]].
*intros z Z;exact(proj1(proj1 Group z ltac:(apply in_or_app;left;exact Z))).
+refine(proj2(proj1 Gt _ ltac:(left;reflexivity))b len c k _ SegR).
right;right;right;left;exact Seg.
Qed.
End QPH.
Module Qcmn.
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
Import Parameters.
Import QaX Qae Qad.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import QeV QhI Qi7 QiW QbY Qi5 Qb8 QeP QiE QjQ QjT QjC QgC Qd5 QdK Qe8 Qab Qat QfS Qa9.
Import alignment.
Import QbX QfF Qgk Qap.
Import Qee.
Import extra.
Import option.
Import QbM QaQ Qcb Qas Qt5.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import QaRo QaRt QaYT Qac5 Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QKL QNI.
Import Qb1F.
Import QdO Qqh Qb1G.
Import Qb1H QlG QaYv QT4 QcD7 Qp1 QtR QAV.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yg5:=(Yh guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=YbR.
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
      Local Abbreviation heap_bound s:=(forall hp,Yn s hp ->w2n hp<=w2n Yy).
      End Qcmn.
Module QYV.
Import Qby QaH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qdc ProtectedGlobal.
Import Parameters.
Import Qa6 QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import QhI QbY Qab Qat QfS Qa9.
Import alignment.
Import QbX QfF Qgk Qap.
Import Qee.
Import extra.
Import option.
Import QbM QaQ Qas Qt5.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QUk Qc1 QkH QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QKL QNI.
Import Qb1F.
Import QdO Qqh Qb1G.
Import Qb1H Qp1 QcD7.
Import QhA.
Import QED QiN Qaax QEC QbP8 QaIw QXL Qasp Qr7.
Import QX6.
Import Qcmn QYm.
Open Scope N_scope.
Local Opaque Yi guestAst.
Example tail_keeps_nibble:keeps_key YaF YsS Yev=true/\ keeps_key YaF YsS Yh8=true.
Proof. vm_compute;split;reflexivity. Qed.
    End QYV.
Module QYf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QaT Qae Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Qag.
Import Parameters.
Import alignment.
Import QaX Qc7.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 Qan QaNv QNn QaNw Qnb QaNx QaNz QPX Qai Qaf QG Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY Qag QhX QiN Qaaw Qaax Qab1 QEC QRR Qab2 Qc7 Qcw QhW Qh9.
Import SourceSemantics.
Import Qc1.
Example witness_withdrawal_globals:forallb(fun k=>forallb(Qag.entry_ok k Yr6)(functions guestAst)&&keeps_key k Yr6 after_block_read)Yys=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst Yi.
Import Qb9 QO2.
  Definition Yix4 {F}(start:state 64 F)(X:word 64->N->Prop):=forall out p en nib b n,reached QG.entry_call start Yaq out ->reached Yaq out p en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->X b n ->w2n YG<=w2n b/\w2n nib+64<=w2n b.
Theorem Yix5 X m0 input ctxt s0 k en last bo arr idx w nib lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->withdrawal_tables en bo arr idx w ->Y3u X m0 en w bo arr -> (forall b n,X b n ->w2n YG<=w2n b/\w2n nib+64<=w2n b) ->w2n(w_bs w)<=w2n bo ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n(w_bs w) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->Y3u X m0 last w bo arr.
Proof.
intros D start At St(Away&Same&h&aa&dd&ee&P0&FitX&Group)Above Order Nib Nlo U P Run Time.
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D);pose proof(YN _ _ Code _ _ At)as C.
pose proof St as(hp&a&d&e&Hp&Al&Hi&Sk&J&Cap&Bs&Ts&Low&Key&Past&Gap&Fit&Floor&Bgap&Btend&Lr&Lw&Ls&End&_).
assert(Old:forall x,w2n YG<=w2n x ->w2n nib+64<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L N H;apply(YkW en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(Yie after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
unfold Yn in P0;rewrite Hp in P0;injection P0 as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[exact Away|split].
- intros b n x R[Lo Hx];destruct(Above b n R)as(A1&A2);destruct(FitX b n R)as(_&_&Top).
rewrite(Old x)by lia;exact(Same b n x R(conj Lo Hx)).
- exists next,aa,dd,ee;split;[exact H|split].
+intros b n R;destruct(FitX b n R)as(L&Z&Top);split;[exact L|split;[exact Z|lia]].
+apply(YyO en last hp next _ _ Group(proj1 Span)Dom Byte).
intros row b n x In Seg[Lo Hx];destruct(Ydw en hp row b n(proj1(proj1 Group row In))Seg)as(L&R).
apply Old;[| |lia];destruct In as[<-|[<-|[<-|[]]]];cbn[Yo YnT]in L;lia.
Qed.
End QYf.
Module Qcmo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QaNv QNn QaNw Qnb QaNx QaNz QPX Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN Qaaw Qaax QlH Qac QEC QaA QO2.
Theorem Yix6 {F} X m0(s t:state 64 F)bo arr idx w dest key val ret:mapped s ->withdrawal_tables s bo arr idx w ->Y3u X m0 s w bo arr ->(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->Y3u X m0 t w bo arr.
Proof.
intros M State Passive Dest Lo Bound T K V Run.
pose proof State as(hp&a&d&e&H&_&Hi&_&J&Cap&_&_&_&_&Past&_).
destruct(Y2i(Yh guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&n&Site&Call&Frame&Clock&Te&Ke&Ve&Al&Span&_&G&D&B&Write).
assert(Gl:Y6N s en).
{ intros k Mem;rewrite G;cbn[Yys List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:Yn en next)by(unfold Yn;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yd3A s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(Yiww X m0 s en w bo arr hp next Passive H Hn(proj1 Span)D B Write)as Entry.
pose proof(Yiwv X m0 en fin bo arr idx w dest key val rv(path_mapped _ _ _ _ M Site)In Entry Dest Lo Bound Te Ke Ve Call)as Out.
change(Y3u X m0(Yj t)w bo arr);rewrite Frame;exact Out.
Qed.
Lemma Yix7 {F} X m0(s t:state 64 F)bo arr idx w f key v addr val:mapped s ->withdrawal_tables s bo arr idx w ->Y3u X m0 s w bo arr ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YGm f key v,s)=(None,t) ->Y3u X m0 t w bo arr.
Proof.
intros M W Pass Lo End K V Run;pose proof W as(hp&a&d&e&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&_&_&_&_&_&_&_&_&Bslot&Rd&Wr&_).
assert(Dst:eval s(YGo f)=Some(ValWord(YLO w f)))by(destruct f;first[eapply YEi;[exact Bs|exact Bslot]|eapply YEi;[exact Ts|exact Rd]|eapply YEi;[exact Ts|exact Wr]]).
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YGo f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(Yd3S bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:YLO w f=w_bt w \/YLO w f=w_rd w \/YLO w f=w_wr w)by(destruct f;cbn;auto).
assert(PassEn:Y3u X m0 en w bo arr)by(exact Pass).
change(Y3u X m0 z w bo arr);destruct f;first[exact(Yiwv X m0 en z bo arr idx w _ addr val rv M S PassEn D Lo End eq_refl eq_refl eq_refl Body)|exact(Yix6 X m0 en z bo arr idx w _ addr val rv M S PassEn D Lo End eq_refl eq_refl eq_refl Body)].
Qed.
End Qcmo.
Module Qcmp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import QaB Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QaNv QNn QaNw Qnb QaNx QaNz QPX Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN Qaaw Qaax Qab1 Qab3 QEC QaY QRR Q3u Qab2 Qbf QbC Qic QbP7 QbP8 QbPA QbPD Qas QO2 Qcmo.
Section PassiveCommit.
Context(X:word 64->N->Prop)(m0:word 64->word_lab 64).
Definition withdrawal_complete_tables_layout {F}(s:state 64 F)bo arr idx w:=withdrawal_tables s bo arr idx w/\Y3u X m0 s w bo arr.
Lemma complete_tables_at_frame_layout {F}(s t:state 64 F)bo arr idx w:Yj t=Yj s ->withdrawal_complete_tables_layout s bo arr idx w ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros E S;change(withdrawal_complete_tables_layout(Yj t)bo arr idx w);rewrite E;exact S. Qed.
Lemma complete_tables_same_layout {F} bo arr idx w:@Yd3R F(fun s=>withdrawal_complete_tables_layout s bo arr idx w).
Proof.
intros s t Mem G D B(St&Pass);split;[exact(Yd3S bo arr idx w s t Mem G D B St)|].
destruct St as(hp&a&d&e&H&Rest);assert(Ht:Yn t hp)by(unfold Yn;now rewrite G).
exact(Yiww X m0 s t w bo arr hp hp Pass H Ht(N.le_refl _)D B(fun x _ _=>f_equal(fun m=>m x)Mem)).
Qed.
Lemma write_complete_return_layout {F}(s t:state 64 F)bo arr idx w f key v addr val:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YGm f key v,s)=(None,t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M(W&P)L H K V Run;split;[exact(Yd3V s t bo arr idx w f key v addr val M W L H K V Run)|exact(Yix7 X m0 s t bo arr idx w f key v addr val M W P L H K V Run)].
Qed.
Lemma set_account_complete_layout {F}(s t:state 64 F)bo arr idx w addr val ret:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->evaluate(Yh guestFn_set_account,s)=(Some(panSem.Return ret),t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M W Lo Hi A V Run;destruct(YaG(YGm TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a")))_ s t ret eq_refl Run)as(u&Call&End).
apply(complete_tables_at_frame_layout u t _ _ _ _(Ykz _ _ _ _ End));exact(write_complete_return_layout s u bo arr idx w TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a"))addr val M W Lo Hi A V Call).
Qed.
Lemma set_account_call_complete_layout {F}(s t:state 64 F)bo arr idx w addr val e1 e2:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->evaluate(YBA(strlit "set_account")[e1;e2],s)=(None,t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M W Lo Hi A V Run;destruct(Yd3X s t(strlit "set_account")e1 e2(Yh guestFn_set_account)addr val(proj1 M)ltac:(vm_compute;reflexivity)A V Run)as(en&fin&rv&E&K&Va&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
exact(complete_tables_at_frame_layout fin t _ _ _ _ Exit(set_account_complete_layout en fin bo arr idx w addr val rv Me(complete_tables_at_frame_layout s en _ _ _ _ Entry W)Lo Hi K Va E)).
Qed.
Lemma withdraw_empty_complete_layout {F}(s t:state 64 F)bo arr idx w ret:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->evaluate(Yh guestFn_destroy_storage,s)=(Some(panSem.Return ret),t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M S Run;pose proof(YSH s t ret M(Yd3Q _ _ _ _ _(proj1 S))Run)as Data;injection Data as Mem Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);exact(complete_tables_same_layout bo arr idx w s t Mem Gl D B S).
Qed.
Lemma withdrawal_destroy_complete_layout {F}(s t:state 64 F)bo arr idx w addr ret:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_destroy_account,s)=(Some(panSem.Return ret),t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M S Lo Hi A Run.
destruct(YaG(YBA(strlit "destroy_storage")[Var Local(strlit "addr")])_ s t ret eq_refl Run)as(u&Clear&Rest).
destruct(Yd3W s u(strlit "destroy_storage") (Var Local(strlit "addr")) (strlit "addr")(Yh guestFn_destroy_storage)addr(proj1 M)ltac:(vm_compute;reflexivity)A Clear)as(en&fin&v&E&Key&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
pose proof(complete_tables_at_frame_layout fin u _ _ _ _ Exit(withdraw_empty_complete_layout en fin bo arr idx w v Me(complete_tables_at_frame_layout s en _ _ _ _ Entry S)E))as U.
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yil _ _ _ _ Clear);exact A).
destruct(YaG(YBA(strlit "set_account")[Var Local(strlit "addr");Const(n2w 1)])_ u t ret eq_refl Rest)as(z&SetIt&End).
apply(complete_tables_at_frame_layout z t _ _ _ _(Ykz _ _ _ _ End));exact(set_account_call_complete_layout u z bo arr idx w addr(n2w 1)(Var Local(strlit "addr"))(Const(n2w 1)) (YI _ _ _ _ Clear M)U Lo Hi Ku eq_refl SetIt).
Qed.
Theorem withdrawal_commit_complete_layout {F}(s t:state 64 F)bo arr idx w addr val ret:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->evaluate(Yh guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M S Lo Hi A V Run;destruct(YaG(YBA(strlit "set_account")[Var Local(strlit "addr");Var Local(strlit "a")])_ s t ret eq_refl Run)as(u&Write&Rest).
pose proof(set_account_call_complete_layout s u bo arr idx w addr val(Var Local(strlit "addr"))(Var Local(strlit "a"))M S Lo Hi A V Write)as U.
pose proof(YI _ _ _ _ Write M)as Mu.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yil _ _ _ _ Write);exact A).
destruct(Ybd _ _ _ _ _ _ _ _ Rest)as(vs&pc&ls&sh&v&mid&last&Args&L&Call&Tail& ->).
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 Mu)Call)as Data end.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D&_&B&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Up:withdrawal_complete_tables_layout b bo arr idx w)by(exact(complete_tables_same_layout bo arr idx w u b Mem G D B U)).
assert(Ab:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Au).
assert(Mb:mapped b)by(exact(YI _ _ _ _ Call Mu)).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(YaG p q b last ret eq_refl Tail)as(z&Test&End)end.
change(withdrawal_complete_tables_layout last bo arr idx w);apply(complete_tables_at_frame_layout z last _ _ _ _(Ykz _ _ _ _ End)).
destruct(YrC _ _ _ _ Test)as[(bit&_&_&Destroy)| ->];[|exact Up].
destruct(Yd3W b z(strlit "destroy_account") (Var Local(strlit "addr")) (strlit "addr")(Yh guestFn_destroy_account)addr(proj1 Mb)ltac:(vm_compute;reflexivity)Ab Destroy)as(en&fin&v0&E&Addr&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mb).
exact(complete_tables_at_frame_layout fin z _ _ _ _ Exit(withdrawal_destroy_complete_layout en fin bo arr idx w addr v0 Me(complete_tables_at_frame_layout b en _ _ _ _ Entry Up)Lo Hi Addr E)).
Qed.
End PassiveCommit.
End Qcmp.
Module Qcmq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qae Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import Qbj.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 Qan QaNv QNn QaNw Qnb QaNx QaNz QPX QG Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN Qaaw Qaax Qac Qab1 QEC Qbj QRR Qab2 QhB Qaq Qci Qex.
Import SourceSemantics.
Import Qu2 QDE QO2.
Theorem Yix8 {F} X m0(start s t:state 64 F)bo arr idx w:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yg7 s ->withdrawal_tables s bo arr idx w ->Y3u X m0 s w bo arr ->evaluate(Yg7,s)=(None,t) ->Y3u X m0 t w bo arr.
Proof.
intros M Base Site St Pass Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof St as(hp&a&d&e&Hp&Al&Hi&Sk&J&Cap&Bs&Ts&Low&Key&Past&Gap&Fit&Floor&Bgap&Btend&Lr&Lw&Ls&End&_).
assert(Range:YgZ s).
{ exists hp;split;[exact Hp|unfold Yt2;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(YxZ QG.entry_call start 0(proj1 M)Base(Yxd start M Base)(Yg7,s)Site eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(next&Pt&_&Top&Align).
destruct(Ydh s t(Some(strlit "a"))(strlit "acct_empty")[]Run)as(pc&ls&rt&rv&z& (vs&Args&Look&Nz) &Body&Frame&L).
rewrite(proj1 Ms)in Look;destruct(YbWM(w2n hp)(strlit "acct_empty")eq_refl vs pc ls rt Look(dec_clock s)z _ Ms ltac:(exists hp;split;[exact Hp|lia])Body)as(other&Pn&Size&Bound).
assert(Pt':Yn t other)by(change(Yn(Yj t)other);rewrite Frame;exact Pn).
unfold Yn in Pt';rewrite Pt in Pt';injection Pt' as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yiww X m0 s t w bo arr hp next Pass Hp Pt Size Dom Byte).
intros x Old _;apply(YcbN s t hp Ms Hp Hi Run);lia.
Qed.
End Qcmq.
Module Qcmr.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QeO QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import QaB.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qc7.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 Qan QaNv QNn QaNw Qnb QaNx QaNz QPX Qai QG Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN Qaaw Qaax Qac Qab1 QEC QaY QRR Qab2 Qic QHD Qkt Qc7 QaU QY.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation keyexp:=(Var Local(strlit "addr"):exp 64).
Local Abbreviation one:=(Const(n2w 1):exp 64).
Import SourceSemantics.
Import QmK QyJ Qb9 Qah.
Local Opaque guestAst Yi.
Import Qcmp QbPI QbP8 QYf Qcmq.
Section Lift.
Context(X:word 64->N->Prop)(m0:word 64->word_lab 64).
Lemma withdraw_record_passive_layout {F}(s t:state 64 F)bo arr idx w addr rv:mapped s ->(withdrawal_complete_tables_layout X m0)s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->(withdrawal_complete_tables_layout X m0)t bo arr idx w.
Proof.
intros M W Lo Hi A Run;destruct(YaG(YGm BlockRead keyexp one)_ s t rv eq_refl Run)as(u&SetIt&End).
apply((complete_tables_at_frame_layout X m0)u t _ _ _ _(Ykz _ _ _ _ End));exact((write_complete_return_layout X m0)s u bo arr idx w BlockRead keyexp one addr(n2w 1)M W Lo Hi A eq_refl SetIt).
Qed.
Theorem withdraw_optional_complete_layout {F}(s t:state 64 F)bo arr idx w addr rv:mapped s ->(withdrawal_complete_tables_layout X m0)s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr -> (forall en last v,reached opt s after_block_read en ->(withdrawal_complete_tables_layout X m0)en bo arr idx w ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->(withdrawal_complete_tables_layout X m0)last bo arr idx w) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->(withdrawal_complete_tables_layout X m0)t bo arr idx w.
Proof.
intros M W Lo Hi A Witness Run.
destruct(YaG(Yep 8 "addr")_ s t rv eq_refl Run)as(u&Mark&Tail).
pose proof((write_complete_return_layout X m0)s u bo arr idx w TransactionRead keyexp one addr(n2w 1)M W Lo Hi A eq_refl Mark)as U.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yil _ _ _ _ Mark);exact A).
assert(Here:reached opt s(Yoe opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YI _ _ _ _ Mark M)as Mu.
destruct(Yd3a _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m&z&fin&v&Frame&Key&Again&Block&Rest&Final)].
- exact((complete_tables_at_frame_layout X m0)u t _ _ _ _ Frame U).
- assert(Mm:mapped m)by(change(mapped(Yj m));rewrite Frame;exact Mu).
pose proof((write_complete_return_layout X m0)m z bo arr idx w TransactionRead keyexp one addr(n2w 1)Mm((complete_tables_at_frame_layout X m0)u m _ _ _ _ Frame U)Lo Hi Key eq_refl Again)as Zt.
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(Yil _ _ _ _ Again);exact Key).
pose proof(YI _ _ _ _ Again Mm)as Mz.
destruct(YqK _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en&f&before&last&r&Site&Entry&Ae&Record&Exit&Ab&Visit&End&Last)].
+exact((complete_tables_at_frame_layout X m0)z t _ _ _ _(eq_trans Final Same)Zt).
+assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mz).
pose proof(withdraw_record_passive_layout en f bo arr idx w addr r Me((complete_tables_at_frame_layout X m0)z en _ _ _ _ Entry Zt)Lo Hi Ae Record)as Ft.
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,End in Time.
exact((complete_tables_at_frame_layout X m0)last t _ _ _ _(eq_trans Final Last)(Witness before last v Visit((complete_tables_at_frame_layout X m0)f before _ _ _ _ Exit Ft)End Time)).
Qed.
Theorem output_withdrawal_optional_complete_layout input ctxt s0 k out s t bo arr idx w addr lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yix4 start X ->reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_get_account_optional)s -> (withdrawal_complete_tables_layout X m0)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(withdrawal_complete_tables_layout X m0)t bo arr idx w.
Proof.
intros D start XF Out Site St Order Lo Hi A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
apply(withdraw_optional_complete_layout s t bo arr idx w addr rv(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))St Lo Hi A);[|exact Run].
intros en last v Here W End Ct;pose proof(reached_trans _ _ _ _ _ _ Site Here)as Visit.
destruct(YGE input ctxt s0 k out _ en D Out Visit)as(bs&nib&B&Nib&Above).
pose proof(proj1 W)as(hp&a&d&e&H&Al&Top&Sk&J&Cap&Bs&_);rewrite Bs in B;injection B as<-.
split;[exact(Yd3b input ctxt s0 k en last bo arr idx w nib lower v D(reached_trans _ _ _ _ _ _ Out Visit)(proj1 W)Order Nib Above U P End ltac:(lia))|].
assert(Floor':w2n YG<=w2n(w_bs w))by(destruct(proj1 W)as(h&aa&dd&ee&_&_&_&_&_&_&_&_&_&_&_&_&_&Floor&_);exact Floor).
exact(Yix5 X m0 input ctxt s0 k en last bo arr idx w nib lower v D(reached_trans _ _ _ _ _ _ Out Visit)(proj1 W)(proj2 W) (fun b n=>XF out _ en nib b n Out Visit Nib)Order Nib Above U P End ltac:(lia)).
Qed.
End Lift.
End Qcmr.
Module Qcms.
Import QbPH Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import QaB.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QaNv QNn QaNw Qnb QaNx QaNz QPX Qai QG Qaw Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN Qaaw Qaax Qac Qab1 QEC QRR Qab2 QbC Qic QY.
Import SourceSemantics.
Import QmK Qb9 Qah.
Local Opaque guestAst Yi.
Import Qcmr QIp Qu2 Qfv QbPK Qcmp QbP8 QavV QYf Qcmq.
Section Complete.
Context(X:word 64->N->Prop)(m0:word 64->word_lab 64).
Theorem output_withdrawal_account_complete_layout input ctxt s0 k out s t bo arr idx w addr lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yix4 start X ->reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_get_account)s -> (withdrawal_complete_tables_layout X m0)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(withdrawal_complete_tables_layout X m0)t bo arr idx w.
Proof.
intros D start XF Out Site W Order Lo Hi A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
rewrite YxI in Run,Site.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Z:(withdrawal_complete_tables_layout X m0)z bo arr idx w).
{ apply((output_withdrawal_optional_complete_layout X m0)input ctxt s0 k out en z bo arr idx w addr lower v D XF Out Here((complete_tables_at_frame_layout X m0)s en _ _ _ _ eq_refl W)Order Lo Hi eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof((complete_tables_at_frame_layout X m0)z b _ _ _ _ eq_refl Z)as B.
destruct(YaG(If YrW Yg7 Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
apply((complete_tables_at_frame_layout X m0)mid t _ _ _ _(eq_trans Exit(Ykz _ _ _ _ End))).
destruct(YrC _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact B].
assert(E:reached Yaq out Yg7 b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ Yg7 Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
split;[exact(Ye6X start b mid bo arr idx w M(Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Out E)(proj1 B)Call)|].
exact(Yix8 X m0 start b mid bo arr idx w M(Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Out E)(proj1 B)(proj2 B)Call).
Qed.
End Complete.
End Qcms.
Module Qcmt.
Import Qas.
Import alist.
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
Import Qagq Qbf QaB QT Qaaz QU QQ Qac QJ Qab Qfv Qbj QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import Qagr Qcms Qcmp QbP8 Qaaw QhX QED Qai QG Qb9 Qah QiN QRR QEC QaO Qic QO2 QYf.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Section Complete.
Context(X:word 64->N->Prop)(m0:word 64->word_lab 64).
Lemma complete_tables_across_journal_layout {F}(s t:state 64 F)bo arr idx w hp next:withdrawal_complete_tables_layout X m0 s bo arr idx w ->Yn s hp ->Yn t next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yy ->Y6N s t ->memaddrs t=memaddrs s ->be t=be s ->Yy8 s t hp(w_log w) ->withdrawal_complete_tables_layout X m0 t bo arr idx w.
Proof.
intros(St&Pass)H N A Span Gl D B W;split;[exact(Yd3A s t bo arr idx w hp next St H N A Span Gl D B W)|exact(Yiww X m0 s t w bo arr hp next Pass H N(proj1 Span)D B W)].
Qed.
Theorem output_withdrawal_credit_complete_layout input ctxt s0 k out s t bo arr idx w addr lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yix4 start X ->reached QG.entry_call start Yaq out ->reached Yaq out credit_body s -> (withdrawal_complete_tables_layout X m0)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(withdrawal_complete_tables_layout X m0)t bo arr idx w.
Proof.
intros D start XF Out Site Input Order Lo HiKey Akey U P Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&ret&z&fin&A&L&Enter&Look&Next&Rest&End&Cfin).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in A;cbn[extra.OPT_MMAP eval]in A;unfold Ya in Akey;rewrite Akey in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
change(evaluate(Yd3J,b)=(Some(panSem.Return rv),fin))in Rest.
change(reached Yaq out Yd3J b)in Next.
assert(Zs:(withdrawal_complete_tables_layout X m0)z bo arr idx w).
{ apply((output_withdrawal_account_complete_layout X m0)input ctxt s0 k out _ z bo arr idx w addr lower ret D XF Out Enter((complete_tables_at_frame_layout X m0)s _ _ _ _ _ eq_refl Input)Order Lo HiKey eq_refl U P Look).
pose proof(evaluate_clock _ _ _ _ Rest)as Cl;change(clock fin<=clock z)in Cl;lia. }
pose proof((complete_tables_at_frame_layout X m0)z b _ _ _ _ eq_refl Zs)as State.
pose proof(proj1 State)as(hp&Ye6r&read_arrays&write_arrays&H&Al&Hi&_).
destruct(YaG Y03 YZJ b fin rv eq_refl Rest)as(u&Copy&Add).
pose proof(path_mapped _ _ _ _ Mo Next)as Mb.
destruct(YdUJ b u hp Mb H Hi Copy)as(Ac&Range&Fr).
assert(AtU:reached Yaq out YZJ u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(Yfw _ _ _ _ _ _ _ _ _ _ AtU Add)as(args&add&l&sh&nb&sum&post&Args&Lk&SumAt&Plus&St&Rem&Finish&Cpost).
pose proof(YUQ _ _ _ _ _ u fin rv args add l sh nb sum Add Args Lk Plus)as Shape.
pose proof(path_mapped _ _ _ _ Mo AtU)as Mu;rewrite(proj1 Mu)in Lk.
lazymatch type of Plus with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "u256_add")ltac:(vm_compute;reflexivity)args add l sh Lk en sum _(proj1 Mu)Plus)as Data end.
lazymatch type of Rem with evaluate(_,?en)=_=>set(st:=en)in*end.
assert(Word:Ya st(strlit "a")hp)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ac).
assert(Nb:FLOOKUP(locals st)(strlit "nb")=Some nb)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaG(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))Ywk st post rv eq_refl Rem)as(mid&StoreRun&After).
assert(AtMid:reached Yaq out Ywk mid)by(eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]).
destruct(Yd3L st mid hp nb Word Nb Shape ltac:(pose proof(w2n_lt(Yac hp(n2w 56)));lia)StoreRun)as(Gm&Keep).
assert(Fm:YdUH b mid hp(Yac hp(n2w 56))).
{ destruct Fr as(G&W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b|+(strlit "heap_ptr",ValWord(Yac hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du&_&Bu&_);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds&_&Bs&_);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm&_&Bm&_).
assert(Sm:(withdrawal_complete_tables_layout X m0)mid bo arr idx w).
{ destruct Fm as(G&Old);apply(complete_tables_across_journal_layout b mid bo arr idx w hp(Yac hp(n2w 56))State H).
- unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity.
- unfold Yac;apply aligned_align.
- lia.
- intros key In;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst key;cbv[Yys List.map List.In]in In;intuition discriminate|reflexivity].
- rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du.
- rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu.
- intros x Before _;exact(Old x Before). }
assert(Kb:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Akey).
destruct(Ydh b u(Some(strlit "a"))(strlit "acct_copy")_ Copy)as(pc0&ls0&rt0&val0&f0&_&_&_&Loc).
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite Loc;cbn[YFM];rewrite FLOOKUP_UPDATE;exact Kb).
assert(Ks:Ya st(strlit "addr")addr)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ku).
pose proof(proj1(Ybr _ _ _ _ StoreRun))as Lmid.
destruct(YaG(YBA(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")])_ mid post rv eq_refl After)as(n&Commit&R).
pose proof(path_mapped _ _ _ _ Mo AtMid)as Mm.
destruct(Yd3X mid n(strlit "modify_state_commit")(Var Local(strlit "addr"))(Var Local(strlit "a"))commit_body addr hp(proj1 Mm)ltac:(vm_compute;reflexivity)ltac:(cbn[eval];rewrite Lmid;exact Ks)ltac:(cbn[eval];rewrite Lmid;exact Word)Commit)as(en&f&v&Ev&K&Val&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mm).
exact((complete_tables_at_frame_layout X m0)f t _ _ _ _(eq_trans End(eq_trans Finish(eq_trans(Ykz _ _ _ _ R)Exit)))((withdrawal_commit_complete_layout X m0)en f bo arr idx w addr hp v Me((complete_tables_at_frame_layout X m0)mid en _ _ _ _ Entry Sm)Lo HiKey K Val Ev)).
Qed.
End Complete.
End Qcmt.
Module Qcmu.
Import alist.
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
Import QT QU QQ Qac Qaf QJ Qab QN Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import Qcms Qcmp QbP8 QhX QED Qai QG Qaf Qb9 Qah QaA QiN QRR QEC.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qcmt QbPN Qasy QhC Qk6 QaZ Qdo QaM QaIw Qd0 QY QYf.
Local Lemma credit_call_clock {F} f args(s t:state 64 F):evaluate(Call(Some(None,None))f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]in E;[|discriminate].
destruct(lookup_code(code s)f vs)as[[p[ls sh]]|]in E;[|discriminate].
rewrite Z in E;discriminate.
Qed.
Section CompleteRows.
Context(X:word 64->N->Prop)(m0:word 64->word_lab 64).
Theorem actual_complete_row_credit_layout input ctxt s0 k out s t bo arr idx w rows j count lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yix4 start X ->reached QG.entry_call start Yaq out ->reached Yaq out withdraw_credit_call s -> (withdrawal_complete_tables_layout X m0)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->Ya s(strlit "w")(Yg1 rows(n2w j)44) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(withdraw_credit_call,s)=(None,t) ->lower<=clock t ->(withdrawal_complete_tables_layout X m0)t bo arr idx w.
Proof.
intros D start XF Out Site State Order Lo Size Active Row U P Run Time.
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=Yi)by(exact(YN _ _ Code _ _(reached_trans _ _ _ _ _ _ Out Site))).
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&v&z&Args&L&Body&_& ->).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(Ybj s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Path:reached Yaq out credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,YBA;apply called_run with(rt:=One);exists[ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact(credit_call_clock _ _ _ _ Run)]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin&End).
change((withdrawal_complete_tables_layout X m0)z bo arr idx w);exact((output_withdrawal_credit_complete_layout X m0)input ctxt s0 k out en z bo arr idx w addr lower v D XF Out Path((complete_tables_at_frame_layout X m0)s en _ _ _ _ eq_refl State)Order Begin End eq_refl U P Body Time).
Qed.
Lemma withdraw_reset_complete_layout {F}(s t:state 64 F)bo arr idx w: (withdrawal_complete_tables_layout X m0)s bo arr idx w ->evaluate(Assign Global(strlit "journal_n")(Const(n2w 0)),s)=(None,t) ->(withdrawal_complete_tables_layout X m0)t bo arr idx w.
Proof.
intros S Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
pose proof(proj1 S)as(hp&a&d&e&H&Al&Hi&_).
apply((complete_tables_across_journal_layout X m0)s _ bo arr idx w hp hp S H);try solve[exact Al|lia|reflexivity|intros;reflexivity].
- unfold Yn;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact H.
- intros k In;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst k;cbv[Yys List.map List.In]in In;intuition discriminate|reflexivity].
- intros x Old Away;reflexivity.
Qed.
Theorem withdrawal_iteration_complete_layout input ctxt s0 k out s t bo arr idx w rows j n lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yix4 start X ->reached QG.entry_call start Yaq out ->reached Yaq out withdrawal_iteration s -> (withdrawal_complete_tables_layout X m0)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(withdrawal_iteration,s)=(None,t) ->lower<=clock t ->(withdrawal_complete_tables_layout X m0)t bo arr idx w.
Proof.
intros D start XF Out Site W Order Lo Span Live Rows Iw U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YwI _ _ _ _ _ _ _ _ Site Run)as(raw&u&V&A1&B1& ->).
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(Yvy s _ _ _ _ 44 Rows Iw)in V;injection V as<-.
destruct(YwI _ _ _ _ _ _ _ _ A1 B1)as(amt&z&_&A2&B2& ->).
lazymatch type of B2 with evaluate(_,?YRx)=_=>set(b:=YRx)in*end.
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out A2))).
destruct(Ye6t _ _ _ _ _ _(strlit "u256_mul")_ _(proj1 Mb)ltac:(vm_compute;reflexivity)A2 B2)as(v&en&last&A3&L&B3&Mem&G&Dom&Byte&Exit&Clock).
destruct(Ya5 _ _ _ _ B3)as(mid&Credit&Rest).
assert(R:Ya en(strlit "w")(Yg1 rows(n2w j)44)).
{ unfold Ya;rewrite L;unfold b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(We:(withdrawal_complete_tables_layout X m0)en bo arr idx w)by(exact((complete_tables_same_layout X m0)bo arr idx w b en Mem G Dom Byte((complete_tables_at_frame_layout X m0)s b _ _ _ _ eq_refl W))).
assert(Cut:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest);change(lower<=clock z)in Time;lia).
assert(At:reached Yaq out withdraw_credit_call en)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(actual_complete_row_credit_layout input ctxt s0 k out en mid bo arr idx w rows j n lower D XF Out At We Order Lo Span Live R U P Credit Cut)as Mid.
destruct(Ya5 _ _ _ _ Rest)as(after&Clear&Inc).
pose proof(withdraw_reset_complete_layout mid after bo arr idx w Mid Clear)as Cl.
assert(F:Yj last=Yj after).
{ rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc;destruct(eval after _)as[val|]in Inc;[|discriminate Inc];destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as<-;reflexivity|discriminate Inc]. }
apply((complete_tables_at_frame_layout X m0)last _ _ _ _ _ Exit);exact((complete_tables_at_frame_layout X m0)after last _ _ _ _ F Cl).
Qed.
Theorem withdrawal_loop_complete_layout input ctxt s0 k out bo arr idx w rows n lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yix4 start X ->reached QG.entry_call start Yaq out ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->n<=2^32 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->forall s t j,reached Yaq out(While withdrawal_guard withdrawal_iteration)s -> (withdrawal_complete_tables_layout X m0)s bo arr idx w ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->j<=n ->evaluate(While withdrawal_guard withdrawal_iteration,s)=(None,t) ->lower<=clock t ->(withdrawal_complete_tables_layout X m0)t bo arr idx w.
Proof.
intros D start XF Out Order Lo Size Cap U P s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t j Site W Rows Iw Nw Bound Run Time;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s withdrawal_guard)as[[[flag]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On in Run;[|injection Run as<-;exact W].
assert(Nz:flag<>n2w 0)by(intro Eq;subst;discriminate On).
pose proof(Yc8l s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
destruct(evaluate(withdrawal_iteration,dec_clock s))as[[r|]mid]eqn:Body in Run.
- pose proof(YfU withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ Run)as Past.
pose proof(withdrawal_iteration_complete_layout input ctxt s0 k out(dec_clock s)mid bo arr idx w rows j n lower D XF Out Here((complete_tables_at_frame_layout X m0)s _ _ _ _ _ eq_refl W)Order Lo Size Live Rows Iw U P Body ltac:(lia))as Mid.
assert(L:clock mid<clock s)by(pose proof(evaluate_clock _ _ _ _ Body)as Cl;change(clock mid<=clock s-1)in Cl;lia).
pose proof(YhI(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock s)(n2w j)Iw)as Inc.
pose proof(YhI(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock s)(n2w n)Nw)as Count.
pose proof(YhI(strlit "wd")withdrawal_iteration 0 eq_refl(dec_clock s)rows Rows)as Array.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count,Array.
exact(IH(clock mid)L mid eq_refl t(j+1)(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz Tick Body(or_introl eq_refl)))Mid Array Inc Count ltac:(lia)Run Time).
Qed.
End CompleteRows.
End Qcmu.
Module QYJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag.
Import Parameters.
Import Qbd QG QaW.
Import SourceSemantics.
Import lemmas.
Import QZ Qan QeP.
Import alignment.
Import extra.
Import option.
Import Qcb Qas Qt5.
Import asm.
Import list.
Import alist.
Import Qc1 Qjp.
Import ffi.
Import QKL.
Import QXL QXC QX6.
Import QYm.
Import QNq QYB Qjp QYO QT4 QtR Qp1 QbY QeV QeP QdO Qab QdK Qe8 Qd5 QaQ QT Qag Qcb Qan QlG Qaf QJ QN QED Qat QiN QZ Qb9 Qas QG QbR QeF Qa9 Qae QaT Qd4 Qav QbV QcD QnY QkH Qr1 Qqh Qtp QYV QnM Qbd.
Import HostMemory.
Import QYf QPH.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
  Example output_after_state_init:YfA Yeg YcQm YP4 Yaq=false.
Proof. vm_compute;reflexivity. Qed.
Lemma Yix9 input ctxt s0 k out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->FLOOKUP(globals out)YaF=FLOOKUP(globals(YcC start))YaF.
Proof.
intros D start At.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_tail_dominance_checked as(Closed&Init&_).
destruct(Yfu _ _ _ Closed _ _ _ _ C Init output_after_state_init At)as(q&st&K&Reach&Sub).
pose proof(Yc7 Yeg _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct tail_keeps_nibble as(Kt&_).
rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)_ _ _ _(YN _ _ C _ _ Reach)Kt Sub)).
exact(Y3s input ctxt s0 k st D Reach).
Qed.
Example output_keeps_nibble:keeps_key YaF YsS Yaq=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma YixA input ctxt s0 k world X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Ya1 start world ->(forall b n,X b n ->w2n world<=w2n b) ->Yix4 start X.
Proof.
intros D start(Low&_&_&nib0&Nib0&Above)Over out p en nib b n Out Path Nib R.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)_ _ _ _(YN _ _ C _ _ Out)output_keeps_nibble Path)), (Yix9 input ctxt s0 k out D Out)in Nib.
change(FLOOKUP(globals(YcC start))YaF=Some(ValWord nib))in Nib;rewrite Nib0 in Nib;injection Nib as<-.
specialize(Over b n R);lia.
Qed.
Lemma YixB(start s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr c hp top:YbR s bo arr pl rows n bs c ->w2n bs<=w2n arr ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->YZL s t hp bs ->YdM start s bs arr ->exists world item,Yiwy start t bs arr hp top world item/\ forall b len,YV item b len ->w2n world<=w2n b.
Proof.
intros Cat Before H T Grow Dom Byte Name Keep(h&world&item&Ptr&Work&Cache&Place&Gap).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof Work as(Low&_).
pose proof(Yl7 s hp world item(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Low)Cache)as Fit.
pose proof Cache as(_& (_&Slot) &_&Room&Ready).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&End&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
exists world,item;split.
2:{ intros b len Seg;pose proof(Ydw s hp item b len Ready Seg);lia. }
refine(conj T(conj Work(conj _(conj _(conj _ _))))).
- refine(Yjd s t hp top world item Cache Grow Name Dom Byte _).
intros b len a Reg[L R];specialize(Fit b len Reg).
apply Keep;[lia|lia|].
destruct Reg as[(-> & ->)|Seg];[left;lia|destruct(Gap b len Seg)as[Early|[Late _]];lia].
- exists lo,hi;split;[exact Min|].
apply(Yr7 s t world bs lo hi(Yo item)Forest Eq Room).
specialize(Fit world 40(or_introl(conj eq_refl eq_refl))).
pose proof Cat as(_&_& (h&log&buf&items&r&H0&_&_&_&_&_&_&_&_&Bounds&_) &_).
unfold Yn in H0;rewrite H in H0;injection H0 as<-.
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl))).
intros a L R;apply Keep;lia.
- intros b len Seg;exact(proj2(proj2(Fit b len(or_intror Seg)))).
- intros b len Seg;destruct(Gap b len Seg)as[Early|[Late Sep]];[now left|right;split;[exact Late|]].
exact(YewX s t bs pl rows n bo arr c hp _ Cat H Dom Byte Keep Sep).
Qed.
Example credit_loop_keeps_world:keeps_key(strlit "ws")YmX(While withdrawal_guard withdrawal_iteration)=true.
Proof. vm_compute;reflexivity. Qed.
  End QYJ.
Module QWT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qaax QhX QED QbV QT QU QQ Qae QdY Qat Qau QaQ QaT.
Open Scope N_scope.
Import QasA QaZg QZ QaL Qaa QiN QcM QaE Qaby Qfu QcU QlN Qgo QcC QcH Qapu QuP.
  Definition YixC {F}(s:state 64 F)w:=YcB s(w_bs w).
Lemma YixD {F}(s:state 64 F)bo arr idx w hp:withdrawal_tables s bo arr idx w ->YixC s w ->Yn s hp ->exists a d e,YaT s hp(YnT(w_bt w)a) /\ Yeq s hp(Y0Y w bo arr)(Ycya w a d e).
Proof.
intros St(cap&r&H&Slot&R&W)Hp.
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
destruct St as(h&a&d&e&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bslot&_&_&_&_&_&Gr).
unfold Yn in H;rewrite Hp in H;injection H as<-.
assert(E:r=YnT(w_bt w)a).
{ refine(Ydw8 s hp hp r _(proj1 R)(YaQ s hp _(proj1(proj1 Gr _ ltac:(left;reflexivity))))_).
pose proof(proj2 Slot)as X;pose proof(proj2 Bslot)as Y;unfold Yl in X,Y;rewrite Y in X;injection X as X;symmetry;exact X. }
subst r;exists a,d,e;exact(conj R Gr).
Qed.
Theorem YixE {F} (s t:state 64 F)bo arr idx w dest key val ret:mapped s ->withdrawal_tables s bo arr idx w ->YixC s w -> (dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YixC t w.
Proof.
intros M State Linked Select L Bound T K V Run.
pose proof State as(hp&_&_&_&H&Al&Hi&_&_&_&_&_&_&_&_&_&_&_&Bgap&Bt&Lr&Lw&Ls&End&_&Bslot&_).
destruct(YixD s bo arr idx w hp State Linked H)as(a&d&e&R&Group).
pose proof(Yd3B s bo arr idx w hp State H)as Size.
destruct(Ye4h s t bo arr idx w dest key val ret hp a d e(Y0Y w bo arr)M State H Group ltac:(intros;assumption)Size Select L Bound T K V Run)as(next&a' &d' &e' &N&Aln&Span&G&Fm).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(OwnBs:Y0Y w bo arr(w_bs w)80)by(apply YcyZ;unfold header_segment;auto).
assert(SlotT:Yan t(w_bs w)72(w_bt w)).
{ destruct Bslot as(Dm&W);split;[rewrite Dom;exact Dm|].
unfold Yl in*;rewrite(Fm _ _ _ OwnBs);[exact W|].
destruct(Size _ _ OwnBs)as(_&_&Top);unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(classic(dest=w_bt w))as[->|Other].
- destruct(Yd5w s t hp(YnT(w_bt w)a)key _ ret R H Al Hi ltac:(cbn[Yaw Yo YnT];lia)M T K V Run)as[Same|(nodes&order&stop&P&_&Moved)].
+exists next,(YnT(w_bt w)a);split;[exact N|split;[exact SlotT|split;[exact(YrR t hp next _(proj1 Span)Same)|reflexivity]]].
+exists stop,(relocated_row(YnT(w_bt w)a)hp nodes order);split;[exact P|split;[exact SlotT|split;[exact Moved|reflexivity]]].
- assert(Keep:forall b n x,YV(YnT(w_bt w)a)b n ->YD b n x ->memory t x=memory s x).
{ assert(Query:forall cell,YcI key 20 cell ->exists b n,Y0Y w bo arr b n/\YD b n cell)by exact(Yd3C w bo arr key L Bound).
assert(Work:forall target others,Yo target=dest ->Yaw target=20 -> (forall q,List.In q others ->Yo target<>Yo q) -> (forall q,List.In q(target::others) ->List.In q(Ycya w a d e)) ->List.In(YnT(w_bt w)a)others ->forall b n x,YV(YnT(w_bt w)a)b n ->YD b n x ->memory t x=memory s x).
{ intros target others Addr Bytes Diff Included Here b n x Seg C.
destruct(YcUd s t hp(Y0Y w bo arr)target others key val ret(Ycxz _ _ _ _ _ Included Group)Diff Size ltac:(rewrite Bytes;intros cell Read;destruct(Query cell Read)as(q&z&O&Cq);exists q,z;split;[left;exact O|exact Cq])ltac:(rewrite Bytes;pose proof(w2n_lt(w_bs w));lia)H Al Hi M ltac:(rewrite Addr;exact T)K V Run)as(_&_&_&_&_&_&Frame).
apply(Frame b n x);[right;exists(YnT(w_bt w)a);exact(conj Here Seg)|exact C]. }
destruct Select as[Bad|[->| ->]];[contradiction| |].
- refine(Work(YnT(w_rd w)d)[YnT(w_bt w)a;YnT(w_wr w)e]eq_refl eq_refl ltac:(withdrawal_suffix_diff)ltac:(suffix_members)ltac:(left;reflexivity)).
- refine(Work(YnT(w_wr w)e)[YnT(w_bt w)a;YnT(w_rd w)d]eq_refl eq_refl ltac:(withdrawal_suffix_diff)ltac:(suffix_members)ltac:(left;reflexivity)). }
exists next,(YnT(w_bt w)a);split;[exact N|split;[exact SlotT|split;[|reflexivity]]].
exact(YrR t hp next _(proj1 Span)(Yfc s t hp _ R Dom Byte Keep)).
Qed.
  Theorem YixF {F} (s t:state 64 F)w bo arr idx hp next:withdrawal_tables s bo arr idx w ->YixC s w ->Yn s hp ->Yn t next ->w2n hp<=w2n next ->memaddrs t=memaddrs s ->be t=be s -> (forall x,w2n(w_bs w)<=w2n x ->w2n x+8<=w2n hp ->~(w2n(w_log w)<=w2n x<w2n(w_log w)+YP) ->memory t x=memory s x) ->YixC t w.
Proof.
intros State Linked Hp Next Grow D B Frame.
destruct(YixD s bo arr idx w hp State Linked Hp)as(a&d&e&R&Group).
pose proof State as(h&_&_&_&H&Al&Hi&_&_&_&_&_&_&_&_&_&_&_&Bgap&Bt&Lr&Lw&Ls&End&_&Bslot&_&_&_&_&Sep&_).
unfold Yn in H;rewrite Hp in H;injection H as<-.
exists next,(YnT(w_bt w)a);split;[exact Next|split;[|split;[|reflexivity]]].
- destruct Bslot as(Dm&W);split;[rewrite D;exact Dm|].
assert(Off:w2n(w_bs w+n2w 72)%w=w2n(w_bs w)+72)by(apply Yq;pose proof(w2n_lt hp);lia).
unfold Yl in*;rewrite Frame;[exact W|rewrite Off;lia|rewrite Off;lia|].
rewrite Off;pose proof(Sep(w_log w)YP ltac:(unfold journal_output_regions;auto 8))as X;unfold YU in X;lia.
- refine(YrR t hp next _ Grow(Yfc s t hp _ R D B _)).
intros b n x Seg(Lo&Up).
pose proof(proj1 Group(YnT(w_bt w)a)ltac:(left;reflexivity))as(Ready&Away).
destruct(Ydw s hp _ b n Ready Seg)as(Low&Top);cbn[Yo YnT]in Low.
pose proof(Away(w_log w)YP b n ltac:(unfold Y0Y,YcyU,journal_output_regions;auto 8)Seg)as X.
unfold YU in X;apply Frame;lia.
Qed.
End QWT.
Module Qcmv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QaNv QNn QaNw Qnb QaNx QaNz QPX Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN Qaaw Qaax QlH Qac QEC QaA Qgo QWT.
Theorem YixG {F} (s t:state 64 F)bo arr idx w dest key val ret:mapped s ->withdrawal_tables s bo arr idx w ->YixC s w ->(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->YixC t w.
Proof.
intros M State Passive Dest Lo Bound T K V Run.
pose proof State as(hp&a&d&e&H&_&Hi&_&J&Cap&_&_&_&_&Past&_).
destruct(Y2i(Yh guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&n&Site&Call&Frame&Clock&Te&Ke&Ve&Al&Span&_&G&D&B&Write).
assert(Gl:Y6N s en).
{ intros k Mem;rewrite G;cbn[Yys List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:Yn en next)by(unfold Yn;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yd3A s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(YixF s en w bo arr idx hp next State Passive H Hn(proj1 Span)D B(fun x _ R Away=>Write x R Away))as Entry.
pose proof(YixE en fin bo arr idx w dest key val rv(path_mapped _ _ _ _ M Site)In Entry Dest Lo Bound Te Ke Ve Call)as Out.
exact(Yov fin t(w_bs w)Frame Out).
Qed.
Lemma YixH {F} (s t:state 64 F)bo arr idx w f key v addr val:mapped s ->withdrawal_tables s bo arr idx w ->YixC s w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YGm f key v,s)=(None,t) ->YixC t w.
Proof.
intros M W Pass Lo End K V Run;pose proof W as(hp&a&d&e&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&_&_&_&_&_&_&_&_&Bslot&Rd&Wr&_).
assert(Dst:eval s(YGo f)=Some(ValWord(YLO w f)))by(destruct f;first[eapply YEi;[exact Bs|exact Bslot]|eapply YEi;[exact Ts|exact Rd]|eapply YEi;[exact Ts|exact Wr]]).
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YGo f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(Yd3S bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:YLO w f=w_bt w \/YLO w f=w_rd w \/YLO w f=w_wr w)by(destruct f;cbn;auto).
assert(PassEn:YixC en w)by(exact(Yov s en(w_bs w)eq_refl Pass)).
refine(Yov z(set_locals(locals s)z)(w_bs w)eq_refl _);destruct f;first[exact(YixE en z bo arr idx w _ addr val rv M S PassEn D Lo End eq_refl eq_refl eq_refl Body)|exact(YixG en z bo arr idx w _ addr val rv M S PassEn D Lo End eq_refl eq_refl eq_refl Body)].
Qed.
End Qcmv.
Module Qcmw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import QaB Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QaNv QNn QaNw Qnb QaNx QaNz QPX Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN Qaaw Qaax Qab1 Qab3 QEC QaY QRR Q3u Qab2 Qbf QbC Qic QbP7 QbP8 QbPA QbPD Qas Qgo QWT Qcmv.
Section PassiveCommit.
Definition withdrawal_complete_tables_layout {F}(s:state 64 F)bo arr idx w:=withdrawal_tables s bo arr idx w/\YixC s w.
Lemma complete_tables_at_frame_layout {F}(s t:state 64 F)bo arr idx w:Yj t=Yj s ->withdrawal_complete_tables_layout s bo arr idx w ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros E(S&L);split;[change(withdrawal_tables(Yj t)bo arr idx w);rewrite E;exact S|exact(Yov s t(w_bs w)E L)]. Qed.
Lemma complete_tables_same_layout {F} bo arr idx w:@Yd3R F(fun s=>withdrawal_complete_tables_layout s bo arr idx w).
Proof.
intros s t Mem G D B(St&Pass);split;[exact(Yd3S bo arr idx w s t Mem G D B St)|].
pose proof St as St0.
destruct St as(hp&a&d&e&H&Rest);assert(Ht:Yn t hp)by(unfold Yn;now rewrite G).
exact(YixF s t w bo arr idx hp hp St0 Pass H Ht(N.le_refl _)D B(fun x _ _ _=>f_equal(fun m=>m x)Mem)).
Qed.
Lemma write_complete_return_layout {F}(s t:state 64 F)bo arr idx w f key v addr val:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YGm f key v,s)=(None,t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M(W&P)L H K V Run;split;[exact(Yd3V s t bo arr idx w f key v addr val M W L H K V Run)|exact(YixH s t bo arr idx w f key v addr val M W P L H K V Run)].
Qed.
Lemma set_account_complete_layout {F}(s t:state 64 F)bo arr idx w addr val ret:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->evaluate(Yh guestFn_set_account,s)=(Some(panSem.Return ret),t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M W Lo Hi A V Run;destruct(YaG(YGm TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a")))_ s t ret eq_refl Run)as(u&Call&End).
apply(complete_tables_at_frame_layout u t _ _ _ _(Ykz _ _ _ _ End));exact(write_complete_return_layout s u bo arr idx w TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a"))addr val M W Lo Hi A V Call).
Qed.
Lemma set_account_call_complete_layout {F}(s t:state 64 F)bo arr idx w addr val e1 e2:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->evaluate(YBA(strlit "set_account")[e1;e2],s)=(None,t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M W Lo Hi A V Run;destruct(Yd3X s t(strlit "set_account")e1 e2(Yh guestFn_set_account)addr val(proj1 M)ltac:(vm_compute;reflexivity)A V Run)as(en&fin&rv&E&K&Va&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
exact(complete_tables_at_frame_layout fin t _ _ _ _ Exit(set_account_complete_layout en fin bo arr idx w addr val rv Me(complete_tables_at_frame_layout s en _ _ _ _ Entry W)Lo Hi K Va E)).
Qed.
Lemma withdraw_empty_complete_layout {F}(s t:state 64 F)bo arr idx w ret:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->evaluate(Yh guestFn_destroy_storage,s)=(Some(panSem.Return ret),t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M S Run;pose proof(YSH s t ret M(Yd3Q _ _ _ _ _(proj1 S))Run)as Data;injection Data as Mem Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);exact(complete_tables_same_layout bo arr idx w s t Mem Gl D B S).
Qed.
Lemma withdrawal_destroy_complete_layout {F}(s t:state 64 F)bo arr idx w addr ret:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_destroy_account,s)=(Some(panSem.Return ret),t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M S Lo Hi A Run.
destruct(YaG(YBA(strlit "destroy_storage")[Var Local(strlit "addr")])_ s t ret eq_refl Run)as(u&Clear&Rest).
destruct(Yd3W s u(strlit "destroy_storage") (Var Local(strlit "addr")) (strlit "addr")(Yh guestFn_destroy_storage)addr(proj1 M)ltac:(vm_compute;reflexivity)A Clear)as(en&fin&v&E&Key&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
pose proof(complete_tables_at_frame_layout fin u _ _ _ _ Exit(withdraw_empty_complete_layout en fin bo arr idx w v Me(complete_tables_at_frame_layout s en _ _ _ _ Entry S)E))as U.
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yil _ _ _ _ Clear);exact A).
destruct(YaG(YBA(strlit "set_account")[Var Local(strlit "addr");Const(n2w 1)])_ u t ret eq_refl Rest)as(z&SetIt&End).
apply(complete_tables_at_frame_layout z t _ _ _ _(Ykz _ _ _ _ End));exact(set_account_call_complete_layout u z bo arr idx w addr(n2w 1)(Var Local(strlit "addr"))(Const(n2w 1)) (YI _ _ _ _ Clear M)U Lo Hi Ku eq_refl SetIt).
Qed.
Theorem withdrawal_commit_complete_layout {F}(s t:state 64 F)bo arr idx w addr val ret:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->evaluate(Yh guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M S Lo Hi A V Run;destruct(YaG(YBA(strlit "set_account")[Var Local(strlit "addr");Var Local(strlit "a")])_ s t ret eq_refl Run)as(u&Write&Rest).
pose proof(set_account_call_complete_layout s u bo arr idx w addr val(Var Local(strlit "addr"))(Var Local(strlit "a"))M S Lo Hi A V Write)as U.
pose proof(YI _ _ _ _ Write M)as Mu.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yil _ _ _ _ Write);exact A).
destruct(Ybd _ _ _ _ _ _ _ _ Rest)as(vs&pc&ls&sh&v&mid&last&Args&L&Call&Tail& ->).
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 Mu)Call)as Data end.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D&_&B&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Up:withdrawal_complete_tables_layout b bo arr idx w)by(exact(complete_tables_same_layout bo arr idx w u b Mem G D B U)).
assert(Ab:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Au).
assert(Mb:mapped b)by(exact(YI _ _ _ _ Call Mu)).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(YaG p q b last ret eq_refl Tail)as(z&Test&End)end.
refine(complete_tables_at_frame_layout last(QaC.YcX u last(strlit "e"))bo arr idx w eq_refl _);apply(complete_tables_at_frame_layout z last _ _ _ _(Ykz _ _ _ _ End)).
destruct(YrC _ _ _ _ Test)as[(bit&_&_&Destroy)| ->];[|exact Up].
destruct(Yd3W b z(strlit "destroy_account") (Var Local(strlit "addr")) (strlit "addr")(Yh guestFn_destroy_account)addr(proj1 Mb)ltac:(vm_compute;reflexivity)Ab Destroy)as(en&fin&v0&E&Addr&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mb).
exact(complete_tables_at_frame_layout fin z _ _ _ _ Exit(withdrawal_destroy_complete_layout en fin bo arr idx w addr v0 Me(complete_tables_at_frame_layout b en _ _ _ _ Entry Up)Lo Hi Addr E)).
Qed.
End PassiveCommit.
End Qcmw.
Module Qcmx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QaT Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Qag.
Import Parameters.
Import alignment.
Import QaX Qc7.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QaNv QNn QaNw Qnb QaNx QaNz QPX Qai Qaf QG Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY Qag QhX QiN Qaaw Qaax Qab1 QEC QRR Qab2 Qc7 Qcw QhW Qh9.
Import SourceSemantics.
Import Qc1.
Example witness_withdrawal_globals:forallb(fun k=>forallb(Qag.entry_ok k Yr6)(functions guestAst)&&keeps_key k Yr6 after_block_read)Yys=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst Yi.
Import QWT.
Theorem YixI input ctxt s0 k en last bo arr idx w nib lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->withdrawal_tables en bo arr idx w ->YixC en w ->w2n(w_bs w)<=w2n bo ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n(w_bs w) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YixC last w.
Proof.
intros D start At St Linked Order Nib Nlo U P Run Time.
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D);pose proof(YN _ _ Code _ _ At)as C.
pose proof St as(hp&a&d&e&Hp&Al&Hi&Sk&J&Cap&Bs&Ts&Low&Key&Past&Gap&Fit&Floor&_).
destruct(Yie after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YixF en last w bo arr idx hp next St Linked Hp H(proj1 Span)Dom Byte).
intros x L R _;apply(YkW en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi R Nib);try assumption;lia.
Qed.
End Qcmx.
Module Qcmy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qae Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import Qbj.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 Qan QaNv QNn QaNw Qnb QaNx QaNz QPX QG Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN Qaaw Qaax Qac Qab1 QEC Qbj QRR Qab2 QhB Qaq Qci Qex.
Import SourceSemantics.
Import Qu2 QDE QWT.
Theorem YixJ {F} (start s t:state 64 F)bo arr idx w:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yg7 s ->withdrawal_tables s bo arr idx w ->YixC s w ->evaluate(Yg7,s)=(None,t) ->YixC t w.
Proof.
intros M Base Site St Pass Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof St as(hp&a&d&e&Hp&Al&Hi&Sk&J&Cap&Bs&Ts&Low&Key&Past&Gap&Fit&Floor&Bgap&Btend&Lr&Lw&Ls&End&_).
assert(Range:YgZ s).
{ exists hp;split;[exact Hp|unfold Yt2;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(YxZ QG.entry_call start 0(proj1 M)Base(Yxd start M Base)(Yg7,s)Site eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(next&Pt&_&Top&Align).
destruct(Ydh s t(Some(strlit "a"))(strlit "acct_empty")[]Run)as(pc&ls&rt&rv&z& (vs&Args&Look&Nz) &Body&Frame&L).
rewrite(proj1 Ms)in Look;destruct(YbWM(w2n hp)(strlit "acct_empty")eq_refl vs pc ls rt Look(dec_clock s)z _ Ms ltac:(exists hp;split;[exact Hp|lia])Body)as(other&Pn&Size&Bound).
assert(Pt':Yn t other)by(change(Yn(Yj t)other);rewrite Frame;exact Pn).
unfold Yn in Pt';rewrite Pt in Pt';injection Pt' as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YixF s t w bo arr idx hp next St Pass Hp Pt Size Dom Byte).
intros x _ Old _;apply(YcbN s t hp Ms Hp Hi Run);lia.
Qed.
End Qcmy.
Module Qcmz.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QeO QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import QaB.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qc7.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 Qan QaNv QNn QaNw Qnb QaNx QaNz QPX Qai QG Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN Qaaw Qaax Qac Qab1 QEC QaY QRR Qab2 Qic QHD Qkt Qc7 QaU QY.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation keyexp:=(Var Local(strlit "addr"):exp 64).
Local Abbreviation one:=(Const(n2w 1):exp 64).
Import SourceSemantics.
Import QmK QyJ Qb9 Qah.
Local Opaque guestAst Yi.
Import Qcmw QbPI QbP8 Qcmx Qcmy.
Section Lift.
Lemma withdraw_record_passive_layout {F}(s t:state 64 F)bo arr idx w addr rv:mapped s ->(withdrawal_complete_tables_layout)s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->(withdrawal_complete_tables_layout)t bo arr idx w.
Proof.
intros M W Lo Hi A Run;destruct(YaG(YGm BlockRead keyexp one)_ s t rv eq_refl Run)as(u&SetIt&End).
apply((complete_tables_at_frame_layout)u t _ _ _ _(Ykz _ _ _ _ End));exact((write_complete_return_layout)s u bo arr idx w BlockRead keyexp one addr(n2w 1)M W Lo Hi A eq_refl SetIt).
Qed.
Theorem withdraw_optional_complete_layout {F}(s t:state 64 F)bo arr idx w addr rv:mapped s ->(withdrawal_complete_tables_layout)s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr -> (forall en last v,reached opt s after_block_read en ->(withdrawal_complete_tables_layout)en bo arr idx w ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->(withdrawal_complete_tables_layout)last bo arr idx w) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->(withdrawal_complete_tables_layout)t bo arr idx w.
Proof.
intros M W Lo Hi A Witness Run.
destruct(YaG(Yep 8 "addr")_ s t rv eq_refl Run)as(u&Mark&Tail).
pose proof((write_complete_return_layout)s u bo arr idx w TransactionRead keyexp one addr(n2w 1)M W Lo Hi A eq_refl Mark)as U.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yil _ _ _ _ Mark);exact A).
assert(Here:reached opt s(Yoe opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YI _ _ _ _ Mark M)as Mu.
destruct(Yd3a _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m&z&fin&v&Frame&Key&Again&Block&Rest&Final)].
- exact((complete_tables_at_frame_layout)u t _ _ _ _ Frame U).
- assert(Mm:mapped m)by(change(mapped(Yj m));rewrite Frame;exact Mu).
pose proof((write_complete_return_layout)m z bo arr idx w TransactionRead keyexp one addr(n2w 1)Mm((complete_tables_at_frame_layout)u m _ _ _ _ Frame U)Lo Hi Key eq_refl Again)as Zt.
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(Yil _ _ _ _ Again);exact Key).
pose proof(YI _ _ _ _ Again Mm)as Mz.
destruct(YqK _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en&f&before&last&r&Site&Entry&Ae&Record&Exit&Ab&Visit&End&Last)].
+exact((complete_tables_at_frame_layout)z t _ _ _ _(eq_trans Final Same)Zt).
+assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mz).
pose proof(withdraw_record_passive_layout en f bo arr idx w addr r Me((complete_tables_at_frame_layout)z en _ _ _ _ Entry Zt)Lo Hi Ae Record)as Ft.
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,End in Time.
exact((complete_tables_at_frame_layout)last t _ _ _ _(eq_trans Final Last)(Witness before last v Visit((complete_tables_at_frame_layout)f before _ _ _ _ Exit Ft)End Time)).
Qed.
Theorem output_withdrawal_optional_complete_layout input ctxt s0 k out s t bo arr idx w addr lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_get_account_optional)s -> (withdrawal_complete_tables_layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(withdrawal_complete_tables_layout)t bo arr idx w.
Proof.
intros D start Out Site St Order Lo Hi A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
apply(withdraw_optional_complete_layout s t bo arr idx w addr rv(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))St Lo Hi A);[|exact Run].
intros en last v Here W End Ct;pose proof(reached_trans _ _ _ _ _ _ Site Here)as Visit.
destruct(YGE input ctxt s0 k out _ en D Out Visit)as(bs&nib&B&Nib&Above).
pose proof(proj1 W)as(hp&a&d&e&H&Al&Top&Sk&J&Cap&Bs&_);rewrite Bs in B;injection B as<-.
split;[exact(Yd3b input ctxt s0 k en last bo arr idx w nib lower v D(reached_trans _ _ _ _ _ _ Out Visit)(proj1 W)Order Nib Above U P End ltac:(lia))|].
assert(Floor':w2n YG<=w2n(w_bs w))by(destruct(proj1 W)as(h&aa&dd&ee&_&_&_&_&_&_&_&_&_&_&_&_&_&Floor&_);exact Floor).
exact(YixI input ctxt s0 k en last bo arr idx w nib lower v D(reached_trans _ _ _ _ _ _ Out Visit)(proj1 W)(proj2 W)Order Nib Above U P End ltac:(lia)).
Qed.
End Lift.
End Qcmz.
Module Qcn0.
Import QbPH Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import QaB.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QaNv QNn QaNw Qnb QaNx QaNz QPX Qai QG Qaw Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN Qaaw Qaax Qac Qab1 QEC QRR Qab2 QbC Qic QY.
Import SourceSemantics.
Import QmK Qb9 Qah.
Local Opaque guestAst Yi.
Import Qcmz QIp Qu2 Qfv QbPK Qcmw QbP8 QavV Qcmx Qcmy.
Section Complete.
Theorem output_withdrawal_account_complete_layout input ctxt s0 k out s t bo arr idx w addr lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_get_account)s -> (withdrawal_complete_tables_layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(withdrawal_complete_tables_layout)t bo arr idx w.
Proof.
intros D start Out Site W Order Lo Hi A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
rewrite YxI in Run,Site.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Z:(withdrawal_complete_tables_layout)z bo arr idx w).
{ apply((output_withdrawal_optional_complete_layout)input ctxt s0 k out en z bo arr idx w addr lower v D Out Here((complete_tables_at_frame_layout)s en _ _ _ _ eq_refl W)Order Lo Hi eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof((complete_tables_at_frame_layout)z b _ _ _ _ eq_refl Z)as B.
destruct(YaG(If YrW Yg7 Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
apply((complete_tables_at_frame_layout)mid t _ _ _ _(eq_trans Exit(Ykz _ _ _ _ End))).
destruct(YrC _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact B].
assert(E:reached Yaq out Yg7 b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ Yg7 Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
split;[exact(Ye6X start b mid bo arr idx w M(Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Out E)(proj1 B)Call)|].
exact(YixJ start b mid bo arr idx w M(Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Out E)(proj1 B)(proj2 B)Call).
Qed.
End Complete.
End Qcn0.
Module Qcn1.
Import Qas.
Import alist.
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
Import Qagq Qbf QaB QT Qaaz QU QQ Qac QJ Qab Qfv Qbj QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import Qagr Qcn0 Qcmw QbP8 Qaaw QhX QED Qai QG Qb9 Qah QiN QRR QEC QaO Qic QWT.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Lemma YixK {F}(s:state 64 F)ls bo arr idx w:withdrawal_complete_tables_layout s bo arr idx w ->withdrawal_complete_tables_layout(set_locals ls(dec_clock s))bo arr idx w.
Proof. exact(complete_tables_at_frame_layout s(set_locals ls(dec_clock s))bo arr idx w eq_refl). Qed.
Section Complete.
Lemma complete_tables_across_journal_layout {F}(s t:state 64 F)bo arr idx w hp next:withdrawal_complete_tables_layout s bo arr idx w ->Yn s hp ->Yn t next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yy ->Y6N s t ->memaddrs t=memaddrs s ->be t=be s ->Yy8 s t hp(w_log w) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros(St&Pass)H N A Span Gl D B W;split;[exact(Yd3A s t bo arr idx w hp next St H N A Span Gl D B W)|exact(YixF s t w bo arr idx hp next St Pass H N(proj1 Span)D B(fun x _ R Away=>W x R Away))].
Qed.
Theorem output_withdrawal_credit_complete_layout input ctxt s0 k out s t bo arr idx w addr lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out credit_body s -> (withdrawal_complete_tables_layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(withdrawal_complete_tables_layout)t bo arr idx w.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&ret&z&fin&A&L&Enter&Look&Next&Rest&End&Cfin).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in A;cbn[extra.OPT_MMAP eval]in A;unfold Ya in Akey;rewrite Akey in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
change(evaluate(Yd3J,b)=(Some(panSem.Return rv),fin))in Rest.
change(reached Yaq out Yd3J b)in Next.
assert(Zs:(withdrawal_complete_tables_layout)z bo arr idx w).
{ apply((output_withdrawal_account_complete_layout)input ctxt s0 k out _ z bo arr idx w addr lower ret D Out Enter(YixK s _ bo arr idx w Input)Order Lo HiKey eq_refl U P Look).
pose proof(evaluate_clock _ _ _ _ Rest)as Cl;change(clock fin<=clock z)in Cl;lia. }
pose proof((complete_tables_at_frame_layout)z b _ _ _ _ eq_refl Zs)as State.
pose proof(proj1 State)as(hp&Ye6r&read_arrays&write_arrays&H&Al&Hi&_).
destruct(YaG Y03 YZJ b fin rv eq_refl Rest)as(u&Copy&Add).
pose proof(path_mapped _ _ _ _ Mo Next)as Mb.
destruct(YdUJ b u hp Mb H Hi Copy)as(Ac&Range&Fr).
assert(AtU:reached Yaq out YZJ u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(Yfw _ _ _ _ _ _ _ _ _ _ AtU Add)as(args&add&l&sh&nb&sum&post&Args&Lk&SumAt&Plus&St&Rem&Finish&Cpost).
pose proof(YUQ _ _ _ _ _ u fin rv args add l sh nb sum Add Args Lk Plus)as Shape.
pose proof(path_mapped _ _ _ _ Mo AtU)as Mu;rewrite(proj1 Mu)in Lk.
lazymatch type of Plus with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "u256_add")ltac:(vm_compute;reflexivity)args add l sh Lk en sum _(proj1 Mu)Plus)as Data end.
lazymatch type of Rem with evaluate(_,?en)=_=>set(st:=en)in*end.
assert(Word:Ya st(strlit "a")hp)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ac).
assert(Nb:FLOOKUP(locals st)(strlit "nb")=Some nb)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaG(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))Ywk st post rv eq_refl Rem)as(mid&StoreRun&After).
assert(AtMid:reached Yaq out Ywk mid)by(eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]).
destruct(Yd3L st mid hp nb Word Nb Shape ltac:(pose proof(w2n_lt(Yac hp(n2w 56)));lia)StoreRun)as(Gm&Keep).
assert(Fm:YdUH b mid hp(Yac hp(n2w 56))).
{ destruct Fr as(G&W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b|+(strlit "heap_ptr",ValWord(Yac hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du&_&Bu&_);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds&_&Bs&_);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm&_&Bm&_).
assert(Sm:(withdrawal_complete_tables_layout)mid bo arr idx w).
{ destruct Fm as(G&Old);apply(complete_tables_across_journal_layout b mid bo arr idx w hp(Yac hp(n2w 56))State H).
- unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity.
- unfold Yac;apply aligned_align.
- lia.
- intros key In;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst key;cbv[Yys List.map List.In]in In;intuition discriminate|reflexivity].
- rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du.
- rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu.
- intros x Before _;exact(Old x Before). }
assert(Kb:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Akey).
destruct(Ydh b u(Some(strlit "a"))(strlit "acct_copy")_ Copy)as(pc0&ls0&rt0&val0&f0&_&_&_&Loc).
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite Loc;cbn[YFM];rewrite FLOOKUP_UPDATE;exact Kb).
assert(Ks:Ya st(strlit "addr")addr)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ku).
pose proof(proj1(Ybr _ _ _ _ StoreRun))as Lmid.
destruct(YaG(YBA(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")])_ mid post rv eq_refl After)as(n&Commit&R).
pose proof(path_mapped _ _ _ _ Mo AtMid)as Mm.
destruct(Yd3X mid n(strlit "modify_state_commit")(Var Local(strlit "addr"))(Var Local(strlit "a"))commit_body addr hp(proj1 Mm)ltac:(vm_compute;reflexivity)ltac:(cbn[eval];rewrite Lmid;exact Ks)ltac:(cbn[eval];rewrite Lmid;exact Word)Commit)as(en&f&v&Ev&K&Val&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mm).
exact((complete_tables_at_frame_layout)f t _ _ _ _(eq_trans End(eq_trans Finish(eq_trans(Ykz _ _ _ _ R)Exit)))((withdrawal_commit_complete_layout)en f bo arr idx w addr hp v Me((complete_tables_at_frame_layout)mid en _ _ _ _ Entry Sm)Lo HiKey K Val Ev)).
Qed.
End Complete.
End Qcn1.
Module QYg.
Import alist.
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
Import QT QU QQ Qac Qaf QJ Qab QN Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import Qcmw QbP8 QhX QED Qai QG Qaf Qb9 Qah QaA QiN QRR QEC.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qcn1 QbPN Qasy QhC Qk6 QaZ Qdo QaM QaIw Qd0 QY.
Local Lemma credit_call_clock {F} f args(s t:state 64 F):evaluate(Call(Some(None,None))f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]in E;[|discriminate].
destruct(lookup_code(code s)f vs)as[[p[ls sh]]|]in E;[|discriminate].
rewrite Z in E;discriminate.
Qed.
Section CompleteRows.
Theorem actual_complete_row_credit_layout input ctxt s0 k out s t bo arr idx w rows j count lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out withdraw_credit_call s -> (withdrawal_complete_tables_layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->Ya s(strlit "w")(Yg1 rows(n2w j)44) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(withdraw_credit_call,s)=(None,t) ->lower<=clock t ->(withdrawal_complete_tables_layout)t bo arr idx w.
Proof.
intros D start Out Site State Order Lo Size Active Row U P Run Time.
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=Yi)by(exact(YN _ _ Code _ _(reached_trans _ _ _ _ _ _ Out Site))).
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&v&z&Args&L&Body&_& ->).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(Ybj s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Path:reached Yaq out credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,YBA;apply called_run with(rt:=One);exists[ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact(credit_call_clock _ _ _ _ Run)]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin&End).
lazymatch goal with|- withdrawal_complete_tables_layout ?g _ _ _ _=>refine(complete_tables_at_frame_layout z g bo arr idx w eq_refl _)end;exact((output_withdrawal_credit_complete_layout)input ctxt s0 k out en z bo arr idx w addr lower v D Out Path((complete_tables_at_frame_layout)s en _ _ _ _ eq_refl State)Order Begin End eq_refl U P Body Time).
Qed.
Lemma withdraw_reset_complete_layout {F}(s t:state 64 F)bo arr idx w: (withdrawal_complete_tables_layout)s bo arr idx w ->evaluate(Assign Global(strlit "journal_n")(Const(n2w 0)),s)=(None,t) ->(withdrawal_complete_tables_layout)t bo arr idx w.
Proof.
intros S Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
pose proof(proj1 S)as(hp&a&d&e&H&Al&Hi&_).
apply((complete_tables_across_journal_layout)s _ bo arr idx w hp hp S H);try solve[exact Al|lia|reflexivity|intros;reflexivity].
- unfold Yn;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact H.
- intros k In;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst k;cbv[Yys List.map List.In]in In;intuition discriminate|reflexivity].
- intros x Old Away;reflexivity.
Qed.
Theorem withdrawal_iteration_complete_layout input ctxt s0 k out s t bo arr idx w rows j n lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out withdrawal_iteration s -> (withdrawal_complete_tables_layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(withdrawal_iteration,s)=(None,t) ->lower<=clock t ->(withdrawal_complete_tables_layout)t bo arr idx w.
Proof.
intros D start Out Site W Order Lo Span Live Rows Iw U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YwI _ _ _ _ _ _ _ _ Site Run)as(raw&u&V&A1&B1& ->).
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(Yvy s _ _ _ _ 44 Rows Iw)in V;injection V as<-.
destruct(YwI _ _ _ _ _ _ _ _ A1 B1)as(amt&z&_&A2&B2& ->).
lazymatch type of B2 with evaluate(_,?YRx)=_=>set(b:=YRx)in*end.
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out A2))).
destruct(Ye6t _ _ _ _ _ _(strlit "u256_mul")_ _(proj1 Mb)ltac:(vm_compute;reflexivity)A2 B2)as(v&en&last&A3&L&B3&Mem&G&Dom&Byte&Exit&Clock).
destruct(Ya5 _ _ _ _ B3)as(mid&Credit&Rest).
assert(R:Ya en(strlit "w")(Yg1 rows(n2w j)44)).
{ unfold Ya;rewrite L;unfold b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(We:(withdrawal_complete_tables_layout)en bo arr idx w)by(exact((complete_tables_same_layout)bo arr idx w b en Mem G Dom Byte((complete_tables_at_frame_layout)s b _ _ _ _ eq_refl W))).
assert(Cut:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest);change(lower<=clock z)in Time;lia).
assert(At:reached Yaq out withdraw_credit_call en)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(actual_complete_row_credit_layout input ctxt s0 k out en mid bo arr idx w rows j n lower D Out At We Order Lo Span Live R U P Credit Cut)as Mid.
destruct(Ya5 _ _ _ _ Rest)as(after&Clear&Inc).
pose proof(withdraw_reset_complete_layout mid after bo arr idx w Mid Clear)as Cl.
assert(F:Yj last=Yj after).
{ rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc;destruct(eval after _)as[val|]in Inc;[|discriminate Inc];destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as<-;reflexivity|discriminate Inc]. }
lazymatch goal with|- withdrawal_complete_tables_layout ?g _ _ _ _=>refine(complete_tables_at_frame_layout last g bo arr idx w Exit _)end;exact((complete_tables_at_frame_layout)after last _ _ _ _ F Cl).
Qed.
Theorem withdrawal_loop_complete_layout input ctxt s0 k out bo arr idx w rows n lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->n<=2^32 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->forall s t j,reached Yaq out(While withdrawal_guard withdrawal_iteration)s -> (withdrawal_complete_tables_layout)s bo arr idx w ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->j<=n ->evaluate(While withdrawal_guard withdrawal_iteration,s)=(None,t) ->lower<=clock t ->(withdrawal_complete_tables_layout)t bo arr idx w.
Proof.
intros D start Out Order Lo Size Cap U P s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t j Site W Rows Iw Nw Bound Run Time;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s withdrawal_guard)as[[[flag]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On in Run;[|injection Run as<-;exact W].
assert(Nz:flag<>n2w 0)by(intro Eq;subst;discriminate On).
pose proof(Yc8l s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
destruct(evaluate(withdrawal_iteration,dec_clock s))as[[r|]mid]eqn:Body in Run.
- pose proof(YfU withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ Run)as Past.
pose proof(withdrawal_iteration_complete_layout input ctxt s0 k out(dec_clock s)mid bo arr idx w rows j n lower D Out Here((complete_tables_at_frame_layout)s(dec_clock s)bo arr idx w eq_refl W)Order Lo Size Live Rows Iw U P Body ltac:(lia))as Mid.
assert(L:clock mid<clock s)by(pose proof(evaluate_clock _ _ _ _ Body)as Cl;change(clock mid<=clock s-1)in Cl;lia).
pose proof(YhI(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock s)(n2w j)Iw)as Inc.
pose proof(YhI(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock s)(n2w n)Nw)as Count.
pose proof(YhI(strlit "wd")withdrawal_iteration 0 eq_refl(dec_clock s)rows Rows)as Array.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count,Array.
exact(IH(clock mid)L mid eq_refl t(j+1)(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz Tick Body(or_introl eq_refl)))Mid Array Inc Count ltac:(lia)Run Time).
Qed.
End CompleteRows.
End QYg.
Module QUL.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import QZ Qan QeP.
Import alignment.
Import extra.
Import option.
Import Qas Qt5.
Import asm.
Import list.
Import alist.
Import Qc1.
Import ffi.
Import QKL.
Import QXL QX6.
Import QYm.
Import QNq QM4 QYB QYO QT4 QtR Qp1 QbY QeV QeP QdO Qab QdK Qe8 Qd5 QaQ QT Qan QlG QJ QN QED Qat Qcx QiN QZ Qaa Qas QeF Qa9 Qae QaT Qr1 Qqh Qtp.
Import HostMemory.
Import Qe2 Qt5 QNq QYJ Qgo Qfu QlN Qbh.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
  Definition YixL(start en:state 64 HostMemory.HostMemory)bo arr idx w pl rows n buf cell pins nib directory floor:=withdrawal_tables en bo arr idx w/\ system_builder_geometry en(w_bs w)(w_ts w)arr buf floor/\ Ya6 en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\ Yvp en(w_ts w)pins/\map fst pins=[24;32;48] /\ withdrawal_scan_catalog en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor/\ FLOOKUP(globals en)YaF=Some(ValWord nib) /\w2n nib+64<=floor/\w2n YG<=floor/\ YdM start en(w_bs w)arr/\YcB en(w_bs w).
  Lemma YixM {F}(s t:state 64 F)bs hp top:88<=w2n bs ->w2n bs+80<=w2n hp ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s -> (forall a,88<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YcB s bs ->YcB t bs.
Proof.
intros Low Room H T Grow Dom Byte Keep(h&r&Ptr&Slot&R&W).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Off:w2n(bs+n2w 72)%w=w2n bs+72)by(apply Yq;pose proof(w2n_lt hp);lia).
exists top,r;split;[exact T|split;[|split;[|exact W]]].
- destruct Slot as(D&V);split;[rewrite Dom;exact D|unfold Yl in*;rewrite Keep;[exact V|rewrite Off;lia|rewrite Off;lia]].
- refine(YrR t hp top r Grow(Yfc s t hp r R Dom Byte _)).
intros b n x Seg(Lo&Hi);pose proof(proj1 R)as(Base&_&Wide&Content).
destruct(YcE s hp _ _ _ _ Content Base Wide b n Seg)as(L&_&E).
apply Keep;lia.
Qed.
End QUL.
Module QPq.
Import Qaz Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QbU QU Qcv.
Import Parameters.
Import QG QQ QY Qae.
Import SourceSemantics.
Import Qac Qah QaT QaL.
Import lemmas.
Import Qaw QZ Qan Qab Qat Qa0.
Import alignment.
Import QbE Qcx.
Import extra.
Import option.
Import Qe2 Qas.
Import asm.
Import list.
Import alist.
Import Qc1.
Import ffi.
Import QKL Qki QdO QeH QcC QcF Qgq Qkv QED Qev QM4 QU5 QUP QGx QeN QYq QTW Qfc QYj QBZ Qwv QKV Qx6 QXQ QYr QTm QYs QOQ.
Import QV6 Qef.
Import QDG Qa9 Qau Qc2 QbO Qdq Qbm QpZ QeO QKI QWS QUC QWW Qkt Qc7 QWr QW7 QWX QYk QTG QXB QWe Ql7 QGd QUI QVv QaB QaM Qdc ProtectedGlobal Qhy QaX Qfq Qcq QeZ Qde Qdn QhI QbY QfS Qfi Qbe QaQ.
Import QNB QYU QY8 QZq QZS QYT Qe2 QJq QiL QeX.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Local Abbreviation Yid:=(Yh guestFn_merge_tx_into_block).
    Definition YNT {F}(X:word 64->N->Prop)(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:=let builder:=BuilderKeyBuffer buf in exists hp segments records zones,YcW s hp directory segments records zones/\ Ymp s hp bs pl rows n bo arr tx log builder segments records zones/\ Yrl s bs pl rows n bo arr tx log builder buf segments records zones/\ YxE directory records zones floor/\floor<=w2n hp/\ YU5 segments records zones bs tx buf cell/\ forall b len,X b len ->YcP segments records zones b len.
Lemma YixN {F}X(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:Yj t=Yj s ->YNT X s bs pl rows n bo arr tx log buf cell directory floor ->YNT X t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros Frame(hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions).
exists hp,segments,records,zones;split.
- exact(YuX s t hp directory segments records zones Frame Dir).
- split.
+change(Ymp(Yj t)hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)segments records zones).
rewrite Frame;exact Snap.
+split;[|exact(conj Floor(conj Bound Regions))].
exact(YeC2 s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf segments records zones Frame Ix).
Qed.
Theorem YixO {F}X(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor off:let builder:=BuilderKeyBuffer buf in mapped initial ->reached QG.entry_call initial(YNB off)s ->List.In off[24;8;40;16;48] ->Ya6 s bs pl rows n bo arr tx log builder ->YNT X s bs pl rows n bo arr tx log buf cell directory floor ->88<=w2n cell ->w2n cell+8<=w2n bs ->evaluate(YNB off,s)=(None,t) ->Ya6 t bs pl rows n bo arr tx log builder/\ YNT X t bs pl rows n bo arr tx log buf cell directory floor/\memory t cell=memory s cell.
Proof.
intros builder M At In G Cat Front Prior Run.
pose proof G as(hp&old&fresh&Ptr&A&Max&BFit&TFit&B&T&Block&Tx&ND&Rest).
destruct(YeGX off In)as(br&tr&Br&Tr&Bo&To&Width).
assert(Brow:List.In br(block_rows++[YaL]))by(apply in_or_app;auto).
destruct(Ybv s bs _ _ br Block Brow)as(pre&target&post&_& (DS&_)).
destruct(Ybv s tx _ _ tr Tx Tr)as(pre1&source&post1&_& (SS&_)).
rewrite Bo in DS;rewrite To in SS.
destruct(YcQW s t off bs tx(Yo source)(Yo target)(YN _ _(proj1 M)_ _ At)B T DS SS Run)as(en&end_&val&Edge&Dst&Src&Entry&Body&Exit).
assert(Ge:Ya6 en bs pl rows n bo arr tx log builder)by(change(Ya6(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(De:Yl en bs(record_offset br)=Word(Yo target))by(change(Yl(Yj en)bs(record_offset br)=Word(Yo target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:Yl en tx(record_offset tr)=Word(Yo source))by(change(Yl(Yj en)tx(record_offset tr)=Word(Yo source));rewrite Entry,To;exact(proj2 SS)).
pose proof(YixN X s en bs pl rows n bo arr tx log buf cell directory floor Entry Cat)as(h&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Guard).
destruct(YeGV initial en end_ h bs pl rows n bo arr tx log builder buf br tr _ _ val directory parts records zones M(reached_child _ _ _ _ _ _ At Edge)Ge Dir Snap Ix Brow Tr Width De Se Dst Src Body)as(top&more&Grow&Growth&Final&New&Snap' &Ix' &Words).
assert(Prefix:YdP(YbE bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))by(left;unfold YbE;right;right;right;right;right;auto).
split;[change(Ya6(Yj t)bs pl rows n bo arr tx log builder);rewrite Exit;exact New|].
split.
- apply(YixN X end_ t bs pl rows n bo arr tx log buf cell directory floor Exit).
exists top,more,records,zones;split;[exact Final|split;[exact Snap'|split;[exact Ix'|split;[exact Floor|split;[lia|]]]]].
assert(Protect:forall b n,YcP parts records zones b n ->YcP more records zones b n).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
split;[|exact(fun b n In=>Protect b n(Guard b n In))].
unfold YU5 in*;destruct Regions as(A1&A2&A3&A4&A5).
exact(conj(Protect _ _ A1)(conj(Protect _ _ A2)(conj(Protect _ _ A3)(conj(Protect _ _ A4)(Protect _ _ A5))))).
- change(memory(Yj t)cell=memory(Yj s)cell);rewrite Exit,<-Entry;apply(Words(n2w 88)(w2n bs+80-88));[exact Prefix|].
unfold YD;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Theorem YixP {F}X m0(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor rv:let builder:=BuilderKeyBuffer buf in 88<=w2n bs ->mapped initial ->reached QG.entry_call initial Yid s ->Ya6 s bs pl rows n bo arr tx log builder ->YNT X s bs pl rows n bo arr tx log buf cell directory floor ->88<=w2n cell ->w2n cell+8<=w2n bs ->evaluate(Yid,s)=(Some(panSem.Return rv),t) ->YtV X m0 s bs pl rows n bo arr tx log buf ->exists mid,reached Yid s YTb mid/\ evaluate(YTb,mid)=(Some(panSem.Return rv),t) /\ Ya6 mid bs pl rows n bo arr tx log builder/\ YNT X mid bs pl rows n bo arr tx log buf cell directory floor/\memory mid cell=memory s cell/\ (Ypx s ->Ypx mid) /\YtV X m0 mid bs pl rows n bo arr tx log buf.
Proof.
intros builder Low M Root G C Front Prior R Be.
assert(Start:reached Yid s Yid s)by(apply reached_root).
assert(Word:memory s cell=memory s cell)by reflexivity.
assert(Empty:Ypx s ->Ypx s)by auto.
do 5(let mid:=fresh "mid" in lazymatch type of R with evaluate(?pg,?st)=_=>let h:=eval hnf in pg in lazymatch h with Seq ?p0 ?q0=>destruct(YaG p0 q0 _ _ _ eq_refl R)as(mid&Run&Rest)end end;lazymatch type of Run with evaluate((panLang.Call _ _ ?args),?st)=_=>lazymatch args with context[panLang.Const(n2w ?off)]=>assert(At:reached Yid s(YNB off)st)by(eapply reached_child;[exact Start|apply seq_left_run]);destruct(YixO X initial st mid bs pl rows n bo arr tx log buf cell directory floor off M(reached_trans _ _ _ _ _ _ Root At)ltac:(cbn[List.In];tauto)G C Front Prior Run)as(New&Layout&K);pose proof(Yiwr X m0 initial st mid bs pl rows n bo arr tx log buf off Low M(reached_trans _ _ _ _ _ _ Root At)ltac:(cbn[List.In];tauto)G Run Be)as Bn;clear Be;rename Bn into Be;assert(E:Ypx s ->Ypx mid)by(intro Begin;exact(Yg10 initial st mid bs pl rows n bo arr tx log builder cell off M(reached_trans _ _ _ _ _ _ Root At)ltac:(cbn[List.In];tauto)G Front Prior Run(Empty Begin)));clear Empty;rename E into Empty;assert(W:memory mid cell=memory s cell)by(exact(eq_trans K Word));clear Word G C K At;rename W into Word,New into G,Layout into C end end;lazymatch type of Rest with evaluate(?q,mid)=_=>assert(Next:reached Yid s q mid)by(eapply reached_child;[exact Start|apply seq_right_run;exact Run])end;clear Start R Run;rename Next into Start,Rest into R).
lazymatch type of R with evaluate(_,?u)=_=>exists u end.
exact(conj Start(conj R(conj G(conj C(conj Word(conj Empty Be)))))).
Qed.
Theorem YixQ(X:word 64->N->Prop)m0 input ctxt s0 k body en fin w pl rows n bo arr idx buf(cell:word 64)pins(nib:word 64)lower directory floor: (forall b len,X b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) -> (forall b len,X b len ->YU b len(YE(w_bs w))52) ->YtV X m0 en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_withdrawals)body ->reached(Yh guestFn_process_withdrawals)body YaY en ->withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(YaY,en)=(None,fin) ->lower<=clock fin ->Ya6 en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->Yvp en(w_ts w)pins ->YNT X en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor ->w2n nib+64<=floor ->w2n YG<=floor ->Ya6 fin(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\ YNT X fin(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor/\memory fin cell=memory en cell/\ YtV X m0 fin(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf.
Proof.
intros High AwayKey BeEn D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut Group Pin Catalog NibFloor SpongeFloor.
set(bs:=w_bs w)in*;set(tx:=w_ts w)in*;set(log:=w_log w)in*;set(builder:=BuilderKeyBuffer buf)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Root At)as ToMerge.
pose proof(YN _ _(proj1 M)_ _ ToMerge)as C.
assert(Low:88<=w2n cell)by(change(w2n YG)with 2701132496 in Floor;lia).
assert(Low88:88<=w2n bs)by(change(w2n YG)with 2701132496 in Floor;lia).
destruct(YXM en fin C Merge)as(b&next&tail&z&val&B&Build&B0&E&E0&TailRun&Last&Clock).
pose proof(YN _ _ C _ _ B)as Cb.
destruct(YeAx b next Cb Build)as(first&mid&Here&Entry&Loop&Tail&Exit).
pose proof Group as(hp0&old&fresh&_&_&_&_&_&_&Ts&Bl&Tx&_&Gr&_).
destruct(Ybv en tx tx_rows fresh(Build_record_table 16 20 24 32)Tx(or_intror(or_introl eq_refl)))as(pre&item&post&Row&Slot&Width&_).
assert(Tb:FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(Yj b))(strlit "ts")=Some(ValWord tx));rewrite B0;exact Ts).
assert(SlotB:Yan b tx 16(Yo item))by(change(Yan(Yj b)tx 16(Yo item));rewrite B0;exact Slot).
assert(Peer:YNF en bs pl rows n bo arr tx log builder item).
{ split;[exact(proj2 Slot)|exists hp0,old,fresh;split;[exact Bl|split;[exact Tx|split;[exact Gr|]]]].
rewrite Row;apply in_or_app;right;left;reflexivity. }
assert(FrameId:forall x:state 64 HostMemory.HostMemory,Yj(Yj x)=Yj x)by(intros[];reflexivity).
destruct(Y2G en bo arr idx w W(YIt input ctxt s0 k body _ en D Root At))as(KeyId&KeyLow&KeyEnd).
change(w2n bs+80<=w2n(YE bs))in KeyLow.
change(w2n(YE bs)+64<=w2n tx)in KeyEnd.
assert(KeyEarly:w2n(YE bs)+64<=w2n arr+128).
{ pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&Bound&Log&Out&_).
change(w_buf w=YE bs)in KeyId;rewrite<-KeyId;lia. }
set(Q:=fun y:state 64 HostMemory.HostMemory=>Ya6 y bs pl rows n bo arr tx log builder/\Yvp y tx pins/\ YNF y bs pl rows n bo arr tx log builder item/\memory y cell=memory en cell/\ YNT X y bs pl rows n bo arr tx log buf cell directory floor/\YtV X m0 y bs pl rows n bo arr tx log buf).
assert(Start:Q(Yj first)).
{ rewrite Entry,B0;split;[exact Group|split;[exact Pin|split;[exact Peer|split;[reflexivity|]]]].
split;[exact(YixN X en(Yj en)bs pl rows n bo arr tx log buf cell directory floor(FrameId en)Catalog)|exact(Yiwg X m0 en(Yj en)bs pl rows n bo arr tx log buf(FrameId en)BeEn)]. }
assert(Step:YHg Ybb b Q YbX).
{ intros x out r It Body Good Init.
pose proof Init as(Gx&_&Px&_&_).
assert(Aw:forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw).
{ pose proof(YeBY b x tx(Yo item)Cb Tb SlotB It)as Saved.
intros aw Loc;unfold Ya in Loc,Saved;rewrite Saved in Loc;injection Loc as<-;exact(proj1 Px). }
pose proof(YN _ _ Cb _ _ It)as Cx.
refine(YNH YbX x Q Cx(fun _=>false)account_scan_writer(YeAy _ x Q Cx _)ltac:(intros q X9;discriminate X9)YbX ltac:(vm_compute;reflexivity)x out r(reached_root _ _)Body Good Init).
intros f vs cmd ls rt Check Lookup u result v Visit Run(Gu&Pu&Present&Cell&Current&BeU0).
unfold Ysy in Check;apply existsb_exists in Check as(name&Inside&Id);apply bool_decide_spec in Id;subst name.
pose proof(reached_trans _ _ _ _ _ _ It Visit)as Under.
destruct(YixN X(Yj u)u bs pl rows n bo arr tx log buf cell directory floor(eq_sym(FrameId u))Current)as(h&parts&records&zones&Dir&Snapshot&Iu&HeapFloor&FloorBound&Regions&Guard).
assert(BeU:YtV X m0 u bs pl rows n bo arr tx log buf)by exact(Yiwg X m0(Yj u)u bs pl rows n bo arr tx log buf(eq_sym(FrameId u))BeU0).
pose proof Regions as(BlockOwned&TxOwned&CellOwned&BufOwned&CodeOwned).
pose proof Gu as(h' &_&_&Ptr&_&_&_&FitTx&BsU&_).
unfold Yn in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(Change:exists top more rs zs,w2n h<=w2n top/\YpJ h parts records zones more rs zs/\ YcW result top directory more rs zs/\Ymp result top bs pl rows n bo arr tx log builder more rs zs/\ Ya6 result bs pl rows n bo arr tx log builder/\ Yrl result bs pl rows n bo arr tx log builder buf more rs zs/\ (forall a,YFf tx cell pins a ->memory result a=memory u a) /\YKN u result bs pl rows n bo arr tx log builder).
{ destruct(classical_dec(f=strlit "get_code"))as[->|NCode].
- lookup_merge_table_body Lookup(Yh guestFn_get_code).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ ToMerge B)Under))as Mu.
destruct(YIt input ctxt s0 k body _ u D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ B Under)))as(bs' &Name&Key).
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in BsU.
rewrite BsU in Name;injection Name as<-.
destruct(YeC9 u result h directory parts records zones bs pl rows n bo arr tx log builder buf v Mu Dir Gu Iu Snapshot Key KeyLow KeyEnd KeyEarly(proj1 CodeOwned)(proj2 CodeOwned)Run)as(top&more&Grow&Progress&Final&Tables&GroupResult&Ix&Write).
pose proof(YeBl input ctxt s0 k body en bo arr idx w pl rows n builder cell pins b u result v buf D Root At W Low Before Off B Under Run Gu Pu(Y8O u bs pl rows n bo arr tx log builder buf parts records zones Iu))as(_&_&Keep).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
- destruct(classical_dec(f=strlit "idx_start_account"))as[->|NIdx].
+lookup_merge_table_body Lookup(Yh guestFn_idx_start_account).
destruct(YeDS input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower b x u result v h directory parts records zones floor D Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor)as(top&more&Grow&Progress&GroupResult&Ix&Final&Tables&Keep&Write).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
+assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))by(cbn[YLL map List.In]in*;intuition congruence).
assert(Target:List.In(f,cmd)Yqi).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Lookup(Yh guestFn_add_balance_change)|lookup_merge_table_body Lookup(Yh guestFn_add_nonce_change)|lookup_merge_table_body Lookup(Yh guestFn_add_code_change)|lookup_merge_table_body Lookup(Yh guestFn_bal_remove_change)];cbn[Yqi List.In];tauto. }
refine(YeDA start en b u result bs pl rows n bo arr tx log buf cell pins h directory parts records zones f vs cmd ls rt v M(Yaa _ _ _ D)ToMerge Floor Before Off Names Lookup B Under Run Gu Iu Pu Dir Snapshot BlockOwned TxOwned CellOwned _).
intros key Key.
refine(YeDj start x u f cmd key bs pl rows n bo arr tx log builder(proj1 M) (reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ ToMerge B)It)Target Visit Key Aw Gx _).
intros h0 xs ys q X9 Y All Member SlotQ WidthQ.
assert(EqAddr:Yo q=Yo item).
{ pose proof(proj1 Px)as SlotI;change(Yl x tx 16=Word(Yo item))in SlotI.
rewrite SlotQ in SlotI;injection SlotI;auto. }
assert(InI:List.In item ys)by(exact(YeAE x h0 bs pl rows n bo arr tx log builder xs ys item Px X9 Y All)).
pose proof(proj1(proj1 All q(in_or_app _ _ _(or_intror Member))))as Qready.
pose proof(proj1(proj1 All item(in_or_app _ _ _(or_intror InI))))as Iready.
pose proof(Yba x h0 h0 q item(YaQ x h0 q Qready) (YaQ x h0 item Iready)EqAddr)as ->.
exact(proj2 Present). }
assert(BeR:YtV X m0 result bs pl rows n bo arr tx log buf).
{ destruct(classical_dec(f=strlit "get_code"))as[->|NCode].
- lookup_merge_table_body Lookup(Yh guestFn_get_code).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ ToMerge B)Under))as Mu.
destruct(YIt input ctxt s0 k body _ u D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ B Under)))as(bs' &Name&Key).
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in BsU.
rewrite BsU in Name;injection Name as<-.
exact(Yiwo X m0 u result h directory parts records zones bs pl rows n bo arr tx log buf v ltac:(change(w2n YG)with 2701132496 in Floor;lia)Mu Dir Gu Snapshot Key KeyLow KeyEnd KeyEarly(proj1 CodeOwned)(proj2 CodeOwned)AwayKey Run BeU).
- destruct(classical_dec(f=strlit "idx_start_account"))as[->|NIdx].
+lookup_merge_table_body Lookup(Yh guestFn_idx_start_account).
exact(Yiwt X m0 input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower b x u result v h directory parts records zones floor High BeU D Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor).
+assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))by(cbn[YLL map List.In]in*;intuition congruence).
assert(Target:List.In(f,cmd)Yqi).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Lookup(Yh guestFn_add_balance_change)|lookup_merge_table_body Lookup(Yh guestFn_add_nonce_change)|lookup_merge_table_body Lookup(Yh guestFn_add_code_change)|lookup_merge_table_body Lookup(Yh guestFn_bal_remove_change)];cbn[Yqi List.In];tauto. }
refine(Yiwp X m0 start en b u result bs pl rows n bo arr tx log buf cell pins h directory parts records zones f vs cmd ls rt v M(Yaa _ _ _ D)ToMerge Floor Before(Ye4t pins Off)Names Lookup B Under Run Gu Iu Pu Dir Snapshot BlockOwned TxOwned CellOwned _ Guard BeU).
intros key Key.
refine(YeDj start x u f cmd key bs pl rows n bo arr tx log builder(proj1 M) (reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ ToMerge B)It)Target Visit Key Aw Gx _).
intros h0 xs ys q X9 Y All Member SlotQ WidthQ.
assert(EqAddr:Yo q=Yo item).
{ pose proof(proj1 Px)as SlotI;change(Yl x tx 16=Word(Yo item))in SlotI.
rewrite SlotQ in SlotI;injection SlotI;auto. }
assert(InI:List.In item ys)by(exact(YeAE x h0 bs pl rows n bo arr tx log builder xs ys item Px X9 Y All)).
pose proof(proj1(proj1 All q(in_or_app _ _ _(or_intror Member))))as Qready.
pose proof(proj1(proj1 All item(in_or_app _ _ _(or_intror InI))))as Iready.
pose proof(Yba x h0 h0 q item(YaQ x h0 q Qready) (YaQ x h0 item Iready)EqAddr)as ->.
exact(proj2 Present). }
destruct Change as(top&more&rs&zs&Grow&Progress&Final&Tables&GroupResult&Ix&Keep&Write).
split;[exact GroupResult|split;[exact(Ye4q u result tx cell pins Pu(proj1(evaluate_invariants _ _ _ _ Run))Keep)|split]].
- exact(Write item Present).
- split;[change(memory result cell=memory en cell);rewrite(Keep _(or_introl eq_refl));exact Cell|].
split;[|exact(Yiwg X m0 result(Yj result)bs pl rows n bo arr tx log buf(FrameId result)BeR)].
apply(YixN X result(Yj result)bs pl rows n bo arr tx log buf cell directory floor(FrameId result)).
exists top,more,rs,zs;split;[exact Final|split;[exact Tables|split;[exact Ix|split]]].
+exact(YeA1 h directory parts records zones more rs zs floor HeapFloor FloorBound Progress).
+split;[lia|]. split;[|intros b0 len0 In;refine(Y1i h parts records zones more rs zs b0 len0(Guard b0 len0 In)_ Progress);destruct BeU as(_&_&_&hx&Hx&Fx&_);unfold Yn in Hx;rewrite(proj1 Dir)in Hx;injection Hx as<-;exact(proj2(proj2(Fx b0 len0 In)))].
exact(YeDk h parts records zones more rs zs bs tx buf cell Progress ltac:(lia)FitTx ltac:(lia)ltac:(lia)ltac:(lia)Regions). }
pose proof(Ybl8 Ybb b Q outer_guard YbX Step first mid None Here Loop Logic.I Start)as Out.
destruct Out as(Gm&Pins&_&Value&Sm&BeM).
assert(Outer:List.In 32(map fst pins))by(rewrite Off;cbn[List.In];tauto).
apply in_map_iff in Outer as([off tab] &Eq&Inside);cbn in Eq;subst off.
destruct(Pins 32 tab Inside)as(Slot32&Zero).
assert(Empty:Ypx mid).
{ destruct Gm as(h&xs&ys&_&_&_&_&_&_&T&_);exists tx,tab;exact(conj T(Pins 32 tab Inside)). }
pose proof(eq_trans E0(Exit Empty))as EqTail.
assert(Gt:Ya6 tail bs pl rows n bo arr tx log builder)by(change(Ya6(Yj tail)bs pl rows n bo arr tx log builder);rewrite EqTail;exact Gm).
pose proof(YixN X(Yj mid)tail bs pl rows n bo arr tx log buf cell directory floor ltac:(rewrite EqTail;exact(eq_sym(FrameId mid)))Sm)as St.
assert(Et:Ypx tail)by(change(Ypx(Yj tail));rewrite EqTail;exact Empty).
assert(Vt:memory tail cell=memory en cell)by(change(memory(Yj tail)cell=memory en cell);rewrite EqTail;exact Value).
assert(BeT:YtV X m0 tail bs pl rows n bo arr tx log buf)by exact(Yiwg X m0(Yj mid)tail bs pl rows n bo arr tx log buf ltac:(rewrite EqTail;exact(eq_sym(FrameId mid)))BeM).
destruct(YixP X m0 start tail z bs pl rows n bo arr tx log buf cell directory floor val Low88 M(reached_trans _ _ _ _ _ _ ToMerge E)Gt St Low Before TailRun BeT)as(m2&_&Eval2&G2&S2&K2&EI&B2).
pose proof(Ye4g m2 z val(EI Et)Eval2)as Ez.
split;[|split;[|split]].
- change(Ya6(Yj fin)bs pl rows n bo arr tx log builder);rewrite Last.
change(Ya6(Yj z)bs pl rows n bo arr tx log builder);rewrite Ez;exact G2.
- apply(YixN X m2 fin bs pl rows n bo arr tx log buf cell directory floor);[|exact S2].
rewrite<-Ez;change(Yj(Yj fin)=Yj z);rewrite Last;reflexivity.
- change(memory(Yj fin)cell=memory en cell);rewrite Last.
change(memory(Yj z)cell=memory en cell);rewrite Ez;change(memory m2 cell=memory en cell);rewrite K2;exact Vt.
- apply(Yiwg X m0 m2 fin bs pl rows n bo arr tx log buf);[|exact B2].
rewrite<-Ez;change(Yj(Yj fin)=Yj z);rewrite Last;reflexivity.
Qed.
End QPq.
Module QEc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Import Parameters.
Import Qae.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import QZ Qab Qat.
Import alignment.
Import extra.
Import option.
Import Qe2 Qas.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKL.
Import QeN.
Import QaM Qdc ProtectedGlobal QaX QhI QfS Qbe Qmu.
Import Qqh QbY QZ Qae QN QT QJ QeX QdO QuW Qab Qbi Qat Qau QaQ QED QiN Qas QcD Qa9 QaT QeH QlT QxT QDx QCf QmO Qe2 QlO QeB QiF Qef Qnj Qha QgV QdQ Qkb QiP QgU Qkk QxX Qks Qt5 QdB QUL QPq.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
  Definition YS0(P X:word 64->N->Prop) (b:word 64) (k:N):=P b k \/X b k.
Lemma YixR {F}(s:state 64 F)hp tab segs X records zones:YcW s hp tab segs records zones -> (forall b k,X b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n hp) -> (forall b len,YT2 s hp tab 20 24 segs b len ->forall c k,X c k ->YU c k b len) ->YcW s hp tab(YS0 segs X)records zones.
Proof.
intros(H&Name&L&B&Index&Lists)Fits Apart.
assert(Wide:forall ks ns ord pos cap,YdN s tab ks ns ord pos 20 24 cap ->w2n ord+(cap+1)*8<=w2n hp ->2<=cap ->Yl s tab 80=Word(n2w cap) ->Yxb segs tab 24 ks ns ord cap ->Yxb(YS0 segs X)tab 24 ks ns ord cap).
{ intros ks ns ord pos cap Layout End Min Cap Sep b len[Old|In];[exact(Sep b len Old)|].
assert(Piece:forall c k,Yr5 tab ks ns ord cap 24 c k ->YU b len c k)by(intros c k Seg;apply(Apart c k);[exists ks,ns,ord,pos,cap;auto 8|exact In]).
unfold YoY;repeat split;apply Piece;unfold Yr5;auto 6. }
refine(conj H(conj Name(conj L(conj _(conj _ _))))).
- intros b len[Old|In];[exact(B b len Old)|exact(Fits b len In)].
- destruct Index as[(ks&ns&ord&half&Layout&Head&Root&Min&Ak&An&Ao&End&Sep)|(Pop&Rows)].
+left;exists ks,ns,ord,half;split;[exact Layout|split;[exact Head|split;[exact Root|split;[exact Min|]]]].
split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]].
exact(Wide _ _ _ _ _ Layout End ltac:(lia) (proj2(Head 80(n2w(2*half))ltac:(auto)))Sep).
+right;split.
*destruct Pop as(ks&ns&ord&half&pos&next&Sep&Ready&Nx&Twice&Min&Ak&An&Ao&End).
pose proof Ready as((Layout&Head) &_).
exists ks,ns,ord,half,pos,next;split;[|auto 12].
exact(Wide _ _ _ _ _ Layout End ltac:(lia) (proj2(Head 80(n2w(2*half))ltac:(auto)))Sep).
*refine(YeHv s tab _ _ _ _ Rows);intros v Owned t Agree;exact(Owned t(fun b len a Old Cell=>Agree b len a(or_introl Old)Cell)).
- destruct Lists as[A C D0 E G I];constructor;try assumption.
+intros ad R;destruct(C ad R)as(p&n&P&Q);exists p,n;split;[left;exact P|exact Q].
+intros ad k b len R Z;destruct(D0 ad k b len R Z)as(p&n&P&Q);exists p,n;split;[left;exact P|exact Q].
Qed.
  Lemma YixS(area:word 64->N->Prop)records zones b len:YeAC records zones b len ->YeAC records(YI5 zones(fun _ _=>area))b len.
Proof.
intros(R&Z);split;[exact R|].
intros ad k p n A((q&m&In&Lo&Hi) &_);pose proof(Z ad k q m A In);unfold YU in*;lia.
Qed.
Lemma YixT area segs X records zones r:YvK segs records zones r ->YvK(YS0 segs X)records(YI5 zones(fun _ _=>area))r.
Proof.
intros Sep b len Seg;destruct(Sep b len Seg)as((p&n&P&Q) &Out);split;[exists p,n;split;[left;exact P|exact Q]|exact(YixS area records zones b len Out)].
Qed.
Lemma YixU(area:word 64->N->Prop)segs(X:word 64->N->Prop)records zones b len:YcP segs records zones b len ->YcP(YS0 segs X)records(YI5 zones(fun _ _=>area))b len.
Proof.
intros((p&n&P&Q) &Out);split;[exists p,n;split;[left;exact P|exact Q]|exact(YixS area records zones b len Out)].
Qed.
  Theorem YixV {F}(X area:word 64->N->Prop)(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor hp:Yn s hp ->(forall b k,X b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n hp) -> (forall b k,X b k ->w2n b+k<=floor \/forall p len,area p len ->YU b k p len) ->YpG s bs pl rows n bo arr tx log buf cell directory floor area ->YNT X s bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros Ptr Fits Clear(h&segs&records&zones&Dir& (old&fresh&Bl&Tx&Gr&Sep) &Ix&Floor&Bound& (A1&A2&A3&A4&A5) &Reads&_&Lists).
pose proof(proj1 Dir)as P;unfold Yn in P,Ptr;rewrite Ptr in P;injection P as<-.
assert(Away:forall b k p len,X b k ->YeW s hp directory segs records zones p len ->YU b k p len).
{ intros b k p len In Piece;destruct(Clear b k In)as[Low|Gap];[left|exact(Gap p len(Reads p len Piece))].
pose proof(Ywb s hp directory segs records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor p len Piece);lia. }
exists hp,(YS0 segs X),records,(YI5 zones(fun _ _=>area)).
split;[|split;[|split;[|split;[|split;[exact Bound|split]]]]].
- apply YixR;[exact(YhcA s hp directory segs records zones area Dir Lists)|exact Fits|].
intros p len Piece c k In;exact(Away c k p len In(or_introl Piece)).
- exists old,fresh;split;[exact Bl|split;[exact Tx|split;[exact Gr|]]];intros r In;exact(YixT area segs X records zones r(Sep r In)).
- intros h xs ys Hh Bx Ty G;destruct(Ix h xs ys Hh Bx Ty G)as(r&R1&R2&R3&R4&R5&R6&R7).
exists r;do 6(split;[assumption|]);exact(YixT area segs X records zones r R7).
- destruct Floor as(F1&F2&F3);split;[exact F1|split;[exact F2|]].
intros ad k b len R((q&m&In&Lo&_) &_);pose proof(F3 ad k q m R In);lia.
- unfold YU5;auto 8 using YixU.
- intros b k In;split;[exists b,k;split;[right;exact In|split;lia]|split].
+intros ad R;pose proof(Away b k ad 40 In(or_intror(or_introl(conj R eq_refl))));unfold YU in*;lia.
+intros ad j p len R((q&m&Z&Lo&_) & (u&w&Ar&Lu&Hu)).
destruct(Clear b k In)as[Low|Gap];[right;pose proof(proj2(proj2 Floor)ad j q m R Z);lia|].
pose proof(Gap u w Ar);unfold YU in*;lia.
Qed.
  Definition YixW(en:state 64 HostMemory.HostMemory)arr w pl rows n bo buf cell(nib:word 64)directory floor:=YpG en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor(YhD en) /\ YhD en buf 64/\Yb7 en(w_ts w) /\ forall world item,Yay en world item ->w2n nib+64<=w2n world/\forall b k,YV item b k ->w2n b+k<=w2n(w_ts w).
Definition YixX(world bs:word 64)item b k:=(b=world/\k=w2n bs-w2n world) \/YV item b k.
Lemma YixY {F}(s:state 64 F)base specs xs r:List.Forall2(YaU s base)specs xs ->List.In r xs ->exists row,List.In row specs/\YaU s base row r.
Proof.
intros A;induction A as[|row q specs' xs' R Rest IH];intro In;[contradiction|destruct In as[<-|In]].
- exists row;split;[left;reflexivity|exact R].
- destruct(IH In)as(z&I&Z);exists z;split;[right;exact I|exact Z].
Qed.
End QEc.
Module QKs.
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
Import QN QVd QfO QaR Qau QqU QvS QKQ QmH QBj QcD QlO QeB QtM Qat Qae QJ Qab QVm QUK QBs QqH Qlq QFn QAW Qb5 QOH QCP QQS QGf QGa Qzj QUZ QdB QDx QcF QmO QdO QeX Qla QxT QsY QcC QEc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaD Qas Qb3 QB0 QaR.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition Yij(p:word 64)(k:N)(c:word 64)(l:N):=YU c l p k.
Theorem YUJ(b:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(p:word 64)k:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in registered_scan_tables b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->Y7 b bs tx msg fence first(fun c l=>owns c l \/(c=p/\l=k)) ->Ydp b dir(Yij p k) ->Yjo b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k(fun c l=>c=p/\l=k).
Proof.
intros owns(T&hp&parts&records&zones&old&fresh&ix&H&D&B&Tr&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Pkt&Heat) &IX)RT(top&ps&rs&zs&Alt&Read&Idx&Lists).
assert(top=hp)by(pose proof(proj1 Alt)as P;unfold Yn in H,P;rewrite H in P;now injection P).
subst top.
pose proof RT as(h&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
assert(h=hp)by(unfold Yn in H,Ptr;rewrite H in Ptr;now injection Ptr).
subst h;specialize(Fits p k(or_intror(conj eq_refl eq_refl))).
split.
2:{ split;[exact RT|split;[intros c l a _ _;reflexivity|]].
intros h r P R N c l d j[E|Buf]Seg.
- destruct E as(-> & ->).
assert(h=hp)by(unfold Yn in H,P;rewrite H in P;now injection P);subst h.
pose proof(Idx r N R d j Seg)as Gap;unfold Yij,YU in*;tauto.
- assert(E:r=ix).
{ refine(Yba b h hp r ix(YaQ b h r R) (YaQ b hp ix Ready)_);rewrite Name in N;now injection N. }
subst r;exact(Scratch c l d j Buf Seg). }
pose proof(YNb _ _ _ _ _ _ D)as Mini.
set(X:=fun(c:word 64)l=>c=p/\l=k);set(area:=Yij p k);set(need:=Yud b hp dir).
assert(Pieces:forall c l,YeW b hp dir parts need zones c l ->YU p k c l).
{ intros c l J;pose proof(Read c l(YHR _ _ _ _ _ _ _ _ _ _ Alt J))as Gap;unfold Yij,YU in*;tauto. }
assert(Lim:YhZo b need area)by(intros ad R;exact(Lists ad(R _ _ _ Alt))).
assert(New:YcW b hp dir(YS0 parts X)need(YI5 zones(fun _ _=>area))).
{ apply YixR;[exact(YhcA b hp dir parts need zones area Mini Lim)| |].
- intros c l(-> & ->);lia.
- intros c l Piece d j(-> & ->);exact(Pieces c l(or_introl Piece)). }
assert(Ret:forall c l,YcP parts records zones c l ->YcP(YS0 parts X)need(YI5 zones(fun _ _=>area))c l).
{ intros c l(C&A&Z);apply YixU;split;[exact C|split];intros ad;[intros R;apply A|intros j u v R;apply Z];exact(R _ _ _ D). }
assert(Protected:YcP(YS0 parts X)need(YI5 zones(fun _ _=>area))p k).
{ split;[exists p,k;split;[right;split;reflexivity|split;lia]|split].
- intros ad R;pose proof(Pieces ad 40(or_intror(or_introl(conj R eq_refl))));unfold YU in*;lia.
- intros ad j q len R(_& (u&w&Ar&Lu&Hu));unfold area,Yij,YU in*;lia. }
split;[exact T|exists hp,(YS0 parts X),need,(YI5 zones(fun _ _=>area)),old,fresh,ix].
do 18(split;[shelve|]). Unshelve. all:try assumption.
- intros r I c l Q;exact(Ret c l(Sep r I c l Q)).
- intros c l Q;exact(Ret c l(Safe c l Q)).
- destruct Floor as(L&A&Z);split;[exact L|split].
+intros ad I;exact(A ad(I _ _ _ D)).
+intros ad j c l I((q&n0&Q&Lo&Hi) &_).
exact(N.le_trans _ _ _(Z ad j q n0(I _ _ _ D)Q)Lo).
- destruct Regions as(C&A&E&F&I).
exact(conj(Ret _ _ C)(conj(Ret _ _ A)(conj(Ret _ _ E)(conj(Ret _ _ F)(Ret _ _ I))))).
- split;[split;[exact(Ret _ _ Pkt)|]|exact Protected].
destruct Heat as(M&warm&W&Each).
split;[exact(Ret _ _ M)|exists warm;split;[exact W|]].
intros r I;destruct(Each r I)as(Rd&Rgap);split;[exact Rd|].
intros c l Q;exact(Ret c l(Rgap c l Q)).
Qed.
Theorem YixZ(t en b:S)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns X seed item ws(p0:word 64)(k0:N):let retained:=fun p k=>seed p k \/(p=p0/\k=k0)in 88<=w2n p0 ->24<=k0 ->w2n p0+k0<=w2n tx ->Ydp b dir(Yij p0 k0) ->Ywo b dir buf tx(fun p k=>p=p0/\k=k0) ->YBc item seed(w2n packet+96)t en bs pl rows n bo arr tx log buf msg fence first ->Yj b=Yj en ->Yay en ws item ->Ylu t en bs pl rows n bo arr tx log buf msg fence first packet stop ->Ylg bs arr tx packet item ->48<=w2n arr ->w2n bs<=w2n arr ->w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->YMW en dir ->YnV en dir tx ->Ywo b dir buf tx(YdL(Ydx arr)item) ->Yru b bs ->Yb7 b tx ->named_storage_index_covered b X ->Yc3 b bs tx buf arr msg owns X ->Yd2 b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=> (exists origin registry regions,Yd6 X origin b hp registry regions packet/\YgV b hp dir registry regions X/\ YlM registry regions records zones/\ forall p len,retained p len -> (forall c k,regions c k ->YU p len c k) /\ forall ad r,registry ad r -> (forall c k,YV r c k ->YU p len c k) /\YU p len ad 24) /\ exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yo ix)) /\ Yaw ix=60/\Yry b hp parts records zones ix) ->exists Y,(forall p k,retained p k ->Y p k) /\ YoQ(fun p k=>YdL(Ydx arr)item p k \/(p=p0/\k=k0))b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y/\ Yc3 b bs tx buf arr msg owns Y.
Proof.
intros retained Low0 Width0 Bound0 Limit0 Extra Seed Frame Live Pub Bands Arr Bs Tx Order Cache Limits Span Sep Name Index Work(Runtime&hp&parts&records&zones&old&fresh&index&A&B&C&D&E&F1&G&H&I&J&K&L&M&N1&O&P&Q& (Heat& (origin&registry&regions&Group&Accounts&Private&Away) &Named) &IX).
pose proof(YhVs b bs tx msg fence first owns tx Runtime Name(N.le_refl _))as ReadBound.
exists(fun p len=>X p len \/retained p len).
refine(conj(fun _ _ H0=>or_intror H0) (conj _(YinE b bs tx buf arr msg owns X retained Work))).
refine(conj _(conj _(conj Sep(conj ReadBound _)))).
2:{ intros h r H0 Key R c l Seg.
destruct(Span h r H0 Key R c l Seg)as(U&V0&G0&Gap).
refine(conj U(conj V0(conj G0 _))).
intros p k[Y|Y];[exact(Gap p k Y)|exact(proj2(proj2(proj2(Extra h r H0 Key R c l Seg)))p k Y)]. }
2:{ intros h r H0 Key R p len Part;left;exact(Index h r H0 Key R p len Part). }
split;[exact Runtime|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]).
refine(conj(conj Heat(conj _ Named))IX).
exists b,registry,regions;refine(conj(YinD b origin hp registry regions packet X retained Group _) (conj _ Private)).
- intros p len Part.
pose proof(Away p len Part)as Clear.
destruct Part as[Part|[-> ->]].
2:{ destruct Runtime as(h&_&_&_&Pt&_&_&_&Tf&Fm&Mf&Fh&_).
assert(h=hp)by(unfold Yn in A,Pt;rewrite A in Pt;now injection Pt);subst h.
refine(conj Low0(conj Width0(conj _ Clear)));lia. }
destruct(YinA t en b bs pl rows n bo arr tx log buf msg fence first packet stop seed item ws Seed Frame Live Pub Bands Arr Bs Tx Order p len Part)as(Low&Width&Bound&_).
exact(conj Low(conj Width(conj(Bound hp A)Clear))).
- refine(YinC b hp dir registry regions X retained Accounts _).
intros parts0 c k Piece p len[Part|[-> ->]].
+exact(YinB t en b bs pl rows n bo arr tx log buf msg fence first packet dir seed item ws Seed Frame Live Cache Limits Order hp parts0 c k Piece p len Part).
+destruct Limit0 as(top&ps&rs&zs&Catalog&Limit&_).
refine(Limit c k _).
refine(YxF b b top hp dir ps parts0 rs zs Catalog _ c k(or_introl Piece)).
intros;reflexivity.
Qed.
End QKs.
Module Qq5.
Import Q4x QZv Qab.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import QcD Qb5 Qev Qas QZ QT QJ Q2N Q4x QN Qat Q4l.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q7m QqW QqU QtM QBD Qae.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q2O Qa9 Q4x.
Import QAW QTJ Q3k Q2B Q2N Qti Qla QlT QX0 QXk Q0C Qcj6 QIe QlC Qwm QKs.
Import Qbm QZ QJG Qbi Q0l QN QaT QcC QcP Qc9j QVC QEj QBD Qc9E Qat QdO QFn.
Open Scope N_scope.
  Definition Yixa i:=i<=48 \/i=72.
Lemma Yixb spec:List.In spec block_rows ->Yixa(record_offset spec).
Proof. unfold Yixa,block_rows;cbn;intros J;repeat(destruct J as[<-|J];[cbn;lia|]);destruct J. Qed.
Lemma YTu {F}(z sys:state 64 F)bs tx h rows:List.Forall2(YaU z bs)(block_rows++[YaL])rows -> (forall r,List.In r rows ->YaB z h r) -> (forall i,Yixa i ->Yl sys bs i=Yl z bs i) -> (forall r,List.In r rows ->Ycf(YV r)z sys) ->account_snapshot z sys bs tx.
Proof.
intros Rows Ready Slot Keep;split.
- intros spec J origin hp r R Name Old.
split;[rewrite Slot;[exact Name|exact(Yixb spec J)]|].
destruct(YA2 _ _ _ Rows spec(in_or_app _ _ _(or_introl J)))as(q&I& (_&Field) &_).
rewrite Name in Field;injection Field as Addr.
assert(r=q).
{ symmetry;refine(YIe origin z hp h r q(YaQ origin hp r R) (YaQ z h q(Ready q I))(eq_sym Addr)_).
intros a C;exact(Old _ _ a(or_introl(conj eq_refl eq_refl))C). }
subst r;intros b k a Seg Cell;exact(eq_trans(Keep q I b k a Seg Cell)(Old b k a Seg Cell)).
- intros X Prev hp r R Name b len Seg Early.
destruct(YA2 _ _ _ Rows YaL ltac:(apply in_or_app;right;now left))as(q&I& (_&Field) &_).
change(Yl z bs 72=panSem.Word(Yo q))in Field.
rewrite Slot,Field in Name by(now right);injection Name as Addr.
assert(r=q).
{ refine(YIe z sys h hp q r(YaQ z h q(Ready q I))R(eq_sym Addr)_).
intros a C;exact(Keep q I _ _ a(or_introl(conj eq_refl eq_refl))C). }
subst r;exact(Prev h q(YaQ z h q(Ready q I))Field b len Seg Early).
Qed.
  Definition Yixc(sys:S)bs(arr:word 64)item(last:S)hp dir origin packet registry regions records zones X:=exists ws pl msg,Yd6 X origin last hp registry regions packet/\ YgV last hp dir registry regions X/\ YlM registry regions records zones/\ YhF last ws bs pl msg X item/\ X(n2w 88)(w2n arr+128-88) /\ FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir) /\ (forall top,Yn sys top ->w2n hp<=w2n top) /\ memaddrs sys=memaddrs last/\be sys=be last/\ Ycf(Ynj last hp dir registry regions X)last sys.
Lemma Yixd sys bs arr item last hp dir origin packet registry regions records zones X:Yit5 sys bs arr item last hp dir origin packet registry regions records zones X ->Yixc sys bs arr item last hp dir origin packet registry regions records zones X.
Proof.
intros(ws&pl&msg&A&B&C&D&E&F&_&G);exists ws,pl,msg.
exact(conj A(conj B(conj C(conj D(conj E(conj F G)))))).
Qed.
  Definition Yixe(t:S) (arr buf:word 64) (P:word 64->N->Prop)q:= (forall c len,YV q c len ->w2n arr+128<=w2n c/\w2n buf+64<=w2n c/\Yin t(Yc0(Yij c len))) /\ Yau P q/\ forall h ix,Yn t h ->FLOOKUP(globals t)(Yag true)=Some(ValWord(Yo ix)) ->YaB t h ix ->Yau(YV ix)q.
  Definition YHe(t:S)bs arr(extra:word 64->N->Prop) (Inner:table_instance->Prop) :=exists(z:S)h rows peers oldOwn oldTx,Yh7 z h oldOwn bs oldTx arr rows peers/\ oldOwn(n2w 88:word 64)(w2n bs+80-88) /\(forall b k,extra b k ->oldOwn b k) /\ (forall later:word 64,w2n h<=w2n later ->YtT z h bs later rows peers) /\ (forall top,Yn t top ->w2n h<=w2n top) /\ memaddrs t=memaddrs z/\be t=be z/\ (forall i,Yixa i ->Yl t bs i=Yl z bs i) /\ (forall q,List.In q(rows++peers) ->YaB z h q ->Ycf(YV q)z t) /\ forall q,List.In q peers ->Yaw q=32 ->YaB z h q ->YAF z bs(Yo q) ->Inner q.
  Definition Yixf(last sys:S)hp dir bs arr buf records zones(X:word 64->N->Prop) :=exists parts,X buf 64/\YBC last bs X/\YzB last/\ (forall ix,FLOOKUP(globals last)(Yag true)=Some(ValWord(Yo ix)) ->YaB last hp ix ->Yau(fun p len=>p=buf/\len=64)ix) /\ YcW last hp dir parts records zones/\ Y69 last sys dir/\YOA last sys/\YrP last sys/\ (exists st,FLOOKUP(globals last)(Yag true)=Some(ValWord(Yo st)) /\ Yaw st=60/\Yry last hp parts records zones st) /\ (forall bound,Yn sys bound ->YGk sys bs ->Yit6 sys bs bound arr X).
Lemma Yixg last sys hp dir packet bs arr buf records zones X:Yit7 last sys hp dir packet bs arr buf records zones X ->Yixf last sys hp dir bs arr buf records zones X.
Proof.
intros(pl&rows&n&bo&tx&log&cell&floor&stop&msg&fence&first&parts& ((Runtime&_) &_& (Pair&_) &_) & (_&Buf&_&Cover&_) &Cat&Protect&Carry&Origin&Layout&_&Same&Named&Stored).
exists parts;refine(conj Buf(conj Cover(conj Pair(conj _(conj Cat(conj Carry(conj Origin(conj(Yhb8 last sys bs Layout Same)(conj Named Stored))))))))).
intros ix Key I.
pose proof(proj1 Cat)as H.
destruct Runtime as(h&old&fresh&warm&P&_&_&_&_&_&_&_&_&_&Bl&Tr&_&Group&_).
unfold Yn in P,H;rewrite H in P;injection P as<-.
exact(proj2(proj2(Protect hp old fresh ix H Bl Tr(fun r J=>proj1(proj1 Group r(in_or_app _ _ _(or_introl J))))Key I))).
Qed.
Definition Yixh(t:S)bs arr:=exists ws item buf last hp dir origin packet registry regions records zones X,Yay t ws item/\FLOOKUP(globals t)Ybm=Some(ValWord buf) /\ YGk t bs/\ Yixc t bs arr item last hp dir origin packet registry regions records zones X/\ Yixf last t hp dir bs arr buf records zones X/\ (forall top,Yn t top ->Y2U t bs top arr(Ynj last hp dir registry regions X)) /\ YHe t bs arr(YxA bs item) (Yixe t arr buf(Ynj last hp dir registry regions X)).
  Definition YMk(t:S)bs arr:=exists ws item buf last hp dir origin packet registry regions records zones X,Yay t ws item/\FLOOKUP(globals t)Ybm=Some(ValWord buf) /\ YGk t bs/\ Yixc t bs arr item last hp dir origin packet registry regions records zones X/\ Yixf last t hp dir bs arr buf records zones X/\ (forall top,Yn t top ->Y2U t bs top arr(scan_reserved last hp dir registry regions X packet)) /\ YHe t bs arr(YxA bs item) (Yixe t arr buf(scan_reserved last hp dir registry regions X packet)).
  Lemma Yixi(t:S)bs arr(extra more:word 64->N->Prop) (Inner Outer:table_instance->Prop): (forall b k,more b k ->extra b k) ->(forall q,Inner q ->Outer q) ->YHe t bs arr extra Inner ->YHe t bs arr more Outer.
Proof.
intros Less Imp(z&h&rows&peers&own&tx&Top&Prefix&More&Inners&Grow&Dom&Byte&Slots&Kept&Each).
exists z,h,rows,peers,own,tx.
refine(conj Top(conj Prefix(conj(fun b k E=>More b k(Less b k E))(conj Inners(conj Grow(conj Dom(conj Byte(conj Slots(conj Kept _))))))))).
intros q I W R T;exact(Imp q(Each q I W R T)).
Qed.
Lemma Yixj(t:S)bs arr:YMk t bs arr ->Yixh t bs arr.
Proof.
intros(ws&item&buf&last&hp&dir&origin&packet&registry&regions&records&zones&X&Live&Key&Head&Saved&Facts&Clear&Reg).
exists ws,item,buf,last,hp,dir,origin,packet,registry,regions,records,zones,X.
refine(conj Live(conj Key(conj Head(conj Saved(conj Facts(conj _ _)))))).
- intros top H;destruct Saved as(w&p&m&_&Ac&_);exact(YiwW _ _ _ _ _ _ _ _ _ _ _ Ac(Clear top H)).
- refine(Yixi t bs arr _ _ _ _(fun _ _ J=>J)_ Reg).
intros q(A&B&C);exact(conj A(conj(fun p k c l J Seg=>B p k c l(or_introl J)Seg)C)).
Qed.
  Lemma Yixk(s t:S)bs arr extra Inner:YHe s bs arr extra Inner -> (forall h,Yn t h ->exists h0,Yn s h0/\w2n h0<=w2n h) ->memaddrs t=memaddrs s ->be t=be s ->(forall i,Yixa i ->Yl t bs i=Yl s bs i) -> (forall(z:S)h rows peers own tx,Yh7 z h own bs tx arr rows peers -> (forall top,Yn s top ->w2n h<=w2n top) ->forall q,List.In q(rows++peers) ->YaB z h q ->Ycf(YV q)s t) ->YHe t bs arr extra Inner.
Proof.
intros(z&h&rows&peers&own&tx&Top&Prefix&More&Inners&Grow&Dom&Byte&Slots&Kept&Each)Move D B Same Step.
exists z,h,rows,peers,own,tx.
refine(conj Top(conj Prefix(conj More(conj Inners(conj _(conj(eq_trans D Dom)(conj(eq_trans B Byte)(conj _(conj _ Each))))))))).
- intros top P;destruct(Move top P)as(h0&P0&Le);exact(N.le_trans _ _ _(Grow h0 P0)Le).
- intros i Small;exact(eq_trans(Same i Small)(Slots i Small)).
- intros q I R c len a Seg W;exact(eq_trans(Step z h rows peers own tx Top Grow q I R c len a Seg W)(Kept q I R c len a Seg W)).
Qed.
End Qq5.
Module QA2.
Import QSw Q0l QBD QTJ Q4l QIe Qcmm QEj QOH QcC Q9B QtP Q0C Qa9 QeN.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.
Import QcD Qb5 Qev Qas QeN QT QH9 QJ Qab QpH QqH QPv QBj QGa QQj QBs QN Qat QAW QBD QfA QEj Qae Q69 QX0 QaT QDm.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QM1.
Import Q3k Qe5 QcF Qq5 Q4l QtP Qti.
  Definition Yixl(sys:S)bs arr prev hp registry regions P:=exists last dir origin packet records zones X,Yixc sys bs arr prev last hp dir origin packet registry regions records zones X/\ P=Ynj last hp dir registry regions X/\ forall top,Yn sys top ->Y2U sys bs top arr(scan_reserved last hp dir registry regions X packet).
Definition Yixm(sys:S)bs arr buf v prev(Inner:table_instance->Prop)hp registry regions P:=FLOOKUP(globals sys)Ybm=Some(ValWord buf) /\ (forall top,Yn sys top ->exists ix,FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) /\YaB sys top ix) /\ Yixl sys bs arr prev hp registry regions P/\ Yay sys v prev/\ YHe sys bs arr(YxA bs prev)Inner/\ (forall q,Inner q ->Yixe sys arr buf P q/\ forall tx,(forall h,Yn sys h ->w2n h<=w2n tx) ->target_clear sys bs tx arr q) /\ YzB sys/\ Yiwa sys bs arr buf/\ forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->Yau(YV ix)prev.
Theorem Yixn(sys:S)bs arr buf:YMk sys bs arr ->FLOOKUP(globals sys)Ybm=Some(ValWord buf) ->exists v prev Inner hp registry regions P,Yixm sys bs arr buf v prev Inner hp registry regions P.
Proof.
intros(v&prev&buf0&last&hp&dir&origin&packet&registry&regions&records&zones&X&Live&Key&Header&Saved&Facts&Clear&Reg)B.
rewrite B in Key;injection Key as<-.
pose proof Reg as(z&h0&previous&prior&oldOwn&oldTx&Top&Prefix&More&Prior&Floor&Dom&Byte&Slots&Kept&Each).
set(Inner:=fun q=>List.In q prior/\Yaw q=32/\YaB z h0 q/\YAF z bs(Yo q)).
exists v,prev,Inner,hp,registry,regions,(Ynj last hp dir registry regions X).
split;[exact B|split].
{ intros top Ptr;destruct Facts as(parts&_&_&_&_&_&_&_&_&_&Storage).
destruct(Storage top Ptr Header)as(ix&Nm&_&R&_);exists ix;auto. }
split.
{ exists last,dir,origin,packet,records,zones,X;exact(conj Saved(conj eq_refl Clear)). }
split;[exact Live|split].
- exists z,h0,previous,prior,oldOwn,oldTx.
refine(conj Top(conj Prefix(conj More(conj Prior(conj Floor(conj Dom(conj Byte(conj Slots(conj Kept _))))))))).
intros q I W R T;exact(conj I(conj W(conj R T))).
- split.
+intros q(I&W&R&T);split.
*destruct(Each q I W R T)as(Pos&Apart&Other).
refine(conj Pos(conj _ Other)).
intros p l c k Part Seg;exact(Apart p l c k(or_introl Part)Seg).
*intros tx Limit.
pose proof Top as(_&_&_&_&_&Rows&_&Ready&_).
pose proof(YTu z sys bs tx h0 previous Rows Ready Slots(fun r J=>Kept r(in_or_app _ _ _(or_introl J))(Ready r J)))as Seed.
pose proof Live as(h&H&_).
exact(YNr z sys h0 oldOwn bs oldTx arr previous prior tx v prev q Top Prefix Live More(N.le_trans _ _ _(Floor h H)(Limit h H))Seed I R).
+split.
{ destruct Facts as(parts&_&_&Pair&_&_&_&Ac&St&_).
exact(YTP last sys Ac St Pair). }
split.
{ intros h ix H Name Ready.
destruct Facts as(parts&_&_&_&Buf&Cat&_&_&St&_&Storage).
destruct(Storage h H Header)as(st&K&_&Good&Clear0&Low&_).
assert(ix=st).
{ refine(Yba sys h h ix st(YaQ sys h ix Ready) (YaQ sys h st Good)_);rewrite Name in K;now injection K. }
subst st;refine(conj Clear0(conj Low _)).
destruct(St h ix H Name Ready)as(top&Pt&Nm&R).
pose proof(proj1 Cat)as P;unfold Yn in Pt,P;rewrite P in Pt;injection Pt as<-.
exact(Buf ix Nm R). }
intros h ix H Name Ready.
destruct Facts as(parts&_&_&_&_&_&_&_&_&_&Storage).
destruct(Storage h H Header)as(st&K&_&Good& (_&_& (w&item&Other&Gap) &_) &_).
destruct(live_cache_unique sys v prev w item Live Other)as(_& ->).
assert(ix=st).
{ refine(Yba sys h h ix st(YaQ sys h ix Ready) (YaQ sys h st Good)_);rewrite Name in K;now injection K. }
subst ix;intros p k c l Seg Part;destruct(Gap c l p k Part Seg);[now right|now left].
Qed.
Definition YGN(Inner:table_instance->Prop)c l:=exists q,Inner q/\YV q c l.
  Lemma Y6z(s t:S)h:Yn s h -> (exists ix,FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo ix)) /\YaB s h ix) ->FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) -> (forall p,FLOOKUP(globals s)(Yag true)=Some(ValWord p) ->YRc s t p) ->YrP s t.
Proof.
intros Ptr(ix&Name&R)Key Keep top q P N Q.
rewrite Key,Name in N;injection N as Eq.
pose proof(YIe s t h top ix q(YaQ s h ix R)(YaQ t top q Q)(eq_sym Eq)(Keep _ Name))as E.
subst q;exists h;auto.
Qed.
End QA2.
Module Qcn2.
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
Import QdO Qb5 QeB QlO QcF Qab QN Qau Qat Qae QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QmH Qla QlT.
Import QJK QsY QCf.
Import QmO QQ.
Import QR3 Qa9 QZv.
  Definition Yixo(s t:S)dir:=exists hp ps rs zs ix,YcW s hp dir ps rs zs/\ FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) /\ YaB s hp ix/\ FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") /\ FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) /\ forall c l,YeW s hp dir ps rs zs c l \/YV ix c l ->forall a,YD c l a ->memory t a=memory s a.
Lemma YZr(s t:S)dir tx top:Yixo s t dir ->mapped s ->Yn t top ->(forall hp,Yn s hp ->w2n hp<=w2n tx) ->w2n tx<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->YOA s t/\ forall area,Yin s(Yc0 area) ->Ydp t dir(Yc0 area tx).
Proof.
intros(hp&ps&rs&zs&ix&D&Name&Ready&A&I&Keep)M Ptr Limit Post Dom Byte.
pose proof(Limit hp(proj1 D))as End.
assert(Grow:w2n hp<=w2n top)by lia.
split.
- intros h r P R N.
assert(New:YaB t top ix).
{ destruct Ready as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes ix)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg Inside;exact(Keep b len(or_intror Seg)a Inside). }
rewrite I,Name in N;injection N as Same.
pose proof(Yba t top h ix r(YaQ t top ix New) (YaQ t h r R)Same)as E;subst r.
exists hp;exact(conj(proj1 D)(conj Ready Name)).
- intros area Seed.
destruct(YisC s t dir _ hp top ps rs zs ix(Seed hp dir(proj1 D)(proj1(proj2 D)))D Name Ready M Ptr Grow Dom Byte A I Keep)as(h&p&r&z&Cat&Read&Idx&Lists).
assert(Ext:forall b k,Yc0 area hp b k ->Yc0 area tx b k).
{ intros b k(B&G);split;[lia|exact G]. }
exists h,p,r,z;refine(conj Cat(conj _(conj _ _))).
+intros b k J;exact(Ext b k(Read b k J)).
+intros q N R b k J;exact(Ext b k(Idx q N R b k J)).
+intros ad J k;exact(YEL t _ _ ad _ _ Ext(Lists ad J k)).
Qed.
Import Qcb QlC Qaz.
  Definition Yixp(s:S)dir c l:=forall hp ps rs zs index,YcW s hp dir ps rs zs ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo index)) ->YaB s hp index ->YeW s hp dir ps rs zs c l \/YV index c l.
Lemma Yixq(s:S)dir hp ps rs zs index c l:YcW s hp dir ps rs zs ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo index)) ->YaB s hp index ->YeW s hp dir ps(Yud s hp dir)zs c l \/YV index c l ->Yixp s dir c l.
Proof.
intros D Name Ready Piece top p r z ix Cat N R.
pose proof(proj1 D)as H;pose proof(proj1 Cat)as T;unfold Yn in H,T;rewrite H in T;injection T as<-.
destruct Piece as[J|J].
- left;exact(YHR _ _ _ _ _ _ _ _ _ _ Cat J).
- right;assert(index=ix).
{ refine(Yba s hp hp index ix(YaQ s hp index Ready) (YaQ s hp ix R)_);rewrite Name in N;now injection N. }
now subst ix.
Qed.
Lemma Y32(s t:S)bo arr pl rows n bs cell dir:YbR s bo arr pl rows n bs cell ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord dir) ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->Ycf(Yixp s dir)s t ->w2n(YE bs)+52<=w2n dir/\Yixo s t dir.
Proof.
intros(_&_& (h&log&buf&items&ix&H&_&_&_&_&_&_&_&_&_&N&_&_&R&_) &hp&directory&ps&rs&zs&kb&low&D&_& (Floor&_) & (Bound&_) &_&Key&_)Name A I Keep.
pose proof(proj1 D)as P;unfold Yn in H,P;rewrite P in H;injection H as<-.
pose proof(proj1(proj2 D))as Tab;rewrite Name in Tab;injection Tab as<-.
split;[lia|].
exists hp,ps,(Yud s hp dir),zs,ix.
refine(conj(YNb _ _ _ _ _ _ D)(conj N(conj R(conj A(conj I _))))).
intros c l Piece a In;exact(Keep c l a(Yixq _ _ _ _ _ _ _ _ _ D N R Piece)In).
Qed.
End Qcn2.
Module Qcn3.
Import Q7m Q2O QciA QM1 Q9B QtP Q0C Qa9 QeN.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.
Import QaD QcD Qb5 Qas QeN QT QtM Qb3 QH9 QqU QJ Qab QpH QqH QPv QBj QGa QQj QBs Qlq QN Qau Qat QAW QfA Qae QFn Q69 QlC QaT QDm.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QciB Qcj2 Qcj3 Qcj4 QIe Q8k QdO QxX Qlq QAW.
Import QA2 QPv Qq5 QTJ Q4l Qe5 Qcn2.
  Lemma Y8E(sys b:S)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first v prev hp0 registry oldRegions P initialX(Q:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in Yixl sys bs arr prev hp0 registry oldRegions P ->Yay sys v prev -> (forall h,Yn sys h ->w2n h<=w2n tx) -> (forall c l,Q c l ->forall p k,P p k ->YU c l p k) ->FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir) ->memaddrs b=memaddrs sys ->be b=be sys ->Ycf P sys b ->w2n msg+176<=w2n packet ->96<=w2n stop-w2n packet ->Yd2 b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=>YZh(YA6 P)initialX hp0 hp packet/\ YlM registry oldRegions records zones/\ exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yo ix)) /\ Yaw ix=60/\Yry b hp parts records zones ix) ->Yd2 b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=> (exists origin registry regions,Yd6 initialX origin b hp registry regions packet/\YgV b hp dir registry regions initialX/\ YlM registry regions records zones/\ (forall c k,regions c k ->(c=packet/\ k=96) \/ (Ymv tx prev c k/\(forall p0 k0,Q p0 k0 ->YU p0 k0 c k))) /\ forall ad r,registry ad r -> (forall c k,YV r c k ->Ymv tx prev c k/\(forall p0 k0,Q p0 k0 ->YU p0 k0 c k)) /\Ymv tx prev ad 24/\(forall p0 k0,Q p0 k0 ->YU p0 k0 ad 24)) /\ exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yo ix)) /\ Yaw ix=60/\Yry b hp parts records zones ix).
Proof.
intros owns(last&oldDir&prior&oldPacket&records0&zones0&oldX& (ws&pl0&msg0&Old&Accounts&_&_&_&Name&Grow&Dom0&Byte0&Keep0) & -> &Clear)Live Limit Apart DirName Dom1 Byte1 Keep1 Room Size(Runtime&hp&parts&records&zones&old&fresh&index&A&B&C&E&F1&G&H&J&K&M&N1&O&Q1&R&T&V&W& (Heat&Reserve&Private&Named) &IX).
rewrite DirName in Name;injection Name as<-.
pose proof Live as(top&Ptr0&_).
pose proof(Grow top Ptr0)as Low;pose proof(Limit top Ptr0)as End.
destruct(Clear top Ptr0)as(Spans&_& (w&item&Other&Gap) &_).
destruct(live_cache_unique sys v prev w item Live Other)as(_& ->).
assert(Earlier:forall p k,Yisr registry oldRegions p k ->Ymv tx prev p k/\(forall c l,Q c l ->YU c l p k)).
{ intros p k Seg.
assert(Seg0:Ynj last hp0 dir registry oldRegions oldX p k)by(left;exact Seg).
specialize(Spans p k(or_introl Seg0));destruct Spans as(L&S0&U).
split;[|intros c l Part;exact(Apart c l Part p k Seg0)].
unfold Ymv;split;[lia|split;[lia|split;[lia|]]].
intros c l Part;destruct(Gap c l p k Part(or_introl Seg0));[now right|now left]. }
assert(Cells:forall a,Yisp registry oldRegions a ->memory b a=memory last a).
{ intros a Cell;destruct(Yiss _ _ _ Cell)as(p&k&J0&In).
exact(eq_trans(Keep1 p k a(or_introl J0)In)(Keep0 p k a(or_introl J0)In)). }
pose proof(eq_trans Dom1 Dom0)as Dom;pose proof(eq_trans Byte1 Byte0)as Byte.
assert(Dir:forall c k,YT2 last hp0 dir 20 24(YtK registry oldRegions oldX)c k ->forall a,YD c k a ->memory b a=memory last a).
{ intros c k J0 a In;exact(eq_trans(Keep1 c k a(or_intror J0)In)(Keep0 c k a(or_intror J0)In)). }
split;[exact Runtime|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]).
refine(conj(conj Heat(conj _ Named))IX).
destruct Runtime as(h&os&fs&wm&Ptr&Align&Bound&_&Tx&Fence&_&_&_&_&_&_&_&_&_&Span).
assert(h=hp)by(unfold Yn in A,Ptr;rewrite A in Ptr;now injection Ptr);subst h.
destruct(Span packet(w2n stop-w2n packet)(or_intror(conj eq_refl eq_refl)))as(_&_&Top).
assert(New:w2n hp0<=w2n packet)by lia.
assert(Fit:w2n packet+96<=w2n hp)by lia.
exists b,registry,(YBW oldRegions packet).
refine(conj _(conj _(conj _ _))).
- exact(Yisq last b hp0 hp registry oldRegions oldPacket packet initialX(conj(proj1(proj1 Old))(proj2 Old))New Fit A Align Bound Dom Byte Cells(Yisw prior last oldX hp0 hp registry oldRegions oldPacket packet initialX dir Old Reserve)).
- exact(Yisy last b hp0 hp dir registry oldRegions oldX packet initialX Accounts Reserve New Fit Dom Byte(proj1(proj2 B))Dir).
- refine(Yisx prior last oldX hp0 registry oldRegions oldPacket packet records zones records zones Old Private _ _ _).
+intros;now left.
+intros;now left.
+destruct(proj2(proj1 Heat))as(Record&List);split.
*intros ad I;specialize(Record ad I);unfold YU in*;lia.
*intros ad i p len I L;specialize(List ad i p len I L);unfold YU in*;lia.
- split.
+intros c k[(Old0&Ne)|Packet];[right;exact(Earlier c k(or_introl(conj Old0 Ne)))|now left].
+intros ad r I;split.
*intros c k Seg;apply Earlier;right;exists ad,r;exact(conj I(or_intror Seg)).
*apply Earlier;right;exists ad,r;exact(conj I(or_introl(conj eq_refl eq_refl))).
Qed.
End Qcn3.
Module Qcn4.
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
Import QdO QcD Qb5 QeB QlO Qab QN Qau Qat Qae QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QmH Qla QlT.
Import QJK QDx QCf.
Import QmO QpH QBj QcYH QcXH Qn9.
  Lemma Y2o(sys s b:S)dir tx top index old prev:Yj b=Yj s ->Yn b top ->FLOOKUP(globals b)(Yag false)=Some(ValWord(Yo index)) ->YaB b top index ->Ydp s dir(Yc0(YhD sys)tx) ->Yay sys old prev -> (forall w q,Yay s w q ->Yo7 tx prev q) ->YkY s dir/\YnV s dir tx.
Proof.
intros Frame Ptr Name Ready Area Old Step.
change(Yn(Yj b)top)in Ptr.
change(FLOOKUP(globals(Yj b))(Yag false)=Some(ValWord(Yo index)))in Name.
change(YaB(Yj b)top index)in Ready.
rewrite Frame in Ptr,Name,Ready.
change(Yn s top)in Ptr.
pose proof Area as(h&ps&rs&zs&D&Read&Idx&Lists).
pose proof(proj1 D)as Hp;unfold Yn in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
pose proof(YhcA s h dir ps rs zs _ D Lists)as Zones.
split;split.
- exists h,ps,rs,zs,index;refine(conj D(conj Name(conj Ready _))).
intros v q Live p k[J|J].
+pose proof(Yon s h dir ps rs zs D p k J)as(Low&Width&_).
destruct(Read p k J)as(End&Gap).
exact(Step v q Live p k Low ltac:(lia)End(Gap old prev Old)).
+change(YaB s h index)in Ready.
pose proof(YKA s h index p k(YaQ s h index Ready)J)as(Low&Width&_).
pose proof(proj1 Ready)as Base;unfold sourceBase in Base.
destruct(Idx index Name Ready p k J)as(End&Gap).
exact(Step v q Live p k ltac:(lia)ltac:(lia)End(Gap old prev Old)).
- exists h,ps,rs,(YiZT(YI5 zs(fun _ _=>Yc0(YhD sys)tx))).
split;[exact(YiZU s h dir ps rs _ Zones)|].
intros v q Live c k Seg ad j p n Known[[Z(a&len& (Bound&Gap) &Lo&Hi)]Size].
destruct Zones as(_&_&_&Bounds&_& [_ _ Cov _ _ _]).
destruct(Cov ad j p n Known(conj Z(ex_intro _ a(ex_intro _ len(conj(conj Bound Gap) (conj Lo Hi))))))as(x&m&R&L&U).
destruct(Bounds x m R)as(Low&_).
refine(Step v q Live p n ltac:(lia)Size ltac:(lia)_ c k Seg).
intros y l J;destruct(Gap old prev Old y l J);unfold YU;lia.
- exact(YicN s dir tx _ Area).
- exists h,ps,rs,(YI5 zs(fun _ _=>Yc0(YhD sys)tx)).
split;[exact Zones|].
intros ad j p n Known[_(a&len& (Bound&_) &Lo&Hi)];left;lia.
Qed.
End Qcn4.
Module Q7a.
Import Q9B QtP QJG QQL QcP Q0C QCj QcTe QDT Qa9 QBY QeN.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.
Import QcD Qas QeN QT QH9 QJ Qab QpH QqH QPv QBj QGa QQj QBs QBY QN Qau Qat QAW QfA QuJ Qae Q69 QlC QaT Qbm QDm.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QM1 Qti Qbb QUd QtP QQL QhN Qq5.
Theorem Yixr(sys build mid s:S)bs tx arr next sources w prev Inner:Yay sys w prev ->YHe sys bs arr(YxA bs prev)Inner ->(exists h,Yn sys h/\w2n h<=w2n tx) ->memaddrs s=memaddrs sys ->be s=be sys ->w2n bs+72<=w2n arr ->YiR6 build mid bs ->Yp5 mid s bs tx sources ->mark_step build s bs tx ->history_cache_origin sys tx arr next ->account_snapshot sys build bs tx ->(forall q,Inner q ->target_clear sys bs tx arr q ->Ycf(YV q)sys s) ->YinO s bs tx arr next.
Proof.
intros Live(z&h0&previous&prior&oldOwn&oldTx&Top&Prefix&More&Prior&Floor&Dom&Byte&Slots&Kept&Each) (hp&Ptr&Bound)Same Endian Order StableB St MarkStep Cache FromSys Carry.
pose proof Top as(_&_&_&_&_&Rows&_&Ready& (Group&_) &_&_&Bounds&_).
pose proof(w2n_lt arr)as Cap.
pose proof(w2n_lt h0)as CapTop.
pose proof(YTu z sys bs tx h0 previous Rows Ready Slots(fun r I=>Kept r(in_or_app _ _ _(or_introl I))(Ready r I)))as Seed.
pose proof(YiR9 build mid s bs StableB(YiRG mid s bs tx sources ltac:(lia)St))as Snapshot.
pose proof(Ych z build s bs tx(Ych z sys build bs tx Seed FromSys)(conj Snapshot MarkStep))as Whole.
set(spec:=Build_record_table 32 20 24 32).
assert(J:List.In spec block_rows)by(unfold spec;cbn;tauto).
destruct(YA2 _ _ _ Rows spec(in_or_app _ _ _(or_introl J)))as(br&Ib& (_&Field) &_).
pose proof(proj1(proj1 Whole spec J z h0 br(Ready br Ib)Field(fun _ _ _ _ _=>eq_refl)))as Final.
pose proof(N.le_trans _ _ _(Floor hp Ptr)Bound)as End.
specialize(Prior tx End).
pose proof(YNr z sys h0 oldOwn bs oldTx arr previous prior tx w prev)as GuardAll.
assert(Guard:forall q,List.In q prior ->YaB z h0 q ->target_clear sys bs tx arr q).
{ intros q I R;exact(GuardAll q Top Prefix Live More End Seed I R). }
exists z,h0,previous,prior,oldTx,oldOwn.
refine(conj Top(conj Prefix(conj End(conj Prior(conj(eq_trans Final(eq_sym Field)) (conj(eq_trans Same Dom) (conj(eq_trans Endian Byte)(conj _(conj _(conj _ _)))))))))).
- intros outer I Name.
exact(proj2(proj1 Whole spec J z h0 outer(Ready outer I)Name(fun _ _ _ _ _=>eq_refl))).
- intros q I Width ReadyQ Target b k a Seg Cell.
exact(eq_trans(Carry q(Each q I Width ReadyQ Target) (Guard q I ReadyQ)b k a Seg Cell) (Kept q(in_or_app _ _ _(or_intror I))ReadyQ b k a Seg Cell)).
- intros q I R b k c len High Seg.
pose proof R as(Base&_&Stride&Contents).
destruct(Yh1 z h0 _ _ _ _ Contents Base Stride c len Seg)as(Beg&Size&Fit).
destruct(N.lt_ge_cases(w2n b)(w2n tx))as[Early|Late];[|right;lia].
destruct(Guard q I R)as(_&_& (w0&prev0&Live0&Away) &_).
destruct(Cache w0 prev0 Live0)as(item&Step&FromMid).
enough(Clear:YU c len b k)by(destruct Clear as[C|C];[now right|now left]).
refine(Step c len Beg ltac:(lia)ltac:(lia)_ b k(FromMid b k High Early)).
intros p l Piece;destruct(Away p l c len Piece Seg)as[C|C];[now right|now left].
- intros h old O D r I b k Seg;destruct(N.lt_ge_cases(w2n b)(w2n tx))as[Early|Late];[|left;lia].
right;right;exact(Y6T z s bs tx h0 previous Rows Ready Whole h old O D r I b k Seg Early).
Qed.
Theorem Yixs(sys build mid s:S)bs tx arr next sources w prev Inner:Yay sys w prev ->YHe sys bs arr(YxA bs prev)Inner ->Yn sys tx ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_merge_tx_into_block)s ->w2n bs+72<=w2n arr ->YiR6 build mid bs ->Yp5 mid s bs tx sources ->mark_step build s bs tx ->history_cache_origin sys tx arr next ->account_snapshot sys build bs tx ->(forall q,Inner q ->target_clear sys bs tx arr q ->Ycf(YV q)sys s) ->YinO s bs tx arr next.
Proof.
intros L R H P.
exact(Yixr sys build mid s bs tx arr next sources w prev Inner L R(ex_intro _ tx(conj H(N.le_refl _))) (YbH _ _ _ _ P) (QUd.reached_byte_order _ _ _ _ P)).
Qed.
Theorem YQV(sys build:S)bs tx arr extra Inner:YHe sys bs arr extra Inner ->w2n arr+128<=w2n tx ->account_snapshot sys build bs tx ->Ye3 build bs arr.
Proof.
intros(z&h0&previous&prior&oldOwn&oldTx&Top&Prefix&More&Prior&Floor&Dom&Byte&Slots&Kept&Each)Order FromSys hp old Table Fresh r I b k Seg.
pose proof Top as(_&_&_&_&_&Rows&_&Ready& (Group&_) &_&Gap&Bounds&_&Key&_).
pose proof(YTu z sys bs tx h0 previous Rows Ready Slots(fun r I=>Kept r(in_or_app _ _ _(or_introl I))(Ready r I)))as Seed.
destruct(N.lt_ge_cases(w2n b) (w2n tx))as[Early|Late].
- destruct(Y6T z build bs tx h0 previous Rows Ready(Ych z sys build bs tx Seed FromSys)hp old Table Fresh r I b k Seg Early)as(q&Q&Piece).
exact(Gap q(in_or_app _ _ _(or_introl Q))_ _ b k(conj eq_refl eq_refl)Piece).
- left;unfold Yds;lia.
Qed.
End Q7a.
Module QGg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QJ QT QN QG Qab QaH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QgW ProtectedGlobal QtT QaRm.
Local Abbreviation sys:=(Yh guestFn_process_checked_system_transaction).
Import QgG Qb9 Qbd QaW.
Import QbU.
Definition Yixt(p:prog 64):=match p with|panLang.Call _ f[]=>bool_decide(f=strlit "incorporate_tx_into_block") |_=>false end.
Example receipt_output_cut:forallb(cut_entry YiI Yixt YwV)(functions guestAst)=true/\ YfA YiI Yixt YwV QG.entry_call=true/\ YfA YiI Yixt YwV YaY=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YAq {F}(start s:state 64 F):code start=Yi ->reached QG.entry_call start YaY s ->exists out,reached QG.entry_call start Yaq out/\reached Yaq out YaY s.
Proof.
intros C At;destruct receipt_output_cut as(Closed&Allowed&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _ C Allowed Bad At)as(q&out&Mark&Root&Tail).
pose proof(Yc7 YiI _ _ _ _ C Root Mark)as Member.
destruct block_output_dominates_messages as(_&_&_&Unique&_).
rewrite Unique in Member;destruct Member as[<-|[]];exists out;auto.
Qed.
End QGg.
Module QUb.
Import QRL QUF QSO QT7 QlC QCj.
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
Import panLang.
Import QaD QqW QSi QF5 Qev Qas QB8 QeN QT Qb3 Qan QH9 Qgo Qht QzC Qya Qba QnJ Qai QJ Qab QGa QBY QG3 QaR QN Qau QG Qaz QvS Qtz Qr3 QuN QfA QdZ QQS QGf Qat QaT.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Theorem Yixu input ctxt s0 k sys scan last final ws(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources(wlo:N)(watched:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ybf scan ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->let cut:=Ydx arr in let wanted:=Yf6 pl bo in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>Yj9 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Yc3 u bs tx buf arr msg owns X/\Yhf u hp0 sources X/\Yll u bs bo buf(Yc9 sources) /\(Yp5 scan u bs tx sources/\mark_step scan u bs tx) /\(YbF scan msg ->YlA u msg) /\Yin0 cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcB bentry bs ->YcB u bs) /\(YnK bentry bs bo arr tx buf wlo u/\(forall a,YD tx 72 a ->memory u a=memory bentry a))) /\YbA u msg) /\Ymf scan u tx wanted/\YjN scan u tx in FLOOKUP(globals sys)Ybm=Some(ValWord buf) ->forall reserve X,YoQ reserve scan bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Yc3 scan bs tx buf arr msg owns X ->Yhf scan hp0 sources X ->Y7 scan bs tx msg fence first(fun b n=>owns b n \/Yc9 sources b n) -> (forall p k,Yc9 sources p k ->w2n fence<=w2n p) ->Y0M cut scan scan bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources -> (YcB bentry bs ->YcB scan bs) ->YnK bentry bs bo arr tx buf wlo scan -> (forall a,YD tx 72 a ->memory scan a=memory bentry a) ->YbA scan msg ->w2n bs<=w2n dir ->w2n bs+80<=w2n buf ->w2n arr+128<=floor ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf -> (forall a,wanted a ->Yew owns lo bs arr buf a) ->Yhu scan tx hp0 outer sources ->Yaj bs tx ->w2n(YE bs)+52<=w2n bo ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->YbF scan msg ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->evaluate(Ybf,scan)=(Some(panSem.Return rv),last) ->lower<=clock last ->FLOOKUP(globals scan)(strlit "ws")=Some(ValWord ws) ->Yj final=Yj last -> (forall p k,watched p k ->X p k) -> (forall item,YhF scan ws bs pl cut X item ->Yimq scan bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item watched) ->Ycf watched scan final.
Proof.
intros D start Sys Path U P cut wanted owns Tables Inv Key reserve X(Reg&Window&Sep&Read&Cover)Work Rows Rt Above Payload Link Carry Tx Stable DirFloor Before Floor Bo Arr Hi Align Words Directory Order BO Input Sponge PL Room Size Warm Time Run Cut Name Exit Inc Context.
pose proof(YiRK scan dir buf tx reserve Window)as Span.
assert(HeadFloor:YWv scan bs).
{ intros hp ix Pt Named Rd;pose proof(proj1(Span hp ix Pt Named Rd(Yo ix)88(or_introl(conj eq_refl eq_refl))));lia. }
pose proof(Yin7 scan bs tx msg fence first bo buf dir owns(Yc9 sources)Rt Span Before Hi Above)as Peers.
pose proof(Yhbz scan bs tx msg fence first owns sources Rt)as St.
assert(Hdr:YbF scan msg ->YlA scan msg).
{ destruct Rt as(h&os&fs&ws0&_&_&_&_&Bound&FM&_).
exact(Yh4g scan msg dir tx Span ltac:(lia)). }
assert(PayloadW:Yin0 cut scan scan bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched).
{ split;[|split;[exact Inc|intros p len a J C;reflexivity]].
destruct Payload as(L&w&item&W&Data&Band&High).
rewrite Name in W;injection W as<-.
split;[exact L|exists ws,item;exact(conj Name(conj Data(conj Band(conj High(Context item Data)))))]. }
assert(Initial:Inv scan).
{ split;[split;[exists X|exact Stable]|].
- exact(conj(conj Reg(conj Cover(conj Sep HeadFloor)))(conj Work(conj Rows(conj Peers(conj(conj St(YJg scan scan bs tx eq_refl))(conj Hdr(conj PayloadW(conj Link(conj Carry Tx))))))))).
- exact(conj(YDd scan scan tx wanted eq_refl)(YQ7 scan tx)). }
pose proof Order as(BsKey&_).
assert(Min:sourceBase<=w2n bs)by(unfold sourceBase;change(w2n YG)with 2701132496 in Sponge;lia).
assert(End:w2n cut+176=w2n arr+128)by(apply Y7M;lia).
pose proof(Yin4 cut input ctxt s0 k sys scan last scan bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources wlo watched D Sys Path U P Key Initial ltac:(lia)Floor Min ltac:(lia)ltac:(lia)ltac:(lia)ltac:(pose proof(w2n_lt arr);lia)ltac:(lia)Hi Align Words Directory ltac:(lia)BO Bo Arr BsKey Input Sponge PL ltac:(lia)ltac:(lia)Room Size Order ltac:(lia)Warm Time Run Cut)as Done.
destruct Done as(((_&_&_&_&_&_&_& (_&_&Keep) &_) &_) &_).
intros p len a J C;exact(eq_trans(f_equal(fun z=>memory z a)Exit)(Keep p len a J C)).
Qed.
End QUb.
Module QVG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas QcF Qat QcC.
Open Scope N_scope.
Import alignment.
Import QeK.
Import QRL QB0 QtP Qn9 QcD QqW QQS.
Import HostMemory.
Lemma Yixv(sys b mid:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop cut ws item X q c len:let single:=fun p k=>p=c/\k=len in target_clear sys bs tx arr q ->YV q c len ->w2n buf+64<=w2n c ->Yjo b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len single ->Ywo mid dir buf tx single -> (forall w prev,Yay sys w prev ->Yo7 tx prev item) ->YhF mid ws bs pl cut X item ->forall Y actual,YhF mid ws bs pl cut Y actual ->Yimq mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop actual single.
Proof.
intros single(Span&_& (w&prev&Live&Sep) &_)Seg Low((Rt&hp&parts&records&zones&old&fresh&ix&H&B&C&D&E&F1&G&I&J&K&L&M&N1&O&P&Q&R& (Heat&Protect) &IX) &Wide&_&Kai)Window Move(_&_& (_&Slot) &_&_& (h&Ready) &_)Y actual(_&_& (_&Slot') &_&_& (top&Now) &_).
assert(actual=item).
{ apply(Yba mid top h actual item(YaQ mid top actual Now) (YaQ mid h item Ready));rewrite Slot in Slot';now injection Slot'. }
subst actual.
destruct(Span c len Seg)as(Base&Width&End).
split;[split|split;[|split]].
- exact(YeA mid bs tx msg fence first _ _ Wide(fun _ _ A=>or_intror A)).
- exists hp,parts,records,zones,old,fresh,ix;do 17(split;[assumption|]).
refine(conj(conj Heat _)IX);intros p k[-> ->];exact Protect.
- intros flag a r Ptr Named Good p k z l S Z;destruct flag.
+destruct(proj2(proj2(proj2(Window a r Ptr Named Good z l Z)))p k S);[now right|now left].
+exact(Kai a r Ptr Good Named p k z l(or_introl S)Z).
- intros p k z l[-> ->]Z.
destruct Wide as(hp0&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(proj1(Bounds c len(or_intror(conj eq_refl eq_refl))))as Base88.
refine(Move w prev Live c len ltac:(lia)ltac:(lia)End _ z l Z).
intros x m X0;destruct(Sep x m c len X0 Seg);[now right|now left].
- intros p k[-> ->];auto.
Qed.
End QVG.
Module QM2.
Import QUb QVG QtP Qn9 QB0 QlC Qzj QKQ.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import QaD Qhr QcD Qzj Qb9 Qev Qas QeN QT Qag QU Qb3 Qan Qht QzC QGf Qba QnJ Qc1 Qai Qaf QJ QbR Qab QpH Qd3 QDw QqH QBj QGa QBs QCc QY QN Qat QG Qaz QvS Qyq Qr3 QfA QuJ Qcv QbU QdZ QH0 QBZ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Theorem Yixw input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin(seed:word 64->N->Prop)q(c:word 64) (len:N):let single:=fun p k=>p=c/\k=len in let retained:=fun p k=>seed p k \/single p k in let reserve:=fun p k=>YdL(Ydx arr)item p k \/single p k in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YoQ reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,retained p k ->X p k) /\Reg u X/\Yc3 u bs tx buf arr msg owns X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->reached YaY en Ybb b ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)Ybm=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock final ->Yjp b bs tx buf arr ->Ye3 b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->Ya1 start ws ->YbF b msg ->Yj b=Yj en ->Yj1 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall w q,Yay en w q ->Ylg bs arr tx packet q/\YhB bs buf q) ->YkY en dir ->Yay en ws item ->Ylu tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->YnV en dir tx ->96<=w2n stop-w2n packet ->Ym6 tailfin en tx packet ->YBc item seed(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->evaluate(Ybb,b)=(None,final) ->let High:=YdL(Ydx arr)item in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaY en ->FLOOKUP(globals sys)Ybm=Some(ValWord buf) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Ybe start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir -> (forall a,Yf6 pl bo a ->Yew owns lo bs arr buf a) ->target_clear sys bs tx arr q ->YV q c len ->w2n buf+64<=w2n c -> (forall w prev,Yay sys w prev ->Yo7 tx prev item) ->Yjo b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len single ->Ycf single b final.
Proof.
intros single retained reserve owns Reg Tables D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket Run High.
intros RootSys ToEn Key Time Input Sponge DirFloor Words Clear Seg LowC Move Seed.
assert(HighSeed:forall p k,High p k ->retained p k).
{ destruct Iterator as(_&_&chosen&_&_&_&_&Parts&_).
intros p k H;left;exact(proj2(Parts p k)(or_introl H)). }
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Build)))as CodeB.
destruct(YeAw b final CodeB Run)as(first_head&mid&_&_&_&Site&_).
destruct(history_account_scan_over input ctxt s0 fuel out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin retained reserve seed(fun _ _ J=>or_introl J) (fun _ _ J=>or_introl J)D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket Run Site)as(Transport&StableB&_&SepMid&_&Link&Carry&Tx& (last&rv&Eval&Exit&Clock) &KeepBlock&_&_&_&X&Ext&RegX&WorkX&h0&outer&sources&hp&old&fresh&warm&Ptr&Dir&Rows&Peer&Floor&Pair&Look&Sep&Directory&Use&MidData&_&_&Payload).
destruct Use as(Above&Use);destruct Use as((_&Rt&_) &WarmMid&_&RowX).
assert(InFence:forall p k,Yc9 sources p k ->w2n fence<=w2n p).
{ pose proof Rt as(_&_&_&_&_&_&_&_&_&FM&_).
intros p k(r&J&W&Part);pose proof(Ymk tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);lia. }
assert(Name:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws)).
{ pose proof LiveEntry as(_&_&_&_&_&Bind&_).
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Root Sys))as C.
rewrite(proj2(Yaf _ _(proj1 ws_pointer_after_init)Ybb b _ _(YN _ _ C _ _ Build)eq_refl Site)).
change(FLOOKUP(globals(Yj b))(strlit "ws")=Some(ValWord ws));rewrite Frame;exact Bind. }
assert(PlLow:88<=w2n pl)by(change(w2n YG)with 2701132496 in Sponge;lia).
assert(Kept:Ycf single mid final).
{ refine(Yixu input ctxt s0 fuel sys mid last final ws b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower h0 outer sources lo single D RootSys(reached_trans _ _ _ _ _ _ ToEn(reached_trans _ _ _ _ _ _ Build Site))U P Key reserve X RegX WorkX RowX Rt InFence(Payload PlLow HighSeed)Link Carry Tx SepMid DirFloor Before ArrFloor BoArr88 ArrBuf Hi Align Words Directory Ord BO Input Sponge PL FitPacket ltac:(lia)WarmMid Time Eval ltac:(lia)Name Exit(fun p k J=>Ext p k(or_intror J))_).
refine(Yixv sys b mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(Ydx arr)ws item High q c len Clear Seg LowC(Transport c len LowC Seed)_ Move MidData X).
intros h ix Pt Nm Good p k J.
destruct(proj1(proj2 RegX)h ix Pt Nm Good p k J)as(Low0&Hi0&Buf0&Gap).
exact(conj Low0(conj Hi0(conj Buf0(fun a l Z=>Gap a l(or_intror Z))))). }
intros p k a J Cell.
exact(eq_trans(Kept p k a J Cell)(proj1(proj2(proj2(Transport c len LowC Seed)))p k a J Cell)).
Qed.
End QM2.
Module QWc.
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
Import QmH QBj QlO Qat QJ Qab QVm QUK QBs QqH QAW.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  End QWc.
Module QJ9.
Import QWc QPv.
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
Import QmH QBj QlO Qat QJ Qab QVm QUK QBs QqH QAW.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QV2 Qa9.
  End QJ9.
Module QUQ.
Import QM2 QJ9 QtP QlC QB0 Qzj Qau.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.
Import QaD Qb9 Qev Qas QeN QT QU Qb3 Qan Qht QzC Qba QnJ Qc1 Qai QbR QpH Qd3 QQj Qu9 QCc QN QG Qaz QfA QuJ Qcv QbU QdZ QWc QPv Qau QqU QvS QKQ QmH QBj QcD Qn9 QlO QtM Qat Qae QJ Qab QVm QUK QBs QqH Qlq QFn QAW Qb5 QCP QQS QGf QGa Qzj QdB QV2 QV3 Qyq QBD Qa9 QEj QJ9 Qla QKs.
Open Scope N_scope.
  Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem Yixx(sys t en b:S)prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns X seed item ws(p0:word 64)(k0:N):let retained:=fun p k=>seed p k \/(p=p0/\k=k0)in 88<=w2n p0 ->24<=k0 ->w2n p0+k0<=w2n tx ->Ydp b dir(Yij p0 k0) -> (forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->forall c k,YV ix c k ->YU p0 k0 c k) ->YBc item seed(w2n packet+96)t en bs pl rows n bo arr tx log buf msg fence first ->Yj b=Yj en ->Yay en ws item ->Ylu t en bs pl rows n bo arr tx log buf msg fence first packet stop ->Ylg bs arr tx packet item ->48<=w2n arr ->w2n bs<=w2n arr ->w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->YMW en dir ->YnV en dir tx ->Yay sys v prev -> (forall w0 i w q,Yay sys w0 i ->Yay en w q ->Yo7 tx i q) ->Yjp b bs tx buf arr ->YzB b ->YrP sys b ->(forall h,Yn sys h ->w2n h<=w2n tx) -> (forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->w2n dir<=w2n(Yo ix) /\Yau(YV ix)prev) ->Yb7 b tx ->named_storage_index_covered b X ->Yc3 b bs tx buf arr msg owns X ->Yd2 b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=> (exists origin registry regions,Yd6 X origin b hp registry regions packet/\YgV b hp dir registry regions X/\ YlM registry regions records zones/\ (forall c k,regions c k ->(c=packet/\ k=96) \/ (Ymv tx prev c k/\YU p0 k0 c k)) /\ forall ad r,registry ad r -> (forall c k,YV r c k ->Ymv tx prev c k/\YU p0 k0 c k) /\Ymv tx prev ad 24/\YU p0 k0 ad 24) /\ exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yo ix)) /\ Yaw ix=60/\Yry b hp parts records zones ix) ->exists Y,(forall p k,retained p k ->Y p k) /\ YoQ(fun p k=>YdL(Ydx arr)item p k \/(p=p0/\k=k0))b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y/\ Yc3 b bs tx buf arr msg owns Y.
Proof.
intros retained Low0 Width0 Bound0 Limit0 End0 Seed Frame Live Pub Bands Arr Bs Tx Order Cache Limits OldCache Reloc Prot Pair Origin Limit Old Name Index Work Input.
pose proof(Reloc v prev ws item OldCache Live)as Move.
destruct(YinH sys b bs tx msg fence first owns buf arr dir(YdL(Ydx arr)item) (proj1 Input)Prot Pair Origin Limit)as(Window&Sep).
{ intros h ix H N R.
destruct(Old h ix H N R)as(Dir&Away).
split;[exact Dir|].
intros p k c len((Seg&_) &_)Part.
destruct R as(Base&W&Wide&Content).
destruct(Yh1 _ _ _ _ _ _ Content Base Wide c len Part)as(L&Size&End).
specialize(Limit h H).
destruct(Move c len L ltac:(lia)ltac:(lia) (fun q l J=>Away c len q l Part J)p k Seg);[now right|now left]. }
assert(Extra:Ywo b dir buf tx(fun p k=>p=p0/\k=k0)).
{ refine(proj1(YinH sys b bs tx msg fence first owns buf arr dir(fun p k=>p=p0/\k=k0) (proj1 Input)Prot Pair Origin Limit _)).
intros h ix H N R;split;[exact(proj1(Old h ix H N R))|].
intros p k c len([-> ->] &_)Part;pose proof(End0 h ix H N R c len Part)as G;unfold YU in*;tauto. }
refine(YixZ t en b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns X seed item ws p0 k0 Low0 Width0 Bound0 Limit0 Extra Seed Frame Live Pub Bands Arr Bs Tx Order Cache Limits Window Sep Name Index Work _).
destruct Input as(Runtime&hp&parts&records&zones&old&fresh&index&A&B&C&D&E&F1&G&H&I&J&K&L&M&N1&O&P&Q& (Heat& (origin&registry&regions&Group&Accounts&Private&Earlier&Slots) &Named) &IX).
split;[exact Runtime|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]).
refine(conj(conj Heat(conj _ Named))IX).
exists origin,registry,regions;refine(conj Group(conj Accounts(conj Private _))).
intros p len Part.
assert(Clear:forall c k,Ymv tx prev c k ->YU p0 k0 c k ->YU p len c k).
{ intros c k Er Gap;destruct Part as[Part|[-> ->]];[|exact Gap].
exact(YinI t en bs pl rows n bo arr tx log buf msg fence first packet seed item prev Seed Move p len Part c k Er). }
split.
- intros c k Z;destruct(Earlier c k Z)as[(-> & ->)|(Pre&Gap)];[|exact(Clear c k Pre Gap)].
destruct Part as[Part|[-> ->]];[|left;lia].
destruct(YinA t en b bs pl rows n bo arr tx log buf msg fence first packet stop seed item ws Seed Frame Live Pub Bands Arr Bs Tx Order p len Part)as(_&_&_&_&Apart&_).
exact Apart.
- intros ad r Member;destruct(Slots ad r Member)as(Segs&RecordRange&RecordGap).
split;[intros c k Z;exact(Clear c k(proj1(Segs c k Z))(proj2(Segs c k Z)))|exact(Clear ad 24 RecordRange RecordGap)].
Qed.
Theorem Yixy input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX q0(p0:word 64)(k0:N):let single:=fun p k=>p=p0/\k=k0 in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->reached YaY en Ybb b ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->FLOOKUP(globals b)Ybm=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock final ->Yjp b bs tx buf arr ->Ye3 b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->Ya1 start ws ->YbF b msg ->Yj b=Yj en ->Yj1 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall w q,Yay en w q ->Ylg bs arr tx packet q/\YhB bs buf q) ->YkY en dir ->Yay en ws item ->Ylu tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->YnV en dir tx ->96<=w2n stop-w2n packet ->Ym6 tailfin en tx packet ->YpN(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->Yay sys v prev -> (forall w0 i w q,Yay sys w0 i ->Yay en w q ->Yo7 tx i q) ->YzB b ->YrP sys b ->(forall h,Yn sys h ->w2n h<=w2n tx) -> (forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->w2n dir<=w2n(Yo ix) /\Yau(YV ix)prev) ->Yb7 b tx ->named_storage_index_covered b initialX ->Yc3 b bs tx buf arr msg owns initialX ->Yd2 b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=> (exists origin registry regions,Yd6 initialX origin b hp registry regions packet/\YgV b hp dir registry regions initialX/\ YlM registry regions records zones/\ (forall c k,regions c k ->(c=packet/\ k=96) \/ (Ymv tx prev c k/\YU p0 k0 c k)) /\ forall ad r,registry ad r -> (forall c k,YV r c k ->Ymv tx prev c k/\YU p0 k0 c k) /\Ymv tx prev ad 24/\YU p0 k0 ad 24) /\ exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yo ix)) /\ Yaw ix=60/\Yry b hp parts records zones ix) ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->evaluate(Ybb,b)=(None,final) ->let High:=YdL(Ydx arr)item in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaY en ->FLOOKUP(globals sys)Ybm=Some(ValWord buf) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Ybe start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir -> (forall a,Yf6 pl bo a ->Yew owns lo bs arr buf a) ->target_clear sys bs tx arr q0 ->YV q0 p0 k0 ->w2n buf+64<=w2n p0 ->Ydp b dir(Yij p0 k0) -> (forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->forall c k,YV ix c k ->YU p0 k0 c k) ->Yjo b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p0 k0 single ->Ycf single b final.
Proof.
intros single owns D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator OldCache Move Pair Origin Limit Old Name Index Workspace Input PLName FitPacket Run High.
intros RootSys ToEn Key Time InputOrder Sponge DirFloor Words Clear Seg LowC Limit0 End0 Carry.
destruct(YIs item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
pose proof(proj1 Clear p0 k0 Seg)as(LowP&WidthP&BoundP).
refine(Yixw input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed q0 p0 k0 D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg _ KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Seed PLName FitPacket Run RootSys ToEn Key Time InputOrder Sponge DirFloor Words Clear Seg LowC(fun w r R0=>Move w r ws item R0 LiveEntry)Carry).
assert(TxPacket:w2n tx<=w2n packet).
{ pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&T&FM&_);lia. }
refine(Yixx sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns initialX seed item ws p0 k0 ltac:(lia)WidthP BoundP Limit0 End0 Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)Order ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Name Index Workspace Input).
Qed.
End QUQ.
Module QTs.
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
Import QN QaR Qau QmH QBj QlO Qat Qae QJ Qab QVm QUK QBs QqH QAW QmO QdO Qla QsY QEc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qas QB0 QaR.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QKs QrT QCf Qad QUn QTb QaT QtP QaJ.
Definition Ymo(Q:word 64->N->Prop)(c:word 64)(l:N):=forall p k,Q p k ->Yij p k c l.
Lemma Yixz(p:word 64)k b len:Yyy(Yij p k)b len ->Yij p k b len.
Proof. intros(q&n&G&Lo&Hi);unfold Yij,YU in*;lia. Qed.
  Theorem Ys9 {F}(s:state 64 F)hp dir ps rs zs(Q:word 64->N->Prop):YcW s hp dir ps rs zs -> (forall p k,Q p k ->Ydp s dir(Yij p k)) ->Ydp s dir(Ymo Q).
Proof.
intros Cat Each.
assert(Heap:forall top ps' rs' zs',YcW s top dir ps' rs' zs' ->top=hp).
{ intros top a b c C;pose proof(proj1 C)as P;pose proof(proj1 Cat)as P0;unfold Yn in P,P0;rewrite P0 in P;now injection P. }
exists hp,ps,(Yud s hp dir),zs.
split;[exact(YNb _ _ _ _ _ _ Cat)|split;[|split]].
- intros b len J p k I;destruct(Each p k I)as(top&a&b' &c&Alt&Read&_).
pose proof(Heap _ _ _ _ Alt);subst top.
exact(Read _ _(YHR _ _ _ _ _ _ _ _ _ _ Alt J)).
- intros item N R b len Seg p k I;destruct(Each p k I)as(top&a&b' &c&Alt&_&Idx&_).
pose proof(Heap _ _ _ _ Alt);subst top;exact(Idx item N R b len Seg).
- intros ad Need kind.
pose proof(catalog_lists _ _ _ _ _(proj2(proj2(proj2(proj2(proj2 Cat)))))ad(Need _ _ _ Cat)kind)as Res.
destruct Res as(l&d&n&c&A&W&B&C&D&E&G&H&_&_).
assert(Data:forall p k,Q p k ->Yij p k l 24/\Yij p k d(c*YtM kind)).
{ intros p k I;destruct(Each p k I)as(top&a&b' &c0&Alt&_&_&Lists).
pose proof(Heap _ _ _ _ Alt);subst top.
destruct(Lists ad(Need _ _ _ Alt)kind)as(l' &d' &n' &c' &A' &W' &_&_&_&_&_&H' &L' &R').
rewrite A in A';injection A' as<-.
destruct W as(V0&_&V16);destruct W' as(V0' &_&V16').
rewrite V0 in V0';injection V0' as<-;rewrite V16 in V16';injection V16' as Ec.
assert(Cs:c<dimword 64/\c'<dimword 64)by(pose proof(w2n_lt Yy);nia).
rewrite !N.mod_small in Ec by lia;subst c'.
exact(conj(Yixz _ _ _ _ L')(Yixz _ _ _ _ R')). }
exists l,d,n,c;do 8(split;[assumption|]);split.
+exists l,24;split;[intros p k I;exact(proj1(Data p k I))|lia].
+exists d,(c*YtM kind);split;[intros p k I;exact(proj2(Data p k I))|lia].
Qed.
Lemma Yiy0(parts:word 64->N->Prop)p k c l:Yyy parts p k ->(forall b n,parts b n ->YU b n c l) ->YU c l p k.
Proof. intros(b&n&I&Lo&Hi)A;specialize(A b n I);unfold YU in*;lia. Qed.
  Theorem Yiy1 {F}(b0 s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k:Yjo b0 s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k(fun c l=>c=p/\l=k) ->Ydp s dir(Yij p k).
Proof.
intros((_&hp&parts&records&zones&old&fresh&ix&H&Cat&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& (Cover&Rec&Zone)) &_) &_&_&Kai).
exists hp,parts,records,zones;split;[exact Cat|split;[|split]].
- intros b len[J|[(R& ->)|(ad&kind&R&Slot& ->)]].
+destruct J as(ks&ns&ord&pos&cap&_&_&_&_&Sep&Seg).
refine(Yiy0 parts p k b len Cover _).
intros q m I;destruct(Sep q m I)as(A&B&C&D).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];assumption.
+exact(Rec b R).
+destruct(catalog_lists _ _ _ _ _(proj2(proj2(proj2(proj2(proj2 Cat)))))ad R kind)as(l&d&m&c&A&_&_&_&_&_&_&_& (q&sz&I&Lo&Hi) &_).
rewrite A in Slot;injection Slot as ->.
pose proof(Zone ad kind q sz R I);unfold Yij,YU in*;lia.
- intros item N R b len Seg.
pose proof(Kai hp item H R N p k b len(or_introl(conj eq_refl eq_refl))Seg)as G;unfold Yij,YU in*;tauto.
- intros ad R kind.
refine(YEL s _ _ _ _ _ _(catalog_lists _ _ _ _ _(proj2(proj2(proj2(proj2(proj2 Cat)))))ad R kind)).
intros b len I;pose proof(Zone ad kind b len R I);exact H0.
Qed.
  Theorem Yiy2 {F}(s:state 64 F)bs tx msg fence first(owns Q:word 64->N->Prop):Y7 s bs tx msg fence first owns -> (forall p k,Q p k ->Y7 s bs tx msg fence first(fun c l=>owns c l \/(c=p/\l=k))) ->Y7 s bs tx msg fence first(fun c l=>owns c l \/Q c l).
Proof.
intros R Each;apply(Yf1J s bs tx msg fence first owns Q R).
- intros hp old fresh warm H Bl Tr Wa G r I p k c l J Seg.
destruct(Each p k J)as(top&os&fs&ws&Pt&_&_&_&_&_&_&_&_&_&Bl' &Tr' &Wa' &G' &_).
assert(Ro:forall r0,List.In r0((old++fresh)++warm) ->Ybl s hp r0)by(intros r0 K;exact(proj1(proj1 G r0 K))).
assert(Rn:forall r0,List.In r0((os++fs)++ws) ->Ybl s top r0)by(intros r0 K;exact(proj1(proj1 G' r0 K))).
assert(E1:old=os)by(refine(Yxk s hp top bs _ old os Bl Bl' _ _);intros r0 K;[apply Ro|apply Rn];rewrite !List.in_app_iff;auto).
assert(E2:fresh=fs)by(refine(Yxk s hp top tx _ fresh fs Tr Tr' _ _);intros r0 K;[apply Ro|apply Rn];rewrite !List.in_app_iff;auto).
assert(E3:warm=ws)by(refine(Yxk s hp top msg _ warm ws Wa Wa' _ _);intros r0 K;[apply Ro|apply Rn];rewrite !List.in_app_iff;auto).
subst os fs ws;exact(proj2(proj1 G' r I)p k c l(or_intror(conj eq_refl eq_refl))Seg).
- intros p k J;destruct(Each p k J)as(top&os&fs&ws&Pt&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds p k(or_intror(conj eq_refl eq_refl)))as(A&B&C);split;[exact A|split;[exact B|]].
intros hp H;unfold Yn in H,Pt;rewrite Pt in H;injection H as<-;exact C.
Qed.
End QTs.
Module QWk.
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
Import QmO QdO QEc QtP.
Import Qas QeN QT QpH QQj QN QWc QPv QmH QBj QlO Qat QJ Qab QVm QUK QBs QqH QAW QV2 Qa9 QJ9 QKs QTs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qas.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
    End QWk.
Module QVO.
Import QcfA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaD Qb5 Qas Qb3 QcF Qlq Qau Qat QlC Qae QcC QcfI.
Open Scope N_scope.
Import alignment.
Import QcAA QMF QcfF.
  Definition Yiy3 {F}(cut:word 64)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra:=YimT cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item(YTI cut st item extra) /\ Yau extra st/\Yau extra item/\ (forall p k,extra p k ->w2n buf+64<=w2n p/\(w2n p+k<=w2n tx \/(w2n packet+96<=w2n p/\w2n msg+176<=w2n p))).
Lemma Yiy4 {F}(cut:word 64)(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Y:=YTI cut st item extra in 88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yn s h ->Yiy3 cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->exists X:word 64->N->Prop,(forall p k,extra p k ->X p k) /\Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first(fun p k=>owns p k \/Y p k)(YhcP s dir X Y) /\ Yz7 s h buf X/\Yau X item/\ (forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h/\w2n pl<=w2n b/\YU b len buf 64) /\ Yj7 s bs tx msg owns X/\ (forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s h ix ->forall b n,YV ix b n ->X b n).
Proof.
intros owns Y L PL B O A K F0 H(Res&St&Cache&Band).
destruct(Yimg cut s h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item Y(fun _ _ J=>or_introl J)L PL B O A K F0 H Res)as(X& (Rt&hp&parts&records&zones&old&fresh&index&Ptr&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat&Read&Shield) &Last) & (r&Named&Size&Live&Gap) &Away&Bounds&Cover&Ic).
destruct Res as(Nst&_&Sready&_).
assert(r=st).
{ refine(Yba s h h r st(YaQ _ _ _ Live) (YaQ _ _ _(Sready h H))_);rewrite Nst in Named;now injection Named. }
subst r.
exists(fun p k=>X p k \/extra p k).
split;[intros;now right|split].
- split;[exact Rt|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
split;[intros p k J;left;exact(Read p k J)|exact Shield].
- split.
{ exists st;refine(conj Nst(conj Size(conj Live _))).
intros p k c l[[J|J]|J]S;[exact(Gap p k c l(or_introl J)S)|exact(St p k c l J S)|exact(Gap p k c l(or_intror J)S)]. }
split;[intros p k c l[J|J];[exact(Away p k c l J)|exact(Cache p k c l J)]|split].
+intros p k[J|J];[exact(Bounds p k J)|].
destruct Rt as(top&_&_&_&Pt&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
assert(top=h)by(unfold Yn in Pt,H;rewrite H in Pt;now injection Pt);subst top.
specialize(Fits p k(or_intror(or_intror J)));specialize(Band p k J).
repeat split;try lia;right;lia.
+split.
*intros h0 os fs ws P V T W Gr a Cell.
destruct(Cover h0 os fs ws P V T W Gr a Cell)as(p&k&J&C).
exists p,k;exact(conj(or_introl J)C).
*intros ix N R p k J;left;exact(Ic ix N R p k J).
Qed.
End QVO.
Module QVP.
Import QcfI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas Qau Qat Qae QVO.
Open Scope N_scope.
Import alignment.
Import Parameters.
Import QlC QQ Qb5C Qa9 QcC QcF.
Import list.
Import QcAA Qb5B QzS Qac QU QG QJ Qag Qb6v Qb7s Qcr.
Import SourceSemantics.
Open Scope N_scope.
Theorem Yiy5 {F}(cut:word 64)(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)h ws st item ret extra:mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial(YhT true)s ->88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yn s h ->sourceBase<=w2n h ->aligned 3 buf ->Ya s(strlit "kb")buf ->Yiy3 cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->YbY s h ws item ->evaluate(YhT true,s)=(Some(panSem.Return ret),t) ->exists next,Yiy3 cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop next item extra/\Ycf extra s t.
Proof.
intros M Base Root L PL B O A K F0 H Low Align KB Res Cache Run.
destruct(Yiy4 cut s h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra L PL B O A K F0 H Res)as(X&Adds&Reg& (ix&Name&Width&R&Gap) &_&Bounds&Cover&Ic).
destruct Res as((Nst&Size&Live&Loc&Apart&Order&_) &St&CacheGap&Band).
assert(ix=st)by(apply(Yba s h h ix st(YaQ s h ix R)(YaQ s h st(Live h H)));rewrite Name in Nst;now injection Nst).
subst ix.
pose proof(proj1 Reg)as(hp&_&_&_&H0&Al&Max&_&Tx&FM&MF&FH&_).
assert(hp=h)by(unfold Yn in H0,H;rewrite H in H0;now injection H0);subst hp.
assert(Entry:YesO st h buf X s).
{ exists h,st;exact(conj H(conj Al(conj(conj(N.le_refl _)Max)(conj Name(conj Width(conj R(conj Gap(conj eq_refl(or_introl eq_refl))))))))). }
destruct(YesQ initial(YhT true)s h buf X M Base Root ltac:(intros p k J;pose proof(Bounds p k J);lia) (fun p k J=>proj2(proj2(proj2(proj2(Bounds p k J)))))ltac:(lia)ltac:(lia)Align Low st s t ret(reached_root _ _)KB Entry Run)as((top&next&Ptr&Atop&Span&Named&SizeN&Ready&NextGap&Addr&Orig) &Kept).
assert(Origin:forall p k,YV next p k ->YV st p k \/ (88<=w2n p/\24<=k/\w2n h<=w2n p/\w2n p+k<=w2n top)).
{ intros p k Seg.
destruct(Yeyb s t h top(YV st)st next H Ptr Ready Addr Orig(fun _ _ S=>S)p k Seg)as[J|(J&Wide&From&To)].
- now left.
- right;exact(conj J(conj Wide(conj(From h H)(To top Ptr)))). }
exists next;split;[|intros p k a J C;exact(Kept p k a(Adds p k J)C)].
split.
2:{ split;[|exact(conj CacheGap Band)].
intros p k a l J S;exact(NextGap p k a l(or_introl(Adds p k J))S). }
split;[exact Named|split;[exact SizeN|split]].
- intros x P;unfold Yn in P,Ptr;rewrite Ptr in P;injection P as<-;exact Ready.
- split;[exact Loc|split].
+intros p k q l Seg S;destruct(Origin p k Seg)as[J|(_&_&Fresh&_)].
*exact(Apart p k q l J S).
*destruct Cache as(_&_&_&_&Rd);right;exact(N.le_trans _ _ _(YesS s h item Rd q l S)Fresh).
+split.
*intros p k[[Seg|J]|J];[|exact(Order p k(or_introl(or_intror J)))|exact(Order p k(or_intror J))].
destruct(Origin p k Seg)as[J|(_&_&Fresh&_)].
-- exact(Order p k(or_introl(or_introl J))).
-- unfold YU;lia.
*destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
refine(YhcQ s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h top X(YTI cut st item extra)(YTI cut next item extra)Ms Reg H Ptr Atop Span Cover Ic _ D Byte Kept _).
-- intros key In;pose proof Qb6v.storage_allocation_frame_keys as All.
apply List.forallb_forall with(x:=key)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yao _ _ Closed(_,s)(proj1 Ms)AtKey _ _ Run).
-- intros p k[[Seg|J]|J];[|left;left;now right|left;now right].
destruct(Origin p k Seg)as[S|S];[left;left;now left|now right].
Qed.
End QVP.
Module QU0.
Import QcfI.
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
Import Qas QT Qag Qan Qah QQ Qc1 Qac Qai Q6S QJ Qab QY Qau Qat QG Qb9y Qae Qad QVO.
Open Scope N_scope.
Import QbOX QbR QqW Qzj Qb7s Qa9 Qcr.
Import QcAA Qbpj QbrD Qbpa QlC.
Theorem Yiy6(cut:word 64)input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp nib lower ret ws item X st extra:w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ycy s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yn s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Ya1 start ws ->YbY s hp ws item ->YhF s ws bs pl cut X item ->Yiy3 cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->evaluate(Ycy,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists top next,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ Yiy3 cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st next extra/\ YbY t top ws next/\YhF t ws bs pl cut(Ygb s t X)next/\Ycf extra s t.
Proof.
intros Above Below Decl start Sys At U Pair H Al Low Limit Nib NB SB PL B O A K F0 Bs Work Ready Data Res Run Time.
assert(L:88<=w2n pl)by(change(w2n YG)with 2701132496 in SB;lia).
destruct(Yiy4 cut s hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra L PL B O A K F0 H Res)as(Y&Adds&Reg&_&Away&Bounds&Cover&Ic).
destruct Res as((Named&Size&Live&Loc&Gap&Order&_) &St&CacheGap&Band).
pose proof(proj1 Reg)as(h&_&_&_&Ptr&_&_&_&Tx&FM&MF&FH&_).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(Yxv s ws bs pl cut X(YdL cut item)item Data(fun p l J _=>J))as Exact.
destruct(Yh4c input ctxt s0 k sys s t bs pl cut hp nib lower ret ws item _ st Decl Sys At U Pair H Al Low Limit Nib ltac:(lia)ltac:(lia)Bs ltac:(lia)ltac:(lia)Named(Live hp H)ltac:(intros p l J;pose proof(proj1(Order p l(or_introl(or_introl J))));lia)Work Ready Exact Gap Run Time)as(top&next&P&Al' &Span&Name' &Live' &Gap' &WC&DM).
assert(Keep:Ycf Y s t).
{ pose proof(YEZ input ctxt s0 k sys s hp ws item lower Y Decl Sys At U Pair H Limit Work Ready Away ltac:(rewrite Run;exact Time))as Sites.
intros p l a J C;pose proof C as(Q&E);destruct(Bounds p l J)as(F&W&End&Front&_).
apply(Yf46 input ctxt s0 k sys s t ret nib hp a lower Y Decl Sys At U Pair H Limit Nib ltac:(lia)ltac:(lia));[exists p,l;auto|exact Sites|exact Run|exact Time]. }
exists top,next;split;[exact P|split;[exact Al'|split;[exact Span|split]]].
2:{ split;[exact WC|split;[|intros p len a J C;exact(Keep p len a(Adds p len J)C)]].
pose proof Data as(_&_&_&_&_&_&_&InX).
refine(Yxv t ws bs pl cut _ _ next DM _).
intros p l _[J|J];[left;exact(InX p l J)|now right]. }
destruct DM as(_&_&_&_&_&_&Loc' &Origin).
split.
2:{ split;[exact St|split;[|exact Band]].
intros p len c l J S;specialize(Band p len J).
destruct(Loc' c l S)as[LowC|High];[right;lia|].
destruct(Origin c l(conj S High))as[Old|(_&_&From&_)].
- exact(CacheGap p len c l J(proj1 Old)).
- pose proof(From hp H);destruct(Bounds p len(Adds p len J))as(_&_&End&_);left;lia. }
split;[exact Name'|split;[exact Size|split]].
- intros x Pt;unfold Yn in Pt,P;rewrite P in Pt;injection Pt as<-;exact Live'.
- split;[exact Loc'|split;[exact Gap'|split]].
+intros p l[[J|J]|J];[exact(Order p l(or_introl(or_introl J)))| |exact(Order p l(or_intror J))].
destruct(Origin p l J)as[Old|(_&_&From&_)].
*exact(Order p l(or_introl(or_intror Old))).
*pose proof(From hp H);unfold YU;lia.
+assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(YQ guestAst _ s0 Decl)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
refine(YhcQ s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp top Y(YTI cut st item extra)(YTI cut st next extra)Ms Reg H P Al' Span Cover Ic _ D Byte Keep _).
*intros key In;pose proof ProofBatch0104.Qbpa.storage_witness_frame_keys as All.
apply List.forallb_forall with(x:=key)in All;[|cbn in In|-*;tauto].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yao _ _ Closed(_,s)(proj1 Ms)AtKey _ _ Run).
*intros p l[[J|J]|J];[left;left;now left| |left;now right].
destruct(Origin p l J)as[Old|(Q&W&From&To)];[left;left;now right|].
right;exact(conj Q(conj W(conj(From hp H)(To top P)))).
Qed.
End QU0.
Module QV4.
Import QcfI QlC QcfE QcfC Qcf9 Qzj.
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
Import QqW Qbpj QbrC QbpY QbpW Qev QT Qag Qb7s QU Qaw Qan Qah Qboq QnM QQ Qac Qai Q6S QJ QaU QbR Qab QY QN Qau Qat QG Qo3 Qaya QayT Qae QdZ Qcr QcfL QVO QVP QU0.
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
Import QcA7.
Theorem Yiy7 {F}(cut:word 64)(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra:mapped s ->Yiy3 cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->Yiy3 cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra.
Proof.
intros M(R&Other)A B G D E Keep.
split;[|exact Other].
exact(YimX cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item(YTI cut st item extra)(fun _ _ J=>or_introl J)M R A B G D E Keep).
Qed.
Theorem Yiy8(cut:word 64)input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X ws item st addr hp rv t extra:w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let root:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start root sys ->reached root sys index_body en ->lower<=clock(snd(evaluate(root,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->aligned 3 buf ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->Ya en(strlit "addr")addr ->Ynr en tx addr ->Yiy3 cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->YhF en ws bs pl cut X item ->Yn en hp ->YbY en hp ws item ->w2n ws+40<=w2n bs ->Ya1 start ws ->evaluate(index_body,en)=(Some(panSem.Return rv),t) ->exists next st',YhF t ws bs pl cut(Ygb en t X)next/\ Yiy3 cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' next extra/\Ycf extra en t.
Proof.
intros Above Below D start root Sys At Time U Pair Nib Front PL B O A K F0 Align KB Key ArgIx(R&Static)Data Ptr Cache End Work Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Me.
pose proof(Yaa _ _ _ D)as Base.
assert(L:88<=w2n pl)by(change(w2n YG)with 2701132496 in Front;lia).
assert(Clear:forall p l,YdL cut item p l ->YU buf 64 p l).
{ destruct R as(_&_&_&_&_&Order&_).
intros p l J;exact(proj2(proj2(proj2(Order p l(or_introl(or_intror J)))))). }
destruct(YhcM en addr buf Me ltac:(pose proof(w2n_lt tx);lia)t rv Key KB Run)as[(Gl&Scratch)|(u&last&Hit&LocalK&Ev&E&Cl)].
- pose proof(YimS en t ws bs pl cut X item buf L ltac:(lia)Clear Data Scratch)as AtT.
exists item,st;split.
{ exact(Yxv t ws bs pl cut X _ item AtT(fun p l _ J=>or_introl J)). }
destruct Scratch as(Dom&Byte&Keep).
split.
2:{ intros p len a J C;apply Keep;pose proof(proj2(proj2 Static)p len J);unfold YD in C;lia. }
exact(Yiy7 cut en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra Me(conj R Static)ltac:(lia)K Gl Dom Byte Keep).
- pose proof(reached_trans _ _ _ _ _ _ Origin Hit)as Root.
assert(Prefix:forall p z h,reached index_body en p z ->Yn z h ->scan_words en z bs cut item ->YhF z ws bs pl cut X item/\YbY z h ws item).
{ intros p z h Site H Words.
refine(Yh4b en z ws bs pl cut X item hp h L End Ptr H _ Data Cache Words).
exact(proj2(Yaf _ _(proj1 decoder_keeps_ws)index_body en p z(proj1 Me)ltac:(vm_compute;reflexivity)Site)). }
destruct(Yimc cut en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item(YTI cut st item extra)(fun _ _ J=>or_introl J)Me Key KB ltac:(lia)K ArgIx R Hit)as[(R1&Words&K1)|(before&mid&val&Seen& (R1&Words&K1) &Mark&Exit)];pose proof R1 as(Named&Size&Live&Loc&Gap&Order& (h&os&fs&ws0&H&Al&Lim&Bt&Tf&Fm&Mf&Fh&Bs&_) &_);assert(Low:sourceBase<=w2n h)by(unfold sourceBase;change(w2n YG)with 2701132496 in Front;lia);assert(Floor:forall b len,YV st b len ->w2n bs<=w2n b/\YU buf 64 b len)by(intros b len J;destruct(Order b len(or_introl(or_introl J)))as(A0&_&_&Away);split;[lia|exact Away]).
+destruct(Prefix _ _ _ Hit H Words)as(DataU&CacheU).
destruct(YimR start u last h buf rv bs cut st ws pl X item M Base Root H Al Lim Low L PL ltac:(lia)ltac:(lia)Clear Align LocalK DataU CacheU Named Size(Live h H)Floor Gap Ev)as(Final&_).
destruct(Yiy5 cut start u last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h ws st item rv extra M Base Root L PL B O A K F0 H Low Align LocalK(conj R1 Static)CacheU Ev)as(st' &New&K2).
exists item,st';split.
{ refine(YQ0 last t ws bs pl cut _ item L E _).
exact(Yxv last ws bs pl cut X _ item Final(fun p l _ J=>or_introl J)). }
split.
2:{ intros p len a J C;change(memory(Yj t)a=memory en a);rewrite E;change(memory last a=memory en a).
rewrite(K2 p len a J C).
exact(K1 p len a(or_intror J)C). }
exact(Yiy7 cut last t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' item extra(YI _ _ _ _ Ev(path_mapped _ _ _ _ M Root))New ltac:(lia)K(f_equal(@globals 64 _)E) (f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)(fun a _=>f_equal(fun z=>memory z a)E)).
+destruct(Prefix _ _ _ Seen H Words)as(DataB&CacheB).
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Site.
pose proof(YjX input ctxt s0 k sys Ycy before D Sys Site)as Eq.
pose proof Work as(_&_&_&nib&N&_).
pose proof(Nib nib N).
pose proof(YaP _ _ _ _ Site)as Clock;rewrite Mark in Clock;cbn[snd]in Clock.
destruct(Yiy6 cut input ctxt s0 k sys before mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h nib lower val ws item X st extra Above Below D Sys Site U Pair H Al Low Lim ltac:(now rewrite Eq)ltac:(lia)Front PL B O A K F0 Bs Work CacheB DataB(conj R1 Static)Mark ltac:(lia))as(top&next&P&Al' &Grow&Rmid&WC&DM&Km).
assert(ClearNext:forall p l,YdL cut next p l ->YU buf 64 p l).
{ destruct(proj1 Rmid)as(_&_&_&_&_&OrderM&_).
intros p l J;exact(proj2(proj2(proj2(OrderM p l(or_introl(or_intror J)))))). }
pose proof(proj1 Rmid)as(Name' &_&Ready' &_&Gap' &_).
pose proof(Ready' top P)as Live'.
pose proof(Yiy7 cut mid u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st next extra(YI _ _ _ _ Mark(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site)))Rmid ltac:(lia)K(f_equal(@globals 64 _)Exit)(f_equal(@memaddrs 64 _)Exit)(f_equal(@be 64 _)Exit) (fun a _=>f_equal(fun z=>memory z a)Exit))as Ru.
assert(Pu:Yn u top)by(change(Yn(Yj u)top);rewrite Exit;exact P).
assert(Gu:globals u=globals mid)by exact(f_equal(@globals 64 _)Exit);rewrite<-Gu in Name'.
destruct(YimR start u last top buf rv bs cut st ws pl(Ygb before mid X)next M Base Root Pu Al' (proj2 Grow)ltac:(lia)L PL ltac:(lia)ltac:(lia)ClearNext Align LocalK(YQ0 mid u ws bs pl cut _ next L Exit DM)(Yyt mid u top ws next Exit WC)Name' Size(QayT.ready_frame mid u top st Exit Live')Floor Gap' Ev)as(Final&G).
destruct(Yiy5 cut start u last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop top ws st next rv extra M Base Root L PL B O A K F0 Pu ltac:(lia)Align LocalK Ru(Yyt mid u top ws next Exit WC)Ev)as(st' &New&K2).
exists next,st';split.
{ refine(YQ0 last t ws bs pl cut _ next L E _).
refine(Yxv last ws bs pl cut _ _ next Final _).
intros b len _[J|(J&Wide&From&To)];[now left|right].
split;[exact J|split;[exact Wide|split]].
- intros q Q;exact(N.le_trans _ _ _(proj2(proj2(proj2(proj2 Words)))q h Q H)(From h H)).
- intros q Q;apply(N.le_trans _ _ _(To top P));apply G.
change(Yn(Yj last)q);rewrite<-E;exact Q. }
split.
2:{ intros p len a J C;change(memory(Yj t)a=memory en a);rewrite E;change(memory last a=memory en a).
rewrite(K2 p len a J C).
change(memory(Yj u)a=memory en a);rewrite Exit;change(memory mid a=memory en a).
rewrite(Km p len a J C).
exact(K1 p len a(or_intror J)C). }
exact(Yiy7 cut last t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' next extra(YI _ _ _ _ Ev(path_mapped _ _ _ _ M Root))New ltac:(lia)K(f_equal(@globals 64 _)E) (f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)(fun a _=>f_equal(fun z=>memory z a)E)).
Qed.
End QV4.
Module QVf.
Import QcfA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaD Qb5 Qas QeX Qb3 Qlq Qau Qat Qae QVO.
Open Scope N_scope.
Import alignment.
Import QbpV.
Import QcfM QeK Q9Y.
Definition Yiy9 {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)item(extra:word 64->N->Prop) :=Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first extra(fun _ ps rs zs=>forall p l,extra p l ->YcP ps rs zs p l) /\ (forall flag h r,Yn s h ->FLOOKUP(globals s)(Yag flag)=Some(ValWord(Yo r)) ->YaB s h r ->Yau extra r) /\ Yau extra item/\ (forall p k,extra p k ->w2n buf+64<=w2n p/\(w2n p+k<=w2n tx \/(w2n packet+96<=w2n p/\w2n msg+176<=w2n p))).
Lemma YiyA {F}(cut:word 64)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra:w2n arr+128<=w2n buf ->YimU cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->Yiy9 s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item extra ->Yiy3 cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra.
Proof.
intros Low(Name&Size&Live&Loc&Gap&Order&Reg) (Watch&Index&Cache&Band).
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
set(Y:=Yh1a cut st item).
set(both:=fun b len=>owns b len \/Y b len).
assert(Base:Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both(fun _ ps rs zs=>forall p l,Y p l ->YcP ps rs zs p l)).
{ destruct Reg as(T&hp&parts&records&zones&old&fresh&ix&H&B&C&D&E&F1&G&I&J&K&L&M&N1&O&P&Q&R& (Heat&Protect&Ix) &IX).
split;[exact T|exists hp,parts,records,zones,old,fresh,ix];do 17(split;[assumption|]).
exact(conj(conj Heat Protect)IX). }
pose proof(proj1 Reg)as(h&_&_&_&Ptr&_&_&_&TF&FM&_).
split;[|exact(conj(Index true h st Ptr Name(Live h Ptr))(conj Cache Band))].
refine(conj Name(conj Size(conj Live(conj Loc(conj Gap(conj _ _)))))).
- intros p k[J|J];[exact(Order p k J)|specialize(Band p k J);unfold YU;lia].
- split.
+refine(YeA s bs tx msg fence first _ _(YrV s bs tx msg fence first both extra(proj1 Reg)(proj1 Watch))_).
intros p k[J|[J|J]];[left;now left|left;now right|now right].
+destruct(Yimp s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both extra Y extra Base Watch)as(_&hp&parts&records&zones&old&fresh&ix&H&B&C&D&E&F1&G&I&J&K&L&M&N1&O&P&Q&R& (Heat&Protect) &IX).
exists hp,parts,records,zones,old,fresh,ix;do 17(split;[assumption|]).
refine(conj(conj Heat(conj Protect _))IX).
destruct Reg as(_&h0&_&_&_&_&_&_&H0&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_&_&Apart) &_).
assert(h0=hp)by(unfold Yn in H,H0;rewrite H in H0;now injection H0);subst h0.
intros q Nq Ready p k a l[S|S];[exact(Apart q Nq Ready p k a l S)|exact(Index false hp q H Nq Ready p k a l S)].
Qed.
End QVf.
Module QWl.
Import QcfA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas QcF Qat Qae QcC QVO QVf.
Open Scope N_scope.
Import alignment.
Import QeK.
Lemma YiyB {F}(cut:word 64)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra:Yiy3 cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->YimU cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item/\ Yiy9 s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item extra.
Proof.
intros((Name&Size&Live&Loc&Gap&Order&Rt&hp&parts&records&zones&old&fresh&ix&H&B&C&D&E&F1&G&I&J&K&L&M&N1&O&P&Q&R& (Heat&Protect&Ix) &IX) &St&Cache&Band).
split.
- refine(conj Name(conj Size(conj Live(conj Loc(conj Gap(conj(fun p k S=>Order p k(or_introl S))_)))))).
split.
+refine(YeA s bs tx msg fence first _ _ Rt _).
intros p k[S|S];[now left|right;now left].
+exists hp,parts,records,zones,old,fresh,ix;do 17(split;[assumption|]).
refine(conj(conj Heat(conj _ _))IX).
*intros p k A;exact(Protect p k(or_introl A)).
*intros r Nr Ready p k a len A;exact(Ix r Nr Ready p k a len(or_introl A)).
- split;[split|split;[|exact(conj Cache Band)]].
+exact(YeA s bs tx msg fence first _ _ Rt(fun _ _ A=>or_intror(or_intror A))).
+exists hp,parts,records,zones,old,fresh,ix;do 17(split;[assumption|]).
exact(conj(conj Heat(fun p k A=>Protect p k(or_intror A)))IX).
+intros flag h r Ptr Nr Ready.
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
destruct flag.
*assert(r=st).
{ apply(Yba s hp hp r st(YaQ s hp r Ready) (YaQ s hp st(Live hp H)));rewrite Name in Nr;now injection Nr. }
now subst r.
*intros p k a len A;exact(Ix r Nr Ready p k a len(or_intror A)).
Qed.
End QWl.
Module QVp.
Import QcfA Qcev QcfL QlC QcfB QG3 Qceu Qae.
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
Import QaD QqW QbrE Q3C QF5 Qbpf Qev Qas QB8 QT Qb7s QU Qb3 Qan QbpE Qya Qboq Qai QJ QN QG QvS Qyq Qr3 QdZ Qcr QRO QV4 QVf QWl.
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
Import QcAE QbrF Qzj Qbpj.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Local Opaque Yi guestAst evaluate.
Definition YiyC {F}(cut:word 64)(mid s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources extra:=88<=w2n pl/\exists ws item,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) /\ YhF s ws bs pl cut X item/\ ((forall p k,YdL cut item p k ->YMy buf tx packet p k) /\ Yilu mid ws bs pl cut tx item) /\ Y2p cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item/\ Yiy9 s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item extra.
Theorem YiyD(cut:word 64)input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item rv t extra:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let root:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start root sys ->reached root sys index_body en ->lower<=clock(snd(evaluate(root,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->aligned 3 buf ->Yc3 en bs tx buf arr msg(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)X ->FLOOKUP(globals en)Ybm=Some(ValWord buf) -> (exists addr,Ya en(strlit "addr")addr/\Ynr en tx addr) ->Yjp en bs tx buf arr ->Yll en bs bo buf(Yc9 sources) ->Yj9 en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)X ->YlA en msg ->YhF en ws bs pl cut X item ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) -> (forall p len,YdL cut item p len ->YMy buf tx packet p len) ->evaluate(index_body,en)=(Some(panSem.Return rv),t) ->Y2p cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item ->Yj9 t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) (Ygb en t X) ->forall mid:state 64 HostMemory.HostMemory,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) ->Yilu mid ws bs pl cut tx item ->Yiy9 en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item extra ->Ycf extra en t/\ YiyC cut mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(Ygb en t X)sources extra.
Proof.
intros D start root Sys At Time U Pair Nib Front PL B O A K ArrFloor Above Below Fit Room Align Workspace KB(addr&Key&ArgIx)Prot Peers LoopU Heads Data World Band Run Old Post mid Wmid FromMid Watch.
assert(L:88<=w2n pl)by(change(w2n YG)with 2701132496 in Front;lia).
destruct(YVS en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first _ X(proj1 LoopU)Workspace ltac:(lia)ArrFloor ltac:(lia)B ltac:(pose proof(w2n_lt arr);lia))as(origin&registry&Rr&ks&ns&ord&half&parts1&records1&zones1&hp&r&ix&Named&Width& (Ix&_) &H&_&_&_&_&_&_&_&_&_&_&_&_&Ret&_).
assert(Cut:lower<=clock sys).
{ destruct(evaluate(root,sys))as[result last]eqn:E;cbn[snd]in Time;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(Yh1w input ctxt s0 k sys lower index_body en bs ws D Sys At Cut U Pair(proj1 Ret)World)as(End&Work).
destruct(YimV cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item Fit ltac:(lia)A K LoopU Prot(fun h q P N R=>proj2(Heads h q P N R))Data Band Old)as(st&Res).
pose proof(Yxv en ws bs pl cut X(YdL cut item)item Data(fun p l J _=>J))as Exact.
assert(Bounds:w2n tx<=w2n packet/\w2n packet+96<=w2n hp).
{ pose proof(proj1(proj1 LoopU))as(h&_&_&_&Ptr&_&_&_&TF&FM&_&_&_&_&_&_&_&_&_&Limits).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(proj2(proj2(Limits packet(w2n stop-w2n packet)(or_intror(conj eq_refl eq_refl)))));lia. }
assert(Cache:YbY en hp ws item).
{ refine(YWp en ws bs pl cut _ item hp Exact World ltac:(lia)_).
pose proof(proj1(proj2 Old))as(h&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Limits).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
intros p len J;exact(proj2(proj2(Limits p len J))). }
pose proof(YiyA cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra A Res Watch)as Watched.
destruct(Yiy8 cut input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(YdL cut item)ws item st addr hp rv t extra Above Below D Sys At Time U Pair Nib Front PL B O A K ltac:(lia)Align KB Key ArgIx Watched Exact H Cache End Work Run)as(next&st' &Result&Returned&Keep).
split;[exact Keep|].
destruct(YiyB cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' next extra Returned)as(New&PostWatch).
split;[exact L|exists ws,next;split;[exact Wmid|split]].
- pose proof Data as(_&_&_&_&_&_&_&Owned).
refine(Yxv t ws bs pl cut _ _ next Result _).
intros p len _[J|J];[left;exact(Owned p len J)|now right].
- split.
{ split.
- destruct(Yils en t ws bs pl cut item next hp buf tx packet H(proj2 Bounds)K(proj1 Bounds)Band Result)as(_&_&_&_&_&_&_&NextBand).
exact NextBand.
- intros original Seed p width0 High Early.
destruct Result as(_&_&_&_&_&_&_&Origin).
destruct(Origin p width0 High)as[J|(_&_&Fresh&_)].
+exact(FromMid original Seed p width0 J Early).
+pose proof(Fresh hp H);lia. }
split;[|exact PostWatch].
apply(YimW cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ sources next st' Post New).
destruct Result as(_&_&_&_&_&_&_&Origin).
intros p len High q l S;destruct(Origin p len High)as[J|(_&_&Fresh&_)].
+exact(proj1(proj1 Old p len J)q l(or_introl S)).
+pose proof(proj1(Peers hp r ix H Ret Named Width Ix)q l S)as(_&_&Bound&_).
left;exact(N.le_trans _ _ _ Bound(Fresh hp H)).
Qed.
End QVp.
Module QWC.
Import Qc9C.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaD QqW Qzj Qb5 Qas QeX Qb3 Qya QB5 Qlq Qau Qat Qae QVf QVp.
Open Scope N_scope.
Import alignment.
Import Parameters.
Import Q0l QcC QvS QlC.
  Import Qc9n.
Lemma YiyE {F}(cut:word 64)(mid s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u extra=>Yd2 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns extra in YiyC cut mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched ->Yj9 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Yc3 s bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 -> (forall h p,Yn s h ->Yn t p ->w2n h<=w2n p) ->memaddrs t=memaddrs s ->be t=be s ->Ycf X s t -> (forall flag,FLOOKUP(globals t)(Yag flag)=FLOOKUP(globals s)(Yag flag)) -> (forall extra:word 64->N->Prop,(forall h,Yn s h ->forall p l,extra p l ->w2n p+l<=w2n h) ->Reg s(fun h a b c=>YlV X s dir packet h a b c/\ forall p k,extra p k ->YcP a b c p k) ->Reg t(fun h a b c=>YlV X t dir packet h a b c/\ forall p k,extra p k ->YcP a b c p k)) ->YiyC cut mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched.
Proof.
intros owns Reg(L&w&item&W&Data&Clear& (Peer&Rt&C) & (Watch&IndexGap&Cache&Band)) (Initial&Cov&_)Work Order Grow D B Keep Name Post.
assert(Bounds:forall h,Yn s h ->forall p l,YdL cut item p l ->w2n p+l<=w2n h).
{ destruct Rt as(h&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bound).
intros x P p l J;unfold Yn in H,P;rewrite H in P;injection P as<-;exact(proj2(proj2(Bound p l J))). }
pose proof(Post _ Bounds C)as Next.
assert(Carry:Yiy9 t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item watched).
{ split;[|split;[|exact(conj Cache Band)]].
- assert(Old:Reg s(fun _ a b c=>forall p l,watched p l ->YcP a b c p l)).
{ split;[exact(proj1 Initial)|exact(proj2 Watch)]. }
assert(Max:forall h,Yn s h ->forall p l,watched p l ->w2n p+l<=w2n h).
{ destruct(proj1 Watch)as(h&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bound).
intros x P p l J;unfold Yn in H,P;rewrite H in P;injection P as<-;exact(proj2(proj2(Bound p l J))). }
destruct(Post watched Max(YhZl s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X watched Initial Old))as(_&hp&parts&records&zones&old&fresh&ix&H&B0&C0&D0&E&F1&G&I&J&K&L0&M&N1&O&P&Q&R& (Heat&_&Protect) &IX).
split;[exact(Yhbg s t bs tx msg fence first buf arr owns X _(proj1 Initial)(proj1 Next)(proj1 Watch)Work Grow D B Keep)|].
exists hp,parts,records,zones,old,fresh,ix;do 17(split;[assumption|]).
exact(conj(conj Heat Protect)IX).
- destruct Initial as(_&hp&parts&records&zones&old&fresh&ix&H&_&_&_&_&_&_&Nm&_&_&Ready&_&_&_&_&_&_& (_&_&st&Nx&_&Rst&_) &_).
intros flag top r P N0 R;rewrite Name in N0;destruct flag.
+rewrite Nx in N0;injection N0 as Eq.
assert(r=st)by(apply(YIe s t hp top st r(YaQ s hp st Rst)(YaQ t top r R));[congruence|intros a J;exact(Keep _ _ a(Cov hp st H Nx Rst _ _(or_introl(conj eq_refl eq_refl)))J)]).
subst r;exact(IndexGap true hp st H Nx Rst).
+rewrite Nm in N0;injection N0 as Eq.
destruct Work as(_&_&_&Index&_).
assert(r=ix)by(apply(YIe s t hp top ix r(YaQ s hp ix Ready)(YaQ t top r R));[congruence|intros a J;exact(Keep _ _ a(Index hp ix H Ready(or_intror Nm)_ _(or_introl(conj eq_refl eq_refl)))J)]).
subst r;exact(IndexGap false hp ix H Nm Ready). }
split;[exact L|exists w,item;split;[exact W|split]].
- refine(Yh29 s t w bs pl cut X item L D B Keep _ Data).
destruct Work as(_&_&Prefix&_).
intros a A E;apply(Keep _ _ a Prefix);unfold YD;change(w2n(n2w 88:word 64))with 88;lia.
- split;[exact Clear|split;[split|exact Carry]];[|exact(conj(Yhbg s t bs tx msg fence first buf arr owns X _(proj1 Initial)(proj1 Next)Rt Work Grow D B Keep)Next)].
destruct Initial as(_&hp&parts&records&zones&old&fresh&ix&H&_&_&_&_&_&_&Nm&_&_&Ready&_&_&_&_&_&_& (_&_&st&Nx&_&Rst&_) &_).
intros p k High;destruct(Peer p k High)as(Away&Accounts);split.
+intros q l[I|(top&r&P&N0&R&S)];[exact(Away q l(or_introl I))|].
rewrite Name,Nx in N0;injection N0 as Eq.
assert(r=st)by(apply(YIe s t hp top st r(YaQ s hp st Rst)(YaQ t top r R));[congruence|intros a J;exact(Keep _ _ a(Cov hp st H Nx Rst _ _(or_introl(conj eq_refl eq_refl)))J)]).
subst r;apply Away;right;exists hp,st;auto.
+intros top r P N0 R;rewrite Name,Nm in N0;injection N0 as Eq.
destruct Work as(_&_&_&Index&_).
assert(r=ix)by(apply(YIe s t hp top ix r(YaQ s hp ix Ready)(YaQ t top r R));[congruence|intros a J;exact(Keep _ _ a(Index hp ix H Ready(or_intror Nm)_ _(or_introl(conj eq_refl eq_refl)))J)]).
subst r;exact(Accounts hp ix H Nm Ready).
Qed.
End QWC.
Module QWH.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QaX QaH Qas Qby Qb3 QaD Qb5 Qab QJ QcfP QVp QWC.
Open Scope N_scope.
Import Qae Qat Qb5 Qlq QeX.
  Import finite_map.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QaD QqW Qzj Qb5 Qas QeX Qb3 QbpG Qya QaX QaH QJ Qab QB5 Qlq Qat QvS QlC QLj Qae Qby Qc9l.
Open Scope N_scope.
Lemma YiyF {F}(cut:word 64)(mid s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched:Yj t=Yj s ->YiyC cut mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched ->YiyC cut mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched.
Proof.
intros E(L&w&item&W&Data&Band& (Peer&Rt&Reg) &Watch&Index&Cache&Bounds).
split;[exact L|exists w,item;split;[exact W|split;[exact(YQ0 s t w bs pl cut X item L E Data)|]]].
split;[exact Band|split].
2:{ split;[exact(Yimw s t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first watched watched E Watch)|].
split;[|exact(conj Cache Bounds)].
intros flag h ix Pt Name R.
change(Yn(Yj t)h)in Pt.
change(FLOOKUP(globals(Yj t))(Yag flag)=Some(ValWord(Yo ix)))in Name.
change(YaB(Yj t)h ix)in R;rewrite E in Pt,Name,R.
exact(Index flag h ix Pt Name R). }
split.
- intros p k High;destruct(Peer p k High)as(A&B);split.
+intros q l J;apply(A q l);change(YuN(Yj t)sources q l)in J;rewrite E in J;exact J.
+intros h ix Pt Name R.
change(Yn(Yj t)h)in Pt.
change(FLOOKUP(globals(Yj t))(Yag false)=Some(ValWord(Yo ix)))in Name.
change(YaB(Yj t)h ix)in R;rewrite E in Pt,Name,R.
exact(B h ix Pt Name R).
- split;[exact(Ywg s t bs tx msg fence first _ E Rt)|].
exact(Yhbd s t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first _ X(YdL cut item)E Reg).
Qed.
Definition YiyG {F}(cut:word 64)(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X:=forall mid sources watched,YiyC cut mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched ->YiyC cut mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched.
Lemma YiyH {F}(cut:word 64)(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u(extra:word 64->N->Prop)=>Yd2 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun h a b c=>YlV X u dir packet h a b c/\ forall p k,extra p k ->YcP a b c p k)in Yj9 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Yc3 s bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->memaddrs t=memaddrs s ->be t=be s ->Ycf X s t -> (forall extra:word 64->N->Prop,(forall h,Yn s h ->forall p l,extra p l ->w2n p+l<=w2n h) ->Reg s extra -> (forall h p,Yn s h ->Yn t p ->w2n h<=w2n p) /\ (forall flag,FLOOKUP(globals t)(Yag flag)=FLOOKUP(globals s)(Yag flag)) /\ Reg t extra) ->YiyG cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X.
Proof.
intros owns Reg Loop Work Order D B Kept Step mid sources watched Payload.
pose proof Payload as(_&ws&item&_&_&_& (_&Rt&C) &_).
assert(Bounds:forall h,Yn s h ->forall p l,YdL cut item p l ->w2n p+l<=w2n h).
{ destruct Rt as(h&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bound).
intros x P p l J;unfold Yn in H,P;rewrite H in P;injection P as<-;exact(proj2(proj2(Bound p l J))). }
destruct(Step _ Bounds C)as(Grow&Name&_).
exact(YiyE cut mid s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched Payload Loop Work Order Grow D B Kept Name(fun e H R=>proj2(proj2(Step e H R)))).
Qed.
End QWH.
Module QVq.
Import QCj.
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
Import panLang.
Import QaD QSi QF5 Qc9m Qbm Qb5 Qev Qc4w Qas Qki QayN QB8 QeN QZ QT Qag Qb7s QU Qaw Qb3 Qan Qaa QH9 Qah Qgo Qht QzC Qb6r QKz Qc57 Qc4x Qc58 QbpE QbpG Qc59 Qya Qboq QQ QnJ Qbi Qc5T Qai Qek QbO Qaf QJ QaU Qab QcF QhN Qlq QqA QasG Qfc Qayi QY QaJ QN Qau Qat QG QBY Qaz QvS Qc5F QayO Qayc QlC Qyq QbpF QayT Qc5A QbqJ Qc5C Qtz Qr3 Qc5B QuN Qc5D Qc9s Qgc Qc9q Qc5W Qt5 QuJ Qae QcC QSO QVp QWH.
Open Scope N_scope.
Definition YNC {F}(cut:word 64)(scan u:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(X:word 64->N->Prop)sources(watched:word 64->N->Prop) :=YiyC cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\ (forall p k,watched p k ->X p k) /\Ycf watched scan u.
Theorem YiyI {F}(cut:word 64)(initial scan last baseline:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo rv(Carry:(word 64->N->Prop)->state 64 F->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>Yj9 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Yc3 u bs tx buf arr msg owns X/\Carry X u) /\YbA u msg) /\Ymf baseline u tx wanted/\YjN scan u tx in(forall X u v,Yj v=Yj u ->Carry X u ->Carry X v) -> (forall X u v,memaddrs v=memaddrs u ->be v=be u ->Ycf X u v ->Tables X u ->Tables X v ->Yc3 u bs tx buf arr msg owns X ->FLOOKUP(globals v)(Yag true)=FLOOKUP(globals u)(Yag true) ->YiyG cut u v bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X ->Carry X u ->Carry X v) ->mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial Ybf scan ->Inv scan ->w2n bs<=w2n arr+128 ->(forall a,wanted a ->Yew owns lo bs arr buf a) -> (forall inner x s X key slot,reached Ybf scan YgN inner ->Inv inner ->reached YgN inner Yg6 x ->Inv x ->reached Yg6 x(Yh guestFn_add_storage_write)s ->Inv s ->Tables X s ->Carry X s ->Yc3 s bs tx buf arr msg owns X ->Ya s(strlit "addr")key ->Ya s(strlit "slot")slot ->Ycg 32 X slot) -> (forall(vs:list(panSem.v 64))p ls rt,lookup_code Yi(strlit "idx_start_storage")vs=Some(p,(ls,rt)) ->forall s t v,reached Ybf scan p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->Inv s ->(forall a,Ya s(strlit "addr")a ->Ynr s tx a) ->Inv t) ->evaluate(Ybf,scan)=(Some(panSem.Return rv),last) ->Inv last.
Proof.
intros owns Tables Inv CarryFrame CarryKept M Base Root AtStart Order Selected Keys Index Run.
assert(Frames:forall u v,Yj v=Yj u ->Inv u ->Inv v).
{ intros u v E(((X&Ts&Work&Extra) &Sep) &Obs&Snap);split;[split|].
- exists X;split;[exact(YYZ u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X E Ts)|exact(conj(Yvh u v bs tx buf arr msg owns X E Work)(CarryFrame X u v E Extra))].
- exact(YmU u v msg E Sep).
- exact(conj(YtY baseline u v tx wanted Obs(YDd u v tx wanted E))(YER scan u v tx E Snap)). }
assert(Id:forall u:state 64 F,Yj(Yj u)=Yj u)by(intros[];reflexivity).
pose proof AtStart as(((X0&T0&_) &_) &_).
pose proof(proj1(proj1 T0))as Runtime.
assert(Calls:forall inner,reached Ybf scan YgN inner ->Inv(Yj inner) ->YHg YgN inner Inv YgN).
{ intros inner Inner StartInner.
destruct(Frames(Yj inner)inner(eq_sym(Id inner))StartInner)as(_&_&SInner).
destruct(Yh3M initial scan inner bs tx msg fence first owns(proj1 M)Root Inner Runtime SInner)as(selected&Field&SelectedKey).
pose proof(reached_trans _ _ _ _ _ _ Root Inner)as InnerRoot.
apply(YhTj inner Inv(YN _ _(proj1 M)_ _ InnerRoot));intros x Item InvX.
intros f vs p ls rt Allow Look s t v InItem E Pin;pose proof(reached_trans _ _ _ _ _ _ Item InItem)as InInner;apply(Frames t _(Id t)).
pose proof(reached_trans _ _ _ _ _ _ Inner InInner)as R.
pose proof(Frames(Yj s)s(eq_sym(Id s))Pin)as Live.
unfold Ysy,YeMC in Allow;cbn[existsb]in Allow.
pose proof Live as(((X&Ts&Work&Extra) &Sep) &Obs&Snap).
pose proof(Yh3L scan inner s bs tx msg fence first owns selected Runtime SInner Snap SelectedKey)as CurrentKey.
destruct(bool_decide(f=strlit "idx_start_storage"))eqn:E1.
{ apply bool_decide_spec in E1;subst f;apply(Index vs p ls rt Look s t v R E Live).
intros a Arg;unfold lookup_code in Look;destruct Qayc.storage_index_caller_checked as(_&_&_&_&_&Decl).
rewrite Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof(YhTg initial inner s a(proj1 M)InnerRoot InInner Arg)as AtKey;rewrite Field in AtKey;now injection AtKey as<-. }
destruct(bool_decide(f=strlit "add_storage_write"))eqn:E2.
- apply bool_decide_spec in E2;subst f;destruct QayO.add_decl as(ps&sh&Decl).
unfold lookup_code in Look;rewrite Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
destruct(YeNQ initial scan s(proj1 M)Root R)as(caller&key&slot&idx&nv&_&_&_&A&K&I&V&Shape&_).
pose proof(Keys inner x s X key slot Inner(Frames _ inner(eq_sym(Id inner))StartInner)Item(Frames _ x(eq_sym(Id x))InvX)InItem Live Ts Extra Work A K)as Qs.
pose proof(YhTh initial inner s key(proj1 M)InnerRoot InInner A)as AtKey;rewrite Field in AtKey;injection AtKey as<-.
rename selected into key;destruct CurrentKey as(outer&SlotField&Indexed).
pose proof(YhTe s bs tx buf arr msg fence first owns X key outer(proj1(proj1 Ts))Work SlotField Indexed)as Q.
assert(O:exists outer,Yl s tx 32=Word outer/\YiB s outer key)by(exists outer;auto).
destruct(YhTc initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv v X lo M Base(reached_trans _ _ _ _ _ _ Root R)Ts Sep Work Order A K I V Shape Q Qs O E)as((Post&Stable) &Wt& (Desc&Words) &Outer&Kept).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_).
destruct ProofBatch0112.Qc57.storage_add_keeps_true_index as(Checked&AtTrue).
pose proof(Yao _ _ Checked(_,s)(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root R))AtTrue _ _ E)as Name.
assert(Effect:YiyG cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X).
{ refine(YiyH cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X Ts Work Order D Byte Kept _).
intros more Bound Reg;pose proof Work as(_&_&_&Ic&Cover).
destruct(Yhbe initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv v X more(fun _=>False)M Base(reached_trans _ _ _ _ _ _ Root R)Bound Reg(proj1(proj2 Ts))Sep Cover(fun h ix H N R0=>Ic h ix H R0(or_intror N))ltac:(intros a Bad;contradiction)A K I V Shape Q Qs O E)as(Grow&Names& (End&_) &_).
exact(conj Grow(conj Names End)). }
split;[split;[exists X;exact(conj Post(conj Wt(CarryKept X s t D Byte Kept Ts Post Work Name Effect Extra)))|exact Stable]|exact(conj(YtY baseline s t tx wanted Obs(conj Desc(fun a W=>Words a(Selected a W))))(YIT scan s t _ _ tx Snap E Outer))].
- destruct(bool_decide(f=strlit "remove_storage_write"))eqn:E3;[|discriminate Allow];apply bool_decide_spec in E3;subst f.
destruct remove_decl_full as(ps&sh&Decl);unfold lookup_code in Look;rewrite Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
destruct(YhTd initial scan s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop v X lo M Root R Ts Sep Work Order E)as((Post&Stable) &Wt& (Desc&Words) &Outer&Kept).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_).
destruct ProofBatch0112.Qc58.storage_remove_keeps_true_index as(Checked&AtTrue).
pose proof(Yao _ _ Checked(_,s)(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root R))AtTrue _ _ E)as Name.
assert(Effect:YiyG cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X).
{ refine(YiyH cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X Ts Work Order D Byte Kept _).
intros more Bound Reg;pose proof Work as(_&_&_&Ic&Cover).
destruct(Yhbf initial scan s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop v X more(fun _=>False)M Root R Bound Reg(proj1(proj2 Ts))Sep Cover(fun h ix H N R0=>Ic h ix H R0(or_intror N))ltac:(intros a Bad;contradiction)E)as(Grow&Names& (End&_) &_).
exact(conj Grow(conj Names End)). }
split;[split;[exists X;exact(conj Post(conj Wt(CarryKept X s t D Byte Kept Ts Post Work Name Effect Extra)))|exact Stable]|exact(conj(YtY baseline s t tx wanted Obs(conj Desc(fun a W=>Words a(Selected a W))))(YIT scan s t _ _ tx Snap E Outer))]. }
apply(Frames(Yj last)last(eq_sym(Id last))).
exact(YhTf initial scan Inv(proj1 M)Root Calls scan last _(reached_root _ _)Run Logic.I(Frames scan _(Id scan)AtStart)).
Qed.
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
Import panLang.
Theorem YiyJ(cut:word 64)(initial scan last baseline bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo rv hp outer sources(wlo:N)(watched:word 64->N->Prop):let Carry:=fun X u=>Yhf u hp sources X/\Yll u bs bo buf(Yc9 sources) /\(Yp5 scan u bs tx sources/\mark_step scan u bs tx) /\(YbF scan msg ->YlA u msg) /\YNC cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcB bentry bs ->YcB u bs) /\(YnK bentry bs bo arr tx buf wlo u/\(forall a,YD tx 72 a ->memory u a=memory bentry a))in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>Yj9 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Yc3 u bs tx buf arr msg owns X/\Carry X u) /\YbA u msg) /\Ymf baseline u tx wanted/\YjN scan u tx in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial Ybf scan ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->(forall a,wanted a ->Yew owns lo bs arr buf a) ->Yhu scan tx hp outer sources ->88<=w2n(YE bs) ->w2n bo+88<=w2n arr -> (forall(vs:list(panSem.v 64))p ls rt,lookup_code Yi(strlit "idx_start_storage")vs=Some(p,(ls,rt)) ->forall s t v,reached Ybf scan p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->Inv s ->(forall a,Ya s(strlit "addr")a ->Ynr s tx a) ->Inv t) ->evaluate(Ybf,scan)=(Some(panSem.Return rv),last) ->Inv last.
Proof.
intros Carry owns Tables Inv M Base Root Start Order Floor Low Before Fit Selected Dir K88 BoArr88 Index Run.
refine(YiyI cut initial scan last baseline bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo rv Carry _ _ M Base Root Start Order Selected _ Index Run).
- intros X u v E(R&P& (St&Mark) &Hdr& (Payload&Includes&Past) &Link& (Q&Rw&Wy&W24) &Tx);split;[exact(YTC u v hp sources X E R)|split;[exact(YWN u v bs bo buf _ E P)|split;[exact(conj(Yhby scan u v bs tx sources E St)(YEy scan u v bs tx Mark(YJg u v bs tx E)))|]]].
split;[intro Seed;exact(Yh4f u v msg E(Hdr Seed))|split;[exact(conj(YiyF cut scan u v bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched E Payload) (conj Includes(fun p k a J C=>eq_trans(f_equal(fun z=>memory z a)E)(Past p k a J C))))|split;[intro I;exact(Yov u v bs E(Link I))|split]]].
2:{ intros a Ca;rewrite<-(Tx a Ca);exact(f_equal(fun z=>memory z a)E). }
split;[exact(YKS u v bs tx buf arr E Q)|split;[exact(YqR u v bs _ E Rw)|split]].
+intros y G Ly Ky;rewrite<-(Wy y G Ly Ky);exact(f_equal(fun z=>memory z y)E).
+intros off FitOff;rewrite<-(W24 off FitOff);exact(f_equal(fun z=>memory z(bo+n2w off)%w)E).
- intros X u v D B W Tu Tv Work Name Effect(R&P& (St&Mark) &Hdr& (Payload&Includes&Past) &Link& (Q&Rw&Wy&W24) &Tx);split;[exact(YgI3 u v hp sources X R D B W)|split].
+refine(YhTS u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X _(proj1 Tu)(proj1 Tv)Work Order Floor Low Before Fit(proj1(proj2 Tu))_ P W Name).
intros b len(row&Member&Width&Seg);exact(proj2(R row Member Width)b len Seg).
+assert(MarkV:mark_step scan v bs tx).
{ refine(YEy scan u v bs tx Mark _).
exact(YiRF u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X(YdV u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu)) (proj2(proj2(proj2(proj2 Work))))W). }
split;[exact(conj(Yhbx scan u v bs tx msg fence first owns X sources(proj1(proj1 Tu)) (proj2(proj2(proj2(proj2 Work))))D B W St)MarkV)|].
split;[intro Seed;exact(Yh4i u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X W Tu Work Name(Hdr Seed))|split;[exact(conj(Effect scan sources watched Payload) (conj Includes(fun p k a J C=>eq_trans(W p k a(Includes p k J)C)(Past p k a J C))))|]].
split;[intro I;exact(Yhbl u v bs tx msg fence first owns X(proj1(proj1 Tu))(proj1(proj1 Tv))(proj2(proj2(proj2(proj2 Work))))W D B(Link I))|].
split;[|intros a Ca;rewrite(YhU4 u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X(YdV u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))Work W a Ca);exact(Tx a Ca)].
split;[exact(Yf0I u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X D B W Tu Work Name Q)|].
pose proof Work as(_&_&Prefix&_&_).
split;[exact(YhU3 u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X(YdV u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))Work D B W Rw)|split].
*intros y G Ly Ky;unfold YD in G.
rewrite(W _ _ y Prefix ltac:(unfold YD;change(w2n(n2w 88:word 64))with 88;lia));exact(Wy y ltac:(unfold YD;lia)Ly Ky).
*intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
rewrite(W _ _(bo+n2w off)%w Prefix ltac:(unfold YD;change(w2n(n2w 88:word 64))with 88;lia));exact(W24 off FitOff).
- intros inner x en X key slot Inner Ii Item Ix At Live Ts RX Work Ad Sl.
destruct Start as(((X0&T0&_) &_) &_).
destruct Ii as(_&_&Snapshot).
destruct Ix as(((Xi&Ti&Wi&RowsI&_) &_) &_).
apply(YhTn initial scan inner x en bs tx msg fence first owns hp outer sources X slot(proj1 M)Root Inner Item At Sl(proj1(proj1 T0))Dir Snapshot).
+intros row In Width Local;exact(proj1(RowsI row In Width)).
+intros row In Width b len a Part W;exists b,len;exact(conj(proj2(proj1 RX row In Width)b len Part)W).
Qed.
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
Import panLang.
Local Example directory_tail_index_entry:FLOOKUP Yi(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_idx_start_storage,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
    Theorem YiyK(cut:word 64)input ctxt s0 k sys scan last baseline(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo rv lower hp0 outer sources(wlo:N)(watched:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ybf scan ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>Yj9 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Yc3 u bs tx buf arr msg owns X/\Yhf u hp0 sources X/\Yll u bs bo buf(Yc9 sources) /\(Yp5 scan u bs tx sources/\mark_step scan u bs tx) /\(YbF scan msg ->YlA u msg) /\YNC cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcB bentry bs ->YcB u bs) /\(YnK bentry bs bo arr tx buf wlo u/\(forall a,YD tx 72 a ->memory u a=memory bentry a))) /\YbA u msg) /\Ymf baseline u tx wanted/\YjN scan u tx in FLOOKUP(globals sys)Ybm=Some(ValWord buf) ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=floor ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf -> (forall a,wanted a ->Yew owns lo bs arr buf a) ->Yhu scan tx hp0 outer sources ->88<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n(YE bs) -> (forall s X,reached Ybf scan(Yh guestFn_idx_start_storage)s ->Inv s ->Tables X s ->Yc3 s bs tx buf arr msg owns X ->YNC cut scan s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched ->FLOOKUP(globals s)Ybm=Some(ValWord buf) -> (forall addr,Ya s(strlit "addr")addr ->Ynr s tx addr) ->YP5 start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(YuN s sources) /\ forall t v,evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->Tables(Ygb s t X)t ->Yc3 t bs tx buf arr msg owns(Ygb s t X) ->Yhf t hp0 sources(Ygb s t X) ->YNC cut scan t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(Ygb s t X)sources watched) ->evaluate(Ybf,scan)=(Some(panSem.Return rv),last) ->lower<=clock last ->Inv last.
Proof.
intros D start Sys At U Pair owns Tables Inv Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey Sites Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
refine(YiyJ cut start scan last baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo rv hp0 outer sources wlo watched M(Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Sys At)Entry Order Floor ltac:(unfold sourceBase in Low;lia)Before Fit Selected Directory K88 BoArr88 _ Run).
intros vs p ls rt Look s t v Here E Live KeyAt.
unfold lookup_code in Look;rewrite directory_tail_index_entry in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof Live as(((X&Ts&Work&Rows&G& (St&Mark) &Hdr&Cache&Link& ((Prot&Rws&Wy&W24) &TxS)) &Stable) &Obs&Snap).
assert(KB:FLOOKUP(globals s)Ybm=Some(ValWord buf))by(rewrite(YNy sys s _(YN _ _(proj1 M)_ _ Sys)(reached_trans _ _ _ _ _ _ At Here));exact Key).
pose proof(Sites s X Here Live Ts Work Cache KB KeyAt)as(S&NextData).
destruct Ts as(Reg&Cov&Sep&Header).
assert(Room:forall h,Yn s h ->w2n bo+72<=w2n h).
{ intros h Ptr;destruct Reg as(_&h0&parts&records&zones&old&fresh&ix&P&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bound&_).
unfold Yn in Ptr,P;rewrite P in Ptr;injection Ptr as<-;lia. }
pose proof(YaP _ _ _ _ Here)as Time;rewrite Run,E in Time;cbn[snd]in Time.
pose proof(proj1(YdV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as Runtime.
assert(BsLow:88<=w2n bs)by(unfold sourceBase in Low;lia).
assert(Pre:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold YbE;right;right;right;right;right;split;reflexivity. }
assert(Scratch:owns buf 64).
{ left;left;left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(TxRec:owns tx 72)by(left;left;right;split;reflexivity).
destruct(Yh16 s bs tx buf arr msg fence first owns bo Runtime Pre Scratch TxRec BsLow BsBuf BufTx Prot)as(hu&os0&r72&fs&Hu&B0&B72&Tr&Rd&TxHu&Geometry).
set(GR:=fun(b:word 64)(len:N)=>b=YE bs/\len=Yds(YE bs)arr).
set(extra:=fun b len=>(Yc9 sources b len \/YQ5 bs tx(os0++fs)b len) \/GR b len).
assert(BlS:List.Forall2(YaU s bs)(block_rows++[YaL])(os0++[r72]))by(apply List.Forall2_app;[exact B0|constructor;[exact B72|constructor]]).
assert(RdS:forall r,List.In r(os0++[r72]) ->Ybl s hu r)by(intros r I;apply Rd;apply List.in_app_iff;now left).
assert(StrongS:forall r,List.In r(os0++[r72]) ->YaB s hu r).
{ pose proof(proj2(YdV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as(hq&parts0&records0&zones0&old0&fresh0&ix0&Hq&_&Bp&_&Gp&StrongP&_).
assert(Ehq:hq=hu)by(unfold Yn in Hq,Hu;rewrite Hu in Hq;injection Hq as ->;reflexivity).
subst hq.
assert(EO:old0=os0++[r72]).
{ apply(Yif s hu hu bs _ _ _ Bp BlS);[intros r I;exact(proj1(proj1 Gp r(in_or_app _ _ _(or_introl I))))|exact RdS]. }
subst old0;intros r I;exact(StrongP r(in_or_app _ _ _(or_introl I))(or_introl I)). }
pose proof(Rws hu(os0++[r72])BlS StrongS)as SepS.
assert(Both:forall hp r ix,Yn s hp ->Ypu s hp bo bo bs r ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo ix)) ->Yaw ix=60 ->YaB s hp ix -> (forall b len,extra b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) /\ (forall b len,extra b len ->YU b len buf 64) /\Yau extra r/\Yau extra ix).
{ intros hp r ix H Ret Name Size Ready.
destruct(G hp r ix H Ret Name Size Ready)as(B1&A1&R1&I1).
destruct(Geometry hp r ix H Ret Name Size Ready)as(B2&A2&R2&I2).
assert(Ehp:hp=hu)by(unfold Yn in H,Hu;rewrite Hu in H;injection H as ->;reflexivity).
subst hp.
assert(Er:r=r72).
{ apply(Yba s hu hu r r72(proj1(proj2(proj2(proj2(proj2(proj2 Ret))))))(RdS r72 ltac:(apply in_or_app;right;left;reflexivity))).
destruct Ret as(_& (_&S1) &_);destruct B72 as((_&S2) &_);change(Yl s bs 72=Word(Yo r72))in S2;rewrite S1 in S2;injection S2 as EqAddr;exact EqAddr. }
subst r.
split;[intros b len[[C|C]|(-> & ->)];[exact(B1 b len C)|exact(B2 b len C)|unfold Yds;lia]|split;[intros b len[[C|C]|(-> & ->)];[exact(A1 b len C)|exact(A2 b len C)|left;unfold Yds;lia]|split]].
- intros b len c w[[C|C]|(-> & ->)]Sg;[exact(R1 b len c w C Sg)|exact(R2 b len c w C Sg)|].
exact(SepS r72 ltac:(apply in_or_app;right;left;reflexivity)c w Sg).
- intros b len c w[[C|C]|(-> & ->)]Sg;[exact(I1 b len c w C Sg)|exact(I2 b len c w C Sg)|].
destruct(Prot hu(os0++[r72])fs ix Hu BlS Tr(fun q I=>Rd q ltac:(apply List.in_app_iff in I as[I|I];apply List.in_app_iff;[left;exact I|right;exact I]))Name Ready)as(S1&_).
pose proof(ready_segments_above s hu ix Ready c w Sg)as Up;left;unfold Yds;lia. }
destruct(Yh18 input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X extra(YuN s sources)D Sys(reached_trans _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room Header Sep Cov KeyAt Both(ltac:(intros b0 len0 C0;destruct C0 as[[C0|C0]|C0];[left;left;exact C0|right;right;exists hu,os0,r72,fs;exact(conj Hu(conj B0(conj B72(conj Tr(conj Rd C0)))))|right;left;exact C0]))S E ltac:(lia))as((Wt&Post) &StableT&Observed&Outer&Kept&NewGeometry&Moved&Row72&MsgPeer).
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
pose proof(YgI4 s t hp0 sources X(Ygb s t X)Rows Dom Byte(fun b len K=>or_introl K) (fun b len a C W=>Kept b len a(or_introl(or_introl C))W))as NextRows.
pose proof(Yh0x t bs bo buf extra(Yc9 sources)NewGeometry(fun _ _ C=>or_introl(or_introl C)))as NextPeers.
pose proof(Yh14 s t bs tx buf arr hu os0 r72 fs Dom Byte Hu B0 B72 Tr Rd BsBuf BufTx TxHu(fun b len a C W=>Kept b len a(or_introl(or_intror C))W)Moved Row72 Prot)as ProtT.
assert(GCell:forall y:word 64,w2n(YE bs)<=w2n y ->w2n y+8<=w2n arr+128 ->memory t y=memory s y).
{ intros y L1 L2;apply(Kept _ _ y(or_intror(conj eq_refl eq_refl)));unfold YD,Yds;lia. }
assert(WyT:forall y:word 64,YD(YE bs)(w2n bo-w2n(YE bs))y ->wlo<=w2n y ->w2n(YE bs)+52<=w2n y ->memory t y=memory bentry y).
{ intros y Gy Ly Ky;unfold YD in Gy;rewrite(GCell y ltac:(lia)ltac:(lia));exact(Wy y ltac:(unfold YD;lia)Ly Ky). }
assert(W24T:forall off,16<=off/\off+8<=72 ->memory t(bo+n2w off)%w=memory bentry(bo+n2w off)%w).
{ intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
rewrite(GCell(bo+n2w off)%w ltac:(lia)ltac:(lia));exact(W24 off FitOff). }
assert(TxT:forall a,YD tx 72 a ->memory t a=memory bentry a).
{ intros a C;rewrite(Kept tx 72 a(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))C);exact(TxS a C). }
destruct Moved as(Grow&MovedIx).
assert(KeepStart:Ycf(YQ5 bs tx(os0++fs))s t)by(intros b len a C W;exact(Kept b len a(or_introl(or_intror C))W)).
destruct(YVS t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ygb s t X)(proj1 Post)Wt Order Floor BsLow Before Fit)as(origin&registry&Rr&ks&ns&ord&half&parts1&records1&zones1&hpt&row&st&NameT&SizeT& (LiveT&_) &Ht&_&_&_&_&_&SlotRow&ReadyRow&_&_&_&_&_&RetRow&_&_).
destruct(NewGeometry hpt row st Ht RetRow NameT SizeT LiveT)as(_&_&ApRow&_).
assert(Bt:List.Forall2(YaU t bs)block_rows os0).
{ apply(Y6r s t bs block_rows os0 72 Dom ltac:(pose proof(w2n_lt hu);lia)Yh12);[|exact B0].
intros a C;exact(KeepStart bs 72 a(or_introl(conj eq_refl eq_refl))C). }
assert(KeptR:forall r,List.In r os0 ->Ybl t hpt r).
{ intros r I;apply(Yh13 s t hu hpt bs tx(os0++fs)Dom Byte(Grow hu hpt Hu Ht)KeepStart);[|apply in_or_app;left;exact I].
intros q J;apply Rd;apply List.in_app_iff in J as[J|J];apply List.in_app_iff;[left;apply List.in_app_iff;left;exact J|right;exact J]. }
assert(RowsT:Ye3 t bs arr).
{ intros hp' items BindT ReadyT q Inq c kl Seg.
destruct(List.Forall2_app_inv_l _ _ BindT)as(o1&o2&B1' &B2' & ->).
inversion B2' as[|spec r' sl ol Br Bnil];subst.
inversion Bnil;subst.
assert(E1:o1=os0).
{ apply(YtW t hp' hpt bs block_rows o1 os0 B1' Bt);[|exact KeptR].
intros r I;exact(YaQ t hp' r(ReadyT r ltac:(apply in_or_app;left;exact I))). }
subst o1.
assert(Er:r'=row).
{ apply(Yba t hp' hpt r' row(YaQ t hp' r'(ReadyT r' ltac:(apply in_or_app;right;left;reflexivity)))(YaQ t hpt row ReadyRow)).
destruct Br as((_&S1) &_);destruct SlotRow as(_&S2);change(Yl t bs 72=Word(Yo r'))in S1;rewrite S1 in S2;injection S2 as EqAddr;exact EqAddr. }
subst r'.
apply in_app_or in Inq as[Iq|[<-|[]]].
- exact(SepS q ltac:(apply in_or_app;left;exact Iq)c kl Seg).
- exact(ApRow _ _ c kl(or_intror(conj eq_refl eq_refl))Seg). }
assert(MarkT:mark_step scan t bs tx).
{ refine(YEy scan s t bs tx Mark _).
exact(YiRE input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X(YuN s sources)D Sys(reached_trans _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room KeyAt S E ltac:(lia)). }
assert(StT:Yp5 scan t bs tx sources).
{ refine(Yhbw scan s t bs tx sources hu os0 fs St B0 Tr _ _ _ Dom Byte KeepStart).
- intros r I;apply Rd;apply in_app_or in I as[J|J];apply in_or_app;[left;apply in_or_app;now left|now right].
- pose proof(w2n_lt hu);lia.
- pose proof(w2n_lt hu);lia. }
assert(HdrT:YbF scan msg ->YlA t msg).
{ intro Seed.
refine(Yh20 s t bs tx msg fence first owns buf Runtime(Hdr Seed) (conj Grow MovedIx)MsgPeer _).
pose proof Runtime as(hh0&oss&fss&wss&PtrR&_&_&_&_&_&MFR&FHR&_).
apply(Yh4h s t msg ltac:(pose proof(w2n_lt hh0);lia)).
intros a C;exact(MsgPeer msg 176 a(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))C). }
assert(LinkT:YcB bentry bs ->YcB t bs).
{ intro InitialIndex.
pose proof(Yhbn input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X(YuN s sources)D Sys(reached_trans _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room Header Sep Cov KeyAt S E ltac:(lia)(proj1(proj1 Post))(Link InitialIndex))as FinishIndex. exact FinishIndex. }
exact(conj(conj(ex_intro _(Ygb s t X)(conj Post(conj Wt(conj NextRows(conj NextPeers(conj(conj StT MarkT)(conj HdrT(conj(NextData t v E Post Wt NextRows)(conj LinkT(conj(conj ProtT(conj RowsT(conj WyT W24T)))TxT))))))))))StableT)(conj(YtY baseline s t tx wanted Obs Observed)(YIT scan s t _ _ tx Snap E Outer))).
Qed.
End QVq.
Module Qcn5.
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
Import QdO QaD QbpZ Qbpa QqW Qzj Qbpj QcA7 QbpJ QbrC QbrE QbrF Qbpc Q3C QF5 Qbpb QbpY QcAE QbpW Qbpf Qev Qas QB8 QeN QT Qag QU Qbow Qb3 Qan Qah QbpE QbpG Qya Qboq QnM QQ Qba Qac Qai Q6S QJ QaU Qab QcF Qceu QcfE QcfA Qcev QY QN Qat QG Qo3 Qaz QvS QbOX Qaya Qayc QlC Qyq QayT Qr3 QfA Qae Qa9 QcC QdZ Qcr QcfG QcfD QcfF Qbph.
Open Scope N_scope.
Import alignment.
Import panLang.
Import Qbpi QcfH Q3C.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Local Opaque Yi guestAst evaluate.
Lemma scan_region_weaken {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(P Q:(word 64->N->Prop)->Prop):Y4n s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop P ->(forall Y,P Y ->Q Y) ->Y4n s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Q.
Proof.
intros(Runtime&top&ps&rs&zs&os&fs&ix&P0&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Start&R&Apart&Scratch&Safe0&Fl&Bound&Reg& (Heat&Protect) &Last)Sub.
split;[exact Runtime|exists top,ps,rs,zs,os,fs,ix];do 17(split;[assumption|]).
split;[exact(conj Heat(fun q N0 R0=>Sub _(Protect q N0 R0)))|exact Last].
Qed.
Lemma YiyL {F}(cut:word 64)(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item lo:w2n pl+64<=w2n bs ->w2n bs<=w2n arr ->w2n bs<=w2n cut ->Yn s h ->YimU cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->w2n bs<=w2n h/\ (forall Y,Yz7 s h buf Y/\Yau Y item/\Yau(YV st)item ->Yz7 s h buf(fun p k=>Y p k \/Yb07 pl lo p k) /\ Yau(fun p k=>Y p k \/Yb07 pl lo p k)item/\Yau(YV st)item).
Proof.
intros PL BA BC H(N&_&S&Loc&_&Order& (hp&_&_&_&P&_&_&Bt&Tf&Fm&Mf&Fh&_) &_).
assert(hp=h)by(unfold Yn in H,P;rewrite H in P;now injection P);subst hp.
split;[lia|].
intros Y((q&Name&Size&Ready&Away) &Old&Gap).
assert(st=q)by(apply(Yba s h h st q(YaQ s h st(S h H))(YaQ s h q Ready));rewrite Name in N;now injection N).
subst q;split.
- exists st;split;[exact Name|split;[exact Size|split;[exact Ready|]]].
intros b len p k[[I|I]|I]J.
+exact(Away b len p k(or_introl I)J).
+left;unfold Yb07 in I;pose proof(Order p k(or_introl J));lia.
+exact(Away b len p k(or_intror I)J).
- split;[apply(Yh23 pl lo item Y);[|exact Old]|exact Gap].
intros p k Seg;specialize(Loc p k Seg);lia.
Qed.
Theorem YiyM(cut:word 64)input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let root:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start root sys ->reached root sys index_body en ->lower<=clock(snd(evaluate(root,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->aligned 3 buf ->Yc3 en bs tx buf arr msg(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)X ->FLOOKUP(globals en)Ybm=Some(ValWord buf) -> (exists addr,Ya en(strlit "addr")addr/\Ynr en tx addr) ->Yjp en bs tx buf arr ->Yll en bs bo buf(Yc9 sources) ->Yj9 en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)X ->YlA en msg ->YhF en ws bs pl cut X item ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) -> (forall p len,YdL cut item p len ->YMy buf tx packet p len) ->Yaj bs tx ->w2n(YE bs)+64<=w2n arr+128 ->Y2p cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item ->Yh21 start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(scan_words start pl bo)X sources.
Proof.
intros D start root Sys At Time U Pair Nib Front PL B O A K ArrFloor Above Below Fit Room Align Workspace KB(addr&Key&ArgIx)Prot Peers LoopU Heads Data World Band Ord KeyBound Old.
split;[exact Heads|].
intros hp r H Ret.
assert(L:88<=w2n pl)by(change(w2n YG)with 2701132496 in Front;lia).
assert(Floor:w2n bs<=floor)by lia.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(root,sys))as[result last]eqn:E;cbn[snd]in Time;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(Yh1w input ctxt s0 k sys lower index_body en bs ws D Sys At Cut U Pair(proj1 Ret)World)as(End&Work).
destruct(YimV cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item Fit ltac:(lia)A K LoopU Prot(fun h q P N R=>proj2(Heads h q P N R))Data Band Old)as(st&Res).
pose proof(Yxv en ws bs pl cut X(YdL cut item)item Data(fun p l J _=>J))as Exact.
assert(PacketBounds:w2n tx<=w2n packet/\w2n packet+96<=w2n hp).
{ pose proof(proj1(proj1 LoopU))as(h&_&_&_&Ptr&_&_&_&TF&FM&_&_&_&_&_&_&_&_&_&Limits).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(proj2(proj2(Limits packet(w2n stop-w2n packet)(or_intror(conj eq_refl eq_refl)))));lia. }
assert(Cache:YbY en hp ws item).
{ refine(YWp en ws bs pl cut _ item hp Exact World ltac:(lia)_).
pose proof(proj1(proj2 Old))as(h&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Limits).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
intros p len J;exact(proj2(proj2(Limits p len J))). }
pose proof(Yimh cut en hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item r st Workspace Ord KeyBound L PL B O ArrFloor A K H Ret Data Old Band Res)as Safe.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Me.
pose proof Work as(_&_&_&nib&Nx&_).
pose proof(Nib nib Nx)as N0.
set(low:=N.max(w2n nib+64)(w2n YG)).
assert(LL:88<=low)by(unfold low;change(w2n YG)with 2701132496;lia).
assert(LP:low<=w2n pl)by(unfold low;lia).
assert(Wide:forall a,scan_words start pl bo a ->Yf6 pl bo a \/Yb07 pl low a 24).
{ intros a[I|(Hi&Sp&Lo)];[now left|right;unfold Yb07,low;specialize(Lo nib Nx);lia]. }
assert(LocAll:forall p k,YV item p k ->w2n pl+64<=w2n p).
{ pose proof Res as(_&_&_&Loc&_&_& (hp1&_&_&_&_&_&_&Bt&Tf&Fm&_) &_).
intros p k0 J;specialize(Loc p k0 J);lia. }
assert(Marked:forall u,reached index_body en Ycy u ->exists h,Yn u h/\YbY u h ws item/\ Y4n u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(fun Y=>Yau Y item)).
{ intros u Hit.
destruct(Yimb cut en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item Me Key KB ltac:(lia)K ArgIx Res Hit)as(Ru&Words).
pose proof Ru as(_&_&_&_&_&_& (h&_&_&_&Ptr&_) &_).
exists h;split;[exact Ptr|split].
- refine(proj2(Yh4b en u ws bs pl cut X item hp h L End H Ptr _ Data Cache Words)).
exact(proj2(Yaf _ _(proj1 decoder_keeps_ws)index_body en Ycy u(proj1 Me)ltac:(vm_compute;reflexivity)Hit)).
- destruct(Yimf cut u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K Floor Ptr Ru)as(Runtime&top&ps&rs&zs&os&fs&ix&P&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Start&R&Apart&Scratch&Safe0&Fl&Bound&Reg& (Heat&Protect) &Last).
split;[exact Runtime|exists top,ps,rs,zs,os,fs,ix];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
intros q Nq Q;exact(proj1(proj2(proj2(Protect q Nq Q)))). }
exists ws,item;split;[|split;[|split;[|split;[pose proof(proj1 Work)as Low;change(w2n YG)with 2701132496 in Low;unfold sourceBase;lia|exact(conj Cache(conj(conj End Safe)Work))]]]].
- intros u h Hit Tables Hu.
destruct(Marked u Hit)as(top&Ptr&Ready&Regions).
assert(top=h)by(unfold Yn in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
pose proof(proj1 Tables)as(top&_&_&_&P0&_&_&Bt0&Tf0&Fm0&Mf0&Fh0&_).
assert(top=h)by(unfold Yn in P0,Hu;rewrite Hu in P0;now injection P0);subst top;clear P0.
destruct(Yh24 u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ low(scan_words start pl bo)L PL B O A K Floor Hu Regions LL LP ltac:(lia)Wide(fun Y=>Yh23 pl low item Y LocAll))as(Y&Away&Bounds&Look&RC&Ix&Early).
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Site.
pose proof(YjX input ctxt s0 k sys Ycy u D Sys Site)as Eq.
unfold low in Bounds;exists nib,Y;split;[now rewrite Eq|split;[intros b len C;pose proof(Bounds b len C);lia|split;[|exact(conj Look(conj RC(conj Ix Early)))]]].
destruct(proj1 Tables)as(top&os&fs&ws0&Ptr&_&Limit&_).
assert(top=h)by(unfold Yn in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
exact(YEZ input ctxt s0 k sys u h ws item lower Y D Sys Site U Pair Hu Limit Work Ready Away(N.le_trans _ _ _ Time(YaP _ _ _ _ Site))).
- intros u h Hit Tables Hu.
destruct(Yimd cut en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item Me Key KB ltac:(lia)K ArgIx Res Hit)as[(Here&_)|(before&last&v&Seen& (Before&_) &Run&Exit)].
+destruct(YiyL cut u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item low PL ltac:(lia)ltac:(lia)Hu Here)as(TopLow&Widen).
destruct(Yh24 u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ low(scan_words start pl bo)L PL B O A K Floor Hu(scan_region_weaken u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _(fun Y=>Yz7 u h buf Y/\Yau Y item/\Yau(YV st)item) (Yimf cut u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K Floor Hu Here) (fun Y J=>proj2 J))LL LP TopLow Wide Widen)as(Y& (Live&_) &Bounds&Look&RC&Ix&Early).
exists Y;split;[intros b len C;pose proof(Bounds b len C);lia|split;[intros b len C;exact(proj2(proj2(proj2(proj2(Bounds b len C)))))|exact(conj Live(conj Look(conj RC(conj Ix Early))))]].
+destruct(Marked before Seen)as(top&Ptr&Ready&_).
destruct(YiyL cut before top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item low PL ltac:(lia)ltac:(lia)Ptr Before)as(TopLow&Widen).
destruct(Yh24 before top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ low(scan_words start pl bo)L PL B O A K Floor Ptr(scan_region_weaken before bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _(fun Y=>Yz7 before top buf Y/\Yau Y item/\Yau(YV st)item) (Yimf cut before top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K Floor Ptr Before) (fun Y J=>proj2 J))LL LP TopLow Wide Widen)as(Y& (Live&Away&Gap) &Bounds&Look&RC&Ix&Early).
destruct Before as(Named&Size&St&Loc&_&Order& (hp0&_&_&_&P&Al&Lim&Bt&Tf&Fm&Mf&Fh&_) &_).
assert(hp0=top)by(unfold Yn in Ptr,P;rewrite Ptr in P;now injection P);subst hp0.
specialize(St top Ptr).
assert(Parts:forall b len,Yh1o before top Y b len ->Y b len \/YV st b len).
{ intros b len[C|(q&Nq&Rq&S)];[now left|right].
assert(st=q)by(apply(Yba before top top st q(YaQ before top st St)(YaQ before top q Rq));rewrite Nq in Named;now injection Named).
now subst q. }
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Site.
pose proof(YjX input ctxt s0 k sys Ycy before D Sys Site)as Eq.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Site))as Clock.
assert(Low:sourceBase<=w2n top)by(unfold sourceBase;change(w2n YG)with 2701132496 in Front;lia).
unfold low in Bounds;exists Y;refine(Yh1p input ctxt s0 k sys before last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop top nib lower v Y(scan_words start pl bo)D Sys Site U Pair Ptr Al Low Lim ltac:(now rewrite Eq)_ _ _ Run _ u h Exit Hu).
*split;[intros b len C;pose proof(Bounds b len C);lia|split;[intros b len C;exact(proj2(proj2(proj2(proj2(Bounds b len C)))))|exact(conj Live(conj Look(conj RC(conj Ix Early))))]].
*intros b len C;destruct(Parts b len C)as[J|J];[pose proof(Bounds b len J);lia|].
destruct St as(Base&_&Str&R).
pose proof(Yh1 before top _ _ _ _ R Base Str b len J).
pose proof(Order b len(or_introl J));lia.
*refine(YEZ input ctxt s0 k sys before top ws item lower _ D Sys Site U Pair Ptr Lim Work Ready _ Clock).
intros b len p w C J;destruct(Parts b len C)as[T|T];[exact(Away b len p w T J)|exact(Gap b len p w T J)].
*rewrite Run in Clock;exact Clock.
- intros u mid q Hit Row Eq.
destruct(Marked u Hit)as(h&Hu&Ready&Runtime&top&ps&rs&zs&os&fs&ix&Ptr&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Start&R&Apart&Scratch&Safe0&Fl&Bound&Reg& (Heat&Protect) &Last).
assert(top=h)by(unfold Yn in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
pose proof Runtime as(top&os0&fs0&ws0&Ptr&_&Limit&_).
assert(top=h)by(unfold Yn in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Site.
refine(YEZ input ctxt s0 k sys u h ws item lower _ D Sys Site U Pair Hu Limit Work Ready _(N.le_trans _ _ _ Time(YaP _ _ _ _ Site))).
intros b len p w C J;apply(Protect ix Name R b len p w);[|exact J].
exact(Yh25 u h bs tx msg pl bo _ dir ps rs zs ix fence first mid q Runtime Hu Row b len C).
Qed.
End Qcn5.
Module QW2.
Import Qat QCj.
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
Import panLang.
Import QaD QF5 Qbph Qev Qas QB8 QeN QT Qag Qb3 Qan QH9 Qah Qgo Qht QzC Qya QQ Qba QnJ Qai Qaf QJ QY QN Qau QG QBY Qo3 Qaz QvS Qayc Qtz Qr3 QuN QdZ QVp QVq Q3C Qcn5.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Theorem YiyN(cut:word 64)input ctxt s0 k sys scan last baseline(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources(wlo:N)(watched:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ybf scan ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->let wanted:=scan_words start pl bo in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>Yj9 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Yc3 u bs tx buf arr msg owns X/\Yhf u hp0 sources X/\Yll u bs bo buf(Yc9 sources) /\(Yp5 scan u bs tx sources/\mark_step scan u bs tx) /\(YbF scan msg ->YlA u msg) /\YNC cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcB bentry bs ->YcB u bs) /\(YnK bentry bs bo arr tx buf wlo u/\(forall a,YD tx 72 a ->memory u a=memory bentry a))) /\YbA u msg) /\Ymf baseline u tx wanted/\YjN scan u tx in FLOOKUP(globals sys)Ybm=Some(ValWord buf) ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=floor ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf -> (forall a,wanted a ->Yew owns lo bs arr buf a) ->Yhu scan tx hp0 outer sources ->88<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n(YE bs) ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->Yaj bs tx ->w2n(YE bs)+64<=w2n arr+128 ->YbF scan msg ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->evaluate(Ybf,scan)=(Some(panSem.Return rv),last) ->lower<=clock last ->Inv last.
Proof.
intros D start Sys At U Pair wanted owns Tables Inv Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey Nib SP PL Above Below Room Size Ord KeyBound Warm Time Run Cut.
refine(YiyK cut input ctxt s0 k sys scan last baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo rv lower hp0 outer sources wlo watched D Sys At U Pair Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey _ Run Cut).
intros u X Hit Live Ts Work((L&ws&item&W&Data& (Band&FromMid) &High&Watch) &Inc&Past)KB ScanIx.
destruct Live as(((Y&_&_&_&Peers&_&Hdr&_&_& ((Prot&_) &_)) &_) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as ToMid.
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Site.
destruct(YeN1 start scan u(proj1 M)ToMid Hit)as(call0&addr&slot&_&_&_&Addr&_).
assert(World:FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws)).
{ rewrite(proj2(Yaf _ _(proj1 decoder_keeps_ws)Ybf scan _ _(YN _ _(proj1 M)_ _ ToMid)ltac:(vm_compute;reflexivity)Hit));exact W. }
split.
- refine(Yh22 start scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X sources(proj1 M)ToMid Hit ltac:(lia)Ts Prot _).
exact(YiyM cut input ctxt s0 k sys u lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item D Sys Site Time U Pair Nib SP PL Before ltac:(lia)ArrBuf BufTx Floor Above Below Room Size Al Work KB(ex_intro _ addr(conj Addr(ScanIx addr Addr)))Prot Peers Ts(Hdr Warm)Data World Band Ord KeyBound High).
- intros t v RunIdx Post _ _.
destruct(YiyD cut input ctxt s0 k sys u lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item v t watched D Sys Site Time U Pair Nib SP PL Before ltac:(lia)ArrBuf BufTx Floor Above Below Room Size Al Work KB(ex_intro _ addr(conj Addr(ScanIx addr Addr)))Prot Peers Ts(Hdr Warm)Data World Band RunIdx High Post scan W FromMid Watch)as(Kept&New).
split;[exact New|split].
+intros p k0 J;left;exact(Inc p k0 J).
+intros p k0 a J C0;exact(eq_trans(Kept p k0 a J C0)(Past p k0 a J C0)).
Qed.
End QW2.
Module QWD.
Import QJ9 QtP Qzj Qau.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.
Import QQj QWc QPv.
Import QV2 QV3 QBD Qa9 QEj QJ9 QtP.
Import QeN QT QpH Qyq QN.
Import Qau QqU QvS QKQ QmH QBj QcD Qn9 QlO QtM Qat Qae QJ Qab QVm QUK QBs QqH Qlq QFn QAW Qb5 QOH QCP QQS QGf QGa Qzj QUZ QdB QmO QdO Qla QEc Qas QKs QUQ QTs QWk.
Open Scope N_scope.
  Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem YiyO(t en b:S)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns X seed item ws(Q:word 64->N->Prop):let retained:=fun p k=>seed p k \/Q p k in(forall p k,Q p k ->88<=w2n p/\24<=k/\w2n p+k<=w2n tx) ->Ydp b dir(Ymo Q) ->Ywo b dir buf tx Q ->YBc item seed(w2n packet+96)t en bs pl rows n bo arr tx log buf msg fence first ->Yj b=Yj en ->Yay en ws item ->Ylu t en bs pl rows n bo arr tx log buf msg fence first packet stop ->Ylg bs arr tx packet item ->48<=w2n arr ->w2n bs<=w2n arr ->w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->YMW en dir ->YnV en dir tx ->Ywo b dir buf tx(YdL(Ydx arr)item) ->Yru b bs ->Yb7 b tx ->named_storage_index_covered b X ->Yc3 b bs tx buf arr msg owns X ->Yd2 b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=> (exists origin registry regions,Yd6 X origin b hp registry regions packet/\YgV b hp dir registry regions X/\ YlM registry regions records zones/\ forall p len,retained p len -> (forall c k,regions c k ->YU p len c k) /\ forall ad r,registry ad r -> (forall c k,YV r c k ->YU p len c k) /\YU p len ad 24) /\ exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yo ix)) /\ Yaw ix=60/\Yry b hp parts records zones ix) ->exists Y,(forall p k,retained p k ->Y p k) /\ YoQ(fun p k=>YdL(Ydx arr)item p k \/Q p k)b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y/\ Yc3 b bs tx buf arr msg owns Y.
Proof.
intros retained Span0 Limit0 Extra Seed Frame Live Pub Bands Arr Bs Tx Order Cache Limits Span Sep Name Index Work(Runtime&hp&parts&records&zones&old&fresh&index&A&B&C&D&E&F1&G&H&I&J&K&L&M&N1&O&P&Q9& (Heat& (origin&registry&regions&Group&Accounts&Private&Away) &Named) &IX).
pose proof(YhVs b bs tx msg fence first owns tx Runtime Name(N.le_refl _))as ReadBound.
exists(fun p len=>X p len \/retained p len).
refine(conj(fun _ _ H0=>or_intror H0) (conj _(YinE b bs tx buf arr msg owns X retained Work))).
refine(conj _(conj _(conj Sep(conj ReadBound _)))).
2:{ intros h r H0 Key R c l Seg.
destruct(Span h r H0 Key R c l Seg)as(U&V0&G0&Gap).
refine(conj U(conj V0(conj G0 _))).
intros p k[Y|Y];[exact(Gap p k Y)|exact(proj2(proj2(proj2(Extra h r H0 Key R c l Seg)))p k Y)]. }
2:{ intros h r H0 Key R p len Part;left;exact(Index h r H0 Key R p len Part). }
split;[exact Runtime|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]).
refine(conj(conj Heat(conj _ Named))IX).
exists b,registry,regions;refine(conj(YinD b origin hp registry regions packet X retained Group _) (conj _ Private)).
- intros p len Part.
pose proof(Away p len Part)as Clear.
destruct Part as[Part|Part].
2:{ destruct Runtime as(h&_&_&_&Pt&_&_&_&Tf&Fm&Mf&Fh&_).
assert(h=hp)by(unfold Yn in A,Pt;rewrite A in Pt;now injection Pt);subst h.
destruct(Span0 p len Part)as(Low0&Width0&Bound0);refine(conj Low0(conj Width0(conj _ Clear)));lia. }
destruct(YinA t en b bs pl rows n bo arr tx log buf msg fence first packet stop seed item ws Seed Frame Live Pub Bands Arr Bs Tx Order p len Part)as(Low&Width&Bound&_).
exact(conj Low(conj Width(conj(Bound hp A)Clear))).
- refine(YinC b hp dir registry regions X retained Accounts _).
intros parts0 c k Piece p len[Part|Part].
+exact(YinB t en b bs pl rows n bo arr tx log buf msg fence first packet dir seed item ws Seed Frame Live Cache Limits Order hp parts0 c k Piece p len Part).
+destruct Limit0 as(top&ps&rs&zs&Catalog&Limit&_).
refine((fun J=>Limit c k J p len Part)_).
refine(YxF b b top hp dir ps parts0 rs zs Catalog _ c k(or_introl Piece)).
intros;reflexivity.
Qed.
Theorem YLB(sys t en b:S)prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns X seed item ws(Q:word 64->N->Prop):let retained:=fun p k=>seed p k \/Q p k in(forall p k,Q p k ->88<=w2n p/\24<=k/\w2n p+k<=w2n tx) ->Ydp b dir(Ymo Q) -> (forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->forall c k,YV ix c k ->(forall p0 k0,Q p0 k0 ->YU p0 k0 c k)) ->YBc item seed(w2n packet+96)t en bs pl rows n bo arr tx log buf msg fence first ->Yj b=Yj en ->Yay en ws item ->Ylu t en bs pl rows n bo arr tx log buf msg fence first packet stop ->Ylg bs arr tx packet item ->48<=w2n arr ->w2n bs<=w2n arr ->w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->YMW en dir ->YnV en dir tx ->Yay sys v prev -> (forall w0 i w q,Yay sys w0 i ->Yay en w q ->Yo7 tx i q) ->Yjp b bs tx buf arr ->YzB b ->YrP sys b ->(forall h,Yn sys h ->w2n h<=w2n tx) -> (forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->w2n dir<=w2n(Yo ix) /\Yau(YV ix)prev) ->Yb7 b tx ->named_storage_index_covered b X ->Yc3 b bs tx buf arr msg owns X ->Yd2 b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=> (exists origin registry regions,Yd6 X origin b hp registry regions packet/\YgV b hp dir registry regions X/\ YlM registry regions records zones/\ (forall c k,regions c k ->(c=packet/\ k=96) \/ (Ymv tx prev c k/\(forall p0 k0,Q p0 k0 ->YU p0 k0 c k))) /\ forall ad r,registry ad r -> (forall c k,YV r c k ->Ymv tx prev c k/\(forall p0 k0,Q p0 k0 ->YU p0 k0 c k)) /\Ymv tx prev ad 24/\(forall p0 k0,Q p0 k0 ->YU p0 k0 ad 24)) /\ exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yo ix)) /\ Yaw ix=60/\Yry b hp parts records zones ix) ->exists Y,(forall p k,retained p k ->Y p k) /\ YoQ(fun p k=>YdL(Ydx arr)item p k \/Q p k)b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y/\ Yc3 b bs tx buf arr msg owns Y.
Proof.
intros retained Span0 Limit0 End0 Seed Frame Live Pub Bands Arr Bs Tx Order Cache Limits OldCache Reloc Prot Pair Origin Limit Old Name Index Work Input.
pose proof(Reloc v prev ws item OldCache Live)as Move.
destruct(YinH sys b bs tx msg fence first owns buf arr dir(YdL(Ydx arr)item) (proj1 Input)Prot Pair Origin Limit)as(Window&Sep).
{ intros h ix H N R.
destruct(Old h ix H N R)as(Dir&Away).
split;[exact Dir|].
intros p k c len((Seg&_) &_)Part.
destruct R as(Base&W&Wide&Content).
destruct(Yh1 _ _ _ _ _ _ Content Base Wide c len Part)as(L&Size&End).
specialize(Limit h H).
destruct(Move c len L ltac:(lia)ltac:(lia) (fun q l J=>Away c len q l Part J)p k Seg);[now right|now left]. }
assert(Extra:Ywo b dir buf tx Q).
{ refine(proj1(YinH sys b bs tx msg fence first owns buf arr dir Q(proj1 Input)Prot Pair Origin Limit _)).
intros h ix H N R;split;[exact(proj1(Old h ix H N R))|].
intros p k c len(Jq&_)Part;pose proof(End0 h ix H N R c len Part p k Jq)as G;unfold YU in*;tauto. }
refine(YiyO t en b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns X seed item ws Q Span0 Limit0 Extra Seed Frame Live Pub Bands Arr Bs Tx Order Cache Limits Window Sep Name Index Work _).
destruct Input as(Runtime&hp&parts&records&zones&old&fresh&index&A&B&C&D&E&F1&G&H&I&J&K&L&M&N1&O&P&Q9& (Heat& (origin&registry&regions&Group&Accounts&Private&Earlier&Slots) &Named) &IX).
split;[exact Runtime|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]).
refine(conj(conj Heat(conj _ Named))IX).
exists origin,registry,regions;refine(conj Group(conj Accounts(conj Private _))).
intros p len Part.
assert(Clear:forall c k,Ymv tx prev c k ->(forall p0 k0,Q p0 k0 ->YU p0 k0 c k) ->YU p len c k).
{ intros c k Er Gap;destruct Part as[Part|Part];[|exact(Gap p len Part)].
exact(YinI t en bs pl rows n bo arr tx log buf msg fence first packet seed item prev Seed Move p len Part c k Er). }
split.
- intros c k Z;destruct(Earlier c k Z)as[(-> & ->)|(Pre&Gap)];[|exact(Clear c k Pre Gap)].
destruct Part as[Part|Part];[|destruct(Span0 p len Part);left;lia].
destruct(YinA t en b bs pl rows n bo arr tx log buf msg fence first packet stop seed item ws Seed Frame Live Pub Bands Arr Bs Tx Order p len Part)as(_&_&_&_&Apart&_).
exact Apart.
- intros ad r Member;destruct(Slots ad r Member)as(Segs&RecordRange&RecordGap).
split;[intros c k Z;exact(Clear c k(proj1(Segs c k Z))(proj2(Segs c k Z)))|exact(Clear ad 24 RecordRange RecordGap)].
Qed.
End QWD.
Module QXM.
Import QUF QCj.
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
Import panLang.
Import QaD QqW QSi QF5 Qev Qas QB8 QeN QT Qb3 Qan QH9 Qgo Qht QzC Qya Qba QnJ Qai QJ Qab QGa QBY QG3 QaR QN Qau QG Qaz QvS Qtz Qr3 QuN QdZ QQS QGf Qat QaT QVf QVq QW2 Q3C.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Theorem YiyP input ctxt s0 k sys scan last final ws(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources(wlo:N)(watched:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ybf scan ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->let cut:=Ydx arr in let wanted:=scan_words start pl bo in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>Yj9 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Yc3 u bs tx buf arr msg owns X/\Yhf u hp0 sources X/\Yll u bs bo buf(Yc9 sources) /\(Yp5 scan u bs tx sources/\mark_step scan u bs tx) /\(YbF scan msg ->YlA u msg) /\YNC cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcB bentry bs ->YcB u bs) /\(YnK bentry bs bo arr tx buf wlo u/\(forall a,YD tx 72 a ->memory u a=memory bentry a))) /\YbA u msg) /\Ymf scan u tx wanted/\YjN scan u tx in FLOOKUP(globals sys)Ybm=Some(ValWord buf) ->forall reserve X,YoQ reserve scan bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Yc3 scan bs tx buf arr msg owns X ->Yhf scan hp0 sources X ->Y7 scan bs tx msg fence first(fun b n=>owns b n \/Yc9 sources b n) -> (forall p k,Yc9 sources p k ->w2n fence<=w2n p) ->Y0M cut scan scan bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources -> (YcB bentry bs ->YcB scan bs) ->YnK bentry bs bo arr tx buf wlo scan -> (forall a,YD tx 72 a ->memory scan a=memory bentry a) ->YbA scan msg ->w2n bs<=w2n dir ->w2n bs+80<=w2n buf ->w2n arr+128<=floor ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf -> (forall a,wanted a ->Yew owns lo bs arr buf a) ->Yhu scan tx hp0 outer sources ->Yaj bs tx ->w2n(YE bs)+52<=w2n bo ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->YbF scan msg ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->evaluate(Ybf,scan)=(Some(panSem.Return rv),last) ->lower<=clock last ->FLOOKUP(globals scan)(strlit "ws")=Some(ValWord ws) ->Yj final=Yj last -> (forall p k,watched p k ->X p k) -> (forall item,YhF scan ws bs pl cut X item ->Yiy9 scan bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item watched) ->Inv last.
Proof.
intros D start Sys Path U P cut wanted owns Tables Inv Key reserve X(Reg&Window&Sep&Read&Cover)Work Rows Rt Above Payload Link Carry Tx Stable DirFloor Before Floor Bo Arr Hi Align Words Directory Order BO Input Sponge PL Room Size Warm Time Run Cut Name Exit Inc Context.
pose proof(YiRK scan dir buf tx reserve Window)as Span.
assert(HeadFloor:YWv scan bs).
{ intros hp ix Pt Named Rd;pose proof(proj1(Span hp ix Pt Named Rd(Yo ix)88(or_introl(conj eq_refl eq_refl))));lia. }
pose proof(Yin7 scan bs tx msg fence first bo buf dir owns(Yc9 sources)Rt Span Before Hi Above)as Peers.
pose proof(Yhbz scan bs tx msg fence first owns sources Rt)as St.
assert(Hdr:YbF scan msg ->YlA scan msg).
{ destruct Rt as(h&os&fs&ws0&_&_&_&_&Bound&FM&_).
exact(Yh4g scan msg dir tx Span ltac:(lia)). }
assert(PayloadW:YNC cut scan scan bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched).
{ split;[|split;[exact Inc|intros p len a J C;reflexivity]].
destruct Payload as(L&w&item&W&Data&Band&High).
rewrite Name in W;injection W as<-.
split;[exact L|exists ws,item;exact(conj Name(conj Data(conj Band(conj High(Context item Data)))))]. }
assert(Initial:Inv scan).
{ split;[split;[exists X|exact Stable]|].
- exact(conj(conj Reg(conj Cover(conj Sep HeadFloor)))(conj Work(conj Rows(conj Peers(conj(conj St(YJg scan scan bs tx eq_refl))(conj Hdr(conj PayloadW(conj Link(conj Carry Tx))))))))).
- exact(conj(YDd scan scan tx wanted eq_refl)(YQ7 scan tx)). }
pose proof Order as(BsKey&_).
assert(Min:sourceBase<=w2n bs)by(unfold sourceBase;change(w2n YG)with 2701132496 in Sponge;lia).
assert(End:w2n cut+176=w2n arr+128)by(apply Y7M;lia).
pose proof(YiyN cut input ctxt s0 k sys scan last scan bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources wlo watched D Sys Path U P Key Initial ltac:(lia)Floor Min ltac:(lia)ltac:(lia)ltac:(lia)ltac:(pose proof(w2n_lt arr);lia)ltac:(lia)Hi Align Words Directory ltac:(lia)BO Bo Arr BsKey Input Sponge PL ltac:(lia)ltac:(lia)Room Size Order ltac:(lia)Warm Time Run Cut)as Done.
exact Done.
Qed.
End QXM.
Module QVQ.
Import QJ9 QtP QlC QB0 QDw QcP QCj Qzj Qau.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.
Import Qhr Qag Qaf QY QH0 QBZ.
Import QUQ QWk QVd QfO.
Import QDx QmO QdO QeX QxT QsY QEc QtP QDw QcP.
Import Qb9 Qc1 QbR QpH Qd3 QQj Qu9 QCc QuJ Qcv QbU QWc QPv QqU QKQ QmH QBj QcD Qn9 QlO QeB QtM QVm QUK QBs QqH Qlq QFn QAW Qb5 Qzj QdB QV2 Qyq QBD Qa9 QEj QcC QJ9 Qla QKs QTs QB0 QlC QCj QaD QF5 Qev Qas QB8 QeN QT Qb3 Qan QH9 Qgo Qht QzC QCP Qya Qba QnJ Qai QJ Qab QGa QBY QaR QN Qau QG Qaz QvS Qtz Qr3 QuN QfA QdZ QGf QcF Qat QaT QU Qae QWD Qbh QeK QVf QVq QXM Q3C QSq Qd4.
Open Scope N_scope.
  Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma apart_inside(q:word 64)n b len p k:YU b len q n ->w2n q<=w2n p ->w2n p+k<=w2n q+n ->YU b len p k.
Proof. unfold YU;lia. Qed.
  Theorem YiyQ {F}(b0 s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first q m(R:word 64->N->Prop)p k:Yjo b0 s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first q m R ->R p k ->w2n q<=w2n p ->w2n p+k<=w2n q+m ->Ydp s dir(Yij p k).
Proof.
intros((_&hp&parts&records&zones&old&fresh&ix&H&Cat&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& (Cover&Rec&Zone)) &_) &_&_&Kai)In Lo Hi.
exists hp,parts,records,zones;split;[exact Cat|split;[|split]].
- intros b len J;apply(apart_inside q m b len p k);[|exact Lo|exact Hi].
destruct J as[J|[(Rr& ->)|(ad&kind&Rr&Slot& ->)]].
+destruct J as(ks&ns&ord&pos&cap&_&_&_&_&Sep&Seg).
refine(Yiy0 parts q m b len Cover _).
intros c l I;destruct(Sep c l I)as(A&B&C&D).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];assumption.
+exact(Rec b Rr).
+destruct(catalog_lists _ _ _ _ _(proj2(proj2(proj2(proj2(proj2 Cat)))))ad Rr kind)as(l&d&j&c&A&_&_&_&_&_&_&_& (u&sz&I&Lu&Hu) &_).
rewrite A in Slot;injection Slot as ->.
pose proof(Zone ad kind u sz Rr I);unfold YU in*;lia.
- intros item N Rr b len Seg.
pose proof(Kai hp item H Rr N p k b len(or_introl In)Seg)as G;unfold Yij,YU in*;tauto.
- intros ad Rr kind.
refine(YEL s _ _ _ _ _ _(catalog_lists _ _ _ _ _(proj2(proj2(proj2(proj2(proj2 Cat)))))ad Rr kind)).
intros b len I;exact(apart_inside q m b len p k(Zone ad kind b len Rr I)Lo Hi).
Qed.
Theorem YiyR(b:S)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first item(Q:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in registered_scan_tables b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->Y7 b bs tx msg fence first(fun c l=>owns c l \/Q c l) ->Ydp b dir(Ymo Q) -> (forall h r,Yn b h ->FLOOKUP(globals b)(Yag true)=Some(ValWord(Yo r)) ->YaB b h r ->Yau Q r) ->Yau Q item -> (forall p k,Q p k ->w2n buf+64<=w2n p/\(w2n p+k<=w2n tx \/(w2n packet+96<=w2n p/\w2n msg+176<=w2n p))) ->Yiy9 b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item Q.
Proof.
intros owns(T&hp&parts&records&zones&old&fresh&ix&H&D&B&Tr&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Pkt&Heat) &IX)RT(top&ps&rs&zs&Alt&Read&Idx&Lists)Window Item Range.
assert(top=hp)by(pose proof(proj1 Alt)as P;unfold Yn in H,P;rewrite H in P;now injection P).
subst top.
pose proof RT as(h&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
assert(h=hp)by(unfold Yn in H,Ptr;rewrite H in Ptr;now injection Ptr).
subst h.
split.
2:{ split;[|exact(conj Item Range)].
intros flag h r P N R p k c l J Seg;destruct flag.
- exact(Window h r P N R p k c l J Seg).
- assert(h=hp)by(unfold Yn in H,P;rewrite H in P;now injection P);subst h.
pose proof(Idx r N R c l Seg p k J)as Gap;unfold Yij,YU in*;tauto. }
pose proof(YNb _ _ _ _ _ _ D)as Mini.
set(X:=Q);set(area:=Ymo Q);set(need:=Yud b hp dir).
assert(Pieces:forall c l,YeW b hp dir parts need zones c l ->forall p k,Q p k ->YU p k c l).
{ intros c l J p k I;pose proof(Read c l(YHR _ _ _ _ _ _ _ _ _ _ Alt J)p k I)as Gap;unfold Yij,YU in*;tauto. }
assert(Lim:YhZo b need area)by(intros ad R;exact(Lists ad(R _ _ _ Alt))).
assert(New:YcW b hp dir(YS0 parts X)need(YI5 zones(fun _ _=>area))).
{ apply YixR;[exact(YhcA b hp dir parts need zones area Mini Lim)| |].
- intros c l J;exact(Fits c l(or_intror J)).
- intros c l Piece d j J;exact(Pieces c l(or_introl Piece)d j J). }
assert(Ret:forall c l,YcP parts records zones c l ->YcP(YS0 parts X)need(YI5 zones(fun _ _=>area))c l).
{ intros c l(C&A&Z);apply YixU;split;[exact C|split];intros ad;[intros R;apply A|intros j u v R;apply Z];exact(R _ _ _ D). }
assert(Protected:forall p k,Q p k ->YcP(YS0 parts X)need(YI5 zones(fun _ _=>area))p k).
{ intros p k J;pose proof(Fits p k(or_intror J))as Fit;split;[exists p,k;split;[right;exact J|split;lia]|split].
- intros ad R;pose proof(Pieces ad 40(or_intror(or_introl(conj R eq_refl)))p k J);unfold YU in*;lia.
- intros ad j q len R(_& (u&w&Ar&Lu&Hu));specialize(Ar p k J);unfold area,Yij,YU in*;lia. }
split;[exact(YeA b bs tx msg fence first _ _ RT(fun _ _ A=>or_intror A))|exists hp,(YS0 parts X),need,(YI5 zones(fun _ _=>area)),old,fresh,ix].
do 18(split;[shelve|]). Unshelve. all:try assumption.
- intros r I c l Pq;exact(Ret c l(Sep r I c l Pq)).
- intros c l Pq;exact(Ret c l(Safe c l Pq)).
- destruct Floor as(L&A&Z);split;[exact L|split].
+intros ad I;exact(A ad(I _ _ _ D)).
+intros ad j c l I((q&n0&Pq&Lo&Hi) &_).
exact(N.le_trans _ _ _(Z ad j q n0(I _ _ _ D)Pq)Lo).
- destruct Regions as(C&A&E&F&I).
exact(conj(Ret _ _ C)(conj(Ret _ _ A)(conj(Ret _ _ E)(conj(Ret _ _ F)(Ret _ _ I))))).
- split;[split;[exact(Ret _ _ Pkt)|]|exact Protected].
destruct Heat as(M&warm&W&Each).
split;[exact(Ret _ _ M)|exists warm;split;[exact W|]].
intros r I;destruct(Each r I)as(Rd&Rgap);split;[exact Rd|].
intros c l Pq;exact(Ret c l(Rgap c l Pq)).
Qed.
  Definition YBR(pl bo:word 64)(lo:N)(a:word 64):=Yf6 pl bo a \/ (w2n a+24<=w2n pl+64/\lo<=w2n a).
Lemma YiyS bs pl rows n bo arr tx log buf fence first packet(stop:word 64)lo:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in 88<=lo ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n buf -> (forall a,Yf6 pl bo a ->Yew owns lo bs arr buf a) ->forall a,YBR pl bo lo a ->Yew owns lo bs arr buf a.
Proof.
intros owns Lo PL Buf Early a[E|(Top&Low)];[exact(Early a E)|].
split;[exact Low|split;[lia|split;[left;lia|split;[left;lia|]]]].
exists(n2w 88:word 64),(w2n bs+80-88);split;[left;left;left;do 5 right;split;reflexivity|].
unfold YD;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
  Definition YiyT(bentry scan u:S)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 sources(wlo:N)(watched:word 64->N->Prop):=let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in((exists X,Yj9 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ Yc3 u bs tx buf arr msg owns X/\ Yhf u hp0 sources X/\ Yll u bs bo buf(Yc9 sources) /\ (Yp5 scan u bs tx sources/\ mark_step scan u bs tx) /\ (YbF scan msg ->YlA u msg) /\ YNC(Ydx arr)scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\ (YcB bentry bs ->YcB u bs) /\ (YnK bentry bs bo arr tx buf wlo u/\ (forall a,YD tx 72 a ->memory u a=memory bentry a))) /\ YbA u msg) /\ Ymf scan u tx(YBR pl bo wlo) /\ YjN scan u tx.
  Definition YiyU(b final:S)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo(Q:word 64->N->Prop):=exists mid last rv hp0 outer sources,reached Ybb b Ybf mid/\ FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) /\ Yhu mid tx hp0 outer sources/\ (forall r,List.In r sources ->w2n tx+72<=w2n(Yo r)) /\ (forall r q,List.In r sources ->List.In q sources ->Yo r<>Yo q ->Yau(YV r)q) /\ (forall r,List.In r sources ->Yaw r=32 ->w2n packet+96<=w2n(Yo r)) /\ evaluate(Ybf,mid)=(Some(panSem.Return rv),last) /\Yj final=Yj last/\clock final=clock last/\ Ycf Q b mid/\account_snapshot b mid bs tx/\YbF mid msg/\ YiyT b mid last bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 sources lo(fun p k=>Q p k \/Yc9 sources p k).
Theorem YiyV input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin(seed:word 64->N->Prop) (Q:word 64->N->Prop):let retained:=fun p k=>seed p k \/Q p k in let reserve:=fun p k=>YdL(Ydx arr)item p k \/Q p k in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YoQ reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,retained p k ->X p k) /\Reg u X/\Yc3 u bs tx buf arr msg owns X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->reached YaY en Ybb b ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)Ybm=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock final ->Yjp b bs tx buf arr ->Ye3 b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->Ya1 start ws ->YbF b msg ->Yj b=Yj en ->Yj1 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall w q,Yay en w q ->Ylg bs arr tx packet q/\YhB bs buf q) ->YkY en dir ->Yay en ws item ->Ylu tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->YnV en dir tx ->96<=w2n stop-w2n packet ->Ym6 tailfin en tx packet ->YBc item seed(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->evaluate(Ybb,b)=(None,final) ->let High:=YdL(Ydx arr)item in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaY en ->FLOOKUP(globals sys)Ybm=Some(ValWord buf) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Ybe start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir -> (forall a,Yf6 pl bo a ->Yew owns lo bs arr buf a) -> (forall c len,Q c len ->w2n buf+64<=w2n c/\exists q,target_clear sys bs tx arr q/\YV q c len) -> (forall w prev,Yay sys w prev ->Yo7 tx prev item) -> (forall c len,Q c len ->Yjo b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)) ->YiyU b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo Q.
Proof.
intros retained reserve owns Reg Tables D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket Run High.
intros RootSys ToEn Key Time Input Sponge DirFloor Words Each Move Seed.
assert(HighSeed:forall p k,High p k ->retained p k).
{ destruct Iterator as(_&_&chosen&_&_&_&_&Parts&_).
intros p k H;left;exact(proj2(Parts p k)(or_introl H)). }
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Build)))as CodeB.
destruct(YeAw b final CodeB Run)as(first_head&mid&_&_&_&Site&_).
destruct(history_account_scan_over input ctxt s0 fuel out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin retained reserve seed(fun _ _ J=>or_introl J) (fun _ _ J=>or_introl J)D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket Run Site)as(Transport&StableB&_&SepMid&_&Link&Carry&Tx& (last&rv&Eval&Exit&Clock) &KeepBlock&_&_&_&X&Ext&RegX&WorkX&h0&outer&sources&hp&old&fresh&warm&Ptr&Dir&Rows&Peer&Floor&Pair&Look&Sep&Directory&Use&MidData&_&_&Payload).
destruct Use as(Above&Use);pose proof(proj1 Use)as SrcUse;destruct Use as((_&Rt&_) &WarmMid&_&RowX).
assert(InFence:forall p k,Yc9 sources p k ->w2n fence<=w2n p).
{ pose proof Rt as(_&_&_&_&_&_&_&_&_&FM&_).
intros p k(r&J&W&Part);pose proof(Ymk tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);lia. }
assert(Name:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws)).
{ pose proof LiveEntry as(_&_&_&_&_&Bind&_).
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Root Sys))as C.
rewrite(proj2(Yaf _ _(proj1 ws_pointer_after_init)Ybb b _ _(YN _ _ C _ _ Build)eq_refl Site)).
change(FLOOKUP(globals(Yj b))(strlit "ws")=Some(ValWord ws));rewrite Frame;exact Bind. }
assert(PlLow:88<=w2n pl)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof(YdV mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 RegX))as Tabs.
assert(CarryQ:forall c len,Q c len ->Yjo b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)).
{ intros c len J;exact(Transport c len(proj1(Each c len J)) (Seed c len J)). }
set(Src:=Yc9 sources)in*.
set(Both:=fun p k=>Q p k \/Src p k).
assert(SrcSpan:forall p k,Src p k ->w2n packet+96<=w2n p/\w2n p+k<=w2n h0).
{ intros p k(r&J&W&Part);destruct(Rows r J W)as((Base0&Key0&Wide0&Cont) &_).
pose proof(Ymk tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);split;[lia|].
exact(proj2(proj2(YcE tailfin h0(Yo r) (Yaw r) (table_stride r)_ Cont Base0 Wide0 p k Part))). }
assert(RtBoth:Y7 mid bs tx msg fence first(fun p k=>owns p k \/Both p k)).
{ refine(YHp mid bs tx msg fence first owns Q Src _ _).
- exact(Yiy2 mid bs tx msg fence first owns Q(proj1 Tabs)(fun p k J=>proj1(proj2(CarryQ p k J)))).
- exact(YeA mid bs tx msg fence first _ _ Rt(fun _ _ J=>or_intror J)). }
assert(ReadsBoth:Ydp mid dir(Ymo Both)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
apply(Ys9 mid hp1 dir parts records zones Both Cat);intros p k[J|J].
- exact(Yiy1 b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(CarryQ p k J)).
- destruct(SrcSpan p k J)as(Lo1&Hi1).
exact(YiyQ b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Src p k SrcUse J(InFence p k J)ltac:(lia)). }
exists mid,last,rv,h0,outer,sources.
refine(conj Site(conj Name(conj Directory(conj Floor(conj Pair(conj Above(conj Eval(conj Exit(conj Clock(conj _(conj StableB(conj WarmMid _)))))))))))).
{ intros p k a J Cell;exact(proj1(proj2(proj2(CarryQ p k J)))p k a(conj eq_refl eq_refl)Cell). }
assert(NibOrigin:FLOOKUP(globals(YcC start))YaF=Some(ValWord nib)).
{ refine(eq_trans(eq_sym(YiY input ctxt s0 fuel out b _ D Root(reached_trans _ _ _ _ _ _ Sys Build)))_);exact Nib. }
assert(Down:forall a,scan_words start pl bo a ->YBR pl bo lo a).
{ intros a[E|(Top&Sp&Ni)];[now left|right;split;[exact Top|specialize(Ni nib NibOrigin);unfold lo;lia]]. }
assert(Up:forall a,YBR pl bo lo a ->scan_words start pl bo a).
{ intros a[E|(Top&Low0)];[now left|right;unfold lo in Low0;split;[exact Top|split;[lia|]]].
intros other Fetch;rewrite NibOrigin in Fetch;injection Fetch as<-;lia. }
assert(WordsAll:forall a,scan_words start pl bo a ->Yew owns lo bs arr buf a).
{ intros a J;refine(YiyS bs pl rows n bo arr tx log buf fence first packet stop lo _ PL _ Words a(Down a J)); [unfold lo;change(w2n YG)with 2701132496;lia|lia]. }
unshelve epose proof(YiyP input ctxt s0 fuel sys mid last final ws b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower h0 outer sources lo Both D RootSys(reached_trans _ _ _ _ _ _ ToEn(reached_trans _ _ _ _ _ _ Build Site))U P Key reserve X RegX WorkX RowX Rt InFence(Payload PlLow HighSeed)Link Carry Tx SepMid DirFloor Before ArrFloor BoArr88 ArrBuf Hi Align WordsAll Directory Ord BO Input Sponge PL FitPacket ltac:(lia)WarmMid Time Eval ltac:(lia)Name Exit _ _)as Loop.
{ intros p k[J|(r&Ir&Wd&Part)];[exact(Ext p k(or_intror J))|exact(proj2(RowX r Ir Wd)p k Part)]. }
{ intros actual Now.
assert(actual=item).
{ pose proof MidData as(_&_& (_&Slot) &_&_& (top&Rd) &_).
pose proof Now as(_&_& (_&Slot') &_&_& (top' &Rd') &_).
apply(Yba mid top' top actual item(YaQ mid top' actual Rd') (YaQ mid top item Rd));rewrite Slot in Slot';now injection Slot'. }
subst actual.
pose proof(proj1 Tabs)as(_&_&_&_&_&_&_&_&TxF&FenceM&_).
refine(YiyR mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first item Both Tabs RtBoth ReadsBoth _ _ _).
- intros h ix Pt Nm Good p k c l J Z.
destruct(proj1(proj2 RegX)h ix Pt Nm Good c l Z)as(Low0&Hi0&Buf0&Gap).
destruct J as[J|J].
+pose proof(Gap p k(or_intror J))as G;unfold YU in*;tauto.
+pose proof(InFence p k J);right;lia.
- intros p k z l[J|J]Z;[|exact(Peer ws item LiveEntry p k z l J Z)].
destruct(Each p k J)as(Low1&q& (Span&_& (w&prev&Live&Gap) &_) &Seg).
destruct(Span p k Seg)as(Base1&Width1&End1).
refine(Move w prev Live p k ltac:(lia)ltac:(lia)End1 _ z l Z).
intros x m X0;destruct(Gap x m p k X0 Seg);[now right|now left].
- intros p k[J|J].
+destruct(Each p k J)as(Low1&q& (Span&_) &Seg);destruct(Span p k Seg)as(_&_&End1);auto.
+pose proof(proj1(SrcSpan p k J));split;[lia|right;split;lia]. }
destruct Loop as(Scan& (Desc&Kept) &Snap).
exact(conj Scan(conj(conj Desc(fun a J=>Kept a(Up a J)))Snap)).
Qed.
Theorem YiyW input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX(Q:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->reached YaY en Ybb b ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->FLOOKUP(globals b)Ybm=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock final ->Yjp b bs tx buf arr ->Ye3 b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->Ya1 start ws ->YbF b msg ->Yj b=Yj en ->Yj1 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall w q,Yay en w q ->Ylg bs arr tx packet q/\YhB bs buf q) ->YkY en dir ->Yay en ws item ->Ylu tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->YnV en dir tx ->96<=w2n stop-w2n packet ->Ym6 tailfin en tx packet ->YpN(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->Yay sys v prev -> (forall w0 i w q,Yay sys w0 i ->Yay en w q ->Yo7 tx i q) ->YzB b ->YrP sys b ->(forall h,Yn sys h ->w2n h<=w2n tx) -> (forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->w2n dir<=w2n(Yo ix) /\Yau(YV ix)prev) ->Yb7 b tx ->named_storage_index_covered b initialX ->Yc3 b bs tx buf arr msg owns initialX ->Yd2 b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=> (exists origin registry regions,Yd6 initialX origin b hp registry regions packet/\YgV b hp dir registry regions initialX/\ YlM registry regions records zones/\ (forall c k,regions c k ->(c=packet/\ k=96) \/ (Ymv tx prev c k/\(forall p0 k0,Q p0 k0 ->YU p0 k0 c k))) /\ forall ad r,registry ad r -> (forall c k,YV r c k ->Ymv tx prev c k/\(forall p0 k0,Q p0 k0 ->YU p0 k0 c k)) /\Ymv tx prev ad 24/\(forall p0 k0,Q p0 k0 ->YU p0 k0 ad 24)) /\ exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yo ix)) /\ Yaw ix=60/\Yry b hp parts records zones ix) ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->evaluate(Ybb,b)=(None,final) ->let High:=YdL(Ydx arr)item in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaY en ->FLOOKUP(globals sys)Ybm=Some(ValWord buf) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Ybe start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir -> (forall a,Yf6 pl bo a ->Yew owns lo bs arr buf a) -> (forall c len,Q c len ->w2n buf+64<=w2n c/\exists q,target_clear sys bs tx arr q/\YV q c len) ->Ydp b dir(Ymo Q) -> (forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->forall c k,YV ix c k ->(forall p0 k0,Q p0 k0 ->YU p0 k0 c k)) -> (forall c len,Q c len ->Yjo b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)) ->YiyU b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo Q.
Proof.
intros owns D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator OldCache Move Pair Origin Limit Old Name Index Workspace Input PLName FitPacket Run High.
intros RootSys ToEn Key Time InputOrder Sponge DirFloor Words Each Limit0 End0 Carry.
destruct(YIs item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
assert(Span0:forall p k,Q p k ->88<=w2n p/\24<=k/\w2n p+k<=w2n tx).
{ intros p k J;destruct(Each p k J)as(_&q& (Span&_) &Seg);destruct(Span p k Seg)as(A&B&C);split;[lia|auto]. }
refine(YiyV input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed Q D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg _ KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Seed PLName FitPacket Run RootSys ToEn Key Time InputOrder Sponge DirFloor Words Each(fun w r R0=>Move w r ws item R0 LiveEntry)Carry).
assert(TxPacket:w2n tx<=w2n packet).
{ pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&T&FM&_);lia. }
refine(YLB sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns initialX seed item ws Q Span0 Limit0 End0 Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)Order ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Name Index Workspace Input).
Qed.
End QVQ.
Module Qcn6.
Import Qb9 Qb9y Qau Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qdc QdC ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah Qfq Qbm Qcq QeZ QaT QG Qde.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw Qdn Qac QhI Qan Qag QbY Qb9 Qab Qaz Qat QfS Qfi Qa0 Qa9 Qau.
Import alignment.
Import QeO Qdq Qc1 Qc7.
Import alignment.
Import Qfu QasN QasM QasR Q6S QasS QasT Qael Qef Qkl QQ Qs2 QdC QeQ QG Qab QbX QaQ Qn1 QgV QAl.
Local Abbreviation body:=Ycy.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QasV QkH Qjp.
Local Example suffix_keeps_nibble:keeps_key YaF YsS body=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YiyX input ctxt s0 k sys s t rv nib cap a lower regions:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yaq)sys ->reached(Yaq)sys body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yn s cap ->w2n cap<=w2n Yy ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n YG<=w2n a ->w2n nib+64<=w2n a -> (exists b n,regions b n/\YD b n a/\88<=w2n b/\24<=n/\w2n b+n<=w2n cap) ->YFT s regions ->evaluate(body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->memory t a=memory s a.
Proof.
intros D start Sys At U P H Hi Nib Floor Low(b&n&Region&Cell&BL&Size&Top)Sites Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base;pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(YN _ _(proj1 M)_ _ Root)as C;pose proof Cell as[Lo End].
refine(YdJJ body s(Yjx a(memory s a))Ye5V 14 body C _ ltac:(vm_compute;reflexivity)s t rv(reached_root _ _)Run eq_refl).
intros f args p ls rt Q Look en z val Here Done Earlier;change(memory z a=memory s a);change(memory en a=memory s a)in Earlier;rewrite<-Earlier.
pose proof(reached_trans _ _ _ _ _ _ Root Here)as All.
pose proof(Yxt _ _ _ _ Here)as Time;rewrite Run in Time;change(clock t<=clock en)in Time.
unfold Ye5V in Q;apply existsb_exists in Q;destruct Q as(fn&In&Same);apply bool_decide_spec in Same;subst fn.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- lookup_merge_table_body Look(Yh guestFn_htab_set).
destruct(Ye5U s en C Here)as(cache&tab&key&value&Origin&Read&T&K&V).
destruct(Sites cache en tab Origin Read Here T)as(hp&row&Ptr& <- &Ready&Sep).
destruct(Yqf YbkB body s en setter(w2n cap)setter_floor_checked C storage_suffix_tracks_floor(ex_intro _ cap(conj H(conj(N.le_refl _)Hi)))Here eq_refl)as(h&Bound&Grow&Limit).
rewrite Ptr in Bound;injection Bound as<-.
exact(Ylk en z hp row key value val Ready Ptr Limit(path_mapped _ _ _ _ M All)T K V Done b n a BL Size ltac:(lia) (proj1(YfV _ _)Sep b n Region)Cell).
- lookup_merge_table_body Look(Yh guestFn_decode_account_from_leaf).
exact(Ye5D start s en z cap a lower val M Base Root U P(YXh _ _ _ k D)H Hi ltac:(lia)Here Done ltac:(lia)).
- lookup_merge_table_body Look(Yh guestFn_trie_lookup).
assert(K:FLOOKUP(globals en)YaF=Some(ValWord nib)).
{ rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)body s _ en C suffix_keeps_nibble Here));exact Nib. }
exact(Ye5C en z nib a val(YN _ _ C _ _ Here)K Low Done).
- lookup_merge_table_body Look(Yh guestFn_keccak256).
exact(Ye5M start s en z cap a val M Base Root H Hi ltac:(lia)ltac:(lia)Here Done).
- lookup_merge_table_body Look(Yh guestFn_decode_witness_to_mpt).
exact(Ye5A start s en z cap a lower val M Base Root U P H Hi ltac:(lia)ltac:(lia)Here Done ltac:(lia)).
- lookup_merge_table_body Look(Yh guestFn_rlp_validate_items).
exact(Ye5B start en z a lower val M Base All U P ltac:(lia)ltac:(lia)Done).
Qed.
End Qcn6.
Module Qcn7.
Import Qcn6 Qb9 Qbpa.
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
Import QaD QbpZ Qb5 QzS Qas Qci QT Qag Qaw Qb3 Qan Qah QhB QQ Qc1 Qac Qai Q6S Qaq QJ Qab Qcw QY Qau Qat QG QarI QasV Qae Qad.
Open Scope N_scope.
Local Abbreviation YhH:=(YhT true).
Import panLang.
Local Definition witness_member f:=existsb(fun k=>bool_decide(f=k))Ydzt.
Local Example storage_witness_frame_keys:forallb(fun k=>forallb(Qag.entry_ok k witness_member)(functions guestAst) &&keeps_key k witness_member Ycy) [strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YiyY input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp nib lower ret X(wanted:word 64->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yaq)sys ->reached(Yaq)sys Ycy s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yn s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->Yh1m s hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X -> (forall b n,Yh1o s hp X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp/\w2n YG<=w2n b/\w2n nib+64<=w2n b) ->YFT s(Yh1o s hp X) ->evaluate(Ycy,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->forall y top,Yj y=Yj t ->Yn y top ->Yh1m y top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X.
Proof.
intros owns Decl start Sys At U Pair H Al Low Limit Nib Ready Bounds Cache Run Time y endp Exit Heap.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(YQ guestAst _ s0 Decl)).
pose proof(Yaa _ _ _ Decl)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(Yie Ycy s t(w2n hp)ret(proj1 Ms)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top&P&Span).
assert(Range:YgZ s)by(exists hp;split;[exact H|exact(conj Low(conj Limit Al))]).
destruct(YxZ QG.entry_call start 0(proj1 M)Base(Yxd start M Base)(Ycy,s)Root eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Al').
unfold Yn in P;rewrite P in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yao _ _ Closed(Ycy,s)(proj1 Ms)AtKey _ _ Run). }
assert(Words:forall b n a,Yh1o s hp X b n ->YD b n a ->memory t a=memory s a).
{ intros b len a Part W;destruct(Bounds b len Part)as(B&Size&End&Sponge&Nibbles);pose proof W as(L&E).
apply(YiyX input ctxt s0 k sys s t ret nib hp a lower(Yh1o s hp X)Decl Sys At U Pair H Limit Nib ltac:(lia)ltac:(lia));[exists b,len;auto|exact Cache|exact Run|exact Time]. }
assert(top=endp).
{ change(Yn(Yj y)endp)in Heap;rewrite Exit in Heap;change(Yn t endp)in Heap.
unfold Yn in Heap;rewrite P in Heap;now injection Heap. }
subst endp.
refine(Yh1n s y hp top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X Ms H Heap Al' Span Ready _ _ _ _ _).
- intros name In;rewrite(f_equal(fun z=>FLOOKUP(globals z)name)Exit:FLOOKUP(globals y)name=FLOOKUP(globals t)name);exact(Names name In).
- exact(eq_trans(f_equal(@memaddrs 64 _)Exit)D).
- exact(eq_trans(f_equal(@be 64 _)Exit)Byte).
- intros b n' a J C;exact(eq_trans(f_equal(fun z=>memory z a)Exit)(Words b n' a(or_introl J)C)).
- intros st N R b n' a J C;exact(eq_trans(f_equal(fun z=>memory z a)Exit)(Words b n' a(or_intror(ex_intro _ st(conj N(conj R J))))C)).
Qed.
End Qcn7.
Module Qcn8.
Import Qb9 QSq Qb48.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf QG QY Qav Qae Qad Qdc.
Import panSem.
Import Qad QN QT QJ.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe Qa7 QgM QaM Qwt QG.
Import Qlc.
Import QN QJ Qaf ProtectedGlobal.
Import Qag Qav QY Qae Qad.
Import alignment.
Import QiB QaQ.
Import list.
Import extra.
Import QT QN QJ Qaf QiB Qav Qc1 QG QY Qbe QaQ Qad Qai QgV QZJ QaH Qae.
Import SourceSemantics.
Import QY.
Import QgV QN QT QJ QG QaT Qae Qad Qab QiP QhA QaX QZJ Qdx Qaf QaCs QiB QbX Qdc QaH Qc1 Qai Qag.
Import Base.
Import QQF QbR Qcr Qo3 Qc1 Qcw Qai Qag Qav QG QJ Qaf QN QT QY Qae Qad QaXB QGZ.
Import panLang.
Local Abbreviation root_read:=(Yh guestFn_ws_storage_root_of).
Local Transparent evaluate Yi guestAst.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Transparent evaluate Yi guestAst.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yi.
Local Opaque Yi.
Open Scope N_scope.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Transparent evaluate Yi guestAst.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yi.
Local Opaque Yi.
Open Scope N_scope.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Transparent evaluate Yi guestAst.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Transparent evaluate Yi guestAst.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yi.
Local Opaque Yi.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Transparent evaluate Yi guestAst.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Example witness_decode_keeps_cache_pointer_sr:keeps_key(strlit "ws")YmX root_read=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YiyZ input ctxt s0 k sys en last lower hp base ws item ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yaq)sys ->reached(Yaq)sys root_read en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yn en base ->w2n hp<=w2n base<=w2n Yy ->Ya1 start ws ->YbY en hp ws item ->evaluate(root_read,en)=(Some(panSem.Return ret),last) ->lower<=clock last ->exists stop,Yn last stop/\ w2n base<=w2n stop<=w2n Yy/\ YbY last stop ws item/\ (forall lo hi,YHj en ws hp lo hi ->YHj last ws hp lo hi) /\ YZH start en last hp.
Proof.
intros D start Sys Visit Prior Saved H(Fit&Max)Workspace Cache Run Time.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
pose proof(YN _ _ C _ _ At)as Ce.
pose proof Workspace as(Sponge&_&_& (nib&Startup&Room)).
assert(Ptr:FLOOKUP(globals en)YaF=Some(ValWord nib)).
{ rewrite(YiY input ctxt s0 k sys en root_read D Sys Visit);exact Startup. }
destruct(Yie root_read en last(w2n base)ret Ce eq_refl eq_refl eq_refl(ex_intro _ base(conj H(conj(N.le_refl _)Max)))Run)as(stop&Stop&Bounds).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Yao _ _(proj1 decoder_keeps_ws) (root_read,en)Ce witness_decode_keeps_cache_pointer_sr _ _ Run)as WsKeep.
assert(Wide:YZH start en last hp).
{ split;[exact Dom|split;[exact Byte|]].
intros addr(Front&Below& (saved_nib&Binding&Old)).
rewrite Startup in Binding;injection Binding as<-.
apply(YFt en last addr ret Ce);[|exact Run].
exact(YFE input ctxt s0 k en last base nib addr lower ret D At H Max ltac:(lia)Ptr Old Front Prior Saved Run Time). }
assert(Keep:forall addr,w2n ws<=w2n addr ->w2n addr+8<=w2n hp ->memory last addr=memory en addr).
{ intros addr Above Below;apply(proj2(proj2 Wide)).
split;[lia|split;[exact Below|exists nib;split;[exact Startup|lia]]]. }
exists stop;split;[exact Stop|split;[exact Bounds|split]].
- exact(YA4 en last hp stop ws item Cache ltac:(lia)Dom Byte WsKeep Keep).
- split;[|exact Wide].
intros lo hi Forest;exact(YcoP en last ws hp lo hi Forest WsKeep Keep).
Qed.
End Qcn8.
Module Qcn9.
Import Qcn8 Qb9 QbNY.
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
Import Parameters SourceSemantics.
Import Parameters.
Import panSem.
Import alist.
Import panProps.
Import list.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import finite_map alist.
Import SourceSemantics Parameters.
Import QT QN QJ QG QQ QY Qav Qae Qad Qdc Qap Qbe Qa7 QgM.
Import ProtectedGlobal.
Import QaM Qwt Qbs Qah Qlc QiB QaQ QZJ Qai QgV QaH Qac QaT Qab QiP QhA QaX Qdx QaCs QbX QbR Qcr QgW QhI QbY Qb9 Qat QfS Qa9 QasV Q6S QarI Qef QeQ QiF Qnj Qha Qkb QaYI QM4 Qf0 QsX Qasc Qow QmZ Qr7 Qg2 Q53 QtU Qa0Z QZH Qa0x QaBh QgI QYL Qhl QdH QaP QpE Q8B Qaa1 QiZ QaYF Quj QPP QQh Q8G Qcs QaoR Qaya QbIZ QayW QavS QZ7 Qjy Q6R QfF Qqb QtK QeN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Lemma entries_return_clock {F} root(s:state 64 F)p u:reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply YF5;eassumption]]. Qed.
Local Lemma storage_get_binding:Ycy=DecCall(strlit "r")(Comb[One;One;One;One])(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")](panLang.Return(Var Local(strlit "r"))).
Proof. reflexivity. Qed.
Theorem Yiya input ctxt s0 k sys before cache h lower ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yaq)sys ->reached(Yaq)sys Ycy before ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->Yn before h ->w2n h<=w2n Yy ->YbY before h ws item ->lower<=clock(snd(evaluate(Ycy,before))) ->reached Ycy before Ywa cache ->exists h',Yn cache h' /\YbY cache h' ws item.
Proof.
intros D start Sys Pre U P Work H Hi WC Time Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Pre))as Mb.
pose proof(proj1 Mb)as Cb.
rewrite storage_get_binding in Path,Time.
destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(p&u&Edge&Tail)];[discriminate Bad|].
pose proof Edge as Edge0;inversion Edge;subst.
2:{ exfalso;destruct(Ya3 _ _ _ _ Tail)as[(Bad&_)|(q&e&No&_)];[discriminate Bad|inversion No]. }
match goal with Enter:QJ.entry_call before _ _ _ _ _|-_=>pose proof Enter as(vs&_&Lookup&_)end.
assert(Decl:FLOOKUP Yi(strlit "ws_get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YuV,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Cb,Decl in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof(reached_child _ _ _ _ _ _(reached_root _ _)Edge0)as R1.
lazymatch type of Tail with reached _ ?en _ _=>set(en1:=en)in*end.
assert(C1:code en1=Yi)by exact Cb.
unfold YuV in Tail,R1;cbn[Yh guestFn_ws_get_storage body]in Tail,R1.
  destruct(Ya3 _ _ _ _ Tail)as[(Bad&_)|(p1&u1&E1&T1)];[discriminate Bad|].
pose proof E1 as E1c;inversion E1;subst.
all:try solve[exfalso;refine(YfvN _ _ _ _ _ T1);first[exact C1|match goal with Enter:QJ.entry_call _ ?f _ _ _ _|-_=>let A:=fresh in assert(A:YfvM f=true)by(vm_compute;reflexivity);exact(YeI _ _(proj1 cache_free_checked)_ _ _ _ _ _ C1 Enter A)end]].
match goal with|Enter:QJ.entry_call en1 _ _ ?b _ _,Run:evaluate(?b,?x)=(Some(panSem.Return _),?y)|-_=>rename Enter into Enter1;rename Run into RootRun;set(e0:=x)in*;set(z0:=y)in*end.
pose proof Enter1 as(vs1&_&Look1&_).
assert(RootDecl:FLOOKUP Yi(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(Yh guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look1;rewrite C1,RootDecl in Look1;destruct(_&&_)%bool in Look1;[injection Look1 as Eb _ _|discriminate Look1].
rewrite<-Eb in RootRun;change(evaluate(Yh guestFn_ws_storage_root_of,e0)=(Some(panSem.Return val),z0))in RootRun.
assert(R2:reached(DecCall(strlit "r")(Comb[One;One;One;One])(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")](panLang.Return(Var Local(strlit "r"))))before(Yh guestFn_ws_storage_root_of)e0).
{ rewrite<-Eb in Enter1;refine(reached_trans _ _ _ _ _ _ R1(reached_child _ _ _ _ _ _(reached_root _ _)_));eapply bound_run;exact Enter1. }
assert(Clock:lower<=clock z0).
{ pose proof(entries_return_clock _ _ _ _ R2)as Cl;rewrite RootRun in Cl;cbn[snd]in Cl;lia. }
rewrite<-storage_get_binding in R2.
destruct(YiyZ input ctxt s0 k sys e0 z0 lower h h ws item _ D Sys(reached_trans _ _ _ _ _ _ Pre R2)U P H(conj(N.le_refl _)Hi)Work(Yyt before e0 h ws item eq_refl WC)RootRun Clock)as(stop&Hz&Bz&Wz&_).
lazymatch type of T1 with reached _ ?x _ _=>set(u1:=x)in*end.
assert(Me0:mapped e0)by exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Pre R2))).
assert(Cu1:code u1=Yi)by exact(proj1(YI _ _ _ _ RootRun Me0)).
  destruct(Ya3 _ _ _ _ T1)as[(Bad&_)|(p2&v2&E2&T2)];[discriminate Bad|].
inversion E2;subst.
all:try solve[exfalso;refine(YfvN _ _ _ _ _ T2);first[exact Cu1|match goal with Enter:QJ.entry_call _ ?f _ _ _ _|-_=>let A:=fresh in assert(A:YfvM f=true)by(vm_compute;reflexivity);exact(YeI _ _(proj1 cache_free_checked)_ _ _ _ _ _ Cu1 Enter A)end]].
match goal with|Enter:QJ.entry_call u1 _ _ ?b _ _,Run:evaluate(?b,?x)=(Some(panSem.Return _),?y)|-_=>rename Enter into Enter2;rename Run into EqRun;set(e1:=x)in*;set(z2:=y)in*end.
pose proof Enter2 as(vs2&_&Look2&_).
assert(EqDecl:exists ps sh,FLOOKUP Yi(strlit "memeq")=Some(ps,(Yh guestFn_memeq,sh)))by(eexists;eexists;vm_compute;reflexivity).
destruct EqDecl as(ps&sh&EqD).
unfold lookup_code in Look2;rewrite Cu1,EqD in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as Eb2 _ _|discriminate Look2].
rewrite<-Eb2 in EqRun.
assert(EqFr:Yj z2=Yj e1)by exact(YVr e1 z2 _ Cu1 EqRun).
lazymatch type of T2 with reached _ ?x _ _=>set(u2:=x)in*end.
assert(Cu2:code u2=Yi).
{ change(code(Yj u2)=Yi);change(code(Yj z2)=Yi);rewrite EqFr;exact Cu1. }
  destruct(Ya3 _ _ _ _ T2)as[(Bad&_)|(p3&v3&E3&T3)];[discriminate Bad|].
inversion E3;subst.
all:try solve[exfalso;refine(YfvN _ _ _ _ _ T3);first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=Yi=>change(code z=Yi);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)]].
match goal with Skip:evaluate(If _ _ _,u2)=(None,?w)|-_=>pose proof(YfvO _ _ _ _ Skip)as Same;subst w end.
  destruct(Ya3 _ _ _ _ T3)as[(Bad&_)|(p4&v4&E4&T4)];[discriminate Bad|].
inversion E4;subst.
all:try solve[exfalso;refine(YfvN _ _ _ _ _ T4);first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=Yi=>change(code z=Yi);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)|match goal with Enter:QJ.entry_call _ ?f _ _ _ _|-_=>let A:=fresh in assert(A:YfvM f=true)by(vm_compute;reflexivity);exact(YeI _ _(proj1 cache_free_checked)_ _ _ _ _ _ Cu2 Enter A)end]].
match goal with Enter:QJ.entry_call u2 _ _ ?b _ _|-_=>rename Enter into Enter4 end.
pose proof Enter4 as(vs4&_&Look4&_).
unfold lookup_code in Look4;rewrite Cu2,cache_decl in Look4;destruct(_&&_)%bool in Look4;[injection Look4 as<- _ _|discriminate Look4].
assert(Fr:forall x,Yj x=Yj u2 ->Yj x=Yj z0).
{ intros x Ex;rewrite Ex;change(Yj z2=Yj z0);rewrite EqFr;reflexivity. }
destruct(Ya3 _ _ _ _ T4)as[(_& <-)|(p5&v5&E5&T5)].
- lazymatch goal with|-exists _,Yn ?c _/\_=>assert(F0:Yj c=Yj z0)by(apply Fr;reflexivity);exists stop;split;[change(Yn(Yj c)stop);rewrite F0;exact Hz|exact(Yyt z0 c stop ws item F0 Wz)]end.
- exfalso;unfold Ywa in E5;cbn[Yh guestFn_ws_storage_trie body]in E5.
inversion E5;subst;refine(YfvN _ _ _ _ _ T5);first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=Yi=>change(code z=Yi);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)].
Qed.
End Qcn9.
Module QcnA.
Import Qcn9 Qb9 QbOX.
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
Import Qan.
Open Scope N_scope.
Import alignment.
Import Qkv Qat QfS Qae QaT Qa9 QY QQ QT QJ QaQ QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QiN QQ Qac Qab QJ Qae Qad.
Open Scope N_scope.
Import Qa9 QzS QG.
Local Abbreviation YhH:=(YhT true).
Import ProtectedGlobal Qac Qb6u.
Import panLang.
Import QasV Q6S QG Qan Qaw Qah Qai QbOW QayZ QbR Qcr.
Theorem Yiyb input ctxt s0 k sys s hp ws item lower X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yaq)sys ->reached(Yaq)sys Ycy s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yn s hp ->w2n hp<=w2n Yy ->Ya1 start ws ->YbY s hp ws item ->Yau X item ->lower<=clock(snd(evaluate(Ycy,s))) ->YFT s X.
Proof.
intros D start Sys At U Pair H Limit Work Ready Apart Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
refine(YeMm start s X lower M(Yaa _ _ _ D)U Pair Root Cut(path_mapped _ _ _ _ M Root)_).
intros cache Path.
destruct(Yiya input ctxt s0 k sys s cache hp lower ws item D Sys At U Pair Work H Limit Ready Cut Path)as(h&P&C).
exists ws,(Yo item);split;[pose proof(proj1 Work);change(w2n YG)with 2701132496 in*;unfold sourceBase;lia|].
exists h,item;auto.
Qed.
End QcnA.
Module QcnB.
Import Qcn7 QcnA QbR QZ QqW Qb9 QSq Qcn5.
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
Import QdO QaD QbpZ Qbpa QqW Qzj Qbpj QcA7 QbpJ QbrC QbrE QbrF Qbpc Q3C QF5 Qbpb QbpY QcAE QbpW Qev Qas QB8 QeN QZ QT Qag QU Qbow Qb3 Qan Qah QbpE QbpG Qya Qboq QQ Qba Qac Qai Q6S QJ QaU QbR Qab QcF Qceu QcfE QcfA Qcev QY QN Qat QG Qo3 Qaz QvS Qaya Qayc QlC Qyq QayT Qr3 QfA Qae Qa9 QcC QdZ Qcr QcfG QcfD QcfF Qbph.
Open Scope N_scope.
Import alignment.
Import panLang.
Import Qbpi QcfH Q3C.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Local Opaque Yi guestAst evaluate.
Theorem Yiyc(cut:word 64)input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let root:=Yaq in reached QG.entry_call start root sys ->reached root sys index_body en ->Ya1 start ws ->lower<=clock(snd(evaluate(index_body,en))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->aligned 3 buf ->Yc3 en bs tx buf arr msg(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)X ->FLOOKUP(globals en)Ybm=Some(ValWord buf) -> (exists addr,Ya en(strlit "addr")addr/\Ynr en tx addr) ->Yjp en bs tx buf arr ->Yll en bs bo buf(Yc9 sources) ->Yj9 en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)X ->YlA en msg ->YhF en ws bs pl cut X item ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) -> (forall p len,YdL cut item p len ->YMy buf tx packet p len) ->Yaj bs tx ->w2n(YE bs)+64<=w2n arr+128 ->Y2p cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item ->Yh21 start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(scan_words start pl bo)X sources.
Proof.
intros D start root Sys At Work Time U Pair Nib Front PL B O A K ArrFloor Above Below Fit Room Align Workspace KB(addr&Key&ArgIx)Prot Peers LoopU Heads Data World Band Ord KeyBound Old.
split;[exact Heads|].
intros hp r H Ret.
assert(L:88<=w2n pl)by(change(w2n YG)with 2701132496 in Front;lia).
assert(Floor:w2n bs<=floor)by lia.
assert(End:w2n ws+40<=w2n bs).
{ pose proof Data as(_& (l0&h0&_&tab0&bound0&kinds0&live0&child0&Tab0&Fit0&_) & (_&Slot0) &_&Older0&_).
unfold Yl in Slot0;rewrite Tab0 in Slot0;injection Slot0 as ->;lia. }
destruct(YimV cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item Fit ltac:(lia)A K LoopU Prot(fun h q P N R=>proj2(Heads h q P N R))Data Band Old)as(st&Res).
pose proof(Yxv en ws bs pl cut X(YdL cut item)item Data(fun p l J _=>J))as Exact.
assert(PacketBounds:w2n tx<=w2n packet/\w2n packet+96<=w2n hp).
{ pose proof(proj1(proj1 LoopU))as(h&_&_&_&Ptr&_&_&_&TF&FM&_&_&_&_&_&_&_&_&_&Limits).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(proj2(proj2(Limits packet(w2n stop-w2n packet)(or_intror(conj eq_refl eq_refl)))));lia. }
assert(Cache:YbY en hp ws item).
{ refine(YWp en ws bs pl cut _ item hp Exact World ltac:(lia)_).
pose proof(proj1(proj2 Old))as(h&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Limits).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
intros p len J;exact(proj2(proj2(Limits p len J))). }
pose proof(Yimh cut en hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item r st Workspace Ord KeyBound L PL B O ArrFloor A K H Ret Data Old Band Res)as Safe.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Me.
pose proof Work as(_&_&_&nib&Nx&_).
pose proof(Nib nib Nx)as N0.
set(low:=N.max(w2n nib+64)(w2n YG)).
assert(LL:88<=low)by(unfold low;change(w2n YG)with 2701132496;lia).
assert(LP:low<=w2n pl)by(unfold low;lia).
assert(Wide:forall a,scan_words start pl bo a ->Yf6 pl bo a \/Yb07 pl low a 24).
{ intros a[I|(Hi&Sp&Lo)];[now left|right;unfold Yb07,low;specialize(Lo nib Nx);lia]. }
assert(LocAll:forall p k,YV item p k ->w2n pl+64<=w2n p).
{ pose proof Res as(_&_&_&Loc&_&_& (hp1&_&_&_&_&_&_&Bt&Tf&Fm&_) &_).
intros p k0 J;specialize(Loc p k0 J);lia. }
assert(Marked:forall u,reached index_body en Ycy u ->exists h,Yn u h/\YbY u h ws item/\ Y4n u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(fun Y=>Yau Y item)).
{ intros u Hit.
destruct(Yimb cut en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item Me Key KB ltac:(lia)K ArgIx Res Hit)as(Ru&Words).
pose proof Ru as(_&_&_&_&_&_& (h&_&_&_&Ptr&_) &_).
exists h;split;[exact Ptr|split].
- refine(proj2(Yh4b en u ws bs pl cut X item hp h L End H Ptr _ Data Cache Words)).
exact(proj2(Yaf _ _(proj1 decoder_keeps_ws)index_body en Ycy u(proj1 Me)ltac:(vm_compute;reflexivity)Hit)).
- destruct(Yimf cut u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K Floor Ptr Ru)as(Runtime&top&ps&rs&zs&os&fs&ix&P&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Start&R&Apart&Scratch&Safe0&Fl&Bound&Reg& (Heat&Protect) &Last).
split;[exact Runtime|exists top,ps,rs,zs,os,fs,ix];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
intros q Nq Q;exact(proj1(proj2(proj2(Protect q Nq Q)))). }
exists ws,item;split;[|split;[|split;[|split;[pose proof(proj1 Work)as Low;change(w2n YG)with 2701132496 in Low;unfold sourceBase;lia|exact(conj Cache(conj(conj End Safe)Work))]]]].
- intros u h Hit Tables Hu.
destruct(Marked u Hit)as(top&Ptr&Ready&Regions).
assert(top=h)by(unfold Yn in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
pose proof(proj1 Tables)as(top&_&_&_&P0&_&_&Bt0&Tf0&Fm0&Mf0&Fh0&_).
assert(top=h)by(unfold Yn in P0,Hu;rewrite Hu in P0;now injection P0);subst top;clear P0.
destruct(Yh24 u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ low(scan_words start pl bo)L PL B O A K Floor Hu Regions LL LP ltac:(lia)Wide(fun Y=>Yh23 pl low item Y LocAll))as(Y&Away&Bounds&Look&RC&Ix&Early).
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Site.
pose proof(YiY input ctxt s0 k sys u Ycy D Sys Site)as Eq.
unfold low in Bounds;exists nib,Y;split;[now rewrite Eq|split;[intros b len C;pose proof(Bounds b len C);lia|split;[|exact(conj Look(conj RC(conj Ix Early)))]]].
destruct(proj1 Tables)as(top&os&fs&ws0&Ptr&_&Limit&_).
assert(top=h)by(unfold Yn in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
exact(Yiyb input ctxt s0 k sys u h ws item lower Y D Sys Site U Pair Hu Limit Work Ready Away(N.le_trans _ _ _ Time(YaP _ _ _ _ Hit))).
- intros u h Hit Tables Hu.
destruct(Yimd cut en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item Me Key KB ltac:(lia)K ArgIx Res Hit)as[(Here&_)|(before&last&v&Seen& (Before&_) &Run&Exit)].
+destruct(YiyL cut u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item low PL ltac:(lia)ltac:(lia)Hu Here)as(TopLow&Widen).
destruct(Yh24 u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ low(scan_words start pl bo)L PL B O A K Floor Hu(scan_region_weaken u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _(fun Y=>Yz7 u h buf Y/\Yau Y item/\Yau(YV st)item) (Yimf cut u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K Floor Hu Here) (fun Y J=>proj2 J))LL LP TopLow Wide Widen)as(Y& (Live&_) &Bounds&Look&RC&Ix&Early).
exists Y;split;[intros b len C;pose proof(Bounds b len C);lia|split;[intros b len C;exact(proj2(proj2(proj2(proj2(Bounds b len C)))))|exact(conj Live(conj Look(conj RC(conj Ix Early))))]].
+destruct(Marked before Seen)as(top&Ptr&Ready&_).
destruct(YiyL cut before top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item low PL ltac:(lia)ltac:(lia)Ptr Before)as(TopLow&Widen).
destruct(Yh24 before top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ low(scan_words start pl bo)L PL B O A K Floor Ptr(scan_region_weaken before bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _(fun Y=>Yz7 before top buf Y/\Yau Y item/\Yau(YV st)item) (Yimf cut before top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K Floor Ptr Before) (fun Y J=>proj2 J))LL LP TopLow Wide Widen)as(Y& (Live&Away&Gap) &Bounds&Look&RC&Ix&Early).
destruct Before as(Named&Size&St&Loc&_&Order& (hp0&_&_&_&P&Al&Lim&Bt&Tf&Fm&Mf&Fh&_) &_).
assert(hp0=top)by(unfold Yn in Ptr,P;rewrite Ptr in P;now injection P);subst hp0.
specialize(St top Ptr).
assert(Parts:forall b len,Yh1o before top Y b len ->Y b len \/YV st b len).
{ intros b len[C|(q&Nq&Rq&S)];[now left|right].
assert(st=q)by(apply(Yba before top top st q(YaQ before top st St)(YaQ before top q Rq));rewrite Nq in Named;now injection Named).
now subst q. }
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Site.
pose proof(YiY input ctxt s0 k sys before Ycy D Sys Site)as Eq.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Seen))as Clock.
assert(Low:sourceBase<=w2n top)by(unfold sourceBase;change(w2n YG)with 2701132496 in Front;lia).
unfold low in Bounds;exists Y;refine(YiyY input ctxt s0 k sys before last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop top nib lower v Y(scan_words start pl bo)D Sys Site U Pair Ptr Al Low Lim ltac:(now rewrite Eq)_ _ _ Run _ u h Exit Hu).
*split;[intros b len C;pose proof(Bounds b len C);lia|split;[intros b len C;exact(proj2(proj2(proj2(proj2(Bounds b len C)))))|exact(conj Live(conj Look(conj RC(conj Ix Early))))]].
*intros b len C;destruct(Parts b len C)as[J|J];[pose proof(Bounds b len J);lia|].
destruct St as(Base&_&Str&R).
pose proof(Yh1 before top _ _ _ _ R Base Str b len J).
pose proof(Order b len(or_introl J));lia.
*refine(Yiyb input ctxt s0 k sys before top ws item lower _ D Sys Site U Pair Ptr Lim Work Ready _ Clock).
intros b len p w C J;destruct(Parts b len C)as[T|T];[exact(Away b len p w T J)|exact(Gap b len p w T J)].
*rewrite Run in Clock;exact Clock.
- intros u mid q Hit Row Eq.
destruct(Marked u Hit)as(h&Hu&Ready&Runtime&top&ps&rs&zs&os&fs&ix&Ptr&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Start&R&Apart&Scratch&Safe0&Fl&Bound&Reg& (Heat&Protect) &Last).
assert(top=h)by(unfold Yn in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
pose proof Runtime as(top&os0&fs0&ws0&Ptr&_&Limit&_).
assert(top=h)by(unfold Yn in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Site.
refine(Yiyb input ctxt s0 k sys u h ws item lower _ D Sys Site U Pair Hu Limit Work Ready _(N.le_trans _ _ _ Time(YaP _ _ _ _ Hit))).
intros b len p w C J;apply(Protect ix Name R b len p w);[|exact J].
exact(Yh25 u h bs tx msg pl bo _ dir ps rs zs ix fence first mid q Runtime Hu Row b len C).
Qed.
End QcnB.
Module QcnC.
Import Qb9 QyJ QasV Qau Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qdc QdC ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah Qfq Qbm Qcq QeZ QaT QG Qde.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw Qdn Qdf Qac QhI Qan QgP Qag QbY Qb9 Qab Qaz Qat QfS Qfi Qa0 Qa9 Qau.
Import alignment.
Import QeO Qdq Qc7.
Import alignment.
Import Qdf Qfu QasN QasM QasR Q6S QasS QasT Qael Qef Qkl QQ Qs2 QdC QeQ QG Qab QbX QaQ Qn1 QgV QAl.
Local Abbreviation body:=Ycy.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Theorem Yiyd input ctxt s0 k sys s t rv bs cap a lower regions:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yaq)sys ->reached(Yaq)sys body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yn s cap ->w2n cap<=w2n Yy ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n YG<=w2n bs ->w2n bs<=w2n a -> (exists b n,regions b n/\YD b n a/\88<=w2n b/\24<=n/\w2n b+n<=w2n cap) ->YFT s regions ->evaluate(body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->memory t a=memory s a.
Proof.
intros D start Sys At U P H Hi Bs Floor Low(b&n&Region&Cell&BL&Size&Top)Sites Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base;pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(YN _ _(proj1 M)_ _ Root)as C;pose proof Cell as[Lo End].
refine(YdJJ body s(Yjx a(memory s a))Ye5V 14 body C _ ltac:(vm_compute;reflexivity)s t rv(reached_root _ _)Run eq_refl).
intros f args p ls rt Q Look en z val Here Done Earlier;change(memory z a=memory s a);change(memory en a=memory s a)in Earlier;rewrite<-Earlier.
pose proof(reached_trans _ _ _ _ _ _ Root Here)as All.
pose proof(Yxt _ _ _ _ Here)as Time;rewrite Run in Time;change(clock t<=clock en)in Time.
unfold Ye5V in Q;apply existsb_exists in Q;destruct Q as(fn&In&Same);apply bool_decide_spec in Same;subst fn.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- lookup_merge_table_body Look(Yh guestFn_htab_set).
destruct(Ye5U s en C Here)as(cache&tab&key&value&Origin&Read&T&K&V).
destruct(Sites cache en tab Origin Read Here T)as(hp&row&Ptr& <- &Ready&Sep).
destruct(Yqf YbkB body s en setter(w2n cap)setter_floor_checked C storage_suffix_tracks_floor(ex_intro _ cap(conj H(conj(N.le_refl _)Hi)))Here eq_refl)as(h&Bound&Grow&Limit).
rewrite Ptr in Bound;injection Bound as<-.
exact(Ylk en z hp row key value val Ready Ptr Limit(path_mapped _ _ _ _ M All)T K V Done b n a BL Size ltac:(lia) (proj1(YfV _ _)Sep b n Region)Cell).
- lookup_merge_table_body Look(Yh guestFn_decode_account_from_leaf).
exact(Ye5D start s en z cap a lower val M Base Root U P(YXh _ _ _ k D)H Hi ltac:(lia)Here Done ltac:(lia)).
- lookup_merge_table_body Look(Yh guestFn_trie_lookup).
destruct(YGE input ctxt s0 k sys _ en D Sys(reached_trans _ _ _ _ _ _ At Here))as(owner&nib&B&N&Order).
rewrite(proj2(Yaf _ _(proj1 Qdf.block_pointer_after_init)body s _ en C eq_refl Here)),Bs in B;injection B as<-.
exact(Ye5C en z nib a val(YN _ _ C _ _ Here)N ltac:(lia)Done).
- lookup_merge_table_body Look(Yh guestFn_keccak256).
exact(Ye5M start s en z cap a val M Base Root H Hi ltac:(lia)ltac:(lia)Here Done).
- lookup_merge_table_body Look(Yh guestFn_decode_witness_to_mpt).
exact(Ye5A start s en z cap a lower val M Base Root U P H Hi ltac:(lia)ltac:(lia)Here Done ltac:(lia)).
- lookup_merge_table_body Look(Yh guestFn_rlp_validate_items).
exact(Ye5B start en z a lower val M Base All U P ltac:(lia)ltac:(lia)Done).
Qed.
End QcnC.
Module QcnD.
Import QcnC Qb9 Qbp4.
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
Import Parameters SourceSemantics.
Import Parameters.
Import SourceSemantics.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import list.
Import finite_map alist.
Import Base.
Import SourceSemantics Parameters.
Import Qci QT Qag QU QayZ Qrz Qaw Qan Qah Qex QhB QQ Qac Qai Qdf Q6S QgV Qaq QJ Qab QasG QasX Qcw Qpl Qs2 QY QaJ QN Qau Qat QG QarI Qaya QayR QasV Qae Qa9 QayY Qad Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation YqM:=(Yh guestFn_get_pre_tx_storage).
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Local Lemma cache_return_clock {F} root(s:state 64 F)p u:reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply YF5;eassumption]]. Qed.
Theorem Yiye input ctxt s0 k sys u v lower bs bo out hp r key rv(P:word 64->N->Prop)ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yaq)sys ->reached(Yaq)sys YqM u ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ypu u hp bo out bs r ->Yn u hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n YG<=w2n bs -> (forall b n,P b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp/\w2n bs<=w2n b) ->Yau P r ->sourceBase<=w2n ws ->YbY u hp ws item ->Yau P item -> (forall b n,YSz ws item b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->Yau(YSz ws item)r -> (forall before cache h,reached YqM u Ycy before ->Yn before h ->w2n h<=w2n Yy ->lower<=clock(snd(evaluate(Ycy,before))) ->YbY before h ws item ->reached Ycy before Ywa cache ->exists h',Yn cache h' /\YbY cache h' ws item) ->Ya u(strlit "addr")key ->evaluate(YqM,u)=(Some(panSem.Return rv),v) ->lower<=clock v -> (exists stop,Yn v stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy) /\ forall b n a,P b n ->YD b n a ->memory v a=memory u a.
Proof.
intros D start Sys At U Pr Row H Al Hi Floor Bounds Apart WsLow WC CacheSep CacheBounds CacheApart Entries A Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Mu.
split.
{ destruct(Yie YqM u v(w2n hp)rv(proj1 Mu)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))Run)as(stop&Ptr&Span).
pose proof(Qaw.Yaa _ _ _ D)as Base.
assert(Range:YgZ u).
{ exists hp;split;[exact H|unfold Yt2;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);pose proof(proj1(proj2(proj2(proj2 Row))));split;[lia|exact(conj Hi Al)]]. }
destruct(YxZ QG.entry_call start 0(proj1 M)Base(Yxd start M Base)(YqM,u)(reached_trans _ _ _ _ _ _ Sys At)eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Pt&_&_&Align).
unfold Yn in Ptr;rewrite Ptr in Pt;injection Pt as<-.
exists stop;auto. }
intros b n a Pb Cell.
destruct(Ydzs YqM u u v key rv(reached_root _ _)(proj1 Mu)A Run)as[Frame|(en&fin&before&last&rv' &Visit&Entry&Addr&Mark&Back&_&Reach&Read&Exit)].
- exact(f_equal(fun x=>memory x a)Frame).
- pose proof(Ye5X u en hp bo out bs r Entry Row)as RowEn.
assert(Hen:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
assert(Men:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mu).
pose proof RowEn as(Bs&Slot&_&_&_&Ready&_).
destruct(Yp7 en fin bs(Yo r)rv'(proj1 Men)Bs Slot Mark)as(en2&fin2&val&k2&E2&X2&_&T&K&V&SetRun).
assert(Ready2:Ybl en2 hp r).
{ destruct Ready as(L&W&Wd&C);split;[exact L|split;[exact W|split;[exact Wd|]]].
apply(Ymt en en2 hp hp _ _ _(table_lanes r)_ C(N.le_refl _)W eq_refl).
- change(memaddrs(Yj en2)=memaddrs(Yj en));rewrite E2;reflexivity.
- change(be(Yj en2)=be(Yj en));rewrite E2;reflexivity.
- intros b0 n0 c0 _ _;change(memory(Yj en2)c0=memory(Yj en)c0);rewrite E2;reflexivity. }
assert(H2:Yn en2 hp)by(change(Yn(Yj en2)hp);rewrite E2;exact Hen).
assert(M2:mapped en2)by(change(mapped(Yj en2));rewrite E2;exact Men).
assert(SetKeep:forall(Q:word 64->N->Prop),(forall b n,Q b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->Yau Q r ->forall b n a,Q b n ->YD b n a ->memory fin a=memory en a).
{ intros Q QB QA b0 n0 a0 Qb Ca;destruct(QB b0 n0 Qb)as(Q1&Q2&Q3).
change(memory(Yj fin)a0=memory(Yj en)a0);rewrite X2,<-E2;change(memory fin2 a0=memory en2 a0).
exact(Ylk en2 fin2 hp r k2(n2w 1)val Ready2 H2 Hi M2 T K V SetRun b0 n0 a0 Q1 Q2 Q3(proj1(YfV Q r)QA b0 n0 Qb)Ca). }
assert(Rec:memory fin a=memory en a).
{ refine(SetKeep P _ Apart b n a Pb Cell);intros b0 n0 Q;destruct(Bounds b0 n0 Q)as(Q1&Q2&Q3&_);lia. }
destruct(Yie(Yh guestFn_record_pre_state_read)en fin(w2n hp)rv' (proj1 Men)eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hen(conj(N.le_refl _)Hi)))Mark)as(mid&Ptr&Span).
assert(BeforeBs:FLOOKUP(globals before)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals(Yj before))(strlit "bs")=Some(ValWord bs));rewrite Back.
change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs)).
rewrite(Yao _ _(proj1 Qdf.block_pointer_after_init)(Yh guestFn_record_pre_state_read,en)(proj1 Men)eq_refl _ _ Mark);exact Bs. }
change(Yn(Yj fin)mid)in Ptr;rewrite<-Back in Ptr.
pose proof(reached_trans _ _ _ _ _ _ At Reach)as Site.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Mb.
assert(WsG:FLOOKUP(globals fin)(strlit "ws")=FLOOKUP(globals en)(strlit "ws")).
{ change(FLOOKUP(globals(Yj fin))(strlit "ws")=FLOOKUP(globals(Yj en))(strlit "ws"));rewrite X2,<-E2.
exact(Yao _ _(proj1 cache_setter_retains_ws)(Yh guestFn_htab_set,en2)(proj1 M2)(proj2 cache_setter_retains_ws)_ _ SetRun). }
destruct(evaluate_invariants _ _ _ _ Mark)as(Dom&_&Byte&_).
assert(WB:YbY before mid ws item).
{ apply(Yyt fin before mid ws item Back).
apply(YeMn en fin hp mid ws item(Yyt u en hp ws item Entry WC)(proj1 Span)Dom Byte WsG).
exact(SetKeep _ CacheBounds CacheApart). }
assert(End:lower<=clock last).
{ assert(C:clock(snd(evaluate(YqM,u)))<=clock(snd(evaluate(Ycy,before))))by exact(cache_return_clock _ _ _ _ Reach).
rewrite Run,Read in C;cbn in C;lia. }
assert(EndB:lower<=clock(snd(evaluate(Ycy,before))))by(rewrite Read;exact End).
assert(Sites:YFT before P).
{ apply(YeMm start before P lower M(Qaw.Yaa _ _ _ D)U Pr(reached_trans _ _ _ _ _ _ Sys Site)EndB Mb).
intros cache AtC;destruct(Entries before cache mid Reach Ptr(proj2 Span)EndB WB AtC)as(h' &Hc&Wc).
exists ws,(Yo item);split;[exact WsLow|exists h',item;exact(conj Hc(conj eq_refl(conj Wc CacheSep)))]. }
destruct(Bounds b n Pb)as(B88&B24&Bhp&Bbs).
assert(Suffix:memory last a=memory before a).
{ refine(Yiyd input ctxt s0 k sys before last rv bs mid a lower P D Sys Site U Pr Ptr(proj2 Span)BeforeBs Floor _ _ Sites Read End).
- unfold YD in Cell;lia.
- exists b,n;split;[exact Pb|split;[exact Cell|split;[exact B88|split;[exact B24|lia]]]]. }
rewrite(f_equal(fun x=>memory x a)Exit:memory v a=memory last a),Suffix.
rewrite(f_equal(fun x=>memory x a)Back:memory before a=memory fin a),Rec.
exact(f_equal(fun x=>memory x a)Entry).
Qed.
End QcnD.
Module QcnE.
Import QcnD Qb9 Qbp5 Qef.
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
Import Parameters SourceSemantics.
Import Parameters.
Import SourceSemantics.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import list.
Import finite_map alist.
Import Base.
Import SourceSemantics Parameters.
Import Qbp4 Qb5 Qfi Qasc Qev QT Qag QU Qaw Qan Qah Qvg QaM QQ QasU Qac Qai ProtectedGlobal Q6S QJ Qab QasG QY QN Qau Qat QG QarI Qb5B Qaya QlC QayR QayT Qae Qa9 Qad Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation YqM:=(Yh guestFn_get_pre_tx_storage).
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Theorem Yiyf input ctxt s0 k sys u v lower bs bo out hp r key rv h0 buf owns ix ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yaq)sys ->reached(Yaq)sys YqM u ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ypu u hp bo out bs r ->Yn u hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n YG<=w2n bs ->w2n h0<=w2n hp ->FLOOKUP(globals u)(Yag true)=Some(ValWord(Yo ix)) ->Yaw ix=60 ->YaB u hp ix ->Yau(YuR owns buf)ix -> (forall b n,YeMS owns buf ix b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp/\w2n bs<=w2n b) ->Yau(YeMS owns buf ix)r ->sourceBase<=w2n ws ->YbY u hp ws item ->Yau(YeMS owns buf ix)item -> (forall b n,YSz ws item b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->Yau(YSz ws item)r -> (forall before cache h,reached YqM u Ycy before ->Yn before h ->w2n h<=w2n Yy ->lower<=clock(snd(evaluate(Ycy,before))) ->YbY before h ws item ->reached Ycy before Ywa cache ->exists h',Yn cache h' /\YbY cache h' ws item) ->Ya u(strlit "addr")key ->evaluate(YqM,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->YesO ix h0 buf owns v/\Ycf owns u v.
Proof.
intros D start Sys At U Pr Row H Al Hi Floor Low Name Width Ready Sep Bounds Apart WsLow WC CacheSep CacheBounds CacheApart Entries A Run Cut.
destruct(Yiye input ctxt s0 k sys u v lower bs bo out hp r key rv _ ws item D Sys At U Pr Row H Al Hi Floor Bounds Apart WsLow WC CacheSep CacheBounds CacheApart Entries A Run Cut)as((stop&Ptr&Ast&Span) &Keep).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Mu.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split.
- exists stop,ix;split;[exact Ptr|split;[exact Ast|split;[lia|]]].
split;[rewrite(Yao _ _(proj1 storage_index_global_closed)(YqM,u)(proj1 Mu)(proj2 storage_index_global_closed)_ _ Run);exact Name|].
split;[exact Width|split;[|exact(conj Sep(conj eq_refl(or_introl eq_refl)))]].
destruct Ready as(L&W&Wide&C);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Ygu u v hp stop _ _ _(table_lanes ix)_ C(proj1 Span)W eq_refl Dom Byte).
intros b n cell Seg Cell;exact(Keep b n cell(or_intror Seg)Cell).
- intros b n a O Cell;exact(Keep b n a(or_introl(or_introl O))Cell).
Qed.
Theorem Yiyg input ctxt s0 k sys en t lower bs bo out hp r addr buf rv h0 owns ix ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yaq)sys ->reached(Yaq)sys index_body en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ypu en hp bo out bs r ->Yn en hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n YG<=w2n bs ->Ya en(strlit "addr")addr ->FLOOKUP(globals en)Ybm=Some(ValWord buf) -> (forall b n,YFN bs r b n ->YU b n buf 64) -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h0/\w2n bs<=w2n b) ->(forall b len,owns b len ->YU b len buf 64) ->88<=w2n buf ->w2n bs<=w2n buf ->w2n buf+64<=w2n h0 ->aligned 3 buf ->sourceBase<=w2n h0 ->w2n h0<=w2n hp ->FLOOKUP(globals en)(Yag true)=Some(ValWord(Yo ix)) ->Yaw ix=60 ->YaB en hp ix ->Yau(YuR owns buf)ix ->w2n bs<=w2n(Yo ix) ->Yau owns r ->Yau(YV ix)r ->sourceBase<=w2n ws ->YbY en hp ws item ->Yau(YeMS owns buf ix)item -> (forall b n,YSz ws item b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->Yau(YSz ws item)r -> (forall b n,YSz ws item b n ->YU b n buf 64) -> (forall before cache h,reached index_body en Ycy before ->Yn before h ->w2n h<=w2n Yy ->lower<=clock(snd(evaluate(Ycy,before))) ->YbY before h ws item ->reached Ycy before Ywa cache ->exists h',Yn cache h' /\YbY cache h' ws item) ->evaluate(index_body,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->YesO ix h0 buf owns t/\Ycf owns en t.
Proof.
intros D start Sys At U Pr Row H Al Hi Floor Addr Key Apart Owned Away BufLow BufBs BufHigh BufAl Low H0 Name Width Ready Sep IxBs ApOwns ApIx WsLow WC CacheSep CacheBounds CacheApart CacheBuf Entries Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Qaw.Yaa _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
assert(Own':forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h0)by(intros b len O;specialize(Owned b len O);lia).
assert(Rng:w2n h0<=w2n hp<=w2n Yy)by lia.
eapply(Yh0k start en h0 buf addr hp bs bo out ws r ix item owns lower);try eassumption; [|split;[exact(Yh0b hp bs bo out r en(set_var(strlit "kb")(ValWord buf)en)eq_refl(conj H Row))|split;[|split;[|split;[|split]]]]].
- intros getter mid val GetAt(Hg&Rg)Arg NameG ReadyG WG Get Lower.
apply(Yiyf input ctxt s0 k sys getter mid lower bs bo out hp r addr val h0 buf owns ix ws item D Sys(reached_trans _ _ _ _ _ _ At GetAt)U Pr Rg Hg Al Hi Floor); [exact H0|exact NameG|exact Width|exact ReadyG|exact Sep| | |exact WsLow|exact WG|exact CacheSep|exact CacheBounds|exact CacheApart|intros before cache h Seen;exact(Entries before cache h(reached_trans _ _ _ _ _ _ GetAt Seen))|exact Arg|exact Get|exact Lower].
+intros b n[[O|(-> & ->)]|Seg].
*specialize(Owned b n O);lia.
*lia.
*pose proof ReadyG as(L&_&Wide&C).
destruct(Yh1 getter hp _ _ _ _ C L Wide b n Seg)as(B1&B2&B3).
pose proof(ready_segments_above getter hp ix ReadyG b n Seg);lia.
+intros b n c len[[O|(-> & ->)]|Seg]SegR.
*exact(ApOwns b n c len O SegR).
*pose proof(Apart c len(or_intror SegR))as Ap2;unfold YU in*;lia.
*exact(ApIx b n c len Seg SegR).
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[discriminate Bad|exact Addr].
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Bad];[reflexivity|exfalso;apply Bad;reflexivity].
- exact Name.
- exact(ready_frame en _ hp ix eq_refl Ready).
- exact(Yyt en _ hp ws item eq_refl WC).
Qed.
End QcnE.
Module QcnF.
Import QcnC Qb9 Qbp7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbp6 Qci QZ QT Qag QU Qaw Qan Qaa Qah Qex QhB QQ QasU Qac Qai Qdf Q6S Qaf QgV Qaq QJ Qab QYv QasG QasX Qcw Qpl QY Qbh QaJ QN Qau Qat QG QayT QasV Qae Qa9 Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Local Lemma reached_return_clock {F} root(s:state 64 F)p u:reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply YF5;eassumption]]. Qed.
Theorem Yiyh input ctxt s0 k sys en last lower bs bo out hp r rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yaq)sys ->reached(Yaq)sys Ycy en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ypu en hp bo out bs r ->Yn en hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n YG<=w2n bs ->w2n bs+80<=w2n(Yo r) ->YFT en(YFN bs r) ->evaluate(Ycy,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->exists next,Yn last next/\aligned 3 next/\w2n hp<=w2n next<=w2n Yy/\ Ypu last next bo out bs r.
Proof.
intros D start Sys Here U P Row Hp Al Hi Floor Before Sites Run Time;pose proof(reached_trans _ _ _ _ _ _ Sys Here)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof Row as(Bs& (SlotD&SlotV) &BL&BH&Lo&Ready&Stride&Outside&Miss&Sep).
assert(Old:forall b n a,YFN bs r b n ->YD b n a ->w2n bs<=w2n a ->memory last a=memory en a).
{ intros b n a Region Cell Low;apply(Yiyd input ctxt s0 k sys en last rv bs hp a lower(YFN bs r)D Sys Here U P Hp Hi Bs Floor Low);[|exact Sites|exact Run|exact Time].
exists b,n;split;[exact Region|split;[exact Cell|]];destruct Region as[(-> & ->)|Seg];[lia|].
destruct Ready as(L&Width&Wide&Content);exact(YcE en hp _ _ _ _ Content L Wide b n Seg). }
destruct(Yie Ycy en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Range:YgZ en).
{ exists hp;split;[exact Hp|unfold Yt2;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(YxZ QG.entry_call start 0(proj1 M)Base(Yxd start M Base)(Ycy,en)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Align).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(New:Ybl last next r).
{ pose proof Ready as(B0&W0&S0&C0).
split;[exact B0|split;[exact W0|split;[exact S0|]]].
apply(Ymt en last hp next _ _ _(table_lanes r)_ C0(proj1 Span)W0 eq_refl Dom Byte).
intros b n a Seg[Low End];destruct Ready as(L&Width&Wide&Content).
destruct(YcE en hp _ _ _ _ Content L Wide b n Seg)as(_&_&Fit).
apply(Old b n a(or_intror Seg)(conj Low End)). destruct Content as(_&_&_&_&_&pos&nx&live&slots& ((Header&Nodes&Order) &Keys&Ends&_) &_).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia. }
exists next;split;[exact H|split;[exact Align|split;[exact Span|]]].
split;[rewrite(Yao _ _(proj1 Qdf.block_pointer_after_init) (Ycy,en)C eq_refl _ _ Run);exact Bs|].
split;[split;[now rewrite Dom|unfold Yl in*;rewrite(Old bs 80 _(or_introl(conj eq_refl eq_refl)));[exact SlotV|unfold YD|];rewrite Yq by(pose proof(w2n_lt hp);lia);lia]|].
split;[exact BL|split;[lia|split;[exact Lo|split;[exact New|auto]]]].
Qed.
Theorem Yiyi input ctxt s0 k sys s t lower bs bo out hp r key rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yaq)sys ->reached(Yaq)sys(Yh guestFn_get_pre_tx_storage)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ypu s hp bo out bs r ->YaB s hp r ->w2n bs+80<=w2n(Yo r) ->w2n bo+72<=w2n hp ->w2n out+48<=w2n hp ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n YG<=w2n bs ->YLv hp r key -> (forall before mid q,reached(Yh guestFn_get_pre_tx_storage)s Ycy before ->Ypu before mid bo out bs q ->Yo q=Yo r ->YFT before(YFN bs q)) ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_pre_tx_storage,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->exists stop q,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Yo q=Yo r/\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\Ypu t stop bo out bs q.
Proof.
intros D start Sys At U P Row Link Before Bo Out H Al Hi Floor Key Cache A Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(Ydzs(Yh guestFn_get_pre_tx_storage)s s t key rv(reached_root _ _) (proj1 Ms)A Run)as[Frame|(en&fin&before&last&val&Visit&Entry&Addr&Mark&Back&_&Reach&Read&Exit)].
- exists hp,r;split;[change(Yn(Yj t)hp);now rewrite Frame|split;[exact Al|split;[lia|split;[reflexivity|]]]].
split;[now left|];exact(Ye5X s t hp bo out bs r Frame Row).
- pose proof(Ye5X s en hp bo out bs r Entry Row)as RowEn.
pose proof(QayT.ready_frame s en hp r Entry Link)as LinkEn.
change(Yn(Yj s)hp)in H;change(mapped(Yj s))in Ms;rewrite<-Entry in H,Ms.
destruct(Yh0o en fin hp bs bo out r key val RowEn LinkEn Before Bo Out H Al Hi Ms Key Addr Mark)as(mid&q&Ptr&Am&Span&Address&Loc&Kept).
pose proof(Ye5X fin before mid bo out bs q Back Kept)as Ready.
change(Yn(Yj fin)mid)in Ptr;rewrite<-Back in Ptr.
pose proof(reached_trans _ _ _ _ _ _ At Reach)as Site.
assert(End:lower<=clock last).
{ assert(C:clock(snd(evaluate((Yh guestFn_get_pre_tx_storage),s)))<=clock(snd(evaluate(Ycy,before)))).
{ exact(reached_return_clock _ _ _ _ Reach). }
change(evaluate((Yh guestFn_get_pre_tx_storage),s)=(Some(panSem.Return rv),t))in Run;rewrite Run,Read in C;cbn in C;lia. }
destruct(Yiyh input ctxt s0 k sys before last lower bs bo out mid q rv D Sys Site U P Ready Ptr Am(proj2 Span)Floor ltac:(now rewrite Address) (Cache before mid q Reach Ready Address)Read End)as(stop&HP&Align&Bound&R).
exists stop,q;split;[change(Yn(Yj t)stop);now rewrite Exit|split;[exact Align|split;[lia|split;[exact Address|]]]].
split;[exact Loc|];exact(Ye5X last t stop bo out bs q Exit R).
Qed.
End QcnF.
Module QcnG.
Import QcnF Qb9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD Qbp7 Qbp5 Qbm QzS Qev Qas QZ QT QU Qaw Qb3 Qan Qaa Qah Qb83 Qht Qb84 Qb6r Qbod Qboq QQ QHT QasU Qac Qai QbO Q6S QJ QaU Qab QcF Q5t QfO QasG Qasd QY QMF QaR QN Qau Qat QG Qboo Qbop QlC Qb8d QasV Qae Qa9 QbE Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Theorem Yiyj input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first out hp r addr slot rv:let region:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first region in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yaq)sys ->reached(Yaq)sys(builder_index_body true)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ypu s hp bo out bs r ->w2n bs+80<=w2n(Yo r) ->w2n bo+72<=w2n hp ->w2n out+48<=w2n hp ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n YG<=w2n bs ->Ynr s tx addr ->Ya s(strlit "addr")addr ->FLOOKUP(globals s)Ybm=Some(ValWord buf) ->w2n buf+64<=dimword 64 ->(forall b n,YFN bs r b n ->YU b n buf 64) -> (forall before mid q,reached(builder_index_body true)s Ycy before ->Ypu before mid bo out bs q ->Yo q=Yo r ->YFT before(YFN bs q)) ->sourceBase<=w2n hp ->88<=w2n buf ->w2n buf+64<=w2n hp ->aligned 3 buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->Tables s ->YbA s msg ->Ya s(strlit "key")slot -> (forall g z v,reached(builder_index_body true)s(YVm true)g ->Ya g(strlit "addr")addr ->Tables g ->YbA g msg ->Ynr g tx addr ->evaluate(YVm true,g)=(Some(panSem.Return v),z) ->lower<=clock z ->Tables z) -> (forall pre mid,reached(builder_index_body true)s(YhT true)pre ->Tables pre ->Yn pre mid ->exists X,(forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n mid) /\(forall b n,X b n ->YU b n buf 64) /\Yz7 pre mid buf X/\Y7 pre bs tx msg fence first region/\Yj7 pre bs tx msg region X) ->evaluate(builder_index_body true,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->exists stop q,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\Yo q=Yo r/\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\Ypu t stop bo out bs q/\(q=r \/Yf05 t q).
Proof.
intros region Tables D start Sys At U Pair Row Before Bo Out H Al Hi Floor KeyS Addr KB Fit Apart Cache HpLow BufLow BufEnd BufAl Low High Ts Sep Slot Getter Fresh Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root;pose proof(path_mapped _ _ _ _ M Root)as Ms.
set(P:=fun u=>Yh0a hp bs bo out r u/\Tables u/\YbA u msg/\Ynr u tx addr).
set(Q:=fun u:state 64 HostMemory.HostMemory=>exists h q,Yn u h/\aligned 3 h/\w2n hp<=w2n h<=w2n Yy/\Yo q=Yo r/\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\Ypu u h bo out bs q/\(q=r \/Yf05 u q)).
assert(Id:forall a:state 64 HostMemory.HostMemory,Yj(Yj a)=Yj a)by(intros[];reflexivity).
assert(Pre:forall u v,Yj v=Yj u ->P u ->P v).
{ intros u v E(Ir&Tu&Su&Xu);exact(conj(Yh0b hp bs bo out r u v E Ir)(conj(YrY u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Tu)(conj(YmU u v msg E Su)(Yh0O u v tx addr E Xu)))). }
assert(Post:forall u v,Yj v=Yj u ->Q u ->Q v).
{ intros u v E(h&q&Ph&Ah&Span&Eq&Loc&R&Choice);destruct(Yh0b h bs bo out q u v E(conj Ph R))as(Hv&Rv);exists h,q;refine(conj Hv(conj Ah(conj Span(conj Eq(conj Loc(conj Rv _))))));destruct Choice as[X|Y];[now left|right;exact(Yf06 u v q E Y)]. }
apply(Post(Yj t)t(eq_sym(Id t))).
refine(Yh0N s buf addr slot P Q Ms _ _ _ t rv KB Addr Slot(Pre s _(Id s)(conj(conj H Row)(conj Ts(conj Sep KeyS))))Run).
- intros p a b Piece Reach K Ev Pa;pose proof(path_mapped _ _ _ _ Ms Reach)as Ma.
destruct(Pre _ a(eq_sym(Id a))Pa)as((Ha&Ra) &Ta&Sa&Xa).
destruct(Yh0Z a b p buf hp bs bo out r Piece Ma K Fit Ra Ha Apart Ev)as(Loc&Hb&Rb).
destruct(Yeyw a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma K Low High Ta Ev)as(Tb&_&Words).
assert(Buf:region buf 64).
{ left;left;left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
pose proof(Yh0P a b bs tx msg fence first region buf addr(proj1 Ta)Buf High Xa(proj1(evaluate_invariants _ _ _ _ Ev))Words)as Xb.
split;[exact Loc|apply(Pre b _(Id b));exact(conj(conj Hb Rb)(conj Tb(conj(Yeyx a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma K Low High Ta Sa Ev)Xb)))].
- intros u((Hu&Ru) &_);exists hp,r;exact(conj Hu(conj Al(conj(conj(N.le_refl _)Hi)(conj eq_refl(conj(or_introl eq_refl)(conj Ru(or_introl eq_refl))))))).
- intros a b v Reach K A Sl Pa Ev.
destruct(Yh0J(builder_index_body true)s a b addr slot buf v(proj1 Ms)Reach A Sl K Ev)as(g&mid&pre&z&val&G&Fg&Ag&Kg&Get&Site&Fp&Bp&Ap&Sp&Alloc&Exit&Cl&Lower).
destruct(Pre(Yj a)g(eq_trans Fg(eq_sym(Id a)))Pa)as((Hg&Rg) &Tg&Sg&Xg).
pose proof(YaP _ _ _ _ Reach)as End;rewrite Run,Ev in End;cbn[snd]in End.
assert(Lg:YaB g hp r).
{ destruct Tg as(_&h0&pts&recs&zs&os&fs&ac&P0&_&Bl&_&Gr&Strong&_).
assert(h0=hp)by(unfold Yn in P0,Hg;rewrite Hg in P0;now injection P0);subst h0.
destruct(Ybv g bs _ _ YaL Bl ltac:(apply in_or_app;right;left;reflexivity))as(xs&q&ys&Eq& (_&Field0) &_).
assert(J:List.In q os)by(rewrite Eq;apply in_elt).
change(Yl g bs 72=Word(Yo q))in Field0.
assert(q=r)by(apply(Yba g hp hp q r(proj1(proj1 Gr q(in_or_app _ _ _(or_introl J))))(proj1(proj2(proj2(proj2(proj2(proj2 Rg)))))));pose proof(proj2(proj1(proj2 Rg)));congruence).
subst q;exact(Strong r(in_or_app _ _ _(or_introl J))(or_introl J)). }
pose proof Xg as(outer&Field&Indexed).
pose proof(Yh06 g bs tx msg fence first hp region outer addr r(proj1 Tg)Hg Field Indexed(proj1(proj2 Rg))(proj1(proj2(proj2(proj2(proj2(proj2 Rg)))))))as Resident.
destruct(Yiyi input ctxt s0 k sys g mid lower bs bo out hp r addr val D Sys(reached_trans _ _ _ _ _ _ At G)U Pair Rg Lg Before Bo Out Hg Al Hi Floor Resident(fun before h q V=>Cache before h q(reached_trans _ _ _ _ _ _ G V))Ag Get ltac:(lia))as(h&q&Hm&Am&Span&Eq&Loc&Rm).
pose proof(Getter g mid val G Ag Tg Sg Xg Get ltac:(lia))as Tm.
pose proof(YrY mid pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fp Tm)as Tp.
destruct(Yh0b h bs bo out q mid pre Fp(conj Hm Rm))as(Hp&Rp).
destruct(Fresh pre h Site Tp Hp)as(X&Bounds&Aside&Live&Tables0&Cover).
destruct(Yh0r start pre z h buf v bs tx msg fence first region X bo out q M(Qaw.Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Root Site)Hp Am(proj2 Span)ltac:(lia)BufLow ltac:(lia)BufAl Bp Bounds Aside Live Tables0 Cover Rp Alloc)as(top&Pt&AlT&Grow&Rt).
pose proof(Yf07 start pre z h buf v bs tx msg fence first region X q M(Qaw.Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Root Site)Hp Am(proj2 Span)ltac:(lia)BufLow ltac:(lia)BufAl Bp Bounds Aside Live Tables0 Cover(proj1(proj2(proj2(proj2(proj2(proj2 Rp))))))(proj2(proj1(proj2 Rp)))Alloc)as NewSep.
apply(Post z(Yj b)(eq_trans(Id b)Exit));exists top,q;refine(conj Pt(conj AlT(conj _(conj Eq(conj Loc(conj Rt(or_intror NewSep)))))));lia.
Qed.
End QcnG.
Module QcnH.
Import Qcn6 Qb9 Qbow.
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
Import QdO QaD Qb5 QzS Qev Qas Qci QZ QT Qag QU QeB Qaw Qb3 Qan QbOV Qah Qht QzC QKz Qbor Qboq QhB QQ Qc1 Qac Qai Q6S Qaq QJ QaU QTp Qb6s QfO Qlq QEZ Qb6v Qcw QY QMF Qau Qat QG Qb6u QarI QAW Qaya QlC QasV Qae Qad.
Open Scope N_scope.
Local Abbreviation YhH:=(YhT true).
Import panLang.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Local Definition witness_member f:=existsb(fun k=>bool_decide(f=k))Ydzt.
Local Example storage_witness_frame_keys:forallb(fun k=>forallb(Qag.entry_ok k witness_member)(functions guestAst) &&keeps_key k witness_member Ycy) [strlit "bs";strlit "ts";strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yiyk input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp nib lower ret X(wanted:word 64->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yaq)sys ->reached(Yaq)sys Ycy s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yn s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)YaF=Some(ValWord nib) -> (forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp/\w2n YG<=w2n b/\w2n nib+64<=w2n b) ->YFT s X ->Tables s ->YbA s msg ->Yj7 s bs tx msg owns X ->YwK s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X -> (forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s hp ix ->forall b n,YV ix b n ->X b n) -> (forall a,wanted a ->exists b n,X b n/\YD b n a) ->evaluate(Ycy,s)=(Some(panSem.Return ret),t) ->lower<=clock t -> (Tables t/\YbA t msg) /\Ymf s t tx wanted.
Proof.
intros owns Tables Decl start Sys At U Pair H Al Low Limit Nib Bounds Cache Ts Stable Cover Dc Ic Wc Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(YQ guestAst _ s0 Decl)).
pose proof(Yaa _ _ _ Decl)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(Yie Ycy s t(w2n hp)ret(proj1 Ms)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top&P&Span).
assert(Range:YgZ s)by(exists hp;split;[exact H|exact(conj Low(conj Limit Al))]).
destruct(YxZ QG.entry_call start 0(proj1 M)Base(Yxd start M Base)(Ycy,s)Root eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Al').
unfold Yn in P;rewrite P in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yao _ _ Closed(Ycy,s)(proj1 Ms)AtKey _ _ Run). }
assert(Words:forall b n a,X b n ->YD b n a ->memory t a=memory s a).
{ intros b len a Part W;destruct(Bounds b len Part)as(B&Size&End&Sponge&Nibbles);pose proof W as(L&E).
apply(YiyX input ctxt s0 k sys s t ret nib hp a lower X Decl Sys At U Pair H Limit Nib ltac:(lia)ltac:(lia));[exists b,len;auto|exact Cache|exact Run|exact Time]. }
split;[split|split].
- apply(YdV t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun h p r z=>forall b k,YeW t h dir p r z b k ->X b k)).
exact(YexK s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns X Ms Dc H P Al' Span Cover Ic Names D Byte Words).
- exact(YexM s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top X Ts Stable H(proj1 Span)(Names(Yag false)ltac:(cbn;tauto))D Byte Cover Ic Words).
- exact(YexL s t bs tx msg fence first owns X(proj1 Ts)Cover Words).
- intros a Wa;destruct(Wc a Wa)as(b&n' &O&W);exact(Words b n' a O W).
Qed.
Theorem Yiyl input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer lower ret(wanted:word 64->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yaq)sys ->reached(Yaq)sys(Yh guestFn_get_pre_tx_storage)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->sourceBase<=w2n bs ->Tables s ->YbA s msg ->Ya s(strlit "addr")addr ->Yl s tx 32=Word outer ->YiB s outer addr -> (forall a,wanted a ->exists b n,owns b n/\YD b n a) -> (forall u hp,reached(Yh guestFn_get_pre_tx_storage)s Ycy u ->Tables u ->Yn u hp ->exists nib X,FLOOKUP(globals u)YaF=Some(ValWord nib) /\ (forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp/\w2n YG<=w2n b/\w2n nib+64<=w2n b) /\ YFT u X/\Yj7 u bs tx msg owns X/\ YwK u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ (forall ix,FLOOKUP(globals u)(Yag false)=Some(ValWord(Yo ix)) ->YaB u hp ix ->forall b n,YV ix b n ->X b n) /\ (forall a,wanted a ->exists b n,X b n/\YD b n a)) ->evaluate(Yh guestFn_get_pre_tx_storage,s)=(Some(panSem.Return ret),t) ->lower<=clock t -> (Tables t/\YbA t msg) /\Ymf s t tx wanted.
Proof.
intros owns Tables D start Sys At U Pair Low Initial Sep Arg Slot Row Owned Cache Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
refine(YfyT s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer ret wanted Ms Initial Sep Arg Slot Row Owned _ Run).
intros u v Reach Local Tu Su Tail.
pose proof(proj1 Tu)as(hp&os&fs&ws&H&Al&Limit&Before&Tx&Fence&After&Bound&_).
destruct(Cache u hp Reach Tu H)as(nib&X&Nib&Bounds&Sites&Cover&Dc&Ic&Wc).
pose proof(YaP _ _ _ _ Reach)as Time;rewrite Run,Tail in Time;cbn[snd]in Time.
exact(Yiyk input ctxt s0 k sys u v bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp nib lower ret X wanted D Sys(reached_trans _ _ _ _ _ _ At Reach)U Pair H Al ltac:(lia)Limit Nib Bounds Sites Tu Su Cover Dc Ic Wc Tail ltac:(lia)).
Qed.
Theorem Yiym input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr slot lower ret(wanted:word 64->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yaq)sys ->reached(Yaq)sys index_body en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->Ya en(strlit "addr")addr ->Ya en(strlit "key")slot ->Tables en ->YbA en msg -> (forall a,wanted a ->w2n a+8<=w2n buf \/w2n buf+64<=w2n a) -> (forall a,wanted a ->exists b n,owns b n/\YD b n a) ->Ynr en tx addr -> (forall u hp,reached index_body en Ycy u ->Tables u ->Yn u hp ->exists nib X,FLOOKUP(globals u)YaF=Some(ValWord nib) /\ (forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp/\w2n YG<=w2n b/\w2n nib+64<=w2n b) /\ YFT u X/\Yj7 u bs tx msg owns X/\ YwK u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ (forall ix,FLOOKUP(globals u)(Yag false)=Some(ValWord(Yo ix)) ->YaB u hp ix ->forall b n,YV ix b n ->X b n) /\ (forall a,wanted a ->exists b n,X b n/\YD b n a)) -> (forall u hp,reached index_body en(YhT true)u ->Tables u ->Yn u hp ->exists X,(forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) /\ (forall b n,X b n ->YU b n buf 64) /\Yz7 u hp buf X/\Yj7 u bs tx msg owns X/\ YwK u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ (forall ix,FLOOKUP(globals u)(Yag false)=Some(ValWord(Yo ix)) ->YaB u hp ix ->forall b n,YV ix b n ->X b n) /\ (forall a,wanted a ->exists b n,X b n/\YD b n a)) ->evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t -> (Tables t/\YbA t msg) /\Ymf en t tx wanted.
Proof.
intros owns Tables D start Sys At U Pair Low BsHi BufHi Al KB A K Init Sep Away Owned Source Cache Fresh Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
refine(Yh0Q en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr slot ret wanted(path_mapped _ _ _ _ M Root)KB A K BsHi BufHi Away Init Sep Source _ _ Run).
- intros g z v G Arg Key((Tg&Sg) &Og) (outer&Slot&Row)Get.
pose proof(YaP _ _ _ _ G)as Time;rewrite Run,Get in Time;cbn[snd]in Time.
destruct(Yiyl input ctxt s0 k sys g z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer lower v wanted D Sys(reached_trans _ _ _ _ _ _ At G)U Pair Low Tg Sg Arg Slot Row Owned(fun u hp Path=>Cache u hp(reached_trans _ _ _ _ _ _ G Path))Get ltac:(lia))as(Post&O).
exact(conj Post(YtY en g z tx wanted Og O)).
- intros u z v Site Key Arg Slot((Tu&Su) &Ou)Alloc.
pose proof(proj1 Tu)as(hp&os&fs&ws&H&Pal&Limit&Before&Tx&Fence&After&Bound&_).
destruct(Fresh u hp Site Tu H)as(X&Bounds&Aside&Live&Cover&Dc&Ic&Wc).
destruct(Yh0T start u z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp v X wanted M(Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Root Site)H Pal Limit ltac:(lia)ltac:(unfold sourceBase in Low;lia)ltac:(lia)Al Key Bounds Aside Live Tu Su Cover Dc Ic Wc Alloc)as(Post&O).
exact(conj Post(YtY en u z tx wanted Ou O)).
Qed.
End QcnH.
Module QcnI.
Import QcnE QcnG QcnH Qb9 QbpD Qbp5 Qb7p Qb7s Qboi Qbog Qya Qbos Qboq Qbou.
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
Import Qan QTp Qbow.
Open Scope N_scope.
Import alignment.
Import Qe2 Qkv QcC QcF Qat Qfi Qau QfS Qae QaD QaT Qa9 QU QY QQ QT QJ QaQ Qb5 QaR QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QT QU QiN QQ Qac Qab QJ Qau Qae Qad.
Open Scope N_scope.
Import Qa9 QaR Qayi Qag QlC QMF QzS QG.
Local Abbreviation YhH:=(YhT true).
Import Qb3 QaD QMF ProtectedGlobal Qac QTp QfO QzC Qht Qb6u.
Import panLang.
Import QasV QarI Q6S QG Qan Qah Qc1 Qai QbOW QHT Qev QboY Qb6v QlC QzC.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Import QboZ Qb7m Qlq QEZ QAW QlC Qcr QayR Qfi QasV QasG QasU Qayl QqU QtM QsF Qb7s QvS Qb8g Qbp2 Qaya.
Import Qb8h Qb8i QOH Qag.
Local Example storage_keeps_account_index_binding:forallb(Qag.entry_ok(Yag false)Yht)(functions guestAst)=true/\keeps_key(Yag false)Yht index_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QbpA Qb5B Qb8S QB5 QCP QFn QB8 QbpC.
Theorem Yiyn input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr slot lower ret ix ws item X origin registry R ks ns ord half parts records zones hp r readout(wanted:word 64->Prop):let kept:=Y6G en hp dir registry R ks ns ord half parts records zones in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yaq)sys ->reached(Yaq)sys index_body en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->Ya en(strlit "addr")addr ->Ya en(strlit "key")slot ->Tables en ->YbA en msg -> (forall a,wanted a ->w2n a+8<=w2n buf \/w2n buf+64<=w2n a) -> (forall a,wanted a ->exists b n,owns b n/\YD b n a) ->Ynr en tx addr -> (forall u hp,reached index_body en Ycy u ->Tables u ->Yn u hp ->exists nib X,FLOOKUP(globals u)YaF=Some(ValWord nib) /\ (forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp/\w2n YG<=w2n b/\w2n nib+64<=w2n b) /\ YFT u X/\Yj7 u bs tx msg owns X/\ YwK u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ (forall ix,FLOOKUP(globals u)(Yag false)=Some(ValWord(Yo ix)) ->YaB u hp ix ->forall b n,YV ix b n ->X b n) /\ (forall a,wanted a ->exists b n,X b n/\YD b n a)) -> (forall u hp,reached index_body en(YhT true)u ->Tables u ->Yn u hp ->exists X,(forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) /\ (forall b n,X b n ->YU b n buf 64) /\Yz7 u hp buf X/\Yj7 u bs tx msg owns X/\ YwK u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ (forall ix,FLOOKUP(globals u)(Yag false)=Some(ValWord(Yo ix)) ->YaB u hp ix ->forall b n,YV ix b n ->X b n) /\ (forall a,wanted a ->exists b n,X b n/\YD b n a)) ->Yd6 X origin en hp registry R packet ->YlM registry R records zones ->YcW en hp dir parts records zones ->sourceBase<=w2n dir ->accounts_at en hp dir(YtK registry R X)(YAc registry)ks ns ord half ->Ypu en hp bo readout bs r ->w2n bs+80<=w2n(Yo r) ->w2n bo+72<=w2n hp ->w2n readout+48<=w2n hp ->Yn en hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n YG<=w2n bs -> (forall b n,YFN bs r b n ->YU b n buf 64) -> (forall before mid q,reached index_body en Ycy before ->Ypu before mid bo readout bs q ->Yo q=Yo r ->YFT before(YFN bs q)) -> (forall b len,kept b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) ->(forall b len,kept b len ->YU b len buf 64) ->88<=w2n buf ->w2n bs<=w2n buf ->w2n buf+64<=w2n hp ->aligned 3 buf ->sourceBase<=w2n hp ->FLOOKUP(globals en)(Yag true)=Some(ValWord(Yo ix)) ->Yaw ix=60 ->YaB en hp ix ->Yau(YuR kept buf)ix ->w2n bs<=w2n(Yo ix) ->Yau kept r ->Yau(YV ix)r ->sourceBase<=w2n ws ->YbY en hp ws item ->Yau(YeMS kept buf ix)item -> (forall b n,YSz ws item b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->Yau(YSz ws item)r -> (forall b n,YSz ws item b n ->YU b n buf 64) -> (forall before cache h,reached index_body en Ycy before ->Yn before h ->w2n h<=w2n Yy ->lower<=clock(snd(evaluate(Ycy,before))) ->YbY before h ws item ->reached Ycy before Ywa cache ->exists h',Yn cache h' /\YbY cache h' ws item) ->Yc3 en bs tx buf arr msg owns X ->forall peers:word 64->N->Prop, (forall b len,Y8Z en bs tx msg b len ->peers b len) -> (forall b len,peers b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) -> (forall b len,peers b len ->YU b len buf 64) ->Yau(YuR peers buf)ix ->Yau peers r ->Yau(YeMS peers buf ix)item ->Yru en bs ->YaB en hp r ->Yry en hp parts records zones ix ->(forall b len,YV ix b len ->X b len) ->evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t -> (Yc3 t bs tx buf arr msg owns(Ygb en t X) /\ Yd2 t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV(Ygb en t X)t dir packet) /\named_storage_index_covered t(Ygb en t X) /\ Yru t bs/\YWv t bs) /\YbA t msg/\(Ymf en t tx wanted/\YPh en t tx/\Ycf peers en t/\Yll t bs bo buf peers/\Yh0y en t buf/\Yh0z t bs).
Proof.
intros kept owns Tables D start Sys At U Pair Low BsHi BufHi Al KB A K Init Sep Away Owned Source Cache Fresh Group Private Dir Db AT Row Before Bo Out H Pal Hi Floor Apart CacheRows Sizes Diff BufLow BufBs BufEnd BufAl HpLow Id Width Ready IxSep IxBs Peer Both WsLow WC CacheSep CacheBounds CacheApart CacheBuf Entries Work peers Includes Bounds Buffer IxPeer RowPeer CachePeer Sep0 ReadyRow CI CoverIx Run Cut.
destruct(Yiym input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr slot lower ret wanted D Sys At U Pair Low BsHi BufHi Al KB A K Init Sep Away Owned Source Cache Fresh Run Cut)as((Ts&Stable) &Obs).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Men.
destruct(Yiyg input ctxt s0 k sys en t lower bs bo readout hp r addr buf ret hp kept ix ws item D Sys At U Pair Row H Pal Hi Floor A KB Apart Sizes Diff BufLow BufBs BufEnd BufAl HpLow(N.le_refl _)Id Width Ready IxSep IxBs Peer Both WsLow WC CacheSep CacheBounds CacheApart CacheBuf Entries Run Cut)as((top2&next&Ptr2&Al2&Grow2&Name2&Width2&Ready2&Apart2&Addr2&Origin2) &Keep2).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Names:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals en)(strlit "bal_accounts")).
{ destruct Ts as(_&h&ps&rs&zs&os&fs&idx&P&Dt&_);rewrite(proj1(proj2 Dt)),(proj1(proj2 Dir));reflexivity. }
pose proof(YeyX X(Ygb en t X)origin en t hp registry R packet dir ks ns ord half parts records zones bs pl rows n bo arr tx log buf cell floor packet(w2n stop-w2n packet)msg fence first owns Group Private Dir Db Men AT(ex_intro _ top2(conj Ptr2(conj Al2 Grow2)))Keep2 Dom Byte Names Ts(fun h Ht=>Yeya en t hp h X H Ht))as Reg.
destruct(Yh0u en t hp top2 dir parts records zones ix next Dir CI Men Dom Byte Ptr2(proj1 Grow2)Names(fun b len Dp a C=>Keep2 b len a(or_intror Dp)C)Ready2 Addr2 Origin2)as(more&EndDir&CN).
assert(NextReg:=Yeze t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ygb en t X)top2 more records zones next Reg EndDir Name2 Width2 CN).
assert(NextCover:named_storage_index_covered t(Ygb en t X)).
{ intros h other PH Ng Rg;assert(other=next)by(apply(Yba t h top2 other next(YaQ t h other Rg)(YaQ t top2 next Ready2));rewrite Name2 in Ng;now injection Ng).
subst other;exact(Yeyb en t hp top2 X ix next H Ptr2 Ready2 Addr2 Origin2 CoverIx). }
pose proof(proj2(Yiyg input ctxt s0 k sys en t lower bs bo readout hp r addr buf ret hp peers ix ws item D Sys At U Pair Row H Pal Hi Floor A KB Apart Bounds Buffer BufLow BufBs BufEnd BufAl HpLow(N.le_refl _)Id Width Ready IxPeer IxBs RowPeer Both WsLow WC CachePeer CacheBounds CacheApart CacheBuf Entries Run Cut))as AllPeerWords.
assert(PeerWords:Ycf(Yf0A en bs tx msg)en t)by(intros b len a Part W;exact(AllPeerWords b len a(Includes b len(or_introl Part))W)).
assert(OuterWords:YPh en t tx).
{ destruct(proj1 Init)as(_&_&_&_&_&_&_&_&Tx&_);exact(Yh0C en t bs tx msg fence Tx(fun b len a Part W=>AllPeerWords b len a(Includes b len Part)W)). }
assert(Getter:forall g z v,reached index_body en(YVm true)g ->Ya g(strlit "addr")addr ->Tables g ->YbA g msg ->Ynr g tx addr ->evaluate(YVm true,g)=(Some(panSem.Return v),z) ->lower<=clock z ->Tables z).
{ intros g z v G Arg Tg Sg(outer&SlotField&Indexed)Get Time.
exact(proj1(proj1(Yiyl input ctxt s0 k sys g z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer lower v wanted D Sys(reached_trans _ _ _ _ _ _ At G)U Pair Low Tg Sg Arg SlotField Indexed Owned(fun u h Site=>Cache u h(reached_trans _ _ _ _ _ _ G Site))Get Time))). }
assert(FreshRow:forall pre h,reached index_body en(YhT true)pre ->Tables pre ->Yn pre h ->exists Z,(forall b n,Z b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n h) /\(forall b n,Z b n ->YU b n buf 64) /\Yz7 pre h buf Z/\Y7 pre bs tx msg fence first owns/\Yj7 pre bs tx msg owns Z).
{ intros pre h Site Tb Ph;destruct(Fresh pre h Site Tb Ph)as(Z&B&Diff0&Live&C&Rest);exists Z;exact(conj B(conj Diff0(conj Live(conj(proj1 Tb)C)))). }
destruct(Yiyj input ctxt s0 k sys en t lower bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first readout hp r addr slot ret D Sys At U Pair Row Before Bo Out H Pal Hi Floor Source A KB ltac:(pose proof(w2n_lt hp);lia)Apart CacheRows HpLow BufLow BufEnd BufAl BsHi BufHi Init Sep K Getter FreshRow Run Cut)as(h&q&P&_&_&Eq&Loc&Ret&Choice).
pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Ret))))))as ReadyQ.
assert(TopEq:h=top2)by(unfold Yn in P,Ptr2;rewrite Ptr2 in P;now injection P);subst h.
destruct storage_keeps_account_index_binding as(Closed&AtKey).
assert(Orig:=Yf0C en t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Init(Yao _ _ Closed(_,en)(proj1 Men)AtKey _ _ Run)PeerWords).
pose proof(Yf0D en t bs hp top2 ix next r q H Id Ready(proj2(proj1(proj2 Row)))ReadyRow Name2 Ready2 Addr2 Origin2(proj2(proj1(proj2 Ret)))ReadyQ Choice Orig Sep0)as SepT.
assert(Bound:YWv t bs).
{ intros h' other P' N' R';assert(other=next)by(apply(Yba t h' top2 other next(YaQ t h' other R')(YaQ t top2 next Ready2));rewrite Name2 in N';now injection N').
subst other;rewrite Addr2;exact IxBs. }
assert(NextPeers:Yll t bs bo buf peers).
{ intros h a other Ph Ra N S G.
assert(h=top2)by(unfold Yn in Ph,Ptr2;rewrite Ptr2 in Ph;now injection Ph);subst h.
assert(a=q).
{ apply(Yba t top2 top2 a q(proj1(proj2(proj2(proj2(proj2(proj2 Ra))))))ReadyQ).
pose proof(proj2(proj1(proj2 Ra)));pose proof(proj2(proj1(proj2 Ret)));congruence. }
subst a;exact((Yh0w t bs bo buf peers hp top2 r q ix next Bounds Buffer RowPeer(fun b len p w C Sg=>IxPeer b len p w(or_introl C)Sg)Ptr2(proj1 Grow2)Ra Name2 Ready2 Eq Loc Addr2 Origin2)top2 q other Ptr2 Ra N S G). }
assert(Moved:Yh0y en t buf).
{ split.
{ intros h0 h P0 P';unfold Yn in P0,P',H,Ptr2;rewrite H in P0;rewrite Ptr2 in P';injection P0 as<-;injection P' as<-;exact(proj1 Grow2). }
intros h other P' N' R';assert(other=next)by(apply(Yba t h top2 other next(YaQ t h other R')(YaQ t top2 next Ready2));rewrite Name2 in N';now injection N').
subst other;exists hp,ix;refine(conj H(conj Id(conj Ready(conj Addr2(conj Origin2 _))))).
intros b len p w Bf Sg;exact(Apart2 b len p w(or_intror Bf)Sg). }
pose proof(Yh10 en t bs hp top2 ix next r q H Id Ready(proj2(proj1(proj2 Row)))ReadyRow Name2 Ready2 Addr2 Origin2(proj2(proj1(proj2 Ret)))ReadyQ Choice Sep0)as Row72.
refine(conj(conj _(conj NextReg(conj NextCover(conj SepT Bound))))(conj Stable(conj Obs(conj OuterWords(conj AllPeerWords(conj NextPeers(conj Moved Row72))))))).
apply(Yf0B en t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X hp r readout ret Men Run Init(YdV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)Work PeerWords H Row);exists top2,q;auto.
Qed.
End QcnI.
Module QcnJ.
Import QcnI Qcn9 Qb9 QbpG QboW Qboi Qbog Qya Qbos Qboq Qbou Qbov.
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
Import QZ Qan Qbow.
Open Scope N_scope.
Import alignment.
Import Qe2 Qkv QcF Qat QbO Qfi Qau QfS Qae QaD QaT Qa9 QU QY QT QJ QZ QaQ Qb5 QiN QdO Qbm QbE Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QZ QT QU Qaa QiN QbO Qab QJ Qau Qae.
Open Scope N_scope.
Import Qbm QbE Qa9 Qayi QlC QzS QG.
Local Abbreviation YhH:=(YhT true).
Import Qb3 QaD ProtectedGlobal Qaa QzC Qht Qb6u.
Import panLang.
Import QG Qan Qai QbOW Qev QboY Qb6v QlC QzC.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Import QboZ Qlq QEZ QAW QlC Qfi QasG QasU Qayl Qaya Qboa QvS Qbob Qb7o Qbox Qboy QbNY Qbp3 Qb7s QbpD QCP QbpE QB5 QOH Qbv QB8 QbpC.
Theorem Yiyo input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower ret(wanted:word 64->Prop)X(extra scope:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yaq)sys ->reached(Yaq)sys index_body en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in Yd2 en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X en dir packet) ->Yc3 en bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->YbA en msg ->(forall a,wanted a ->w2n a+8<=w2n buf \/w2n buf+64<=w2n a) -> (forall a,wanted a ->exists b n,owns b n/\YD b n a) -> (forall h,Yn en h ->w2n bo+72<=w2n h) -> (forall hp st,Yn en hp ->FLOOKUP(globals en)(Yag true)=Some(ValWord(Yo st)) ->YaB en hp st ->w2n bs<=w2n(Yo st)) ->Yru en bs -> (forall h st,Yn en h ->FLOOKUP(globals en)(Yag true)=Some(ValWord(Yo st)) ->YaB en h st ->forall b len,YV st b len ->X b len) -> (forall addr,Ya en(strlit "addr")addr ->Ynr en tx addr) -> (forall hp r ix,Yn en hp ->Ypu en hp bo bo bs r ->FLOOKUP(globals en)(Yag true)=Some(ValWord(Yo ix)) ->Yaw ix=60 ->YaB en hp ix -> (forall b len,extra b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) /\ (forall b len,extra b len ->YU b len buf 64) /\Yau extra r/\Yau extra ix) -> (forall b len,extra b len ->scan_extra en bs tx arr scope b len) ->YP5 start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X scope ->evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t -> (Yc3 t bs tx buf arr msg owns(Ygb en t X) /\ Yd2 t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV(Ygb en t X)t dir packet) /\named_storage_index_covered t(Ygb en t X) /\Yru t bs/\YWv t bs) /\YbA t msg/\(Ymf en t tx wanted/\YPh en t tx/\Ycf extra en t/\Yll t bs bo buf extra/\Yh0y en t buf/\Yh0z t bs/\Ycf(Y8Z en bs tx msg)en t).
Proof.
intros D start Sys At U Pair owns Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Sep Away Owned Room HeaderFloor Separation Covers ArgKey Geometry ScopeX Sites Run Cut.
assert(BsLow:88<=w2n bs)by(unfold sourceBase in Low;lia).
destruct(YVS en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X Reg Work Order Floor BsLow Before Fit)as(origin&registry&R&ks&ns&ord&half&parts&records&zones&hp&r&ix&Name&Size& (Live&CProt) &H&Group&Priv&Dir&Db&AT&Bind&Ready&W&Str&Bound&Buffer&Apart&Ret&RowLow&PrivateBounds).
destruct(Sites hp r ix H Ret Name Size Live)as(addr&slot&ws&item&A&S&Suffix&Alloc&CacheSites&WsLow&WC& (HeadEnd&CacheSeg) &Peer&InitialCache&PI).
pose proof(ArgKey addr A)as Key.
pose proof(HeaderFloor hp ix H Name Live)as IxLow.
assert(ReadRowAddr:Yo r=load_table(memory en)bs 72)by(change(Yo r=theWord(Yl en bs 72));now rewrite(proj2 Bind)).
pose proof(YCx r ix(proj2 Separation hp ix r H Name Live Ready ReadRowAddr))as RowsApart.
assert(SepBuf:forall b n,YFN bs r b n ->YU b n buf 64).
{ intros b0 size[(-> & ->)|Seg];[left;exact BsBuf|].
pose proof(proj1(YdV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as(ht&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&Bl&Tr&Wa&Gr&_).
assert(ht=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst ht.
destruct(Ybv en bs _ _ YaL Bl ltac:(apply in_or_app;right;left;reflexivity))as(xs&q&ys&Eq& (_&Field) &_).
assert(J:List.In q((os++fs)++ws0))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
change(Yl en bs 72=Word(Yo q))in Field.
assert(q=r)by(apply(Yba en hp hp q r(proj1(proj1 Gr q J))(proj1(proj2(proj2(proj2(proj2(proj2 Ret)))))));pose proof(proj2 Bind);congruence);subst q.
assert(Scratch:owns buf 64)by(left;left;left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]).
pose proof(proj2(proj1 Gr r J)buf 64 b0 size Scratch Seg)as Apart0;unfold YU in*;lia. }
pose proof WC as(_&_&_&WsBefore&Base&Wide&Stride&Contents).
assert(Bounds:forall b n,YV item b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp)by(exact(Yh1 _ _ _ _ _ _ Contents Base Stride)).
pose proof(Bounds(Yo item)88(or_introl(conj eq_refl eq_refl)))as HB.
assert(CacheBounds:forall b n,YSz ws item b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b len[(-> & ->)|C];[unfold sourceBase in WsLow;lia|exact(Bounds b len C)]. }
pose proof(YdV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)as Ts.
pose proof(Yh0D en bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp r Ts BsLow Order BsBuf BufTx H Ret)as Geo.
assert(PB:forall b len,Y8Z en bs tx msg b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b)by(intros b len C;exact(proj1(Geo b len C))).
assert(PA:forall b len,Y8Z en bs tx msg b len ->YU b len buf 64)by(intros b len C;exact(proj1(proj2(Geo b len C)))).
assert(PR:Yau(Y8Z en bs tx msg)r)by(intros b len p width C Seg;exact(proj2(proj2(Geo b len C))p width Seg)).
pose proof(Yh0W en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns hp r Ts Ret)as Above.
assert(CacheRead:Yau(YSz ws item)r).
{ intros b len p size Cell Piece;specialize(Above p size Piece);destruct Cell as[(-> & ->)|C];unfold YU;[lia|destruct CacheSeg as[L|[R0 _]];[specialize(L b len C);lia|exact(R0 b len p size C Piece)]]. }
assert(CacheBuf:forall b n,YSz ws item b n ->YU b n buf 64).
{ intros b len[(-> & ->)|C];unfold YU;[lia|destruct CacheSeg as[L|[_[B0 _]]];[specialize(L b len C);lia|pose proof(B0 buf 64 b len(conj eq_refl eq_refl)C);unfold YU in*;lia]]. }
pose proof(proj1 Ts)as(ht&os&fs&ws0&Ptr&Pal&Lim&BL&TL&MF&Fst&Limit&_).
assert(ht=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst ht.
specialize(Room hp H).
destruct(Geometry hp r ix H Ret Name Size Live)as(EB&EA&ER&EI).
set(combined:=fun b len=>Y8Z en bs tx msg b len \/extra b len).
assert(CB:forall b len,combined b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b)by(intros b len[C|C];[exact(PB b len C)|exact(EB b len C)]).
assert(CA:forall b len,combined b len ->YU b len buf 64)by(intros b len[C|C];[exact(PA b len C)|exact(EA b len C)]).
assert(CR:Yau combined r)by(intros b len p w[C|C]Sg;[exact(PR b len p w C Sg)|exact(ER b len p w C Sg)]).
assert(CI:Yau(YuR combined buf)ix).
{ intros b len p w[[C|C]|Buf]Sg;[exact(PI b len p w(or_introl C)Sg)|exact(EI b len p w C Sg)|exact(PI b len p w(or_intror Buf)Sg)]. }
enough(Post:(Yc3 t bs tx buf arr msg owns(Ygb en t X) /\ Yd2 t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV(Ygb en t X)t dir packet) /\named_storage_index_covered t(Ygb en t X) /\Yru t bs/\YWv t bs) /\YbA t msg/\Ymf en t tx wanted/\YPh en t tx/\Ycf combined en t/\Yll t bs bo buf combined/\Yh0y en t buf/\Yh0z t bs).
{ destruct Post as(Wfinal&SepFinal&ObsFinal&OuterFinal&KeepFinal&FactsFinal&MovedFinal&ApartFinal);exact(conj Wfinal(conj SepFinal(conj ObsFinal(conj OuterFinal(conj(fun b len a E C=>KeepFinal b len a(or_intror E)C) (conj(Yh0x t bs bo buf combined extra FactsFinal(fun _ _ E=>or_intror E))(conj MovedFinal(conj ApartFinal(fun b len a E C=>KeepFinal b len a(or_introl E)C))))))))). }
assert(Select:Ygzy en hp bs buf dir packet X r ix item).
{ destruct CacheSeg as[L|(_&_&_&_&Choose)];[|exact(Choose ix Name Live)].
exists origin,registry,R,ks,ns,ord,half,parts,records,zones.
refine(conj Group(conj Priv(conj Dir(conj Db(conj AT(conj CProt(conj Apart(conj _ PrivateBounds)))))))).
intros b len p w C Seg;pose proof(PrivateBounds b len C);specialize(L p w Seg);unfold YU;lia. }
clear Group Priv Dir Db AT CProt Apart PrivateBounds Bound Buffer origin registry R ks ns ord half parts records zones.
destruct Select as(origin&registry&R&ks&ns&ord&half&parts&records&zones&Group&Priv&Dir&Db&AT&CProt&Apart&CacheFrame&PrivateBounds).
refine(Yiyn input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr slot lower ret ix ws item X origin registry R ks ns ord half parts records zones hp r bo wanted D Sys At U Pair Low BsBuf BufTx Al KB A S Ts Sep Away Owned Key Suffix Alloc Group Priv Dir Db AT Ret RowLow Room ltac:(lia)H Pal Lim Front SepBuf CacheSites _ _ ltac:(lia)ltac:(lia)ltac:(lia)Al ltac:(lia)Name Size Live _ IxLow Apart RowsApart WsLow WC _ CacheBounds CacheRead CacheBuf _ Work combined(fun _ _ C=>or_introl C)CB CA CI CR _ Separation Ready(conj Live CProt)(Covers hp ix H Name Live)Run Cut).
- intros b len C;destruct(PrivateBounds b len C)as(L&K&E&Before0&_);auto.
- intros b len C;exact(proj2(proj2(proj2(proj2(PrivateBounds b len C))))).
- intros b len p width[C|(-> & ->)]SegI;pose proof(Covers hp ix H Name Live p width SegI)as Own.
+exact(YWw X origin en hp dir registry R ks ns ord half parts records zones packet p width Group AT Dir Own(CProt p width SegI)b len C).
+exact(PI buf 64 p width(or_intror(conj eq_refl eq_refl))SegI).
- intros b len p width[[C|(-> & ->)]|I]Which.
+exact(CacheFrame b len p width C Which).
+destruct CacheSeg as[L|(_&Ap&_)];[specialize(L p width Which);unfold YU;lia|exact(Ap buf 64 p width(conj eq_refl eq_refl)Which)].
+exact(Peer b len p width I Which).
- intros before cache h Path Ptr0 Limit0 Time Ready0 Cache.
exact(Yiya input ctxt s0 k sys before cache h lower ws item D Sys(reached_trans _ _ _ _ _ _ At Path)U Pair InitialCache Ptr0 Limit0 Ready0 Time Cache).
- intros b len p width[[C|(-> & ->)]|I]Which.
+pose proof(CB b len C)as(_&_&_&BL0);destruct CacheSeg as[L|(_&_&Peers&More&_)];[specialize(L p width Which);unfold YU;lia|destruct C as[C|C];[exact(Peers b len p width C Which)|exact(More b len BL0(ScopeX b len C)p width Which)]].
+destruct CacheSeg as[L|(_&Ap&_)];[specialize(L p width Which);unfold YU;lia|exact(Ap buf 64 p width(conj eq_refl eq_refl)Which)].
+exact(Peer b len p width I Which).
Qed.
End QcnJ.
Module QcnK.
Import QcnG QcnH Qb9 QCj.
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
Import panLang.
Import QaD Qbm QzS Qev Qas QZ QT QU Qbow Qb3 Qan Qaa Qht QbpE QbpG Qboq QHT QasU Qai QbO QJ Qab QcF QB5 QfO Qlq QY QMF Q0l QaR QN Qau Qat QG QvS QlC Qae Qa9 QbE QcC.
Open Scope N_scope.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Local Opaque evaluate Yi guestAst.
Theorem Yiyp input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower ret(wanted:word 64->Prop)X(scope:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yaq)sys ->reached(Yaq)sys index_body en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in Yd2 en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X en dir packet) ->Yc3 en bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->YbA en msg ->(forall a,wanted a ->w2n a+8<=w2n buf \/w2n buf+64<=w2n a) -> (forall a,wanted a ->exists b n,owns b n/\YD b n a) -> (forall h,Yn en h ->w2n bo+72<=w2n h) -> (forall addr,Ya en(strlit "addr")addr ->Ynr en tx addr) ->YP5 start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X scope ->evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->mark_step en t bs tx.
Proof.
intros D start Sys At U Pair owns Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Sep Away Owned Room ArgKey Sites Run Cut.
assert(BsLow:88<=w2n bs)by(unfold sourceBase in Low;lia).
destruct(YVS en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X Reg Work Order Floor BsLow Before Fit)as(origin&registry&R&ks&ns&ord&half&parts&records&zones&hp&r&ix&Name&Size& (Live&CProt) &H&Group&Priv&Dir&Db&AT&Bind&Ready&W&Str&Bound&Buffer&Apart&Ret&RowLow&PrivateBounds).
destruct(Sites hp r ix H Ret Name Size Live)as(addr&slot&ws&item&A&S&Suffix&Alloc&CacheSites&WsLow&WC& (HeadEnd&CacheSeg) &Peer&InitialCache&PI).
pose proof(ArgKey addr A)as Key.
assert(SepBuf:forall b n,YFN bs r b n ->YU b n buf 64).
{ intros b0 size[(-> & ->)|Seg];[left;exact BsBuf|].
pose proof(proj1(YdV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as(ht&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&Bl&Tr&Wa&Gr&_).
assert(ht=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst ht.
destruct(Ybv en bs _ _ YaL Bl ltac:(apply in_or_app;right;left;reflexivity))as(xs&q&ys&Eq& (_&Field) &_).
assert(J:List.In q((os++fs)++ws0))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
change(Yl en bs 72=Word(Yo q))in Field.
assert(q=r)by(apply(Yba en hp hp q r(proj1(proj1 Gr q J))(proj1(proj2(proj2(proj2(proj2(proj2 Ret)))))));pose proof(proj2 Bind);congruence);subst q.
assert(Scratch:owns buf 64)by(left;left;left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]).
pose proof(proj2(proj1 Gr r J)buf 64 b0 size Scratch Seg)as Apart0;unfold YU in*;lia. }
pose proof(YdV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)as Ts.
pose proof(proj1 Ts)as(ht&os&fs&ws0&Ptr&Pal&Lim&BL&TL&MF&Fst&Limit&_).
assert(ht=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst ht.
specialize(Room hp H).
set(Tables:=fun u:state 64 HostMemory.HostMemory=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns).
assert(Getter:forall g z v,reached index_body en(YVm true)g ->Ya g(strlit "addr")addr ->Tables g ->YbA g msg ->Ynr g tx addr ->evaluate(YVm true,g)=(Some(panSem.Return v),z) ->lower<=clock z ->Tables z).
{ intros g z v G Arg Tg Sg(outer&SlotField&Indexed)Get Time.
exact(proj1(proj1(Yiyl input ctxt s0 k sys g z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer lower v wanted D Sys(reached_trans _ _ _ _ _ _ At G)U Pair Low Tg Sg Arg SlotField Indexed Owned(fun u h Site=>Suffix u h(reached_trans _ _ _ _ _ _ G Site))Get Time))). }
assert(FreshRow:forall pre h,reached index_body en(YhT true)pre ->Tables pre ->Yn pre h ->exists Z,(forall b n,Z b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n h) /\(forall b n,Z b n ->YU b n buf 64) /\Yz7 pre h buf Z/\Y7 pre bs tx msg fence first owns/\Yj7 pre bs tx msg owns Z).
{ intros pre h Site Tb Ph;destruct(Alloc pre h Site Tb Ph)as(Z&B&Diff0&NewLive&C&Rest);exists Z;exact(conj B(conj Diff0(conj NewLive(conj(proj1 Tb)C)))). }
destruct(Yiyj input ctxt s0 k sys en t lower bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first bo hp r addr slot ret D Sys At U Pair Ret RowLow Room ltac:(lia)H Pal Lim Front Key A KB ltac:(pose proof(w2n_lt hp);lia)SepBuf CacheSites ltac:(lia)ltac:(lia)ltac:(lia)Al BsBuf BufTx Ts Sep S Getter FreshRow Run Cut)as(h&q&P&_&_&Eq&Loc&Final&_).
exact(YiRD en t bs tx hp h r q(YaQ en hp r Ready) (proj2 Bind) (proj1(proj2(proj2(proj2(proj2(proj2 Final)))))) (proj2(proj1(proj2 Final)))ltac:(lia)Eq Loc).
Qed.
End QcnK.
Module QcnL.
Import QcnC Qb9 Qau Qai Qaa.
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
Import QQ QY QgW QaX QG Qae Qad Qaq.
Import SourceSemantics.
Import Qah QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ Qaa Qdf QhI Qan Qcw QgP Qag QbY Qb9 Qab Qat QfS Qa9 Qau.
Import alignment.
Import QhB Qaq Qci Qex Qcw.
Import alignment.
Import Qbh Qdf QasG Qfu QcU QlN QasV Q6S QasU.
Theorem Yiyq input ctxt s0 k sys en last lower bs bo out hp r rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yaq)sys ->reached(Yaq)sys Ycy en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ypu en hp bo out bs r ->YaT en hp r ->Yn en hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n YG<=w2n bs ->w2n bs+80<=w2n(Yo r) ->YFT en(YFN bs r) ->evaluate(Ycy,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->exists next,Yn last next/\aligned 3 next/\w2n hp<=w2n next<=w2n Yy/\ YaT last next r/\Ypu last next bo out bs r.
Proof.
intros D start Sys Here U P Row Link Hp Al Hi Floor Before Sites Run Time;pose proof(reached_trans _ _ _ _ _ _ Sys Here)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof Row as(Bs& (SlotD&SlotV) &BL&BH&Lo&Ready&Stride&Outside&Miss&Sep).
assert(Old:forall b n a,YFN bs r b n ->YD b n a ->w2n bs<=w2n a ->memory last a=memory en a).
{ intros b n a Region Cell Low;apply(Yiyd input ctxt s0 k sys en last rv bs hp a lower(YFN bs r)D Sys Here U P Hp Hi Bs Floor Low);[|exact Sites|exact Run|exact Time].
exists b,n;split;[exact Region|split;[exact Cell|]];destruct Region as[(-> & ->)|Seg];[lia|].
destruct Ready as(L&Width&Wide&Content);exact(YcE en hp _ _ _ _ Content L Wide b n Seg). }
destruct(Yie Ycy en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Range:YgZ en).
{ exists hp;split;[exact Hp|unfold Yt2;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(YxZ QG.entry_call start 0(proj1 M)Base(Yxd start M Base)(Ycy,en)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Align).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(New:YaT last next r).
{ apply(YrR last hp next r(proj1 Span));apply(Yfc en last hp r Link Dom Byte).
intros b n a Seg[Low End];destruct Ready as(L&Width&Wide&Content).
destruct(YcE en hp _ _ _ _ Content L Wide b n Seg)as(_&_&Fit).
apply(Old b n a(or_intror Seg)(conj Low End)). destruct Content as(_&_&_&_&_&pos&nx&live&slots& ((Header&Nodes&Order) &Keys&Ends&_) &_).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia. }
exists next;split;[exact H|split;[exact Align|split;[exact Span|split;[exact New|]]]].
split;[rewrite(Yao _ _(proj1 Qdf.block_pointer_after_init) (Ycy,en)C eq_refl _ _ Run);exact Bs|].
split;[split;[now rewrite Dom|unfold Yl in*;rewrite(Old bs 80 _(or_introl(conj eq_refl eq_refl)));[exact SlotV|unfold YD|];rewrite Yq by(pose proof(w2n_lt hp);lia);lia]|].
split;[exact BL|split;[lia|split;[exact Lo|split;[exact(proj1 New)|auto]]]].
Qed.
End QcnL.
Module QcnM.
Import QcnL Qb9 Qbot Qai.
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
Import QQ QY QgW QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac QhI Qan QbY Qb9 Qab Qat QfS Qa9.
Import alignment.
Import alignment.
Import QasG QcU QasV QasU Q6S QgV QasX.
Local Lemma reached_return_clock {F} root(s:state 64 F)p u:reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply YF5;eassumption]]. Qed.
Import Qa9 Qboc QYv.
Theorem Yiyr input ctxt s0 k sys s t lower bs bo out hp r key rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yaq)sys ->reached(Yaq)sys(Yh guestFn_get_pre_tx_storage)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ypu s hp bo out bs r ->YaT s hp r ->w2n bs+80<=w2n(Yo r) ->w2n bo+72<=w2n hp ->w2n out+48<=w2n hp ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n YG<=w2n bs ->YLv hp r key -> (forall before mid q,reached(Yh guestFn_get_pre_tx_storage)s Ycy before ->Ypu before mid bo out bs q ->Yo q=Yo r ->YFT before(YFN bs q)) ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_pre_tx_storage,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->exists stop q,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Yo q=Yo r/\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\YaT t stop q/\Ypu t stop bo out bs q.
Proof.
intros D start Sys At U P Row Link Before Bo Out H Al Hi Floor Key Cache A Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(Ydzs(Yh guestFn_get_pre_tx_storage)s s t key rv(reached_root _ _) (proj1 Ms)A Run)as[Frame|(en&fin&before&last&val&Visit&Entry&Addr&Mark&Back&_&Reach&Read&Exit)].
- exists hp,r;split;[change(Yn(Yj t)hp);now rewrite Frame|split;[exact Al|split;[lia|split;[reflexivity|]]]].
split;[now left|];split;[exact(YiZ s t hp r Frame Link)|exact(Ye5X s t hp bo out bs r Frame Row)].
- pose proof(Ye5X s en hp bo out bs r Entry Row)as RowEn.
pose proof(YiZ s en hp r Entry Link)as LinkEn.
change(Yn(Yj s)hp)in H;change(mapped(Yj s))in Ms;rewrite<-Entry in H,Ms.
destruct(Yh04 en fin hp bs bo out r key val RowEn LinkEn Before Bo Out H Al Hi Ms Key Addr Mark)as(mid&q&Ptr&Am&Span&Address&Loc&New&Kept).
pose proof(Ye5X fin before mid bo out bs q Back Kept)as Ready.
pose proof(YiZ fin before mid q Back New)as Linked.
change(Yn(Yj fin)mid)in Ptr;rewrite<-Back in Ptr.
pose proof(reached_trans _ _ _ _ _ _ At Reach)as Site.
assert(End:lower<=clock last).
{ assert(C:clock(snd(evaluate((Yh guestFn_get_pre_tx_storage),s)))<=clock(snd(evaluate(Ycy,before)))).
{ exact(reached_return_clock _ _ _ _ Reach). }
change(evaluate((Yh guestFn_get_pre_tx_storage),s)=(Some(panSem.Return rv),t))in Run;rewrite Run,Read in C;cbn in C;lia. }
destruct(Yiyq input ctxt s0 k sys before last lower bs bo out mid q rv D Sys Site U P Ready Linked Ptr Am(proj2 Span)Floor ltac:(now rewrite Address) (Cache before mid q Reach Ready Address)Read End)as(stop&HP&Align&Bound&L&R).
exists stop,q;split;[change(Yn(Yj t)stop);now rewrite Exit|split;[exact Align|split;[lia|split;[exact Address|]]]].
split;[exact Loc|];split;[exact(YiZ last t stop q Exit L)|exact(Ye5X last t stop bo out bs q Exit R)].
Qed.
End QcnM.
Module QcnN.
Import QcnM Qb9 QbO QaD Qau QaU Qai Qaa.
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
Import QQ QY QgW QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qaa Qac QhI Qan QbY Qb9 Qab Qat QfS Qa9 Qau.
Import alignment.
Import QbO Qc7.
Import alignment.
Import QasG QcU QasV QasU Q6S Qkt QgV QHT QzS Qasc Qev Qasd QaR QMF QlC Qb3 Qht Qbp0 Qasb Qbop Qboo QfO Q5t Qb6r Qb83 Qb84 Qas QaD Qboq Qbod Qb8d.
Theorem Yiys input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first out hp r addr slot rv:let region:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first region in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yaq)sys ->reached(Yaq)sys(builder_index_body true)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ypu s hp bo out bs r ->YaT s hp r ->w2n bs+80<=w2n(Yo r) ->w2n bo+72<=w2n hp ->w2n out+48<=w2n hp ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n YG<=w2n bs ->Ynr s tx addr ->Ya s(strlit "addr")addr ->FLOOKUP(globals s)Ybm=Some(ValWord buf) ->w2n buf+64<=dimword 64 ->(forall b n,YFN bs r b n ->YU b n buf 64) -> (forall before mid q,reached(builder_index_body true)s Ycy before ->Ypu before mid bo out bs q ->Yo q=Yo r ->YFT before(YFN bs q)) ->sourceBase<=w2n hp ->88<=w2n buf ->w2n buf+64<=w2n hp ->aligned 3 buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->Tables s ->YbA s msg ->Ya s(strlit "key")slot -> (forall g z v,reached(builder_index_body true)s(YVm true)g ->Ya g(strlit "addr")addr ->Tables g ->YbA g msg ->Ynr g tx addr ->evaluate(YVm true,g)=(Some(panSem.Return v),z) ->lower<=clock z ->Tables z) -> (forall pre mid,reached(builder_index_body true)s(YhT true)pre ->Tables pre ->Yn pre mid ->exists X,(forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n mid) /\(forall b n,X b n ->YU b n buf 64) /\Yz7 pre mid buf X/\Y7 pre bs tx msg fence first region/\Yj7 pre bs tx msg region X) ->evaluate(builder_index_body true,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->exists stop q,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\Yo q=Yo r/\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\YaT t stop q/\Ypu t stop bo out bs q/\(q=r \/Yf05 t q).
Proof.
intros region Tables D start Sys At U Pair Row Link Before Bo Out H Al Hi Floor KeyS Addr KB Fit Apart Cache HpLow BufLow BufEnd BufAl Low High Ts Sep Slot Getter Fresh Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root;pose proof(path_mapped _ _ _ _ M Root)as Ms.
set(P:=fun u=>Ye5e hp bs bo out r u/\Tables u/\YbA u msg/\Ynr u tx addr).
set(Q:=fun u:state 64 HostMemory.HostMemory=>exists h q,Yn u h/\aligned 3 h/\w2n hp<=w2n h<=w2n Yy/\Yo q=Yo r/\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\YaT u h q/\Ypu u h bo out bs q/\(q=r \/Yf05 u q)).
assert(Id:forall a:state 64 HostMemory.HostMemory,Yj(Yj a)=Yj a)by(intros[];reflexivity).
assert(Pre:forall u v,Yj v=Yj u ->P u ->P v).
{ intros u v E(Ir&Tu&Su&Xu);exact(conj(Ye5f hp bs bo out r u v E Ir)(conj(YrY u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Tu)(conj(YmU u v msg E Su)(Yh0O u v tx addr E Xu)))). }
assert(Post:forall u v,Yj v=Yj u ->Q u ->Q v).
{ intros u v E(h&q&Ph&Ah&Span&Eq&Loc&L&R&Choice);destruct(Ye5f h bs bo out q u v E(conj Ph(conj L R)))as(Hv&Lv&Rv);exists h,q;refine(conj Hv(conj Ah(conj Span(conj Eq(conj Loc(conj Lv(conj Rv _)))))));destruct Choice as[X|Y];[now left|right;exact(Yf06 u v q E Y)]. }
apply(Post(Yj t)t(eq_sym(Id t))).
refine(Yh0N s buf addr slot P Q Ms _ _ _ t rv KB Addr Slot(Pre s _(Id s)(conj(conj H(conj Link Row))(conj Ts(conj Sep KeyS))))Run).
- intros p a b Piece Reach K Ev Pa;pose proof(path_mapped _ _ _ _ Ms Reach)as Ma.
destruct(Pre _ a(eq_sym(Id a))Pa)as((Ha&La&Ra) &Ta&Sa&Xa).
destruct(Ye5c a b p buf hp bs bo out r Piece Ma K Fit Ra La Ha Apart Ev)as(Loc&Hb&Lb&Rb).
destruct(Yeyw a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma K Low High Ta Ev)as(Tb&_&Words).
assert(Buf:region buf 64).
{ left;left;left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
pose proof(Yh0P a b bs tx msg fence first region buf addr(proj1 Ta)Buf High Xa(proj1(evaluate_invariants _ _ _ _ Ev))Words)as Xb.
split;[exact Loc|apply(Pre b _(Id b));exact(conj(conj Hb(conj Lb Rb))(conj Tb(conj(Yeyx a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma K Low High Ta Sa Ev)Xb)))].
- intros u((Hu&Lu&Ru) &_);exists hp,r;exact(conj Hu(conj Al(conj(conj(N.le_refl _)Hi)(conj eq_refl(conj(or_introl eq_refl)(conj Lu(conj Ru(or_introl eq_refl)))))))).
- intros a b v Reach K A Sl Pa Ev.
destruct(Yh0J(builder_index_body true)s a b addr slot buf v(proj1 Ms)Reach A Sl K Ev)as(g&mid&pre&z&val&G&Fg&Ag&Kg&Get&Site&Fp&Bp&Ap&Sp&Alloc&Exit&Cl&Lower).
destruct(Pre(Yj a)g(eq_trans Fg(eq_sym(Id a)))Pa)as((Hg&Lg&Rg) &Tg&Sg&Xg).
pose proof(YaP _ _ _ _ Reach)as End;rewrite Run,Ev in End;cbn[snd]in End.
pose proof Xg as(outer&Field&Indexed).
pose proof(Yh06 g bs tx msg fence first hp region outer addr r(proj1 Tg)Hg Field Indexed(proj1(proj2 Rg))(proj1 Lg))as Resident.
destruct(Yiyr input ctxt s0 k sys g mid lower bs bo out hp r addr val D Sys(reached_trans _ _ _ _ _ _ At G)U Pair Rg Lg Before Bo Out Hg Al Hi Floor Resident(fun before h q V=>Cache before h q(reached_trans _ _ _ _ _ _ G V))Ag Get ltac:(lia))as(h&q&Hm&Am&Span&Eq&Loc&Lm&Rm).
pose proof(Getter g mid val G Ag Tg Sg Xg Get ltac:(lia))as Tm.
pose proof(YrY mid pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fp Tm)as Tp.
destruct(Ye5f h bs bo out q mid pre Fp(conj Hm(conj Lm Rm)))as(Hp&Lp&Rp).
destruct(Fresh pre h Site Tp Hp)as(X&Bounds&Aside&Live&Tables0&Cover).
destruct(Yh0X start pre z h buf v bs tx msg fence first region X bo out q M(Qaw.Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Root Site)Hp Am(proj2 Span)ltac:(lia)BufLow ltac:(lia)BufAl Bp Bounds Aside Live Tables0 Cover Rp Lp Alloc)as(top&Pt&AlT&Grow&Lt&Rt).
pose proof(Yf07 start pre z h buf v bs tx msg fence first region X q M(Qaw.Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Root Site)Hp Am(proj2 Span)ltac:(lia)BufLow ltac:(lia)BufAl Bp Bounds Aside Live Tables0 Cover(proj1 Lp)(proj2(proj1(proj2 Rp)))Alloc)as NewSep.
apply(Post z(Yj b)(eq_trans(Id b)Exit));exists top,q;refine(conj Pt(conj AlT(conj _(conj Eq(conj Loc(conj Lt(conj Rt(or_intror NewSep))))))));lia.
Qed.
End QcnN.
Module QcnO.
Import QcnH QcnN Qb9 Qc9s.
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
Import QaD Qbm Qb5 QzS Qev Qas QZ QT QU Qbow Qb3 Qan Qaa Qgo Qht QbpE QbpG Qboq QHT QasU Qai QbO QJ QcF QB5 QfO Qlq QY QMF QaR QOH Qau Qat QG QvS QlC QaT Qae QbE.
Open Scope N_scope.
Import panLang.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Theorem Yiyt input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower ret(wanted:word 64->Prop)X scope:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yaq)sys ->reached(Yaq)sys index_body en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in Yd2 en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X en dir packet) ->Yc3 en bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->YbA en msg ->(forall a,wanted a ->w2n a+8<=w2n buf \/w2n buf+64<=w2n a) -> (forall a,wanted a ->exists b n,owns b n/\YD b n a) -> (forall h,Yn en h ->w2n bo+72<=w2n h) -> (forall hp st,Yn en hp ->FLOOKUP(globals en)(Yag true)=Some(ValWord(Yo st)) ->YaB en hp st ->w2n bs<=w2n(Yo st)) ->Yru en bs -> (forall h st,Yn en h ->FLOOKUP(globals en)(Yag true)=Some(ValWord(Yo st)) ->YaB en h st ->forall b len,YV st b len ->X b len) -> (forall addr,Ya en(strlit "addr")addr ->Ynr en tx addr) ->YP5 start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X scope ->evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Y7 t bs tx msg fence first owns ->YcB en bs ->YcB t bs.
Proof.
intros D start Sys At U Pair owns Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Sep Away Owned Room HeaderFloor Separation Covers ArgKey Sites Run Cut End Index.
assert(BsLow:88<=w2n bs)by(unfold sourceBase in Low;lia).
destruct(YVS en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X Reg Work Order Floor BsLow Before Fit)as(origin&registry&R&ks&ns&ord&half&parts&records&zones&hp&r&ix&Name&Size& (Live&CProt) &H&Group&Priv&Dir&Db&AT&Bind&Ready&W&Str&Bound&Buffer&Apart&Ret&RowLow&PrivateBounds).
destruct(Sites hp r ix H Ret Name Size Live)as(addr&slot&ws&item&A&S&Suffix&Alloc&CacheSites&WsLow&WC& (HeadEnd&CacheSeg) &Peer&InitialCache&PI).
pose proof(ArgKey addr A)as Key.
assert(SepBuf:forall b n,YFN bs r b n ->YU b n buf 64).
{ intros b0 size[(-> & ->)|Seg];[left;exact BsBuf|].
pose proof(proj1(YdV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as(ht&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&Bl&Tr&Wa&Gr&_).
assert(ht=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst ht.
destruct(Ybv en bs _ _ YaL Bl ltac:(apply in_or_app;right;left;reflexivity))as(xs&q&ys&Eq& (_&Field) &_).
assert(J:List.In q((os++fs)++ws0))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
change(Yl en bs 72=Word(Yo q))in Field.
assert(q=r)by(apply(Yba en hp hp q r(proj1(proj1 Gr q J))(proj1(proj2(proj2(proj2(proj2(proj2 Ret)))))));pose proof(proj2 Bind);congruence);subst q.
assert(Scratch:owns buf 64)by(left;left;left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]).
pose proof(proj2(proj1 Gr r J)buf 64 b0 size Scratch Seg)as Apart0;unfold YU in*;lia. }
pose proof(YdV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)as Ts.
pose proof(proj1 Ts)as(ht&os&fs&ws0&Ptr&Pal&Lim&BL&TL&MF&Fst&Limit&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct Index as(h0&old&Ph& (_&Field) &Link&_).
unfold Yn in Ph;rewrite H in Ph;injection Ph as<-.
assert(old=r)by(apply(Yba en hp hp old r(proj1 Link)(proj1(proj2(proj2(proj2(proj2(proj2 Ret)))))));pose proof(proj2 Bind);congruence).
subst old.
set(Tables:=fun u:state 64 HostMemory.HostMemory=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns).
assert(Getter:forall g z v,reached index_body en(YVm true)g ->Ya g(strlit "addr")addr ->Tables g ->YbA g msg ->Ynr g tx addr ->evaluate(YVm true,g)=(Some(panSem.Return v),z) ->lower<=clock z ->Tables z).
{ intros g z v G Arg Tg Sg(outer&SlotField&Indexed)Get Time.
exact(proj1(proj1(Yiyl input ctxt s0 k sys g z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer lower v wanted D Sys(reached_trans _ _ _ _ _ _ At G)U Pair Low Tg Sg Arg SlotField Indexed Owned(fun u h Site=>Suffix u h(reached_trans _ _ _ _ _ _ G Site))Get Time))). }
assert(FreshRow:forall pre h,reached index_body en(YhT true)pre ->Tables pre ->Yn pre h ->exists Z,(forall b n,Z b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n h) /\(forall b n,Z b n ->YU b n buf 64) /\Yz7 pre h buf Z/\Y7 pre bs tx msg fence first owns/\Yj7 pre bs tx msg owns Z).
{ intros pre h Site Tb Ph;destruct(Alloc pre h Site Tb Ph)as(Z&B&Diff0&LiveZ&C&Rest);exists Z;exact(conj B(conj Diff0(conj LiveZ(conj(proj1 Tb)C)))). }
specialize(Room hp H).
destruct(Yiys input ctxt s0 k sys en t lower bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first bo hp r addr slot ret D Sys At U Pair Ret Link RowLow Room ltac:(lia)H Pal Lim Front Key A KB ltac:(pose proof(w2n_lt hp);lia)SepBuf CacheSites ltac:(lia)ltac:(lia)ltac:(lia)Al BsBuf BufTx Ts Sep S Getter FreshRow Run Cut)as(h&q&P&_&_&Eq&Loc&Lq&Rq&Choice).
pose proof(proj1(proj2 Rq))as Slot.
exists h,q;split;[exact P|split;[exact Slot|split;[exact Lq|]]].
destruct End as(h2&os2&fs2&ws2&H2&_&_&_&_&_&_&_&_&_&Block&_&_&GroupT&_).
destruct(Ybv t bs _ _ YaL Block ltac:(apply in_or_app;right;left;reflexivity))as(xs&q2&ys&E& (_&V) &Width&_).
assert(J:List.In q2((os2++fs2)++ws2))by(apply in_or_app;left;apply in_or_app;left;rewrite E;apply in_elt).
assert(q=q2)by(apply(Yba t h h2 q q2(proj1 Lq)(proj1(proj1 GroupT q2 J)));pose proof(proj2 Slot);cbn[YaL record_offset]in V;congruence).
subst q2;exact Width.
Qed.
End QcnO.
Module QcnP.
Import QcnJ QcnK QcnO QZ Qb9 QVq QCj.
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
Import panLang.
Import QaD QSi QF5 Qbm Qb5 Qev Qas QB8 QeN QZ QT Qag Qb7s QU Qaw Qb3 Qan Qaa QH9 Qah Qgo Qht QzC QbpE QbpG Qya Qboq QQ QnJ Qbi Qai QbO Qaf QJ QaU Qab QcF QhN Qlq QqA QasG QY QaJ QN Qau Qat QG QBY Qaz QvS QlC Qyq QbpF QayT Qtz Qr3 QuN Qc5W Qt5 QuJ Qae QcC QSO.
Open Scope N_scope.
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
Import panLang.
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
Import panLang.
Local Example directory_tail_index_entry:FLOOKUP Yi(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_idx_start_storage,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Theorem Yiyu(cut:word 64)input ctxt s0 k sys scan last baseline(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo rv lower hp0 outer sources(wlo:N)(watched:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yaq)sys ->reached(Yaq)sys Ybf scan ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>Yj9 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Yc3 u bs tx buf arr msg owns X/\Yhf u hp0 sources X/\Yll u bs bo buf(Yc9 sources) /\(Yp5 scan u bs tx sources/\mark_step scan u bs tx) /\(YbF scan msg ->YlA u msg) /\YNC cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcB bentry bs ->YcB u bs) /\(YnK bentry bs bo arr tx buf wlo u/\(forall a,YD tx 72 a ->memory u a=memory bentry a))) /\YbA u msg) /\Ymf baseline u tx wanted/\YjN scan u tx in FLOOKUP(globals scan)Ybm=Some(ValWord buf) ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=floor ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf -> (forall a,wanted a ->Yew owns lo bs arr buf a) ->Yhu scan tx hp0 outer sources ->88<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n(YE bs) -> (forall s X,reached Ybf scan(Yh guestFn_idx_start_storage)s ->Inv s ->Tables X s ->Yc3 s bs tx buf arr msg owns X ->YNC cut scan s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched ->FLOOKUP(globals s)Ybm=Some(ValWord buf) -> (forall addr,Ya s(strlit "addr")addr ->Ynr s tx addr) ->YP5 start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(YuN s sources) /\ forall t v,evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->Tables(Ygb s t X)t ->Yc3 t bs tx buf arr msg owns(Ygb s t X) ->Yhf t hp0 sources(Ygb s t X) ->YNC cut scan t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(Ygb s t X)sources watched) ->evaluate(Ybf,scan)=(Some(panSem.Return rv),last) ->lower<=clock last ->Inv last.
Proof.
intros D start Sys At U Pair owns Tables Inv Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey Sites Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
refine(YiyJ cut start scan last baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo rv hp0 outer sources wlo watched M(Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Sys At)Entry Order Floor ltac:(unfold sourceBase in Low;lia)Before Fit Selected Directory K88 BoArr88 _ Run).
intros vs p ls rt Look s t v Here E Live KeyAt.
unfold lookup_code in Look;rewrite directory_tail_index_entry in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof Live as(((X&Ts&Work&Rows&G& (St&Mark) &Hdr&Cache&Link& ((Prot&Rws&Wy&W24) &TxS)) &Stable) &Obs&Snap).
assert(KB:FLOOKUP(globals s)Ybm=Some(ValWord buf))by(rewrite(proj2(Yaf _ _(proj1 builder_key_checks)Ybf scan _ _(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Sys At))ltac:(vm_compute;reflexivity)Here));exact Key).
pose proof(Sites s X Here Live Ts Work Cache KB KeyAt)as(S&NextData).
destruct Ts as(Reg&Cov&Sep&Header).
assert(Room:forall h,Yn s h ->w2n bo+72<=w2n h).
{ intros h Ptr;destruct Reg as(_&h0&parts&records&zones&old&fresh&ix&P&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bound&_).
unfold Yn in Ptr,P;rewrite P in Ptr;injection Ptr as<-;lia. }
pose proof(YaP _ _ _ _ Here)as Time;rewrite Run,E in Time;cbn[snd]in Time.
pose proof(proj1(YdV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as Runtime.
assert(BsLow:88<=w2n bs)by(unfold sourceBase in Low;lia).
assert(Pre:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold YbE;right;right;right;right;right;split;reflexivity. }
assert(Scratch:owns buf 64).
{ left;left;left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(TxRec:owns tx 72)by(left;left;right;split;reflexivity).
destruct(Yh16 s bs tx buf arr msg fence first owns bo Runtime Pre Scratch TxRec BsLow BsBuf BufTx Prot)as(hu&os0&r72&fs&Hu&B0&B72&Tr&Rd&TxHu&Geometry).
set(GR:=fun(b:word 64)(len:N)=>b=YE bs/\len=Yds(YE bs)arr).
set(extra:=fun b len=>(Yc9 sources b len \/YQ5 bs tx(os0++fs)b len) \/GR b len).
assert(BlS:List.Forall2(YaU s bs)(block_rows++[YaL])(os0++[r72]))by(apply List.Forall2_app;[exact B0|constructor;[exact B72|constructor]]).
assert(RdS:forall r,List.In r(os0++[r72]) ->Ybl s hu r)by(intros r I;apply Rd;apply List.in_app_iff;now left).
assert(StrongS:forall r,List.In r(os0++[r72]) ->YaB s hu r).
{ pose proof(proj2(YdV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as(hq&parts0&records0&zones0&old0&fresh0&ix0&Hq&_&Bp&_&Gp&StrongP&_).
assert(Ehq:hq=hu)by(unfold Yn in Hq,Hu;rewrite Hu in Hq;injection Hq as ->;reflexivity).
subst hq.
assert(EO:old0=os0++[r72]).
{ apply(Yif s hu hu bs _ _ _ Bp BlS);[intros r I;exact(proj1(proj1 Gp r(in_or_app _ _ _(or_introl I))))|exact RdS]. }
subst old0;intros r I;exact(StrongP r(in_or_app _ _ _(or_introl I))(or_introl I)). }
pose proof(Rws hu(os0++[r72])BlS StrongS)as SepS.
assert(Both:forall hp r ix,Yn s hp ->Ypu s hp bo bo bs r ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo ix)) ->Yaw ix=60 ->YaB s hp ix -> (forall b len,extra b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) /\ (forall b len,extra b len ->YU b len buf 64) /\Yau extra r/\Yau extra ix).
{ intros hp r ix H Ret Name Size Ready.
destruct(G hp r ix H Ret Name Size Ready)as(B1&A1&R1&I1).
destruct(Geometry hp r ix H Ret Name Size Ready)as(B2&A2&R2&I2).
assert(Ehp:hp=hu)by(unfold Yn in H,Hu;rewrite Hu in H;injection H as ->;reflexivity).
subst hp.
assert(Er:r=r72).
{ apply(Yba s hu hu r r72(proj1(proj2(proj2(proj2(proj2(proj2 Ret))))))(RdS r72 ltac:(apply in_or_app;right;left;reflexivity))).
destruct Ret as(_& (_&S1) &_);destruct B72 as((_&S2) &_);change(Yl s bs 72=Word(Yo r72))in S2;rewrite S1 in S2;injection S2 as EqAddr;exact EqAddr. }
subst r.
split;[intros b len[[C|C]|(-> & ->)];[exact(B1 b len C)|exact(B2 b len C)|unfold Yds;lia]|split;[intros b len[[C|C]|(-> & ->)];[exact(A1 b len C)|exact(A2 b len C)|left;unfold Yds;lia]|split]].
- intros b len c w[[C|C]|(-> & ->)]Sg;[exact(R1 b len c w C Sg)|exact(R2 b len c w C Sg)|].
exact(SepS r72 ltac:(apply in_or_app;right;left;reflexivity)c w Sg).
- intros b len c w[[C|C]|(-> & ->)]Sg;[exact(I1 b len c w C Sg)|exact(I2 b len c w C Sg)|].
destruct(Prot hu(os0++[r72])fs ix Hu BlS Tr(fun q I=>Rd q ltac:(apply List.in_app_iff in I as[I|I];apply List.in_app_iff;[left;exact I|right;exact I]))Name Ready)as(S1&_).
pose proof(ready_segments_above s hu ix Ready c w Sg)as Up;left;unfold Yds;lia. }
destruct(Yiyo input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X extra(YuN s sources)D Sys(reached_trans _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room Header Sep Cov KeyAt Both(ltac:(intros b0 len0 C0;destruct C0 as[[C0|C0]|C0];[left;left;exact C0|right;right;exists hu,os0,r72,fs;exact(conj Hu(conj B0(conj B72(conj Tr(conj Rd C0)))))|right;left;exact C0]))S E ltac:(lia))as((Wt&Post) &StableT&Observed&Outer&Kept&NewGeometry&Moved&Row72&MsgPeer).
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
pose proof(YgI4 s t hp0 sources X(Ygb s t X)Rows Dom Byte(fun b len K=>or_introl K) (fun b len a C W=>Kept b len a(or_introl(or_introl C))W))as NextRows.
pose proof(Yh0x t bs bo buf extra(Yc9 sources)NewGeometry(fun _ _ C=>or_introl(or_introl C)))as NextPeers.
pose proof(Yh14 s t bs tx buf arr hu os0 r72 fs Dom Byte Hu B0 B72 Tr Rd BsBuf BufTx TxHu(fun b len a C W=>Kept b len a(or_introl(or_intror C))W)Moved Row72 Prot)as ProtT.
assert(GCell:forall y:word 64,w2n(YE bs)<=w2n y ->w2n y+8<=w2n arr+128 ->memory t y=memory s y).
{ intros y L1 L2;apply(Kept _ _ y(or_intror(conj eq_refl eq_refl)));unfold YD,Yds;lia. }
assert(WyT:forall y:word 64,YD(YE bs)(w2n bo-w2n(YE bs))y ->wlo<=w2n y ->w2n(YE bs)+52<=w2n y ->memory t y=memory bentry y).
{ intros y Gy Ly Ky;unfold YD in Gy;rewrite(GCell y ltac:(lia)ltac:(lia));exact(Wy y ltac:(unfold YD;lia)Ly Ky). }
assert(W24T:forall off,16<=off/\off+8<=72 ->memory t(bo+n2w off)%w=memory bentry(bo+n2w off)%w).
{ intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
rewrite(GCell(bo+n2w off)%w ltac:(lia)ltac:(lia));exact(W24 off FitOff). }
assert(TxT:forall a,YD tx 72 a ->memory t a=memory bentry a).
{ intros a C;rewrite(Kept tx 72 a(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))C);exact(TxS a C). }
destruct Moved as(Grow&MovedIx).
assert(KeepStart:Ycf(YQ5 bs tx(os0++fs))s t)by(intros b len a C W;exact(Kept b len a(or_introl(or_intror C))W)).
destruct(YVS t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ygb s t X)(proj1 Post)Wt Order Floor BsLow Before Fit)as(origin&registry&Rr&ks&ns&ord&half&parts1&records1&zones1&hpt&row&st&NameT&SizeT& (LiveT&_) &Ht&_&_&_&_&_&SlotRow&ReadyRow&_&_&_&_&_&RetRow&_&_).
destruct(NewGeometry hpt row st Ht RetRow NameT SizeT LiveT)as(_&_&ApRow&_).
assert(Bt:List.Forall2(YaU t bs)block_rows os0).
{ apply(Y6r s t bs block_rows os0 72 Dom ltac:(pose proof(w2n_lt hu);lia)Yh12);[|exact B0].
intros a C;exact(KeepStart bs 72 a(or_introl(conj eq_refl eq_refl))C). }
assert(KeptR:forall r,List.In r os0 ->Ybl t hpt r).
{ intros r I;apply(Yh13 s t hu hpt bs tx(os0++fs)Dom Byte(Grow hu hpt Hu Ht)KeepStart);[|apply in_or_app;left;exact I].
intros q J;apply Rd;apply List.in_app_iff in J as[J|J];apply List.in_app_iff;[left;apply List.in_app_iff;left;exact J|right;exact J]. }
assert(RowsT:Ye3 t bs arr).
{ intros hp' items BindT ReadyT q Inq c kl Seg.
destruct(List.Forall2_app_inv_l _ _ BindT)as(o1&o2&B1' &B2' & ->).
inversion B2' as[|spec r' sl ol Br Bnil];subst.
inversion Bnil;subst.
assert(E1:o1=os0).
{ apply(YtW t hp' hpt bs block_rows o1 os0 B1' Bt);[|exact KeptR].
intros r I;exact(YaQ t hp' r(ReadyT r ltac:(apply in_or_app;left;exact I))). }
subst o1.
assert(Er:r'=row).
{ apply(Yba t hp' hpt r' row(YaQ t hp' r'(ReadyT r' ltac:(apply in_or_app;right;left;reflexivity)))(YaQ t hpt row ReadyRow)).
destruct Br as((_&S1) &_);destruct SlotRow as(_&S2);change(Yl t bs 72=Word(Yo r'))in S1;rewrite S1 in S2;injection S2 as EqAddr;exact EqAddr. }
subst r'.
apply in_app_or in Inq as[Iq|[<-|[]]].
- exact(SepS q ltac:(apply in_or_app;left;exact Iq)c kl Seg).
- exact(ApRow _ _ c kl(or_intror(conj eq_refl eq_refl))Seg). }
assert(MarkT:mark_step scan t bs tx).
{ refine(YEy scan s t bs tx Mark _).
exact(Yiyp input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X(YuN s sources)D Sys(reached_trans _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room KeyAt S E ltac:(lia)). }
assert(StT:Yp5 scan t bs tx sources).
{ refine(Yhbw scan s t bs tx sources hu os0 fs St B0 Tr _ _ _ Dom Byte KeepStart).
- intros r I;apply Rd;apply in_app_or in I as[J|J];apply in_or_app;[left;apply in_or_app;now left|now right].
- pose proof(w2n_lt hu);lia.
- pose proof(w2n_lt hu);lia. }
assert(HdrT:YbF scan msg ->YlA t msg).
{ intro Seed.
refine(Yh20 s t bs tx msg fence first owns buf Runtime(Hdr Seed) (conj Grow MovedIx)MsgPeer _).
pose proof Runtime as(hh0&oss&fss&wss&PtrR&_&_&_&_&_&MFR&FHR&_).
apply(Yh4h s t msg ltac:(pose proof(w2n_lt hh0);lia)).
intros a C;exact(MsgPeer msg 176 a(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))C). }
assert(LinkT:YcB bentry bs ->YcB t bs).
{ intro InitialIndex.
pose proof(Yiyt input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X(YuN s sources)D Sys(reached_trans _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room Header Sep Cov KeyAt S E ltac:(lia)(proj1(proj1 Post))(Link InitialIndex))as FinishIndex. exact FinishIndex. }
exact(conj(conj(ex_intro _(Ygb s t X)(conj Post(conj Wt(conj NextRows(conj NextPeers(conj(conj StT MarkT)(conj HdrT(conj(NextData t v E Post Wt NextRows)(conj LinkT(conj(conj ProtT(conj RowsT(conj WyT W24T)))TxT))))))))))StableT)(conj(YtY baseline s t tx wanted Obs Observed)(YIT scan s t _ _ tx Snap E Outer))).
Qed.
End QcnP.
Module QcnQ.
Import Qcn8 Qb9 QbTw.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QbV QbNX QbTf QbTv QT Qaw Qan Qah QcB QQ Qac Qai Qcc QaXA QgV QJ QbR Qab QY QN Qat QG QarI Qaya QbIZ Qae Qar Qad Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yiyv input ctxt s0 k sys s t lower hp fp sp lo hi ws nib empty code_hash item(owns:word 64->N->Prop)ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yaq in reached QG.entry_call start main sys ->reached main sys YuV s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->YbY s hp ws item ->YaH s hp fp sp ->YbD hp fp sp ->Yb5 s YcZ YcY YG ->Y6d s ws lo hi ->FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n ws ->FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) ->88<=lo ->hi<=w2n ws ->88<=w2n empty ->w2n empty+32<=w2n ws ->Yau owns item ->(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) -> (forall u last top next,reached YuV s YX9 u ->Yn u top ->w2n top<=w2n Yy ->YbY u top ws next ->evaluate(YX9,u)=(Some(panSem.Return ret),last) ->lower<=clock last ->exists h,Yn last h/\YbY last h ws next) ->evaluate(YuV,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists top next,Yn t top/\YbY t top ws next/\Yau owns next.
Proof.
intros D start main Sys At U P Work WC A O Layout Forest Nib Room Default Hash Lo Hi EL EH Sep Bounds Tail Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(YgFS s t ret(proj1 Ms)Run)as(x&z&v&Read&Frame&Get&Cases).
assert(H:Yn x hp)by(change(Yn(Yj x)hp);rewrite Frame;exact(proj1 A)).
destruct(YiyZ input ctxt s0 k sys x z lower hp hp ws item v D Sys(reached_trans _ _ _ _ _ _ At Read)U P H(conj(N.le_refl _)(proj1(proj2 O)))Work(Yyt s x hp ws item Frame WC)Get(N.le_trans _ _ _ Time(YgH0 _ _ _ _ _ _ _ _ Read Run Get)))as(h&Hz&Bz&Cz&_).
destruct Cases as[Done|(e&y&u&last&out&Into&Entry&Call&Site&Next&Body&Exit)].
- exists h,item;split;[change(Yn(Yj t)h);rewrite Done;exact Hz|exact(conj(Yyt z t h ws item Done Cz)Sep)].
- assert(Ae:YZ e).
{ refine(Yld Yffu start e Ywa lower(proj1 trie_entry_excluded)(proj2 trie_entry_excluded)eq_refl eq_refl _ _ _ M(Yaa _ _ _ D)U P _(reached_trans _ _ _ _ _ _ Root Into)_).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- vm_compute;reflexivity.
- exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(YgH0 _ _ _ _ _ _ _ _ Into Run Call)(evaluate_clock _ _ _ _ Call))). }
assert(W:w2n ws<=w2n hp).
{ destruct WC as(_&_&_&Weak&Ready).
pose proof(proj2(Ydw s hp item _ _ Ready(or_introl(conj eq_refl eq_refl))));lia. }
assert(He:Yn e h)by(change(Yn(Yj e)h);rewrite Entry;exact Hz).
destruct(YgGz s e y hp fp sp lo hi ws nib empty code_hash item owns out Ms A O Layout Forest(proj1 Work)Nib Room Default Hash Lo Hi W EL EH Into Ae(ex_intro _ h(conj He(conj(proj1 Bz)(Yyt z e h ws item Entry Cz))))Sep Bounds Call)as(top&next&Hy&Grow&Cy&Away&_).
assert(Hu:Yn u top)by(change(Yn(Yj u)top);rewrite Next;exact Hy).
destruct(Tail u last top next Site Hu(proj2 Grow)(Yyt y u top ws next Next Cy)Body(N.le_trans _ _ _ Time(YgH0 _ _ _ _ _ _ _ _ Site Run Body)))as(fin&Hf&Cf).
exists fin,next;split;[change(Yn(Yj t)fin);rewrite Exit;exact Hf|exact(conj(Yyt last t fin ws next Exit Cf)Away)].
Qed.
End QcnQ.
Module QcnR.
Import QcnQ Qb9 QSq QbTz.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QbV QbTf QbTy QT Qag Qaw Qan Qah QcB QQ Qac Qai QaXA QJ QbR Qcw QY QN Qau Qat QG QarI Qaya QbIZ Qae Qar Qad Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Definition reader_member f:=existsb(fun k=>bool_decide(f=k))Ydzt.
Local Example ws_frame:forallb(Qag.entry_ok(strlit "ws")reader_member)(functions guestAst)=true/\ keeps_key(strlit "ws")reader_member YX9=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yiyw input ctxt s0 k sys s t lower hp ws item ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yaq in reached QG.entry_call start main sys ->reached main sys YX9 s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->Yn s hp ->w2n hp<=w2n Yy ->YbY s hp ws item ->evaluate(YX9,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists h,Yn t h/\YbY t h ws item.
Proof.
intros D start main Sys At U P Work H Limit C Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(proj1(path_mapped _ _ _ _ M Root))as Code.
destruct(Yie YX9 s t(w2n hp)ret Code eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top&Ptr&Grow&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists top;split;[exact Ptr|].
refine(YeMn s t hp top ws item C Grow Dom Byte(Yao _ _(proj1 ws_frame)(YX9,s)Code(proj2 ws_frame)_ _ Run)_).
intros b n a Region Cell.
destruct Work as(Floor&_&_&nib&K&Low).
pose proof(YiY input ctxt s0 k sys s YX9 D Sys At)as Eq.
destruct C as(_&_&_&End&Ready).
assert(Range:w2n ws<=w2n a/\w2n a+8<=w2n hp).
{ unfold YD in Cell;destruct Region as[(-> & ->)|Seg].
- pose proof(proj2(Ydw s hp item _ _ Ready(or_introl(conj eq_refl eq_refl))));lia.
- destruct(Ydw s hp item b n Ready Seg);lia. }
exact(YgH5 start s t ret nib hp a lower M(Yaa _ _ _ D)Root U P H Limit(eq_trans Eq K)ltac:(lia)ltac:(lia) (proj2 Range)Run Time).
Qed.
Theorem Yiyx input ctxt s0 k sys s t lower hp fp sp lo hi ws nib empty code_hash item(owns:word 64->N->Prop)ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yaq in reached QG.entry_call start main sys ->reached main sys YuV s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->YbY s hp ws item ->YaH s hp fp sp ->YbD hp fp sp ->Yb5 s YcZ YcY YG ->Y6d s ws lo hi ->FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n ws ->FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) ->88<=lo ->hi<=w2n ws ->88<=w2n empty ->w2n empty+32<=w2n ws ->Yau owns item ->(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->evaluate(YuV,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists top next,Yn t top/\YbY t top ws next/\Yau owns next.
Proof.
intros D start main Sys At U P Work WC A O Layout Forest Nib Room Default Hash Lo Hi EL EH Sep Bounds Run Time.
refine(Yiyv input ctxt s0 k sys s t lower hp fp sp lo hi ws nib empty code_hash item owns ret D Sys At U P Work WC A O Layout Forest Nib Room Default Hash Lo Hi EL EH Sep Bounds _ Run Time).
intros u last top next Site Hu Lim Cu Body Cut.
exact(Yiyw input ctxt s0 k sys u last lower top ws next ret D Sys(reached_trans _ _ _ _ _ _ At Site)U P Work Hu Lim Cu Body Cut).
Qed.
End QcnR.
Module QcnS.
Import QcnR Qb9 QSq QbU0.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QbTw QT Qah QQ Qac Qai QaXA Q6S QJ QbR Qab Qann QY QN Qat QG Qaya QbIZ Qae Qar Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yiyy input ctxt s0 k sys s t lower hp ws item(owns:word 64->N->Prop)ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yaq in reached QG.entry_call start main sys ->reached main sys Ycy s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->Yn s hp ->YbY s hp ws item ->YgH8 s ws ->Yau owns item ->(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->evaluate(Ycy,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists top next,Yn t top/\YbY t top ws next/\Yau owns next.
Proof.
intros D start main Sys At U P Work H WC((h&fp&sp&A&O) &Layout&lo&hi&empty&code_hash&Forest&Default&Hash&Lo&Hi&EL&EH)Sep Bounds Run Time.
unfold Yn in H.
assert(Same:h=hp)by(unfold YaH in A;rewrite H in A;destruct A as[Eq _];now injection Eq).
subst h.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(proj1(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At)))as Code.
pose proof Work as(_&_&_&nib&K&Room).
pose proof(YiY input ctxt s0 k sys s Ycy D Sys At)as Eq.
destruct(YdrM _ _ _ _ _ s t ret Run)as(b&ls&rt&v&z&last&En&Get&Edge&Tail&Exit).
assert(Decl:FLOOKUP Yi(strlit "ws_get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YuV,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs&_&L&_);unfold lookup_code in L;rewrite Code,Decl in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
set(e:=set_locals ls(dec_clock s))in*.
assert(Path:reached Ycy s YuV e)by(eapply reached_child;[apply reached_root|eapply bound_run;exact En]).
assert(Cut:lower<=clock z)by(exact(N.le_trans _ _ _ Time(YgH0 _ _ _ _ _ _ _ _ Path Run Get))).
assert(Fe:Y6d e ws lo hi).
{ apply(YcoO s e ws hp lo hi Forest H);[exists hp;exact(conj H(conj(N.le_refl _)(proj1(proj2 O))))|reflexivity|intros;reflexivity]. }
destruct(Yiyx input ctxt s0 k sys e z lower hp fp sp lo hi ws nib empty code_hash item owns v D Sys(reached_trans _ _ _ _ _ _ At Path)U P Work(Yyt s e hp ws item eq_refl WC)A O Layout Fe(eq_trans Eq K)Room Default Hash Lo Hi EL EH Sep Bounds Get Cut)as(top&next&Ptr&Ready&Away).
assert(Frame:Yj t=Yj z).
{ subst t;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail.
destruct(eval _ _)in Tail;try discriminate Tail;destruct(_<=? 32)in Tail;try discriminate Tail;injection Tail as _<-;reflexivity. }
exists top,next;split;[change(Yn(Yj t)top);rewrite Frame;exact Ptr|exact(conj(Yyt z t top ws next Frame Ready)Away)].
Qed.
End QcnS.
Module QcnT.
Import QcnS QcnA Qcn6 Qb9 QSq.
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
Import QbV QnY Qhe QbOf QbU0 QZ QT Qai Qp9 Q6S QJ QbR QN Qau Qat QG Qae Qad Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import SourceSemantics.
Theorem Yiyz input ctxt s0 k sys s t lower hp ws item(owns:word 64->N->Prop)ret pl bs msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yaq in reached QG.entry_call start main sys ->reached main sys Ycy s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->Yn s hp ->YbY s hp ws item ->w2n hp<=w2n Yy ->w2n pl+64<=w2n ws ->w2n bs<=w2n msg ->w2n msg+176<=w2n hp ->Ycm s ws bs ->YlC pl bs msg item ->YgH8 s ws ->Yau owns item ->(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->evaluate(Ycy,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ycm t ws bs/\ exists top next,Yn t top/\YbY t top ws next/\ Yau owns next/\YlC pl bs msg next.
Proof.
intros D start main Sys At U P Work H Cache Limit PL BM MH(lo&hi&Min&Placed)Locations Reader Away Bounds Run Time.
pose proof Work as(Sponge&_&_&nib&K&Floor).
assert(Low:88<=w2n ws)by(change(2701132496<=w2n ws)in Sponge;lia).
pose proof Cache as(_& (_&Slot) &_&Span&Ready).
pose proof(proj2(Ydw s hp item(Yo item)88 Ready(or_introl(conj eq_refl eq_refl))))as Space.
set(hold:=fun b len=>owns b len \/ (b=ws/\len=w2n(Yo item)-w2n ws) \/ (b=bs/\len=w2n msg+176-w2n bs)).
assert(Sep:Yau hold item).
{ intros b len c width[Own|[(-> & ->)|(-> & ->)]]Seg.
- exact(Away b len c width Own Seg).
- left;pose proof(YuG s hp item Ready c width Seg);lia.
- destruct(Locations c width Seg);unfold YU;lia. }
assert(Range:forall b len,hold b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[Own|[(-> & ->)|(-> & ->)]];[exact(Bounds b len Own)|lia|].
pose proof(Locations(Yo item)88(or_introl(conj eq_refl eq_refl))).
destruct Placed as(tab&_&_&_&_&Ptr&Gap&_).
unfold Yl in Slot;rewrite Slot in Ptr;injection Ptr as<-;lia. }
split.
- exists lo,hi;split;[exact Min|].
apply(Yr7 s t ws bs lo hi _ Placed Slot Span).
pose proof(YiY input ctxt s0 k sys s Ycy D Sys At)as Eq.
pose proof(Yiyb input ctxt s0 k sys s hp ws item lower hold D Sys At U P H Limit Work Cache Sep ltac:(rewrite Run;exact Time))as Sites.
intros a L B.
refine(YiyX input ctxt s0 k sys s t ret nib hp a lower hold D Sys At U P H Limit(eq_trans Eq K)ltac:(lia)ltac:(lia)_ Sites Run Time).
exists ws,(w2n(Yo item)-w2n ws).
split;[right;left;auto|split;[unfold YD;lia|apply Range;right;left;auto]].
- destruct(Yiyy input ctxt s0 k sys s t lower hp ws item hold ret D Sys At U P Work H Cache Reader Sep Range Run Time)as(stop&next&Ptr&New&Apart).
exists stop,next;split;[exact Ptr|split;[exact New|split]].
+intros b len c width Own;exact(Apart b len c width(or_introl Own)).
+intros c width S.
specialize(Apart bs(w2n msg+176-w2n bs)c width(or_intror(or_intror(conj eq_refl eq_refl)))S).
pose proof New as(_&_&_&Gap&Next).
pose proof(YuG t stop _ Next c width S);unfold YU in Apart;lia.
Qed.
End QcnT.
Module QcnU.
Import Qb9 QSq QbU5 Qaw.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QT Qah QQ Qai Q6S QJ QbR Qab QY QN Qat QG QbU0 QbU4 Qahh Q4Z Qb9 Qcc Qav QiZ Qf7 QaXC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Example YgBb:forallb(YaD YgHG Ynx)(functions guestAst)=true/\ forallb(YaD YgHG Ykd)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yiz0 input ctxt s0 k sys s lower ws bs lo hi:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yaq in reached QG.entry_call start main sys ->reached main sys Ycy s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->lower<=clock s ->88<=lo ->YsU s ws bs lo hi ->YgH8 s ws.
Proof.
intros D start main Sys At U P Work Time Lo Forest.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as Base.
pose proof Sys as Init;pose proof At as Path;pose(out:=sys).
split.
- refine(Yld YgHG start s Ycy lower(proj1 YgBb)(proj2 YgBb)eq_refl eq_refl _ _ _ M Base U P _(reached_trans _ _ _ _ _ _ Sys At)Time).
+vm_compute;reflexivity.
+destruct tag;reflexivity.
+intros tag tail;destruct tag;reflexivity.
+vm_compute;reflexivity.
- split;[exact(YdXn start out s Yaq Ycy M Base eq_refl Init Path)|].
destruct(YgHE start out Yaq Ycy s M Base eq_refl Init Path)as(root&hash&nib&T&H&K&Low&End).
destruct Work as(_&_&_&n&Kn&Fit).
pose proof(eq_trans(eq_sym K)(eq_trans(YiY input ctxt s0 k sys s Ycy D Sys At)Kn))as E;injection E as<-.
exists lo,hi,root,hash;split;[exact(YcoR s ws bs lo hi Forest)|].
split;[exact T|split;[exact H|]].
destruct Forest as(_&_&_&High);unfold sourceBase in Low;lia.
Qed.
End QcnU.
Module QcnV.
Import QcnT QcnU QcnR Qcn8 Qb9 QSq QboV.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QbV QbOg Qhe QbU6 Qzj QboT QbNX QbOf QbTw QbU0 QbTf QbTv QaXC QT Qb7s Qaw Qan Qah Qb3q QcB QQ Qac Qai Qcc QbTt QaXA Q6S QJ QbR Qab Qann QY QN Qat QG QarI Qaya QbIZ Qae Qa9 Qar Qad Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yiz1 input ctxt s0 k sys s t lower hp fp sp lo hi ws nib empty code_hash item ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yaq in reached QG.entry_call start main sys ->reached main sys YuV s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->YbY s hp ws item ->YaH s hp fp sp ->YbD hp fp sp ->Yb5 s YcZ YcY YG ->Y6d s ws lo hi ->FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n ws ->FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) ->88<=lo ->hi<=w2n ws ->88<=w2n empty ->w2n empty+32<=w2n ws ->evaluate(YuV,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists top next,Yn t top/\YbY t top ws next/\Yo next=Yo item/\(next=item \/w2n hp<=w2n(array_keys(table_arrays_at next))).
Proof.
intros D start main Sys At U P Work WC A O Layout Forest Nib Room Default Hash Lo Hi EL EH Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(YgFS s t ret(proj1 Ms)Run)as(x&z&v&Read&Frame&Get&Cases).
assert(H:Yn x hp)by(change(Yn(Yj x)hp);rewrite Frame;exact(proj1 A)).
destruct(YiyZ input ctxt s0 k sys x z lower hp hp ws item v D Sys(reached_trans _ _ _ _ _ _ At Read)U P H(conj(N.le_refl _)(proj1(proj2 O)))Work(Yyt s x hp ws item Frame WC)Get(N.le_trans _ _ _ Time(YgH0 _ _ _ _ _ _ _ _ Read Run Get)))as(h&Hz&Bz&Cz&_).
destruct Cases as[Done|(e&y&u&last&out&Into&Entry&Call&Site&Next&Body&Exit)].
- exists h,item;split;[change(Yn(Yj t)h);rewrite Done;exact Hz|exact(conj(Yyt z t h ws item Done Cz)(conj eq_refl(or_introl eq_refl)))].
- assert(Ae:YZ e).
{ refine(Yld Yffu start e Ywa lower(proj1 trie_entry_excluded)(proj2 trie_entry_excluded)eq_refl eq_refl _ _ _ M(Yaa _ _ _ D)U P _(reached_trans _ _ _ _ _ _ Root Into)_).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- vm_compute;reflexivity.
- exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(YgH0 _ _ _ _ _ _ _ _ Into Run Call)(evaluate_clock _ _ _ _ Call))). }
assert(W:w2n ws<=w2n hp).
{ destruct WC as(_&_&_&Weak&Ready).
pose proof(proj2(Ydw s hp item _ _ Ready(or_introl(conj eq_refl eq_refl))));lia. }
assert(He:Yn e h)by(change(Yn(Yj e)h);rewrite Entry;exact Hz).
destruct Ae as(h0&f&p&Ar&Ord).
assert(h0=h)by(unfold Yn in He;unfold YaH in Ar;rewrite He in Ar;destruct Ar as[P0 _];now injection P0);subst h0.
pose proof(YgGt s hp ws nib lo hi Ms(proj1 A) (proj1(proj2 O))Layout Forest(proj1 Work)Nib Room)as Leaf.
destruct(YgGy s e hp fp sp lo hi ws empty code_hash Ms A O ltac:(lia)Default Hash Leaf Lo Hi EL EH Into)as(rootKey&R&L&U0).
assert(Low:sourceBase<=w2n ws)by(pose proof(proj1 Work)as Floor;change(2701132496<=w2n ws)in Floor;unfold sourceBase;lia).
destruct(Ygzu e y rootKey h f p ws item(fun _ _=>False)out(path_mapped _ _ _ _ Ms Into)R(Yyt z e h ws item Entry Cz)Ar Ord(proj1(proj2 Ord))Low ltac:(intros b len d size I;contradiction)ltac:(intros b len I;contradiction)L U0 Call)as(top&next&Hy&Grow&Cy&Addr&Shift).
assert(Hu:Yn u top)by(change(Yn(Yj u)top);rewrite Next;exact Hy).
destruct(Yiyw input ctxt s0 k sys u last lower top ws next ret D Sys(reached_trans _ _ _ _ _ _ At Site)U P Work Hu(proj2 Grow)(Yyt y u top ws next Next Cy)Body(N.le_trans _ _ _ Time(YgH0 _ _ _ _ _ _ _ _ Site Run Body)))as(fin&Hf&Cf).
exists fin,next;split;[change(Yn(Yj t)fin);rewrite Exit;exact Hf|refine(conj(Yyt last t fin ws next Exit Cf)(conj Addr _))].
destruct Shift as[Eq|Above];[now left|right;lia].
Qed.
Theorem Yiz2 input ctxt s0 k sys s t lower hp ws item ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yaq in reached QG.entry_call start main sys ->reached main sys Ycy s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->Yn s hp ->YbY s hp ws item ->YgH8 s ws ->evaluate(Ycy,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists top next,Yn t top/\YbY t top ws next/\Yo next=Yo item/\(next=item \/w2n hp<=w2n(array_keys(table_arrays_at next))).
Proof.
intros D start main Sys At U P Work H WC((h&fp&sp&A&O) &Layout&lo&hi&empty&code_hash&Forest&Default&Hash&Lo&Hi&EL&EH)Run Time.
unfold Yn in H.
assert(Same:h=hp)by(unfold YaH in A;rewrite H in A;destruct A as[Eq _];now injection Eq).
subst h.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(proj1(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At)))as Code.
pose proof Work as(_&_&_&nib&K&Room).
pose proof(YiY input ctxt s0 k sys s Ycy D Sys At)as Eq.
destruct(YdrM _ _ _ _ _ s t ret Run)as(b&ls&rt&v&z&last&En&Get&Edge&Tail&Exit).
assert(Decl:FLOOKUP Yi(strlit "ws_get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YuV,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs&_&L&_);unfold lookup_code in L;rewrite Code,Decl in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
set(e:=set_locals ls(dec_clock s))in*.
assert(Path:reached Ycy s YuV e)by(eapply reached_child;[apply reached_root|eapply bound_run;exact En]).
assert(Cut:lower<=clock z)by(exact(N.le_trans _ _ _ Time(YgH0 _ _ _ _ _ _ _ _ Path Run Get))).
assert(Fe:Y6d e ws lo hi).
{ apply(YcoO s e ws hp lo hi Forest H);[exists hp;exact(conj H(conj(N.le_refl _)(proj1(proj2 O))))|reflexivity|intros;reflexivity]. }
destruct(Yiz1 input ctxt s0 k sys e z lower hp fp sp lo hi ws nib empty code_hash item v D Sys(reached_trans _ _ _ _ _ _ At Path)U P Work(Yyt s e hp ws item eq_refl WC)A O Layout Fe(eq_trans Eq K)Room Default Hash Lo Hi EL EH Get Cut)as(top&next&Ptr&Ready&Away).
assert(Frame:Yj t=Yj z).
{ subst t;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail.
destruct(eval _ _)in Tail;try discriminate Tail;destruct(_<=? 32)in Tail;try discriminate Tail;injection Tail as _<-;reflexivity. }
exists top,next;split;[change(Yn(Yj t)top);rewrite Frame;exact Ptr|exact(conj(Yyt z t top ws next Frame Ready)Away)].
Qed.
Theorem Yiz3 input ctxt s0 k sys s t lower hp ws item ret pl bs msg(X:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yaq in reached QG.entry_call start main sys ->reached main sys Ycy s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->Yn s hp ->YbY s hp ws item ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n hp<=w2n Yy ->w2n pl+64<=w2n ws ->w2n bs<=w2n msg ->w2n msg+176<=w2n hp ->Ycm s ws bs ->YlC pl bs msg item -> (forall b len,YdL msg item b len ->X b len) ->evaluate(Ycy,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ycm t ws bs/\ exists top next,Yn t top/\YbY t top ws next/\ YlC pl bs msg next/\cache_carry hp item next/\ forall b len,YdL msg next b len ->Ygb s t X b len.
Proof.
intros D start main Sys At U P Work H Ready Bs Limit PW BM Fit Placed Loc Old Run Time.
pose proof Placed as(beg&last&Min&tab&bound&kinds&live&child&_&_&_&Graph).
assert(Block:QaXC.YsU s ws bs beg last).
{ refine(Yfyk s s ws bs beg last bound kinds live child Graph Bs _(proj1 Ready) (fun _ _=>eq_refl)).
exists hp;split;[exact H|lia]. }
pose proof(Yiz0 input ctxt s0 k sys s lower ws bs beg last D Sys At U P Work(N.le_trans _ _ _ Time(evaluate_clock _ _ _ _ Run))Min Block)as Reader.
split.
- exact(proj1(Yiyz input ctxt s0 k sys s t lower hp ws item(fun _ _=>False)ret pl bs msg D Sys At U P Work H Ready Limit PW BM Fit Placed Loc Reader ltac:(intros b len d size I;contradiction)ltac:(intros b len I;contradiction)Run Time)).
- destruct(Yiz2 input ctxt s0 k sys s t lower hp ws item ret D Sys At U P Work H Ready Reader Run Time)as(top&next&Ptr&New&Addr&Shift).
pose proof New as(_&_&_&_&Live).
destruct(Ygzs s t hp top pl bs msg X item next H Ptr Fit Live Addr Shift Loc Old)as(L&Keep).
exists top,next;refine(conj Ptr(conj New(conj L(conj _ Keep)))).
intros Y Away Bounds b len c w J Seg.
destruct(Yenc t hp top item next c w Live Addr Shift Seg)as[Was|After].
+exact(Away b len c w J Was).
+left;pose proof(Bounds b len J);lia.
Qed.
End QcnV.
Module QcnW.
Import QcnV QcnA Qcn6 Qb9.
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
Import Qb5 Qas Qci QT Qag Qaw Qan Qah QhB QQ Qc1 Qac Qai Q6S Qaq QJ Qab Qcw QY Qat QG Qae Qad.
Open Scope N_scope.
Import QbR QayR QqW Qb7s Qa9 Qcr.
Theorem Yiz4 input ctxt s0 k sys s t bs pl msg hp nib lower ret ws item X st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yaq)sys ->reached(Yaq)sys Ycy s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yn s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n msg ->w2n msg+176<=w2n hp ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo st)) ->YaB s hp st ->(forall b len,YV st b len ->w2n bs<=w2n b) ->Ya1 start ws ->YbY s hp ws item ->YhF s ws bs pl msg X item ->Yau(YV st)item ->evaluate(Ycy,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists top next,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ FLOOKUP(globals t)(Yag true)=Some(ValWord(Yo st)) /\ YaB t top st/\Yau(YV st)next/\ YbY t top ws next/\YhF t ws bs pl msg(Ygb s t X)next.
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
destruct(Yiz3 input ctxt s0 k sys s t lower hp ws item ret pl bs msg X Decl Sys At U Pair Work H Ready Bs Limit PW BM MH Placed Loc High Run Time)as(Pt&h&next&Hp&New&Locations&Carry&Updated).
unfold Yn in Hp;rewrite P in Hp;injection Hp as<-.
destruct Live as(BaseSt&W&Wide&Live).
pose proof(Yh1 s hp _ _ _ _ Live BaseSt Wide)as Bounds.
exists top,next;refine(conj P(conj Al'(conj Span(conj _(conj _(conj(Carry _ Gap Bounds)(conj New _))))))).
- rewrite(Yao _ _(proj1 storage_index_global_closed)(Ycy,s)(proj1 Ms)ltac:(vm_compute;reflexivity)_ _ Run);exact Named.
- refine(conj BaseSt(conj W(conj Wide _))).
refine(Ygu s t hp top _ _ _(table_lanes st)_ Live(proj1 Span)W eq_refl D Byte _).
pose proof(Yiyb input ctxt s0 k sys s hp ws item lower _ Decl Sys At U Pair H Limit Work Ready Gap ltac:(rewrite Run;exact Time))as Sites.
intros b len a Part C;pose proof(Bounds b len Part);pose proof(Floor b len Part);pose proof C as(L&E).
apply(YiyX input ctxt s0 k sys s t ret nib hp a lower(YV st)Decl Sys At U Pair H Limit Nib ltac:(lia)ltac:(lia));[exists b,len;auto|exact Sites|exact Run|exact Time].
- destruct New as(_&Slot&Width&Older&R).
exact(conj PW(conj Pt(conj Slot(conj Width(conj Older(conj(ex_intro _ top R)(conj Locations Updated))))))).
Qed.
End QcnW.
