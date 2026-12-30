From Candidate Require Import ProofBatch0122 ProofBatch0133 ProofBatch0123 ProofBatch0098 ProofBatch0100 ProofBatch0036 ProofBatch0127 ProofBatch0129 ProofBatch0058 ProofBatch0062 ProofBatch0092 ProofBatch0086 ProofBatch0004 ProofBatch0077 ProofBatch0080 ProofBatch0130 ProofBatch0090 ProofBatch0054 ProofBatch0057 ProofBatch0120 ProofBatch0067 ProofBatch0081 ProofBatch0014 ProofBatch0023 ProofBatch0001 ProofBatch0121 ProofBatch0000 ProofBatch0066 ProofBatch0024 ProofBatch0039 ProofBatch0007 ProofBatch0131 ProofBatch0125 ProofBatch0082 ProofBatch0040 ProofBatch0011 ProofBatch0034 ProofBatch0093 ProofBatch0089 ProofBatch0094 ProofBatch0075 ProofBatch0065 ProofBatch0035 ProofBatch0096 ProofBatch0076 ProofBatch0104 ProofBatch0095 ProofBatch0085 ProofBatch0060 ProofBatch0006 ProofBatch0083 ProofBatch0045 ProofBatch0025 ProofBatch0002 ProofBatch0128 ProofBatch0124 ProofBatch0013 ProofBatch0059 ProofBatch0047 ProofBatch0126 ProofBatch0021 ProofBatch0055 ProofBatch0078 ProofBatch0003 ProofBatch0071 ProofBatch0046 ProofBatch0056 ProofBatch0063 ProofBatch0084 ProofBatch0097 ProofBatch0052 ProofBatch0028 ProofBatch0091 ProofBatch0073 ProofBatch0072 ProofBatch0064 ProofBatch0022 ProofBatch0118 ProofBatch0087 ProofBatch0053 ProofBatch0032 ProofBatch0043 ProofBatch0116 ProofBatch0114 ProofBatch0079 ProofBatch0069 ProofBatch0012 ProofBatch0068 ProofBatch0105 ProofBatch0051 ProofBatch0112 ProofBatch0111 ProofBatch0115 ProofBatch0103 ProofBatch0020 ProofBatch0070 ProofBatch0061 ProofBatch0042 ProofBatch0041 ProofBatch0029 ProofBatch0119 ProofBatch0113 ProofBatch0074 ProofBatch0108 ProofBatch0109 ProofBatch0018 ProofBatch0088 ProofBatch0026 ProofBatch0099 ProofBatch0010 ProofBatch0019 ProofBatch0038 ProofBatch0132 ProofBatch0037 ProofBatch0044 ProofBatch0009.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
Module QcgJ.
Import Qt7 QceS Qcfg QcOW Q0m Qcfh Qcfi Qf1 Qcfj Qla Qcec Qd3 Quz QuJ Qbk Qcr Qcft Qb6 QiI QkO Qjt Qee QHf Qar Qb5 Qko Qfa Qes QaJ QbV QbK Qaj QaD QjB Qrs QQ QbO Qab Qai QJ Qfm Qm4 QccD QccT QccE QlX QHx Qid QyH QhD QvA QeN QaR QN Qaq QdC QG Qae Qcfw Qav Qcfu QbTI QbNK QcJh QbUj Qce Qcg8 QwJ QdX Qb8 QaU QbZ8 QjX QcgB QcgC QcgI QceZ Qlz Qms QcN QaA Qdz QbF Qfo QaI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QaA Qh8 QkL QGo QIx QfM Qxl Q9Q Qee Qb6 Qfo QbUa QDN QbEl Qty QiA Qar QY QT Qko QLY Qfa Qes Qan Qn9 QaJ Qap QaF QbK Qaj Qwo QCC QaD Qgv QrR QdE QQ QbS Qab Qku Qai Qao QJ QeI Qac Qah QcKm Qfm QcWh QRr QcKi QcKj QcKY Qid QyH QhD QcWb QvA QcWo QcWp QcWv QcWe QcWx QcL0 QeN Qaa QaI QaR QN SiteTracker QG Qaz Qbv QaQ Qcu.
Import Q7i QcWy Qcbs Qcbu Qcby Qcbz Qcc0 Qcc1 Qm4 Qaq.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Theorem Yip5 op input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(YA,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yad s ev ->YcB bs tx msg fence first s ev ->(op=240 \/op=245) ->lower<=clock t ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->YfG bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->YaM s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Ycr s bs tx msg fence first((ev,rec)::tail) ->YjO s bs tx msg fence first ev ->Ysk s msg ->Yr3 s bs tx msg fence first ->Ybt s log ->Yf4 s bs pl rows n bo arr tx log builder msg fence first ->let G:=fun u=>Ybs u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yax u in
let sel:=fun p len=>chosen p len/\w2n p+len<=w2n tx in
let R:=Ye4 dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in(forall p len,Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) ->
(forall p len,chosen p len ->owns p len) ->w2n msg+176<=w2n packet ->YbO bs tx log bo arr floor ->YfM chosen s ->Ye4 dir(w2n arr+128)(w2n tx)chosen s ->w2n YG<=w2n bs ->Ygl start YA s ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->let opcode:=Yi(YaA op)in forall h z r,reached YA s opcode h ->Yl h=Yl s ->evaluate(opcode,h)=(r,z) ->Yaf r ->G h ->G z/\Ycl z.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Buf Target Kind Time Before Buffer After Storage Chain Nest C Log Stack PacketOwner Journal(Floor&Order&Handles)G sel R Sub Pick Room Bounds Clear Cover Sponge Under Nib Sp Pl opcode h z r At E Body Flow Gh.
assert(Incl:forall b len,sel b len ->owns b len)by(intros b len H;exact(Pick b len(proj1 H))).
assert(Ends:forall b len,sel b len ->w2n b+len<=w2n tx)by(intros b len H;exact(proj2 H)).
assert(Clean:YfM sel s)by(intros a b H p len O;exact(Clear a b H p len(proj1 O))).
assert(Rs:R s).
{ destruct Cover as(hp&parts&records&zones&index&H&Seed&C0).
exists hp,parts,records,zones,index;split;[exact H|split;[exact Seed|]].
intros p len O;destruct(C0 p len O)as(P&Lo&Hi);exact(conj(conj P Hi)(conj Lo Hi)). }
pose proof(YtB bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns h s(eq_sym E)Gh)as Gs.
pose proof(Yej s bs tx msg fence first sel owns(proj1(proj1 Gs))Incl)as Owner.
pose proof Bounds as(_&JB&BA&_).
set(frames:=(ev,rec)::tail).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as Tables.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
pose proof(proj1(proj1 X))as Startup.
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&Low&Al&BlockName&Key&Hb).
destruct(Ymz input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Storage)Key)as(_&ws&item&_&Work&_&_&_&Cache&_).
set(O:=fun p size=>sel p size \/Yn0 s frames p size).
set(Inv:=fun q:state 64 HostMemory.HostMemory=>Yjc q bs pl rows n bo arr tx log buf msg fence first ws kb O).
assert(Seed:Inv s).
{ refine(YijR s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Storage _ Owner Clean Ends C ltac:(lia)Cache).
destruct PacketOwner as(own0&Rt&Full).
exists own0;split;[exact Rt|].
intros p r0 I d sz Item;exact(conj(Full ev rec tail Chain p r0 I d sz Item)(Stack ev rec tail Chain p r0 I d sz Item)). }
destruct(YWZ bs pl rows n bo arr tx log buf msg fence first ws kb O s Seed)as(tag&Pin).
destruct(proj2 L)as((fl&Rows) &Child).
destruct(YB6 s fl ev aa ak msg Rows Child)as(W1&W2).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
pose proof(YyM start s lower M(Qav.Yae _ _ _ D)U Pair Site ltac:(lia))as Arena.
set(d:=(op=?245)%N).
assert(Which:op=(if d then 245 else 240))by(unfold d;destruct Kind as[->| ->];reflexivity).
assert(Decl:opcode=Yfj d)by(unfold opcode;rewrite Which;destruct d;reflexivity).
rewrite Decl in At,Body.
destruct(YimI input ctxt s0 k lower s t h z d r owns fl aa ak ev rec bs pl rows n bo arr tx log builder msg fence first
D U Pair Site Run Time(proj1 X)Fr Gap Buf Arena(proj1 Handles)Target(proj1(proj1 Gs)) (proj2 Gs)Rows Child(proj1 Journal)At E Body Flow)as(Ctx&Sender&_).
destruct(YioG tag O ws kb root stack tail l input ctxt s0 k lower s t h z ev rec bs pl rows n bo arr tx log msg fence first buf d r cell dir floor packet stop owns sel
D Work(proj1 Work)Before After Pin Buffer Journal U Pair Site At Run Time E Nest X Arena Buf(conj Floor(conj Order Handles))Target C Ctx Body Flow Sender Under Nib Sp Pl Bounds Room Sub Incl(conj Gh(YnB _ _ _ _ s h E Rs)))as((Post&_) &Placed).
exact(conj Post Placed).
Qed.
End QcgJ.
Module QcgK.
Import Qcfh Qcfi Qf1 Qcfj Qla Qcec Qd3 Quz QuJ Qbk Qcr Qcft Qb6 QiI QkO Qjt Qee QHf Qar Qb5 Qko Qfa Qes QaJ QbV QbK Qaj QaD QjB Qrs QQ QbO Qab Qai QJ Qfm Qm4 QccD QccT QccE QlX QHx Qid QyH QhD QvA QeN QaR QN Qaq QdC QG Qae Qcfw Qav Qcfu QbTI QbNK QcJh QbUj Qce Qcg8 QwJ QdX Qb8 QaU QbZ8 QjX QcgB QcgC QcgI QceZ Qlz Qms QcN QaA Qdz QbF Qfo QaI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QaA Qh8 QkL QGo QIx QfM Qxl Q9Q Qee Qb6 Qfo QbUa QDN QbEl Qty QiA Qar QY QT Qko QLY Qfa Qes Qan Qn9 QaJ Qap QaF QbK Qaj Qwo QCC QaD Qgv QrR QdE QQ QbS Qab Qku Qai Qao QJ QeI Qac Qah QcKm Qfm QcWh QRr QcKi QcKj QcKY Qid QyH QhD QcWb QvA QcWo QcWp QcWv QcWe QcWx QcL0 QeN Qaa QaI QaR QN SiteTracker QG Qaz Qbv QaQ Qcu.
Import Q7i QcWy Qcbs Qcbu Qcby Qcbz Qcc0 Qcc1 Qm4 Qaq.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Theorem Yip6 op input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(YA,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yad s ev ->YcB bs tx msg fence first s ev ->(op=241 \/op=242) ->lower<=clock t ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->YfG bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->YaM s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Ycr s bs tx msg fence first((ev,rec)::tail) ->YjO s bs tx msg fence first ev ->Ysk s msg ->Yr3 s bs tx msg fence first ->Ybt s log ->Yf4 s bs pl rows n bo arr tx log builder msg fence first ->let G:=fun u=>Ybs u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yax u in
let sel:=fun p len=>chosen p len/\w2n p+len<=w2n tx in
let R:=Ye4 dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in(forall p len,Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) ->
(forall p len,chosen p len ->owns p len) ->w2n msg+176<=w2n packet ->YbO bs tx log bo arr floor ->YfM chosen s ->Ye4 dir(w2n arr+128)(w2n tx)chosen s ->w2n YG<=w2n bs ->Ygl start YA s ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->let opcode:=Yi(YaA op)in forall h z r,reached YA s opcode h ->Yl h=Yl s ->evaluate(opcode,h)=(r,z) ->Yaf r ->G h ->G z/\Ycl z.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Buf Target Kind Time Before Buffer After Storage Chain Nest C Log Stack PacketOwner Journal(Floor&Order&Handles)G sel R Sub Pick Room Bounds Clear Cover Sponge Under Nib Sp Pl opcode h z r At E Body Flow Gh.
assert(Incl:forall b len,sel b len ->owns b len)by(intros b len H;exact(Pick b len(proj1 H))).
assert(Ends:forall b len,sel b len ->w2n b+len<=w2n tx)by(intros b len H;exact(proj2 H)).
assert(Clean:YfM sel s)by(intros a b H p len O;exact(Clear a b H p len(proj1 O))).
assert(Rs:R s).
{ destruct Cover as(hp&parts&records&zones&index&H&Seed&C0).
exists hp,parts,records,zones,index;split;[exact H|split;[exact Seed|]].
intros p len O;destruct(C0 p len O)as(P&Lo&Hi);exact(conj(conj P Hi)(conj Lo Hi)). }
pose proof(YtB bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns h s(eq_sym E)Gh)as Gs.
pose proof(Yej s bs tx msg fence first sel owns(proj1(proj1 Gs))Incl)as Owner.
pose proof Bounds as(_&JB&BA&_).
set(frames:=(ev,rec)::tail).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as Tables.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
pose proof(proj1(proj1 X))as Startup.
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&Low&Al&BlockName&Key&Hb).
destruct(Ymz input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Storage)Key)as(_&ws&item&_&Work&_&_&_&Cache&_).
set(O:=fun p size=>sel p size \/Yn0 s frames p size).
set(Inv:=fun q:state 64 HostMemory.HostMemory=>Yjc q bs pl rows n bo arr tx log buf msg fence first ws kb O).
assert(Seed:Inv s).
{ refine(YijR s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Storage _ Owner Clean Ends C ltac:(lia)Cache).
destruct PacketOwner as(own0&Rt&Full).
exists own0;split;[exact Rt|].
intros p r0 I d sz Item;exact(conj(Full ev rec tail Chain p r0 I d sz Item)(Stack ev rec tail Chain p r0 I d sz Item)). }
destruct(YWZ bs pl rows n bo arr tx log buf msg fence first ws kb O s Seed)as(tag&Pin).
destruct(proj2 L)as((fl&Rows) &Child).
destruct(YB6 s fl ev aa ak msg Rows Child)as(W1&W2).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
pose proof(YyM start s lower M(Qav.Yae _ _ _ D)U Pair Site ltac:(lia))as Arena.
destruct(YioI tag input ctxt s0 k lower s t h z op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb O cell dir floor packet stop owns sel
D Under Nib Sp Pl Bounds Sub At U Pair Run Time Fetch Kind E Body Flow Work Buffer Ms Chain Nest X Buf Arena Incl Room Pin(conj Gh(YnB _ _ _ _ s h E Rs))Tables(conj Floor(conj Order Handles))Child W1 W2 Target(proj1 Journal)
(fun b len H=>or_introl H)
(fun en mid=>YioH tag input ctxt s0 k lower s en mid ev rec bs pl rows n bo arr tx log buf msg fence first ws kb O cell dir floor packet stop owns sel
D Under Nib Sp Pl Bounds Sub U Pair(proj1 Work)Fr Gap Incl Room))as((Post&_) &Placed).
exact(conj Post Placed).
Qed.
End QcgK.
Module QcgL.
Import Qf1 Qcfj Qla Qcec Qd3 Quz QuJ Qbk Qcr Qcft Qb6 QiI QkO Qjt Qee QHf Qar Qb5 Qko Qfa Qes QaJ QbV QbK Qaj QaD QjB Qrs QQ QbO Qab Qai QJ Qfm Qm4 QccD QccT QccE QlX QHx Qid QyH QhD QvA QeN QaR QN Qaq QdC QG Qae Qcfw Qav Qcfu QbTI QbNK QcJh QbUj Qce Qcg8 QwJ QdX Qb8 QaU QbZ8 QjX QcgB QcgC QcgI QceZ Qlz Qms QcN QaA Qdz QbF Qfo QaI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QaA Qh8 QkL QGo QIx QfM Qxl Q9Q Qee Qb6 Qfo QbUa QDN QbEl Qty QiA Qar QY QT Qko QLY Qfa Qes Qan Qn9 QaJ Qap QaF QbK Qaj Qwo QCC QaD Qgv QrR QdE QQ QbS Qab Qku Qai Qao QJ QeI Qac Qah QcKm Qfm QcWh QRr QcKi QcKj QcKY Qid QyH QhD QcWb QvA QcWo QcWp QcWv QcWe QcWx QcL0 QeN Qaa QaI QaR QN SiteTracker QG Qaz Qbv QaQ Qcu.
Import Q7i QcWy Qcbs Qcbu Qcby Qcbz Qcc0 Qcc1 Qm4 Qaq.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Theorem Yip7 op input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(YA,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yad s ev ->(op=244 \/op=250) ->lower<=clock t ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->YfG bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->YaM s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Ycr s bs tx msg fence first((ev,rec)::tail) ->YjO s bs tx msg fence first ev ->Ysk s msg ->Yr3 s bs tx msg fence first ->Ybt s log ->Yf4 s bs pl rows n bo arr tx log builder msg fence first ->let G:=fun u=>Ybs u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yax u in
let sel:=fun p len=>chosen p len/\w2n p+len<=w2n tx in
let R:=Ye4 dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in(forall p len,Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) ->
(forall p len,chosen p len ->owns p len) ->w2n msg+176<=w2n packet ->YbO bs tx log bo arr floor ->YfM chosen s ->Ye4 dir(w2n arr+128)(w2n tx)chosen s ->w2n YG<=w2n bs ->Ygl start YA s ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->let opcode:=Yi(YaA op)in forall h z r,reached YA s opcode h ->Yl h=Yl s ->evaluate(opcode,h)=(r,z) ->Yaf r ->G h ->G z/\Ycl z.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Buf Kind Time Before Buffer After Storage Chain Nest C Log Stack PacketOwner Journal(Floor&Order&Handles)G sel R Sub Pick Room Bounds Clear Cover Sponge Under Nib Sp Pl opcode h z r At E Body Flow Gh.
assert(Incl:forall b len,sel b len ->owns b len)by(intros b len H;exact(Pick b len(proj1 H))).
assert(Ends:forall b len,sel b len ->w2n b+len<=w2n tx)by(intros b len H;exact(proj2 H)).
assert(Clean:YfM sel s)by(intros a b H p len O;exact(Clear a b H p len(proj1 O))).
assert(Rs:R s).
{ destruct Cover as(hp&parts&records&zones&index&H&Seed&C0).
exists hp,parts,records,zones,index;split;[exact H|split;[exact Seed|]].
intros p len O;destruct(C0 p len O)as(P&Lo&Hi);exact(conj(conj P Hi)(conj Lo Hi)). }
pose proof(YtB bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns h s(eq_sym E)Gh)as Gs.
pose proof(Yej s bs tx msg fence first sel owns(proj1(proj1 Gs))Incl)as Owner.
pose proof Bounds as(_&JB&BA&_).
set(frames:=(ev,rec)::tail).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as Tables.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
pose proof(proj1(proj1 X))as Startup.
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&Low&Al&BlockName&Key&Hb).
destruct(Ymz input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Storage)Key)as(_&ws&item&_&Work&_&_&_&Cache&_).
set(O:=fun p size=>sel p size \/Yn0 s frames p size).
set(Inv:=fun q:state 64 HostMemory.HostMemory=>Yjc q bs pl rows n bo arr tx log buf msg fence first ws kb O).
assert(Seed:Inv s).
{ refine(YijR s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Storage _ Owner Clean Ends C ltac:(lia)Cache).
destruct PacketOwner as(own0&Rt&Full).
exists own0;split;[exact Rt|].
intros p r0 I d sz Item;exact(conj(Full ev rec tail Chain p r0 I d sz Item)(Stack ev rec tail Chain p r0 I d sz Item)). }
destruct(YWZ bs pl rows n bo arr tx log buf msg fence first ws kb O s Seed)as(tag&Pin).
destruct(proj2 L)as((fl&Rows) &Child).
destruct(YB6 s fl ev aa ak msg Rows Child)as(W1&W2).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
pose proof(YyM start s lower M(Qav.Yae _ _ _ D)U Pair Site ltac:(lia))as Arena.
destruct(YioJ tag input ctxt s0 k lower s t h z op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb O cell dir floor packet stop owns sel
D Under Nib Sp Pl Bounds Sub At U Pair Run Time Fetch Kind E Body Flow Work Buffer Ms Chain Nest X Buf Arena Incl Room Pin(conj Gh(YnB _ _ _ _ s h E Rs))Tables(conj Floor(conj Order Handles))Child W1 W2)as((Post&_) &Placed).
exact(conj Post Placed).
Qed.
End QcgL.
Module QcgM.
Import Qcft Qb6 QiI QkO Qjt Qee QHf Qar Qb5 Qko Qfa Qes QaJ QbV QbK Qaj QaD QjB Qrs QQ QbO Qab Qai QJ Qfm Qm4 QccD QccT QccE QlX QHx Qid QyH QhD QvA QeN QaR QN Qaq QdC QG Qae Qcfw Qav Qcfu QbTI QbNK QcJh QbUj Qce Qcg8 QwJ QdX Qb8 QaU QbZ8 QjX QcgB QcgC QcgI QceZ Qlz Qms QcN QaA Qdz QbF Qfo QaI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QaA Qh8 QkL QGo QIx QfM Qxl Q9Q Qee Qb6 Qfo QbUa QDN QbEl Qty QiA Qar QY QT Qko QLY Qfa Qes Qan Qn9 QaJ Qap QaF QbK Qaj Qwo QCC QaD Qgv QrR QdE QQ QbS Qab Qku Qai Qao QJ QeI Qac Qah QcKm Qfm QcWh QRr QcKi QcKj QcKY Qid QyH QhD QcWb QvA QcWo QcWp QcWv QcWe QcWx QcL0 QeN Qaa QaI QaR QN SiteTracker QG Qaz Qbv QaQ Qcu.
Import Q7i QcWy Qcbs Qcbu Qcby Qcbz Qcc0 Qcc1 Qm4 Qaq.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Theorem Yip8 input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->evaluate(YA,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yax s ->YcB bs tx msg fence first s ev ->lower<=clock t ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->YfG bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->YaM s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Ycr s bs tx msg fence first((ev,rec)::tail) ->YjO s bs tx msg fence first ev ->Ysk s msg ->Yr3 s bs tx msg fence first ->Ybt s log ->Yf4 s bs pl rows n bo arr tx log builder msg fence first ->let G:=fun u=>Ybs u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yax u in
let sel:=fun p len=>chosen p len/\w2n p+len<=w2n tx in
let R:=Ye4 dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in(forall p len,Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) ->
(forall p len,chosen p len ->owns p len) ->w2n msg+176<=w2n packet ->YbO bs tx log bo arr floor ->YfM chosen s ->Ye4 dir(w2n arr+128)(w2n tx)chosen s ->w2n YG<=w2n bs ->Ygl start YA s ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->forall h z r,reached YA s opcode h ->Yl h=Yl s ->evaluate(opcode,h)=(r,z) ->Yaf r ->G h ->G z/\Ya5 z ev rec.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Links Target Time Before Buffer After Storage Chain Nest C Log Stack PacketOwner Journal(Floor&Order&Handles)G sel R Sub Pick Room Bounds Clear Cover Sponge Under Nib Sp Pl h z r At E Body Flow Gh.
assert(Incl:forall b len,sel b len ->owns b len)by(intros b len H;exact(Pick b len(proj1 H))).
assert(Ends:forall b len,sel b len ->w2n b+len<=w2n tx)by(intros b len H;exact(proj2 H)).
assert(Clean:YfM sel s)by(intros a b H p len O;exact(Clear a b H p len(proj1 O))).
assert(Rs:R s).
{ destruct Cover as(hp&parts&records&zones&index&H&Seed&C0).
exists hp,parts,records,zones,index;split;[exact H|split;[exact Seed|]].
intros p len O;destruct(C0 p len O)as(P&Lo&Hi);exact(conj(conj P Hi)(conj Lo Hi)). }
pose proof(YtB bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns h s(eq_sym E)Gh)as Gs.
pose proof(Yej s bs tx msg fence first sel owns(proj1(proj1 Gs))Incl)as Owner.
pose proof Bounds as(_&JB&BA&_).
set(frames:=(ev,rec)::tail).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as Tables.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
pose proof(proj1(proj1 X))as Startup.
assert(B:Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak s).
{ exact(conj Nest(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj Startup L)Handles))). }
destruct(Links bs tx Bs Ts)as(Fields&Linked&_).
assert(Init:Ybv s bs pl rows n bo arr tx log builder msg fence first)by
exact(conj Tables(conj(proj2(proj2(proj1 Handles)))(conj Fields Linked))).
assert(Cut:lower<=clock(snd(evaluate(YA,s))))by(rewrite Run;exact Time).
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&Low&Al&BlockName&Key&Hb).
destruct(Ymz input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Storage)Key)as(_&ws&item&_&Work&_&_&_&Cache&_).
set(O:=fun p size=>sel p size \/Yn0 s frames p size).
set(Inv:=fun q:state 64 HostMemory.HostMemory=>Yjc q bs pl rows n bo arr tx log buf msg fence first ws kb O).
assert(Seed:Inv s).
{ refine(YijR s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Storage _ Owner Clean Ends C ltac:(lia)Cache).
destruct PacketOwner as(own0&Rt&Full).
exists own0;split;[exact Rt|].
intros p r0 I d sz Item;exact(conj(Full ev rec tail Chain p r0 I d sz Item)(Stack ev rec tail Chain p r0 I d sz Item)). }
set(wide:=fun p len=>owns p len \/O p len).
pose proof(Yij s bs tx msg fence first owns O(proj1(proj1 Gs))(proj1 Seed))as Wide.
assert(Sh:Inv h).
{ refine(YBA s h bs pl rows n bo arr tx log buf msg fence first ws kb O Before After _ Seed).
split;[exact(f_equal(@globals 64 _)E)|split;[exact(f_equal(@memaddrs 64 _)E)|split;[exact(f_equal(@be 64 _)E)|]]].
intros;now rewrite(f_equal(@memory 64 _)E:memory h=memory s). }
pose proof(YtB bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wide s h E(conj(conj Wide(proj2(proj1 Gs)))Links))as WideH.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Body)as Bound.
destruct(YioV input ctxt s0 k kb ws O cell dir floor packet stop wide s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Work Site U Pair Before After Ms Fetch B Target Order Floor Cut Init Journal Startup Under Nib Sp Pl Bounds ltac:(lia)Room(fun p len H=>or_introl(Sub p len H))(fun p len H=>or_intror H)Log(proj1 Seed)ltac:(intros p size Rel;right;exists ev,rec;split;[now left|exact Rel])h z r At E Sh WideH(YnB _ _ _ _ s h E(YOA s dir(w2n arr+128) (w2n tx)sel O(fun p len H=>or_introl H)Rs))
(Yh7 s h ev rec(f_equal(@Yy _)E)Startup)Body Flow ltac:(lia))as(((T&Cat) &Names) &St).
exact(conj(conj(conj(YdY z bs tx msg fence first wide owns(fun p len H=>or_introl H)T)Cat)Names)St).
Qed.
End QcgM.
Module QcgN.
Import Qcfw Qav Qcfu QbTI QbNK QcJh QbUj Qce Qcg8 QwJ QdX Qb8 QaU QbZ8 QjX QcgB QcgC QcgI QceZ Qlz Qms QcN QaA Qdz QbF Qfo QaI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QaA Qh8 QkL QGo QIx QfM Qxl Q9Q Qee Qb6 Qfo QbUa QDN QbEl Qty QiA Qar QY QT Qko QLY Qfa Qes Qan Qn9 QaJ Qap QaF QbK Qaj Qwo QCC QaD Qgv QrR QdE QQ QbS Qab Qku Qai Qao QJ QeI Qac Qah QcKm Qfm QcWh QRr QcKi QcKj QcKY Qid QyH QhD QcWb QvA QcWo QcWp QcWv QcWe QcWx QcL0 QeN Qaa QaI QaR QN SiteTracker QG Qaz Qbv QaQ Qcu.
Import Q7i QcWy Qcbs Qcbu Qcby Qcbz Qcc0 Qcc1 Qm4 Qaq.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Theorem Yip9 input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak frames cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yax s ->YcB bs tx msg fence first s ev ->lower<=clock t ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->YfG bs pl rows n bo arr tx log buf msg fence first s frames ->let G:=fun u=>Ybs u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yax u in
let sel:=fun p len=>chosen p len/\w2n p+len<=w2n tx in
let R:=Ye4 dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in(forall p len,Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) ->
(forall p len,chosen p len ->owns p len) ->w2n msg+176<=w2n packet ->YbO bs tx log bo arr floor ->YfM chosen s ->Ye4 dir(w2n arr+128)(w2n tx)chosen s ->w2n YG<=w2n bs ->Ygl start YA s ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->forall h z r,reached YA s opcode h ->Yl h=Yl s ->evaluate(opcode,h)=(r,z) ->Yaf r ->G h ->G z/\Ya5 z ev rec.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Links Target Time Before Buffer After Storage
G sel R Sub Pick Room Bounds Clear Cover Sponge Under Nib Sp Pl h z r At E Body Flow Gh.
assert(Incl:forall b len,sel b len ->owns b len)by(intros b len H;exact(Pick b len(proj1 H))).
assert(Ends:forall b len,sel b len ->w2n b+len<=w2n tx)by(intros b len H;exact(proj2 H)).
assert(Clean:YfM sel s)by(intros a b H p len O;exact(Clear a b H p len(proj1 O))).
assert(Rs:R s).
{ destruct Cover as(hp&parts&records&zones&index&H&Seed&C).
exists hp,parts,records,zones,index;split;[exact H|split;[exact Seed|]].
intros p len O;destruct(C p len O)as(P&Lo&Hi);exact(conj(conj P Hi)(conj Lo Hi)). }
pose proof(YtB bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns h s(eq_sym E)Gh)as Gs.
pose proof(Yej s bs tx msg fence first sel owns(proj1(proj1 Gs))Incl)as Owner.
pose proof Bounds as(_&JB&BA&_).
assert(Early:w2n(YE bs)+64<=w2n arr+128)by lia.
pose proof X as(St&_).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as(hp&old&fresh&warm&Hp&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
destruct(Yfw input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as(Left&Right).
change(w2n hp<=scratchStart)in Lim.
destruct(Ymz input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Storage)Key)as(Order&ws&item&WS&Work&PW&Loc&Placed&Cache&_).
pose proof(YijG s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Storage Owner Clean Ends ltac:(lia)Cache)as Init.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Body)as Bound.
assert(All:forall p u,reached(Yi guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u Here;pose proof(Yn _ _ _ _ _ _ At Here)as Path.
destruct(Ylm input ctxt s0 k s p u D Site Path)as(b&Hb&Sk).
rewrite(YBN s u _(proj1 Ms)Path),Bs in Hb;injection Hb as<-;exact Sk. }
assert(K:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal(@globals _ _)E:globals h=globals s)).
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev)).
{ rewrite(f_equal(@globals _ _)E:globals h=globals s);exact(proj1(proj1 St)). }
change sourceBase with 2701131776 in Lo.
set(Ix0:=fun u=>Yjc u bs pl rows n bo arr tx log buf msg fence first ws kb sel/\G u/\R u).
enough(Rules:
(forall site f args x body ls rt v y,
(f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage") ->lreach opcode h site x ->YN site f args ->Ix0 x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->lower<=clock y ->Ix0 y/\ (Ya5 x ev rec ->Ya5 y ev rec)) /\Ix0 h).
{ destruct Rules as(Writers&Entry).
destruct(Yiox h z ev bs pl rows n bo arr tx log buf msg fence first kb ws lower r cell dir floor packet stop owns sel
Sub Room Bounds Early
Mh Ev Fr K ltac:(lia)Space ltac:(lia)Order Before Buffer After(fun site x Lex=>All site x(Yac _ _ _ _ Lex))
(fun site f args x body ls rt v y Choice Lex Here Pre En RunY EndY=>proj1(Writers site f args x body ls rt v y Choice Lex Here Pre En RunY EndY))Entry Body Flow ltac:(lia))as(Post&Stack).
split;[exact(proj1(proj2 Post))|].
refine(Stack rec(Yh7 s h ev rec(f_equal(@Yy _)E) (proj1 St))ltac:(lia)ltac:(lia)_).
intros site f args x body ls rt v y Choice Lex Here Pre Live En RunY EndY.
assert(Case:f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage").
{ destruct Choice as[<-|[<-|[<-|[<-|[]]]]];auto. }
exact(proj2(Writers site f args x body ls rt v y Case Lex Here Pre En RunY EndY)Live). }
split.
{ intros site f args x body ls rt v y Choice Lex Here(Pre&Rx&ReadX)En RunY EndY.
pose proof(Yol s h bs pl rows n bo arr tx log builder msg fence first ev aa ak(f_equal(@Yy _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Lh.
pose proof(YcK s h ws item kb bs pl rows n bo arr tx log builder msg fence first E Cache)as Ch.
destruct Choice as[->|[->|Other]].
- split;[|].
2:{ intro Live;destruct(proj1(YhyC h bs pl rows n bo arr tx log builder msg fence first ev kb aa ak ws item
Mh Lh Ev Fr K ltac:(lia)Space Order(fun q u Reach=>All q u(Yac _ _ _ _ Reach))Ch)x site args Lex Here)as(_&_&c&d&Tables).
exact(Yfyr x y bs pl rows n bo arr tx log builder msg fence first ev rec c d args body ls rt v(path_mapped _ _ _ _ Mh(Yac _ _ _ _ Lex))Fr Live Tables(All site x(Yac _ _ _ _ Lex))Order En RunY). }
exact(Yioy h x y bs pl rows n bo arr tx log buf msg fence first ev kb aa ak ws item
sel owns site args body ls rt v cell dir floor packet stop Mh Lh Ev Fr K ltac:(lia)Space Order(fun q u Reach=>All q u(Yac _ _ _ _ Reach))Ch Before Buffer After Lex Here Pre En RunY(fun p len O=>Sub p len(or_introl O))Incl Early Bounds Rx ReadX).
- pose proof(Yvn s bs pl rows n bo arr tx log builder msg fence first(proj1 L)Links ltac:(lia))as Ix.
destruct(YGL s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)as(cm&addr&Ptr&Cell&Safe&Read).
assert(Gas:forall p i,Yj h p i=Yj s p i)by(intros p i;change(Yj(Yl h)p i=Yj s p i);now rewrite E).
destruct(Yi28 h x bs pl rows n bo arr tx log builder msg fence first ev kb aa ak ws item cm addr site args body ls rt
Mh Lh Ev Fr K ltac:(lia)Space Order(fun q u Reach=>All q u(Yac _ _ _ _ Reach))Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)
(YhU s h bs addr E Read)Ch(Yoi s h ws bs E Placed)PW Lex Here En)as(-> &_&Cx&Ready&Arg).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lex)Here En)as Visit.
split.
2:{ intro Live.
refine(YioZ input ctxt s0 k lower s c y bs pl rows n bo arr tx log builder msg fence first addr v ws item kb ev rec
D M(Yae _ _ _ D)Site(Yn _ _ _ _ _ _ At Visit)U Pair Work Bs
ltac:(change(w2n bs<=scratchStart);lia)Fr(Yqw x c ev rec eq_refl Live)_ Cx Ready Arg RunY EndY).
destruct Cx as(_&_&_&height&os&fs&wm&Rm&_).
exists height,os,fs,wm;exact Rm. }
assert(Take:Yjc y bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Yrj c y/\
G y/\R y/\
forall base len watch,sel base len ->w2n(YE bs)+64<=w2n base ->YB base len watch ->memory y watch=memory c watch).
2:{ exact(conj(proj1 Take)(conj(proj1(proj2(proj2 Take)))(proj1(proj2(proj2(proj2 Take)))))). }
refine(Yip4(Yi guestFn_get_storage_original)input ctxt s0 k lower s c y bs pl rows n bo arr tx log buf msg fence first kb addr ws v cell dir floor packet stop owns sel
Sub Incl Room Bounds Buffer ltac:(lia)WS(YtB bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x c eq_refl Rx)
(YnB _ _ _ _ x c eq_refl ReadX)D Site(Yn _ _ _ _ _ _ At Visit)U Pair Work Before After Order Ready Arg ltac:(lia)Space(or_introl eq_refl)RunY _ _).
+rewrite Run;exact Time.
+exact(YBA x c bs pl rows n bo arr tx log buf msg fence first ws kb sel
Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Pre).
- pose proof(Yvn s bs pl rows n bo arr tx log builder msg fence first(proj1 L)Links ltac:(lia))as Ix.
destruct(YGL s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)as(cm&addr&Ptr&Cell&Safe&Read).
assert(Gas:forall p i,Yj h p i=Yj s p i)by(intros p i;change(Yj(Yl h)p i=Yj s p i);now rewrite E).
set(Gd:=(fun a _=>w2n tx+72<=w2n a):row_guard).
assert(Source:Yi2l s bs pl rows n bo arr tx log builder msg fence first Gd/\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log)).
{ destruct Init as(_&it&address&inner& (_&C0) &_&Log&_&Rows&Sep).
destruct(live_cache_unique s ws item ws it(proj1 Cache)(proj1 C0))as(_& ->).
pose proof Rows as(pr& (rn&_&_&Dir&_) &_).
destruct Dir as(hp0&outer&members&_&_&Id& (_& (_&Slot) &_&_&_&_&J&_) &_).
split;[|exact J].
split;[exact(proj1 Storage)|exists ws,item,(n2w 0);split;[exact(proj1 C0)|]].
split;[exact Log|exists first,address,(w2n tx),inner;split].
- apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address);[cbn;auto 8|rewrite<-Id;exact Slot].
- split;[exact Rows|intros q I p width c sz Part;exact(Sep q I p width c sz(or_intror(or_intror Part)))]. }
assert(L0:Yf9 h tx).
{ apply(proj2(Ygw s h tx msg E)).
destruct(Links bs tx Bs Ts)as(_&Marks&_).
split;apply Marks;cbn;tauto. }
assert(Initial:Y6s h bs pl rows n bo arr tx log builder msg fence first kb item Gd).
{ destruct Init as(_&it&address&inner& (_&C0) &_&Log&_&Rows&Sep).
destruct(live_cache_unique s ws item ws it(proj1 Cache)(proj1 C0))as(_& ->).
split;[exact Log|exists first,address,(w2n tx),inner;split].
- pose proof Rows as(pr& (rn&_&_&Dir&_) &_).
destruct Dir as(hp0&outer&members&_&_&Id& (_& (_&Slot) &_) &_).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address);[cbn;auto 8|rewrite<-Id;exact Slot].
- split.
+exact(YcN s h bs pl rows n bo arr tx first log kb address builder msg fence first(w2n tx)inner Before After E(YDf s bs pl rows n bo arr tx first log(n2w 0)kb address builder msg fence first(w2n tx)inner ltac:(lia)Rows)).
+intros q I p width c sz Part;exact(Sep q I p width c sz(or_intror(or_intror Part))). }
assert(Tracked:YA6 h bs pl rows n bo arr tx log builder msg fence first kb(h,addr,Gd)).
{ split.
- split;[exact(YdO s h bs tx E(proj2(proj2 Ix)))|].
destruct Initial as(_&prior&a&lo&inner&OK&Rows&_).
exists prior,a,lo,inner;exact(conj OK Rows).
- split;[exact(Ya4 h h bs tx msg fence first eq_refl)|].
destruct(YfP bs tx msg fence first s h ev E Target)as(p&value&Pm&Cm&KeyAt&_).
rewrite Gas,Ptr in Pm;injection Pm as<-.
rewrite Gas,Cell in Cm;injection Cm as<-;exact KeyAt. }
assert(Cut:lower<=clock(snd(evaluate(YA,s))))by(rewrite Run;exact Time).
destruct Other as[->| ->].
2:{ assert(Warm:Yl3 bs pl rows n bo arr tx log builder msg fence first s).
{ exists ev,rec,aa,ak;exact(conj Fr(conj(YcE s ev rec St)(conj Gap(conj(proj1 St)L)))). }
assert(Core:Yom s)by(exists bs,tx;exact(conj Bs(conj Ts(proj2 Ix)))).
pose proof(Yi2n input ctxt s0 k lower s ev bs pl rows n bo arr tx log builder msg fence first Gd
D Site(proj1(proj1 St))Warm Core Links Target U Pair Cut Ms(proj2 Source) (proj1 Source)h At E kb cm addr K(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell))as Calls.
assert(Track:YA6 x bs pl rows n bo arr tx log builder msg fence first kb(h,addr,Gd)).
{
refine(Yi2H h z ev bs pl rows n bo arr tx log builder msg fence first kb(h,addr,Gd)lower r site x args
Mh Ev Fr K ltac:(lia)Space ltac:(lia)Order Buffer After(fun q u Reach=>All q u(Yac _ _ _ _ Reach))_ Tracked Body ltac:(lia)Lex Here).
intros site0 f0 args0 x0 body0 ls0 rt0 v0 z0 Cases Lex0 Here0 Tx En0 Run0 Low0.
exact(proj1(Calls site0 f0 args0 x0 body0 ls0 rt0 v0 z0 Cases Lex0 Here0 En0 Run0 Low0)Tx). }
destruct(Yiou input ctxt s0 k lower s h x y bs pl rows n bo arr tx log buf msg fence first sel addr kb ws ev cm site args body ls rt v cell dir floor packet stop owns
D Site At U Pair Work ltac:(lia)Mh Fr Ev K ltac:(lia)Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)Lex Here En Sponge Before After Track RunY EndY Pre(fun p len O=>Sub p len(or_introl O))Bounds Under Nib Sp Pl ltac:(lia)Room(Sub _ _(or_intror(conj eq_refl eq_refl)))Incl Rx ReadX)as(RegY&KeepStack).
exact(conj RegY(KeepStack rec)). }
destruct(YiXP input ctxt s0 k lower s h x bs pl rows n bo arr tx log builder msg fence first ev kb aa ak ws item cm addr site args body ls rt Gd
D Site At U Pair Cut Work WS Before After Loc Mh L0 Lh Ev Fr K ltac:(lia)Space Order(fun q u Reach=>All q u(Yac _ _ _ _ Reach))Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)
(YhU s h bs addr E Read)Ch(Yoi s h ws bs E Placed)PW Buffer Initial Tracked Lex Here En)as(-> &Arg&Rem&Ready).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lex)Here En)as Visit.
split.
2:{ intro Live.
destruct Pre as(_&it&address&inner& (_&Cx) &_).
refine(Yiob input ctxt s0 k lower s c y bs pl rows n bo arr tx log builder msg fence first addr v ws it kb ev rec
D M(Yae _ _ _ D)Site(Yn _ _ _ _ _ _ At Visit)U Pair Work Bs
ltac:(change(w2n bs<=scratchStart);lia)Fr(Yqw x c ev rec eq_refl Live)Arg(All site x(Yac _ _ _ _ Lex))Order(YcK x c ws it kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Ready(proj2(YtB bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x c eq_refl Rx))RunY EndY). }
assert(Take:Yjc y bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Yrj c y/\
G y/\R y/\
forall base len watch,sel base len ->w2n(YE bs)+64<=w2n base ->YB base len watch ->memory y watch=memory c watch).
2:{ exact(conj(proj1 Take)(conj(proj1(proj2(proj2 Take)))(proj1(proj2(proj2(proj2 Take)))))). }
refine(Yip4 Yfz input ctxt s0 k lower s c y bs pl rows n bo arr tx log buf msg fence first kb addr ws v cell dir floor packet stop owns sel
Sub Incl Room Bounds Buffer ltac:(lia)WS(YtB bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x c eq_refl Rx)
(YnB _ _ _ _ x c eq_refl ReadX)D Site(Yn _ _ _ _ _ _ At Visit)U Pair Work Before After Order Ready Arg ltac:(lia)Space(or_intror(conj eq_refl(conj Buffer(conj Rem(All site x(Yac _ _ _ _ Lex))))))RunY Cut _).
exact(YBA x c bs pl rows n bo arr tx log buf msg fence first ws kb sel
Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Pre).
}
split;[|exact(conj Gh(YnB _ _ _ _ s h E Rs))].
refine(YBA s h bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After _ Init).
split;[exact(f_equal(@globals 64 _)E)|split;[exact(f_equal(@memaddrs 64 _)E)|split;[exact(f_equal(@be 64 _)E)|]]].
intros;now rewrite(f_equal(@memory 64 _)E:memory h=memory s).
Qed.
End QcgN.
Module QcgO.
Import Qah QaQ QcV4 Qdo QQZ QaA QcTk QEL.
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
Import panLang.
Import QiX Q2F QbHr QT Qa2 Qr8 Qap QbNM QaD QaU QjX QrR QcJz QdE QQ Qa6 Qfb Qab QdT Qao QJ Qfm QcW6 QcW8 QcW9 Qpf Qb53 QN SiteTracker QEL Qaz Qbv.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Example stack_ws:forallb(preserves_key(strlit "ws")7)Y28=true.
Proof. vm_compute;reflexivity. Qed.
Import QoF Qms QcW5 Qceb QceZ QcZq Qlz Qar QcN Qcu Qdz QbF Qae Qad Qac Qaq.
Theorem YipA {F}(h t:state 64 F)bs pl rows n bo arr tx log buf msg fence first ev rec kb a b o
ws cache prior kbuf address lo items addr base cell dir floor packet stop(owns sel:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in
let G:=fun u=>Ybs u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yax u in
let Read:=Ye4 dir(w2n arr+128)(w2n tx)sel(F:=F)in(forall p len,Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) ->w2n msg+176<=w2n packet ->YbO bs tx log bo arr floor ->
(forall p len,sel p len ->owns p len) ->w2n(YE bs)+64<=w2n arr+128 ->G h ->Read h ->let P:=fun x=>YiWX x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base in
w2n kb+32<=w2n ws ->88<=w2n ws ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->Yto bs tx msg cache ->P h ->mapped h ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(Yi guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yak bs tx ->YO7 h rec bs pl rows n bo arr tx log builder msg fence first ev ->
(forall x z site args body ls rt v,lreach(Yi guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->P x ->G x ->Read x ->G z) ->qbb h ev rec h ->evaluate(Yi guestFn_op_sload,h)=(o,t) ->Yaf o ->qbb h ev rec t/\G t.
Proof.
intros builder G Read Sub Room Bounds Incl Early Gh Rh P Floor Low Before Buffer After Loc Init M Links Ev Fr Gap Kb Lo Hi All Order Frames Get Q Run Good.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(Older:forall x y:state 64 F,mapped x ->memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k YiF ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall p,w2n p+8<=scratchStart ->memory y p=memory x p) ->G x ->G y/\(Read x ->Read y)).
{ intros x y Mx D B Keys W Rx.
pose proof(proj1(proj1 Rx))as(hp&os&fs&wm&Ptr&_&Max&BL&TL&MF&Fst&Limit&_).
change(w2n hp<=scratchStart)in Max.
split;[exact(Yi0T bs pl rows n bo arr tx log buf cell dir floor msg fence first packet _ owns x y hp
Mx Owned Room D B Ptr Keys(fun a Bound=>W a(N.le_trans _ _ _ Bound Max))Rx)|].
intro C;refine(YMu dir tx(w2n arr+128)sel x y Mx C _ D B _ _ _).
- intros p H;exists p;split;[unfold Yo;rewrite Keys by(cbn;tauto);exact H|lia].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros p len O _ End q(_&Eq);apply W;lia. }
set(J:=fun x=>P x/\G x/\Read x \/G t).
 
set(I:=fun x:state 64 F=>forall z:state 64 F,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->J z).
assert(Close:forall x,mapped x ->J x ->I x).
{ intros x Mx[(Prior&Rx&C)|Result]z E D B;[left|now right].
destruct(Older x z Mx D B ltac:(intros;now rewrite(f_equal snd E:globals z=globals x))ltac:(intros;now rewrite(f_equal fst E:memory z=memory x))Rx)as(Rz&Cz).
split;[|exact(conj Rz(Cz C))].
refine(YiWZ x z bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base
Before After _ _ _ D B _ Prior).
all:try(intros;now rewrite(f_equal snd E:globals z=globals x)).
intros;now rewrite(f_equal fst E:memory z=memory x). }
assert(End:qbb h ev rec t/\I t).
2:{ destruct End as(Stack&End);destruct(End t eq_refl eq_refl eq_refl)as[(R&Result&_)|Result];exact(conj Stack Result). }
refine(YhzW I h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o
M Links Ev Fr Gap Kb Lo Hi All Order Frames _ _ _(Close h M(or_introl(conj Init(conj Gh Rh))))Q Run Good).
- intros x z E D B H u Eq Dom Byte;exact(H u(eq_trans Eq E)(eq_trans Dom D)(eq_trans Byte B)).
- intros site f args Stack Here x body ls rt r z At(Bank&Previous)En Body Flow.
split;[exact(YVV _ h h ev rec site f args M Fr Gap Stack Here x body ls rt r z At Bank En Body Flow)|].
apply(Close z(YQ _ _ _ _ Body(path_mapped _ _ _ _ M At))).
destruct(Previous x eq_refl eq_refl eq_refl)as[(Prior&Rx&C)|Result];[left|now right].
destruct(YDF _ h x ev rec M Fr site f args Stack Here x body ls rt r z At(conj(proj1(proj1(proj1 Bank)))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(_&Keys&LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
destruct(Older x z(path_mapped _ _ _ _ M At)Dom Byte(fun k I=>Keys k(in_or_app _ _ _(or_intror I)))LowW Rx)as(Rz&Cz).
split;[|exact(conj Rz(Cz C))].
pose proof(path_mapped _ _ _ _ M At)as Mx.
refine(YiWZ x z bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base
Before After _ _ _ Dom Byte LowW Prior).
+intros k' In;apply Keys;apply in_or_app;right;apply in_or_app;now left.
+destruct En as(vs&_&Lookup&_);rewrite(proj1 Mx)in Lookup.
exact(Ybx _ 7 f((proj1(forallb_forall _ _))stack_ws f(YBf f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z r(proj1 Mx)Body).
+intros key In;destruct En as(vs&_&Lookup&_).
rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(Ybx key 7 f((proj1(forallb_forall _ _))Check f(YBf f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z r(proj1 Mx)Body).
- intros x z(site&f&args&body&ls&rt&r&Writer&At&Here&En&Body&Flow)Bank Previous Keys Words.
apply(Close z(YQ _ _ _ _ Body(path_mapped _ _ _ _ M(Yac _ _ _ _ At)))).
destruct(Previous x eq_refl eq_refl eq_refl)as[(Prior&Rx&Cov)|Result];[|now right].
destruct(bool_decide(f=strlit "get_storage"))eqn:Test.
{ apply bool_decide_spec in Test;subst f;right.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeH(strlit "get_storage")=true)by(vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
pose proof(YCh h x z ev rec Fr Gap Keys Words(proj1 Bank)(proj2 Bank))as Bz.
refine(YiWU G h t x z ev rec site args body ls rt o v _ _ M Fr(proj1(proj1(proj1 Bz)))Run Good At Here En Body(Get x z site args body ls rt v At Here En Body Prior Rx Cov)).
- intros u w;apply(YtB bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns).
- intros stmt u w res Check Mu Fr0 St Action Flow0 R.
destruct(Ytj stmt u w ev rec 5 res Check Mu Fr0 St Action Flow0)as(_&K&W).
destruct(evaluate_invariants _ _ _ _ Action)as(D&_&B&_).
exact(proj1(Older u w Mu D B(fun k I=>K k(in_or_app _ _ _(or_intror I)))W R)). }
left;destruct(YiWY h x z bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r
ws cache prior kbuf address lo items addr base Floor Low Before Buffer After M Links Ev Fr Kb Lo Hi All Order Writer At Here En Body Flow Bank Prior ltac:(intros ->;discriminate Test))as(Data&Step).
split;[exact Data|].
exact(YimV bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Sub Room Bounds sel Incl
h x z ev rec kb a b site f args body ls rt r M Links Ev Fr Kb Lo Hi All Order Writer At Here En Body Flow Early
ltac:(intros ->;discriminate Test)Bank Rx Cov).
Qed.
End QcgO.
Module QcgP.
Import Qao QaQ QcV4 Qdo QQZ QaA QcTk QEL.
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
Import panLang.
Import QIx Q2F Q9Q QbN3 QbHr QbNF QDN QiA QY QT QaJ Qap QaD QaU Qet QjX QdE QQ Qa6 Qai QJ Qb8 Qfm QcWA QcW8 QcWK Qaa QN Qaq Qas SiteTracker QG Qaz Qbv.
Import QbZ8.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QcgH Qm4 Qlz QceZ Qdz QcN Qcu QbF Qar QfM Qac QbEl.
Theorem YipB input ctxt s0 k lower sys h bs pl rows n bo arr tx log buf msg fence first ev kb
ws cache prior kbuf address lo items addr base cm cell dir floor packet stop(owns sel:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in
let G:=fun u=>Ybs u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yax u in
let P:=fun x=>YiWX x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys(Yi guestFn_op_sload)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yba start ws ->w2n ws<=w2n bs ->88<=w2n ws ->lower<=clock(snd(evaluate(YA,sys))) ->Yrg ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word addr ->mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
(forall p u,reached(Yi guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yak bs tx ->Yto bs tx msg cache ->w2n(YE bs)+64<=w2n arr+128 ->YbO bs tx log bo arr floor ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->
(forall b len,sel b len ->owns b len) ->YfM sel h ->P h ->forall x z site args body ls rt v,lreach(Yi guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->P x ->G x ->Ye4 dir(w2n arr+128) (w2n tx)sel x ->G z.
Proof.
intros builder G P D start Sys At U Pair Work WS Low Cut Safe Ptr Cell M Ev Fr Kb Fit All Order Loc
Early Bounds Room Sub Incl Clear(_& (_&Ch) &_)x z site args body ls rt v Lex Here En Body(_&Pl&_&Read&_)Rx Covered.
pose proof(proj2(YfyJ h x(fun _=>True)site args(proj1 M)Logic.I
ltac:(unfold YlF;intros;exact Logic.I)Lex Here))as ->.
pose proof(YgVE h x ev cm addr kb M Fr Ev Kb Fit Safe Ptr Cell Lex)as Target.
destruct(Yfyg x addr args body ls rt(Yc2 _ _ _ _(proj1 M)Lex)Target Here En)as(-> &Arg).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lex)Here En)as Hit.
destruct(Yrn x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Pl)as(Place&Prefix).
refine(Yip3 input ctxt s0 k lower sys c z bs pl rows n bo arr tx log buf msg fence first kb addr ws cache v
cell dir floor packet stop owns sel D(All _ _ Hit)Early Bounds Room Low Sys(Yn _ _ _ _ _ _ At Hit)U Pair Work WS Prefix Place Loc Order(YhU x c bs addr eq_refl Read)Arg Sub(YnB _ _ _ _ x c eq_refl Covered)_ Incl(YtB bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x c eq_refl Rx)Body Cut).
intros w q L;destruct(live_cache_unique c ws cache w q(proj1 Prefix)L)as(-> & ->).
exact(Clear ws cache(proj1 Ch)).
Qed.
End QcgP.
Module QcgQ.
Import QaU QaQ QcV4 Qdo QQZ QaA QcTk QEL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QIx Q2F Q9Q Qee QDN Qty QY QT Qag Qko QuH QcKM QUe Qfa Qes Qr8 QaJ Qap QbK Qaj Qa7 Qwo QCC QaD QjX QrR QcJz QdE QQ Qab Qai Qc9 QJ Qb8 Qac Qah Qfm QcWA QcWB QcWL QcL3 QRr Qpf Qaa QN Qaq Qas QG Qaz Qbv Qae Qcu.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Example load_keeps_bs:keeps_key(strlit "bs")Ydm YA=true.
Proof. vm_compute;reflexivity. Qed.
Import Qid QZe QcgO QcgP Qm4 Qlz QcW8 QceZ Qdz QcN QbF Qar Q2F QkO.
Theorem YipC input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log buf msg fence first tail l a b
cell dir floor packet stop(owns sel:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in
let G:=fun u=>Ybs u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yax u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(YA,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->Yad s ev ->YfG bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->Yax s ->YcB bs tx msg fence first s ev ->w2n(YE bs)+64<=w2n log ->YbO bs tx log bo arr floor ->w2n msg+176<=w2n packet ->
(forall p len,Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) ->
(forall p len,sel p len ->owns p len) ->YfM sel s ->Ye4 dir(w2n arr+128) (w2n tx)sel s ->forall g y r,reached YA s(Yi guestFn_op_sload)g ->Yl g=Yl s ->evaluate(Yi guestFn_op_sload,g)=(r,y) ->Yaf r ->G g ->qbb g ev rec y/\G y.
Proof.
intros builder G D start Site Fetch Run X Fr Gap L U P Time Buf(Owner&_&_&address&lo&prior&_&State&Fl&_)Links Target Buffer Bounds Room Sub Incl Clear Cover g y r Hit E Act Flow Init.
pose proof Bounds as(Before&JB&BA&AT&AF).
assert(After:w2n log+YJ<=w2n tx)by lia.
assert(Early:w2n(YE bs)+64<=w2n arr+128)by lia.
destruct(Y91 s bs pl rows n bo arr tx log buf address msg fence first lo prior State Fl)as(items&Rows&_).
destruct(Yi2u input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b D Site L Owner)as(Head&_).
pose proof X as(St&_&Place).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
pose proof(proj1 L)as(hp&old&fresh&warm&Hp&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
destruct(Ymz input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site Owner Key)as(_&ws&cache&WS&Work&Floor&Loc&Placed&Prefix&_).
assert(Pl:Yop s ws cache kb bs pl rows n bo arr tx log builder msg fence first)by exact(conj Placed Prefix).
rewrite Bs in B;injection B as<-.
pose proof(Yfw input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(Yi10 input ctxt s0 k s t ev rec lower D U P Site Run Time St Fr Head)as Cache.
pose proof(Yi0z input ctxt s0 k s t ev rec lower D U P Site Run Time St Cache)as Frames.
assert(Sk:forall p u,reached YA s p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u R.
destruct(Ylm input ctxt s0 k s p u D Site R)as(block&B&K).
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)load_keeps_bs R))in B.
rewrite Bs in B;injection B as<-;exact K. }
assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
pose proof(Yvn s bs pl rows n bo arr tx log builder msg fence first(proj1 L)Links ltac:(lia))as Ix.
destruct(YGL s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)as(cm&addr&Ptr&Cell&Safe&Read).
destruct(Links bs tx Bs Ts)as(_&Marks&_).
assert(Re:Yf9 s tx)by(split;apply Marks;cbn;tauto).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mg.
pose proof(Yol s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)E)
(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rg.
assert(Q:qbb g ev rec g).
{ destruct(Yg6 s s g ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))as((Sg&_) &Bg).
exact(conj(conj Sg(fun _ _=>eq_refl))Bg). }
assert(Kg:FLOOKUP(globals g)(strlit "evm_key_buf")=Some(ValWord kb))by(rewrite(f_equal(@globals _ _)E:globals g=globals s);exact Key).
assert(Sg:forall p u,reached(Yi guestFn_op_sload)g p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(intros p u At;exact(Sk p u(Yn _ _ _ _ _ _ Hit At))).
pose proof(Frames g Hit E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rg)as Fg.
assert(Pg:YiWX g bs pl rows n bo arr tx log builder msg fence first ws cache kb first(n2w 0)address lo items addr hp).
{ refine(conj(YcN s g bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After E Rows)
(conj(Yrn s g ws cache kb bs pl rows n bo arr tx log builder msg fence first E Pl)
(conj(proj2(Ygw s g tx msg E)Re)(conj(YhU s g bs addr E Read)_)))).
exists hp;split;[change(Yo(Yl g)hp);now rewrite E|lia]. }
refine(YipA g y bs pl rows n bo arr tx log buf msg fence first ev rec kb a b r
ws cache first(n2w 0)address lo items addr hp cell dir floor packet stop owns sel Sub Room Bounds Incl Early Init(YnB _ _ _ _ s g E Cover)ltac:(lia)ltac:(lia)Before Buffer After Loc Pg Mg Rg(proj1(proj1(proj1(proj1 Q))))Fr Gap Kg LoK Space Sg Order Fg _ Q Act Flow).
refine(YipB input ctxt s0 k lower s g bs pl rows n bo arr tx log buf msg fence first ev kb
ws cache first(n2w 0)address lo items addr hp cm cell dir floor packet stop owns sel D Site Hit U P Work WS ltac:(lia)_ Safe _ _ Mg(proj1(proj1(proj1(proj1 Q))))Fr Kg _ Sg Order Loc Early Bounds Room Sub Incl(Y9v sel s g E Clear)Pg).
- rewrite Run;exact Time.
- change(Yj(Yl g)ev 112=Word cm);rewrite E;exact Ptr.
- change(Yj(Yl g)cm 32=Word addr);rewrite E;exact Cell.
- change(w2n hp<=scratchStart)in Lim;lia.
Qed.
End QcgQ.
Module QcgR.
Import QT QY QU.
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
Import Qee QbgQ QL9 Qfa Qb0 Qan QaJ Qap QS1 QFy Qaj QgB Qgv Quu QQ QbS Qbk Qab QBm QVS Q6i Qai QJ Qah Q98 QTG QUV Qaa QaR QN Qaq QkC Q7L QG Qad.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcej Qcek Q2b QwJ QaA QbF Qar QcN Qcu QdX QceZ Qms QoF QEL Qaz Qfo Qce QaU Qdz Qac Qb0.
Section Self.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:S=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Theorem YipD input ctxt s0 k lower(h t:S)ev rec r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ygl start(Yi guestFn_op_selfbalance)h ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbO bs tx log bo arr floor ->w2n(YE bs)+59<=w2n tx ->Yaz h ev rec ->YH ev ->w2n rec+104<=w2n ev ->YdR h bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first h ev ->G h ->evaluate(Yi guestFn_op_selfbalance,h)=(r,t) ->Yaf r ->lower<=clock t ->Yaz t ev rec/\G t.
Proof.
intros D start builder U P(out&Init&Path)Nib SpongePl Pl(BL&LB&BA&AT&AF)GapKey St Fr Gap Ix T Rh Body Good Low.
pose proof(Yn _ _ _ _ _ _ Init Path)as Root.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as Mh.
assert(Sponge:w2n YG<=w2n bs)by lia.
assert(Own:owns packet bytes)by(apply Cover;right;auto).
destruct T as(cm&target&Ptr&Name&Key&Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp&_&_&_&_&_&Cap&_&_&_&Fit&CapEnd&_).
change(w2n Yz)with scratchStart in Cap;lia. }
refine(YgnD _ h h t ev cm target r(fun x=>Yaz x ev rec/\G x) (reached_root _ _)Mh Fr Range Ptr Name(fun x Q=>proj1(proj1(proj1 Q)))_ _ _(conj St Rh)Body Good).
- intros x y Eq(Stx&Rx);split.
+change(Yaz(Yl y)ev rec);now rewrite Eq.
+exact(YtB bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x y Eq Rx).
- intros stmt x y o fuel Check Mx(Stx&Rx)Step Flow.
destruct(Ytj stmt x y ev rec fuel o Check Mx Fr(proj1 Stx)Step Flow)as(_&Keys&W).
destruct(evaluate_invariants _ _ _ _ Step)as(Dom&_&Bt&_).
split.
+assert(L:w2n(n2w 0:word 64)+8<=scratchStart)by(vm_compute;discriminate).
destruct(YUL x ev rec _ Fr Gap Stx L)as(Clear&_&Cell).
exact(proj1(Y1Y stmt x y ev rec fuel o _ _ Check Mx Fr Gap Clear Cell Step Flow)).
+pose proof(proj1(proj1 Rx))as(hp&os&fs&wm&H&_&Max&_).
refine(Yi0T bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x y hp
Mx Own Room Dom Bt H _ _ Rx).
*intros i I;apply Keys;apply in_or_app;now right.
*intros p Bound;apply W;exact(N.le_trans _ _ _ Bound Max).
- intros en z v Site(mid&Fee&Eq)Arg Q Get.
pose proof(YiB0 h mid en ev Mh(proj1(proj1 St))Fr Fee Eq)as Outer.
pose proof Outer as(Dom&B&Keys&Words).
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1 Q)))as Ae.
pose proof(YFg ev bs pl rows n bo arr tx log builder msg fence first h en(conj A Ix)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as EnIx.
pose proof EnIx as(_&Live&_&Reads).
pose proof(proj2(YBT h en ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer))as Pass.
pose proof(Ywn bs tx msg fence first en target(Ylu bs tx msg fence first h en target Pass Key)Reads)as Query.
assert(Phase:YGz true en tx target).
{ destruct Query as[[L|H]|[R _]].
- left;right;exact(Yi3u en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(YeX en ev rec(proj1 Q))as(sp&Sp&SpBound&Cap).
pose proof(Ya6 _ _ _ _ _ _ _ _ Site Body Get)as Time.
pose proof(Yn _ _ _ _ _ _ Root Site)as Hit.
pose proof(path_mapped _ _ _ _ Map Hit)as Men.
assert(High:forall x,w2n rec<=w2n x ->memory z x=memory en x)by(intros x X;exact(YIW input ctxt s0 k en z v x sp lower bs pl rows n bo arr tx log builder msg fence first D Hit Live target Phase Arg Sp ltac:(lia)ltac:(lia)U P Get ltac:(lia))).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(Ys7 en z _(proj1 Men)Get _(or_introl eq_refl)).
+exact(Ys7 en z _(proj1 Men)Get _(or_intror(or_introl eq_refl))).
+exact(Ys7 en z _(proj1 Men)Get _(or_intror(or_intror(or_introl eq_refl)))).
+exact(Ys7 en z _(proj1 Men)Get _(or_intror(or_intror(or_intror eq_refl)))).
+pose proof(YKR en z sp v Men Sp Get)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
pose proof(YJy en z ev rec Fr Gap Gk High(proj1 Q))as Stack.
split;[exact Stack|].
assert(O:Ygl start(Yi guestFn_get_account)en).
{ exists out;exact(conj Init(Yn _ _ _ _ _ _ Path Site)). }
destruct(Ylu bs tx msg fence first h en target Pass Key)as[Sep|Created].
+refine(Yimg _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z v target
D U P Nib SpongePl Pl ltac:(lia)ltac:(lia)O Hit Get ltac:(lia)Room Cover Arg _(proj1(proj2 Q))(proj2(proj2 Q))).
intros call dst R L Slot.
exact(Yimi call bs pl rows n bo arr tx log builder msg fence first dst target(Yej call bs tx msg fence first _ owns R(fun p len H=>Cover p len(or_introl H)))L GapKey Slot Sep).
+exact(Yimk input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z v target
D U P Nib SpongePl Pl ltac:(lia)ltac:(lia)O Hit Get ltac:(lia)Room Cover Arg Created(proj1(proj2 Q))(proj2(proj2 Q))).
Qed.
End Self.
End QcgR.
Module QcgS.
Import Qah Qdv QbP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh Qei Qjt QkL QbW4 QW6 QbHS QOZ QbHN Qar Qe0 QU Qkd Qnm Qav Qan QZ Qap QcA Qaj QnW QgB QaU Qbn Qqv QdV QQ QbS QbO QeF Qab Qai Qce QJ QeI Qac Q98 Qcbh Qaa QaR QN QkC QG QEL QxJ Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import Qms Qlz QceX QcN Qcu QoF Qaq Qae.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\
Yax s/\Ye4 dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s/\Ya5 s ev rec.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Lemma account_frame s t:Yl t=Yl s ->Ready s ->Ready t.
Proof.
intros Same(A&St);split.
- exact(warm_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s t Same A).
- exact(Yh7 s t ev rec(f_equal(@Yy _)Same)St).
Qed.
Lemma YipE(s t:S):mapped s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k YiF ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->Ya5 t ev rec ->Ready s ->Ready t.
Proof.
intros M D B Keys W St((Reg&Links&Covered) &_).
pose proof(proj1 Reg)as(hp&os&fs&wm&Ptr&_&Max&BL&TL&MF&Fst&Limit&_).
change(w2n hp<=scratchStart)in Max.
destruct(Yi0T bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s t hp
M Owned Room D B Ptr Keys(fun a Bound=>W a(N.le_trans _ _ _ Bound Max))(conj Reg Links))as(Rt&Lt).
split;[split;[exact Rt|split;[exact Lt|]]|exact St].
pose proof Covered as(h&parts&records&zones&ix&P&Frozen&Areas).
assert(h=hp)by(unfold Yo in Ptr,P;rewrite Ptr in P;now injection P).
subst h.
refine(covered_step dir(w2n arr+128) (w2n tx)owns s t hp hp parts records zones ix
Covered Frozen M Ptr _(N.le_refl _)D B _ _ _).
- unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr.
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros b len Pick a C;apply W.
destruct(Areas b len Pick)as(_&_&End).
unfold YB in C;clear -C End TL MF Fst Limit Max;lia.
Qed.
Lemma YipF stmt s t fuel r:Yeh(effect_function YcH fuel)stmt=true ->mapped s ->YH ev ->evaluate(stmt,s)=(r,t) ->YaX r ->Ready s ->Ready t.
Proof.
intros Static M Fr Run Flow Init.
destruct(Ytj stmt s t ev rec fuel r Static M Fr(proj2 Init)Run Flow)as(St&Keys&W).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(YipE s t M D B(fun k I=>Keys k(in_or_app _ _ _(or_intror I)))W St Init).
Qed.
Lemma account_operand s t:mapped s ->Yln s t ->Ya5 t ev rec ->Ready s ->Ready t.
Proof.
intros M(G&D&B&W);apply(YipE s t M D B);[intros;now rewrite G|exact W].
Qed.
Theorem YipG input ctxt s0 k fb T chg(ext:bool)h t r lower root stack tail l(builder:Qar.builder_region)a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq YxE(panLang.DecCall(if ext then strlit "code" else strlit "a")(YQp ext)(YwP ext)[panLang.Var Local(strlit "addr")]T))))) ->Yeh(effect_function YcH 3)T=true ->
(Yeh(effect_function YcH 2)chg=true/\
keeps_local(strlit "addr")chg=true/\keeps_local(strlit "c")chg=true) ->reached QG.entry_call start fb h ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Ready h ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
(forall en z v aa ak,reached fb h(YA7 ext)en ->reached QG.entry_call start(YA7 ext)en ->lower<=clock z ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(YA7 ext,en)=(Some(panSem.Return v),z) ->Ready en ->Ready z) ->Ready t.
Proof.
intros D start Shape Ct Ch Root BsR TxR MsgR Init Bh Sponge U P Run Good Low Code.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaN _ _ _ N)as((Fr&_&_) &_).
rewrite Shape in Root,Run,Code.
pose proof Run as Run0.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YfgN _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[(Final& (_&Done) &_)|(u1&l1&_&S1&M1&B1& (_&Keep1) &_&_&R1&F1)];[exact(account_operand h t Ms Done(proj1(proj1(proj2(proj2 Final))))Init)|apply(account_frame l1 t F1)].
pose proof(account_operand h u1 Ms Keep1(proj1(proj1(proj2(proj2 B1))))Init)as Rows1.
destruct(YfgQ _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2& (_&Keep2) &_&A2&_&R2&F2);apply(account_frame l2 l1 F2).
pose proof(account_operand u1 u2 M1 Keep2(proj1(proj1(proj2(proj2 B2))))Rows1)as Rows2.
destruct(YfgO _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[(Final& (_&Done) &_)|(u3&l3&c&S3&M3&B3& (_&Keep3) &_&Loc3&R3&F3)];[exact(account_operand u2 l2 M2 Done(proj1(proj1(proj2(proj2 Final))))Rows2)|apply(account_frame l3 l2 F3)].
pose proof(account_operand u2 u3 M2 Keep3(proj1(proj1(proj2(proj2 B3))))Rows2)as Rows3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YkV _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(YipF chg u3 l3 2 _ Cc M3 Fr E Lf Rows3). }
pose proof(YipF chg u3 u4 2 _ Cc M3 Fr E Logic.I Rows3)as Rows4.
pose proof(Ytp u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YqR chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ysr chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeJ _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeJ _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YkV _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YUK u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YxE u4).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya6 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YKG start u4 lower(strlit "c")M0(Yae _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YNr u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&_&Keep5&aa&ak&B5).
assert(Rows5:Ready u5).
{ split;[|exact(proj1(proj1(proj2(proj2 B5))))].
exact(YimQ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
u4 u5 h root stack ev rec tail l builder a b c(strlit "c")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 BsR TxR MsgR(proj1 Rows4)). }
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yh1 _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yh(YwP ext)=Some([(strlit "addr",One)],(YA7 ext,YQp ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YoO(YwP ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(YhT(YwP ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(account_frame last l3 Ft).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Ygc h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
pose proof(Qaa.Yn _ _ _ _ _ _ Root In)as Site.
pose proof(Code en z v aa ak In Site ltac:(lia)Ben Kaddr Body(account_frame u5 en eq_refl Rows5))as HZ.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(YipF T u6 last 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr Tail Lf(account_frame z u6 eq_refl HZ)).
Qed.
End Account.
End QcgS.
Module QcgT.
Import Qce.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qei Qjt QbHS QZI QbZv QbHN Qpi Qar Qe0 QY QU Qav QcA QbK Qaj QnW QaU Qbn Qqv QdV QQ QbS QbO QeF Qab Qai QJ Qac Qcbi Qcbh Qbm Qaa QN QG Qau.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import QcgS Qms Qlz QceX QcN Qcu QoF Qaq Qae.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\
Yax s/\Ye4 dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s/\Ya5 s ev rec.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Theorem YipH input ctxt s0 k q h t r lower root stack tail l(builder:builder_region)a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(copy_prefix q)h ->Yad h ev ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Ready h ->evaluate(copy_prefix q,h)=(r,t) ->Yaf r ->lower<=clock t ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\Ready t \/YzX(copy_prefix q)h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u/\mapped u/\Yad u ev/\Y8 u/\
Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\Ready u/\
Ya u(strlit "addr")(ev+n2w 240)%w/\evaluate(q,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start Root Buf Bh U P BsR TxR MsgR Init Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
destruct(YgWH h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)as[(Done& (K&H) &_)|(u3&l3&c&S3&M3&Buf3&B3& (K3&H3) &A3&C3&R3&F3)].
{ left;exact(conj Done(account_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room h t Ms H(proj1(proj1(proj2(proj2 Done))))Init)). }
pose proof(account_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room h u3 Ms H3(proj1(proj1(proj2(proj2 B3))))Init)as W3.
assert(Ch:Yeh(effect_function YcH 2)Yfe=true/\
keeps_local(strlit "addr")Yfe=true/\keeps_local(strlit "acc")Yfe=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YkV _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ left;split.
2:{ exact(account_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec l3 t F3(YipF bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room Yfe u3 l3 2 _ Cc M3 Fr E Lf W3)). }
apply(Ygc h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YPp h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Yfe 2 _ Cc M3 B3 E Lf). }
pose proof(YipF bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room Yfe u3 u4 2 _ Cc M3 Fr E Logic.I W3)as W4.
pose proof(Ytp u3 u4 h root stack ev rec tail l bs tx msg fence first Yfe 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YqR Yfe u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ysr Yfe u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeJ _(Yfe,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in*;rewrite(YeJ _(Yfe,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YkV _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YfhA u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YGV u4).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya6 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YKG start u4 lower(strlit "acc")M0(Yae _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YNr u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&High5&Keep5&aa&ak&B5).
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
pose proof(proj2(Ysz Yfe u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(Yc5 u4 u5 None _ _ E5)as(p&ls&rt&rv&z&Entry&Body&Eq&_).
exists YGV,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;rewrite<-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[|exact(conj A5(conj R5 F3))].
split;[|exact(proj1(proj1(proj2(proj2 B5))))].
exact(YimQ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
u4 u5 h root stack ev rec tail l builder a b c(strlit "acc")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 BsR TxR MsgR(proj1 W4)).
Qed.
End Account.
End QcgT.
Module QcgU.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qei Qjt QZI Q8z QbVl Qo3 Qpi Qe0 QY QT Qnj Qh7 QbHZ QZ QbK Qye QaU Qgv Qbn Qqv QQ QbO QeF Qi2 Qxn Qab Qao QJ Qbu Qah Qcbi QTG QN QkC Qdv QG Qd3 Qae Qam Qau.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import QcgS Qce QeE Qag QbP Qms Qlz QceX QcN Qcu QoF Qaq Qae.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\
Yax s/\Ye4 dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s/\Ya5 s ev rec.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Lemma YipI(start x t o:S)root stack tail l(builder:Qar.builder_region)a b args ls rt rv:let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=Yh ->reached QG.entry_call start site x ->mapped x ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev ->Y8 x ->QJ.entry_call x(strlit "extend_memory")args Yda ls rt ->evaluate(Yda,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->Ready x ->Ready t.
Proof.
intros site Cs Root M(N& (Xx&Res&Ox) & (_&Links) &Handles)Bf Ba Enter Body.
destruct(YaN _ _ _ N)as((Fe&Gap&_) &_).
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yda u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(Yr0 start u Cs Hit)as(amount&Arg&Small).
destruct(Ypu u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(K:forall k,List.In k Yl2 ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
intros W;refine(YipE bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room x t M Dom Be _ Low(proj1 Sz)W).
intros key I;apply in_app_or in I as[A|[<-|[<-|[]]]].
- exact(K key A).
- refine(Yar(strlit "bal_accounts")Yhr _(Yda,u)(proj1 M)_ _ _ Body);vm_compute;reflexivity.
- refine(Yar(Yag false)Yhr _(Yda,u)(proj1 M)_ _ _ Body);vm_compute;reflexivity.
Qed.
End Account.
End QcgU.
Module QcgV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qei Qjt QZI Q8z QbVl Qo3 Qpi Qe0 QY QT Qnj Qh7 QbHZ QZ QbK Qye QaU Qgv Qbn Qqv QQ QbO QeF Qi2 Qxn Qab Qao QJ Qbu Qah Qcbi QTG QN QkC Qdv QG Qd3 Qae Qam Qau.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import HostMemory.
Import QcgS Qce QbN2 QhC SiteTracker QdN Qbu.
Import Qms Qlz QceX QcN Qcu QoF Qaq Qae.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\
Yax s/\Ye4 dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s/\Ya5 s ev rec.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Context(h:S)(root:word 64)(stack:list(word 64))(tail:list(word 64*word 64))(l:word 64).
Hypothesis Nest:nested_frames root stack((ev,rec)::tail).
Definition copy_end_ready(x:S):=rj_inv h ev rec tail l bs tx msg fence first x/\Yad x ev/\Ready x.
Lemma YipJ(x z:S)args p ls rt r:mapped x ->copy_end_ready x ->copy_span x ev args ->QJ.entry_call x(strlit "buffer_read")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->copy_end_ready z.
Proof.
intros Mx(J&Buf&Cell)Span En Body Flow;pose proof(proj1 Mx)as Cy.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yh(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yi guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs&_&Found&_);pose proof(Yaj _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(Ykm _(YjV 6)(Yi guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(YfPt x z args p ls rt rv ev Cy En Span Buf Body)as(G&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
pose proof Buf as(fp&Fp&Base&Len&Cap).
destruct(YeX x ev rec(proj1(proj1 J)))as(sp&Top&_&Bound).
destruct(proj1(proj1(proj1 J)))as(_&_&_&base&ht&cap&fp0&top&_&_&_&_&_&_&_&T&Fp0&_&Le&_).
rewrite T in Top;injection Top as<-;rewrite Fp0 in Fp;injection Fp as<-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
pose proof(YfhD x z h root stack ev rec tail l bs tx msg fence first Nest J G D B Low High)as Jz.
split;[exact Jz|split].
- refine(YiV x z ev _ _ Buf).
+now rewrite G.
+intros i I;unfold Yj;apply High;unfold YmO in I.
pose proof Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact(YipE bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room x z Mx D B ltac:(intros;now rewrite G)Low(proj1(proj1(proj1 Jz)))Cell).
Qed.
Lemma YipK(x z:S)r:mapped x ->copy_end_ready x ->
(forall site args u,reached copy_guard x site u ->YN site(strlit "buffer_read")args ->Yad u ev ->copy_span u ev args) ->evaluate(Yz2,x)=(r,z) ->Yaf r ->copy_end_ready z.
Proof.
intros M B Span Run Good.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=copy_end_ready).
assert(Move:forall s t,mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E D H(I&Fp&K);pose proof(YUg h s t root stack ev rec tail l bs tx msg fence first Nest E D H I)as It;exact(conj(YUg h s t root stack ev rec tail l bs tx msg fence first Nest E D H I)
(conj(Yem s t ev E Fp)(YipE bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room s t Ms D H ltac:(intros;now rewrite(f_equal snd E:globals t=globals s))ltac:(intros;now rewrite(f_equal fst E:memory t=memory s)) (proj1(proj1(proj1 It)))K))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yeh Allow copy_guard=true)by(vm_compute;reflexivity).
set(Lift:=fun y:S=>exists u,mapped u/\P u/\Yy y=Yy u/\memaddrs y=memaddrs u/\be y=be u).
assert(Shift:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->Lift u ->Lift v).
{ intros u v E D B0(w&Mw&Pw&Ew&Dw&Bw);exists w;rewrite E,D,B0;auto. }
assert(Extract:forall u,Lift u ->P u).
{ intros u(w&Mw&Pw&Ew&Dw&Bw);exact(Move w u Mw Ew Dw Bw Pw). }
assert(Calls:forall site f args,Allow f=true ->YN site f args ->YcF copy_guard x Lift site f args).
{ intros site f args A Here u p ls rt o y At L Entry Body Flow.
destruct(Extract u L)as(I&Fp&K).
unfold Allow in A;apply bool_decide_spec in A;subst f.
pose proof(path_mapped _ _ _ _ M At)as Mu.
exists y;split;[exact(YQ _ _ _ _ Body Mu)|split;[|auto]].
exact(YipJ u y args p ls rt o Mu(conj I(conj Fp K))(Span site args u At Here Fp)Entry Body Flow). }
assert(Guard:forall r t,P x ->evaluate(copy_guard,x)=(r,t) ->YaX r ->P t).
{ intros o t Px E Flow;apply Extract.
exact(Yux copy_guard x Lift Shift Allow Calls M copy_guard Check x o t(reached_root _ _)(ex_intro _ x(conj M(conj Px(conj eq_refl(conj eq_refl eq_refl)))))E Flow). }
destruct(YkV _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- exact(Guard _ _ B E Lf).
- destruct(Guard _ _ B E Logic.I)as(I&Buf&K).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ M S)as My.
assert(CheckPC:Yeh(effect_function YcH 3)copy_pc=true)by(vm_compute;reflexivity).
split;[exact(Ytp y z h root stack ev rec tail l bs tx msg fence first copy_pc 3 r CheckPC My Nest I R Lf)|].
split;[exact(proj2(Ysz copy_pc y z ev rec 3 r CheckPC My Fr(conj(proj1(proj1(proj1 I)))Buf)R Lf))|].
exact(YipF bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room copy_pc y z 3 r CheckPC My Fr R Lf K).
Qed.
End Account.
End QcgV.
Module QcgW.
Import Qces QUU Qcbk Qcn Qdz Qa6 Qaz QwJ Qah Qdv QbP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh Qei Qjt QkL QbW4 QW6 QbHS QOZ QbHN Qar Qe0 QU Qkd Qnm Qav Qan QZ Qap QcA Qaj QnW QgB QaU Qbn Qqv QdV QQ QbS QbO QeF Qab Qai Qce QJ QeI Qac Q98 Qcbh Qaa QaR QN QkC QG QEL QxJ Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import Qms Qlz QceX QcN Qcu QoF Qaq Qae.
Import Qcej QS1 Qg2 Qa2 QaA QbF QdX Qic Qan Qaj QT.
Local Abbreviation getter:=(Yi guestFn_ext_code_of).
Example external_index_key:call_global_check(Yag false)
(enabled(YFr(Yag false)))getter=true.
Proof. vm_compute;reflexivity. Qed.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
Yax s/\Ye4 dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s/\Ya5 s ev rec.
Theorem YipL input ctxt s0 k lower h root stack tail l aa ak en z v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbO bs tx log bo arr floor ->Yak bs tx ->w2n(YE bs)+64<=w2n arr+128 ->Ygl start getter en ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->reached QG.entry_call start getter en ->lower<=clock z ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak en ->Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(getter,en)=(Some(panSem.Return v),z) ->Ready en ->Ready z.
Proof.
intros D start U P Nib Sponge Pl Bounds Order Early O Room Sub Site Time Ben Kaddr Body((Reg&Links&Covered) &St).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Ben as(N&Ien&_&Ix&_).
destruct(YaN _ _ _ N)as((Fr&_&_) &_).
destruct(YeX en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(Yimw bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Sub Room Bounds
input ctxt s0 k en z v lower _ D O U P Time Nib Sponge Pl Early Kaddr Hi Fit Body(conj Reg Links))as(Rz&Lz).
destruct Ix as(RM&Cache&Idx).
pose proof(proj1 Order)as Above.
split;[split;[exact Rz|split;[exact Lz|]]|].
- pose proof Covered as(hp&parts&records&zones&ix&Ptr&Frozen&Areas).
pose proof(proj1 Reg)as(h0&os&fs&wm&H&_&Max&_).
assert(h0=hp)by(unfold Yo in Ptr,H;rewrite Ptr in H;now injection H).
subst h0.
destruct(Yhw getter en z(w2n hp)v(proj1 M)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Body)as(top&End&Grow&_).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
refine(covered_step dir(w2n arr+128) (w2n tx)owns en z hp top parts records zones ix
Covered Frozen M Ptr End Grow Dom Byte _ _ _).
+destruct Frozen as(_& (_&Name&_) &_).
destruct(proj2 Rz)as(? & ? & ? & ? & ? & ? & ? &_& (_&NameZ&_) &_).
now rewrite Name,NameZ.
+exact(YbI _ _(YmU _)_ external_index_key en z _(proj1 M)Body).
+intros b len Pick a C.
destruct(Areas b len Pick)as(Own&Low&_).
pose proof C as(LowA&_).
refine(proj1(history_ext_watch input ctxt s0 k en z v lower bs pl rows n bo arr tx log _ msg fence first _ D
Site U P Time ltac:(lia)RM Cache Idx Order Kaddr Hi Fit Body en a ltac:(lia)_)).
split;[reflexivity|exists owns;split;[exact(proj1 Reg)|split;[lia|exists b,len;auto]]].
- pose proof(Yfgd input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first _ D
Site U P Time ltac:(lia)N Ien RM Cache Idx Order Kaddr Hi Fit Body)as Iz.
exact(proj1(proj1(proj1 Iz))).
Qed.
End Account.
End QcgW.
Module QcgX.
Import QwJ Qah Qdv QbP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh Qei Qjt QkL QbW4 QW6 QbHS QOZ QbHN Qar Qe0 QU Qkd Qnm Qav Qan QZ Qap QcA Qaj QnW QgB QaU Qbn Qqv QdV QQ QbS QbO QeF Qab Qai Qce QJ QeI Qac Q98 Qcbh Qaa QaR QN QkC QG QEL QxJ Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import Qms Qlz QceX QcN Qcu QoF Qaq Qae.
Import Qcej QS1 Qg2 Qa2 QaA QbF QdX Qic Qan Qaj QT.
Local Abbreviation getter:=(Yi guestFn_get_account).
Example getter_index_key:call_global_check(Yag false)
(enabled(YFr(Yag false)))getter=true.
Proof. vm_compute;reflexivity. Qed.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
Yax s/\Ye4 dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s/\Ya5 s ev rec.
Theorem YipM input ctxt s0 k lower h root stack tail l aa ak en z v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->w2n bs<=w2n arr+128 ->Ygl start getter en ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->reached QG.entry_call start getter en ->lower<=clock z ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak en ->Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(getter,en)=(Some(panSem.Return v),z) ->Ready en ->Ready z.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Base O Room Sub Site Time Ben Kaddr Body((Reg&Links&Covered) &St).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Ben as(N&Ien&_&Ix&_).
destruct(YaN _ _ _ N)as((Fr&_&_) &_).
destruct(YeX en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(Yimh getter(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z v _
D U P Nib Sponge Pl Floor Arr O Site Body Time Room Sub Kaddr Hi Fit Reg Links)as(Rz&Lz).
split;[split;[exact Rz|split;[exact Lz|]]|].
- pose proof Covered as(hp&parts&records&zones&ix&Ptr&Frozen&Areas).
pose proof(proj1 Reg)as(h0&os&fs&wm&H&_&Max&_).
assert(h0=hp)by(unfold Yo in Ptr,H;rewrite Ptr in H;now injection H).
subst h0.
destruct(YfaC en z(w2n hp)v(proj1 M) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Body)as(top&End&Grow&_).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
refine(covered_step dir(w2n arr+128) (w2n tx)owns en z hp top parts records zones ix
Covered Frozen M Ptr End Grow Dom Byte _ _ _).
+destruct Frozen as(_& (_&Name&_) &_).
destruct(proj2 Rz)as(? & ? & ? & ? & ? & ? & ? &_& (_&NameZ&_) &_).
now rewrite Name,NameZ.
+exact(YbI _ _(YmU _)_ getter_index_key en z _(proj1 M)Body).
+intros b len Pick a C.
destruct(Areas b len Pick)as(Own&Low&_).
apply(history_getter_tracked input ctxt s0 k en z v lower bs pl rows n bo arr tx log _ msg fence first
D Site U P Body Time ltac:(lia)_(or_introl(or_intror(conj Hi Fit)))Kaddr Ix owns(proj1 Reg)a).
split;[destruct C;lia|exists b,len;auto].
- assert(Key:Yd6 en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(Yf5 en bs tx _(proj2(proj2 Ix))Key)as(Kp&Kb).
pose proof(YNN input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first sp D
Site U P Body Time N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))ltac:(lia)_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
exact(proj1(proj1(proj1 Iz))).
Qed.
End Account.
End QcgX.
Module QcgY.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qjt QZI QbHY QbSJ QbSO QbSP Q8z QbY9 Qar QY QT QU Qkd Qnm Qh7 QUU Qan QZ QbK Qaj QaU Qgv Qqv QjX Q7x QQ QbS Qa6 QbO Qab Qai Qao QJ Qah Qcbi Qcbl Qcbm Qcbk QTG Qbm Qaa QN QG Qd3 Qaz Qam Qau Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import QcgT QcgU QcgV Qce Qar QcgW QUU Qdz Qa6 Qaz QwJ Qah Qdv QbP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh Qei Qjt QkL QbW4 QW6 QbHS QOZ QbHN Qar Qe0 QU Qkd Qnm Qav Qan QZ Qap QcA Qaj QnW QgB QaU Qbn Qqv QdV QQ QbS QbO QeF Qab Qai Qce QJ QeI Qac Q98 Qcbh Qaa QaR QN QkC QG QEL QxJ Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import Qms Qlz QceX QcN Qcu QoF Qaq Qae.
Import Qcej QS1 Qg2 Qa2 QaA QbF QdX Qic Qan Qaj QT QcgX QcgS QbSI.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
Yax s/\Ye4 dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s/\Ya5 s ev rec.
Theorem YipN input ctxt s0 k lower h root stack tail l aa ak fb z0 r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbO bs tx log bo arr floor ->Yak bs tx ->w2n(YE bs)+64<=w2n arr+128 ->Ygl start fb h ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->fb=Yi guestFn_op_extcodecopy ->Yd9 h ->Yad h ev ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak h ->evaluate(fb,h)=(r,z0) ->Yaf r ->lower<=clock z0 ->Ready h ->Ready z0.
Proof.
intros D start U P Nib Sp Pl Bounds Order Early(out&Init&Path)Room Sub ->Copy Buf Bh Run Good Low Rh.
pose proof(Qaa.Yn _ _ _ _ _ _ Init Path)as Root.
set(fb:=Yi guestFn_op_extcodecopy)in*.
set(builder:=BuilderKeyBuffer buf)in*.
assert(Sponge:w2n YG<=w2n bs)by lia.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fn:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
pose proof Bh as(N&_).
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
destruct(YipH bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns ev rec Own Room input ctxt s0 k YxI h z0 r lower root stack tail l builder aa ak
D Root Buf Bh U P B T Fn Rh Run Good Low)as[Done|(Warm&x&last&a1&b1&S&M&Bf&Ba&Bx&WatchX&Addr&Rx&F)].
{ exact(proj2 Done). }
unfold YxI in S,Rx.
destruct(YkV _ h x last _ _ r S Rx)as[(o&E& ->)|(u5&E&S5&R5)].
{ exfalso;exact(Y9A x last o M E Good). }
assert(C:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YBL x).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(Yc5 x u5 None _ _ E)as(p&ls0&rt0&rv&y&Ent&Eval&Frame&Names).
pose proof Ent as(vs0&_&L0&_).
assert(Fn0:FLOOKUP Yh(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yda,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(YipI bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns ev rec Own Room start x y h root stack tail l builder a1 b1 _ ls0 rt0 rv
C Hit M Bx Bf Ba Ent Eval WatchX)as WatchY.
destruct(Y5c start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv
C Hit M Bx Bf Ba Ent Eval)as(By&Bfy&Bay).
pose proof(Ygc h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:Y8 u5)by(unfold Y8,YaK in*;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yem y u5 ev(f_equal(@Yy _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(Yh1 _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(FnCode:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),FnCode in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&fin&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YoO(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(YhT(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ygc h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_&_&_& (RM&CodeCache&Idx) &_).
pose proof(Yn _ _ _ _ _ _ Root In)as CodeSite.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run Body)as Ct.
pose proof(proj1(proj2 Ben))as Jen.
pose proof(Yfgd input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w
D CodeSite U P ltac:(lia)Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as Jz.
pose proof(YgT6 input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w
D CodeSite U P ltac:(lia)Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as HighZ.
assert(Q:qbb h ev rec en)by exact(conj(conj(proj1(proj1 Jen))(proj2(proj2 Jen)))Buf5).
destruct(Yi3Q input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D
CodeSite U P ltac:(lia)Sponge Fr Gap Q RM Idx Order Kaddr(or_introl(conj Hi Fit))Body)as((_&Bz) &_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(Code:YzX fb h ev(strlit "ext_code_of")).
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yi guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;apply HighZ.
rewrite Yq by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
pose proof(account_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns ev rec y en Frame WatchY)as WatchEn.
assert(O:Ygl start(Yi guestFn_ext_code_of)en).
{ exists out;exact(conj Init(Yn _ _ _ _ _ _ Path In)). }
pose proof(YipL bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec
input ctxt s0 k lower h root stack tail l a1 b1 en z v D U P Nib Sp Pl Bounds Order Early O Room Sub
CodeSite ltac:(lia)Ben Kaddr Body WatchEn)as WatchZ.
pose proof(path_mapped _ _ _ _ Ms Root)as Mh.
assert(Span:forall site args w,reached copy_guard u site w ->YN site(strlit "buffer_read")args ->Yad w ev ->copy_span w ev args).
{ intros site args w Here AtCall Bw.
exact(Y66 h ev rec Mh Fr Gap(proj1(proj1(proj1(proj2 Bh))))Buf Copy h eq_refl(Y8E h ev(proj1 Mh)Warm Code)u Next site args w Here AtCall Bw). }
destruct(YipK bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns ev rec Own Room h root stack tail l N u fin r(path_mapped _ _ _ _ Mh Next)
(conj(Yjq z u h root stack ev rec tail l bs tx msg fence first N eq_refl Jz)(conj Bz(account_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns ev rec z u eq_refl WatchZ)))Span Tail Good)as(_&_&Field).
exact(account_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns ev rec fin z0(eq_trans F Ft)Field).
Qed.
End Account.
End QcgY.
Module QcgZ.
Import Qab Qao.
Import panProps.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QU QaJ QaU Qbn QQ Qbk QaE Qcr Qce QJ QaV Qac Q3P QcN Qil QN Qacl Qat Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QfL QcR QcPd Qlc QeX QeZ.
Import asm.
Import extra.
 
Definition Y6Q(n:N):funname*list(exp 64):=match n with|49=>(strlit "op_balance",[]) |59=>(strlit "op_extcodesize",[])
|60=>(strlit "op_extcodecopy",[]) |63=>(strlit "op_extcodehash",[])
|71=>(strlit "op_selfbalance",[]) |84=>(strlit "op_sload",[])
|85=>(strlit "op_sstore",[]) |93=>(strlit "op_tstore",[])
|240=>(strlit "op_create",[]) |241=>(strlit "op_call",[])
|242=>(strlit "op_callcode",[]) |244=>(strlit "op_delegatecall",[])
|245=>(strlit "op_create2",[]) |250=>(strlit "op_staticcall",[])
|255=>(strlit "op_selfdestruct",[])
|_=>(strlit "op_log",[Op asm.Sub[Var Local(strlit "op");panLang.Const(n2w 160)]])end.
Definition YipO(n:N):option(funname*list(exp 64)):=match YfU(n2w n)dispatcher with|Some(_,Some(Seq(panLang.Call(Some(None,None))f args)(panLang.Return _)))=>Some(f,args)
|_=>None end.
Example writer_routes:map YipO Yfr=map(fun n=>Some(Y6Q n))Yfr.
Proof. vm_compute;reflexivity. Qed.
Lemma YipP n:List.In n Yfr ->YipO n=Some(Y6Q n).
Proof.
generalize writer_routes;generalize Yfr as xs.
induction xs as[|a xs IH];[contradiction|].
cbn[map];intros Eq[<-|In];injection Eq as Head Tail;[exact Head|exact(IH Tail In)].
Qed.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let L:=fun s:state 64 F=> (Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s) /\Ycl s.
Definition YWY(s:state 64 F)(byte:word 8)lower:=let entry:=YaZ s(w2w byte)in
let '(f,args):=Y6Q(w2n byte)in
forall ls rt r z,QJ.entry_call entry f args(YnD f)ls rt ->let call:=set_locals ls(dec_clock entry)in
reached YA s(YnD f)call ->evaluate(YnD f,call)=(r,z) ->Yaf r ->lower<=clock z ->L call ->L z.
Lemma handler_leaf s byte lower:mapped s ->List.In(w2n byte)Yfr ->YWY s byte lower ->YiGG bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s byte lower.
Proof.
intros M In Body;unfold YiGG;cbv zeta;set(entry:=YaZ s(w2w byte));intros steps dest fn args ret Route At res z E Flow Cut Live.
pose proof(YipP _ In)as W.
unfold YipO in W;change(n2w(w2n byte):word 64)with(w2w byte:word 64)in W.
rewrite Route in W;destruct dest as[[[d|][h|]]|];try discriminate W.
injection W as W;unfold YWY in Body;rewrite<-W in Body;fold entry in Body.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look in E;[|injection E as<- <-;contradiction].
destruct(clock entry=?0)eqn:Tick in E;[injection E as<- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call entry fn args b ls rt)by(exists vs;auto).
pose proof(YDT _ _ _ _ _ _(proj1(path_mapped _ _ _ _ M At))Enter)as Name;subst b.
set(call:=set_locals ls(dec_clock entry)).
assert(Here:reached YA s(YnD fn)call)by(exact(YbN _ _ _ _ _ _ _ _ _ At(conj eq_refl eq_refl)Enter)).
assert(Start:L call)by(exact(YiGH bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns entry call eq_refl Live)).
fold call in E;destruct(evaluate(YnD fn,call))as[[out|]u]eqn:B in E;[destruct out as[| | | |v|tag exn|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;[injection E as<- <-;contradiction|injection E as<- <-].
eapply(YiGH bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns u);[reflexivity|exact(Body ls rt _ u Enter Here B I Cut Start)].
- injection E as<- <-.
eapply(YiGH bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns u);[reflexivity|exact(Body ls rt _ u Enter Here B Flow Cut Start)].
Qed.
End Driver.
End QcgZ.
Module Qcga.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaA QiX Qei Qbe QbN4 Qwd QOZ QbN2 QDN QbHn QbN1 QbHq QbNW QbHp Qar QY QT Qa2 QAS Qr8 QZ Qap Qh2 QaD QaU Qor QQ Qa6 QB2 Qfb Qab QdT QiF Qce QJ Qah QQZ QcVq QcVp Qdo QhC Qb53 Qaa QN Qaq QvT SiteTracker QG QEL Qaz Qbv Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QceZ Qcea QcN Qcu Qdz QbF Qms Qwh Qb4C Qfo QGZ QGc QaI Qac.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:YbO bs tx log bo arr floor.
Theorem YipQ(start h t:state 64 F)ev rec kb r:let builder:=BuilderKeyBuffer buf in
mapped start ->reached QG.entry_call start(Yi guestFn_op_tstore)h ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n(YE bs)+64<=w2n log ->Ybt h log ->FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->Ya5 h ev rec ->G h ->evaluate(Yi guestFn_op_tstore,h)=(r,t) ->Yaf r ->G t/\Ya5 t ev rec.
Proof.
intros builder M0 Site Fr Gap Kb Low Kgap KeyGap(J&Cap)Sk Order Live Init Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Bounds as(Before&JB&BA&AT&AF).
assert(After:w2n log+YJ<=w2n tx)by lia.
assert(Fit:w2n kb+32<=scratchStart).
{ pose proof(proj1(proj1 Init))as(hp&_&_&_&_&_&Max&Bl&Tl&Fm&Mf&Fh&_).
change(w2n hp<=scratchStart)in Max;lia. }
assert(R:Yao h bs pl rows n bo arr tx log builder msg fence first)by(exact(Yej h bs tx msg fence first _ owns(proj1(proj1 Init)) (fun b len A=>Cover b len(or_introl A)))).
pose proof(YSm h bs pl rows n bo arr tx log builder msg fence first kb Low Kgap)as Apart.
pose proof(YSo h bs pl rows n bo arr tx log builder msg fence first ev kb(YSn h _ _ _ _ _ _ _ _ _ _ _ _ _ R Apart))as Rh.
pose proof(proj1 Live)as Ev.
assert(Owned:owns packet bytes)by(exact(Cover _ _(or_intror(conj eq_refl eq_refl)))).
set(P:=fun x=>G x/\Ya5 x ev rec).
assert(Move:forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B(Rx&Current).
split;[|exact(Yh7 x y ev rec E Current)].
pose proof(proj1(proj1 Rx))as(top&_&_&_&Ptr&_).
refine(Yi0T bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x y top
Mx Owned Room D B Ptr _ _ Rx);intros;injection E as Mem Gl;[now rewrite Gl|now rewrite Mem]. }
refine(Y06(Yi guestFn_op_tstore)h P Move YKE _ M tstore_checked r t(conj Init Live)Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YKE in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yzi f=true \/f=strlit "charge_gas").
{ unfold Ytd in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcH f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Ytu;intros x b ls rt o z At(Rx&Current)En Body Flow.
destruct(YDF _ h x ev rec M Fr site f args Stack Here x b ls rt o z At(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(StackZ&Keys&LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[|exact StackZ].
pose proof(proj1(proj1 Rx))as(top&_&_&_&Ptr&_&Lim&_).
refine(Yi0T bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x z top(path_mapped _ _ _ _ M At)Owned Room D B Ptr(fun k I=>Keys k(List.in_or_app _ _ _(or_intror I)))_ Rx).
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim).
- intros x b ls rt o z At W(vs&A&Lk&_)Body Flow.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Move x z(path_mapped _ _ _ _ M(Yac _ _ _ _ At)) (YbV 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx&Current)En Body Flow.
destruct(Ywr guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold YFz;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(Gl&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split.
+assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Cover;left;left;left;right;right;right;right;right;auto).
pose proof(proj1(proj1 Rx))as(hp&os&fs&warm&H&Al&Max&BL&TL&MF&Fst&Limit&_).
split.
*refine(Yet8 x z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes(w2n bs)
(path_mapped _ _ _ _ M(Yac _ _ _ _ At)) (proj1 Rx)Prefix(N.le_refl _)ltac:(lia)ltac:(lia)_ D B _).
-- intros;now rewrite Gl.
-- intros;apply Words;right;lia.
*assert(show_fence:w2n fence<=w2n hp)by lia. refine(YMZ x z bs tx msg fence first hp hp owns hp 0(w2n bs)
(proj1(proj1 Rx))H _(N.le_refl _) (or_introl(show_fence)) (or_intror eq_refl)_ _ D B(N.le_refl _) (or_intror Prefix)_(proj2 Rx)).
-- unfold Yo;now rewrite Gl.
-- now rewrite Gl.
-- now rewrite Gl.
-- intros;apply Words;right;lia.
+apply(Yfzr x z ev rec Fr Current);[intros k _;now rewrite Gl|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx&Current)En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YeXn h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt
M Rh Ev Fr Kb Fit64 At Here En)as(_&_&Gl).
pose proof(Yc2 _ _ _ _(proj1 M)At)as C.
pose proof(Yfzr x z ev rec Fr Current(YfiV x z args b ls rt o C En Body)
(YfiZ h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow))as End.
assert(Quiet:YeH(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret& ->).
pose proof(QvT.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YeXo)as ->.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ At))as Hit.
split;[|exact End].
refine(YimU bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room Bounds start en z ret
M0(reached_child _ _ _ _ _ _ Hit(QiF.call_child _ _ _ _ _ _ _ Here En))Order KeyGap ltac:(rewrite Gl;exact Sk)So _(YtB bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x en eq_refl Rx)Body).
unfold Ybt;rewrite Gl;exact(conj J Cap).
Qed.
End Driver.
End Qcga.
Module Qup.
Import QcgZ QkO QeZ Qvf Qr6 QuS QrS Qfo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qey QfL QiE Qdb Qar Qb5 Qhr QdY QU Qdz QhU Qan QaJ FrameIterationWork Qba QaF QoG Qa1 QQ QaK Qcg Qai Qcr Qej Qer QdF QJ Qah QtZ QuL Qrf Qov Qms Qqb Qjk Qiu Qsu Qlc Qq0 QuV Qu8 QtC Qj3 QkG QkN QcN Qcb Qct QaR QN QhQ QG Qa8 Qaz Qcu.
Import QtS QeX Qsy Qfr Qra Qdt Qie QrY Qln QuZ QrA Qad Qaj QjD QfP QgR Qbx Qab QT QaI Qrw QqN Qvs QuK Qvq QpM QuF QrT QaD Qsd Qvw QcM Qkq.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Definition YipR(start s:state 64 HostMemory.HostMemory)lower:=
(forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->~Ykn op ->w2n op<>64 ->YHL(w2n op) ->~(w2n op=71/\Ym2 owns a) ->
(forall ev,YF a ev ->Yt1(w2w op)<=Ybj a ev 16/\(Ybj a ev 16=0 ->w2n op=71)) ->Yy a<>Yy s ->evaluate(YA,a)=(None,b) ->lower<=clock b ->YigR bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s a op lower ->L a ->
(List.In(w2n op)Yfr ->forall wide:word 64->N->Prop,(wide=owns \/YNZ a(w2n op) \/List.In(w2n op)Yn2) ->
(forall p len,owns p len ->wide p len) ->YWY bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a op lower)).
Lemma YGl start s lower:mapped s ->YipR start s lower ->YJ4 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower.
Proof.
intros M Supply a b op At Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live Writer wide Why Incl.
exact(handler_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a op lower(path_mapped _ _ _ _ M At)Writer(Supply a b op At Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live Writer wide Why Incl)).
Qed.
End Driver.
End Qup.
Module Qus.
Import QbF Qaa QcgZ QkO QeZ Qvf Qr6 QuS QrS Qfo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qey QfL QiE Qdb Qar Qb5 Qhr QdY QU Qdz QhU Qan QaJ FrameIterationWork Qba QaF QoG Qa1 QQ QaK Qcg Qai Qcr Qej Qer QdF QJ Qah QtZ QuL Qrf Qov Qms Qqb Qjk Qiu Qsu Qlc Qq0 QuV Qu8 QtC Qj3 QkG QkN QcN Qcb Qct QaR QN QhQ QG Qa8 Qaz Qcu.
Import QtS QeX Qsy Qfr Qra Qdt Qie QrY Qln QuZ QrA Qad Qaj QjD QfP QgR Qbx Qab QT QaI Qrw QqN Qvs QuK Qvq QpM QuF QrT QaD Qsd Qvw QcM Qkq.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qko Qwo QCC Qcga Qup QcgZ QGc Qx1 QG Qap Qaz QaD Qac QcR.
Import SourceSemantics.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Definition YipS(start s:state 64 HostMemory.HostMemory)lower:=
(forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->~Ykn op ->w2n op<>64 ->YHL(w2n op) ->~(w2n op=71/\Ym2 owns a) ->
(forall ev,YF a ev ->Yt1(w2w op)<=Ybj a ev 16/\(Ybj a ev 16=0 ->w2n op=71)) ->Yy a<>Yy s ->evaluate(YA,a)=(None,b) ->lower<=clock b ->YigR bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s a op lower ->L a ->
(List.In(w2n op)Yfr ->w2n op<>93 ->forall wide:word 64->N->Prop,(wide=owns \/YNZ a(w2n op) \/List.In(w2n op)Yn2) ->
(forall p len,owns p len ->wide p len) ->YWY bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a op lower)).
Theorem YGn input ctxt s0 k head lower stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver head ->bytes=w2n stop-w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n msg+176<=w2n packet ->YbO bs tx log bo arr floor ->
(forall x,reached driver head Yb7 x ->Ybt x log) ->YipS start head lower ->YipR bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start head lower.
Proof.
intros D start M Root Size Base Room Bounds Journal Other a b op At Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live Writer wide Why Incl.
destruct(N.eq_dec(w2n op)93)as[Byte|Ne].
2:{ exact(Other a b op At Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live Writer Ne wide Why Incl). }
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
destruct Origin as(pre&Past&On&Cut&Same&Hist&_).
pose proof(Journal pre(Yck head pre Past))as Names.
assert(J:Ybt a log)by(unfold Ybt;rewrite(f_equal globals Same:globals a=globals pre);exact Names).
pose proof(proj1(proj1(proj1 Live)))as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yfw input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(Yjv input ctxt s0 k a D Site)as(block&kb&Low&Al&B&Key&Hi).
rewrite Bs in B;injection B as<-.
destruct(Ylm input ctxt s0 k a _ _ D Site(reached_root _ _))as(bs0&B&K0).
rewrite Bs in B;injection B as<-.
assert(Lo:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof(Yy9 input ctxt s0 k a bs tx log D M Site Bs Ts(proj1 J)BT)as KeyGap.
unfold YWY;rewrite Byte;cbn[Y6Q];cbv zeta.
intros ls rt r z Enter Call Run Flow Cost(Reg&ev&rec&Fr&Small&Gap&Stack).
assert(Name:YnD(strlit "op_tstore")=Yi guestFn_op_tstore)by(vm_compute;reflexivity).
rewrite Name in Call,Run.
unfold L,G in*;rewrite Size in Reg|-*.
destruct(YipQ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide(fun p len R=>Incl p len(Base p len R))Room Bounds start _ z ev rec kb r M(Yn _ _ _ _ _ _ Site Call)Fr Gap Key Lo Hi KeyGap J K0 Order Stack Reg Run Flow)as(Result&End).
exact(conj Result(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Small(conj Gap End)))))).
Qed.
End Driver.
End Qus.
Module Qcgb.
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
Import Qwk QbNt QbNu Qwd QKY QVo QY QT QU Qj2 Qfa Qes Qe7 QaJ QZ Qap QaF QbK QaU Qbn Q5K QbDA QbCw QQ QbO Qbk QbS4 QJ Qbu Qac Qah QaS Qil Qaa QN QG Qf9 Qd3 Qau QbS6 QbS7 QbS8 Qae Qad QbS9 QbAa Qce Qe5 Qd2 Qgx QaE Qat Qb0.
Import QaR QbS5 Qcx Qby QbSB BBCopy QcL4.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qab QcBX QHf QbP QeE Qag QfQ QbCv Qd6 Qcr QfO QcZZ QcTn QcL5 QcN QWw Qayc Qcu Qaq.
Local Example log_directory_checks:forallb(entry_ok(strlit "bal_accounts")Yhr)(functions guestAst)=true/\
keeps_key(strlit "bal_accounts")Yhr(Yi guestFn_op_log)=true/\
forallb(entry_ok(Yag false)Yhr)(functions guestAst)=true/\
keeps_key(Yag false)Yhr(Yi guestFn_op_log)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
 
Section Log.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Theorem YipT(start a t:state 64 F)ev rec l nt r:mapped start ->reached QG.entry_call start(Yi guestFn_op_log)a ->Ya a(strlit "ntopics")nt ->w2n nt<=4 ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yaz a ev rec ->YMl(Yl a)ev rec l ->Ycu a ev rec ->Yj a ev 88=panSem.Word l ->YjO a bs tx msg fence first ev ->Yad a ev ->Y8 a ->Yd9 a ->YyO a dir(w2n tx) ->evaluate((Yi guestFn_op_log),a)=(r,t) ->Yaf r ->G a ->G t/\Ycl t.
Proof.
intros M Site Nt Nb Fr Low Gap St Logs Full Slot Res Buf A Copy Limit Call Flow((Group&Catalog) &Links).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof Group as(hp&os&fs&wm&L).
change(YGt a bs tx msg fence first hp os fs wm owns)in L.
pose proof L as(H&Al&Max&BL&TL&MF&Fst&LimitHp&BG&TG&Block&Tx&Warm&Gr&ND&Bounds).
pose proof(YhhL a ev rec l bs tx msg fence first hp owns Full Slot Res Group H)as Storage.
set(Q:=fun c=>w2n c+8<=w2n tx \/YfQf a hp bs tx msg owns c)in*.
pose proof Storage as(data&count&cap&_&Hi&_&_&_&_&_&_&Cells).
assert(Below:forall c,Q c ->w2n c+8<=w2n hp)by(intros c W;exact(proj1(Cells c W))).
pose proof(proj1(proj1 St))as Ev.
destruct(YuL a ev Buf A(Copy ev Ev))as(H32&G64&Gas&AlignLen&_).
assert(Aligned:Ydw a ev)by(eexists;exact(conj H32 AlignLen)).
pose proof(YgEf start a ev rec l nt _ _ hp Q H Hi Below M Site Ma Fr Gap Nt Nb Ev A(Ybp a ev 16)G64 Gas)as Body.
assert(Lf:YaX r)by(destruct r;[exact Flow|contradiction Flow]).
assert(L0:Y3A a ev rec l a).
{ split;[exact(conj St Logs)|].
split;[exact Buf|split;[exact A|split;[intros c _;reflexivity|]]].
split;[exact(conj St Aligned)|apply N.le_refl]. }
assert(Init:log_guard a ev rec l(w2n hp)Q a).
{ split;[exact L0|split;[reflexivity|split;[reflexivity|split;[intros;reflexivity|split;[intros;reflexivity|]]]]].
exists hp;split;[lia|]. split;[apply YgEV|exact Storage]. }
destruct(Body a r t(reached_root _ _)Init Call Lf)as(((Sz&_) &_&Arena&_) &Bs&Ts&Keep&High&top&Le&_&_&_&_&Pt&Lim&_).
destruct Arena as(v&fp&sp& (Hh&_) &_&_&_&_&_&Align&_).
unfold Yo in Pt;rewrite Hh in Pt;injection Pt as<-.
pose proof(proj1 Sz)as Stack.
assert(Span:w2n hp<=w2n v<=w2n Yz)by exact(conj Le Lim).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(Cold:forall c,Yh8 bs tx msg(os++fs)c ->memory t c=memory a c).
{ intros c C;apply Keep;right;exists os,fs,wm;do 4(split;[assumption|]).
destruct C as[B|[T|[Msg|(i&b&n0&I&Seg&Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists i,b,n0;split;[apply in_or_app;now left|auto]. }
split;[|exists ev,rec;auto].
split.
- split.
+apply(Yeyd a t bs tx msg fence first hp v _ Group H Hh Align Span Bs Ts Dom Byte).
intros o f w O F0 W G0 c C;apply Keep;right;exists o,f,w;auto.
+destruct Limit as(h&parts&records&zones&D&Read).
assert(h=hp)by(pose proof(proj1 D)as P;unfold Yo in H,P;rewrite H in P;now injection P).
subst h.
pose proof Catalog as(q&ps&rs&zs&old&fresh&ix&PtrQ&_&_&_&_&_&_&Name&_&_&Ready&_).
assert(q=hp)by(unfold Yo in H,PtrQ;rewrite H in PtrQ;now injection PtrQ).
subst q.
destruct log_directory_checks as(C&K&I&J).
refine(Yidr a t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp v os fs wm(w2n tx)parts records zones ix
Ma Catalog L Cold Hh(proj1 Span)
(Yar _ _ C((Yi guestFn_op_log),a)(proj1 Ma)K _ _ Call)
(Yar _ _ I((Yi guestFn_op_log),a)(proj1 Ma)J _ _ Call)Dom Byte(ex_intro _ hp(conj D(conj Read(conj Name Ready))))_).
intros b len P c Cell;apply Keep;left.
assert(Fit:w2n b+len<=w2n tx)by(destruct P as[P|P];[exact(proj1 Read b len P)|exact(proj2 Read ix Name Ready b len P)]).
unfold YB in Cell;lia.
- exact(YiPr a t bs tx msg fence first hp v os fs wm owns L Cold Hh(proj1 Span)
(eq_trans Bs BG)(eq_trans Ts TG)Dom Byte Links).
Qed.
End Log.
End Qcgb.
Module Qcgc.
Import Qaa Qfa QU QT QfQ QZ QaR QpG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeZ BBCopy QbS8 QbSB Qtv Qbcj Qb6 QHf QY Qgq Qes Qcx QaJ QbV QbK QQ QbO Qab QjN Qzt QJ Qac Qah QcRv Q8q Q0Y QlX QHx QeN Qkk QN QG Qae Qau.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbNt Qtv Qdb QcR Qb0 Qap QaF QfO Qu6 Qcgb QcgZ Qbk.
Import lemmas.
Import asm.
Import list.
Import extra.
Lemma YipU(a:S) (op:word 8)ls rt:mapped a ->160<=w2n op<=164 ->let s:=YaZ a(w2w op)in
QJ.entry_call s(strlit "op_log")
[panLang.Op asm.Sub[Var Local(strlit "op");panLang.Const(n2w 160)]]
(Yi guestFn_op_log)ls rt ->exists nt,Ya(set_locals ls(dec_clock s))(strlit "ntopics")nt/\w2n nt<=4.
Proof.
intros M Range s(vs&Args&Code&_).
assert(Op:Ya s(strlit "op")(n2w(w2n op)))by reflexivity.
set(args:=([panLang.Op asm.Sub[Var Local(strlit "op");panLang.Const(n2w 160)]]:list(exp 64))).
set(topics:=(n2w(w2n op)-n2w 160:word 64)%w).
assert(Tval:w2n topics=(w2n op)-160).
{ unfold topics;rewrite word_sub_w2n;[rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);reflexivity|].
apply WORD_LS;change(160<=w2n(n2w(w2n op):word 64));rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(A:extra.OPT_MMAP(eval s)args=Some[ValWord topics])by(unfold args;cbn[eval extra.OPT_MMAP];rewrite Op;reflexivity).
set(bound:=(FEMPTY|+ (strlit "ntopics",ValWord topics)) :fmap mlstring(panSem.v 64)).
assert(Look:lookup_code Yh(strlit "op_log")[ValWord topics]=Some((Yi guestFn_op_log),(bound,One))).
{ assert(Fn:FLOOKUP Yh(strlit "op_log")=Some([(strlit "ntopics",One)],((Yi guestFn_op_log),One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;assert(B:bool_decide(list.LIST_REL(fun vs:mlstring*shape=>eq(snd vs) ∘ shape_of) [(strlit "ntopics",One)] [ValWord topics])=true)by(apply bool_decide_spec;constructor;[reflexivity|constructor]);rewrite B;reflexivity. }
change(extra.OPT_MMAP(eval s)args=Some vs)in Args;rewrite A in Args;injection Args as<-.
assert(Cs:code s=Yh)by exact(proj1 M). rewrite Cs,Look in Code;injection Code as<- <-.
exists topics;split;[reflexivity|rewrite Tval;lia].
Qed.
Theorem YipV(start pre a:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns(op:word 8)lower:mapped start ->reached QG.entry_call start YA a ->List.In(w2n op)Ym5 ->Yl a=Yl pre ->YbS start pre ->YuE start pre ->Ysk pre msg ->Yr3 pre bs tx msg fence first ->Y8 pre ->Yd9 a ->YyO pre dir(w2n tx) ->YWY bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower.
Proof.
intros M Site In Same(ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_)Full Floor Own Arena Copy Limit.
assert(Chain:YaM pre ev rec tail)by exact(conj(proj1(proj1 X))(conj(proj1(proj2(proj1 X)))Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&Inv) &_).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcE pre ev rec X)as Low.
pose proof(proj2(Yil start pre bs tx msg fence first Full Floor Own)ev rec tail Chain ev rec(or_introl eq_refl))as Res.
assert(Range:160<=w2n op<=164)by(generalize In;generalize(w2n op);clear;intros v H;cbn in H;lia).
assert(Name:Y6Q(w2n op)=(strlit "op_log",
[panLang.Op asm.Sub[Var Local(strlit "op");panLang.Const(n2w 160)]])).
{ destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity. }
unfold YWY;rewrite Name;cbv zeta.
intros ls rt r z Entry Call Run Flow Cost(Reg&_).
assert(Body:YnD(strlit "op_log")=Yi guestFn_op_log)by(vm_compute;reflexivity).
rewrite Body in Entry,Call,Run.
destruct(YipU a op ls rt(path_mapped _ _ _ _ M Site)Range Entry)as(nt&Nt&Small).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Eq:Yl en=Yl pre)by exact Same.
refine(YipT bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start en z ev rec l nt r
M(Yn _ _ _ _ _ _ Site Call)Nt Small Fr Low Gap _ _ _ _(YsI pre en bs tx msg fence first ev Eq Res)_ _ Copy(Yze pre en dir _ Eq Limit)Run Flow Reg).
- change(Yaz(Yl en)ev rec);now rewrite Eq.
- rewrite Eq;exact(Yg1N pre ev rec tail l Fr Inv).
- change(QfQ.Ycu(Yl en)ev rec);rewrite Eq;exact(proj1(proj1(proj2 Inv))).
- change(Yj(Yl en)ev 88=panSem.Word l);rewrite Eq;exact(proj2(proj2(proj2 Inv))).
- change(Yad(Yl en)ev);now rewrite Eq.
- change(Y8(Yl en));now rewrite Eq.
Qed.
End Qcgc.
Module Quv.
Import Qlz Qus Qcgc Qcw Qav Qai QbF Qaa QcgZ QkO QeZ Qvf Qr6 QuS QrS Qfo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qey QfL QiE Qdb Qar Qb5 Qhr QdY QU Qdz QhU Qan QaJ FrameIterationWork Qba QaF QoG Qa1 QQ QaK Qcg Qai Qcr Qej Qer QdF QJ Qah QtZ QuL Qrf Qov Qms Qqb Qjk Qiu Qsu Qlc Qq0 QuV Qu8 QtC Qj3 QkG QkN QcN Qcb Qct QaR QN QhQ QG Qa8 Qaz Qcu.
Import QtS QeX Qsy Qfr Qra Qdt Qie QrY Qln QuZ QrA Qad Qaj QjD QfP QgR Qbx Qab QT QaI Qrw QqN Qvs QuK Qvq QpM QuF QrT QaD Qsd Qvw QcM Qkq.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qko Qwo QCC Qcga Qup QcgZ QGc Qx1 QG Qap Qaz QaD Qac QcR.
Import SourceSemantics.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Definition YipW(start s:state 64 HostMemory.HostMemory)lower:=
(forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->~Ykn op ->w2n op<>64 ->YHL(w2n op) ->~(w2n op=71/\Ym2 owns a) ->
(forall ev,YF a ev ->Yt1(w2w op)<=Ybj a ev 16/\(Ybj a ev 16=0 ->w2n op=71)) ->Yy a<>Yy s ->evaluate(YA,a)=(None,b) ->lower<=clock b ->YigR bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s a op lower ->L a ->
(List.In(w2n op)Yfr ->w2n op<>93 ->~List.In(w2n op)Ym5 ->forall wide:word 64->N->Prop,(wide=owns \/YNZ a(w2n op) \/List.In(w2n op)Yn2) ->
(forall p len,owns p len ->wide p len) ->YWY bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a op lower)).
Theorem YGm input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver head ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->YipW start head lower ->YipS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start head lower.
Proof.
intros D start M Root U P Other a b op At Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live Writer Ne wide Why Incl.
destruct(classic(List.In(w2n op)Ym5))as[InLog|Outside].
2:{ exact(Other a b op At Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live Writer Ne Outside wide Why Incl). }
destruct Origin as(pre&Past&On&Cut&Same&Hist& ((Bank&_) & (Full&Floors&Owner&_) &_) &_&Copy&Limit&_).
pose proof(Ymp start pre Yb7 lower M(Qav.Yae guestAst _ s0 D)U P eq_refl(Yn _ _ _ _ _ _ Root(Yck head pre Past))ltac:(lia))as Arena.
exact(YipV start pre a bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide op lower
M(Yn _ _ _ _ _ _ Root At)InLog Same Bank Full Floors Owner Arena(Copy(or_intror InLog)) (Y5f _ _ _ _ _ Limit)).
Qed.
End Driver.
End Quv.
Module Qcgd.
Import QcgW QUU Qdz Qa6 Qaz QwJ Qah Qdv QbP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh Qei Qjt QkL QbW4 QW6 QbHS QOZ QbHN Qar Qe0 QU Qkd Qnm Qav Qan QZ Qap QcA Qaj QnW QgB QaU Qbn Qqv QdV QQ QbS QbO QeF Qab Qai Qce QJ QeI Qac Q98 Qcbh Qaa QaR QN QkC QG QEL QxJ Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import Qms Qlz QceX QcN Qcu QoF Qaq Qae.
Import Qcej QS1 Qg2 Qa2 QaA QbF QdX Qic Qan Qaj QT QcgX QcgS QbSI.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
Yax s/\Ye4 dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s/\Ya5 s ev rec.
Theorem YipX input ctxt s0 k lower h root stack tail l aa ak fb z r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbO bs tx log bo arr floor ->Yak bs tx ->w2n(YE bs)+64<=w2n arr+128 ->Ygl start fb h ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(fb=Yi guestFn_op_balance \/fb=Yi guestFn_op_extcodehash \/fb=Yi guestFn_op_extcodesize) ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak h ->evaluate(fb,h)=(r,z) ->Yaf r ->lower<=clock z ->Ready h ->Ready z.
Proof.
intros D start U P Nib Sponge Pl Bounds Order Early(out&Init&In)Room Sub Kind Bh Run Good Time Rh.
pose proof(Qaa.Yn _ _ _ _ _ _ Init In)as Visit.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fn:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
pose proof Bounds as(BL&LB&BA&AT&AF).
assert(Core:forall en t v a b,reached fb h(Yi guestFn_get_account)en ->reached QG.entry_call start(Yi guestFn_get_account)en ->lower<=clock t ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b en ->Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(Yi guestFn_get_account,en)=(Some(panSem.Return v),t) ->Ready en ->Ready t).
{ intros en t v a b Site.
refine(YipM bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec
input ctxt s0 k lower h root stack tail l a b en t v D U P Nib Sponge Pl ltac:(lia)ltac:(lia)ltac:(lia)_ Room Sub).
exists out;exact(conj Init(Qaa.Yn _ _ _ _ _ _ In Site)). }
destruct Kind as[->|[->| ->]].
- exact(YipG bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ owns ev rec Own Room
input ctxt s0 k _ YCF Yj7 false h z r lower root stack tail l _ aa ak
D op_balance_shape(proj1 account_tails_checked)YyG Visit B T Fn Rh Bh ltac:(lia)U P Run Good Time Core).
- exact(YipG bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ owns ev rec Own Room
input ctxt s0 k _ Qjt.hash_tail Yj7 false h z r lower root stack tail l _ aa ak
D op_extcodehash_shape(proj2 account_tails_checked)YyG Visit B T Fn Rh Bh ltac:(lia)U P Run Good Time Core).
- refine(YipG bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ owns ev rec Own Room
input ctxt s0 k _ size_tail YBz true h z r lower root stack tail l _ aa ak
D op_extcodesize_shape(proj1 size_checks) (proj2 size_checks)Visit B T Fn Rh Bh ltac:(lia)U P Run Good Time _).
intros en t v a b Site.
refine(YipL bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec
input ctxt s0 k lower h root stack tail l a b en t v D U P Nib Sponge Pl Bounds Order Early _ Room Sub).
exists out;exact(conj Init(Qaa.Yn _ _ _ _ _ _ In Site)).
Qed.
End Account.
End Qcgd.
Module QuI.
Import QcgJ QcgK QcgL Qf1 QcgM Q0Y QjN Qtv QcgN Qid QcgQ Qm4 Quu QcgR Qmq Qee QdB QcgY QbK QgK Qa6 QaU.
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
Import HostMemory.
Import Qgf QfL QiE Qar QU Qdz QdW Qb0 Qes QaJ FrameIterationWork Qba QbV QaF QoG Qa1 QaK QbO Qku Qcr QqQ Qce QJ Qac Qah Qcbo QfO Qcbg Qms Qjk Qiu QlX QcN QiL QN Qaq Qas QG Qa8 Qae Qcu Qad.
Import Qwo Qaz.
Import Qov BBCopy QbK.
Import Qcbr Qm4 Qid Qcc2 Qqu Qee Qmq Qj3 QkG QaA QaR QaD QRr Qx1 Qaj Qcc3 QdY Qhr QhU Qab QQ Qap Qxr QeX Quv Qcgd QwJ Qjt QdX Qan QdV Qlz Qus Qcgc Qcw Qav Qai QbF Qaa QcgZ QkO QeZ Qvf Qr6 QuS QrS Qfo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qey QfL QiE Qdb Qar Qb5 Qhr QdY QU Qdz QhU Qan QaJ FrameIterationWork Qba QaF QoG Qa1 QQ QaK Qcg Qai Qcr Qej Qer QdF QJ Qah QtZ QuL Qrf Qov Qms Qqb Qjk Qiu Qsu Qlc Qq0 QuV Qu8 QtC Qj3 QkG QkN QcN Qcb Qct QaR QN QhQ QG Qa8 Qaz Qcu.
Import QtS QeX Qsy Qfr Qra Qdt Qie QrY Qln QuZ QrA Qad Qaj QjD QfP QgR Qbx Qab QT QaI Qrw QqN Qvs QuK Qvq QpM QuF QrT QaD Qsd Qvw QcM Qkq.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qko Qwo QCC Qcga Qup QcgZ QGc Qx1 QG Qap Qaz QaD Qac QcR.
Import SourceSemantics.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Theorem YGk input ctxt s0 k head lower stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygl start driver head ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbO bs tx log bo arr floor ->bytes=w2n stop-w2n packet ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Yi5 head msg owns ->YipW bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start head lower.
Proof.
intros D start(out&Init&In)U P Nib Sp Pl Bounds Size Room Base Query a b op At Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live Writer Ne Outside wide Why Incl.
assert(Kind:(w2n op=240 \/w2n op=245) \/ (w2n op=241 \/w2n op=242) \/(w2n op=244 \/w2n op=250) \/w2n op=255 \/w2n op=85 \/w2n op=84 \/w2n op=71 \/w2n op=49 \/w2n op=63 \/w2n op=59 \/w2n op=60).
{ clear -Writer Ne Outside.
cbn[Yfr Ym5 List.In]in Writer,Outside.
repeat destruct Writer as[W|Writer];try contradiction;rewrite<-W in*;try contradiction;tauto. }
destruct Origin as(pre&Prefix&On&Cut&Eq&History&Heads&Storage&Copy&Limit&sel&ReadSel&Clear&Pick).
destruct Heads as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) &Targets&Journal).
destruct(YaN _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:Yaz a ev rec)by(change(Yaz(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygb a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya5(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&Jcap).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof(Yic a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaM pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&Xi) &_).
pose proof(Yhq pre a root stack ev rec tail l Nest(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(Yil start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(Yku pre a bs tx msg fence first _(f_equal(@memory 64 _)Eq)
(f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
pose proof Bounds as(BL&LB&BA&AT&AF).
pose proof T as(ptr&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&SizeM&First&Bs&Ts&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
pose proof(Yy9 input ctxt s0 k a bs tx log D M(Yn _ _ _ _ _ _ Init(Yn _ _ _ _ _ _ In At))Bs Ts Jname Fit)as Gap.
assert(Order:Yak bs tx)by(split;[apply YlR|];lia).
assert(Small:scratchStart<=w2n rec).
{ destruct(proj2 Live)as(p0&r0&_&Low&_&_&Cr&_).
rewrite(proj1(proj2(proj1 Entry)))in Cr;now injection Cr as<-. }
assert(Target:Yk0 bs tx msg fence first pre ev).
{ destruct(classic(YsX pre ev rec tail))as[Saved|Fresh].
- exact(Yt5 pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yuj head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre)))
(Yuk head bs msg pre ev rec tail(proj1 Targets)Chain Fresh)). }
destruct Kind as[Paid|Kind].
{ assert(BufA:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
pose proof(Yh5 bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Storage ev rec tail Chain))as Old.
pose proof(proj2(Yil start pre bs tx msg fence first Full Pack Owned)ev rec tail Chain ev rec(or_introl eq_refl))as Log.
assert(Ca:YaM a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0&Cur0&_).
exact(conj Ev0(conj Cur0(Yie pre a ev rec _(f_equal(@memory 64 _)Eq)Spill))). }
pose proof(Yip5(w2n op)input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
root stack ws dir floor packet stop wide sel D(Yn _ _ _ _ _ _ Init(Yn _ _ _ _ _ _ In At))Fetch E Xa Fr Space(proj2 Links)U P
BufA(YfP bs tx msg fence first pre a ev Eq Target)Paid Time Bl Gap End Old
Ca Nest Res(YsI pre a bs tx msg fence first ev Eq Log)
(Yyt pre a msg Eq Pack)(YA0 pre a bs tx msg fence first Eq Owned)
(conj Jname Jcap) (conj Sponge(conj Order Handles))
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))Room Bounds(Y9v sel pre a Eq Clear) (YnB _ _ _ _ pre a Eq ReadSel)Sponge(ex_intro _ out(conj Init(Yn _ _ _ _ _ _ In At)))Nib Sp Pl)as Handler.
unfold YWY;rewrite Size.
destruct Paid as[Q|Q];rewrite Q in Handler|- *;cbn[Y6Q];cbv zeta.
- intros ls rt res z Enter Site Run Good Tz(Reg&_).
assert(Name:YnD(strlit "op_create")=Yi(YaA 240))by(vm_compute;reflexivity).
rewrite Name in Site,Run;exact(Handler _ z res Site eq_refl Run Good Reg).
- intros ls rt res z Enter Site Run Good Tz(Reg&_).
assert(Name:YnD(strlit "op_create2")=Yi(YaA 245))by(vm_compute;reflexivity).
rewrite Name in Site,Run;exact(Handler _ z res Site eq_refl Run Good Reg). }
destruct Kind as[Paid|Kind].
{ assert(BufA:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
pose proof(Yh5 bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Storage ev rec tail Chain))as Old.
pose proof(proj2(Yil start pre bs tx msg fence first Full Pack Owned)ev rec tail Chain ev rec(or_introl eq_refl))as Log.
assert(Ca:YaM a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0&Cur0&_).
exact(conj Ev0(conj Cur0(Yie pre a ev rec _(f_equal(@memory 64 _)Eq)Spill))). }
pose proof(Yip6(w2n op)input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
root stack ws dir floor packet stop wide sel D(Yn _ _ _ _ _ _ Init(Yn _ _ _ _ _ _ In At))Fetch E Xa Fr Space(proj2 Links)U P
BufA(YfP bs tx msg fence first pre a ev Eq Target)Paid Time Bl Gap End Old
Ca Nest Res(YsI pre a bs tx msg fence first ev Eq Log)
(Yyt pre a msg Eq Pack)(YA0 pre a bs tx msg fence first Eq Owned)
(conj Jname Jcap) (conj Sponge(conj Order Handles))
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))Room Bounds(Y9v sel pre a Eq Clear) (YnB _ _ _ _ pre a Eq ReadSel)Sponge(ex_intro _ out(conj Init(Yn _ _ _ _ _ _ In At)))Nib Sp Pl)as Handler.
unfold YWY;rewrite Size.
destruct Paid as[Q|Q];rewrite Q in Handler|- *;cbn[Y6Q];cbv zeta.
- intros ls rt res z Enter Site Run Good Tz(Reg&_).
assert(Name:YnD(strlit "op_call")=Yi(YaA 241))by(vm_compute;reflexivity).
rewrite Name in Site,Run;exact(Handler _ z res Site eq_refl Run Good Reg).
- intros ls rt res z Enter Site Run Good Tz(Reg&_).
assert(Name:YnD(strlit "op_callcode")=Yi(YaA 242))by(vm_compute;reflexivity).
rewrite Name in Site,Run;exact(Handler _ z res Site eq_refl Run Good Reg). }
destruct Kind as[Quiet|Kind].
{ assert(BufA:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
pose proof(Yh5 bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Storage ev rec tail Chain))as Old.
pose proof(proj2(Yil start pre bs tx msg fence first Full Pack Owned)ev rec tail Chain ev rec(or_introl eq_refl))as Log.
assert(Ca:YaM a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0&Cur0&_).
exact(conj Ev0(conj Cur0(Yie pre a ev rec _(f_equal(@memory 64 _)Eq)Spill))). }
pose proof(Yip7(w2n op)input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
root stack ws dir floor packet stop wide sel D(Yn _ _ _ _ _ _ Init(Yn _ _ _ _ _ _ In At))Fetch E Xa Fr Space(proj2 Links)U P
BufA Quiet Time Bl Gap End Old
Ca Nest Res(YsI pre a bs tx msg fence first ev Eq Log)
(Yyt pre a msg Eq Pack)(YA0 pre a bs tx msg fence first Eq Owned)
(conj Jname Jcap) (conj Sponge(conj Order Handles))
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))Room Bounds(Y9v sel pre a Eq Clear) (YnB _ _ _ _ pre a Eq ReadSel)Sponge(ex_intro _ out(conj Init(Yn _ _ _ _ _ _ In At)))Nib Sp Pl)as Handler.
unfold YWY;rewrite Size.
destruct Quiet as[Q|Q];rewrite Q in Handler|- *;cbn[Y6Q];cbv zeta.
- intros ls rt res z Enter Site Run Good Tz(Reg&_).
assert(Name:YnD(strlit "op_delegatecall")=Yi(YaA 244))by(vm_compute;reflexivity).
rewrite Name in Site,Run;exact(Handler _ z res Site eq_refl Run Good Reg).
- intros ls rt res z Enter Site Run Good Tz(Reg&_).
assert(Name:YnD(strlit "op_staticcall")=Yi(YaA 250))by(vm_compute;reflexivity).
rewrite Name in Site,Run;exact(Handler _ z res Site eq_refl Run Good Reg). }
destruct Kind as[IsDestruct|Kind].
{ assert(Fetch255:eval a Yaq=Some(ValWord(n2w 255)))by(unfold w2w in Fetch;now rewrite IsDestruct in Fetch).
pose proof(Yh5 bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Storage ev rec tail Chain))as Old.
pose proof(proj2(Yil start pre bs tx msg fence first Full Pack Owned)ev rec tail Chain ev rec(or_introl eq_refl))as Log.
assert(Ca:YaM a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0&Cur0&_).
exact(conj Ev0(conj Cur0(Yie pre a ev rec _(f_equal(@memory 64 _)Eq)Spill))). }
unfold YWY;rewrite IsDestruct;cbn[Y6Q];cbv zeta.
intros ls rt res z Enter Site Run Good Tz(Reg&_).
pose(call:=set_locals ls(dec_clock(YaZ a(w2w op)))).
assert(Name:YnD(strlit "op_selfdestruct")=Yi guestFn_op_selfdestruct)by(vm_compute;reflexivity).
rewrite Name in Site,Run.
rewrite Size in Reg.
destruct(Yip8 input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
root stack ws dir floor packet stop wide sel D(Yn _ _ _ _ _ _ Init(Yn _ _ _ _ _ _ In At))Fetch255 E Xa Fr Space(proj2 Links)U P(proj2(proj1 Live)) (YfP bs tx msg fence first pre a ev Eq Target)Time Bl Gap End Old
Ca Nest Res(YsI pre a bs tx msg fence first ev Eq Log)
(Yyt pre a msg Eq Pack)(YA0 pre a bs tx msg fence first Eq Owned)
(conj Jname Jcap) (conj Sponge(conj Order Handles))
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))Room Bounds(Y9v sel pre a Eq Clear) (YnB _ _ _ _ pre a Eq ReadSel)Sponge(ex_intro _ out(conj Init(Yn _ _ _ _ _ _ In At)))Nib Sp Pl
call z res Site eq_refl Run Good Reg)as(Rz&Stack).
rewrite<-Size in Rz.
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space Stack)))]. }
destruct Kind as[IsStore|[IsSload|[Self|Kind]]].
{ assert(Fetch85:eval a Yaq=Some(ValWord(n2w 85)))by(unfold w2w in Fetch;now rewrite IsStore in Fetch).
pose proof(Yh5 bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Storage ev rec tail Chain))as Old.
unfold YWY;rewrite IsStore;cbn[Y6Q];cbv zeta.
intros ls rt res z Enter Site Run Good Tz(Reg&_).
pose(call:=set_locals ls(dec_clock(YaZ a(w2w op)))).
assert(Name:YnD(strlit "op_sstore")=Yi guestFn_op_sstore)by(vm_compute;reflexivity).
rewrite Name in Site,Run.
rewrite Size in Reg.
destruct(Yip9 input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak((ev,rec)::tail)ws dir floor packet stop wide sel D(Yn _ _ _ _ _ _ Init(Yn _ _ _ _ _ _ In At))Fetch85 E Xa Fr Space(proj2 Links)U P(proj2(proj1 Live)) (YfP bs tx msg fence first pre a ev Eq Target)Time Bl Gap End Old(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))Room Bounds(Y9v sel pre a Eq Clear) (YnB _ _ _ _ pre a Eq ReadSel)Sponge(ex_intro _ out(conj Init(Yn _ _ _ _ _ _ In At)))Nib Sp Pl
call z res Site eq_refl Run Good Reg)as(Rz&Stack).
rewrite<-Size in Rz.
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space Stack)))]. }
{ assert(Fetch84:eval a Yaq=Some(ValWord(n2w 84)))by(unfold w2w in Fetch;now rewrite IsSload in Fetch).
pose proof(Yh5 bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Storage ev rec tail Chain))as Old.
assert(BufA:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
unfold YWY;rewrite IsSload;cbn[Y6Q];cbv zeta.
intros ls rt res z Enter Site Run Good Tz(Reg&_).
pose(call:=set_locals ls(dec_clock(YaZ a(w2w op)))).
assert(Name:YnD(strlit "op_sload")=Yi guestFn_op_sload)by(vm_compute;reflexivity).
rewrite Name in Site,Run.
rewrite Size in Reg|-*.
destruct(YipC input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
ws dir floor packet stop wide sel D(Yn _ _ _ _ _ _ Init(Yn _ _ _ _ _ _ In At))Fetch84 E Xa Fr Space(proj2 Links)U P Time BufA Old(proj2(proj1 Live)) (YfP bs tx msg fence first pre a ev Eq Target)Gap Bounds Room(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))
(Y9v sel pre a Eq Clear) (YnB _ _ _ _ pre a Eq ReadSel)call z res Site eq_refl Run Good Reg)as(St&Rz).
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space(proj1(proj1(proj1 St))))) )]. }
{ unfold YWY;rewrite Self;cbn[Y6Q];cbv zeta.
intros ls rt res z Enter Site Run Good Tz(Reg&_).
pose(call:=set_locals ls(dec_clock(YaZ a(w2w op)))).
assert(Name:YnD(strlit "op_selfbalance")=Yi guestFn_op_selfbalance)by(vm_compute;reflexivity).
rewrite Name in Site,Run.
rewrite Size in Reg|-*.
assert(O:Ygl start(Yi guestFn_op_selfbalance)call).
{ exists out;exact(conj Init(Yn _ _ _ _ _ _ In(Yn _ _ _ _ _ _ At Site))). }
destruct(YipD bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide(fun p len R=>Incl p len(Base p len R))Room input ctxt s0 k lower call z ev rec res
D U P O Nib Sp Pl Bounds ltac:(lia)Entry Fr Space(Yfp a call _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(proj1 Handles))
(YfP bs tx msg fence first pre call ev Eq Target)Reg Run Good Tz)as(St&Rz).
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space(proj1 St))))]. }
assert(Whole:forall f,(YnD f=Yi guestFn_op_balance \/YnD f=Yi guestFn_op_extcodehash \/YnD f=Yi guestFn_op_extcodesize) \/ (YnD f=Yi guestFn_op_extcodecopy/\w2n op=60) ->forall ls rt r z,QJ.entry_call(YaZ a(w2w op))f nil(YnD f)ls rt ->let call:=set_locals ls(dec_clock(YaZ a(w2w op)))in
reached YA a(YnD f)call ->evaluate(YnD f,call)=(r,z) ->Yaf r ->lower<=clock z ->
(Ybs call bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet bytes/\Yax call) /\Ycl call ->
(Ybs z bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet bytes/\Yax z) /\Ycl z).
{ intros f Body ls rt res z Enter call Site Run Good Tz((Reg&Cl) &_).
assert(Ba:Ycd a root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak a)by exact(conj Nest(conj(conj Xa(conj Res(fun _ _=>eq_refl)))(conj(conj(proj1 Entry)(proj2 Links))Handles))).
destruct(Ygc a a call root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak eq_refl Ba)as(_& (Xc&Rc&_) &LF&Ic).
assert(Bc:Ycd call root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak call)by exact(conj Nest(conj(conj Xc(conj Rc(fun _ _=>eq_refl)))(conj LF Ic))).
rewrite Size in Reg|-*.
pose proof(YnB dir _ _ _ pre call Eq Limit)as Read.
assert(O:Ygl start(YnD f)call).
{ exists out;exact(conj Init(Yn _ _ _ _ _ _ In(Yn _ _ _ _ _ _ At Site))). }
destruct Body as[Body|(Body&Byte)].
- destruct(YipX bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide ev rec
input ctxt s0 k lower call root stack tail l aa ak(YnD f)z res D U P Nib Sp Pl Bounds Order ltac:(lia)O Room(fun x len R=>Incl x len(Base x len R))Body Bc Run Good Tz(conj(conj Reg(conj Cl(YOA call dir _ _ _ wide Incl Read)))(proj1(proj1 Xc))))as((Rz&Cz&_) &St).
split;[exact(conj Rz Cz)|exists ev,rec;exact(conj Fr(conj Small(conj Space St)))].
- assert(BufC:Yad call ev)by(change(Yad(Yl a)ev);now rewrite Eq).
assert(CopyC:Yd9 call)by(exact(Copy(or_introl Byte))).
destruct(YipN bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide ev rec
input ctxt s0 k lower call root stack tail l aa ak(YnD f)z res D U P Nib Sp Pl Bounds Order ltac:(lia)O Room(fun x len R=>Incl x len(Base x len R))Body CopyC BufC Bc Run Good Tz(conj(conj Reg(conj Cl(YOA call dir _ _ _ wide Incl Read)))(proj1(proj1 Xc))))as((Rz&Cz&_) &St).
split;[exact(conj Rz Cz)|exists ev,rec;exact(conj Fr(conj Small(conj Space St)))]. }
unfold YWY;destruct Kind as[Byte|[Byte|[Byte|Byte]]];rewrite Byte;cbn[Y6Q];cbv zeta.
- apply(Whole(strlit "op_balance"));left;left;vm_compute;reflexivity.
- apply(Whole(strlit "op_extcodehash"));left;right;left;vm_compute;reflexivity.
- apply(Whole(strlit "op_extcodesize"));left;right;right;vm_compute;reflexivity.
- apply(Whole(strlit "op_extcodecopy"));right;split;[vm_compute;reflexivity|exact Byte].
Qed.
End Driver.
Lemma Y7q {F}(head:state 64 F)msg(small large:word 64->N->Prop):Yi5 head msg small ->(forall b len,small b len ->large b len) ->Yi5 head msg large.
Proof.
intros Root Ext key K;destruct(Root key K)as(Fit&Query).
split;[exact Fit|intros a W].
destruct(Query a W)as(p&len&R&C);exists p,len;exact(conj(Ext p len R)C).
Qed.
End QuI.
Module Qcge.
Import Q6v Qc8R QiN QMH Qb8x QmF QaH QNT Qcj Qaq QfO QAM QDu Q8p Qsj QbA QMV QO2 Qdo QZ QX2 Q9y QBa Q9x QSh QDd Qa3 QAx QgV Qu6 QIk QaR.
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
Import QaA QcI Qpp Qxf QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QgT QfG Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qaq Qas QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QfJ QsS Qck QbN QEI Qae Qea QdX QE4 Q9z Q5l QUt QU8 Q3E Qij Qag Qaf Qaa Qaj QQ Qa9 QY Qvv Qkm QaQ Qbd Q9G QCJ QeT.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Lemma YipY(sys:S)bs tx arr low:YhcF sys bs low ->YiiC sys bs tx arr(fun q=>forall c len,YZ q c len ->w2n low<=w2n c).
Proof.
intros(bw&Name&Term)z h0 previous prior oldTx oldOwn Top Limit Inners Slot Dom Byte Keep q I Width Ready Hit Clear c len Seg.
destruct Top as(_&_&_&_&_&Rows&_&Good&_).
destruct(Yzr _ _ _ Rows(Build_record_table 32 20 24 32)ltac:(cbn;tauto))as(br&Ib& (_&Field) &_).
change(Yj z bs 32=panSem.Word(Yx br))in Field.
rewrite Slot,Field in Name;injection Name as<-.
pose proof(Keep br(in_or_app _ _ _(or_introl Ib))(Good br Ib))as Same.
assert(Live:YaB sys h0 br).
{ destruct(Good br Ib)as(Base&Key&Stride&Contents).
refine(conj Base(conj Key(conj Stride _))).
exact(YfL z sys h0 h0 _ _ _(table_lanes br)_ Contents(N.le_refl _)Key eq_refl Dom Byte Same). }
destruct(Y3L sys z h0 br _ _ Live Term(eq_sym Dom)
(fun b n a Sg InCell=>eq_sym(Same b n a Sg InCell)))as(ns&nx& (_&Nodes) & (_&Next) &Values).
destruct Hit as(tab&ns0&nx0&i&Row& (_&Nodes0) & (_&Next0) &It&Leaf&Value).
rewrite Field in Row;injection Row as<-.
rewrite Nodes in Nodes0;injection Nodes0 as<-.
rewrite Next in Next0;injection Next0 as<-.
exact(N.le_trans _ _ _(Values i _ It Leaf Value)
(Yt4 z h0 q c len(YaQ z h0 q Ready)Seg)).
Qed.
End Qcge.
Module Qcgf.
Import Q6v Q2t Qcge QMH QfO QAM QDu Q8p Qsj QbA QMV QO2 Qdo QZ QX2 Q9y QBa Q9x QSh QDd Qa3 QAx QgV Qu6 QIk QaR.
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
Import QaA QcI Qpp Qxf QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QgT QfG Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qaq Qas QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QfJ QsS Qck QbN QEI Qae Qea QdX QE4 Q9z Q5l QUt QU8 Q3E Qij Qag Qaf Qaa Qaj QQ Qa9 QY Qvv Qkm QaQ Qbd Q9G QCJ QeT.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
End Qcgf.
Module Qcgg.
Import Qae.
Import Base Classical.
Import words.
Import panSem.
Import HostMemory.
Import QX2 QU8 QNT Qcj Qas QY QaH Qls Qmm Q8A Qkm QZ.
Open Scope N_scope.
 
Lemma YipZ(s sys:state 64 HostMemory.HostMemory)bs hp tx:Yih7 s sys bs hp ->Yo sys tx ->w2n hp<=w2n tx ->exists bound,Yih sys(YcS(YPL bound)) /\
forall q,Yzz s bs(Yx q) ->YaB s hp q ->forall c len,YZ q c len ->w2n bound<=w2n c.
Proof.
intros(bound&dir& (_&bw&Slot&ns&nx& (_&Nodes) & (_&Next) &Values) &Low&Reads)H Le.
exists bound;split.
- refine(Yien sys dir bound Reads _).
intros p P;unfold Yo in H,P;rewrite H in P;injection P as<-;lia.
- intros q(tab&ns0&nx0&i&Row& (_&Nodes0) & (_&Next0) &It&Leaf&Value)Ready c len Seg.
rewrite Slot in Row;injection Row as<-.
rewrite Nodes in Nodes0;injection Nodes0 as<-.
rewrite Next in Next0;injection Next0 as<-.
exact(N.le_trans _ _ _(Values i _ It Leaf Value)
(Yt4 s hp q c len(YaQ s hp q Ready)Seg)).
Qed.
End Qcgg.
Module Qcgh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import HostMemory.
Import QaA Qb6 Qar QbF Qbp3 QAM Qbp9 QFP Qac QjH Qep QiI QaR Qas.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Theorem Yipa(x tailfin before b:S)bs pl rows n bo arr tx log buf msg fence first packet stop(extra:word 64->N->Prop)c len:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
Y7 x bs tx msg fence first(fun p k=>owns p k \/extra p k) ->Yb8 x tailfin bs tx msg fence first ->memaddrs before=memaddrs tailfin ->be before=be tailfin ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) ->
(forall k,List.In k Yrf ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k) ->Yl b=Yl before ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->extra c len ->Y7 b bs tx msg fence first(fun p k=>owns p k \/(p=c/\k=len)).
Proof.
intros owns Live Pass Db Bb Keep Keys Frame Room Size Seg.
set(ext:=fun p k=>owns p k \/extra p k).
pose proof(Pass ext Live)as T.
pose proof T as(h&os&fs&ws&H&A&Max&BL&TL&MF&_).
assert(Own:ext packet(w2n stop-w2n packet))by(left;right;auto).
pose proof(Yh4D tailfin before bs tx msg fence first ext packet _ T Own
ltac:(lia)ltac:(lia)ltac:(lia)Room ltac:(pose proof(w2n_lt stop);lia)
(Keys(strlit "heap_ptr")ltac:(cbn;tauto)) (Keys(strlit "bs")ltac:(cbn;tauto))
(Keys(strlit "ts")ltac:(cbn;tauto))Db Bb Keep)as Pub.
refine(YdY b bs tx msg fence first ext _ _(Ya4 before b bs tx msg fence first Frame ext Pub)).
intros p k[O|[-> ->]];[now left|now right].
Qed.
End Qcgh.
Module Qcgi.
Import HostMemory.
Import Base Classical.
Import words.
Import panSem.
Import QX2 QO2 Qdo Qvv QsS Qaz QgF QbA Qaq Qas QY QZ Qkm.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
End Qcgi.
Module Q6D.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qeb Qez QT QNT QU QQ QFl QFo Qsj Qdo QN QSh Qas Qaz Qkm Qae Qea Qcj Qc0 QmA QIk Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YBV(sys:S)bs tx arr(owns:word 64->N->Prop)b len:=owns b len \/exists q,target_clear sys bs tx arr q/\YZ q b len.
Theorem Y0m(sys head:S)bs tx arr msg fence first owns:88<=w2n bs ->account_snapshot sys head bs tx ->Yax head ->Yby head msg ->YaT head bs tx msg fence first owns ->YaT head bs tx msg fence first(YBV sys bs tx arr owns).
Proof.
intros Low Snap Links(Aa&Ak)
(hp&old&fresh&warm&Ptr&Al&Max&BT&TF&FM&MF&FH&B&T&Bl&Tr&W&Group&ND&Bounds).
pose proof(proj1(Links bs tx B T))as Floor.
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Group)]|split;[exact ND|]].
- intros r I;destruct(proj1 Group r I)as(R&Away);split;[exact R|].
intros b len c k[Owner|(q&Clear&Seg)]Piece;[exact(Away b len c k Owner Piece)|].
pose proof(proj1 Clear b len Seg)as(_&_&End).
pose proof(Yt4 head hp r c k(YaQ head hp r R)Piece)as Above.
apply in_app_or in I as[Peer|Hot].
+apply in_app_or in Peer as[J|J].
*assert(Ready:forall z,List.In z old ->YaB head hp z).
{ intros z Z;exact(proj1(proj1 Group z(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl Z)))))). }
destruct(proj2(proj2(proj2 Clear))head Snap hp old Bl Ready r J c k b len Piece Seg)as[A|A];[now right|now left].
*destruct(YhTM _ _ _ _ Tr J)as(spec&Member& (_&Slot) &_).
pose proof(Floor spec(Yx r)Member Slot);left;lia.
+pose proof(YGN head msg warm W Aa Ak r Hot);left;lia.
- intros b len[Owner|(q&Clear&Seg)];[exact(Bounds b len Owner)|].
destruct(proj1 Clear b len Seg)as(L&Size&End);lia.
Qed.
End Q6D.
Module Qcgj.
Import QcTk Ql7.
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
Import Qbd QY QMV Qa9 QDd QAx QWM QN QSh Qas QboF QaQ Qcj QBa Qdo QzW Qkm QZ Qa3 QaR Qaq QaI Qb9 Qae QbA.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Lemma Yipb t before bs pl rows n bo arr tx log buf msg fence first packet stop:Yl9 t before bs pl rows n bo arr tx log buf msg fence first packet stop ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->account_snapshot t before bs tx.
Proof.
intros((h&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Bl&_&_& (Gr&_) &_) &Dom&Byte&Write&_)Low Size.
pose proof(w2n_lt stop).
assert(Slots:forall i,i<=72 ->Yj before bs i=Yj t bs i).
{ intros i Bound;unfold Yj;apply Write.
intros j J Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
assert(Keep:forall q,List.In q os ->Ybd t h q/\Yb9(YZ q)t before).
{ intros q I.
destruct(Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))as(R&Apart).
split;[exact R|];intros b k a Seg Cell.
pose proof(Apart packet(w2n stop-w2n packet)b k(or_intror(conj eq_refl eq_refl))Seg)as Away.
apply Write;intros i Bound Eq;subst a.
unfold YB in Cell;unfold YV in Away;rewrite Yq in Cell by lia;lia. }
exact(Y3s t before bs tx h os Dom Byte Bl Slots Keep).
Qed.
End Qcgj.
Module Q6R.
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
Import Qb3 QY QaF Qcg QdB QcPp Qj3 QkG QkN Qct QN Qaq Qa8.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma Y5E {F}(s:state 64 F)bs msg(owns:word 64->N->Prop):
(forall ev,YF s ev ->Yj s ev 112=Word msg) ->
(exists ptr,sourceBase<=w2n ptr/\w2n ptr+24<=w2n bs/\Yj s msg 32=Word ptr) ->w2n msg+40<=scratchStart ->owns(n2w 88:word 64)(w2n bs+80-88) ->Yi5 s msg owns/\
(Yne(Yc0 s) ->YoC s bs msg(Yc0 s)) /\
Ym2 owns s.
Proof.
intros Ptr(key&Low&High&Name)Fit Area.
assert(Query:Yb6 20 owns key).
{ assert(Size:w2n key+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
split;[exact Size|intros a(j&J& ->)].
exists(n2w 88:word 64),(w2n bs+80-88);split;[exact Area|].
unfold YB;rewrite(YnA key 20 j Size J).
change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia. }
split;[intros dst Eq;rewrite Name in Eq;injection Eq as<-;exact Query|].
split.
- intros(e&r&E&R&Tag)ev rec tail(X&Y&Ch).
rewrite E in X;injection X as<-;rewrite R in Y;injection Y as<-.
pose proof(YlC _ e r _ Ch _(spill_root(Yc0 s)e r Tag))as Eq.
injection Eq as ->.
apply YiGu;split.
+left;exists msg,key;refine(conj(Ptr e E)(conj Name(conj(or_introl eq_refl)(or_introl _)))).
left;lia.
+intros[|i pre]p q rest Bad;discriminate Bad.
- intros ev Act;exists msg,key;exact(conj Fit(conj(Ptr ev Act)(conj Name Query))).
Qed.
End Q6R.
Module Qcgk.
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
Import Qb2 QA6 QeE QT Qag QeS QbP Qff Qex Qai Qaf QJ Qac Qqt QN QG QTK Qlg.
Open Scope N_scope.
Local Abbreviation body:= (Yi guestFn_process_unchecked_system_transaction).
Local Example directory_checks:keeps_key(strlit "bal_accounts")Yhr YkM=true/\
keeps_key YbC Yhr YkM=true/\
keeps_key(strlit "bal_accounts")Yhr body=true/\
keeps_key(Yag true)Yhr YkM=true/\
forallb(Qag.entry_ok(Yag true)Yhr)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yh guestAst.
Lemma Yipc input ctxt s0 k beacon u sys args lower p head dir buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV beacon ->reached YkM beacon Yjs u ->YyB args u sys ->reached QG.entry_call start body sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached body sys p head ->FLOOKUP(globals head)(strlit "bal_accounts")=Some(ValWord dir) ->FLOOKUP(globals sys)YbC=Some(ValWord buf) ->w2n dir<=w2n buf/\
(forall ix,FLOOKUP(globals sys)(Yag true)=Some(ValWord ix) ->w2n dir+176<=w2n ix/\w2n ix+88<=w2n buf).
Proof.
intros D start Beacon Hist Ent Root Cut U P Path Name Buf.
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yh)as C.
destruct(YczG input ctxt s0 k sys lower D Root Cut U P)as(b&first&hdr&bo&arr&pl&rows&n&bs&Visit&Site&Frame&_&_&_&_&_&_&tab&key&hp&_&_&_&_&Key&Init).
cbn[initialized_builder_tables YvS builder_name builder_size builder_stride]in Init.
destruct Init as(next&Tab&T&_&stor&_&Nxt&_&last&Stor&Len&_&High).
assert(b=beacon)by exact(YfH start b beacon C Visit Beacon);subst b.
change(FLOOKUP(globals(Yl first))(strlit "bal_accounts")=Some(ValWord tab))in Tab.
change(FLOOKUP(globals(Yl first))YbC=Some(ValWord key))in Key.
change(FLOOKUP(globals(Yl first))(Yag true)=Some(ValWord stor))in Stor.
rewrite Frame in Tab,Key,Stor.
destruct directory_checks as(A&B&S&K&Closed).
rewrite(proj2(Yal _ _(proj1 accounts_key_preserved)_ _ _ _(YP _ _ C _ _ Root)S Path))in Name.
destruct Ent as(vs&fn&ls&rt&_&_& ->).
change(FLOOKUP(globals u)(strlit "bal_accounts")=Some(ValWord dir))in Name.
change(FLOOKUP(globals u)YbC=Some(ValWord buf))in Buf.
pose proof(YP _ _ C _ _ Beacon)as CB.
rewrite(proj2(Yal _ _(proj1 accounts_key_preserved)_ _ _ _ CB A Hist))in Name.
rewrite(proj2(Yal _ _(proj1 builder_key_checks)_ _ _ _ CB B Hist))in Buf.
change(FLOOKUP(globals beacon)(strlit "bal_accounts")=Some(ValWord tab))in Tab.
change(FLOOKUP(globals beacon)YbC=Some(ValWord key))in Key.
rewrite Name in Tab;injection Tab as<-;rewrite Buf in Key;injection Key as<-.
split;[lia|intros ix Ix].
change(FLOOKUP(globals u)(Yag true)=Some(ValWord ix))in Ix.
rewrite(proj2(Yal _ _ Closed _ _ _ _ CB K Hist))in Ix.
change(FLOOKUP(globals beacon)(Yag true)=Some(ValWord stor))in Stor.
rewrite Ix in Stor;injection Stor as<-;lia.
Qed.
End Qcgk.
Module Qcgl.
Import QcU4 Qsj Qkm Qdo QDd QBa Ql7 Qas Qae.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA Qgf QcQL Qb2 QbT Qar QY QT QU Qca Qav QbF QZ QlP Qaj Qex QcTe QQw QD9 QQ QaK Qyp Qab Qai Qga Qav7 Qaf QbnR QJ QaV Qaw1 Qac Qah Qqt QcZ2 QcZ3 Qe9 Qaa QN Qi0 QG QTK Qave Qav8 QcYk Qbf QVO Qcu.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yh.
Import lemmas.
Import alignment.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Lemma unchanged_account_snapshot {F}(x y:state 64 F)bs tx:memory y=memory x ->memaddrs y=memaddrs x ->be y=be x ->account_snapshot x y bs tx.
Proof.
intros Mem D B;split.
- intros spec I z h br R Name Keep;split;[unfold Yj in*;now rewrite Mem|].
intros b len a Seg Cell;rewrite Mem;exact(Keep b len a Seg Cell).
- intros X Prev hp r(Base&Width&Wide&Live)Slot b len Seg Early.
refine(Prev hp r(conj Base(conj Width(conj Wide _)))_ b len Seg Early).
+refine(YlA y x hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)Width eq_refl(eq_sym D)(eq_sym B)_).
intros;now rewrite Mem.
+unfold Yj in*;now rewrite Mem in Slot.
Qed.
End Qcgl.
Module Qcgm.
Import QmA Q5U Qaq QaR QQZ Qdo.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb1 QaA QbT QB1 Qar QY Qacf QT QU Qca QbF Qan QaF QaH QaK Qa6 Qmi Qbr Qai Qavz Qav7 QbnR QJ Qaw1 Qac Qc0 Qe9 Qaa QN QG Qr7 QbN QcYk QVO QtD QcYm QcYp QeT Qaz QcH4 QaV QcYr Qaw4 Qaw3 Qeg QaB Qas QjM Qcb Qd8 Qb4 QaN QaD0 QcYv QcTb QcTZ QzL QcN Qc5K Qcr Qae Qaf Qgx QcQJ QacU Qbf QQw Qcu Qqt.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation builder:=Qar.BuilderKeyBuffer.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Import Qb5 Qby QZ QcZ1 Qavv Q5P Qavw Qc5G Qce QbWN Qayn QbWR QbG QZ1 Qaj Qab QQ Qa8.
Theorem Yipd input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->YdW start sys bs arr ->w2n bs+80<=w2n(YE bs) ->w2n YG<=w2n bs ->YEK sys ->exists after launch launched child head before mark packet tx log buf dir floor msg fence first stop,let owns:=Yah(YS bs pl rows n bo arr tx log(builder buf)fence first)packet stop in
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys Yay after/\Ya after(strlit "msg")msg/\
reached Yay after Yce launch/\
evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched) /\YF launch child/\YjR launch child/\
YcW launch bs pl rows n bo arr tx log(builder buf)msg fence first/\
reached Yce launch driver head/\
reached body sys Yfb before/\Ya before(strlit "out")packet/\
evaluate(Ybm,before)=(None,mark) /\
system_builder_geometry sys bs tx arr buf floor/\
w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\
YaT head bs tx msg fence first owns/\
Ygd head bs pl rows n bo arr tx log buf cell dir floor(w2n fence) /\
(Yby head msg/\Ybs head bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet)) /\
Ycl head/\(forall ev,YF head ev ->Ybj head ev 16=0) /\
(forall ev,YF head ev ->Yj head ev 112=Word msg) /\
(exists ptr,sourceBase<=w2n ptr/\w2n ptr+24<=w2n bs/\Yj head msg 32=Word ptr) /\
(forall ev,YF head ev ->Ybg head ev msg) /\
(exists ready,reached Yay after prepared ready/\account_snapshot ready head bs tx/\YJL ready head tx/\(Yax ready ->Yax head)).
Proof.
intros D start Out Sys U P Time Run Prior Cell Cache Lo Sponge Miss.
pose proof(Yn _ _ _ _ _ _ Out Sys)as Root.
destruct(YibR input ctxt s0 k sys fin lower bs pl rows n bo arr cell rv D Root U P Time Run Prior Cache Lo Sponge)as(ready&child&rec&fee&Scope& (t&Call) &Fr&Gap& (Ev&Cur&_) &_).
pose proof(YaO _ _ _ _ Scope)as Bound;rewrite Run,Call in Bound;cbn[snd]in Bound.
assert(Cut:lower<=clock t)by lia.
destruct(YibO input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv ready child t D Out Sys U P Time Run Prior Cell Scope Call)as(after&before&last&packet&tx&log&buf&dir&floor&msg&fence&first&stop&J&At&Msg&To&Seen&Output&Both&Geo&Room&Ext&G&Bnd&Zero&Link&Recipient&Links).
rewrite system_incorporate_shape in Both.
destruct(YaD Ybm YoN _ _ _ eq_refl Both)as(mark&Inc&Mark).
destruct(YibT input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv ready t child
D Miss Out Sys U P Time Run Prior Cell Scope Ev Call Cut)as(_&_&_&_&_&_&_&_&actual&Pa&Q).
destruct(Ycp _ _ _ U P)as(Un&Pn).
set(owns:=Yah(YS bs pl rows n bo arr tx log(builder buf)fence first)packet stop)in*.
destruct(YeHo input ctxt s0 k lower ready t child bs pl rows n bo arr tx log buf cell dir floor msg fence first owns
D Un Pn(Yn _ _ _ _ _ _ Root Scope)Cut Ev(fun b len Own=>or_introl Own)G Bnd Call)as(u&uend&head&done_&v&Visit&Pu&Names&Tc&Eval&EndFrame&Site&DR&Ac&Gu&W).
assert(actual=u)by exact(YY6 _ _ actual u _ _ Pa Pu);subst actual.
exists after,u,uend,child,head,before,mark,packet,tx,log,buf,dir,floor,msg,fence,first,stop.
do 3(split;[assumption|]).
split;[exact(Yn _ _ _ _ _ _ To Visit)|].
do 3(split;[assumption|]).
split;[exact(YAY u bs tx msg fence first owns _(fun b len Own=>or_introl Own)Gu)|].
do 7(split;[assumption|]).
destruct(W Q)as(Tables&Catalog).
split;[exact Tables|split;[exact Catalog|]].
assert(V:reached body sys Yce u)by exact(Yn _ _ _ _ _ _ Scope Visit).
split.
- pose proof Catalog as(_&_&_&_& (_&Account&_) &_).
pose proof Gu as(h&os&fs&ws&Ptr&_&Hi&_&_&_&_&_&_&Ts&_).
assert(Cap:forall hp,Yo u hp ->w2n hp<=scratchStart).
{ intros hp H;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-;exact Hi. }
destruct(YiP7 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after u uend head child tx log dir
_(YiP2 sys bo arr pl rows n bs cell Prior)D Out Sys U P Time Run Prior Cell At J(Yn _ _ _ _ _ _ To Visit)Eval Ac Q Ts Site Cap Account)as(Reads&Warm).
split;[exact(Warm msg Msg)|].
exact(Yibk head bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet)Tables Catalog(or_intror(conj eq_refl eq_refl))Room(YicC head dir _ tx Reads)(Warm msg Msg)).
- pose proof(evaluate_clock _ _ _ _ Call)as Earlier.
destruct(YhWn input ctxt s0 k lower out sys fin rv bs pl rows n bo arr cell ready u u uend child head
D U P Out Sys Root Time Run Prior Cell Scope ltac:(lia)Pu eq_refl V Tc Ac Q Eval Site)as(_&Stack&_).
split;[exact Stack|].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root V)as Launch.
pose proof(Yn _ _ _ _ _ _ Root Scope)as Ready.
pose proof(YP _ _(proj1 M)_ _ Ready)as Cr.
pose proof(YhWg input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv ready child
D Out Sys U P Time Run Prior Cell Scope Ev)as Placed.
pose proof(Yez input ctxt s0 k _ _ ready(strlit "evm_empty")D Ready ltac:(cbn;auto))as Empty.
assert(St:Ya5 ready child rec)by exact(conj Ev(conj Cur(conj Empty Placed))).
pose proof(Yeab ready u child rec Cr Fr Gap St Pu)as Su.
pose proof(YgON ready u child rec Cr Fr Gap Cur Pu)as Z.
destruct(YeHh input ctxt s0 k lower u uend child D Un Pn Launch Tc Ac Eval)as(en&mid&r&h&final&ret&En&EnFrame&Body&H&HFrame&_&_&Older).
assert(h=head)by exact(YXh sys h head(YP _ _(proj1 M)_ _ Root)
(Yn _ _ _ _ _ _ V H)(Yn _ _ _ _ _ _ V Site));subst h.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Launch)En)as Me.
assert(Se:Ya5 en child rec)by(change(Ya5(Yl en)child rec);now rewrite EnFrame).
assert(Qe:YjR en child)by(change(YjR(Yl en)child);now rewrite EnFrame).
assert(A:YF head child).
{ change(YF(Yl head)child);rewrite HFrame;exact(proj1(YdCM en mid child rec r Me Fr Gap Se Qe Body)). }
assert(Unique:forall ev,YF head ev ->ev=child).
{ intros ev Act;unfold YF in Act,A;rewrite A in Act;now injection Act. }
assert(HighWord:forall i,i=112 \/i=168 \/i=176 ->Yj head child i=Yj ready child i).
{ intros i Slot.
change(Yj(Yl head)child i=Yj ready child i);rewrite HFrame.
change(Yj mid child i=Yj ready child i);rewrite(YicH i Slot en mid child rec r Me Fr Gap Se Qe Body).
change(Yj(Yl en)child i=Yj ready child i);rewrite EnFrame.
exact(YicI i Slot ready u child rec Cr Fr Gap Cur Pu). }
assert(LowWord:forall i,i<=168 ->Yj head msg i=Yj ready msg i).
{ intros i I.
destruct(YeHg input ctxt s0 k lower ready u D Un Pn Ready ltac:(lia)Pu)as(_&Old).
pose proof Gu as(hp&os&fs&ws&_&_&Cap&_&_&_&Size&Top&_).
change(w2n hp<=scratchStart)in Cap.
assert(B:w2n(msg+n2w i)%w<scratchStart).
{ rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
unfold Yj;rewrite(Older Q _ B);exact(Old _ B). }
split;[|split;[|split;[|split]]].
2:{ intros ev Act;rewrite(Unique ev Act),(HighWord 112(or_introl eq_refl));exact Link. }
2:{ destruct Recipient as(ptr&Low&High&Field).
exists ptr;split;[exact Low|split;[exact High|]].
rewrite LowWord by lia;exact Field. }
2:{ intros ev Act;rewrite(Unique ev Act).
unfold Yj in HighWord,LowWord;unfold Ybg,Yaa.
rewrite !HighWord by lia;rewrite !LowWord by lia;exact Links. }
2:{ exists ready;split;[exact To|].
pose proof G as(hp&os&fs&ws&Ptr&_&Cap&_).
change(w2n hp<=scratchStart)in Cap.
destruct Se as(Act&Cont&Em&Place).
destruct(YdAG en mid child rec r(cons(strlit "heap_ptr")nil)ltac:(vm_compute;reflexivity)Me Em Act Cont Fr Gap Qe Body)as(Keys&_).
assert(Ph:Yo head hp).
{ change(Yo(Yl head)hp);rewrite HFrame.
change(Yo mid hp);unfold Yo;rewrite Keys by(cbn;auto).
change(Yo(Yl en)hp);rewrite EnFrame.
change(Yo u hp);unfold Yo;now rewrite Names. }
pose proof(Yn _ _ _ _ _ _ Visit Site)as R.
pose proof(Yoe ready bs pl rows n bo arr tx log(builder buf)msg fence first owns(fun b len Own=>or_introl Own)G)as Gr.
pose proof(Yoe head bs pl rows n bo arr tx log(builder buf)msg fence first owns(fun b len Own=>or_introl Own)Tables)as Gh.
split.
{ refine(Y1B ready head bs pl rows n bo arr tx log(builder buf)msg fence first owns(YAE ready bs tx msg fence first owns G)
(fun b len Own=>or_introl Own) (YbD _ _ _ _ R)(QQw.reached_byte_order _ _ _ _ R)_).
intros a L EndAddr _ _.
destruct(YeHg input ctxt s0 k lower ready u D Un Pn Ready ltac:(lia)Pu)as(_&Old).
rewrite(Older Q a ltac:(lia));apply Old;lia. }
split.
{ intros b0 len x Low Size Fit Inside.
pose proof G as(h0&_&_&_&_&_&Limit&_&TxRoom&FenceRoom&MsgRoom&HEnd&_).
change(w2n h0<=scratchStart)in Limit.
destruct(YeHg input ctxt s0 k lower ready u D Un Pn Ready ltac:(lia)Pu)as(_&Old).
unfold YB in Inside;rewrite(Older Q x ltac:(lia));apply Old;lia. }
refine(Y52 ready head bs pl rows n bo arr tx log(builder buf)Gr Gh hp hp Ptr Ph(N.le_refl _)
(YbD _ _ _ _ R)(QQw.reached_byte_order _ _ _ _ R)_).
intros h a H0 L K;unfold Yo in Ptr,H0;rewrite Ptr in H0;injection H0 as<-.
destruct(YeHg input ctxt s0 k lower ready u D Un Pn Ready ltac:(lia)Pu)as(_&Old).
rewrite(Older Q a ltac:(lia));apply Old;lia. }
intros ev Act;rewrite(Unique ev Act).
unfold Ybj;change(Yj head child 16)with(Yj(Yl head)child 16);rewrite HFrame.
change(Yj(Yl mid)child 16)with(Yj mid child 16);rewrite(YgOF en mid child rec r Me Fr Gap Se Qe Body).
change(Yj en child 16)with(Yj(Yl en)child 16);rewrite EnFrame.
change(Yj(Yl u)child 16)with(Yj u child 16);rewrite Z,Zero;reflexivity.
Qed.
End Qcgm.
Module QLL.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qdh QcI QbT QA6 QeE QT Qag Qca Qj7 QNa Qan QQ Qai Qaf Qc2 QJ QeT Qls QcTY Qb4 Qe9 Qaa QN QG Qaz Qr7 Qae.
Open Scope N_scope.
Local Abbreviation body:= (Yi guestFn_process_unchecked_system_transaction).
Local Example tail_ts:keeps_key(strlit "ts")YeZA Yay=true.
Proof. vm_compute;reflexivity. Qed.
Local Example system_accounts:keeps_key(strlit "bal_accounts")Yhr body=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yh guestAst.
 
Lemma Yipe {F}(s:state 64 F)bo arr pl rows n bs cell:YbR s bo arr pl rows n bs cell ->Yih s(fun owner _ _=>Yo s owner).
Proof.
intros Prior hp dir H Name.
destruct(YhbV s bo arr pl rows n bs cell Prior hp dir H Name)as(h&ps&rs&zs&D&_&_&Lists).
exists h,ps,rs,zs;split;[exact D|].
split;[intros;exact H|split;[intros;exact H|]].
intros ad I k;exact(YD6 s(YPL hp) (fun _ _=>Yo s hp)ad _ _(fun _ _ _=>H) (Lists ad I k)).
Qed.
Theorem Yipf input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after launch tx:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys Yay after ->reached Yay after Yce launch ->FLOOKUP(globals launch)(strlit "ts")=Some(ValWord tx) ->Yo sys tx.
Proof.
intros D start Out To U P Cut Run Prior Cell Tail At Ts.
pose proof(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yh)_ _(Yn _ _ _ _ _ _ Out To))as C.
pose proof(proj1(forallb_forall _ _)miss_layout_keys(strlit "ts")ltac:(cbn;tauto))as Keys.
apply andb_true_iff in Keys as[Closed _].
rewrite(proj2(Yal _ _ Closed _ _ _ _(YP _ _ C _ _ Tail)tail_ts At))in Ts.
pose proof Prior as(_&_&_&h&dir&_&_&_&_&_& (_&Account&_) &_).
assert(Name:FLOOKUP(globals after)(strlit "bal_accounts")=Some(ValWord dir)).
{ rewrite(proj2(Yal _ _(proj1 accounts_key_preserved)_ _ _ _ C system_accounts Tail));exact Account. }
destruct(YiP1 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after tx dir(fun owner _ _=>Yo sys owner)(Yipe sys bo arr pl rows n bs cell Prior)D Out To U P Cut Run Prior Cell Tail Ts Name)as(hp&ps&rs&zs& (_&_&_&_&Index&_) &Read&_).
destruct(YeFX after hp dir ps rs Index)as(ks&ns&ord&pos&cap&Layout&End&Min&Cap&Sep).
apply(Read dir 88);left;exists ks,ns,ord,pos,cap.
exact(conj Layout(conj End(conj Min(conj Cap(conj Sep(or_introl(conj eq_refl eq_refl))))))).
Qed.
Lemma YJA(start sys:state 64 HostMemory.HostMemory)bs arr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start body sys ->YdW start sys bs arr ->exists ws item,YaC sys ws item.
Proof.
intros M B Root(hp&ws&item&H& (Low&_) &Cache&_).
assert(Fresh:reached QG.entry_call start Qc2.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(Qc2.fresh_tx_site_heap start sys Qc2.fresh_tx_call M B eq_refl Fresh)as(base&P&_&Hi&Al).
unfold Yo in H;rewrite H in P;injection P as<-.
exists ws,item,hp;refine(conj H(conj Al(conj Hi(conj _ Cache)))).
exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Low).
Qed.
 
End QLL.
Module Qcgn.
Import QqI.
Import QU QkA SiteTracker.
Import QcPA QyK QcP9 QcPB Qlp QoN QvL QT Qby QbD QdZ Qad Qae Qhy Qqn Qrk Qav Q7p QkL QrY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfr QSf QxY QkL Qbwv QbvB Qbz2 Qbvd Qbz4 Qdb QY Qav Qgq Qh5 QZ QcW FrameIterationWork Qba Qap QfQ QbV Qaj QcM Qbx Qa1 QQ QaK QbO Qab Qzt Qai Qce QJ QpG QlX QcQ6 QcQ3 QHx Qkk QpD Qaa QN QG Qi1 Qae QoS.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import QwA Qwy.
Import Qu5 SiteTracker Qjr QkW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfr Qdb QY QdY Qgq Qcv Qiq Qde QcW FrameIterationWork Qba Qap QfQ QbV QaF QaP QcM QaU QaX Qbx Qa1 QaK Qcg Qzt Qai Qce QJ Qac QpG QlX QcQd QcQ7 QcQ9 QHx Qaa QN QG QIe Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Import QYX QiD QzV Qc7 Qce QhU Qu5 QBx QcP7 QJL Qwe QlT QjT Qja QZ QcM Qcg Qcx QFz Qb0 QdZ QvL Qa8 Qcv QbK QQ QG.
Local Opaque evaluate Yh.
 
Lemma Yipg input ctxt s0 k cut head(x y:state 64 HostMemory.HostMemory)j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygo start(cut+1) ->YD QG.entry_call start(cut+1) ->YC QG.entry_call start(cut+1) ->YvU start cut ->reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->YbP(dec_clock x)y j ->cut+1<=clock y ->YbS start x ->exists mid ep en child rec parent prev rv z,evaluate(YfX,Ya0(dec_clock x))=(None,mid) /\
evaluate(QdY.epilogue_call,mid)=(None,ep) /\
child_run Yl8(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcv.finish_body en/\
evaluate(Qcv.finish_body,en)=(Some(panSem.Return rv),z) /\Yl y=Yl z/\
YEp en child rec parent prev/\Yj en parent 216=panSem.Word(n2w 0) /\
(forall sn mid,lreach(Yi guestFn_finish_child)en Ycs sn ->Yl sn=Yl en ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(Ycs,sn)=(None,mid) ->Yj mid parent 216=panSem.Word(n2w 0)).
Proof.
intros D start Layout U P Res H Pre On Run Ony Step Low Bx.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO&SM&CB).
set(lower:=cut+1)in*.
destruct Bx as(child&rec&tail&root&stack&Ex&N&Ch&L&Pk&PB&fp&Fm&Buf).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Loop:reached QG.entry_call start Yb7 x)by exact(Yn _ _ _ _ _ _ H(Yck head x Pre)).
destruct(YeL x On)as(w&G&Pos&Cl).
assert(Iter:reached QG.entry_call start YU(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
assert(Late:lower+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Bound;change(clock y<=clock x-1)in Bound;lia).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
assert(Act:YlV y)by(destruct(YeL y Ony)as(w' &G' &Pos' &_);exists w';split;assumption).
destruct(Yg9w(dec_clock x)y j(proj1 Mx)Run Act Step)as(mid&ep&en&AtMid&Frame&Sel&Epi&Route&Edge&Visit&Before&Out).
assert(Ven:reached QG.entry_call start Qcv.finish_body en)by exact(Yn _ _ _ _ _ _ Iter Visit).
destruct(YYU input ctxt s0 k lower head x ep en D Layout Late H Pre On Iter Route Edge)as(Hi&Keys).
pose proof Ex as((Act0&Cur0&_&_) &_& (ev1&rec1&Act1&Cur1&Fr1&Rlo&Rhi1&SW)).
assert(E1:rec1=rec)by(change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))in Cur0;rewrite Cur0 in Cur1;injection Cur1 as ->;reflexivity);subst rec1.
assert(E2:ev1=child)by(unfold YF in*;rewrite Act0 in Act1;injection Act1 as ->;reflexivity);subst ev1.
assert(CurEn:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(Keys(strlit "cur_cont"))by(cbn;tauto);exact Cur0).
destruct(YYr start en rec(proj1 M)Ven CurEn)as(kd&G16&Nz).
assert(K:Yj x rec 16<>Word(n2w 0)).
{ intros Z;apply Nz;destruct Fr1 as(_&FrH&_).
assert(Bd:w2n rec+16<dimword 64)by(assert(E:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia).
assert(Hc:memory en(rec+n2w 16)%w=memory(dec_clock x)(rec+n2w 16)%w)by(apply Hi;rewrite Yq by exact Bd;change(w2n Yz)with scratchStart;lia).
unfold Yj in G16;rewrite Hc in G16;change(memory x(rec+n2w 16)%w=Word kd)in G16;unfold Yj in Z;rewrite Z in G16;injection G16 as<-;reflexivity. }
destruct(Yg91 x child rec tail root stack fp Ex N Ch Pk Fm Buf K)as(parent&prev&rest&base&sp&cap& -> &Ord&Ev&Cr&Mr&R8&G0&Fc&Fp&Gap&Gp&Sc&PlP&B&S&C&Rm&Lim&Stop&End&PBp&Fpl&Rlo' &Rhi).
pose proof(SO parent rec Cr Mr)as SOx.
assert(RfMake:forall ep en r z,follows_route Ywd YU(dec_clock x)Yl8(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run Yl8(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcv.finish_body en ->reached QG.entry_call start Qcv.finish_body en ->evaluate(Qcv.finish_body,en)=(r,z) ->lower<=clock z ->YpU en child).
{ intros ep0 en0 r0 z0 Route0 Edge0 Ven0 Run0 L0.
destruct(YYU input ctxt s0 k lower head x ep0 en0 D Layout Late H Pre On Iter Route0 Edge0)as(Hi0&Keys0).
pose proof(evaluate_clock _ _ _ _ Run0)as Bound;apply(YiEn input ctxt s0 k lower en0 child D Layout ltac:(lia)Ven0);[|exact Fc].
unfold YF;rewrite(Keys0(strlit "ev"))by(cbn;tauto);exact Ev. }
assert(RcMake:forall ep en r z,follows_route Ywd YU(dec_clock x)Yl8(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run Yl8(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcv.finish_body en ->reached QG.entry_call start Qcv.finish_body en ->evaluate(Qcv.finish_body,en)=(r,z) ->lower<=clock z ->forall sn mid,lreach(Yi guestFn_finish_child)en Ycs sn ->Yl sn=Yl en ->evaluate(Ycs,sn)=(None,mid) ->YpU mid child).
{ intros ep0 en0 r0 z0 Route0 Edge0 Ven0 Run0 L0.
destruct(YYU input ctxt s0 k lower head x ep0 en0 D Layout Late H Pre On Iter Route0 Edge0)as(Hi0&Keys0).
assert(Cur0':FLOOKUP(globals en0)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(Keys0(strlit "cur_cont"))by(cbn;tauto);exact Cr).
apply(YiEv input ctxt s0 k lower en0 z0 r0 child D rec Layout Cur0' Rlo ltac:(lia)U P Ven0 Run0 L0);[|exact Fc].
unfold YF;rewrite(Keys0(strlit "ev"))by(cbn;tauto);exact Ev. }
assert(Ord8:Yd8(w2n(rec+n2w 8)%w)(globals x)).
{ pose proof Ex as((_&_&_& (b9&sp9&c9&fp9&top9&_&_&_&_&_&_&_&T9&F9&_&Fo9&_)) & (bb9&cc9&top8&_&_&T8&Le8&_) &_).
rewrite T9 in T8;injection T8 as<-.
assert(E8:scratchEnd<dimword 64)by(vm_compute;reflexivity).
exists fp9,top9;split;[exact F9|split;[exact T9|rewrite Yq by lia;lia]]. }
assert(R216:Yj x parent 216=panSem.Word(n2w 0))by exact(proj1 SOx).
assert(CrMake:forall ep en r z,follows_route Ywd YU(dec_clock x)Yl8(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run Yl8(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcv.finish_body en ->reached QG.entry_call start Qcv.finish_body en ->evaluate(Qcv.finish_body,en)=(r,z) ->lower<=clock z ->
(forall sn mid,lreach(Yi guestFn_finish_child)en Ycs sn ->Yl sn=Yl en ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(Ycs,sn)=(None,mid) ->Ygu mid parent/\YqY mid parent prev/\(exists hp,Yo mid hp/\w2n hp<=scratchStart) /\Yj mid parent 16=Yj en parent 16/\Yj mid parent 232=Yj en parent 232/\Yj mid parent 8=Yj en parent 8)).
{ intros ep0 en0 r0 z0 Route0 Edge0 Ven0 Run0 L0.
destruct(YYU input ctxt s0 k lower head x ep0 en0 D Layout Late H Pre On Iter Route0 Edge0)as(Hi0&Keys0).
assert(Cur0':FLOOKUP(globals en0)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(Keys0(strlit "cur_cont"))by(cbn;tauto);exact Cr).
apply(YiEw input ctxt s0 k lower en0 z0 r0 child parent prev D rec Layout Cur0' Rlo ltac:(lia)U P Ven0 Run0 L0).
- unfold YF;rewrite(Keys0(strlit "ev"))by(cbn;tauto);exact Ev.
- exact Fc.
- exact Fp.
- lia.
- exact(YgA5(dec_clock x)en0 parent rec Hi0 Keys0 Fp Rlo Rhi PlP).
- left;unfold Yj;rewrite(YgA3(dec_clock x)en0 parent rec Hi0 Fp Rlo Rhi 216 ltac:(lia));exact R216. }
pose proof(Ybp x parent 144)as R144.
assert(Shared:forall r z,evaluate(Qcv.finish_body,en)=(r,z) ->Yaf r ->lower<=clock z ->YEp en child rec parent prev/\Yg9s en).
{ intros r z FRun Fl Lz.
destruct(CB child rec parent prev Ev Cr Mr R8 mid ep en r z AtMid Frame Sel Epi Route Edge Ven Before FRun Fl Lz)as(Mg&CMg&IC).
exact(let RC:=RcMake ep en r z Route Edge Ven FRun Lz in
let Cr8:=CrMake ep en r z Route Edge Ven FRun Lz in
let RF:=RfMake ep en r z Route Edge Ven FRun Lz in
let Cr2:=fun sn mid L Fr Chd Rn=>match Cr8 sn mid L Fr Chd Rn with conj A(conj B(conj C0(conj D(conj E8 _))))=>conj A(conj B(conj C0(conj D E8)))end in
let Cr0:=fun sn mid L Fr Chd Rn=>match Cr2 sn mid L Fr Chd Rn with conj A(conj B(conj C0(conj D _)))=>conj A(conj B(conj C0 D))end in
let EF:=YiEm input ctxt s0 k lower head x en ep child rec parent prev _(n2w 0)base sp cap fp D Layout Late H Pre On Iter Route Edge Ven Rlo Rhi
Ord Ev Cr Mr G0 Fc Fp Gap Gp Sc PlP R144 R216(or_introl eq_refl)B S C Rm Lim Stop End SOx PBp Fm Fpl Mg Cr0 CMg RF RC IC in conj EF(YgiS en child rec parent prev EF Cr2)). }
destruct Out as[(rv&z&FRun&Fz&Cz)|(exn&z&Raised&_&Ck)].
- exists mid,ep,en,child,rec,parent,prev,rv,z.
refine(conj Sel(conj Epi(conj Edge(conj FRun(conj Fz(conj(proj1(Shared _ _ FRun Logic.I ltac:(lia)))_)))))).
assert(Zero:Yj en parent 216=panSem.Word(n2w 0)).
{ unfold Yj;rewrite(YgA3(dec_clock x)en parent rec Hi Fp Rlo Rhi 216 ltac:(lia));exact R216. }
split;[exact Zero|];intros sn last Sn Fs Chd Last.
assert(ActEn:YF en child)by(unfold YF;rewrite(Keys(strlit "ev"))by(cbn;tauto);exact Ev).
assert(Child:Ya sn(strlit "child")child)by(unfold Ya;rewrite Chd;exact ActEn).
assert(Addr:w2n(parent+n2w 216)%w=w2n parent+216)by exact(QvL.frame_offset parent 216 Fp ltac:(lia)).
pose proof(f_equal(@memory _ _)Fs)as Mem;change(memory sn=memory en)in Mem.
destruct(classic(Ya sn(strlit "kind")(n2w 2)))as[Create|Other].
+assert(Llast:lower<=clock last)by(pose proof(YiEq _ _ _ _ Sn _ _ _ _ FRun Last);lia).
destruct(YgOt input ctxt s0 k lower en sn last child rec D Layout Ven ActEn CurEn Rlo Fc(Yac _ _ _ _ Sn)Fs Child Create Last Llast)as(_&Keep&_).
unfold Yj;rewrite(Keep(parent+n2w 216)%w ltac:(lia)ltac:(right;lia)),Mem;exact Zero.
+rewrite(YdEq sn last Other Last);unfold Yj;rewrite Mem;exact Zero.
- exfalso;exact(Yg9t en z exn(path_mapped _ _ _ _ M Ven)
(proj2(Shared _ _ Raised eq_refl ltac:(lia)))Raised).
Qed.
End Qcgn.
Module Qcgo.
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
Import Qdb Qkf Qb0 Qd3 Qjo Qiu QcA Qhr QdY Qde Qah QbvX.
Lemma Yiph {F}(start pre x:state 64 F):Yl x=Yl pre ->clock x<=clock pre ->YbS start pre ->YbS start x.
Proof.
intros Same Time(ev&rec&tail&root&stack&Ex&Nested&Chain&Launch&Banks&Buf&fp&Ptr&Saved).
assert(M:memory x=memory pre)by exact(f_equal(@memory 64 F)Same).
assert(G:globals x=globals pre)by exact(f_equal(@globals 64 F)Same).
assert(MG:Yy x=Yy pre)by(unfold Yy;now rewrite M,G).
exists ev,rec,tail,root,stack;refine(conj(Yep pre x ev rec MG Ex)(conj Nested(conj _(conj _(conj _(conj(Yem pre x ev MG Buf)_)))))).
- refine(Yaxa pre x ev rec _(fun _=>True)Chain _ _);[intros f I i K;exact Logic.I|intros;now rewrite M].
- refine(YbM8 start pre x root rec stack Launch Time _);unfold YbM7;rewrite M;auto.
- now rewrite M.
- exists fp;now rewrite G,M.
Qed.
 
Lemma Yipi {F}(start head pre x:state 64 F) (L:state 64 F->Prop)lower:live_history L head pre ->Yam Yap pre=true ->lower+1<=clock pre ->
(forall u,live_history L head u ->Yam Yap u=true ->lower+1<=clock u ->YbS start u) ->Qbx.driver_prefix head x ->Yam Yap x=true ->Yl x=Yl pre ->YbS start x.
Proof.
intros Hist On Cut Heads Past Active Same.
destruct(N.le_ge_cases(clock x)(clock pre))as[Late|Early].
- exact(Yiph start pre x Same Late(Heads pre Hist On Cut)).
- assert(Trace:forall u,live_history L head u ->layout_trace head(live_history L head)u).
{ intros u H;induction H;[constructor|eapply layout_next;eassumption]. }
exact(Heads x(YgNI head _ pre x(Trace pre Hist)Past Hist Early)Active ltac:(lia)).
Qed.
Lemma Yipj {F}(x a ep b:state 64 F):Yam Yap x=true ->0<clock b ->evaluate(YfX,Ya0(dec_clock x))=(None,a) ->evaluate(QdY.epilogue_call,a)=(None,ep) ->evaluate(YfN,ep)=(None,b) ->Yam Yap(YcQ(dec_clock x)b(strlit "done"))=true.
Proof.
intros On Time Sel Epi Arm.
pose proof(YeJ(strlit "go") (YfX,Ya0(dec_clock x))ltac:(vm_compute;reflexivity)_ _ Sel(or_introl eq_refl))as K1.
pose proof(YeJ(strlit "go") (QdY.epilogue_call,a)ltac:(vm_compute;reflexivity)_ _ Epi(or_introl eq_refl))as K2.
pose proof(YeJ(strlit "go") (YfN,ep)ltac:(vm_compute;reflexivity)_ _ Arm(or_introl eq_refl))as K3.
set(y:=YcQ(dec_clock x)b(strlit "done")).
assert(G:FLOOKUP(locals y)(strlit "go")=FLOOKUP(locals x)(strlit "go")).
{ unfold y,YcQ;cbn[set_locals locals];rewrite YcLT;destruct(decide(strlit "done"=strlit "go"));[discriminate|].
cbn[snd]in K1,K2,K3;rewrite K3,K2,K1.
exact(YgA(dec_clock x)(strlit "done")(ValWord(n2w 0))(strlit "go")ltac:(discriminate)). }
assert(Guard:eval y Yap=eval x Yap)by(unfold Yap;cbn[eval];now rewrite G).
unfold Yam in*;rewrite Guard;destruct(eval x Yap)as[[[w]| | ]|];try discriminate.
apply Bool.andb_true_iff in On as(T&_);apply Bool.andb_true_iff;split;[exact T|].
apply Bool.negb_true_iff,N.eqb_neq;change(clock b<>0);lia.
Qed.
End Qcgo.
Module Qcgp.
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
Import Qdb Qiu Qms Qcgo QbvX Qde Qhr QdY Qfr Q7p QG Qaa.
Import SourceSemantics Parameters.
Lemma Yipk start(head mid ep b:state 64 HostMemory.HostMemory)L lower:mapped head ->reached QG.entry_call start driver head ->YvU start lower ->reached driver head Ybu mid ->Ya mid(strlit "done")(n2w 1) ->evaluate(Ybu,mid)=(None,b) ->lower+1<=clock b ->YdE L head mid lower ->
(forall u,live_history L head u ->Yam Yap u=true ->lower+1<=clock u ->YbS start u) ->evaluate(QdY.epilogue_call,mid)=(None,ep) ->evaluate(YfN,ep)=(None,b) ->exists x z j,Qbx.driver_prefix head x/\Yam Yap x=true/\
evaluate(YU,dec_clock x)=(None,z) /\Yam Yap z=true/\
clock z=clock b/\Yl b=Yl z/\YbP(dec_clock x)z j/\
Yl mid=Yl x/\evaluate(YfX,Ya0(dec_clock x))=(None,mid) /\
YbS start x/\YiJh x.
Proof.
intros M Root Clean Hit Done Run Time(pre&Prev&OnPre&Cut&Same&Hist)Heads Epi Arm.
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
pose proof(YhGM(dec_clock x)z mid j(proj1(path_mapped _ _ _ _ M(Yck head x Past)))Step W Sel Done)as Work.
pose proof Work as(mid' &u&n&Sel' &_&Frame&_).
rewrite Sel in Sel';injection Sel' as<-.
change(Yl mid=Yl x)in Frame.
pose proof(Yipi start head pre x L lower Hist OnPre Cut Heads Past On(eq_trans(eq_sym Frame)Same))as Bank.
assert(Next:Yam Yap z=true)by exact(Yipj x mid ep b On ltac:(lia)Sel Epi Arm).
pose proof(proj1(Clean head x z j Root Past On Step Next Work Time Bank))as Saved.
exists x,z,j;exact(conj Past(conj On(conj Step(conj Next(conj eq_refl(conj eq_refl(conj Work(conj Frame(conj Sel(conj Bank Saved)))))))))).
Qed.
End Qcgp.
Module Qcgq.
Import QT Qby QbD QdZ Qad Qae Qhy Qqn Qrk Qav Q7p QkL QrY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfr QSf QxY QkL Qbwv QbvB Qbz2 Qbvd Qbz4 Qdb QY Qav Qgq Qh5 QZ QcW FrameIterationWork Qba Qap QfQ QbV Qaj QcM Qbx Qa1 QQ QaK QbO Qab Qzt Qai Qce QJ QpG QlX QcQ6 QcQ3 QHx Qkk QpD Qaa QN QG Qi1 Qae QoS.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import QwA Qwy.
Import Qu5 SiteTracker Qjr QkW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfr Qdb QY QdY Qgq Qcv Qiq Qde QcW FrameIterationWork Qba Qap QfQ QbV QaF QaP QcM QaU QaX Qbx Qa1 QaK Qcg Qzt Qai Qce QJ Qac QpG QlX QcQd QcQ7 QcQ9 QHx Qaa QN QG QIe Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Import QYX QiD QzV Qc7 Qce QhU Qu5 QBx QcP7 QJL Qwe QlT QjT Qja QZ QcM Qcg Qcx QFz Qb0 QdZ QvL Qa8 Qcv QbK QQ QG.
Local Opaque evaluate Yh.
 
End Qcgq.
Module Qcgr.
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
Import Qdb Qiu Qms Qcgo QbvX Qde Qhr QdY Qfr Q7p QG Qaa.
Import SourceSemantics Parameters.
Import QKB Qiq Qcv Qb0 Qrk Qcr Qce QaF Qwe Qai Qcgp.
Lemma Yipl {F}(s t u:state 64 F):child_run YGS s Qcv.finish_body t ->child_run YGS s Qcv.finish_body u ->t=u.
Proof.
intros A B;inversion A;subst;inversion B;subst;match goal with|H:QJ.entry_call s ?f ?args _ ?ls _,K:QJ.entry_call s ?f ?args _ ?ls' _|- _=>destruct(Yef1 s f args _ _ _ _ _ _ H K)as(_&Eq&_);congruence
end.
Qed.
Lemma Yipm {F}(start y z:state 64 F):YbS start y ->Yl y=Yl z ->Ycl z.
Proof.
intros(ev&rec&tail&root&stack& (Start&_&e&r&A&C&Fr&Lo&Hi&_) &_)Same.
pose proof Start as(A' &C' &_).
unfold YF in A,A';rewrite A in A';injection A' as<-.
rewrite C in C';injection C' as<-.
exists e,r;refine(conj Fr(conj Lo(conj Hi _))).
change(Ya5(Yl z)e r);rewrite<-Same;exact Start.
Qed.
End Qcgr.
Module Qcgs.
Import QcPA QyK QcP9 QcPB Qlp QoN QvL.
Import Qcgn Qjr SiteTracker.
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
Import Qdb Qiu Qms Qcgo QbvX Qde Qhr QdY Qfr Q7p QG Qaa.
Import SourceSemantics Parameters.
Import QKB Qiq Qcv Qb0 Qrk Qcr Qce QaF Qwe Qai Qcgp.
Import Qcgq Qcgr QY QaU.
Lemma Yipn input ctxt s0 k cut head(mid ep b en z:state 64 HostMemory.HostMemory)r L:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygo start(cut+1) ->YD QG.entry_call start(cut+1) ->YC QG.entry_call start(cut+1) ->YvU start cut ->mapped head ->reached QG.entry_call start driver head ->reached driver head Ybu mid ->Ya mid(strlit "done")(n2w 1) ->evaluate(Ybu,mid)=(None,b) ->cut+1<=clock b ->YdE L head mid cut ->
(forall u,live_history L head u ->Yam Yap u=true ->cut+1<=clock u ->YbS start u) ->evaluate(QdY.epilogue_call,mid)=(None,ep) ->evaluate(YfN,ep)=(None,b) ->child_run YGS(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcv.finish_body en ->evaluate(Qcv.finish_body,en)=(r,z) ->Ycl z/\exists child rec parent prev,YEp en child rec parent prev/\Yj en parent 216=panSem.Word(n2w 0) /\
(forall sn mid,lreach(Yi guestFn_finish_child)en Ycs sn ->Yl sn=Yl en ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(Ycs,sn)=(None,mid) ->Yj mid parent 216=panSem.Word(n2w 0)).
Proof.
intros D start Layout U P Clean M Root Hit Done Run Time Origin Heads Epi Arm Edge Body.
destruct(Yipk start head mid ep b L cut M Root Clean Hit Done Run Time Origin Heads Epi Arm)as(x&y&j&Past&On&Iter&Next&Tick&Same&Work&Frame&Sel&Bank&Saved).
assert(Low:cut+1<=clock y)by lia.
destruct(Yipg input ctxt s0 k cut head x y j D Layout U P Clean Root Past On Iter Next Work Low Bank)as(mid' &ep' &en' &child&rec&parent&prev&rv&z' &Sel' &Epi' &Edge' &Ret&Exit&Facts).
rewrite Sel in Sel';injection Sel' as<-.
rewrite Epi in Epi';injection Epi' as<-.
pose proof(Yipl _ _ _ Edge Edge')as Eq;subst en'.
rewrite Body in Ret;injection Ret as _<-.
split;[|exists child,rec,parent,prev;exact Facts].
destruct(YaL YI YU(dec_clock x))as(cost&W).
pose proof(YhGM(dec_clock x)y mid cost(proj1(path_mapped _ _ _ _ M(Yck head x Past)))Iter W Sel Done)as CleanStep.
exact(Yipm start y z(YiEy input ctxt s0 k cut D Layout U P Clean head x y cost Root Past On Iter Next Low Bank W CleanStep)Exit).
Qed.
End Qcgs.
Module Qcgt.
Import Qcgs QcZu Qlp Qdb Qbx Qba Qah Qei Qao Qbn Qhy Q7z QdT.
Import Q0s QMF QAK QQz SiteTracker Q7w QcVl QcVj Q76 Q7S QcVk QAv QOw.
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
Import QaA Qgf Qqz QU6 Qar QY Qhr QdY QU Qdz Qjr Qcv QhU QcZ FrameIterationWork Qba QbV QaU Qa1 QQ QaK Qab Qcr QJ Qac QcZA QcZM Qlz QcZP Qms Qqb QcKC Qjk Qiu QcQe Qie Qid QcN Qaa QN Qaq Qcu.
Import QcZQ QcZR QG Qan QbF QcZS Q7j Q5k QeN Qkk Qap QMv Q23 QaV Qb6 QaR Qad Qbo QaF QT QcZW.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh.
Import QuS QcZX Qwe QWy Q2W QvL QPY Qbwf QkA QqI Qc7 Qai Qad Qaj QdZ.
Local Opaque guestAst.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Lemma Yipo lower fin child rec parent prev:YEp fin child rec parent prev ->Yj fin parent 216=panSem.Word(n2w 0) ->
(forall sn mid,lreach(Yi guestFn_finish_child)fin Ycs sn ->Yl sn=Yl fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(Ycs,sn)=(None,mid) ->Yj mid parent 216=panSem.Word(n2w 0)) ->YieU bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns fin lower ->Yidj bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns fin lower.
Proof.
intros Facts Zero Room Rows.
destruct Facts as(rd&cp&hp&ew&base&sp&cap&fp&H0&H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12&H13&H14&H15&H16&H17&H18&H19&H20&H21&H22&H23&H24&H25&H26&H27&H28&H29&H30&H31&H32&H33&H34&H35&H36&H37&H38).
intros site f args x body ls rt r z Allow Lex Here Enter call Eval End Cut Reg.
destruct(Yz1 f)eqn:Kind;try exact Logic.I.
- apply YhIP in Kind;subst f;intros ev Active.
destruct(Yg86 fin x site args rec parent prev hp ew H1 H3 H5 H7 H11(or_introl Zero)H10 H9 H15 H16 H17 H31 H32(fun sn mid A B C R=>match H33 sn mid A B C R with conj Pl(conj Room(conj Heap _))=>conj Pl(conj Room Heap)end)H34 H35 Lex Here)as(Parent&_&Write).
unfold YF in Parent,Active;rewrite Parent in Active;injection Active as<-;exact Write.
- apply YhIQ in Kind;subst f.
exact(YevP x z args body ls rt r(path_mapped _ _ _ _ H1(Yac _ _ _ _ Lex))Enter Eval End(Yg7o fin x site args rec parent H1 H3 H4 H7 H25 H30 Lex Here)).
- intros Choice ev Active;destruct(bool_decide(f=strlit "set_retdata"))eqn:Ret.
+apply bool_decide_spec in Ret;subst f;intro Nonliteral;left.
refine(Yido fin x site args rec parent ev H1 H3 H5 H7 Zero H31(fun ds a T E R=>proj1(H32 ds a T E R))_ H34 Lex Here Active Nonliteral).
exact Room.
+refine(Rows site f args x body ls rt r z _ Lex Here Enter Eval End Cut Reg ev Active).
unfold Yidh in Choice;rewrite Ret in Choice;cbn in Choice.
apply orb_true_iff in Choice as[T|T];apply bool_decide_spec in T;auto.
Qed.
End Driver.
End Qcgt.
Module Qcgu.
Import Qcgs QcZu Qlp Qcgt QmY QaV Qcb Qdb Qbx Qba Qah Qei Qao Qbn Qhy Q7z QdT.
Import Q0s QMF QAK QQz SiteTracker Q7w QcVl QcVj Q76 Q7S QcVk QAv QOw.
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
Import QaA Qgf Qqz QU6 Qar QY Qhr QdY QU Qdz Qjr Qcv QhU QcZ FrameIterationWork Qba QbV QaU Qa1 QQ QaK Qab Qcr QJ Qac QcZA QcZM Qlz QcZP Qms Qqb QcKC Qjk Qiu QcQe Qie Qid QcN Qaa QN Qaq Qcu.
Import QcZQ QcZR QG Qan QbF QcZS Q7j Q5k QeN Qkk Qap QMv Q23 QaV Qb6 QaR Qad Qbo QaF QT QcZW.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh.
Import QuS QcZX Qwe QWy Q2W QvL QPY Qbwf QkA QqI Qc7 Qai Qad Qaj QdZ.
Local Opaque guestAst.
Import QcZu QL2 Qfr QuS Qba Qbx.
Lemma actual_child_path {F}(mid ep:state 64 F):Ya mid(strlit "done")(n2w 1) ->evaluate(QdY.epilogue_call,mid)=(None,ep) ->eval ep YkZ=Some(ValWord(n2w 0)) ->reached Ybu mid YfN ep.
Proof.
intros Done Epi Kind.
assert(On:eval mid Yzc=Some(ValWord(n2w 1)))by(cbn[Yzc Ybu YU Yi guestFn_run_frames body eval];rewrite Done;reflexivity).
assert(Phase:reached Ybu mid YGY mid).
{ change(reached(If Yzc YGY panLang.Skip)mid YGY mid).
eapply reached_child;[apply reached_root|exact(branch_run Yzc YGY panLang.Skip mid(n2w 1)On)]. }
rewrite choose_child_shape in Phase.
assert(Sq:reached Ybu mid(Seq QdY.epilogue_call YUY)mid)by(eapply reached_child;[exact Phase|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
assert(Ch:reached Ybu mid YUY ep)by(eapply reached_child;[exact Sq|apply seq_right_run;exact Epi]).
eapply reached_child;[exact Ch|];exact(branch_run YkZ Yo9 YfN ep(n2w 0)Kind).
Qed.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Definition finish_rows_inputs(start s ep:state 64 HostMemory.HostMemory)lower:=forall pre,live_history L s pre ->Yam Yap pre=true ->lower+1<=clock pre ->Yhj start s bs pl rows n bo arr tx log buf msg fence first L pre ->forall en r z,reached YfN ep Qcv.finish_body en ->child_run YGS(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcv.finish_body en ->Yl en=Yl ep ->Yka pre en ->mapped en ->evaluate(Qcv.finish_body,en)=(r,z) ->Yaf r ->lower+1<=clock z ->G en ->forall child rec parent prev,YEp en child rec parent prev ->Yj en parent 216=panSem.Word(n2w 0) ->YieU bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower.
Lemma Yipp input ctxt s0 k lower head a ep b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygo start(lower+1) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->YvU start lower ->mapped head ->reached QG.entry_call start driver head ->reached driver head Ybu a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybu,a)=(None,b) ->lower+1<=clock b ->YdE L head a lower ->
(forall u,live_history L head u ->Yam Yap u=true ->lower+1<=clock u ->Yhj start head bs pl rows n bo arr tx log buf msg fence first L u) ->evaluate(QdY.epilogue_call,a)=(None,ep) ->eval ep YkZ=Some(ValWord(n2w 0)) ->evaluate(YfN,ep)=(None,b) ->finish_rows_inputs start head ep lower ->Yidl bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start head ep lower.
Proof.
intros D start Layout U P Clean M Root Hit Done Run Time Origin Heads Epi Kind Arm Rows pre Hist On Cut Head en r z Here Edge Entry Through Men Body Flow Low Ge.
destruct(Ycp _ _ _ U P)as(Up&Sp).
destruct(Yipn input ctxt s0 k lower head a ep b en z r L D Layout Up Sp Clean M Root Hit Done Run Time Origin(fun u H O T=>proj1(proj1(Heads u H O T)))Epi Arm Edge Body)as(Stack&child&rec&parent&prev&Facts&Zero&Room).
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Hit(Yn _ _ _ _ _ _(actual_child_path a ep Done Epi Kind)Here)))as Visit.
assert(End:lower+1<=clock z).
{ pose proof(YaO _ _ _ _ Here)as T;rewrite Arm,Body in T;cbn[snd]in T;lia. }
split;[|exact Stack].
exact(Yipo bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
lower en child rec parent prev Facts Zero Room(Rows pre Hist On Cut Head en r z Here Edge Entry Through Men Body Flow End Ge child rec parent prev Facts Zero)).
Qed.
End Driver.
End Qcgu.
Module QTH.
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
Import Qdh QcI QbP QdW Qj7 Qb9 Qac QkB QN Qaq Qas Qae Qcj.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qpp QOT QOl Qd8 QcF.
Import Qnp Qls Qmm Qm0 QwC QfO.
Import QLD QrD Qoh QEE Qzn.
Import QnM QHB QQ.
 
Import QbA.
Lemma Yipq {F}(s t:state 64 F)dir bound hp top parts records zones ix:YdK s dir bound ->YcM s hp dir parts records zones ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->YaB s hp ix ->mapped s ->Yo t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->
(forall c l,Yen s hp dir parts records zones c l \/YZ ix c l ->forall a,YB c l a ->memory t a=memory s a) ->YdK t dir bound.
Proof.
intros(h&ps&rs&zs&Old&Read&Idx&Lists)D Name Ready M Ptr Grow Dom Byte A I Keep.
assert(h=hp)by(pose proof(proj1 D)as P;pose proof(proj1 Old)as H;unfold Yo in H,P;rewrite H in P;now injection P).
subst h.
set(req:=Yte s hp dir).
pose proof(YK3 _ _ _ _ _ _ Old)as Mini.
assert(Seen:YqI s dir(w2n hp)ps req zs ix).
{ exists hp;refine(conj Mini(conj _(conj Name Ready)));split.
- intros c l J;exact(proj2(proj2(Ynk _ _ _ _ _ _ Mini c l J))).
- intros r N R c l J;exact(proj2(Yde s hp r c l R J)). }
assert(W:forall c l,Yen s hp dir ps req zs c l ->forall a,YB c l a ->memory t a=memory s a).
{ intros c l J;exact(Keep c l(or_introl(YG6 _ _ _ _ _ _ _ _ _ _ D J))). }
destruct(YMH s t dir _ ps req zs ix hp top Seen M(proj1 D)Ptr Grow Dom Byte A I
ltac:(intros c l[J|J];[exact(W c l J)|exact(Keep c l(or_intror J))]))as(stop&New&_&_&After).
exists stop,ps,req,zs;split;[exact New|].
refine(Yhb3 s t hp stop dir ps ps req zs bound ix Mini _ W Name I Ready After).
split;[|split;[exact Idx|]].
- intros c l J;exact(Read c l(YG6 _ _ _ _ _ _ _ _ _ _ Old J)).
- intros ad J;exact(Lists ad(J _ _ _ Old)).
Qed.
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
Import QcI Qbli Qmd Qax FrameIterationWork Qba Qco QbL QcG QcM Qbx Qa1 QaK Qfl QfE Qao QJ QcTr Qpf QaS Qe9 Qaa QN.
Import Qab QeE Qag QbP Qcg QfO Qiu QdW Qae Qaq QQ Qac Qad QrJ Qaf QkB Qm0 Qas.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Example directory_checks:forallb(entry_ok(strlit "bal_accounts")Yhr)(functions guestAst)=true/\
keeps_key(strlit "bal_accounts")Yhr YU=true/\
forallb(entry_ok(Yag false)Yhr)(functions guestAst)=true/\
keeps_key(Yag false)Yhr YU=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qu6 Qlz Q8A Qls Qmm QwC Qdh.
Lemma Y0X {F}(s t:state 64 F)dir bound:Yl t=Yl s ->YdK s dir bound ->YdK t dir bound.
Proof.
intros Frame(hp&ps&rs&zs&D&Keep).
exists hp,ps,rs,zs;split;[exact(Yuc s t hp dir ps rs zs Frame D)|].
change(Yhb2(Yl t)hp dir ps rs zs bound).
rewrite Frame;exact Keep.
Qed.
Lemma Yipr {F}(s:state 64 F)dir bound tx:YdK s dir(YcS bound tx) ->YdK s dir bound.
Proof.
intros(h&ps&rs&zs&D&Read&Idx&Lists).
exists h,ps,rs,zs;refine(conj D(conj _(conj _ _))).
- intros p k J;exact(proj2(Read p k J)).
- intros ix N R p k J;exact(proj2(Idx ix N R p k J)).
- intros ad J k;exact(YD6 s _ _ ad _ _(fun p l(Q:YcS bound tx p l)=>proj2 Q) (Lists ad J k)).
Qed.
 
Theorem Yips {F}(Live:state 64 F->Prop)(s:state 64 F)dir bound ceiling lower lo owns:mapped s ->Ye4 dir lo ceiling owns s ->YicB Live s dir ceiling lower lo owns ->YdK s dir bound ->forall x,live_history Live s x ->Yam Yap x=true ->lower<clock x ->YdK x dir bound.
Proof.
intros M Seed Writes Start x Past;induction Past as[|a b P IH Prefix On Run La Lb];intros Again Time.
- exact(Y0X s(Yc0 s)dir bound eq_refl Start).
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock b<=clock a-1)in Le.
assert(Early:lower<clock a)by lia.
pose proof(YBg Live s dir ceiling lower lo owns M Seed Writes a P On Early)as Cover.
destruct(Writes a b Prefix P On Run Again Time La(Lb Again)Cover)as(hp&parts&records&zones&index&H&Cap& (h&Dir&_&Name&Ready) &Keep).
assert(h=hp)by(pose proof(proj1 Dir)as T;unfold Yo in T,H;rewrite H in T;now injection T).
subst h.
pose proof(path_mapped _ _ _ _ M(Yck s a Prefix))as Ma.
destruct(YicA a b hp(proj1 Ma)H Cap On Run)as(top&Pt&Grow&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct directory_checks as(C&K&I&J).
exact(Yipq a b dir bound hp top parts records zones index(IH On Early)Dir Name Ready Ma Pt Grow D B(Yar _ _ C(YU,dec_clock a)(proj1 Ma)K _ _ Run)
(Yar _ _ I(YU,dec_clock a)(proj1 Ma)J _ _ Run)Keep).
Qed.
End QTH.
Module Qcgv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas Qaq Qae QY QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import QaI Qb9.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import QkZ QaD QtH Qb4L Qxq QaR Qbq Qb8H.
Import QaA Qb8j QmA Qid Qar Qt6 Qb4G.
 
Lemma Yipt {F}(x:state 64 F)bs pl rows n bo arr tx log address builder msg fence first prior:Yrx x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->YetY x log fence(w2n first-w2n fence).
Proof.
intros Live.
pose proof Live as(count&inners&N&_& (_&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &Hist&
(hp&old&fresh&warm&Lay) &_&Ext&Cv).
pose proof Lay as(H&Al&Lim&_).
destruct(Ext hp old fresh warm Lay)as(Group&_).
refine(Yf3z x bs pl rows n bo arr tx log address builder msg fence first prior(YS bs pl rows n bo arr tx log builder fence first)fence(w2n first-w2n fence)
(fun _=>False)Live(ex_intro _ hp(ex_intro _ old(ex_intro _ fresh(ex_intro _ warm Lay))))
(or_intror(conj eq_refl eq_refl))_ ltac:(intros;contradiction)ltac:(intros;contradiction)).
intros rn i h r Name Lt T Ptr Ready No c k Seg.
rewrite N in Name;injection Name as<-.
destruct(Hist i Lt)as(t&key&val&Sl&_&_&Known);rewrite T in Sl;injection Sl as<-.
destruct Known as[(off&Io&_&S)|[Eq|Reg]].
- exfalso;apply No;exists off;split;[cbn in Io|-*;tauto|exact S].
- exfalso;apply No;exists 32;split;[cbn;auto|congruence].
- destruct(Cv _ Reg)as(q&I&E).
destruct(proj1 Group q(in_or_app _ _ _(or_introl I)))as(R&Apart).
assert(q=r)by exact(Ya8 x hp h q r R Ready E).
subst q;exact(Apart fence(w2n first-w2n fence)c k(or_intror(conj eq_refl eq_refl))Seg).
Qed.
Lemma Yipu {F}(x y:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames:YfG bs pl rows n bo arr tx log buf msg fence first x frames ->YIL x y log ->Yby x msg ->Yby y msg.
Proof.
intros(_&_&_&addr&lo&prior&Low&State&Floor&Gap)Pass Warm.
pose proof(Yipt x bs pl rows n bo arr tx log addr(BuilderKeyBuffer buf)msg fence first prior State)as Group.
destruct State as(_&_&_&_&_&_& (hp&_&_&_&H&_&_&_&Tx&Fence&Msg&Fit&_&_&_&_&_&_&_&Bounds) &_).
pose proof(proj1(Bounds fence(w2n first-w2n fence) (or_intror(conj eq_refl eq_refl))))as Base.
assert(Below:forall q,Yo x q ->w2n fence+(w2n first-w2n fence)<=w2n q).
{ intros q Q;unfold Yo in H,Q;rewrite H in Q;injection Q as<-;lia. }
refine(Yrv x y msg ltac:(pose proof(w2n_lt first);lia)_ Warm).
intros p I;apply(proj2(Pass fence(w2n first-w2n fence) (fun _=>False)Base ltac:(lia)Below Group)).
unfold YB in*;lia.
Qed.
End Qcgv.
Module Qcgw.
Import Qls Q8A Qea QcZp Qpq Q5U Qdo QcY7 Qxq QzL QHB QuM Qqw.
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
Import QaA Qgf QcI Qb4L QfM Qb6 Qqz QbpG Qar Qdz QSK QxL Qba Qaj QcM QaD Qbx Qa1 QQ QaK Qcg Qab QJ Qac Qfm Qb8k Qiu Qie QcZ8 Qid QcZ9 Qpq QN QG Qae Qcu Q80.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qcgv Qca4 Qms Q2I QzW QmA QZ Qaq FrameIterationWork Qaf Qaa Qat.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yipv(head:S)msg high:=forall x y,Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->high+1<clock y ->Yby x msg ->Yby y msg.
Lemma Yipw(head:S)msg high:Yipv head msg high ->Yby head msg ->forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->high+1<clock x ->Yby x msg.
Proof.
intros Step Warm x Prefix;induction Prefix as[|a b P IH On E];intros Next Cut.
- exact Warm.
- pose proof(evaluate_clock _ _ _ _ E)as Bound;change(clock b<=clock a-1)in Bound.
exact(Step a b P On E Next Cut(IH On ltac:(lia))).
Qed.
Lemma Yipx(head last:S)ret high bs pl rows n bo arr tx log buf msg fence first floor(Live:S->Prop):mapped head ->YbO bs tx log bo arr floor ->evaluate(driver,head)=(Some(panSem.Return ret),last) ->high+1<=clock last ->Yipv head msg high ->Yby head msg ->
(forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->high<=clock x ->live_history Live head x/\Yax x) ->
(forall a,YdE Live head a high ->exists frames,YfG bs pl rows n bo arr tx log buf msg fence first a frames) ->Yby last msg.
Proof.
intros M Geo Run Cut Steps Warm Ready Storage.
destruct(Yh4W head last ret(proj1 M)Run)as(x&mid&ep&fin&Pr&On&Lt&Frame&Epi&Root&End).
destruct(Ready x Pr On ltac:(lia))as(Hist&Links).
assert(Age:high+1<=clock x)by lia.
destruct(Storage x(ex_intro _ x(conj Pr(conj On(conj Age(conj eq_refl Hist))))))as(frames&Store).
pose proof(path_mapped _ _ _ _ M(Yck head x Pr))as Mx.
assert(Mid:mapped mid)by(change(mapped(Yl mid));now rewrite Frame).
pose proof(Yh5 bs pl rows n bo arr tx log buf msg fence first x mid frames Frame Store)as St.
destruct(Yif1 mid ep bs pl rows n bo arr tx log buf msg fence first frames floor
Mid Geo(Ycc x mid Frame Links)St Epi)as(_&_&_&_&Groups&_).
assert(W:Yby mid msg).
{ change(Yby(Yl mid)msg);rewrite Frame;exact(Yipw head msg high Steps Warm x Pr On ltac:(lia)). }
pose proof(Yipu mid ep bs pl rows n bo arr tx log buf msg fence first frames St Groups W)as Order.
unfold Yby;rewrite(f_equal(@memory _ _)End:memory last=memory fin),(YOc ep fin Root);exact Order.
Qed.
Lemma Yipy(last tailfin before:S)bs pl rows n bo arr tx log buf msg fence first packet stop:Yl9 tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->Yl tailfin=Yl last ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->Yby last msg ->Yby before msg.
Proof.
intros(_&_&_&Write&_)End Room Size Warm.
refine(Yrv tailfin before msg ltac:(pose proof(w2n_lt stop);lia)_ _).
- intros a H;apply Write;intros i Small E;subst a;unfold YB in H.
rewrite Yq in H by(pose proof(w2n_lt stop);lia);lia.
- change(Yby(Yl tailfin)msg);now rewrite End.
Qed.
End Qcgw.
Module Qcgx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgf QU QaJ FrameIterationWork QQ QaK Qab Qcr QJ QCY QcN QiL QN Qae Qbo Qcu QoF.
Import Qb5S Qbx Qcg Qa1 Qba Qpy QbZ Qje QaC Qce Qaa Qaf Qac Qad Qap Qat QaE Qiu Qms QcM QfO Qu6 QdW Qm0 Qaq Qa3 QiG QkB Qdh Qep Qas QbP Qlz Qxr QcUz.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import HostMemory.
Import Qcgw Qcgv Q2I Qca4 Qid Qdz QmA QSK Qpq QdY Qar Qcc3 Qhr QhU QwM.
Section Driver.
Local Abbreviation F:=HostMemory.HostMemory.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Definition Y0P(s:state 64 F)lower:=forall a b,reached driver s Ybu a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybu,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->forall frames,YfG bs pl rows n bo arr tx log buf msg fence first a frames ->forall ep,evaluate(QdY.epilogue_call,a)=(None,ep) ->eval ep YkZ=Some(ValWord(n2w 0)) ->reached Ybu a YfN ep ->evaluate(YfN,ep)=(None,b) ->Yby ep msg ->Yby b msg.
Definition Yipz(s:state 64 F)lower:=forall a b(op:word 8),YwX L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->evaluate(YA,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Yby a msg ->Yby b msg.
Theorem Yiq0(s:state 64 F)high:let lower:=high+1 in
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->L s ->YZ5 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s high ->YbO bs tx log bo arr floor ->
(forall a,YdE L s a high ->exists frames,YfG bs pl rows n bo arr tx log buf msg fence first a frames) ->Y0P s lower ->Yipz s lower ->Yipv s msg high.
Proof.
intros lower M Own Room Init Sites Geo Storage Child Other pre y Prefix On0 Iter On Cut Warm.
pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
pose proof(Yij3 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s high M Own Room Init Sites)as Heads.
destruct(Heads pre Prefix On0 ltac:(lia))as(History&Old).
destruct(Heads y(prefix_next s pre y Prefix On0 Iter)On ltac:(lia))as(_&Next).
assert(Gf:forall x y0,Yl y0=Yl x ->G x ->G y0).
{ intros x y0 E(R&W);split;[exact(Ygb x y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycc x y0 E W). }
assert(Lf:forall x y0,Yl y0=Yl x ->L x ->L y0).
{ intros x y0 E(R&ev&rec&Fr&Low&Gap&Stack);split;[exact(Gf x y0 E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(Ya5(Yl y0)ev rec);now rewrite E]]]]. }
destruct(YeL _ On0)as(w0&Guard0&NZ&Pos0).
assert(Above:lower+1+1<=clock pre)by(unfold lower;lia).
pose proof(Lf pre(dec_clock pre)eq_refl Old)as Before.
pose proof(reached_child _ _ _ _ _ _(Yck s pre Prefix)(while_body_run _ _ _ w0 Guard0 NZ Pos0))as At.
destruct(YiTY driver s(dec_clock pre)y(YP _ _(proj1 M)_ _ At)At Iter)as[(mid&fin&Site&_&Done&Frame&End& ->)|(pc&out&Site&Body& -> &Pc&NC)].
+assert(Origin:YdE L s mid(lower+1))by(exists pre;exact(conj Prefix(conj On0(conj Above(conj Frame History))))).
assert(Orig:YdE L s mid high)by(exists pre;refine(conj Prefix(conj On0(conj _(conj Frame History))));lia).
destruct(Storage mid Orig)as(frames&Head).
pose proof(Lf pre mid Frame Old)as LM.
assert(Wmid:Yby mid msg)by(change(Yby(Yl mid)msg);now rewrite Frame).
pose proof(path_mapped _ _ _ _ M Site)as Mm.
destruct(Yevr mid fin Done End)as(ep&_&Epi&Exit).
destruct(Yif1 mid ep bs pl rows n bo arr tx log buf msg fence first frames floor
Mm Geo(proj2(proj1 LM))Head Epi)as(_&_&_&_&Groups&_).
pose proof(Yipu mid ep bs pl rows n bo arr tx log buf msg fence first frames Head Groups Wmid)as Wep.
change(Yby fin msg).
destruct Exit as[(_&Root)|(Kind&Path&Arm)].
*unfold Yby;rewrite(YOc _ _ Root);exact Wep.
*exact(Child mid fin Site Done End Cut Origin LM(Lf(YcQ(dec_clock pre)fin(strlit "done"))fin eq_refl Next)frames Head ep Epi Kind Path Arm Wep).
+set(a:=Ybk(Ya0(dec_clock pre))pc)in*.
pose proof(Lf(dec_clock pre)a eq_refl Before)as La;destruct(YSh a out Body)as(op&Fetch).
assert(Origin:YdE L s a(lower+1))by(exists pre;exact(conj Prefix(conj On0(conj Above(conj eq_refl History))))).
change(Yby out msg).
destruct(classic(YeK a op))as[Test|No].
*pose proof La as(Ga&ev&rec&Fr&Low&Gap&St).
pose proof(proj1(proj1 Ga))as(hp&os&fs&ws0&Ptr&_&Max&_&_&_&Msg&Bound&_).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YFI a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S&K&W).
apply(Yrv a out msg ltac:(pose proof(w2n_lt hp);lia));[|exact Warm].
intros p[_ Hi];apply W;lia.
*assert(Edge0:YwX L s a out lower).
{ exists pre,pc;exact(conj Prefix(conj History(conj On0(conj Iter(conj On(conj Cut(conj eq_refl(conj Pc NC)))))))). }
exact(Other a out op Edge0 Site Fetch No Body Cut Origin La(Lf(YjN(dec_clock pre)out pc)out eq_refl Next)Warm).
Qed.
End Driver.
End Qcgx.
Module Qcgy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgf QU QaJ FrameIterationWork QQ QaK Qab Qcr QJ QCY QcN QiL QN Qae Qbo Qcu QoF.
Import Qb5S Qbx Qcg Qa1 Qba Qpy QbZ Qje QaC Qce Qaa Qaf Qac Qad Qap Qat QaE Qiu Qms QcM QfO Qu6 QdW Qm0 Qaq Qa3 QiG QkB Qdh Qep Qas QbP.
Import SourceSemantics.
Import HostMemory.
Import Qcbb QbA Qd8 Qdz QTY QbUw QbV1 QiE QG QhQ QgJ QgK Qag Qa7 QayX QCC Qaz Qbv QbDb Qfj Qlz Qxr QcUz.
Open Scope N_scope.
Local Example tload_keeps_bs:keeps_key(strlit "bs")Ydm YA=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yh.
Import HostMemory.
Import Qcbb QbA Qd8 Qdz QTY QbUw QbV1 QiE QG QhQ.
Import Qcbc QcVn QiM QfL Qdb Qov BBCopy Qlr Qjk Qai Qan QaF Qaj QiC.
Import QeZ QcL5 QcL6 QbNt QY QbAa QZ QbV Qzt QrY QHx Qb0 Qav QbO QbK Qau Qcw Qes QbSB Qlz Qxr QcUz.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qcgx QmA QcKa.
Section Regions.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Definition Yiq1(s:state 64 HostMemory.HostMemory)lower:=forall a b(op:word 8),YwX L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->~Ykn op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)Yfr -> ~List.In(w2n op)Ym5 ->evaluate(YA,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Yby a msg ->Yby b msg.
Definition Yiq2(s:state 64 HostMemory.HostMemory)lower:=forall a b(op:word 8),YwX L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->~Ykn op ->w2n op<>64 ->w2n op<>92 ->YHL(w2n op) ->evaluate(YA,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Yby a msg ->Yby b msg.
Theorem Yiq3 input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n YG<=w2n arr+128 ->w2n arr+128<=w2n tx ->Yj5 head lower L ->
(forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first L x) ->Yiq1 head lower ->Yiq2 head lower.
Proof.
intros D start M U P Root Low Floor Fuel Heads Write.
intros a b op Edge0 At Fetch No Ar Hash Temp Cases E Time Origin Live Next Bound.
destruct(classic(List.In(w2n op)Yfr))as[Writer|Reader].
{ destruct(classic(List.In(w2n op)Ym5))as[InLog|Other].
2:{ exact(Write a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound). }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &_) &
((_&Full) &Floors&_) &_).
assert(Chain:YaM pre ev rec tail)by exact(conj(proj1(proj1 X))(conj(proj1(proj2(proj1 X)))Spill)).
destruct(Full ev rec tail Chain)as((l&Inv) &_).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Logs:YMl(Yl a)ev rec l)by(rewrite Eq;exact(Yg1N pre ev rec tail l Fr Inv)).
pose proof(Yi1W pre a ev msg _(f_equal(@memory 64 _)Eq)
(Floors ev rec tail Chain ev rec(or_introl eq_refl)) (proj2(proj1 Logs)))as After.
pose proof(proj1(YGv start a pre(proj1 M)Site Eq(Fuel pre Prefix On Cut History a op Eq At Fetch(or_intror(or_intror InLog)))))as Copy.
pose proof(Ymp start pre Yb7 lower M(Yae guestAst _ s0 D)U P eq_refl(Yn _ _ _ _ _ _ Root(Yck head pre Prefix))ltac:(lia))as A.
assert(Arena:Y8 a)by(change(Y8(Yl a));now rewrite Eq).
assert(Entry:Yaz a ev rec)by(change(Yaz(Yl a)ev rec);now rewrite Eq).
assert(Bf:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
assert(Range:160<=w2n op<=164)by(destruct InLog as[H|[H|[H|[H|[H|[]]]]]];lia).
pose proof(proj1(proj1(proj1 Live)))as(hp&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Fst&LimitHp&_).
change(w2n hp<=scratchStart)in Max.
assert(Storage:YGi a ev l hp(fun x=>w2n x+8<=w2n msg+176)).
{ change(YMl a ev rec l)in Logs.
destruct Logs as((_&l' &data&n0&cap&Slot&Vec&Min&High&Pos&Fit&End&_) &_&Addr).
rewrite Addr in Slot;injection Slot as<-.
exists data,n0,cap;refine(conj Ptr(conj Max(conj Vec(conj Pos(conj Fit(conj Min(conj High(conj End _)))))))).
intros c Small;split;[lia|left].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[Heap|Scratch];[|lia].
specialize(After l data Addr(proj1 Vec)Heap);lia. }
destruct(Yi2w start a b ev rec l(w2n op)hp _ Storage M Site Range Fetch(path_mapped _ _ _ _ M Site)Fr Gap Entry Logs Bf Arena Copy E)as(_&_&_&W&_).
refine(Yrv a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros x[_ Hi];exact(W x Hi). }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
pose proof(proj1(proj1(Heads pre History On Cut)))as Bank.
assert(Kind:Ymy a(w2n op)).
{ unfold Ymy.
destruct Cases as[Bad|[Ranges|[LoadOp|[HashOp|[Ret|Rev]]]]].
- contradiction.
- destruct(YGv start a pre(proj1 M) (Yn _ _ _ _ _ _ Root At)Eq(Fuel pre Prefix On Cut History a op Eq At Fetch(or_introl Ranges)))as(Copy&Store).
assert(Split:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ cbn in Ranges;intuition congruence. }
destruct Split as[C|S];[right;left;exact(conj C Copy)|right;right;right;right;exact(conj S Store)].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev. }
pose proof Live as((((hp&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Fst&LimitHp&_) &_) &_) &Stack).
destruct(YiVn input ctxt s0 k head pre a b lower(w2n op)hp D M U P Root At Prefix Cut Eq Bank Ptr Max Stack Kind Fetch E)as(_&_&W).
refine(Yrv a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros x[Lo Hi];apply W;lia.
Qed.
Theorem Yiq4 input ctxt s0 k s lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver s ->YhA start pl ->w2n pl<=w2n arr+128 ->w2n(YE bs)+64<=w2n arr+128 ->YbO bs tx log bo arr floor ->Yiq2 s lower ->Yipz bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower.
Proof.
intros D start M Head Digit Pl KeyEnd(Bl&End&Gap&Arr&Floor)Writers.
intros a b op Edge0 At Fetch No Call Cut Origin Live Next Bound.
pose proof(Yn _ _ _ _ _ _ Head At)as Site.
pose proof Live as(((Reg&_) &_) &Stack).
destruct Reg as(hp&os&fs&warm&H&Al&Max&BL&TL&MF&Fst&LimitHp&Bs&_).
change(w2n hp<=scratchStart)in Max.
destruct(classic(Ykn op))as[Ar|Ar].
{ destruct(YgLf input ctxt s0 k a b op pl D M Site Ar Fetch Call Digit Stack)as(_&_&_&_&W).
refine(Yrv a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros x[Lo Hi];apply W;lia. }
destruct(N.eq_dec(w2n op)64)as[Hash|Hash].
{ change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Hash in Fetch.
destruct Stack as(ev&rec&Fr&Small&Space&St).
destruct(YgLV start a b ev rec _ bs M Site ancestor_byte_checked Fetch Fr Small Space St Bs ltac:(lia)Call)as(_&_&W).
refine(Yrv a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros x[Lo Hi];apply W;[right|];lia. }
destruct(N.eq_dec(w2n op)92)as[Temp|Temp].
2:{ exact(Writers a b op Edge0 At Fetch No Ar Hash Temp(YgD1 a op Ar Hash Temp No)Call Cut Origin Live Next Bound). }
unfold w2w in Fetch;rewrite Temp in Fetch.
destruct Stack as(ev&rec&Fr&Small&Space&St).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YKh input ctxt s0 k a D Site)as(bs0&kb&A&B&Key&Before).
rewrite Bs in B;injection B as<-.
assert(Sk:forall q u,reached YA a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ylm input ctxt s0 k a q u D Site R)as(b' &B' &K').
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ma)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
destruct(Y6G input ctxt s0 k a b ev rec kb(YE bs)D Site Fetch Fr Small Space St Key Sk ltac:(lia)ltac:(lia)Call)as(_&_&W).
refine(Yrv a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros x[Lo Hi];apply W;[unfold YS5;lia|lia].
Qed.
End Regions.
End Qcgy.
Module Qcgz.
Import QaR.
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
Import HostMemory.
Import Qcbd QYw QcJm QcVX.
Import QcUz QY Qan Qcbe Qcbf.
Import QeZ Qgf QfL QiE Qar QU Qdz QdW Qb0 Qes QaJ FrameIterationWork Qba QbV QaF QoG Qa1 QaK QbO Qku Qai Qcr QqQ Qce QJ Qac Qah Qcbo QfO Qlz Qcbg Qms Qjk Qiu QlX QcN QiL Qaa QN Qaq Qas QG Qa8 Qae Qcu Qad.
Import Qwo Qaz.
Import Qov BBCopy QbK.
Import Qcbr Qm4 Qid Qcc2 Qqu Qee Qmq Qj3 QkG QaA QaR QaD QRr Qx1 Qaj Qfo Qcc3 QdY Qhr QhU Qab QQ Qap Qxr QeX Qcgy QmA.
Open Scope N_scope.
Local Opaque evaluate Yh.
Section Regions.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Definition Yiq5(s:state 64 HostMemory.HostMemory)lower:=forall a b(op:word 8),YwX L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->~Ykn op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)Yfr -> ~List.In(w2n op)Ym5 ->evaluate(YA,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Yby a msg ->w2n op<>93 ->Yby b msg.
Theorem history_tstore_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(forall p len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->reached QG.entry_call start driver head ->w2n(YE bs)+64<=w2n arr+128 ->YbO bs tx log bo arr floor ->
(forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first L x) ->Yiq5 head lower ->Yiq1 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start Sub Root Key(Bl&End&Gap&Arr&Floor)Heads Sites.
intros a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound.
destruct(N.eq_dec(w2n op)93)as[Store|Miss].
2:{ exact(Sites a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound Miss). }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&_) &_) &_&_&Journal).
destruct(YaN _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:Yaz a ev rec)by(change(Yaz(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygb a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya5(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(Tables&_&_&_&_&_&_&J&Cap).
unfold w2w in Fetch;rewrite Store in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fm&Mf&Fh&_).
refine(Yrv a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros x[Lo Hi].
assert(Mode:journal_word a bs tx log msg fence first x).
{ exists owns,fence,(w2n first-w2n fence).
split;[exact R|split;[exact(Sub _ _(or_intror(conj eq_refl eq_refl)))|split;[right;split;[lia|left;lia]|]]].
unfold YB;lia. }
exact(transient_packet_observe input ctxt s0 k a b ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x
D(Yn _ _ _ _ _ _ Root At)Fetch E Entry Fr Space Tables Bl ltac:(lia)J Cap Mode).
Qed.
Definition Yiq6(s:state 64 HostMemory.HostMemory)lower:=forall a b(op:word 8),YwX L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->~Ykn op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)Yfr -> ~List.In(w2n op)Ym5 ->evaluate(YA,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Yby a msg ->w2n op<>93 ->w2n op<>71 ->
(forall ev,YF a ev ->Yt1(w2w op)<=Ybj a ev 16/\0<Ybj a ev 16) ->Yy a<>Yy s ->Yby b msg.
Theorem history_self_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall p len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->reached QG.entry_call start driver head ->w2n(YE bs)+64<=w2n arr+128 ->YbO bs tx log bo arr floor ->w2n YG<=w2n bs ->Yi5 head msg owns ->
(forall ev,YF head ev ->Ybj head ev 16=0) ->
(forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first L x) ->Yiq6 head lower ->Yiq5 head lower.
Proof.
intros D start U P Sub Root Key(Bl&End&Gap&Arr&Floor)Sponge Query EmptyHead Heads Sites.
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss.
destruct(N.eq_dec(w2n op)71)as[Byte|Missing].
2:{ assert(Ne:w2n op<>74)by(intro Yes;apply NotAr;right;rewrite Yes;cbn;auto).
assert(Operands:forall ev,YF a ev ->Yt1(w2w op)<=Ybj a ev 16/\0<Ybj a ev 16).
{ intros ev Active;destruct(Yest a op ev No Active)as(Enough&Empty).
split;[exact Enough|].
destruct(N.eq_dec(Ybj a ev 16)0)as[Zero|Pos];[|lia].
destruct(Empty Zero)as[Same|[Bad|[]]];congruence. }
refine(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Missing Operands _).
intro Same;pose proof(f_equal snd Same:globals a=globals head)as Gl;pose proof(f_equal fst Same:memory a=memory head)as Mem.
destruct Live as(_&ev&rec&Fr&Small&Space&St).
pose proof(proj1 St)as Ev;pose proof(proj2(Operands ev Ev))as Positive.
assert(EvH:YF head ev)by(unfold YF;now rewrite<-Gl).
specialize(EmptyHead ev EvH);unfold Ybj,Yj in Positive,EmptyHead;rewrite Mem,EmptyHead in Positive;lia. }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_) &Keys) &_&Targets&Journal).
destruct(YaN _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:Yaz a ev rec)by(change(Yaz(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygb a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya5(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(Tables&_).
pose proof(Yvn a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Tables(proj2(proj1 Live))ltac:(lia))as Ix.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaM pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(Target:Yk0 bs tx msg fence first pre ev).
{ destruct(classic(YsX pre ev rec tail))as[Saved|Missing].
- exact(Yt5 pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yuj head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre)))
(Yuk head bs msg pre ev rec tail(proj1 Targets)Chain Missing)). }
unfold w2w in Fetch;rewrite Byte in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fm&Mf&Fh&_).
refine(Yrv a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros addr[Low High];change(w2n Yz)with scratchStart in Max.
assert(Watch:exists c len,owns c len/\YB c len addr).
{ exists fence,(w2n first-w2n fence);split;[exact(Sub _ _(or_intror(conj eq_refl eq_refl)))|unfold YB;lia]. }
refine(history_selfbalance_cell input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D U P(Yn _ _ _ _ _ _ Root At)Fetch E ltac:(lia)Entry Fr Space Ix(YfP bs tx msg fence first pre a ev Eq Target)Sponge owns R addr ltac:(lia)ltac:(lia)_).
exact Watch.
Qed.
Definition Yiq7(s:state 64 HostMemory.HostMemory)lower:=forall a b(op:word 8),YwX L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->~Ykn op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)Yfr -> ~List.In(w2n op)Ym5 ->evaluate(YA,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Yby a msg ->w2n op<>93 ->w2n op<>71 ->
(forall ev,YF a ev ->Yt1(w2w op)<=Ybj a ev 16/\0<Ybj a ev 16) ->Yy a<>Yy s ->~((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60) ->Yby b msg.
Theorem history_account_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n(YE bs)+64<=w2n arr+128 ->YbO bs tx log bo arr floor ->
(forall p len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->panSem.code start=Yh ->Yj5 head lower L ->
(forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first L x) ->Yiq7 head lower ->Yiq6 head lower.
Proof.
intros D start U P Root Key(_&JL&BO&Arr&_)Sub CodeStart Fuel Heads Sites.
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff.
destruct(classic(((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60)))as[Kind|Else].
2:{ exact(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff Else). }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) &Targets&Journal).
destruct(YaN _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:Yaz a ev rec)by(change(Yaz(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygb a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya5(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof T as(ptr&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yfw input ctxt s0 k a bs tx D(Yn _ _ _ _ _ _ Root At)Bs Ts Fit ltac:(lia))as Order.
pose proof(Yic a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaM pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&Xi) &_).
pose proof(Yhq pre a root stack ev rec tail l Nest(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(Yil start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(Yku pre a bs tx msg fence first _(f_equal(@memory 64 _)Eq)
(f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
assert(Copy:w2n op=60 ->Yd9 a).
{ intro Code;exact(proj1(YGv start a pre CodeStart(Yn _ _ _ _ _ _ Root At)Eq(Fuel pre Prefix On Cut History a op Eq At Fetch(or_intror(or_introl Code))))). }
assert(BufA:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
unfold w2w in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fence0&Mf&Fh&_).
refine(Yrv a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros addr[Low High];change(w2n Yz)with scratchStart in Max.
assert(Watch:exists c len,owns c len/\YB c len addr).
{ exists fence,(w2n first-w2n fence);split;[exact(Sub _ _(or_intror(conj eq_refl eq_refl)))|unfold YB;lia]. }
refine(history_account_cell input ctxt s0 k a b(w2n op)lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak
D Kind Copy BufA(Yn _ _ _ _ _ _ Root At)U P Sponge Nest Xa Res Handles(proj2 Links)Fetch E ltac:(lia)Order addr ltac:(lia)ltac:(lia)_).
split;[reflexivity|exists owns;split;[exact R|split;[lia|exact Watch]]].
Qed.
End Regions.
End Qcgz.
Module Qch0.
Import QfM QaR.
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
Import HostMemory.
Import Qcbd QYw QcJm QcVX.
Import QcUz QY Qan Qcbe Qcbf.
Import QeZ Qgf QfL QiE Qar QU Qdz QdW Qb0 Qes QaJ FrameIterationWork Qba QbV QaF QoG Qa1 QaK QbO Qku Qai Qcr QqQ Qce QJ Qac Qah Qcbo QfO Qlz Qcbg Qms Qjk Qiu QlX QcN QiL Qaa QN Qaq Qas QG Qa8 Qae Qcu Qad.
Import Qwo Qaz.
Import Qov BBCopy QbK.
Import Qcbr Qm4 Qid Qcc2 Qqu Qee Qmq Qj3 QkG QaA QaR QaD QRr Qx1 Qaj Qfo Qcc3 QdY Qhr QhU Qab QQ Qap Qxr QeX Qcgy QmA.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qcgz Qfm QaI Qaq.
Definition Yiq8(msg p:word 64)(n:N):=p=msg/\n=176.
Lemma Yiq9 {F}(s:state 64 F)bs tx msg fence first owns:Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->Y7 s bs tx msg fence first(Yiq8 msg).
Proof.
intros(h&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm& (Gr&Pairs) &ND&Bounds)Own.
pose proof(Bounds _ _ Own)as(Min&_).
exists h,os,fs,ws;do 13(split;[assumption|]).
split;[split;[|exact Pairs]|split;[exact ND|intros b k[-> ->];lia]].
intros r I;destruct(Gr r I)as(R&Ap);split;[exact R|intros b k c l[-> ->]P].
pose proof(Ap _ _ c l Own P);unfold YV in*;lia.
Qed.
Section Regions.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Definition YiqA(s:state 64 HostMemory.HostMemory)lower:=forall a b(op:word 8),YwX L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->~Ykn op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)Yfr -> ~List.In(w2n op)Ym5 ->evaluate(YA,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Yby a msg ->w2n op<>93 ->w2n op<>71 ->
(forall ev,YF a ev ->Yt1(w2w op)<=Ybj a ev 16/\0<Ybj a ev 16) ->Yy a<>Yy s ->~((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60) ->w2n op<>85 ->Yby b msg.
Theorem YiqB input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n(YE bs)+64<=w2n arr+128 ->YbO bs tx log bo arr floor ->Yi5 head msg owns ->
(forall p len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->panSem.code start=Yh ->YqA start(lower+1) ->
(forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall a,YdE L head a lower ->exists frames,YfG bs pl rows n bo arr tx log buf msg fence first a frames) ->YiqA head lower ->Yiq7 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Root Key(_&JL&BO&Arr&_)Query Sub CodeStart Lights Heads Stored Sites.
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff Else.
destruct(N.eq_dec(w2n op)85)as[Yes|No85].
2:{ exact(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff Else No85). }
destruct Lights as(_&_&_&_&_&Ready&_).
pose proof(YiiD start head a b L lower op 85 _ Root(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))Ready Edge0 At Fetch No Writer E Yes)as Memory.
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) &Targets&Journal).
destruct(YaN _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:Yaz a ev rec)by(change(Yaz(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygb a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya5(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof T as(ptr&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yfw input ctxt s0 k a bs tx D(Yn _ _ _ _ _ _ Root At)Bs Ts Fit ltac:(lia))as Order.
pose proof(Yic a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaM pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&Xi) &_).
pose proof(Yhq pre a root stack ev rec tail l Nest(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
assert(BufA:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
unfold w2w in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
rewrite Yes in Fetch.
assert(Here:YdE L head a lower)by(exists pre;exact(conj Prefix(conj On(conj Cut(conj Eq History))))).
destruct(Stored a Here)as(frames&Storage).
assert(Target:Yk0 bs tx msg fence first pre ev).
{ destruct(classic(YsX pre ev rec tail))as[Saved|Missing].
- exact(Yt5 pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yuj head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre)))
(Yuk head bs msg pre ev rec tail(proj1 Targets)Chain Missing)). }
pose proof(Yiq9 a bs tx msg fence first owns R(Sub _ _(or_intror(conj eq_refl eq_refl))))as Reg.
assert(Away:YfM(Yiq8 msg)a).
{ intros ws0 it H p len[-> ->]c size Seg.
destruct(proj1 Storage)as(ws1&other&Gaps&_&H1&_).
destruct(live_cache_unique a ws0 it ws1 other H H1)as(-> & ->).
exact(proj2(proj2(Gaps c size Seg))). }
refine(Yrv a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros addr WordIn.
refine(history_store_dispatch_region input ctxt s0 k(lower+1)a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak frames(Yiq8 msg)D(Yn _ _ _ _ _ _ Root At)Fetch E Xa Fr Space(proj2 Links)_ _(proj2(proj1 Live))
(YfP bs tx msg fence first pre a ev Eq Target)ltac:(lia) (Memory ev rec Entry Fr Space)BufA Bl _ End Storage
Reg Away ltac:(intros p len0[-> ->];right;lia)Sponge(Yej b bs tx msg fence first _ owns(proj1(proj1(proj1 Next)))Sub)msg 176 addr(conj eq_refl eq_refl)ltac:(lia)WordIn).
{ intros p0 s1 f args body ls sh Ok Get Call Ent Cut1;exact(U p0 s1 f args body ls sh Ok Get Call Ent ltac:(lia)). }
{ intros tag st scratch frame Reach Cut1;exact(P tag st scratch frame Reach ltac:(lia)). }
exact(Yy9 input ctxt s0 k a bs tx log D(conj CodeStart(Qaj.YR _ _ _ D))
(Yn _ _ _ _ _ _ Root At)Bs Ts Jname Fit).
Qed.
End Regions.
End Qch0.
Module Qch1.
Import QfM QaR.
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
Import HostMemory.
Import Qcbd QYw QcJm QcVX.
Import QcUz QY Qan Qcbe Qcbf.
Import QeZ Qgf QfL QiE Qar QU Qdz QdW Qb0 Qes QaJ FrameIterationWork Qba QbV QaF QoG Qa1 QaK QbO Qku Qai Qcr QqQ Qce QJ Qac Qah Qcbo QfO Qlz Qcbg Qms Qjk Qiu QlX QcN QiL Qaa QN Qaq Qas QG Qa8 Qae Qcu Qad.
Import Qwo Qaz.
Import Qov BBCopy QbK.
Import Qcbr Qm4 Qid Qcc2 Qqu Qee Qmq Qj3 QkG QaA QaR QaD QRr Qx1 Qaj Qfo Qcc3 QdY Qhr QhU Qab QQ Qap Qxr QeX Qcgy QmA.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qcgz Qfm QaI Qaq.
Import Qch0.
Section Regions.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Definition YiqC(s:state 64 HostMemory.HostMemory)lower:=forall a b(op:word 8),YwX L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->~Ykn op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)Yfr -> ~List.In(w2n op)Ym5 ->evaluate(YA,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Yby a msg ->w2n op<>93 ->w2n op<>71 ->
(forall ev,YF a ev ->Yt1(w2w op)<=Ybj a ev 16/\0<Ybj a ev 16) ->Yy a<>Yy s ->~((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60) ->w2n op<>85 ->w2n op<>84 ->Yby b msg.
Theorem YiqD input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n(YE bs)+64<=w2n arr+128 ->YbO bs tx log bo arr floor ->
(forall p len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->
(forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall a,YdE L head a lower ->exists frames,YfG bs pl rows n bo arr tx log buf msg fence first a frames) ->YiqC head lower ->YiqA bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Root Key(_&JL&BO&Arr&_)Sub Heads Stored Sites.
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff Else No85.
destruct(N.eq_dec(w2n op)84)as[Yes|No84].
2:{ exact(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff Else No85 No84). }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) &Targets&Journal).
destruct(YaN _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:Yaz a ev rec)by(change(Yaz(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygb a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya5(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof T as(ptr&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yfw input ctxt s0 k a bs tx D(Yn _ _ _ _ _ _ Root At)Bs Ts Fit ltac:(lia))as Order.
pose proof(Yic a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaM pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&Xi) &_).
pose proof(Yhq pre a root stack ev rec tail l Nest(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
assert(BufA:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
unfold w2w in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
rewrite Yes in Fetch.
assert(Here:YdE L head a lower)by(exists pre;exact(conj Prefix(conj On(conj Cut(conj Eq History))))).
destruct(Stored a Here)as(frames&Storage).
pose proof(Yiq9 a bs tx msg fence first owns R(Sub _ _(or_intror(conj eq_refl eq_refl))))as Reg.
assert(Away:YfM(Yiq8 msg)a).
{ intros ws0 it H p len[-> ->]c size Seg.
destruct(proj1 Storage)as(ws1&other&Gaps&_&H1&_).
destruct(live_cache_unique a ws0 it ws1 other H H1)as(-> & ->).
exact(proj2(proj2(Gaps c size Seg))). }
refine(Yrv a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros addr WordIn.
exact(history_sload_region input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first tail l aa ak
D(Yn _ _ _ _ _ _ Root At)Fetch E Xa Fr Space(proj2 Links)U P ltac:(lia)BufA(proj1 Storage)
(Yiq8 msg)Away ltac:(intros p len0[-> ->];lia)
(Yiq8 msg)Reg msg 176 addr(conj eq_refl eq_refl) (conj eq_refl eq_refl)ltac:(lia)WordIn).
Qed.
End Regions.
End Qch1.
Module Qch2.
Import QfM QaR.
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
Import HostMemory.
Import Qcbd QYw QcJm QcVX.
Import QcUz QY Qan Qcbe Qcbf.
Import QeZ Qgf QfL QiE Qar QU Qdz QdW Qb0 Qes QaJ FrameIterationWork Qba QbV QaF QoG Qa1 QaK QbO Qku Qai Qcr QqQ Qce QJ Qac Qah Qcbo QfO Qlz Qcbg Qms Qjk Qiu QlX QcN QiL Qaa QN Qaq Qas QG Qa8 Qae Qcu Qad.
Import Qwo Qaz.
Import Qov BBCopy QbK.
Import Qcbr Qm4 Qid Qcc2 Qqu Qee Qmq Qj3 QkG QaA QaR QaD QRr Qx1 Qaj Qfo Qcc3 QdY Qhr QhU Qab QQ Qap Qxr QeX Qcgy QmA.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qcgz Qfm QaI.
Import Qch0 QeZ QfL Qdb QdW Qb0 QaJ Qba Qap QaF QoG QjB Qa1 QaK Qcr QJ Qah Qch1 QfO Qxr Qlz Qms Qiu QeX QcN QN Qaq Qas QG Qa8 Qae Qcu Qad.
Section Regions.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Definition YiqE(s:state 64 HostMemory.HostMemory)lower:=forall a b(op:word 8),YwX L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->List.In(w2n op)Yn2 ->evaluate(YA,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Yby a msg ->
(forall ev,YF a ev ->Yt1(w2w op)<=Ybj a ev 16/\0<Ybj a ev 16) ->Yy a<>Yy s ->Yby b msg.
Definition YiqF(s:state 64 HostMemory.HostMemory)lower:=forall a b,reached driver s YA a ->eval a Yaq=Some(ValWord(n2w 255)) ->evaluate(YA,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Yby a msg ->
(forall ev,YF a ev ->0<Ybj a ev 16) ->
(forall ev rec,Yaz a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yu3 a ev rec) ->Yby b msg.
Theorem YiqG input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n(YE bs)+64<=w2n arr+128 ->YbO bs tx log bo arr floor ->
(forall p len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->
(forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall a,YdE L head a lower ->exists frames,YfG bs pl rows n bo arr tx log buf msg fence first a frames) ->w2n YG<=w2n bs ->Yi5 head msg owns ->
(forall ev,YF head ev ->Ybj head ev 16=0) ->panSem.code start=Yh ->Yj5 head lower L ->YqA start(lower+1) ->YiqE head lower ->YiqF head lower ->Yiq1 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Site Key Bounds Sub Active Stored Sponge Query Empty Code Fuel Light Launch Destroy.
refine(Qcgz.history_tstore_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower
D Sub Site Key Bounds Active _).
refine(Qcgz.history_self_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower
D U P Sub Site Key Bounds Sponge Query Empty Active _).
refine(Qcgz.history_account_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower
D U P Site Key Bounds Sub Code Fuel Active _).
refine(YiqB bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower
D U P Site Key Bounds Query Sub Code Light Active Stored _).
refine(YiqD bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower
D U P Site Key Bounds Sub Active Stored _).
destruct Light as(_&_&Ready&_).
assert(Heads:forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->YbS start x)by(intros x Past On Cut;exact(proj1(proj1(Active x Past On Cut)))).
intros a b op Edge0 At Fetch No _ _ _ Writer NotLog Run Time Origin Live Next Bound
N93 N71 Operands Diff Excl N85 N84.
assert(N49:w2n op<>49)by tauto.
assert(N63:w2n op<>63)by tauto.
assert(N59:w2n op<>59)by tauto.
assert(N60:w2n op<>60)by tauto.
destruct(N.eq_dec(w2n op)255)as[Yes|No255].
- pose proof(YiiD start head a b L lower op 255 _ Site Heads Ready Edge0 At Fetch No Writer Run Yes)as Fields.
unfold w2w in Fetch;rewrite Yes in Fetch.
exact(Destroy a b At Fetch Run Time Origin Live Next Bound(fun ev A=>proj2(Operands ev A))Fields).
- refine(Launch a b op Edge0 At Fetch No _ Run Time Origin Live Next Bound Operands Diff).
clear -Writer NotLog N93 N71 N49 N63 N59 N60 N84 N85 No255.
unfold Yfr in Writer;unfold Ym5 in NotLog;unfold Yn2.
cbn[List.In]in Writer,NotLog|-*.
repeat(destruct Writer as[W|Writer];[first[congruence|exfalso;apply NotLog;tauto|tauto]|]);contradiction.
Qed.
End Regions.
End Qch2.
Module Qch3.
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
Import HostMemory.
Import QaA Qgf Qtv Qee Qfo Qar Qdz QdW Qb0 Qes Qba QbV QaF QbK Qwo Qa1 QaK QbO QjN Qku Qai Qcr QqQ Qce QJ Qac Qah Qm4 QfO QccU QccV Qlz Qms Qjk Qiu Q0Y QlX Qmq Qie Qid Qj3 QkG QcN QiL Qaa QN Qaq Qas QG Qaz Qae QnR Qcu Qad QeZ QoG QaJ QQ Qxr Quz QuJ Qav Qaj Qccf Qab Qa8.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Qch2 QmA.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Definition YiqH(s:state 64 HostMemory.HostMemory)lower:=forall a b(op:word 8),YwX L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->((w2n op=241 \/w2n op=242) \/w2n op=240 \/w2n op=245) ->evaluate(YA,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Yby a msg ->
(forall ev,YF a ev ->Yt1(w2w op)<=Ybj a ev 16/\0<Ybj a ev 16) ->Yy a<>Yy s ->Yby b msg.
Theorem YiqI input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n(YE bs)+64<=w2n arr+128 ->
(forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first L x) ->w2n arr+128<=w2n tx ->
(forall p len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->YiqH head lower ->YiqE bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Root Key Heads Arr Sub Rest.
intros a b op Edge0 At Fetch No Byte E Time Origin Live Next Bound Pop Diff.
destruct(classic(w2n op=244 \/w2n op=250))as[Kind|Other].
2:{ refine(Rest a b op Edge0 At Fetch No _ E Time Origin Live Next Bound Pop Diff).
unfold Yn2 in Byte;cbn[List.In]in Byte;intuition congruence. }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) &Targets&Journal).
destruct(YaN _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:Yaz a ev rec)by(change(Yaz(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygb a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya5(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof(Yic a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(BufA:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fence0&Mf&Fh&_).
refine(Yrv a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros addr WordIn.
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof(Ylc input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site Handles)as Layout.
destruct(proj2(proj2 Links))as((fl&Rows) &Child).
destruct(YB6 a fl ev aa ak msg Rows Child)as(W1&W2).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ E)as Clock.
pose proof(YyM start a lower M(Qav.Yae _ _ _ D)U P Site ltac:(lia))as Arena.
pose proof WordIn as(Low&High).
refine(history_quiet_dispatch addr input ctxt s0 k lower a b(w2n op)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D U P Site E ltac:(lia)Kind Fetch Fr Space Entry BufA Arena T Layout Child W1 W2 ltac:(lia)_).
pose proof(proj1(proj1(proj2 Layout)))as BlockFloor.
split;[reflexivity|exists owns;split;[exact R|split;[lia|]]].
exists fence,(w2n first-w2n fence);split;[exact(Sub _ _(or_intror(conj eq_refl eq_refl)))|unfold YB;lia].
Qed.
End History.
End Qch3.
Module Qch4.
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
Import HostMemory.
Import Quz Qxo QfL Qdb QT QuJ Qav QaJ FrameIterationWork Qap Qf1 Qaj QoG QQ Qje QaE Qxr Qcco Qccg QeX Qdt QjE QdC Qat Qa8 Qau.
Import QaA Qgf Qtv Qee Qfo Qar Qdz QdW Qb0 Qes Qba QbV QaF QbK Qwo Qa1 QaK QbO QjN Qku Qai Qcr QqQ Qce QJ Qac Qah Qm4 QfO QccU QccV Qlz Qms Qjk Qiu Q0Y QlX Qmq Qie Qid Qj3 QkG QcN QiL Qaa QN Qaq Qas QG Qaz Qae QnR Qcu Qad Qccp Qcd5 QkQ Qi8 QcOV QwO Ql9 QY Qlx Qt7 Qcx.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Qcd6 Qch3 Qch0 QmA Qcco.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Theorem YiqJ input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start driver head ->YbY start lower ->YbO bs tx log bo arr floor ->Yi5 head msg owns ->w2n(YE bs)+64<=w2n arr+128 ->
(forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall p len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->YiqH bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Root Seeds Bounds Query Key Heads Sub.
intros a b op Edge0 At Fetch No Byte E Time Origin Live Next Bound Pop Diff.
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) &Targets&Journal).
destruct(YaN _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:Yaz a ev rec)by(change(Yaz(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygb a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya5(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof(Yic a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(BufA:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fence0&Mf&Fh&_).
pose proof(Yiq9 a bs tx msg fence first owns R(Sub _ _(or_intror(conj eq_refl eq_refl))))as Reg.
refine(Yrv a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros addr WordIn.
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof(Ylc input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site Handles)as Layout.
destruct(proj2(proj2 Links))as((fl&Rows) &Child).
destruct(YB6 a fl ev aa ak msg Rows Child)as(W1&W2).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ E)as Clock.
pose proof(YyM start a(lower+1)M(Qav.Yae _ _ _ D)U P Site ltac:(lia))as Arena.
pose proof WordIn as(Low&High).
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaM pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(Target:Yk0 bs tx msg fence first pre ev).
{ destruct(classic(YsX pre ev rec tail))as[Saved|Missing].
- exact(Yt5 pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yuj head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre)))
(Yuk head bs msg pre ev rec tail(proj1 Targets)Chain Missing)). }
destruct(Seeds lower(N.le_refl _))as(_&_&_&_&_&Launch&_).
destruct(Launch head bs pl rows n bo arr tx log buf msg fence first L Root ltac:(intros x Fx;exists owns;exact(conj(proj1(proj1(proj1 Fx)))Query)))as(Paid&Cr&Warm&_).
destruct Byte as[Kind|Kind].
{ pose proof(Yijd start head a b L lower op Root(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))Paid Edge0 At Fetch No Kind E ev rec Entry Fr Space BufA Arena)as Fields.
destruct Bounds as(_&JL&BO&Arr&_).
exact(history_paid_dispatch_word(Yiq8 msg)msg 176 addr input ctxt s0 k(lower+1)a b(w2n op)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D U P Site E ltac:(lia)Kind Fetch Fr Space Entry Arena Layout Child W1 W2 BufA T(YfP bs tx msg fence first pre a ev Eq Target)Jname Fields Reg(conj eq_refl eq_refl)WordIn ltac:(lia)ltac:(lia)ltac:(lia)).
}
pose proof(Yijl input ctxt s0 k head a b L lower op D U P Root(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))Warm Cr Edge0 At Fetch No Kind E ev rec Entry Fr Space BufA Arena)as Ready.
destruct Bounds as(_&JL&BO&Arr&_).
destruct(proj2 Full ev rec tail Chain)as((l&Xi) &_).
pose proof(Yhq pre a root stack ev rec tail l Nest(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(Yil start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(Yku pre a bs tx msg fence first _(f_equal(@memory 64 _)Eq)
(f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
pose proof T as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct(proj2(proj1 Live)bs tx Bs Ts)as(Fields&TxRows&_).
refine(history_creation_dispatch_word(Yiq8 msg)msg 176 addr root stack tail l input ctxt s0 k(lower+1)a b ev rec bs pl rows n bo arr tx log msg fence first buf(w2n op)D Reg(conj eq_refl eq_refl)WordIn ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fetch U P Site Kind E ltac:(lia)Nest Xa Arena BufA Layout(YfP bs tx msg fence first pre a ev Eq Target)Res Ready _ _ Jname Fields TxRows).
- rewrite !Ybp;exact(f_equal panSem.Word(proj1 Child)).
- intros h0 P0.
destruct(YxR a bs tx h0 msg fence first owns ev fl aa ak R P0 Rows(proj1 Child)(proj2 Child))as(A&_&_&_&Ra&_).
exists aa;split;[rewrite A,(proj1 Child);apply Ybp|exact Ra].
Qed.
End History.
End Qch4.
Module Qch5.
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
Import HostMemory.
Import QaA Qgf Qtv Qee Qfo Qar Qdz QdW Qb0 Qes Qba QbV QaF QbK Qwo Qa1 QaK QbO QjN Qku Qai Qcr QqQ Qce QJ Qac Qah Qm4 QfO QccU QccV Qlz Qms Qjk Qiu Q0Y QlX Qmq Qie Qid Qj3 QkG QcN QiL Qaa QN Qaq Qas QG Qaz Qae QnR Qcu Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qch2 Qch0 QmA Qfm QfM QaR.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Theorem YiqK input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n(YE bs)+64<=w2n arr+128 ->YbO bs tx log bo arr floor ->Yi5 head msg owns ->
(forall p len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->
(forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->YhW bs pl rows n bo arr tx log buf msg fence first x) ->YiqF bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Root Key Bounds Query Sub Heads Every.
destruct Bounds as(_&JL&BO&_).
intros a b At Fetch E Time Origin Live Next Bound Positive Fields.
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) &Targets&Journal).
destruct(YaN _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:Yaz a ev rec)by(change(Yaz(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygb a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya5(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof T as(ptr&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yfw input ctxt s0 k a bs tx D(Yn _ _ _ _ _ _ Root At)Bs Ts Fit ltac:(lia))as Order.
pose proof(Yic a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaM pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&Xi) &_).
pose proof(Yhq pre a root stack ev rec tail l Nest(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(Yil start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(Yku pre a bs tx msg fence first _(f_equal(@memory 64 _)Eq)
(f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
assert(BufA:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fence0&Mf&Fh&_).
assert(Target:Yk0 bs tx msg fence first pre ev).
{ destruct(classic(YsX pre ev rec tail))as[Saved|Missing].
- exact(Yt5 pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yuj head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre)))
(Yuk head bs msg pre ev rec tail(proj1 Targets)Chain Missing)). }
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof(Ylc input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site Handles)as Layout.
pose proof(Yh5 bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Every pre History On Cut ev rec tail Chain))as Storage.
pose proof(proj2(Yil start pre bs tx msg fence first Full Pack Owned)ev rec tail Chain ev rec(or_introl eq_refl))as Log.
assert(Ca:YaM a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0&Cur0&_).
exact(conj Ev0(conj Cur0(Yie pre a ev rec _(f_equal(@memory 64 _)Eq)Spill))). }
pose proof(Yiq9 a bs tx msg fence first owns R(Sub _ _(or_intror(conj eq_refl eq_refl))))as Reg.
assert(Away:YfM(Yiq8 msg)a).
{ intros wc it H p len[-> ->]c size Seg.
destruct(proj1 Storage)as(ws1&other&Gaps&_&H1&_).
destruct(live_cache_unique a wc it ws1 other H H1)as(-> & ->).
exact(proj2(proj2(Gaps c size Seg))). }
refine(Yrv a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros addr WordIn.
refine(history_destruct_head(Yiq8 msg)msg 176 addr input ctxt s0 k a b ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l h
D U P Site Fetch E ltac:(lia)Layout(proj2(proj2(proj2 Links))) (YfP bs tx msg fence first pre a ev Eq Target)Jname(Fields ev rec Entry Fr Space)Bl End Ca Nest Xa Ptr BufA Res(YsI pre a bs tx msg fence first ev Eq Log)
(Yyt pre a msg Eq Pack)(YA0 pre a bs tx msg fence first Eq Owned)Storage
Reg Away(fun p len0 Q=>or_intror Q) (conj eq_refl eq_refl)WordIn ltac:(lia)).
Qed.
End History.
End Qch5.
Module Qch6.
Import QhQ Qie QfM QaR.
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
Import HostMemory.
Import Qcbd QYw QcJm QcVX.
Import QcUz QY Qan Qcbe Qcbf.
Import QeZ Qgf QfL QiE Qar QU Qdz QdW Qb0 Qes QaJ FrameIterationWork Qba QbV QaF QoG Qa1 QaK QbO Qku Qai Qcr QqQ Qce QJ Qac Qah Qcbo QfO Qlz Qcbg Qms Qjk Qiu QlX QcN QiL Qaa QN Qaq Qas QG Qa8 Qae Qcu Qad.
Import Qwo Qaz.
Import Qov BBCopy QbK.
Import Qcbr Qm4 Qid Qcc2 Qqu Qee Qmq Qj3 QkG QaA QaR QaD QRr Qx1 Qaj Qfo Qcc3 QdY Qhr QhU Qab QQ Qap Qxr QeX Qcgy QmA.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qcgz Qfm QaI.
Import Qch0 QeZ QfL Qdb QdW Qb0 QaJ Qba Qap QaF QoG QjB Qa1 QaK Qcr QJ Qah Qch1 QfO Qxr Qlz Qms Qiu QeX QcN QN Qaq Qas QG Qa8 Qae Qcu Qad Qch2 Qch3 Qch4 Qch5 Qcgx Qcb Qdt Qid QccW Qcbc.
Section Regions.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Theorem YiqL input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n(YE bs)+64<=w2n arr+128 ->YbO bs tx log bo arr floor ->
(forall p len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->
(forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall a,YdE L head a lower ->exists frames,YfG bs pl rows n bo arr tx log buf msg fence first a frames) ->w2n YG<=w2n bs ->Yi5 head msg owns ->
(forall ev,YF head ev ->Ybj head ev 16=0) ->panSem.code start=Yh ->Yj5 head lower L ->
(forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->YhW bs pl rows n bo arr tx log buf msg fence first x) ->YbY start lower ->mapped start ->YhA start pl ->w2n YG<=w2n pl ->w2n pl<=w2n arr+128 ->Yipz bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Site Key Bounds Sub Active Stored Sponge Query Empty Code Fuel Every Seeds M Digit Low PL.
destruct(Ycp _ _ _ U P)as(Uplus&Pplus).
destruct(Seeds lower(N.le_refl _))as(_&_&_&_&Light&_).
pose proof Bounds as(_&_&_&Arr&_).
refine(Yiq4 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k head lower D M Site Digit PL Key Bounds _).
refine(Yiq3 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k head lower D M U P Site(N.le_trans _ _ _ Low PL)Arr Fuel Active _).
refine(YiqG bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k head lower D U P Site Key Bounds Sub Active Stored Sponge Query Empty Code Fuel Light _ _).
- refine(YiqI bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k head lower D U P Site Key Active Arr Sub _).
exact(YiqJ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k head lower D Uplus Pplus Site Seeds Bounds Query Key Active Sub).
- exact(YiqK bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k head lower D U P Site Key Bounds Query Sub Active Every).
Qed.
End Regions.
End Qch6.
Module Qch7.
Import Qfq QcZL Qd6 Qayc.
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
Import QbI QHf QbNo Q96 QT QU QOw QcR QmG Qap QfQ QaF QbQk QnW QaU QRV QQ Qhy Qzg QdT Q9m Qao QJ Qqb QcN QeN QN SiteTracker Qb9t Q8W QLT Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters.
Import Qce QcQf QcQI.
Import extra.
Import SourceSemantics.
Import QaA Qgf Qb6 Qar QbD QdZ Qku QRr QiI Qaz QaQ.
Import Qb5A QbAY QbAZ Qb4B Q90 QcN QaI Qas Qaq QQ QG QN QJ Qaf Qaa Qab Qao SiteTracker QU QcR QY Qap Qad QaP Qae QT.
Open Scope N_scope.
Import Qb4B Qb9k QbH Qlk QaF QmG Qag QVC QbAc Qb9t QPR QLT QZ Qax Q91.
Local Abbreviation success:=(Yi guestFn_incorporate_child_on_success).
Import QcZt QU6 QcZ QcZL QcZs Qlz Qaa Qad QcZM Qwe QkW QbG Qfq Qayc QiI.
Section Body.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Lemma YiqM(pre en x z:state 64 HostMemory.HostMemory)child rec parent prev kind message rest site args body ls rt r:mapped en ->Ybh en ->YrH pre en child rec parent prev kind message rest ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n(YE bs)+59<=w2n tx ->lreach(Yi guestFn_finish_child)en site x ->YN site(strlit "incorporate_child_on_success")args ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->Ybs call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax call ->
(forall ev,YF x ev ->YH ev ->~Yevd call ev ->YidG bs tx msg fence first x ev) ->forall watch,YB msg 176 watch ->memory z watch=memory call watch.
Proof.
intros M EmptyEn(_&_&_&_&_&_&Low&Placed&High&Ev&Cur&Slot&_)Cover KeyGap Lex Here Enter call Body End R Packet watch Cell.
assert(Slot0:Yj en rec 0=panSem.Word parent)by(unfold Yj;rewrite(proj1 WORD_ADD_0);exact Slot).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Lex))as Mx.
assert(Empty:Ybh x)by exact(YqU _ _ _ _ _(Yac _ _ _ _ Lex)EmptyEn).
assert(Args:Ya x(strlit "child")child/\YF x parent/\site=Ydb).
{ destruct(Yg9G en x site args Lex Here)as[Arm|(ds&P&_&Switch&_& -> &Eq)].
- destruct(Yg9H en x site args Lex Here Arm)as(sn&mid&ds&v&_&_&_&_&P&_&Switch&_& -> &Eq).
split;[|exact(conj(Switch rec parent Cur Slot0)Eq)].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|].
rewrite(YTA en ds P);exact Ev.
- split;[unfold Ya;rewrite(YTA en ds P);exact Ev|exact(conj(Switch rec parent Cur Slot0)Eq)]. }
destruct Args as(Ch&Actual& ->).
destruct Here as(_& <-).
destruct(YcD x z(strlit "incorporate_child_on_success")_ body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
assert(B:body=success)by(rewrite(YDT _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
assert(Name:Ya call(strlit "child")child).
{ pose proof Enter as(vs&A&Lk&_);rewrite(proj1 Mx)in Lk.
assert(Fn:FLOOKUP Yh(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(success,One)))by(vm_compute;reflexivity).
destruct(Yd2 _ _ _ _ _ _ _ _ Fn Lk)as(m& -> &Lm&_).
cbn[extra.OPT_MMAP eval]in A;unfold Ya in Ch;rewrite Ch in A;injection A as ->;exact Lm. }
assert(Handles:Yet x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ set(builder:=BuilderKeyBuffer buf).
assert(Rx:Yao x bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ya4 call x bs tx msg fence first eq_refl _(YdY call bs tx msg fence first owns _ Cover(proj1(proj1 R)))). }
split.
- exact(Yvn x _ _ _ _ _ _ _ _ _ _ _ _ Rx(Ycc call x eq_refl(proj2 R))KeyGap).
- split.
+exact(Yi1t x bs pl rows n bo arr tx log builder msg fence first Rx(Build_record_table 152 20 24 4)(or_introl eq_refl)).
+exact(Yi1t x bs pl rows n bo arr tx log builder msg fence first Rx(Build_record_table 160 52 56 4)(or_intror(or_introl eq_refl))). }
pose proof(proj1(proj1 R))as(hp&old&fresh&warm&L).
change(YGt call bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H&Al&Lim&_).
assert(Gap:w2n child+280<=w2n parent)by lia.
assert(Visit:reached Ydb x success call)by exact(reached_child _ _ _ _ _ _(reached_root _ _)(called_run _ _ _ _ _ _ _ Enter)).
destruct(classic(Yevd call parent))as[Zero|Nonempty].
- change(w2n hp<=scratchStart)in Lim.
pose proof L as(_&_&_&_&_&_&MF&FH&_).
exact(proj2(proj1(Yeve call z parent rv Mx Actual Placed Zero Body))watch ltac:(unfold YB in Cell;lia)).
- refine(YieS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x z child parent ls rv hp old fresh warm
Mx Placed Gap Ch Name Actual Empty Handles(Packet parent Actual Placed Nonempty)L Cover Visit Body watch _).
left;left;left;right;right;left;exact Cell.
Qed.
End Body.
End Qch7.
Module Qch8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qar QT Qdz QSK QHa Qxq QaU QQ Qab QdT Qao QJ QcZF QcZC Qb8k QcN QN Qaq Qae Qam QadP Qcu.
Open Scope N_scope.
Import alignment.
Import Qcgv.
Section Writers.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation reg s extra:=(Ybs s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Local Abbreviation undo:=(Yi guestFn_state_restore).
Theorem YiqN root:mapped entry ->YbO bs tx log bo arr floor ->Yics entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns root ->forall q args s body ls rt r z,reached root entry q s ->YN q(strlit "state_restore")args ->QJ.entry_call s(strlit "state_restore")args body ls rt ->let call:=set_locals ls(dec_clock s)in evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->reg call owns/\Yax call ->forall p,YB msg 176 p ->memory z p=memory call p.
Proof.
intros M Bounds Replay q args s body ls rt r z At Here Enter call Ev Flow Time(R&Links)p Cell.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Fn:FLOOKUP Yh(strlit "state_restore")=Some([(strlit "snap",One)],(undo,One)))by(vm_compute;reflexivity).
destruct(YcD s z _ _ _ _ _ _(proj1 Ms)restore_quiet Enter Ev Flow)as(rv& ->).
pose proof Enter as(vs&Args&Lookup&Tick).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lookup)as ->.
destruct(classical_dec(FLOOKUP(locals call)(strlit "snap")=FLOOKUP(globals call)(strlit "journal_n")))as[Eq|Ne].
- pose proof(YdED call z rv Eq Ev)as ->.
reflexivity.
- destruct(Replay q args s ls rt rv z At Here Enter Ev Time R Links Ne)as(_&address&prior&Live&Floor).
destruct(Y2h call z _ Ev)as(last&W&_& ->).
destruct(YLa call last bs pl rows count bo arr tx log buf address msg fence first floor
Ms Links Bounds(YUh call bs pl rows count bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior Live)W)as(_&_&_&_&Pass).
pose proof Live as(_&_&_&_&_&_& (hp&_&_&_&H&_&_&_&Tx&Fence&Msg&Fit&_) &_).
pose proof(Yipt call bs pl rows count bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior Live)as Group.
assert(Below:forall top,Yo call top ->w2n fence+(w2n first-w2n fence)<=w2n top).
{ intros top Q;change(Yo call hp)in H;unfold Yo in H,Q;rewrite H in Q;injection Q as<-;lia. }
assert(L:88<=w2n fence)by(pose proof(proj1 R)as(_&_&_&_&_&_&_&Bs&Tx0&_);lia).
exact(proj2(Pass fence(w2n first-w2n fence) (fun _=>False)L ltac:(lia)Below Group)p
ltac:(unfold YB in*;lia)).
Qed.
End Writers.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QcR QbD QaU QQ Q7z QbDE QaE QdT QJ Qqb Q7w QcN QarJ QN Qaq Qat Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters.
Import extra.
Import SourceSemantics.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Lemma YiqO(x z:state 64 F)args body ls rt r watch:mapped x ->owns packet bytes ->w2n msg+176<=w2n packet ->w2n watch+8<=w2n msg+176 ->Ybh x ->QJ.entry_call x(strlit "set_retdata")args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->YiVf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns r x call z(strlit "set_retdata")args ->G call ->memory z watch=memory call watch.
Proof.
intros Mx Owned Room Low Empty Enter call Body End Site R.
unfold YiVf in Site.
assert(Rd:bool_decide(strlit "set_retdata"=strlit "set_retdata")=true)by(apply bool_decide_spec;reflexivity). rewrite Rd in Site.
destruct(Site R)as(ev&Active&Placed&Reuse).
assert(Before:forall a,a=watch ->w2n a+8<=w2n packet).
{ intros a ->;destruct(proj1(proj1 R))as(hp&os&fs&warm&Ptr&Al&Max&_&TF&FM&_);lia. }
refine(proj2(Yg8F bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns(fun a=>a=watch)x z args body ls rt r ev Mx Owned Room Before Active Placed Empty Enter _ Body End(proj1 R))watch eq_refl).
intros len cap Arg Cap NZ Fits.
destruct(decide(args=[Var Local(strlit "empty");panLang.Const(n2w 0)]))as[->|Nonliteral].
+destruct(QarJ.Ye4h x _ body ls rt(proj1 Mx)Enter)as(src&size&Args&_&N).
cbn[extra.OPT_MMAP]in Args;destruct(eval x(Var Local(strlit "empty")))in Args;[|discriminate].
injection Args as _ E;subst size;change(FLOOKUP ls(strlit "n")=Some(ValWord len))in Arg.
exfalso;apply NZ;unfold ValWord in N,Arg;congruence.
+exact(Yg8E bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns(set_locals ls(dec_clock x))ev len cap Mx Active Placed(Reuse Nonliteral)Cap NZ Fits).
Qed.
End Body.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA Qar Qhr Qdz QcR QbF Q0s QMF Qcv QbD QbG QaU QQ Qab Qao QJ QcZF QcZG QcZE QMv QcKB Qqb QcKC QcN Qaa QN Qaq SiteTracker QG Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters.
Import extra.
Import QcZH.
Section Calls.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Theorem YiqP initial(ep en:state 64 F)lower watch:mapped initial ->reached QG.entry_call initial YfN ep ->mapped ep ->reached YfN ep Qcv.finish_body en ->Ybh en ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->YbO bs tx log bo arr floor ->Yics ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns YfN ->YE6 ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns YfN ->Yi0G en bs tx msg fence first ->YB msg 176 watch ->Yicv bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower watch ->Yicq bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower watch.
Proof.
intros M0 Root M Path Empty Owned Room Cover Bounds Restore All(kid&rec&parent&Active&Cur&Par&Fk&Fp&Creation)Cell Four site f args x body ls rt o y Pick Lex Here Enter call Body End Time Kind Site R Same.
pose proof(Yac _ _ _ _ Lex)as At.
pose proof(Yn _ _ _ _ _ _ Path At)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Mx.
destruct(decide(f=strlit "state_restore"))as[->|Diff].
- split.
+exact(Yict ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
YfN M Cover Room Bounds Restore site args x body ls rt o y Hit Here Enter Body End Time R).
+exact(YiqN ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
YfN M Bounds Restore site args x body ls rt o y Hit Here Enter Body End Time R watch Cell).
- assert(Other:YiVf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns o x call y f args).
{ destruct(decide(f=strlit "create_finish"))as[->|No];[|exact(Site Diff No)].
destruct(Yi0F en x site args rec kid bs tx msg fence first body ls rt(proj1 Mx)Cur Active Creation Lex Here Enter)as(Ac&Key).
intros _;exists kid;exact(conj Ac(conj Fk(fun _ _=>Key))). }
split.
+pose proof(YbN _ _ _ _ _ _ _ _ _ Hit Here Enter)as Inside.
exact(YiVg bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
initial site x body ls rt f args o y lower M0(Yn _ _ _ _ _ _ Root Hit)Here Time Mx Owned Room(YqU _ _ _ _ _ At Empty)Enter Body End(Yi0C ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns YfN body _ Inside All)Other R).
+exact(Four site f args x body ls rt o y(Yicw f Pick Kind Diff)Lex Here Enter Body End Time Other R Same).
Qed.
End Calls.
End Qch8.
Module Qch9.
Import Qa1 Qdb Qbx Qba.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaA Qgf Qar Qhr QdY QU Qdz QbF Qcv QhU Qxq FrameIterationWork QaU QQ QaK Qab Qcr QJ Qac QcZB QcZA QcZD QcYt QcYu Qlz Qms Qqb Qid Qdt QcN QiL QN Qaq Qcu.
Import Qrf QcZE QcKC QbG QbD Qaa QcZH QcZF QcZI QMv QcZJ QOZ Qb8n QG QaF.
Import QcZK Qao SiteTracker.
Import Qaz QcZL QOw Qap.
Open Scope N_scope.
Local Opaque evaluate Yh.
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
Import QaA Qgf Qqz QU6 Qar QY Qhr QdY QU Qdz Qjr Qcv QhU QcZ FrameIterationWork Qba QbV QaU Qa1 QQ QaK Qab Qcr QJ Qac QcZA QcZM Qlz QcZP Qms Qqb QcKC Qjk Qiu QcQe Qie Qid QcN Qaa QN Qaq Qcu.
Import QcZQ QcZR QG Qan QbF QcZS Q7j Q5k QeN Qkk Qap QMv Q23 QaV Qb6 QaR Qad Qbo QaF QT QcZW.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh.
Import QcZM Qch7 Qch8 Qcgv Qcgx QmA.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Theorem YiqQ start s lower sel:mapped start ->reached QG.entry_call start driver s ->
(forall a,reached driver s Ybu a ->Ybt a log ->YE6 a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Ybu) ->base_addr start=n2w sourceBase ->w2n YG<=w2n bs ->w2n YG<=floor ->w2n YG<=w2n arr+128 ->
(forall en,reached driver s Qcv.finish_body en ->Ybt en log ->forall p,YB msg 176 p ->YXV Qcv.finish_body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns p) ->mapped s ->w2n msg+176<=w2n packet ->w2n(YE bs)+64<=w2n arr+128 ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->YbO bs tx log bo arr floor ->
(forall a,YdE L s a lower ->exists frames,YfG bs pl rows n bo arr tx log buf msg fence first a frames) ->covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start s lower sel ->finish_body_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s lower sel ->
(forall x,live_history L s x ->Yam Yap x=true ->lower+1<=clock x ->Ye4 dir(w2n arr+128) (w2n tx)sel x) ->Y0P bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower.
Proof.
intros M0 Root Publish Addr Sponge Floor0 Arr Words M Room KeyBound Cover Bounds Storage Input Body Reads
a b At Done E Cut Origin(Ga&Sa)Live frames Head ep Epi Kind Path Arm Warm.
pose proof(proj1(proj1 Ga))as(h0&os&fs&ws0&Ptr&_&Max&BL&TF&FM&MF&FH&_).
pose proof Bounds as(_&_&_&ArrTx&_).
assert(Read:Ye4 dir(w2n arr+128) (w2n tx)sel a).
{ destruct Origin as(pre&Past&On&Tick&Same&Hist).
exact(YnB _ _ _ _ pre a Same(Reads pre Hist On ltac:(lia))). }
refine(Yrv ep b msg ltac:(pose proof(w2n_lt first);lia)_ Warm).
intros p Cell.
assert(Own:owns fence(w2n first-w2n fence))by exact(Cover _ _(or_introl(or_intror(conj eq_refl eq_refl)))).
assert(WordIn:YB fence(w2n first-w2n fence)p)by(unfold YB in*;lia).
pose proof(path_mapped _ _ _ _ M At)as Ma.
assert(Here:YdE L s a lower).
{ destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
exists pre;split;[exact Prefix|split;[exact On|split;[lia|exact(conj Eq History)]]]. }
pose proof(Y5f _ _ _ _ _ Read)as Keep.
destruct(Y97 a ep bs pl rows n bo arr tx log buf msg fence first frames floor Ma Bounds(proj2 Ga)Head Epi)as(Links&Protected&Move).
assert(Ge:G ep).
{ split;[|exact Links].
pose proof Head as(_&_&_&address&lo&prior&Low&State&Floor&Gap).
assert(Active:YjM a bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx)).
{ exists prior;split;[exact State|intros tab R;exact(N.le_trans _ _ _ Low(Floor tab R))]. }
exact(Yiba bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
a ep frames Cover Room Ma(proj2 Ga)Bounds Head Epi(Yibg bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns a ep(fun b len K=>Cover b len(or_introl K))
(Yicp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
a ep address Ma(proj2 Ga)Bounds Active(proj2(proj1 Ga))Keep)) (proj1 Ga)). }
destruct(Input a b At Done E ltac:(lia)Here(conj Ga Sa)ep Epi Kind Arm Ge Read)as((pre&_&_&_&Same&Bank&Seed) &Sites).
assert(Below:w2n p+8<=scratchStart).
{ destruct(proj1(proj1 Ga))as(hp&_&_&_&_&_&Max1&_&Tx&Fence&Msg&Fit&_).
change(w2n hp<=scratchStart)in Max1;unfold YB in Cell;lia. }
refine(Yicn ep b p lower(YQ _ _ _ _ Epi Ma)ltac:(lia)Arm ltac:(lia)_).
intros en r z HereEn Edge Entry Run Flow Time.
assert(Gn:G en).
{ split;[exact(Ygb ep en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry(proj1 Ge))|exact(Ycc ep en Entry(proj2 Ge))]. }
destruct(Sites en r z HereEn Edge Entry Run Flow Time Gn)as(Writers&Stack).
split;[|exact Stack].
pose proof(Yi0I start pre a ep en bs tx msg fence first(proj1 Ma)Same Bank Seed Epi Kind Entry Protected)as Frames.
pose proof(Yn _ _ _ _ _ _ Path HereEn)as ToEn.
assert(Empty:Ybh a)by(destruct Sa as(_&_&_&_&_&_&_&Empty&_);exact Empty).
refine(Yicr bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en z r lower p(path_mapped _ _ _ _ Ma ToEn) (YqU _ _ _ _ _ ToEn Empty)
(Cover _ _(or_intror(conj eq_refl eq_refl)))Room Below Frames Writers _ Run Flow Time Gn).
assert(Restore:Yics ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns YfN).
{ intros q args site ls rt rv z0 Hit Here0 Enter call Ev TimeZ Reg Lnk Different.
pose proof(Yid1 bs pl rows n bo arr tx log buf dir msg fence first a ep frames floor ws packet bytes
Ma(proj2 Ga)Bounds Head(proj2(proj1 Ga))Keep Epi)as Seed0.
pose proof Sa as(ev&rec&Fr&_&_&Act&_).
assert(Ae:YF ep ev).
{ unfold YF;rewrite(proj1(proj2 Protected)(strlit "ev")ltac:(cbn;auto));exact Act. }
exact(Yid2 bs pl rows n bo arr tx log buf dir msg fence first ep call floor(YQ _ _ _ _ Epi Ma)Bounds Seed0(YfgK ep site call eq_refl(@YidD HostMemory.HostMemory ep ev q site args(YQ _ _ _ _ Epi Ma)Ae Fr Hit Here0))). }
assert(Names:Ybt a log).
{ destruct Head as(_&_&_&_&_&_&_& (_&_&_&_&
(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_) &_) &_).
exact(conj J Cap). }
pose proof(Yi0C a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
Ybu YfN ep Path(Publish a At Names))as All.
refine(YiqP bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
start ep en lower p M0(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Path))
(YQ _ _ _ _ Epi Ma)HereEn(YqU _ _ _ _ _ ToEn Empty)
(Cover _ _(or_intror(conj eq_refl eq_refl)))Room Cover Bounds Restore All Frames Cell _).
intros site f args x body ls rt o y PickF Lex AtX Enter call Eval End Ty Other Reg Same0.
pose proof(Yac _ _ _ _ Lex)as Reach.
pose proof(path_mapped _ _ _ _ Ma(Yn _ _ _ _ _ _ ToEn Reach))as Mx.
destruct(decide(f=strlit "set_retdata"))as[->|NoRet].
- exact(YiqO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
x y args body ls rt o p Mx(Cover _ _(or_intror(conj eq_refl eq_refl)))Room
ltac:(unfold YB in Cell;lia) (YqU _ _ _ _ _(Yn _ _ _ _ _ _ ToEn Reach)Empty)Enter Eval End Other Reg).
- destruct(decide(f=strlit "rollback_child_access"))as[->|NoUndo].
+exact(YidF bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
x y args body ls rt o fence(w2n first-w2n fence)p Mx Own WordIn Below Enter Eval End Other Reg).
+destruct(Body a b At Done E Cut Here(conj Ga Sa)ep Epi Kind Path Arm Ge
en r z HereEn Edge Entry Run Flow Time Gn Frames)as(Success&Creation).
assert(Cases:f=strlit "create_finish" \/f=strlit "incorporate_child_on_success")by(clear - PickF NoRet NoUndo;tauto).
destruct Cases as[->| ->].
*assert(Create:YidJ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower p).
{ refine(YidW en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns p(path_mapped _ _ _ _ Ma ToEn) (Cover _ _(or_intror(conj eq_refl eq_refl)))Room
ltac:(unfold YB in Cell;lia)_).
refine(history_set_code_word start en lower Qcv.finish_body bs pl rows n bo arr tx log buf ws dir floor msg fence first
packet stop owns p M0 Addr(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At ToEn))Sponge Floor0 Arr ltac:(unfold YB in Cell;lia) (ex_intro _ fence(ex_intro _ _(conj Own WordIn)))Cover _).
intros wide Sub.
pose proof(YlU Ybu a _ en log(proj1 Ma)ltac:(split;reflexivity)ToEn Names)as Je.
refine(history_code_updates Qcv.finish_body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first
packet stop wide p(path_mapped _ _ _ _ Ma ToEn) (fun u l I=>Sub u l(Cover u l I))Bounds Je
ltac:(split;reflexivity)Room fence _(Sub _ _ Own)ltac:(lia)WordIn _).
intros more Next.
exact(Words en(Yn _ _ _ _ _ _ At ToEn)Je p Cell more(fun u l I=>Next u l(Sub u l I))). }
exact(Create site args x body ls rt o y Lex AtX Enter Eval End Ty Other Reg Same0).
*pose proof(YoD pre a en(YmE pre a Same)
(YoD a ep en Protected(YmE ep en Entry)))as High.
destruct(YYN start pre ep en Bank Kind Entry High)as(child&rec&parent&prev&tag&pm&rest&Chain).
refine(YiqM bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
pre en x y child rec parent prev tag pm rest site args body ls rt o(path_mapped _ _ _ _ Ma ToEn) (YqU _ _ _ _ _ ToEn Empty)Chain(fun u l I=>Cover u l(or_introl I))ltac:(lia)Lex AtX Enter Eval End Reg _ p Cell).
exact(Success site args x body ls rt o y Lex AtX Enter Eval End Ty Reg).
Qed.
End Driver.
End Qch9.
Module QchA.
Import Qcgu QTH QrC QcZw Qcal Q6Q Qqb Qkq Qvf Qr6 QaV QuS QrS Qb9 Qcam Qls Q8A Qea QWP Qsj QfM Qcj QMH Q5U QcbU QcbT QcbS QcbJ QcbK Qdo Qvm Qpf QcZz QcbX Qra QcbW QcbR Qwz QaS QcbP Qww QcbO Qwv QcbN Qwg QcV0 QcbY Qb52 QzW QzL QHB QBH QuM Q5E QeE Qqw Qnp.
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
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qb6 Qfo Q8N QbT Qar Qb5 QT QU Qdz Qca QkD Qan Qba QaF Qaj Qbx Qa1 QQ QaK Qcg Qab Qai Qcr Qeg QJ Qfm QeT QrA Q2I Qca9 Qrw Qms Qiu Qlc Qdt Qj3 QkG QkN QcN Qcb Qb4 Qe9 Qct Qaa QaR QN QhQ QG Qa8 Qaz QbN Qcu Q64 QwJ Q2o QsJ Qrf QbF QdX Qov QaI Qid.
Import QWA FrameIterationWork.
Import QcTb Qu6 QfO Qad Qcbe Qcbb Qcbc Qcbd QdW Qas Qlz QYw QmA QdB Qcbg Qcc4 Qm4 QYl QcZM QMv QccB Q6Q Qie Qcc6 QcZS Qaq Qcv QccC QccW QccV Qccg Qccp Qcd6 QLD Qca3 QrC QrJ QcaB QcF Qae Q80.
Open Scope N_scope.
Import QnM Qmm QcTZ Qls Qca7.
Local Opaque evaluate Yh guestAst.
Import QrT QqN Qjk Qln QkO Qcd7 Qcaj Qr4 QcI.
 
Definition Ywy(sys start finish:state 64 HostMemory.HostMemory)bs tx arr:=forall q,target_clear sys bs tx arr q ->forall c len,YZ q c len ->w2n arr+128<=w2n c ->forall a,YB c len a ->memory finish a=memory start a.
Import Q75 QiL QiG Qms QFP QZ QaR Qac Qae QQ.
Lemma YiqR(last tailfin before:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(stop:word 64)owns:mapped last ->Yl tailfin=Yl last ->w2n msg+176<=w2n reservation ->w2n reservation+96<=w2n stop ->owns reservation(w2n stop-w2n reservation) ->Ybs last bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation(w2n stop-w2n reservation) ->Yl9 tailfin before bs pl rows n bo arr tx log buf msg fence first reservation stop ->Ymf before bs pl rows n bo arr tx log buf ws dir floor reservation(w2n stop-w2n reservation).
Proof.
intros M End Room Size Owned R(_&Dom&Byte&Write&Keys).
destruct(Ygb last tailfin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End R)as(Tables&Packet).
pose proof Tables as(hp&_&_&_&H&_).
assert(Mt:mapped tailfin)by(change(mapped(Yl tailfin));now rewrite End).
refine(YeoV tailfin before bs pl rows n bo arr tx log buf ws dir floor hp hp msg fence first
owns reservation(w2n stop-w2n reservation)Mt Packet H _(N.le_refl _)Tables Owned Room _ _ Dom Byte _).
- unfold Yo;rewrite Keys by(cbn;tauto);exact H.
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a _ Outside;apply Write;intros i Small E;subst a.
rewrite Yq in Outside by(pose proof(w2n_lt stop);lia);lia.
Qed.
Import Qcgw Qcgx Qch6 Qch9.
End QchA.
Module QchB.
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
Import Parameters.
Import alignment.
Import QN QT QU QY QZ Qad QQ Qae QJ QaP Qaq Qfp QbQ QcC Qdi QVa QF4 QWg QW3 QWX.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QXC Qf7 QtX QQe Qpr.
 
Definition YzN(R:word 64->N->Prop) (packet:word 64)b len:=
(R b len/\ len<>96) \/ (b=packet/\ len=96).
Lemma YiqS {F}(s t:state 64 F)hp top R old packet:Y6A s hp R old ->w2n hp<=w2n packet ->w2n packet+96<=w2n top ->Yo t top ->aligned 3 top ->w2n top<=w2n Yz ->
(forall l,R l 24 ->forall a,YB l 24 a ->memory t a=memory s a) ->Y6A t top(YzN R packet)packet.
Proof.
intros(Below&Data&Apart&Formed&Old&_)New Fit Ptr Al Lim Keep.
assert(Low:88<=w2n packet)by(destruct(Below old 96 Old)as(L&_&H);lia).
assert(Word:w2n top<dimword 64)by apply w2n_lt.
assert(Lists:forall l,R l 24 ->exists d u c,YVK t packet l d u c 40/\R d(c*40)).
{ intros l Hl.
destruct(Formed l Hl)as(d&u&c&List).
pose proof(Data l d u c Hl List)as Hd.
destruct(Below l 24 Hl)as(_&_&L).
destruct(Below d _ Hd)as(_&_&B).
destruct(YeJb s t old l d u c ltac:(lia)
(fun i I=>Keep l Hl _(YeJc l i I ltac:(lia)))List)as(V&U&C&W&Gap&_).
exists d,u,c;split;[|exact Hd].
refine(conj V(conj U(conj C(conj W(conj Gap _))))).
unfold YdWM;lia. }
unfold Y6A.
refine(conj _(conj _(conj _(conj _ _)))).
- intros b len[(H&_)|(-> & ->)];[destruct(Below b len H)as(A&B&C)|];lia.
- intros l d u c[(H&_)|(_&Bad)]List;[|discriminate].
destruct(Lists l H)as(base&used&slots& (V&_) &D).
destruct List as(V0&_&_&_&_&_&_&Width).
destruct(Below base _ D)as(_&_&End).
pose proof(w2n_lt Yz)as Max.
destruct(YeJV t l base used slots d u c V V0 ltac:(lia)ltac:(lia))as(-> & ->).
left;split;[exact D|lia].
- intros b k c j[(B&_)|(-> & ->)] [(C&_)|(-> & ->)].
+exact(Apart b k c j B C).
+right;left;destruct(Below b k B)as(_&_&L);lia.
+right;right;destruct(Below c j C)as(_&_&L);lia.
+left;auto.
- intros l[(H&_)|(_&Bad)];[|discriminate].
destruct(Lists l H)as(d&u&c&List&_);exists d,u,c;exact List.
- exact(conj(or_intror(conj eq_refl eq_refl))(conj Ptr(conj Al Lim))).
Qed.
End QchB.
Module QchC.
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
Import Parameters.
Import alignment.
Import QN QT QU QY QZ Qad QQ Qae QJ QaP Qaq Qfp QbQ QcC Qdi QVa QF4 QWg QW3 QWX.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QXC Qf7 QtX QQe Qpr.
Import QchB QiN QeQ Qas.
 
Definition YiqT(rows:word 64->table_instance->Prop) (R:word 64->N->Prop) (a:word 64):=
(exists l,R l 24/\YB l 24 a) \/
(exists ad r,rows ad r/\(a=ad \/exists c k,YZ r c k/\YB c k a)).
Theorem YiqU {F}(s t:state 64 F)hp top rows R old packet(X:word 64->N->Prop):YeKC s hp rows R old ->w2n hp<=w2n packet ->w2n packet+96<=w2n top ->Yo t top ->aligned 3 top ->w2n top<=w2n Yz ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,YiqT rows R a ->memory t a=memory s a) ->YeNF X top rows(YzN R packet) ->Ye7 X t t top rows(YzN R packet)packet.
Proof.
intros((Rows&Pairs) &Regions)New Fit Ptr Al Lim Dom Byte Keep Sep.
refine(conj(conj _(conj Sep _))_).
- assert(Old:YeKB t hp rows R).
{ split;[|exact Pairs].
intros ad r H.
destruct(Rows ad r H)as(Name&In& (Width&Row&Apart&Owned) &Rest).
assert(Same:forall c k a,YZ r c k ->YB c k a ->memory t a=memory s a).
{ intros c k a Part Cell;apply Keep;right;exists ad,r;split;[exact H|right;exists c,k;auto]. }
split;[rewrite Keep;[exact Name|right;exists ad,r;auto]|].
split;[now rewrite Dom|split;[|exact Rest]].
exact(conj Width(conj(Yeq s t hp r Row Dom Byte Same)
(conj Apart(YWV s t hp r _ _ Row Dom Same Owned)))). }
refine(YeKD t t hp top rows R _ Old ltac:(lia)eq_refl eq_refl(fun a _ _=>eq_refl)_ _).
+intros b len[(H&_)|(-> &_)];auto.
+intros l H;left;split;[exact H|discriminate].
- intros b len a H W;reflexivity.
- refine(YiqS s t hp top R old packet Regions New Fit Ptr Al Lim _).
intros l H a Cell;apply Keep;left;exists l;auto.
Qed.
End QchC.
Module QK0.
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
Import Parameters.
Import alignment.
Import QN QT QU QY QZ Qad QQ Qae QJ QaP Qaq Qfp QbQ QcC Qdi QVa QF4 QWg QW3 QWX.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QXC Qf7 QtX QQe Qpr.
Import QchB QiN QeQ Qas.
Import QchC QHb QaR QsT Qd6 QaI Qa9 Qa3 Qaq QWg.
Import lemmas.
Import ListNotations.
Definition YiqV(rows:word 64->table_instance->Prop) (R:word 64->N->Prop)p len:=
(R p len/\len<>96) \/exists ad r,rows ad r/\((p=ad/\len=24) \/YZ r p len).
Lemma YiqW rows R a:YiqT rows R a ->exists p len,YiqV rows R p len/\YB p len a.
Proof.
intros[(l&H&C)|(ad&r&H& [->|(p&len&Part&C)])].
- exists l,24;split;[left;split;[exact H|discriminate]|exact C].
- exists ad,24;split;[right;exists ad,r;auto|unfold YB;lia].
- exists p,len;split;[right;exists ad,r;auto|exact C].
Qed.
Lemma YiqX {F} X(origin s:state 64 F)hp rows R out:Ye7 X origin s hp rows R out ->forall p len,YiqV rows R p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n hp/\forall c k,X c k ->YV c k p len.
Proof.
intros(((Rows&_) &Sep&_) &Below&_)p len[(H&Ne)|(ad&r&H&Case)].
- destruct(Below p len H)as(A&B&C);refine(conj A(conj B(conj C _))).
intros c k O;destruct(Sep c k O)as(_&_&_&Clear&_);exact(Clear p len H).
- destruct(Rows ad r H)as(_&_& (_&Tr&_) &_&A&End).
destruct Case as[(-> & ->)|Part].
+refine(conj A(conj(N.le_refl _) (conj End _))).
intros c k O;destruct(Sep c k O)as(_&_&_&_&Clear);exact(proj2(Clear ad r H)).
+destruct(YB0 s hp r p len Tr Part)as(L&W&B).
refine(conj L(conj W(conj B _))).
intros c k O;destruct(Sep c k O)as(_&_&_&_&Clear);exact(proj1(Clear ad r H)p len Part).
Qed.
 
Lemma YiqY(p c:word 64)len k:8<=len ->0<k ->
(forall a,YB p len a ->YV a 8 c k) ->YV p len c k.
Proof.
unfold YB,YV;intros W K Clear.
destruct(N.le_gt_cases(w2n c)(w2n p)).
- specialize(Clear p ltac:(lia));lia.
- set(i:=N.min(w2n c)(w2n p+len-8)).
assert(E:w2n(n2w i:word 64)=i).
{ rewrite w2n_n2w,N.mod_small;[reflexivity|unfold i;pose proof(w2n_lt c);lia]. }
specialize(Clear(n2w i)ltac:(rewrite E;unfold i;lia)).
rewrite E in Clear;unfold i in Clear;lia.
Qed.
Import QwL QC8 QBD QrI.
Definition YnV {F}(s:state 64 F)hp tab rows R X p len:=YiqV rows R p len \/YTz s hp tab 20 24(Yu6 rows R X)p len.
Lemma Y8C {F} X(origin s:state 64 F)hp rows R out tab:Ye7 X origin s hp rows R out ->Yjp s hp tab rows R X ->forall p len,YnV s hp tab rows R X p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n hp/\forall c k,X c k ->YV c k p len.
Proof.
intros Group(_&Floor&Accounts)p len[J|J];assert(88<=sourceBase)by(vm_compute;discriminate).
- exact(YiqX X origin s hp rows R out Group p len J).
- assert(Away:forall c k,X c k ->YV c k p len).
{ intros c k O;destruct(YJm s hp tab(Yu6 rows R X) (YF2 rows)
(Yu6 rows R X)p len c k Accounts J(or_intror(or_introl O)));[now right|now left]. }
destruct J as(ks&ns&ord&pos&cap&Layout&End&Min&_&Sep&Piece).
pose proof(QBD.table_segments_fit s _ _ _ _ _ _ _ _ hp Layout End p len Piece)as Fit.
destruct Layout as((Tn&No&_) &Tk&Kn&_).
destruct Piece as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];repeat split;try assumption;lia.
Qed.
Lemma YiqZ {F} X(origin s:state 64 F)hp rows R out tab bs tx msg fence first owns:Ye7 X origin s hp rows R out ->Yjp s hp tab rows R X ->Y7 s bs tx msg fence first owns ->Yjy s bs tx msg owns X ->Y7 s bs tx msg fence first(YnV s hp tab rows R X).
Proof.
intros Group Accounts(h&old&fresh&warm&Ptr&A&Lim&BL&TL&MF&Ff&Fh&B&T&O&F0&W&G&ND&_)Cover.
pose proof Group as(_&_&_&_&_&_&H&_).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite Ptr in H;now injection H);subst h.
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[|split;[exact ND|intros p len J;destruct(Y8C X origin s hp rows R out tab Group Accounts p len J)as(L&K&U&_);auto]].
split;[|exact(proj2 G)].
intros r I;pose proof(proj1(proj1 G r I))as Ready;split;[exact Ready|].
intros c k p len J Part.
destruct(Y8C X origin s hp rows R out tab Group Accounts c k J)as(_&Width&_&Away).
assert(Wide:8<=len).
{ destruct Ready as(_&_&Stride&_).
destruct Part as[(_& ->)|[(_& ->)|[(_& ->)|(_& ->)]]];nia. }
assert(Disjoint:YV p len c k).
{ apply YiqY;[exact Wide|lia|].
intros a Cell.
destruct(Cover hp old fresh warm Ptr O F0 W G a(or_intror(or_intror(or_intror(ex_intro _ r(ex_intro _ p(ex_intro _ len(conj I(conj Part Cell)))))))))as(b&n&D&Fit).
specialize(Away b n D);unfold YB in Fit;unfold YV in*;lia. }
unfold YV in*;tauto.
Qed.
Definition YBE(P:word 64->N->Prop) (c:word 64)k:=forall p n,P p n ->YV c k p n.
End QK0.
Module QchD.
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
Import Parameters.
Import alignment.
Import QN QT QU QY QZ Qad QQ Qae QJ QaP Qaq Qfp QbQ QcC Qdi QVa QF4 QWg QW3 QWX.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QXC Qf7 QtX QQe Qpr.
Import QchB QiN QeQ Qas.
Import QchC Qyc Qq7 Qdh Qep.
 
Definition YYC(old X:word 64->N->Prop) (hp top packet:word 64):=forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n top/\YV b n packet 96/\
(w2n hp<=w2n b \/exists c k,old c k/\w2n c<=w2n b/\w2n b+n<=w2n c+k).
Import QK0.
Lemma Yiqa {F}(origin s:state 64 F)old hp top rows R out packet X(dir:word 64):Ye7 old origin s hp rows R out ->YYC(YBE(YnV s hp dir rows R old))X hp top packet ->YeNF X top rows(YzN R packet).
Proof.
intros(((Rows&_) &Sep&_) &Below&_)Reserve b n Own.
destruct(Reserve b n Own)as(L&Size&Hi&Packet&Class).
refine(conj L(conj Size(conj Hi _))).
destruct Class as[New|(c&k&Prior&Lo&End)].
- split.
+intros p len[(H&_)|(-> & ->)];[|exact Packet].
right;destruct(Below p len H)as(_&_&Bound);lia.
+intros ad r H.
destruct(Rows ad r H)as(_&_& (_&Row&_) &_&_&Bound).
split;[|right;lia].
intros p len Part;right;pose proof(YiS s hp r p len Row Part);lia.
- split.
+intros p len[(H&Ne)|(-> & ->)];[|exact Packet].
specialize(Prior p len(or_introl(or_introl(conj H Ne))));unfold YV in*;lia.
+intros ad r H;split.
*intros p len Part;specialize(Prior p len(or_introl(or_intror(ex_intro _ ad(ex_intro _ r(conj H(or_intror Part))))))).
unfold YV in*;lia.
*specialize(Prior ad 24(or_introl(or_intror(ex_intro _ ad(ex_intro _ r(conj H(or_introl(conj eq_refl eq_refl)))))))).
unfold YV in*;lia.
Qed.
Lemma Yiqb {F}(origin s:state 64 F)old hp rows R out packet
records zones records0 zones0:Ye7 old origin s hp rows R out ->Yk7 rows R records0 zones0 ->
(forall ad,records ad ->records0 ad \/w2n hp<=w2n ad) ->
(forall b len,YKK records zones b len ->YKK records0 zones0 b len \/w2n hp<=w2n b) ->YeBw records zones packet 96 ->Yk7 rows(YzN R packet)records zones.
Proof.
intros(((Rows&_) &_) &Below&_)Private Ads Zones(Packet&Apart)c k Piece.
assert(Old:R c k \/(exists ad r,rows ad r/\YZ r c k) \/ (c=packet/\k=96)).
{ destruct Piece as[[(H&_)|Same]|Seg];auto. }
destruct Old as[H|[H|(-> & ->)]].
- destruct(Private c k(or_introl H))as(A&Z).
destruct(Below c k H)as(_&_&End).
split.
+intros ad R0;destruct(Ads ad R0)as[K|K];[exact(A ad K)|right;lia].
+intros b len R0;destruct(Zones b len R0)as[K|K];[exact(Z b len K)|right;lia].
- destruct(Private c k(or_intror H))as(A&Z).
destruct H as(ad&r&Member&Seg).
destruct(Rows ad r Member)as(_&_& (_&Row&_) &_).
pose proof(YiS s hp r c k Row Seg)as End.
split.
+intros a R0;destruct(Ads a R0)as[K|K];[exact(A a K)|right;lia].
+intros b len R0;destruct(Zones b len R0)as[K|K];[exact(Z b len K)|right;lia].
- split;[exact Packet|].
intros b len(ad&i&Key&Zone);exact(Apart ad i b len Key Zone).
Qed.
End QchD.
Module QchE.
Import Qaq Qpr Qvx Qxq.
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
Import QMP Qnp QzL QcI Qpf QwL Qj7 QdW QpA QOG QC8 QrI QBN Qas Qae QJ Qac.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QchB QchD QBD QK0.
Lemma Yiqc(s t:S)hp top dir registry R old packet X:Yjp s hp dir registry R old ->YYC(YBE(YnV s hp dir registry R old))X hp top packet ->w2n hp<=w2n packet ->w2n packet+96<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=Some(ValWord dir) ->
(forall c k,YTz s hp dir 20 24(Yu6 registry R old)c k ->forall a,YB c k a ->memory t a=memory s a) ->Yjp t top dir registry(YzN R packet)X.
Proof.
intros(_&Low&A)Reserve New Fit Dom Byte Name Keep.
destruct(YJ6 _ _ _ _ _ A)as(ks&ns&ord&half&AT).
refine(conj Name(conj Low(Y2G _ _ _ _ _ ks ns ord half _))).
refine(Y9e s t hp top dir _ _ _ _ ks ns ord half AT ltac:(lia)Dom Byte _ _(fun _ V=>V)).
- intros c k a Part Word.
exact(Keep c k(YV5 s hp dir _ _ ks ns ord half c k AT Part)a Word).
- apply Y8G;intros p len Own c k Seg.
pose proof(YV5 s hp dir _ _ ks ns ord half c k AT Seg)as Piece.
assert(End:w2n c+k<=w2n hp).
{ destruct Piece as(keys&nodes&order&pos&cap&Layout&Bound&_&_&_&Part).
exact(table_segments_fit s _ _ _ _ _ _ _ _ hp Layout Bound c k Part). }
destruct Own as[[(Private&_)|(-> & ->)]|[Held|Member]].
+exact(YJm _ _ _ _ _ _ _ _ _ _ A Piece(or_introl Private)).
+left;lia.
+destruct(Reserve p len Held)as(_&_&_&_& [Fresh|(b&n&Prev&Start&Stop)]).
*left;lia.
*pose proof(Prev c k(or_intror Piece))as Apart.
unfold YV in*;lia.
+exact(YJm _ _ _ _ _ _ _ _ _ _ A Piece(or_intror(or_intror Member))).
Qed.
End QchE.
Module QchF.
Import Q6v Q2t Qcge QMH QfO QAM QDu Q8p Qsj QbA QMV QO2 Qdo QZ QX2 Q9y QBa Q9x QSh QDd Qa3 QAx QgV Qu6 QIk QaR.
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
Import QaA QcI Qpp Qxf QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QgT QfG Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qaq Qas QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QfJ QsS Qck QbN QEI Qae Qea QdX QE4 Q9z Q5l QUt QU8 Q3E Qij Qag Qaf Qaa Qaj QQ Qa9 QY Qvv Qkm QaQ Qbd Q9G QCJ QeT.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcgf QchB QchC QchE QK0 QchD Qdh QwL QjH Qyc QzK Qvx Qq7.
 
End QchF.
Module Q99.
Import Q6v Q2t Qcge QMH QfO QAM QDu Q8p Qsj QbA QMV QO2 Qdo QZ QX2 Q9y QBa Q9x QSh QDd Qa3 QAx QgV Qu6 QIk QaR.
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
Import QaA QcI Qpp Qxf QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QgT QfG Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qaq Qas QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QfJ QsS Qck QbN QEI Qae Qea QdX QE4 Q9z Q5l QUt QU8 Q3E Qij Qag Qaf Qaa Qaj QQ Qa9 QY Qvv Qkm QaQ Qbd Q9G QCJ QeT.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcgf QchB QchC QchE QchD Qdh QwL QjH Qyc QzK Qvx Qq7.
Import QK0 QchF.
Import Qr7 Qag QeE QA6 Q6c Qbf Qac.
Local Example history_keeps_directory:keeps_key(strlit "bal_accounts")Yhr body=true.
Proof. vm_compute;reflexivity. Qed.
End Q99.
Module QchG.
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
Import Parameters.
Import alignment.
Import QN QT QU QY QZ Qad QQ Qae QJ QaP Qaq Qfp QbQ QcC Qdi QVa QF4 QWg QW3 QWX.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QXC Qf7 QtX QQe Qpr.
Import QchB QiN QeQ Qas.
Import QchC QHb QaR QsT Qd6 QaI Qa9 Qa3.
Import ListNotations.
Import Qc8i QK0 QrI Q97 Qc8F QMm.
Import SourceSemantics.
Import QpE Qmw Qb61 QoY QMX Qca QnD Qaf QG Qab Qaa Qai Qam QJP QbW Qac QTk QiB Qw1 QJp Qdw Qff Qb2 Qlo Qaz QfA QgF Qa4 Q7d QwI Qxt Qqt QuR QP8 QjR Qc2 QD3 Qmr Qd9 QaX Qlg Qda Qbp QaM Qay Qbm QeC QIL QaV Qbg Qav Qaj QSM Qiv QyY QbN Qck Qew Qah QcD QNy Qfw QdR QsS Qcj Qb9 Qb3 Qbd QaH QaQ Qb64 QawB QWL Qbe.
Import extra.
Import QaC Qaw QaO QbI QaG Qg1 Qfs Qdd Qbc QaL Qbf Qc1 Qlj QgO QbE QgM QfZ QlG QmD QmE Qjf QfU Qdy QcQ QdO QlI Qiw Qjm Qdn Qgj QiU QaS QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN.
Import Qa0 Qol QuP QXj QvQ QXB QaN5 QfS QjY Qak Qde QV0 Qb65 QoX Qbq QBf QKR QaW Qag Qa7 Qc9 QbA Qvv Qea QNT QSh Qc52 Qb8w Qt6 Qc53 QMV Qb90 Qc54 Qu4 Qb8E Qc55 Qc56 QGl QyD QjH Ql7 Qc4p QA8 Qvx QBn QboE Qc57 Qc59 Qkm QeJ Qc8h Qaw9 QaA QbF Qar QfJ QgT Qfo QC7.
End QchG.
Module QchH.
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
Import Parameters.
Import alignment.
Import QN QT QU QY QZ Qad QQ Qae QJ QaP Qaq Qfp QbQ QcC Qdi QVa QF4 QWg QW3 QWX.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QXC Qf7 QtX QQe Qpr.
Import QchB QiN QeQ Qas.
Import QchC QHb QaR QsT Qd6 QaI Qa9 Qa3 Qaq QWg.
Import lemmas.
Import ListNotations.
Import QK0 QsX Qac Qkm QC8 QrI QwL.
Lemma Yiqd {F} X(origin last en z finish sys:state 64 F)hp rows R packet tab(h:word 64):Ye7 X origin last hp rows R packet ->Yjp last hp tab rows R X ->Yl en=Yl last ->Yb9(YnV last hp tab rows R X)en z ->Yl sys=Yl finish ->w2n hp<=w2n h ->
(forall a,w2n a+8<=w2n h ->a<>(packet+n2w 40)%w ->memory finish a=memory z a) ->Yb9(YnV last hp tab rows R X)last sys.
Proof.
intros Group Accounts E Keep S Le Mark p len a Part W.
destruct(Y8C X origin last hp rows R packet tab Group Accounts p len Part)as(_&_&End&_).
transitivity(memory finish a);[exact(f_equal(fun x=>memory x a)S)|].
rewrite Mark;[|unfold YB in W;lia|].
2: { intros Eq;subst a.
destruct Group as(((Rows&_) &_) &Below&_&Sep&_&Out&_).
destruct(Below packet 96 Out)as(_&_&Bound).
pose proof(Yq packet 40 ltac:(pose proof(w2n_lt hp);lia))as Off.
unfold YB in W.
destruct Part as[[(L&Ne)|(ad&r&H&Case)]|Table].
- destruct(Sep packet 96 p len Out L)as[(_&Eq)|Apart];[congruence|unfold YV in Apart;lia].
- destruct(Rows ad r H)as(_&_& (_&_&Clear&_) &Free&_).
destruct Case as[(-> & ->)|Part].
+specialize(Free packet 96 Out);unfold outside_bytes in Free;lia.
+specialize(Clear packet 96 p len Out Part);unfold YV in Clear;lia.
- pose proof(YJm last hp tab(Yu6 rows R X) (YF2 rows)
(Yu6 rows R X)p len packet 96(proj2(proj2 Accounts))Table(or_introl Out))as Apart.
unfold YV in Apart;lia. }
rewrite(Keep p len a Part W);exact(f_equal(fun x=>memory x a)E).
Qed.
End QchH.
Module QSb.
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
Import QcI Qbd Qvv Qa9 Q3E Qvm QO2 Qdo QN Qas Qa3.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Import Qsj QgF Qaq Qkm Qaz.
 
Definition scan_window(base pos:word 64):table_instance:=
{|Yx:=base;Yau:=8;table_lanes:=1;table_arrays_at:={|array_keys:=base;array_nodes:=base;array_order:=pos;array_half:=1|}|}.
Lemma Yiqe(P:word 64->N->Prop) (tx:word 64):
(forall p n,P p n ->24<=n/\w2n p+n<=w2n tx) ->
(exists base n,P base n/\96<=n) ->forall p n a,P p n ->YB p n a ->exists q, (forall c k,YZ q c k ->24<=k/\
exists b len,P b len/\w2n b<=w2n c/\w2n c+k<=w2n b+len) /\
exists c k,YZ q c k/\YB c k a.
Proof.
intros Bounds(base&size&Buf&Big)p n a Piece W.
destruct(Bounds p n Piece)as(Min&Upper).
set(i:=N.min(w2n a)(w2n p+n-24)).
set(pos:=n2w i:word 64).
assert(H:w2n pos=i).
{ unfold pos;rewrite w2n_n2w,N.mod_small;[reflexivity|unfold i;pose proof(w2n_lt a);lia]. }
unfold YB in W.
exists(scan_window base pos);split.
- intros c k Case.
change((c=base/\k=88) \/ (c=base/\k=24) \/ (c=base/\k=96) \/ (c=pos/\k=24))in Case.
destruct Case as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];split;try lia.
+exists base,size;repeat split;try assumption;lia.
+exists base,size;repeat split;try assumption;lia.
+exists base,size;repeat split;try assumption;lia.
+exists p,n;unfold i in*;repeat split;try assumption;lia.
- exists pos,24;split;[right;right;right;split;reflexivity|].
unfold YB;unfold i in*;lia.
Qed.
Definition YZa(sys:S)bs(tx arr:word 64) (P:word 64->N->Prop) :=
(forall c len,P c len ->w2n arr+128<=w2n c/\24<=len/\w2n c+len<=w2n tx) /\
(exists base n,P base n/\96<=n) /\
(exists w prev,YaC sys w prev/\forall b k c len,YZ prev b k ->P c len ->YV b k c len) /\
(forall u,account_snapshot sys u bs tx ->forall hp old,List.Forall2(YaR u bs)(block_rows++[YaF])old ->
(forall r,List.In r old ->YaB u hp r) ->forall r,List.In r old ->forall b k c len,YZ r b k ->P c len ->YV b k c len).
Theorem Yiqf(sys s t:S)bs tx arr P:w2n bs+80<=w2n arr+128 ->w2n(YE bs)<=w2n arr+128 ->YZa sys bs tx arr P ->
(forall q,target_clear sys bs tx arr q ->forall c k,YZ q c k ->w2n arr+128<=w2n c ->forall a,YB c k a ->memory t a=memory s a) ->Yb9 P s t.
Proof.
intros Floor Key(Bounds&Buffer& (w&prev&Cache&Gap) &Rows)Keep p n a Piece W.
destruct(Yiqe P tx(fun b len J=>proj2(Bounds b len J))Buffer p n a Piece W)as(q&Cover&c&k&Seg&Cell).
assert(Limits:forall b len,YZ q b len ->w2n arr+128<=w2n b/\24<=len/\w2n b+len<=w2n tx).
{ intros b len Part;destruct(Cover b len Part)as(Size&d&m&D&L&R).
specialize(Bounds d m D);lia. }
refine(Keep q _ c k Seg(proj1(Limits c k Seg))a Cell).
split;[intros b len Part;specialize(Limits b len Part);lia|].
split.
- intros b len d m(-> & ->)Part;left;unfold Yc6;specialize(Limits d m Part);lia.
- split.
+exists w,prev;split;[exact Cache|].
intros b len d m B Part;destruct(Cover d m Part)as(_&e&l&E&L&R).
specialize(Gap b len e l B E);unfold YV in*;lia.
+intros u Step hp old O Ready r I b len d m B Part.
destruct(Cover d m Part)as(_&e&l&E&L&R).
specialize(Rows u Step hp old O Ready r I b len e l B E);unfold YV in*;lia.
Qed.
End QSb.
Module QchI.
Import HostMemory.
Import Base Classical.
Import words.
Import panSem.
Import QX2 QO2 Qdo Qvv QsS Qaz QgF QbA Qaq Qas QY QZ Qkm.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QSb QK0 Qpr QrI QOG QpA Qpp Qvm QcI Qa3 QaP Qad Qbd.
End QchI.
Module QchJ.
Import HostMemory.
Import Base Classical.
Import words.
Import panSem.
Import QX2 QO2 Qdo Qvv QsS Qaz QgF QbA Qaq Qas QY QZ Qkm.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QSb QK0 Qpr QrI QOG QpA Qpp Qvm QcI Qa3 QaP Qad Qbd.
Import Qsj Q4n.
Import finite_map.
 
Theorem Yiqg(last z sys:S)bs arr tx packet hp h0 previous prior oldOwn oldTx world item ws ix:YaB last hp ix ->w2n arr+128<=w2n(Yx ix) ->w2n bs+80<=w2n arr+128 ->w2n(YE bs)<=w2n arr+128 ->w2n bs+80<=w2n packet ->w2n hp<=w2n h0 ->w2n h0<=w2n tx ->YhE z h0 oldOwn bs oldTx arr previous prior ->oldOwn packet 96 ->
(forall b k,YZ ix b k ->oldOwn b k) ->YaC last ws item ->YaC sys world item ->
(forall v q,YaC last v q ->forall b len c k,YZ ix b len ->YZ q c k ->w2n bs<w2n c+k ->YV b len c k) ->
(forall a,w2n a+8<=w2n h0 ->a<>(packet+n2w 40)%w ->memory sys a=memory z a) ->target_clear sys bs tx arr ix.
Proof.
intros R Floor Order KeyBound Before Age Upper Top Packet Inc Start Live Cache Write.
assert(Span:forall c len,YZ ix c len ->w2n arr+128<=w2n c/\24<=len/\w2n c+len<=w2n tx).
{ intros c len Part.
destruct(Yde last hp ix c len R Part)as(A&C).
destruct R as(Base&_&Stride&Contents).
pose proof(Yhi last hp _ _ _ _ Contents Base Stride c len Part)as(_&B&_);lia. }
split;[intros c len Part;specialize(Span c len Part);lia|].
split.
- intros b len d m(-> & ->)Part;left;unfold Yc6;specialize(Span d m Part);lia.
- split.
+exists world,item;split;[exact Live|].
intros b k c len Seg Part.
destruct(N.lt_ge_cases(w2n bs)(w2n b+k))as[High|Low].
*specialize(Cache ws item Start c len b k Part Seg High);unfold YV in*;lia.
*left;specialize(Span c len Part);lia.
+intros build FromSys ht old Table Fresh r I b k c len Seg Part.
pose proof Top as(_&_&_&_&_&Rows&_&Ready& (Group&_) &_&Gap&Bounds&_&Key&_).
pose proof(proj2(proj2(Bounds packet 96 Packet)))as Limit.
pose proof(w2n_lt h0)as Cap.
assert(Slots:forall i,i<=72 ->Yj sys bs i=Yj z bs i).
{ intros i Bound;unfold Yj;apply Write.
- rewrite Yq by lia;lia.
- intros Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
assert(Kept:forall q,List.In q(previous++prior) ->YaB z h0 q ->Yb9(YZ q)z sys).
{ intros q In ReadyQ p width a Piece0 Cell.
pose proof(proj2(Yde z h0 q p width ReadyQ Piece0))as Fit.
pose proof(proj2(Group q In)packet 96 p width Packet Piece0)as Away.
unfold YB in Cell;unfold YV in Away.
apply Write;[lia|]. intros ->;rewrite Yq in Cell by lia;lia. }
pose proof(YiQJ z sys bs tx h0 previous Rows Ready Slots(fun r I=>Kept r(in_or_app _ _ _(or_introl I))(Ready r I)))as Seed.
destruct(N.lt_ge_cases(w2n b) (w2n tx))as[Early|Late].
*destruct(Y6U z build bs tx h0 previous Rows Ready(Ych z sys build bs tx Seed FromSys)ht old Table Fresh r I b k Seg Early)as(q&Q&Piece).
destruct(proj2(Group q(in_or_app _ _ _(or_introl Q)))c len b k(Inc c len Part)Piece);[now right|now left].
*right;specialize(Span c len Part);lia.
Qed.
End QchJ.
Module QchK.
Import HostMemory.
Import Base Classical.
Import words.
Import panSem.
Import QX2 QO2 Qdo Qvv QsS Qaz QgF QbA Qaq Qas QY QZ Qkm.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QSb QK0 Qpr QrI QOG QpA Qpp Qvm QcI Qa3 QaP Qad Qbd.
Import Qsj Q4n.
Import finite_map.
Import QchJ Q29 Qb9 Qcj QXC QbP QzK.
Import panProps.
 
Theorem Yiqh(last origin z sys:S)bs arr tx packet hp h0 previous prior oldOwn oldTx world item ix registry regions X:Ye7 X origin last hp registry regions packet ->YaB last hp ix ->
(forall b k,YZ ix b k ->X b k) ->w2n arr+128<=w2n(Yx ix) ->w2n bs+80<=w2n arr+128 ->w2n(YE bs)<=w2n arr+128 ->w2n bs+80<=w2n packet ->w2n hp<=w2n h0 ->w2n h0<=w2n tx ->YhE z h0 oldOwn bs oldTx arr previous prior ->oldOwn packet 96 ->
(forall b k,YZ ix b k ->oldOwn b k) ->Yb9(YZ ix)last z ->memaddrs sys=memaddrs last ->be sys=be last ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yx ix)) ->YFj sys bs ->YaC sys world item ->
(forall a,w2n a+8<=w2n h0 ->a<>(packet+n2w 40)%w ->memory sys a=memory z a) ->YaB sys tx ix/\ target_clear sys bs tx arr ix.
Proof.
intros((_&Sep&_) &_&_&_&_&Region&_)Ready Covered Floor Order Key Before Age Upper
Top Packet Inc Kept Dom Byte Name(q&Named&Read&Cache)Live Write.
assert(At:forall bound:word 64,w2n hp<=w2n bound ->YaB sys bound ix).
{ intros bound Grow;destruct Ready as(Base&Width&Wide&Contents).
refine(conj Base(conj Width(conj Wide(YfL last sys hp bound _ _ _(table_lanes ix)_
Contents Grow Width eq_refl Dom Byte _)))).
intros b len a Part Cell.
destruct(Sep b len(Covered b len Part))as(_&_&End&Apart&_).
specialize(Apart packet 96 Region).
refine(eq_trans(Write a _ _) (Kept b len a Part Cell));unfold YB in Cell;[lia|].
intros ->;unfold YV in Apart.
pose proof Top as(_&_&_&_&_&_&_&_&_&_&_&Bounds&_).
pose proof(proj2(proj2(Bounds packet 96 Packet)))as Limit.
rewrite Yq in Cell by(pose proof(w2n_lt h0);lia);lia. }
rewrite Named in Name;injection Name as Same.
rewrite Same,(YqV sys h0 ix(YaQ sys h0 ix(At h0 Age)))in Read.
subst q;split;[apply At;lia|].
exact(Yiqg sys z sys bs arr tx packet h0 h0 previous prior oldOwn oldTx world item world ix(At h0 Age)Floor Order Key Before(N.le_refl _)Upper Top Packet Inc Live Live Cache Write).
Qed.
End QchK.
Module QchL.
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
Import QaA QbA QcI QHn QbP QeE Qar QA8 QY QT Qag QcQ QbF QZ QboE QQ Qc8i Qaf QJ Q29 Q4n QBn QjH QN Qaq Qas QG Qc4p Qaz Qvx QyD Qu4 QsT QsS QaD0 Qea.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QchK Qsj Qc8y Qvv Qkm Qpr QcI Qyz QCs QXC Qae.
Theorem Yiqi(initial s z sys:state 64 HostMemory.HostMemory)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X h bound world item:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let bytes:=w2n stop-w2n packet in w2n msg+176<=w2n packet ->mapped initial ->reached QG.entry_call initial(Yi guestFn_merge_tx_into_block)s ->YdP s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YlE X s dir packet) ->Ydn s bs tx buf arr msg owns X ->YVU s bs tx sources ->YlX s bs bo buf(Ydp sources) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->owns bs 80 ->owns tx 72 ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->YeZ s bs arr ->Yb1 s tx ->Yia s tx hp0 outer sources ->YhN s hp0 sources X ->
(forall r,List.In r sources ->w2n tx+72<=w2n(Yx r)) ->
(forall r q,List.In r sources ->List.In q sources ->Yx r<>Yx q ->Yaw(YZ r)q) ->
(forall bw,Yj s bs 32=panSem.Word bw ->Yd7 s bw) ->evaluate(Yi guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->Yj2 s bs tx buf arr ->YmA s msg ->named_storage_index_covered s X ->96<=bytes ->(forall r,List.In r sources ->Yau r=32 ->w2n packet+96<=w2n(Yx r)) ->w2n bs+80<=w2n arr+128 ->w2n bs+80<=w2n packet ->Yo z h ->w2n h<=w2n bound ->memaddrs sys=memaddrs s ->be sys=be s ->FLOOKUP(globals sys)(Yag true)=FLOOKUP(globals s)(Yag true) ->YFj sys bs ->YaC sys world item ->
(forall a,w2n a+8<=w2n h ->a<>(packet+n2w 40)%w ->memory sys a=memory z a) ->exists ix,FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yx ix)) /\
Yau ix=60/\YaB sys bound ix/\target_clear sys bs bound arr ix/\
w2n arr+128<=w2n(Yx ix) /\(forall b k,YZ ix b k ->X b k).
Proof.
intros owns bytes Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Protected Headers Cover Big Late OrderB RoomB Hp Bound Dom Byte Key Cache LiveSys Write.
destruct(YVg s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X Reg Work Order Front Small Before Fit)as(origin&registry&reg&ks&ns&ord&half&parts1&records1&zones1&hpt&row&st&Name&Size& (Live&_) &Ht&_&_&_&_&_&SlotRow&ReadyRow&_&_&_&_&_&RetRow&_).
destruct(Peers hpt row st Ht RetRow Name Size Live)as(End&_&ReadApart&Apart).
pose proof(YhcB s bs tx msg fence first owns buf arr hpt st(proj1 Reg)Protected Headers Ht Name Live)as Reserve.
assert(Sep:forall r,List.In r sources ->Yau r=32 ->Yaw(YZ st)r).
{ intros r I Width;apply YBD;intros b k c l Seg.
apply(Apart b k c l);exists r;auto. }
destruct(Yhc2 initial s z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X(YZ st)Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Reserve Sep)as(_& (region&Inc&Keep&_) &_).
destruct(YhdF initial s z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X(YZ st)Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Reserve Sep Big Late)as(top&previous&prior&oldOwn&Top&_&Packet&More& (limit&_&Limit&Grow) &_).
assert(top=h)by(pose proof(proj1 Top)as H;unfold Yo in H,Hp;rewrite Hp in H;now injection H);subst top.
specialize(Grow hpt Ht).
assert(Low:w2n arr+128<=w2n(Yx st)).
{ destruct(proj1 Reg)as(hp&old&fresh&warm&H&Al&Cap&B&Gl&F&Msg&End0&Bs&Ts&Bl&Tr&W&Group&_).
unfold Yo in Ht,H;rewrite Ht in H;injection H as<-.
exact(proj1(Protected hpt old fresh st Ht Bl Tr(fun r I=>proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))Name Live)). }
pose proof(Cover hpt st Ht Name Live)as Covered.
pose proof Reg as(_&hp&parts&records&zones&old&fresh&index&A&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&
(_& (start&registry' &regions&Group0&_) &_) &_).
unfold Yo in Ht,A;rewrite Ht in A;injection A as<-.
assert(Kept:Yb9(YZ st)s z).
{ intros b k a Part Word;exact(Keep b k a(Inc b k(or_intror(or_intror Part)))Word). }
pose proof(Yiqh s start z sys bs arr bound packet hpt h previous prior oldOwn tx world item st registry' regions X
Group0 Live Covered Low OrderB ltac:(lia)RoomB ltac:(lia)Bound Top Packet More Kept Dom Byte(eq_trans Key Name)Cache LiveSys Write)as(Ready&Clear).
exists st;exact(conj(eq_trans Key Name)(conj Size(conj Ready(conj Clear(conj Low Covered))))).
Qed.
End QchL.
Module Q3i.
Import Q4n QHn Q1x Qac QCs.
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
Import QaA QbA QcI QHn QbP QeE Qar QA8 QY QT Qag QcQ QbF QZ QboE QQ Qc8i Qaf QJ Q29 Q4n QBn QjH QN Qaq Qas QG Qc4p Qaz Qvx QyD Qu4 QsT QsS QaD0 Qea.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Q6v Qc8R Qpp Qpr QrI QzK Qyz Qae.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q2t Qc8j Qvv Qa3 Q4n.
Import Q2G QK0 QchG QchH QaA Qad Qyc Qc3w QwU Qkm.
 
Definition Yiqj(sys:S)bs(arr:word 64)item(last:S)hp dir origin packet registry regions records zones X:=exists ws pl msg,Ye7 X origin last hp registry regions packet/\
Yjp last hp dir registry regions X/\
Yk7 registry regions records zones/\
Yg9 last ws bs pl msg X item/\
X(n2w 88)(w2n arr+128-88) /\
FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir) /\
YhcF sys bs hp/\
(forall top,Yo sys top ->w2n hp<=w2n top) /\
memaddrs sys=memaddrs last/\be sys=be last/\
Yb9(YnV last hp dir registry regions X)last sys.
Import QSb QchI Qc8y QaI Qdh QHb Qc8i Q97 Qaw9 QdW Qab QQ QZ Qaa QY.
Import QchL QE4 QTT Qsj.
Definition Yiqk(sys:S)bs tx arr(oldX:word 64->N->Prop) :=exists ix,FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yx ix)) /\
Yau ix=60/\YaB sys tx ix/\target_clear sys bs tx arr ix/\
w2n arr+128<=w2n(Yx ix) /\(forall b k,YZ ix b k ->oldX b k).
Definition Yiql(last sys:S)hp dir packet bs arr buf records zones X:=exists pl rows n bo tx log cell floor stop msg fence first parts,let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YkB last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\
Ydn last bs tx buf arr msg owns X/\
YcM last hp dir parts records zones/\
Yj2 last bs tx buf arr/\Y44 last sys dir/\YLI last sys/\
Yhc5 last bs/\YmA last msg/\YhcJ last sys/\
(exists st,FLOOKUP(globals last)(Yag true)=Some(ValWord(Yx st)) /\
Yau st=60/\YrD last hp parts records zones st) /\
(forall bound,Yo sys bound ->YFj sys bs ->Yiqk sys bs bound arr X).
End Q3i.
Module QchM.
Import Q6v Q2t Qcge QMH QfO QAM QDu Q8p Qsj Qaz QbA QMV QO2 Qdo QZ QX2 Q9y QBa Q9x QSh QDd Qa3 QAx QgV Qu6 QIk QaR.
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
Import QaA QcI Qpp Qxf QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QgT QfG Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qaq Qas QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QfJ QsS Qck QbN QEI Qae Qea QdX QE4 Q9z Q5l QUt QU8 Q3E Qij Qag Qaf Qaa Qaj QQ Qa9 QY Qvv Qkm QaQ Qbd Q9G QCJ QeT.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcgf QchB QchC QchE QchD Qdh QwL QjH Qyc QzK Qvx Qq7.
Import QK0 QchF.
Import Qr7 Qag QeE QA6 Q6c Qbf Qac.
Import Q99 Q3i QSb Q2G Qsj Qaz.
 
Definition Yiqm(registry:word 64->table_instance->Prop)
(regions:word 64->N->Prop) (b:word 64)n:=forall c k,regions c k \/ (exists ad r,registry ad r/\YZ r c k) ->YV b n c k.
Definition Yiqn registry regions:=fun ad=>Yiqm registry regions ad 40.
Definition Yiqo registry regions:YAx:=fun _ _=>Yiqm registry regions.
 
Definition Yiqp(sys b:S)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first
hp0 oldX records0 zones0:=let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
exists X,Yj2 b bs tx buf arr/\Yby b msg/\YBo b/\
YrA sys b/\named_storage_index_covered b X/\
Ydn b bs tx buf arr msg owns X/\
YdP b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=>YYC oldX X hp0 hp packet/\
(forall ad,records ad ->records0 ad \/w2n hp0<=w2n ad) /\
(forall c k,YKK records zones c k ->YKK records0 zones0 c k \/w2n hp0<=w2n c) /\
exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yx ix)) /\
Yau ix=60/\YrD b hp parts records zones ix) .
End QchM.
Module QchN.
Import Base Classical.
Import words.
Import finite_map.
Import panSem.
Import Qj7 QdW Qdh Qas Qaq Qa3 QbP Qb9 Qcj.
Import Qoh Qzn Qf7 QY QZ Qad QwC.
Open Scope N_scope.
 
Definition Yiqq(zs:YAx)(area:word 64->N->Prop):YAx:=fun ad k b len=>YwU(zs ad k)b len/\ YwU area b len.
Lemma Yiqr {F}(s:state 64 F)hp dir ps rs zs area:YcM s hp dir ps rs zs ->Yhb0 s rs area ->YcM s hp dir ps rs(Yiqq zs area).
Proof.
intros(H&Name&Low&Bounds&Index& [At Rc Cov Sep Pair Fit])Reads.
refine(conj H(conj Name(conj Low(conj Bounds(conj Index _)))));constructor.
- intros ad A k;destruct(At ad A k)as(l&d&n&cap&Slot&W&Used&Cap&Width&Order&Next&Span&Head&Buf).
destruct(Reads ad A k)as(r&q&m&c&S& (D&_&C) &_&_&_&_&_&Room&Hd&Data).
rewrite Slot in S;injection S as<-.
destruct W as(D0&Count&C0);rewrite D0 in D;injection D as<-.
rewrite C0 in C;injection C as Eq.
pose proof(w2n_lt Yz)as Limit.
rewrite !N.mod_small in Eq by nia;subst c.
exists l,d,n,cap;split;[exact Slot|split;[unfold Yfg;auto|]].
do 6(split;[assumption|]);split.
+exists l,24;split;[split;assumption|lia].
+exists d,(cap*Yw9 k);split;[split;assumption|lia].
- exact Rc.
- intros ad k b n A[(p&m&Z&L&U)_].
destruct(Cov ad k p m A Z)as(q&r&Q&B&E);exists q,r;split;[exact Q|lia].
- intros ad peer k b n A B[(p&m&Z&L&U)_].
specialize(Sep ad peer k p m A B Z);unfold YV in*;lia.
- intros ad peer i j A B Diff b n p k[(q&m&Z&L&U)_] [(r&t&T&E&G)_].
specialize(Pair ad peer i j A B Diff q m r t Z T);unfold YV in*;lia.
- intros ad k b n A[(p&m&Z&L&U)_];specialize(Fit ad k p m A Z);lia.
Qed.
End QchN.
Module QchO.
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
Import Qdh QbP QzZ Qjs Qep Qm0 QdW Qj7 QiG QQ Qaq Qas Qae Qa3.
Open Scope N_scope.
Import QpA QwL QC8 QrI QK0 QfO Qkm.
 
Lemma Yiqs {F}(s:state 64 F)hp dir registry R X parts b n:Yjp s hp dir registry R X ->YTz s hp dir 20 24 parts b n ->YnV s hp dir registry R X b n.
Proof.
intros(_&_&Accounts)(ks&ns&ord&pos&cap&Layout&Limit&Min&Count&Sep&Piece).
right;exists ks,ns,ord,pos,cap;do 4(split;[assumption|]);split;[|exact Piece].
apply Y8G;intros p len Own c k Seg.
refine(YJm s hp dir _ _ parts c k p len Accounts _ Own).
exists ks,ns,ord,pos,cap;repeat first[assumption|split].
Qed.
Theorem Yiqt {F}(s t:state 64 F)hp top dir registry R X parts records zones:Yjp s hp dir registry R X ->YcM s hp dir parts records zones ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->Yb9(YnV s hp dir registry R X)s t ->Ynv t top dir 20 24 parts(fun _ ad=>records ad).
Proof.
intros Accounts(_&_&_&_&Index&_)Grow D B Keep.
refine(YeBj s t hp top dir 20 24 3 parts parts records Index Grow D B eq_refl(or_introl(or_introl eq_refl)) (or_introl eq_refl)_).
intros b n P a W;exact(Keep b n a(Yiqs s hp dir registry R X parts b n Accounts P)W).
Qed.
Lemma Yiqu {F}(s:state 64 F)hp tab parts records zones more others:YcM s hp tab parts records zones ->Ynv s hp tab 20 24 more(fun _ ad=>others ad) ->YcM s hp tab parts(fun v=>records v/\others v)zones.
Proof.
intros(H&N&L&B&Index&Lists)Alt.
refine(conj H(conj N(conj L(conj B(conj(YhbQ s hp tab parts records more others Index Alt)_))))).
destruct Lists as[A C D E G I];constructor.
- intros v[R _];exact(A v R).
- intros v[R _];exact(C v R).
- intros v k b len[R _];exact(D v k b len R).
- intros v q k b len[R _][Q _];exact(E v q k b len R Q).
- intros v q k j[R _][Q _];exact(G v q k j R Q).
- intros v k b len[R _];exact(I v k b len R).
Qed.
End QchO.
Module QchP.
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
Import Qdh QbP QzZ Qjs Qep Qm0 QdW Qj7 QiG QQ Qaq Qas Qae Qa3.
Open Scope N_scope.
 
Lemma Yiqv {F}(s x:state 64 F)top hp tab parts records more others:Ynv s hp tab 20 24 parts(fun _ v=>records v) ->Ynv(set_memory(memory s)x)top tab 20 24 more(fun _ v=>others v) ->Ynv s hp tab 20 24 parts(fun _ v=>records v/\ others v).
Proof.
intros[E|(Live&ns&nx&Nodes&Next&Values)]Alt;[now left|right;split;[exact Live|]].
exists ns,nx;split;[exact Nodes|split;[exact Next|]].
intros i v Range Tag Val t Agree;split;[exact(Values i v Range Tag Val t Agree)|].
destruct Alt as[(ks&ms&ord&half&_&Header&_)|(_&ms&mx&M&X&Entries)].
- pose proof(proj2(Header 64(n2w 1) (or_intror(or_introl eq_refl))))as One.
change(QY.Yj s tab 64=Word(n2w 1))in One;rewrite(proj2 Next)in One;injection One as ->.
change(0<w2n i<1)in Range;lia.
- pose proof(proj2 M)as N;change(QY.Yj s tab 40=Word ms)in N;rewrite(proj2 Nodes)in N;injection N as<-.
pose proof(proj2 X)as P;change(QY.Yj s tab 64=Word mx)in P;rewrite(proj2 Next)in P;injection P as<-.
exact(Entries i v Range Tag Val s(fun _ _ _ _ _=>eq_refl)).
Qed.
Import Qls Qmm QwC Q5U QzW QwL QZ Qac.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Theorem Yiqw(x tailfin before b:S)dir area tx packet stop bs pl rows count bo arr log buf msg fence first hp parts records:YdK x dir(YcS area tx) ->YJL x tailfin tx ->Yl9 tailfin before bs pl rows count bo arr tx log buf msg fence first packet stop ->Yl b=Yl before ->w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->Ynv b hp dir 20 24 parts(fun _ ad=>records ad) ->exists others,Ynv b hp dir 20 24 parts(fun _ ad=>records ad/\others ad) /\
(forall ad,records ad/\others ad ->area ad 40) /\
Yhb0 b(fun ad=>records ad/\others ad)area.
Proof.
intros(top&ps&rs&zs&D&Read&_&Lists)Past(_&_&_&Write&_)Frame Low Fit Index.
assert(Keep:forall p n,Yen x top dir ps rs zs p n ->forall a,YB p n a ->memory b a=memory x a).
{ intros p n P a W;destruct(Ynk x top dir ps rs zs D p n P)as(L&N&_).
pose proof(proj1(Read p n P))as U.
rewrite(f_equal(fun z=>memory z a)Frame:memory b a=memory before a).
rewrite Write;[exact(Past p n a L N U W)|].
intros i I ->;unfold YB in W;rewrite Yq in W by(pose proof(w2n_lt stop);lia);lia. }
exists rs;split.
- refine(Yiqv b x top hp dir parts records ps rs Index _).
destruct D as(_&_&_&_&Alt&_).
refine(YeBj x(set_memory(memory b)x)top top dir 20 24 3 ps ps rs Alt(N.le_refl _)eq_refl eq_refl eq_refl(or_introl(or_introl eq_refl)) (or_introl eq_refl)_).
intros p n P;exact(Keep p n(or_introl P)).
- split;[intros ad[_ A];exact(proj2(Read ad 40(or_intror(or_introl(conj A eq_refl)))))|].
pose proof(Yhb1 x b top dir ps rs zs _ Lists Keep)as After.
intros ad[_ A]k;refine(YD6 b(YcS area tx)area _ _ _ _(After ad A k)).
intros p n P;exact(proj2 P).
Qed.
End QchP.
Module QchQ.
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
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU Qd6 QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad.
Open Scope N_scope.
Import Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR Qn0 QkS Qj7 QC7 QQr Qhz Qzn QeJ QtL QRu Qd6 Ql7 QbF QHb QiG.
Import QjH QchN QwC QzZ QchO Qq7 Qd8 Qez Qep QE4 Qoh Qdh QbP.
 
Lemma Yiqx {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(extra next:word 64 -> (word 64->N->Prop) -> (word 64->Prop) ->YAx ->Prop)more(others:word 64->Prop)area top:YdP s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra ->Yo s top ->Ynv s top dir 20 24 more(fun _ ad=>others ad) ->Yhb0 s others area ->
(forall ps rs zs,YcM s top dir ps rs zs ->extra top ps rs zs ->next top ps(fun ad=>rs ad/\others ad) (Yiqq zs area)) ->YdP s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns next.
Proof.
intros(T&hp&parts&records&zones&old&fresh&index&H&Dir&Rows&Tx&Group&Ready&Sep&Name&Bytes&Low&Live&Apart&Away&Safe&Floor&Bound&Scan& ((Prot&Warm) &E) &IX)Hp Alt Reads Step.
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
set(rs:=fun ad=>records ad/\others ad);set(zs:=Yiqq zones area).
assert(P:forall b k,Ycx parts records zones b k ->Ycx parts rs zs b k).
{ intros b k(Cov&Rec&Z);split;[exact Cov|split].
- intros ad[A _];exact(Rec ad A).
- intros ad j p len[A _] [(q&m&Q&L&U)_].
specialize(Z ad j q m A Q);unfold YV in*;lia. }
assert(Table:forall r,Yud parts records zones r ->Yud parts rs zs r).
{ intros r R b k K;exact(P b k(R b k K)). }
split;[exact T|exists top,parts,rs,zs,old,fresh,index].
split;[exact Hp|split].
- apply Yiqr.
+exact(Yiqu s top dir parts records zones more others Dir Alt).
+intros ad[_ A];exact(Reads ad A).
- do 4(split;[assumption|]);split;[intros r R;exact(Table r(Sep r R))|].
do 6(split;[assumption|]);split;[exact(Table index Safe)|split].
+destruct Floor as(L&A&Z);split;[exact L|split].
*intros ad[R _];exact(A ad R).
*intros ad j b k[R _] [(q&m&Q&B&U)_];specialize(Z ad j q m R Q);lia.
+split;[exact Bound|split].
*destruct Scan as(B&X&C&Y&K);exact(conj(P _ _ B)(conj(P _ _ X)(conj(P _ _ C)(conj(P _ _ Y)(P _ _ K))))).
*split;[|exact IX];split;[|exact(Step parts records zones Dir E)].
split;[exact(P _ _ Prot)|].
destruct Warm as(W&warm&Rep&All);split;[exact(P _ _ W)|exists warm;split;[exact Rep|]].
intros r R;destruct(All r R)as(A&B);exact(conj A(Table r B)).
Qed.
End QchQ.
Module QchR.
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
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU Qd6 QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad.
Open Scope N_scope.
Import Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR Qn0 QkS Qj7 QC7 QQr Qhz Qzn QeJ QtL QRu Qd6 Ql7 QbF QHb QiG.
Import QjH QchN QwC QzZ QchO Qq7 Qd8 Qez Qep QE4 Qoh Qdh QbP.
Import QchP QchQ Qls Qmm Q5U QzW QchD QXQ.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yiqy(x tailfin before b:S)dir area tx packet stop bs pl rows n bo arr log buf msg fence first
cell floor owns oldX X hp0:YdK x dir(YcS area tx) ->
(forall p len,YwU area p len ->area p len) ->YJL x tailfin tx ->Yl9 tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->Yl b=Yl before ->w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->let bytes:=w2n stop-w2n packet in
YdP b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun hp parts records zones=>YYC oldX X hp0 hp packet/\
exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yx ix)) /\
Yau ix=60/\YrD b hp parts records zones ix) ->YdP b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun hp parts records zones=>YYC oldX X hp0 hp packet/\
(forall ad,records ad ->area ad 40 \/w2n hp0<=w2n ad) /\
(forall c k,YKK records zones c k ->YKK(fun ad=>area ad 40) (fun _ _=>area)c k \/w2n hp0<=w2n c) /\
exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yx ix)) /\
Yau ix=60/\YrD b hp parts records zones ix).
Proof.
intros Read Down Past Pub Frame Low Fit bytes Scan.
pose proof Scan as(_&hp&parts&records&zones&old&fresh&index&H& (_&_&_&_&I&_) &_).
destruct(Yiqw x tailfin before b dir area tx packet stop bs pl rows n bo arr log buf msg fence first
hp parts records Read Past Pub Frame Low Fit I)as(others&Alt&Ad&Lists).
refine(Yiqx b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns _ _
parts _ area hp Scan H Alt Lists _).
intros ps rs zs D(Res&ix&Name&Width&Ready&Protected).
split;[exact Res|split;[intros ad[_ A];left;exact(Ad ad A)|split]].
- intros c k(ad&i& [_ A] &_&Cover);left;exists ad,i;split;[exact(Ad ad A)|exact(Down c k Cover)].
- exists ix;split;[exact Name|split;[exact Width|split;[exact Ready|]]].
intros p len P;destruct(Protected p len P)as(Cov&Rec&Z);split;[exact Cov|split].
+intros ad[A _];exact(Rec ad A).
+intros ad j q m[A _] [(r&t&R&L&U)_].
specialize(Z ad j r t A R);unfold YV in*;lia.
Qed.
End QchR.
Module QchS.
Import Q6v Q2t Qcge QMH QfO QAM QDu Q8p Qsj Qaz QbA QMV QO2 Qdo QZ QX2 Q9y QBa Q9x QSh QDd Qa3 QAx QgV Qu6 QIk QaR.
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
Import QaA QcI Qpp Qxf QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QgT QfG Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qaq Qas QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QfJ QsS Qck QbN QEI Qae Qea QdX QE4 Q9z Q5l QUt QU8 Q3E Qij Qag Qaf Qaa Qaj QQ Qa9 QY Qvv Qkm QaQ Qbd Q9G QCJ QeT.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcgf QchB QchC QchE QchD Qdh QwL QjH Qyc QzK Qvx Qq7.
Import QK0 QchF.
Import Qr7 Qag QeE QA6 Q6c Qbf Qac.
Import Q99 Q3i QSb Q2G Qsj Qaz.
Import QchM QchR Qls Qmm Q5U QzW Qoh.
Definition Yiqz(sys b:S)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first
hp0 oldX:=let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
exists X,Yj2 b bs tx buf arr/\Yby b msg/\YBo b/\
YrA sys b/\named_storage_index_covered b X/\
Ydn b bs tx buf arr msg owns X/\
YdP b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=>YYC oldX X hp0 hp packet/\
exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yx ix)) /\
Yau ix=60/\YrD b hp parts records zones ix) .
Theorem Yir0(sys x tailfin before b:S)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first
hp oldX registry regions:Yih sys(YcS(YcS(Yiqm registry regions)tx)) ->
(forall area,Yih sys(YcS area) ->YdK x dir area) ->YJL x tailfin tx ->Yl9 tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->Yl b=Yl before ->w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->Yiqz sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp oldX ->Yiqp sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp oldX(Yiqn registry regions) (Yiqo registry regions).
Proof.
intros Seed At Past Pub Frame Low Size(X&P&W&A&O&C&Work&Scan).
exists X;do 6(split;[assumption|]).
refine(Yiqy x tailfin before b dir(Yiqm registry regions)tx packet stop bs pl rows n bo arr log buf msg fence first
cell floor _ oldX X hp(At _ Seed)_ Past Pub Frame Low Size Scan).
intros p len(q&m&Q&L&U)c k K;specialize(Q c k K);unfold YV in*;lia.
Qed.
End QchS.
Module QchT.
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
Import Qdh QbP QzZ Qjs Qep Qm0 QdW Qj7 QiG QQ Qaq Qas Qae Qa3.
Open Scope N_scope.
Import QpA QwL QC8 QrI QK0 QfO Qkm.
Import QwC Qmm Qpr QYk Qyc Qoh Qzn.
 
Lemma Yir1 {F}(origin s:state 64 F)hp tab parts records zones bs X registry R packet(area:word 64->N->Prop):Ye7 X origin s hp registry R packet ->Yjp s hp tab registry R X ->YcM s hp tab parts records zones ->Yk7 registry R records zones ->YBC s bs X ->
(forall b len,(forall c k,R c k \/ (exists ad r,registry ad r/\YZ r c k) ->YV b len c k) ->area b len) ->Yhb2 s hp tab parts records zones(YcS area hp).
Proof.
intros((_&Sep&_) &_) (_&_&Accounts)Dir Private Ind Clear.
pose proof Dir as(H&_&_&_&_&Lists).
pose proof Lists as[At _ _ _ _ Limit].
assert(Zone:forall b len,YKK records zones b len ->YcS area hp b len).
{ intros b len Z;split.
- destruct Z as(ad&j&A&J);exact(Limit ad j b len A J).
- apply Clear;intros c k K;exact(proj2(Private c k K)b len Z). }
split.
- intros b len Piece;split;[exact(proj2(proj2(Ynk s hp tab parts records zones Dir b len Piece)))|].
apply Clear;intros c k K;destruct Piece as[T|[(A& ->)|(ad&j&A&Slot& ->)]].
+refine(YJm s hp tab _ _ parts b len c k Accounts T _).
destruct K as[P|(ad&r&V&W)];[now left|right;right;exists ad,r;auto].
+exact(proj1(Private c k K)b A).
+destruct(YeBk s hp parts records zones ad j b Lists A Slot)as(p&n&Q&L&U).
pose proof(proj2(Private c k K)p n(ex_intro _ ad(ex_intro _ j(conj A Q))))as Away.
unfold YV in*;lia.
- split.
+intros r Name Ready b len B.
destruct(Sep b len(Ind hp r H Ready(or_intror Name)b len B))as(_&_&End&Regions&Rows).
split;[exact End|apply Clear];intros c k[P|(ad&v&V&W)].
*exact(Regions c k P).
*exact(proj1(Rows ad v V)c k W).
+intros ad A k;refine(YD6 s(zones ad k)_ ad _ _ _(At ad A k)).
intros b len Z;apply Zone;exists ad,k;auto.
Qed.
End QchT.
Module QchU.
Import Base Classical.
Import words.
Import lemmas.
Import panSem.
Import QwL QdW Qdh QzZ QcC Qgh Qdi QfU QdO Qiv QaH Qae Qaq QsX QZ QY QU Qfp Qzn.
Open Scope N_scope.
Import Qj7 QchO QchT Q3i QchM QK0 Qls Qmm Q97 Qkm QwC QYk QrI Qpr Qyc QbA QbP Qoh Qa3 Qas QN Qac QO2.
Import finite_map.
Import string.
Import mlstring.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Lemma Yir2(s t:S)hp top tab segments more records zones registry R X b len:Yjp s hp tab registry R X ->YcM s hp tab segments records zones ->Yb9(YnV s hp tab registry R X)s t ->YTz t top tab 20 24 more b len ->YTz s hp tab 20 24 segments b len.
Proof.
intros Ac Dir Same Table.
pose proof Dir as(_&_&_&_&Index&_).
destruct(YeFX s hp tab segments records Index)as(ks&ns&ord&pos&cap&Layout&End&Min&Cap&Sep).
assert(Head:YTz s hp tab 20 24 segments tab 88).
{ exists ks,ns,ord,pos,cap;exact(conj Layout(conj End(conj Min(conj Cap(conj Sep(or_introl(conj eq_refl eq_refl))))))). }
assert(Header:forall off,off<=80 ->Yj t tab off=Yj s tab off).
{ intros off Off;unfold Yj;apply(Same tab 88);[exact(Yiqs s hp tab registry R X segments tab 88 Ac Head)|];unfold YB.
pose proof(Ynk s hp tab segments records zones Dir tab 88(or_introl Head))as(_&_&Fit).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct Table as(ks' &ns' &ord' &pos' &cap' &Layout' &End' &_&Cap' &_&Piece).
pose proof Layout as(_&_&_&_&_&_&_& (_&Keys) & (_&Nodes) &_& (_&Order)).
destruct Layout' as(_&_&_&_&_&_&_& (_&Keys') & (_&Nodes') &_& (_&Order')).
rewrite(Header 32)in Keys' by lia.
rewrite(Header 40)in Nodes' by lia.
rewrite(Header 48)in Order' by lia.
rewrite(Header 80)in Cap' by lia.
rewrite Keys in Keys';injection Keys' as<-.
rewrite Nodes in Nodes';injection Nodes' as<-.
rewrite Order in Order';injection Order' as<-.
rewrite Cap in Cap';injection Cap' as CapEq.
assert(CapFit:cap<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(CapFit':cap'<dimword 64)by(pose proof(w2n_lt top);lia).
rewrite !N.mod_small in CapEq by lia;subst cap'.
exists ks,ns,ord,pos,cap;exact(conj Layout(conj End(conj Min(conj Cap(conj Sep Piece))))).
Qed.
End QchU.
Module QchV.
Import Q6v Q2t Qcge QMH QfO QAM QDu Q8p Qsj Qaz QbA QMV QO2 Qdo QZ QX2 Q9y QBa Q9x QSh QDd Qa3 QAx QgV Qu6 QIk QaR.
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
Import QaA QcI Qpp Qxf QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QgT QfG Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qaq Qas QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QfJ QsS Qck QbN QEI Qae Qea QdX QE4 Q9z Q5l QUt QU8 Q3E Qij Qag Qaf Qaa Qaj QQ Qa9 QY Qvv Qkm QaQ Qbd Q9G QCJ QeT.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcgf QchB QchC QchE QchD Qdh QwL QjH Qyc QzK Qvx Qq7.
Import QK0 QchF.
Import Qr7 Qag QeE QA6 Q6c Qbf Qac.
Import Q99 Q3i QSb Q2G Qsj Qaz.
Import QchM QchR Qls Qmm Q5U QzW Qoh.
Import QchS QEd Qb9 Qcj QchA.
Lemma Yir3(sys before b:S)p bs tx arr oldX msg fence first owns:Yo sys tx ->code sys=Yh ->reached body sys p before ->Yl b=Yl before ->Ywy sys sys before bs tx arr ->Yiqk sys bs tx arr oldX ->Y7 b bs tx msg fence first owns ->YrA sys b/\ named_storage_index_covered b oldX.
Proof.
intros HP Code Site Frame Through(ix&Name&Size&Ready&Clear&Floor&Covered)
(top&old&fresh&warm&Ptr&_&_&_&F&G&H&I&_).
assert(Dom:memaddrs b=memaddrs sys)by exact(eq_trans(f_equal(fun x=>memaddrs x)Frame)(YbD _ _ _ _ Site)).
assert(Byte:be b=be sys)by exact(eq_trans(f_equal(fun x=>be x)Frame)(YGy _ _ _ _ Site)).
assert(Key:FLOOKUP(globals b)(Yag true)=Some(ValWord(Yx ix))).
{ change(FLOOKUP(globals(Yl b))(Yag true)=Some(ValWord(Yx ix))).
rewrite Frame;exact(eq_trans(proj1(YePR sys before p Code Site))Name). }
assert(Live:YaB b top ix).
{ pose proof Ready as(Base&Width&Wide&Contents).
refine(conj Base(conj Width(conj Wide(YfL sys b tx top _ _ _(table_lanes ix)_
Contents ltac:(lia)Width eq_refl Dom Byte _)))).
intros c len a Part Cell.
pose proof(proj1(Yde sys tx ix c len Ready Part)).
exact(eq_trans(f_equal(fun x=>memory x a)Frame)(Through ix Clear c len Part ltac:(lia)a Cell)). }
split;[exact(Yf0y sys b tx top ix HP Name Ready Key Live)|].
intros hp q _ Named R;rewrite Key in Named;injection Named as Same.
rewrite<-(Ya8 b top hp ix q(YaQ b top ix Live)
(YaQ b hp q R)Same);exact Covered.
Qed.
End QchV.
Module QchW.
Import Q6v Q2t Qcge QMH QfO QAM QDu Q8p Qsj Qaz QbA QMV QO2 Qdo QZ QX2 Q9y QBa Q9x QSh QDd Qa3 QAx QgV Qu6 QIk QaR.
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
Import QaA QcI Qpp Qxf QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QgT QfG Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qaq Qas QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QfJ QsS Qck QbN QEI Qae Qea QdX QE4 Q9z Q5l QUt QU8 Q3E Qij Qag Qaf Qaa Qaj QQ Qa9 QY Qvv Qkm QaQ Qbd Q9G QCJ QeT.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcgf QchB QchC QchE QchD Qdh QwL QjH Qyc QzK Qvx Qq7.
Import QK0 QchF.
Import Qr7 Qag QeE QA6 Q6c Qbf Qac.
Import Q99 Q3i QSb Q2G Qsj Qaz.
Import QchM QchR Qls Qmm Q5U QzW Qoh.
Import QchS QchV QchA.
Definition Yir4(b:S)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first
hp0 oldX:=let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
exists X,Yj2 b bs tx buf arr/\Yby b msg/\YBo b/\
Ydn b bs tx buf arr msg owns X/\
YdP b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=>YYC oldX X hp0 hp packet/\
exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yx ix)) /\
Yau ix=60/\YrD b hp parts records zones ix) .
 
Theorem Yir5(sys before b:S)p bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first hp0 oldX:Yo sys tx ->code sys=Yh ->reached body sys p before ->Yl b=Yl before ->Ywy sys sys before bs tx arr ->Yiqk sys bs tx arr oldX ->w2n tx<=w2n packet ->Yir4 b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX ->Yiqz sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX.
Proof.
intros HP Code Site Frame Through Saved Low(X&P&W&A&Work&Scan).
set(owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
destruct(Yir3 sys before b p bs tx arr oldX msg fence first owns HP Code Site Frame Through Saved(proj1 Scan))as(Origin&Covered).
set(Y:=fun c k=>X c k \/exists h ix,Yo b h/\
FLOOKUP(globals b)(Yag true)=Some(ValWord(Yx ix)) /\
YaB b h ix/\YZ ix c k).
exists Y;refine(conj P(conj W(conj A(conj Origin(conj _(conj _ _)))))).
- intros h ix H N R c k Part;right;exists h,ix;auto.
- destruct Work as((Block&Mark) &Buf&Prefix&Index&Look).
refine(conj(conj(or_introl Block)_)(conj(or_introl Buf)(conj(or_introl Prefix)(conj _ _)))).
+intros h r H R Name c k Part;left;exact(Mark h r H R Name c k Part).
+intros h r H R Name c k Part;left;exact(Index h r H R Name c k Part).
+intros h old fresh warm H Bl Tr Msg Group a Cell.
destruct(Look h old fresh warm H Bl Tr Msg Group a Cell)as(c&k&J&Word).
exists c,k;exact(conj(or_introl J)Word).
- destruct Scan as(Runtime&top&parts&records&zones&old&fresh&index&H&B&C&D&E&F1&G&I&J&K&L&M&N1&O&Q&T&U&
(Heat&Reserve&Named) &IX).
split;[exact Runtime|exists top,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[refine(conj Heat(conj _ Named))|exact IX].
intros c k[Part|(h&ix&Ptr&Name&Ready&Part)];[exact(Reserve c k Part)|].
pose proof(Covered h ix Ptr Name Ready c k Part)as Old.
destruct(Origin h ix Ptr Name Ready)as(h0&Start&_&Base&_&Wide&Live).
unfold Yo in HP,Start,H,Ptr;rewrite HP in Start;injection Start as<-.
rewrite H in Ptr;injection Ptr as<-.
pose proof(Yhi sys tx _ _ _ _ Live Base Wide c k Part)as(Beg&Size&End).
split;[exact Beg|split;[exact Size|split;[exact(proj2(Yde b top ix c k Ready Part))|]]].
split;[left;lia|right;exists c,k;auto using N.le_refl].
Qed.
End QchW.
Module QchX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qeb Qez QT QNT QU QQ QFl QFo Qsj Qdo QN QSh Qas Qaz Qkm Qae Qea Qcj.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qn0 QaR QyD QzK Q1x QjH QbP QEI QCs Qyz Qc8j Qb9 QchV Q3i.
 
Lemma Yir6(sys b:S)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra ix:YdP b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra ->88<=w2n bs ->account_snapshot sys b bs tx ->Yb1 b tx ->target_clear sys bs tx arr ix ->w2n arr+128<=w2n(Yx ix) ->Yaw(fun p len=>p=buf/\len=64)ix ->
(forall h q,Yo b h ->FLOOKUP(globals b)(Yag true)=Some(ValWord(Yx q)) ->YaB b h q ->q=ix) ->Yj2 b bs tx buf arr.
Proof.
intros(_&top&os&rs&zs&old0&fresh0&index&Ptr&_&Rows&_&_&Strong&_)Small Snap Fields(Span&_&_&Block)Low Buf Unique hp old fresh q H Bl Tr Ready Name R.
specialize(Unique hp q H Name R);subst q.
refine(conj Low(conj _ Buf)).
intros p len c k[(-> & ->)|[(-> & ->)|(r&I&Part)]]Seg.
- left;specialize(Span c k Seg);change(w2n(n2w 88:word 64))with 88;lia.
- right;specialize(Span c k Seg);lia.
- apply in_app_or in I as[J|J].
+assert(Old:forall r,List.In r old0 ->YaB b top r)by(intros a A;exact(Strong a(in_or_app _ _ _(or_introl A))(or_introl A))).
pose proof(Yhx b hp top bs _ _ _ Bl Rows(fun a A=>Ready a(in_or_app _ _ _(or_introl A)))
(fun a A=>YaQ b top a(Old a A)))as Eq;subst old.
exact(Block b Snap top old0 Rows Old r J p len c k Part Seg).
+destruct(YhTM _ _ _ _ Tr J)as(spec&Member& (_&Slot) &_).
pose proof(Fields spec(Yx r)Member Slot).
pose proof(Yt4 b hp r p len(Ready r(in_or_app _ _ _(or_intror J)))Part).
specialize(Span c k Seg);right;lia.
Qed.
End QchX.
Module QchY.
Import Base Classical.
Import words.
Import lemmas.
Import panSem.
Import QwL QdW Qdh QzZ QcC Qgh Qdi QfU QdO Qiv QaH Qae Qaq QsX QZ QY QU Qfp Qzn.
Open Scope N_scope.
Import Qj7 QchO QchT Q3i QchM QK0 Qls Qmm Q97 Qkm QwC QYk QrI Qpr Qyc QbA QbP Qoh Qa3 Qas QN Qac QO2.
Import finite_map.
Import string.
Import mlstring.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QchU QE4 Qq7 Qep Qb7k QEI.
Definition Yir7 ix(b:word 64)len:=forall c k,YZ ix c k ->YV b len c k.
 
End QchY.
Module QchZ.
Import Q6v Q2t Qcge QMH QfO QAM QDu Q8p Qsj Qaz QbA QMV QO2 Qdo QZ QX2 Q9y QBa Q9x QSh QDd Qa3 QAx QgV Qu6 QIk QaR.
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
Import QaA QcI Qpp Qxf QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QgT QfG Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qaq Qas QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QfJ QsS Qck QbN QEI Qae Qea QdX QE4 Q9z Q5l QUt QU8 Q3E Qij Qag Qaf Qaa Qaj QQ Qa9 QY Qvv Qkm QaQ Qbd Q9G QCJ QeT.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcgf QchB QchC QchE QchD Qdh QwL QjH Qyc QzK Qvx Qq7.
Import QK0 QchF.
Import Qr7 QeE QA6 Q6c Qbf Qac.
Import Q99 Q3i QSb Q2G Qsj Qaz.
Import QchM QchR Qls Qmm Q5U QzW Qoh.
Import Qb9 Qcj QcN QiG QwC QchY Qag QEI QEd.
 
Theorem Yir8(sys x tailfin before b:S)p site bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first owns area:code sys=Yh ->reached body sys p before ->reached body sys site x ->Ybs x bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) ->YdK x dir(YcS area tx) ->YJL x tailfin tx ->Yl9 tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->Yl b=Yl before ->w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->forall hp ac,Yo b hp ->FLOOKUP(globals b)(Yag false)=Some(ValWord(Yx ac)) ->YaB b hp ac ->forall c k,YZ ac c k ->area c k.
Proof.
intros C At Visit(_&h&parts&records&zones&old&fresh&index&H&_&_&_&_&_&_&N&_&_&R&_)
(top&ps&rs&zs& (Ptr&_) &_&Read&_)Past(_&_&_&Write&_)Frame Low Fit hp ac HP Name Ready.
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct system_account_index_name as(Closed&Check).
assert(Key:FLOOKUP(globals b)(Yag false)=FLOOKUP(globals x)(Yag false)).
{ rewrite(f_equal(@globals 64 HostMemory.HostMemory)Frame:globals b=globals before).
exact(eq_trans(proj2(Yal _ _ Closed _ _ _ _ C Check At))
(eq_sym(proj2(Yal _ _ Closed _ _ _ _ C Check Visit)))). }
rewrite Key,N in Name;injection Name as Same.
specialize(Read index N R).
assert(Word:forall i,i<=80 ->Yj b(Yx index)i=Yj x(Yx index)i).
{ intros i Bound;unfold Yj.
assert(Seg:YZ index(Yx index)88)by(left;auto).
pose proof(proj1(Read _ _ Seg))as End.
pose proof(proj1 R)as Base;change(2701131776<=w2n(Yx index))in Base.
rewrite(f_equal(fun z=>memory z((Yx index+n2w i)%w))Frame:memory b((Yx index+n2w i)%w)=memory before((Yx index+n2w i)%w)).
rewrite Write.
- apply(Past(Yx index)88 _ ltac:(lia)ltac:(lia)End).
unfold YB;rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt stop);lia);lia. }
assert(Eq:YBW b(Yx index)=index).
{ rewrite<-(YqV x h index(YaQ x h index R))at 2.
unfold YBW,YN9;now rewrite !Word by lia. }
rewrite Same,(YqV b hp ac(YaQ b hp ac Ready))in Eq;subst ac.
intros c k Sg;exact(proj2(Read c k Sg)).
Qed.
End QchZ.
Module Qcha.
Import Q6v Q2t Qcge QMH QfO QAM QDu Q8p Qsj Qaz QbA QMV QO2 Qdo QZ QX2 Q9y QBa Q9x QSh QDd Qa3 QAx QgV Qu6 QIk QaR.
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
Import QaA QcI Qpp Qxf QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QgT QfG Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qaq Qas QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QfJ QsS Qck QbN QEI Qae Qea QdX QE4 Q9z Q5l QUt QU8 Q3E Qij Qag Qaf Qaa Qaj QQ Qa9 QY Qvv Qkm QaQ Qbd Q9G QCJ QeT.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcgf QchB QchC QchE QchD Qdh QwL QjH Qyc QzK Qvx Qq7.
Import QK0 QchF.
Import Qr7 Qag QeE QA6 Q6c Qbf Qac.
Import Q99 Q3i QSb Q2G Qsj Qaz.
Import QchM QchR Qls Qmm Q5U QzW Qoh.
Import QchS QchV QchA.
Import QchW QchX QchY QchZ QcN Qb9 Qcj.
Definition Yir9(b:S)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first
hp0 oldX:=let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
exists X,Yby b msg/\
Ydn b bs tx buf arr msg owns X/\
YdP b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=>YYC oldX X hp0 hp packet/\
exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yx ix)) /\
Yau ix=60/\YrD b hp parts records zones ix) .
Theorem YirA(sys x tailfin before b:S)p site bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first hp0 oldX ext:Yo sys tx ->code sys=Yh ->reached body sys p before ->reached body sys site x ->Yl b=Yl before ->Ywy sys sys before bs tx arr ->Yiqk sys bs tx arr oldX ->88<=w2n bs ->w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->Ybs x bs pl rows n bo arr tx log buf cell dir floor msg fence first ext packet(w2n stop-w2n packet) ->YJL x tailfin tx ->Yl9 tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->account_snapshot sys b bs tx ->Yb1 b tx ->
(forall area,Yih sys(YcS area) ->YdK x dir area) ->
(forall ix,FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yx ix)) ->YaB sys tx ix ->Yaw(fun c len=>c=buf/\len=64)ix/\
Yih sys(YcS(YcS(Yir7 ix)tx))) ->Yir9 b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX ->Yiqz sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX.
Proof.
intros HP C At Visit Frame Through Saved Small Low Fit Reg Past Publish Snap Fields Reads Index(X&Warm&Work&Scan).
set(owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
refine(Yir5 sys before b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX
HP C At Frame Through Saved Low _).
pose proof(proj1(Yir3 sys before b p bs tx arr oldX msg fence first owns HP C At Frame Through Saved(proj1 Scan)))as Origin.
destruct Saved as(ix&Name&Size&R&Clear&Floor&_).
destruct(Index ix Name R)as(Buf&Seed).
assert(Unique:forall h q,Yo b h ->FLOOKUP(globals b)(Yag true)=Some(ValWord(Yx q)) ->YaB b h q ->q=ix).
{ intros h q Ptr Key Live;destruct(Origin h q Ptr Key Live)as(top&_&N&I).
rewrite Name in N;injection N as Same.
exact(Ya8 sys top tx q ix(YaQ sys top q I)
(YaQ sys tx ix R)(eq_sym Same)). }
exists X;refine(conj _(conj Warm(conj _(conj Work Scan)))).
- exact(Yir6 sys b bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns _ ix
Scan Small Snap Fields Clear Floor Buf Unique).
- intros h ac st Ptr Ac St Live Ready.
specialize(Unique h st Ptr St Ready);subst st.
intros c k d len Part Seg.
exact(Yir8 sys x tailfin before b p site bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
ext(Yir7 ix)C At Visit Reg(Reads _ Seed)Past Publish Frame Low Fit h ac Ptr Ac Live c k Part d len Seg).
Qed.
End Qcha.
Module Qchb.
Import Q6v Q2t Qcge QMH QfO QAM QDu Q8p Qsj Qaz QbA QMV QO2 Qdo QZ QX2 Q9y QBa Q9x QSh QDd Qa3 QAx QgV Qu6 QIk QaR.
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
Import QaA QcI Qpp Qxf QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QgT QfG Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qaq Qas QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QfJ QsS Qck QbN QEI Qae Qea QdX QE4 Q9z Q5l QUt QU8 Q3E Qij Qag Qaf Qaa Qaj QQ Qa9 QY Qvv Qkm QaQ Qbd Q9G QCJ QeT.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcgf QchB QchC QchE QchD Qdh QwL QjH Qyc QzK Qvx Qq7.
Import QK0 QchF.
Import Qr7 Qag QeE QA6 Q6c Qbf Qac.
Import Q99 Q3i QSb Q2G Qsj Qaz.
Import QchM QchR Qls Qmm Q5U QzW Qoh.
Import QchY QchZ QchV Qc8j Q4n QOS Q1x Q97 Qb9 Qcj.
 
End Qchb.
Module Qchc.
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
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU Qd6 QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad.
Open Scope N_scope.
Import Qbh Qa9 Qbd Qbq QcK Qdc QaW QaR Qn0 QkS Qj7 QC7 QQr Qhz Qzn QRu Qd6 Ql7 QVJ QatG QwL QatB QBD Qm0 QWi Qfp Qdi QzZ QgM Q6Y Qdn QdB Qas QchY Qa3 Qiv.
Lemma YirB {F}(s:state 64 F)hp tab size stride parts(records:word 64->Prop)ix:
(forall p n,YTz s hp tab size stride parts p n ->Yir7 ix p n) ->Ynv s hp tab size stride parts(fun _ p=>records p) ->Ynv s hp tab size stride(fun c k=>parts c k \/YZ ix c k)(fun _ p=>records p).
Proof.
intros Ceiling Index.
assert(Widen:forall ks ns ord pos cap,YdI s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n hp ->2<=cap ->Yj s tab 80=Word(n2w cap) ->YvO parts tab stride ks ns ord cap ->YvO(fun c k=>parts c k \/YZ ix c k)tab stride ks ns ord cap).
{ intros ks ns ord pos cap Layout End Min Installed Apart q n[Q|Part];[exact(Apart q n Q)|].
assert(Flip:forall p m,YtA tab ks ns ord cap stride p m ->YV q n p m).
{ intros p m Piece;destruct(Ceiling p m(ex_intro _ ks(ex_intro _ ns(ex_intro _ ord(ex_intro _ pos(ex_intro _ cap(conj Layout(conj End(conj Min(conj Installed(conj Apart Piece))))))))))q n Part);[now right|now left]. }
unfold YnJ;repeat split;apply Flip;unfold YtA;auto 8. }
destruct Index as[(ks&ns&ord&half&Layout&Head&Root&Min&Ak&An&Ao&End&Apart)|(Pop&Rows)].
- left;exists ks,ns,ord,half;split;[exact Layout|split;[exact Head|split;[exact Root|split;[exact Min|]]]].
split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]].
exact(Widen _ _ _ _ _ Layout End ltac:(lia)(proj2(Head 80(n2w(2*half))ltac:(auto)))Apart).
- right;destruct Pop as(ks&ns&ord&half&pos&next&Apart&Ready&Nx&Twice&Min&Ak&An&Ao&End).
split.
+exists ks,ns,ord,half,pos,next;split;[|exact(conj Ready(conj Nx(conj Twice(conj Min(conj Ak(conj An(conj Ao End)))))))].
exact(Widen _ _ _ _ _(proj1(proj1 Ready))End ltac:(lia)(proj2(proj2(proj1 Ready)80(n2w(2*half))ltac:(auto)))Apart).
+destruct Rows as(nodes&next0&N0&N1&Values);exists nodes,next0;split;[exact N0|split;[exact N1|]].
intros i v R Tag V future Same;apply(Values i v R Tag V future);intros p n x Q Cell;apply(Same p n x(or_introl Q)Cell).
Qed.
Lemma YirC {F}(s:state 64 F)hp tab parts records zones ix:YcM s hp tab parts records zones ->YaB s hp ix ->
(forall p n,YTz s hp tab 20 24 parts p n ->Yir7 ix p n) ->YcM s hp tab(fun c k=>parts c k \/YZ ix c k)records zones.
Proof.
intros(H&Name&Base&Bounds&Index&Lists) (Lo&_&Wide&Live)Reads.
split;[exact H|split;[exact Name|split;[exact Base|split]]].
- intros q n[Q|Part];[exact(Bounds q n Q)|].
exact(Yhi s hp _ _ _ _ Live Lo Wide q n Part).
- split;[exact(YirB s hp tab 20 24 parts records ix Reads Index)|].
refine(YeAr s s hp hp parts _ records zones Lists(N.le_refl _)_(fun q n Q=>or_introl Q)_).
+intros q n Q;exact(proj2(proj2(Bounds q n Q))).
+intros q n x Q Cell;reflexivity.
Qed.
End Qchc.
Module Qchd.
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
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU Qd6 QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad.
Open Scope N_scope.
Import Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR Qn0 QkS Qj7 QC7 QQr Qhz Qzn QeJ QtL QRu Qd6 Ql7 QbF QHb QiG.
Import QjH QchN QwC QzZ QchO Qq7 Qd8 Qez Qep QE4 Qoh Qdh QbP.
Import QchY Qchc QwL.
Lemma YirD {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(extra:word 64 ->Prop)more(others:word 64->Prop)top ix:YdP s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun hp _ _ _=>extra hp) ->Yo s top ->Ynv s top dir 20 24 more(fun _ ad=>others ad) ->Yhb0 s others(Yir7 ix) ->
(forall ad,others ad ->Yir7 ix ad 40) ->
(forall ps c k,YTz s top dir 20 24 ps c k ->Yir7 ix c k) ->YaB s top ix ->YdP s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun hp parts records zones=>extra hp/\YrD s hp parts records zones ix).
Proof.
intros(T&hp&parts&records&zones&old&fresh&index&H&Dir&Rows&Tx&Group&Ready&Sep&Name&Bytes&Low&Live&Apart&Away&Safe&Floor&Bound&Scan& ((Prot&Warm) &E) &IX)Hp Alt Reads Ad Pieces At.
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
set(area:=Yir7 ix);set(extended:=fun p k=>parts p k \/YZ ix p k).
set(rs:=fun ad=>records ad/\others ad);set(zs:=Yiqq zones area).
assert(P:forall b k,Ycx parts records zones b k ->Ycx extended rs zs b k).
{ intros b k(Cov&Rec&Z);split;[|split].
- destruct Cov as(p&n0&Q&Low0&High);exists p,n0;exact(conj(or_introl Q)(conj Low0 High)).
- intros ad[A _];exact(Rec ad A).
- intros ad j p len[A _] [(q&m&Q&L&U)_].
specialize(Z ad j q m A Q);unfold YV in*;lia. }
assert(Table:forall r,Yud parts records zones r ->Yud extended rs zs r).
{ intros r R b k K;exact(P b k(R b k K)). }
split;[exact T|exists top,extended,rs,zs,old,fresh,index].
split;[exact Hp|split].
- refine(YirC s top dir parts rs zs ix _ At(Pieces parts));apply Yiqr.
+exact(Yiqu s top dir parts records zones more others Dir Alt).
+intros ad[_ A];exact(Reads ad A).
- do 4(split;[assumption|]);split;[intros r R;exact(Table r(Sep r R))|].
do 6(split;[assumption|]);split;[exact(Table index Safe)|split].
+destruct Floor as(L&A&Z);split;[exact L|split].
*intros ad[R _];exact(A ad R).
*intros ad j b k[R _] [(q&m&Q&B&U)_];specialize(Z ad j q m R Q);lia.
+split;[exact Bound|split].
*destruct Scan as(B&X&C&Y&K);exact(conj(P _ _ B)(conj(P _ _ X)(conj(P _ _ C)(conj(P _ _ Y)(P _ _ K))))).
*split;[|exact IX];split.
2:{ refine(conj E(conj At _)).
intros c len Seg;split;[exists c,len;split;[now right|lia]|split].
- intros ad[_ A];exact(Ad ad A c len Seg).
- intros ad j p k _[_(q&m&Q&L&U)].
specialize(Q c len Seg);unfold YV in*;lia. }
split;[exact(P _ _ Prot)|].
destruct Warm as(W&warm&Rep&All);split;[exact(P _ _ W)|exists warm;split;[exact Rep|]].
intros r R;destruct(All r R)as(A&B);exact(conj A(Table r B)).
Qed.
End Qchd.
Module Qche.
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
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU Qd6 QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad.
Open Scope N_scope.
Import Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR Qn0 QkS Qj7 QC7 QQr Qhz Qzn QeJ QtL QRu Qd6 Ql7 QbF QHb QiG.
Import QjH QchN QwC QzZ QchO Qq7 Qd8 Qez Qep QE4 Qoh Qdh QbP.
Import QchP QchQ Qls Qmm Q5U QzW QchD QXQ.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QchY Qchd Qj7 QwL QdW.
Theorem YirE(x tailfin before b:S)dir ix tx packet stop bs pl rows n bo arr log buf msg fence first
cell floor owns(extra:word 64->Prop):YdK x dir(YcS(Yir7 ix)tx) ->YJL x tailfin tx ->Yl9 tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->Yl b=Yl before ->w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->
(forall h,Yo b h ->YaB b h ix) ->let bytes:=w2n stop-w2n packet in
YdP b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun hp _ _ _=>extra hp) ->YdP b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun hp parts records zones=>extra hp/\YrD b hp parts records zones ix).
Proof.
intros Area Past Pub Frame Low Fit Ready bytes Scan.
pose proof Scan as(_&hp&parts&records&zones&old&fresh&index&H& (_&_&_&_&I&_) &_).
destruct(Yiqw x tailfin before b dir(Yir7 ix)tx packet stop bs pl rows n bo arr log buf msg fence first
hp parts records Area Past Pub Frame Low Fit I)as(others&Alt&Ad&Lists).
refine(YirD b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra
parts _ hp ix Scan H Alt Lists Ad _(Ready hp H)).
intros more c k Piece.
destruct Area as(top&ps&rs&zs&D&Read&_).
destruct Pub as(_&_&_&Write&_).
assert(Keep:forall p n,Yen x top dir ps rs zs p n ->forall a,YB p n a ->memory b a=memory x a).
{ intros p width P a W;destruct(Ynk x top dir ps rs zs D p width P)as(L&N&_).
pose proof(proj1(Read p width P))as U.
rewrite(f_equal(fun z=>memory z a)Frame:memory b a=memory before a).
rewrite Write;[exact(Past p width a L N U W)|].
intros i Off ->;unfold YB in W;rewrite Yq in W by(pose proof(w2n_lt stop);lia);lia. }
exact(proj2(Read c k(YvX x b top hp dir ps more rs zs D Keep c k(or_introl Piece)))).
Qed.
End Qche.
Module Qchf.
Import Q6v Q2t Qcge QMH QfO QAM QDu Q8p Qsj Qaz QbA QMV QO2 Qdo QZ QX2 Q9y QBa Q9x QSh QDd Qa3 QAx QgV Qu6 QIk QaR.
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
Import QaA QcI Qpp Qxf QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QgT QfG Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qaq Qas QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QfJ QsS Qck QbN QEI Qae Qea QdX QE4 Q9z Q5l QUt QU8 Q3E Qij Qag Qaf Qaa Qaj QQ Qa9 QY Qvv Qkm QaQ Qbd Q9G QCJ QeT.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcgf QchB QchC QchE QchD Qdh QwL QjH Qyc QzK Qvx Qq7.
Import QK0 QchF.
Import Qr7 Qag QeE QA6 Q6c Qbf Qac.
Import Q99 Q3i QSb Q2G Qsj Qaz.
Import QchM QchR Qls Qmm Q5U QzW Qoh.
Import QchS QchV QchA.
Import QchW QchX QchY QchZ QcN Qb9 Qcj.
Import Qcha Qche Qca0 QzL QHB QWZ QfO QiG Qb7e QeJ QEd.
Definition YirF(b:S)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first hp0 oldX:=let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
Yby b msg/\
Ybs b bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\
exists X,Ydn b bs tx buf arr msg owns X/\
forall top,Yo b top ->YYC oldX X hp0 top packet.
Theorem YirG(sys x tailfin before b:S)p bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first hp0 oldX:code sys=Yh ->reached body sys p before ->Yl b=Yl before ->Ywy sys sys before bs tx arr ->Yiqk sys bs tx arr oldX ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->YJL x tailfin tx ->Yl9 tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->Yo5 before dir tx ->
(forall area,Yih sys(YcS area) ->YdK x dir area) ->
(forall ix,FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yx ix)) ->YaB sys tx ix ->Yaw(fun c len=>c=buf/\len=64)ix/\
Yih sys(YcS(YcS(Yir7 ix)tx))) ->YirF b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX ->Yir9 b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX.
Proof.
intros Code Site Frame Through(ix&Name&Size&Ready&Clear&Floor&Covered)Room Fit Past Pub Limits Steps Seed(Warm& (Tables&Packet) &X&Work&Reserve).
set(owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
set(bytes:=w2n stop-w2n packet).
pose proof Tables as(top&_&_&_&Ptr&_&_&_&Tx&Fm&After&Bound&_).
destruct(Yieq before b dir tx Frame Limits)as(Reads&h&ps&rs&zs&D&End).
pose proof(YhbT b bs pl rows n bo arr tx log buf cell dir floor packet bytes(w2n tx) (w2n fence)Packet Reads ltac:(lia))as Together.
assert(Gap:YQY b dir fence(dimword 64)).
{ exists h,ps,rs,zs;split;[exact D|].
intros ad j q len R Z;specialize(End ad j q len R Z);pose proof(w2n_lt q);unfold YV in*;lia. }
destruct(Yf0r b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
Tables(or_intror(conj eq_refl eq_refl))ltac:(lia)
(Yibi b bs pl rows n bo arr tx log buf cell dir floor fence packet bytes Together Gap)
(proj1 Warm)(proj2 Warm))as(Rt&hp&parts&records&zones&old&fresh&index&H&B&C&T&E&F1&G&I&J&K&L&M&N1&O&Q&U&V&Heat&IX).
assert(Key:FLOOKUP(globals b)(Yag true)=Some(ValWord(Yx ix))).
{ change(FLOOKUP(globals(Yl b))(Yag true)=Some(ValWord(Yx ix))).
rewrite Frame;exact(eq_trans(proj1(YePR sys before p Code Site))Name). }
assert(Live:forall u,Yo b u ->YaB b u ix).
{ intros u Eq;unfold Yo in Eq;rewrite Ptr in Eq;injection Eq as<-.
pose proof Ready as(Base&Width&Wide&Contents).
refine(conj Base(conj Width(conj Wide(YfL sys b tx top _ _ _(table_lanes ix)_
Contents ltac:(lia)Width eq_refl(eq_trans(f_equal(fun z=>memaddrs z)Frame)(YbD _ _ _ _ Site))
(eq_trans(f_equal(fun z=>be z)Frame)(YGy _ _ _ _ Site))_)))).
intros c len a Part Cell;pose proof(proj1(Yde sys tx ix c len Ready Part)).
exact(eq_trans(f_equal(fun z=>memory z a)Frame)(Through ix Clear c len Part ltac:(lia)a Cell)). }
assert(Scan:YdP b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun u _ _ _=>YYC oldX X hp0 u packet)).
{ split;[exact Rt|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);exact(conj(conj Heat(Reserve hp H))IX). }
destruct(YirE x tailfin before b dir ix tx packet stop bs pl rows n bo arr log buf msg fence first cell floor owns(fun u=>YYC oldX X hp0 u packet) (Steps _(proj2(Seed ix Name Ready)))Past Pub Frame ltac:(lia)Fit Live Scan)as(_&u&parts' &records' &zones' &old' &fresh' &index' &H' &B' &C' &T' &E' &F1' &G' &I' &J' &K' &L' &M' &N1' &O' &Q' &U' &V' & (Heat' &Res&Cat) &IX').
exists X;refine(conj Warm(conj Work(conj Rt _))).
exists u,parts',records',zones',old',fresh',index'.
do 17(split;[assumption|]);split;[refine(conj Heat'(conj Res _))|exact IX'].
exists ix;auto.
Qed.
End Qchf.
Module Qchg.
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
Import QcI Qbd Qvv Qa9 Q3E Qvm QO2 Qdo QN Qas Qa3.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Import Qsj QgF Qaq Qkm Qaz.
Import QSb QK0 Q6D QaR QaI.
Lemma YirH(sys:S)bs tx arr P:w2n bs+80<=w2n arr+128 ->w2n(YE bs)<=w2n arr+128 ->YZa sys bs tx arr P ->forall p n a,P p n ->YB p n a ->exists q c k,target_clear sys bs tx arr q/\YZ q c k/\YB c k a.
Proof.
intros Floor Key(Bounds&Buffer& (w&prev&Cache&Gap) &Rows)p n a Piece W.
destruct(Yiqe P tx(fun b len J=>proj2(Bounds b len J))Buffer p n a Piece W)as(q&Cover&c&k&Seg&Cell).
assert(Limits:forall b len,YZ q b len ->w2n arr+128<=w2n b/\24<=len/\w2n b+len<=w2n tx).
{ intros b len Part;destruct(Cover b len Part)as(Size&d&m&D&L&R).
specialize(Bounds d m D);lia. }
exists q,c,k;refine(conj _(conj Seg Cell)).
split;[intros b len Part;specialize(Limits b len Part);lia|].
split.
- intros b len d m(-> & ->)Part;left;unfold Yc6;specialize(Limits d m Part);lia.
- split.
+exists w,prev;split;[exact Cache|].
intros b len d m B Part;destruct(Cover d m Part)as(_&e&l&E&L&R).
specialize(Gap b len e l B E);unfold YV in*;lia.
+intros u Step hp old O Ready r I b len d m B Part.
destruct(Cover d m Part)as(_&e&l&E&L&R).
specialize(Rows u Step hp old O Ready r I b len e l B E);unfold YV in*;lia.
Qed.
Theorem YirI(sys s:S)bs tx arr P msg fence first owns:w2n bs+80<=w2n arr+128 ->w2n(YE bs)<=w2n arr+128 ->YZa sys bs tx arr P ->Y7 s bs tx msg fence first(YBV sys bs tx arr owns) ->Y7 s bs tx msg fence first P.
Proof.
intros Low Key Clear(hp&old&fresh&warm&Ptr&A&Cap&Bl&Tx&Fm&After&Bound&B&T&O&F&W&Group&Nd&_).
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[|split;[exact Nd|intros p n Part;pose proof(proj1 Clear p n Part)as Span;lia]].
split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Ready&Sep);split;[exact Ready|].
intros p n c k Part Seg.
pose proof(proj1 Clear p n Part)as Span.
assert(Positive:0<k).
{ destruct Ready as(_&_&Stride&_).
destruct Seg as[(_& ->)|[(_& ->)|[(_& ->)|(_& ->)]]];nia. }
apply YiqY;[lia|exact Positive|].
intros a Cell.
destruct(YirH sys bs tx arr P Low Key Clear p n a Part Cell)as(q&d&m&Good&Piece&Inside).
specialize(Sep d m c k(or_intror(ex_intro _ q(conj Good Piece)))Seg).
unfold YB in Inside;unfold YV in*;lia.
Qed.
End Qchg.
Module Qchh.
Import Q6v Q2t Qcge QMH QfO QAM QDu Q8p Qsj Qaz QbA QMV QO2 Qdo QZ QX2 Q9y QBa Q9x QSh QDd Qa3 QAx QgV Qu6 QIk QaR.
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
Import QaA QcI Qpp Qxf QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QgT QfG Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qaq Qas QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QfJ QsS Qck QbN QEI Qae Qea QdX QE4 Q9z Q5l QUt QU8 Q3E Qij Qag Qaf Qaa Qaj QQ Qa9 QY Qvv Qkm QaQ Qbd Q9G QCJ QeT.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcgf QchB QchC QchE QchD Qdh QwL QjH Qyc QzK Qvx Qq7.
Import QK0 QchF.
Import Qr7 Qag QeE QA6 Q6c Qbf Qac.
Import Qchg QaI QaW Qb6 Qn0 QHb Qb9 Qcj Qbs QYk Qb7D.
 
Definition available(P:word 64->N->Prop) (packet hp:word 64) (b:word 64)n:=88<=w2n b/\24<=n/\w2n b+n<=w2n hp/\YV b n packet 96/\YBE P b n.
Theorem YirJ(s:S)bs tx msg fence first owns P(packet hp:word 64)bytes:Y7 s bs tx msg fence first owns ->Y7 s bs tx msg fence first P ->owns packet bytes ->96<=bytes ->Yo s hp ->
(forall r,List.In r[bs;tx;msg] ->forall n,(r=bs/\n=80) \/ (r=tx/\n=72) \/ (r=msg/\n=176) ->available P packet hp r n) ->Yjy s bs tx msg owns(available P packet hp) /\
(forall top r,Yo s top ->Ybd s top r ->Yj s tx 40=Word(Yx r) \/Yj s bs 72=Word(Yx r) ->forall c k,YZ r c k ->available P packet hp c k).
Proof.
intros R Q Packet Size Ptr Cells.
destruct(Yij s bs tx msg fence first owns P R Q)as(h&os&fs&ws&H&Al&Max&BsTx&TxF&FM&MF&FH&Bs&Ts&Bl&Tr&Wa&G&ND&Bounds).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as ->.
assert(Cover:forall r,List.In r((os++fs)++ws) ->forall c k,YZ r c k ->available P packet hp c k).
{ intros r I c k Part;destruct(proj1 G r I)as(Live&Apart).
destruct(YIN s hp r c k Live Part)as(A&W&E).
pose proof(proj1 Live)as Lo;change(2701131776<=w2n(Yx r))in Lo.
unfold available;split;[lia|split;[exact W|split;[exact E|split]]].
- specialize(Apart packet bytes c k(or_introl Packet)Part);unfold YV in*;lia.
- intros p n Z;destruct(Apart p n c k(or_intror Z)Part);[now right|now left]. }
split.
- intros top old fresh warm P0 L1 L2 L3 Gr a Cell.
assert(E1:old=os).
{ apply(Yhx s top hp bs _ _ _ L1 Bl);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;left;exact J. }
assert(E2:fresh=fs).
{ apply(Yhx s top hp tx _ _ _ L2 Tr);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;right;exact J. }
assert(E3:warm=ws).
{ apply(Yhx s top hp msg _ _ _ L3 Wa);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;right;exact J. }
subst old fresh warm.
destruct Cell as[C|[C|[C|(r&c&k&J&Seg&C)]]].
+exists bs,80;exact(conj(Cells bs ltac:(cbn;auto)80 ltac:(auto))C).
+exists tx,72;exact(conj(Cells tx ltac:(cbn;auto)72 ltac:(auto))C).
+exists msg,176;exact(conj(Cells msg ltac:(cbn;auto)176 ltac:(auto))C).
+exists c,k;exact(conj(Cover r J c k Seg)C).
- intros top r Ht Ready[Tx|Block].
+destruct(Yzr _ _ _ Tr(Build_record_table 40 52 56 8)ltac:(cbn;auto 8))as(q&I& (_&Slot) &_).
change(Yj s tx 40=Word(Yx q))in Slot;rewrite Tx in Slot;injection Slot as Eq.
assert(J:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;exact I).
rewrite(Ya8 s top hp r q Ready(proj1(proj1 G q J))Eq);exact(Cover q J).
+destruct(Yzr _ _ _ Bl YaF ltac:(apply in_or_app;right;now left))as(q&I& (_&Slot) &_).
change(Yj s bs 72=Word(Yx q))in Slot;rewrite Block in Slot;injection Slot as Eq.
assert(J:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;exact I).
rewrite(Ya8 s top hp r q Ready(proj1(proj1 G q J))Eq);exact(Cover q J).
Qed.
End Qchh.
Module Qchi.
Import Q6v Q2t Qcge QMH QfO QAM QDu Q8p Qsj Qaz QbA QMV QO2 Qdo QZ QX2 Q9y QBa Q9x QSh QDd Qa3 QAx QgV Qu6 QIk QaR.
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
Import QaA QcI Qpp Qxf QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QgT QfG Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qaq Qas QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QfJ QsS Qck QbN QEI Qae Qea QdX QE4 Q9z Q5l QUt QU8 Q3E Qij Qag Qaf Qaa Qaj QQ Qa9 QY Qvv Qkm QaQ Qbd Q9G QCJ QeT.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcgf QchB QchC QchE QchD Qdh QwL QjH Qyc QzK Qvx Qq7.
Import QK0 QchF.
Import Qr7 Qag QeE QA6 Q6c Qbf Qac.
Import Qchg QaI QaW Qb6 Qn0 QHb Qb9 Qcj Qbs QYk Qb7D.
Import Qchh.
Theorem YirK(s:S)bs tx msg fence first owns P(packet hp buf arr old:word 64)bytes:Y7 s bs tx msg fence first owns ->Y7 s bs tx msg fence first P ->owns packet bytes ->96<=bytes ->Yo s hp ->88<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+52<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n msg+176<=w2n packet ->88<=w2n buf ->w2n buf+64<=w2n tx ->YBE P buf 64 ->
(forall c len,P c len ->w2n arr+128<=w2n c/\24<=len/\w2n c+len<=w2n tx) ->
(forall top r,Yo s top ->YaB s top r ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx r)) ->forall b len,YZ r b len ->available P packet hp b len) ->Ydn s bs tx buf arr msg owns(available P packet hp) /\
forall top,Yo s top ->YYC(YBE P) (available P packet hp)old top packet.
Proof.
intros R Q Own Size Ptr Lo BsKey Key Arr Room Buf End Keep Band Named.
pose proof R as(h&_&_&_&H&_&_&Bt&Tf&Fm&_).
unfold Yo in H;rewrite Ptr in H;injection H as<-.
assert(Cap:w2n packet+bytes<=w2n hp).
{ destruct R as(y&os&fs&ws&Y&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yo in Y;rewrite Ptr in Y;injection Y as<-;exact(proj2(proj2(Bounds packet bytes Own))). }
assert(Prefix:forall(b:word 64)n,88<=w2n b ->24<=n ->w2n b+n<=w2n arr+128 ->available P packet hp b n).
{ intros b n L W E;unfold available,YV;repeat split;try lia;try(left;lia).
intros p k K;destruct(Band p k K)as(A&_);left;lia. }
assert(Suffix:forall(b:word 64)n,w2n tx<=w2n b ->24<=n ->w2n b+n<=w2n packet ->available P packet hp b n).
{ intros b n L W E;unfold available,YV;repeat split;try lia;try(left;lia).
intros p k K;destruct(Band p k K)as(_&_&A);right;lia. }
destruct(YirJ s bs tx msg fence first owns P packet hp bytes R Q Own Size Ptr
ltac:(intros b _ n[(-> & ->)|[(-> & ->)|(-> & ->)]];[apply Prefix|apply Suffix|apply Suffix];lia))as(Look&Tables).
split.
- unfold Ydn;split.
+split;[apply Prefix;lia|intros top r Ht Ready Hit;exact(Tables top r Ht Ready(or_introl Hit))].
+split;[unfold available,YV;repeat split;try lia;try(left;lia);exact Keep|].
split;[apply Prefix;change(w2n(n2w 88:word 64))with 88;lia|].
split;[|exact Look].
intros top r Ht Ready[Hit|Name].
*exact(Tables top r Ht(YaQ s top r Ready) (or_intror Hit)).
*exact(Named top r Ht Ready Name).
- intros top T;unfold Yo in T;rewrite Ptr in T;injection T as<-.
intros b n(L&W&E&Sep&Safe);refine(conj L(conj W(conj E(conj Sep _)))).
right;exists b,n;repeat split;try lia;exact Safe.
Qed.
End Qchi.
Module Qchj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaA Qar QbF QsD QiG Qd6 QmA QAM Qbp9 QFP Qac QzL Qca0 QaR Qas QsT QK9 Qae Qc4w QIk.
Open Scope N_scope.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qchg Q6D QSb QzW Qb6 QcN Qaz.
Lemma YirL(sys x tailfin before b:S)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop P:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
Ybs x bs pl rows n bo arr tx log buf cell dir floor msg fence first(YBV sys bs tx arr owns)packet(w2n stop-w2n packet) ->Yb8 x tailfin bs tx msg fence first ->Yl9 tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->Yl b=Yl before ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->w2n bs+80<=w2n arr+128 ->w2n(YE bs)<=w2n arr+128 ->YZa sys bs tx arr P ->Y7 b bs tx msg fence first owns/\
Y7 b bs tx msg fence first P.
Proof.
intros owns(R&_)Pass(Tables&Db&Bb&Keep&Keys)Frame Msg Len Low Key Clear.
pose proof Tables as(_&_&_&_&_&_&_&BL&TL&MF&_).
assert(Fit:w2n packet+96<=dimword 64)by(pose proof(w2n_lt stop);lia).
set(ext:=YBV sys bs tx arr owns).
pose proof(Yh4D tailfin before bs tx msg fence first ext packet(w2n stop-w2n packet)
(Pass ext R) (or_introl(or_intror(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)ltac:(lia)Msg Fit(Keys(strlit "heap_ptr")ltac:(cbn;tauto)) (Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Db Bb Keep)as Eb.
pose proof(YuU before b bs tx msg fence first ext Frame Eb)as Final.
split;[|exact(YirI sys b bs tx arr P msg fence first owns Low Key Clear Final)].
destruct Final as(h&old&fresh&warm&Ptr&A&Cap&B&T&F&M&End&Bs&Ts&Bl&Tr&W& (Group&Apart) &Nd&Bounds).
exists h,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact Apart]|split;[exact Nd|intros c k J;exact(Bounds c k(or_introl J))]].
intros r I;destruct(Group r I)as(Live&Sep);split;[exact Live|].
intros c k p len J;exact(Sep c k p len(or_introl J)).
Qed.
End Qchj.
Module Qchk.
Import Q6v Q2t Qcge QMH QfO QAM QDu Q8p Qsj Qaz QbA QMV QO2 Qdo QZ QX2 Q9y QBa Q9x QSh QDd Qa3 QAx QgV Qu6 QIk QaR.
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
Import QaA QcI Qpp Qxf QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QgT QfG Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qaq Qas QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QfJ QsS Qck QbN QEI Qae Qea QdX QE4 Q9z Q5l QUt QU8 Q3E Qij Qag Qaf Qaa Qaj QQ Qa9 QY Qvv Qkm QaQ Qbd Q9G QCJ QeT.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcgf QchB QchC QchE QchD Qdh QwL QjH Qyc QzK Qvx Qq7.
Import QK0 QchF.
Import Qr7 Qag QeE QA6 Q6c Qbf Qac.
Import Q99 Q3i Q2G Qaz.
Import QchM QchR Qls Qmm Q5U QzW Qoh.
Import QchS QchV QchA.
Import QchW QchX QchY QcN Qb9 Qcj.
Import Qcha Qche Qca0 QzL QHB QWZ QfO QiG Qb7e QEd.
Import Qchh Qchi Qchg Qchf Qchj Qce0 Qbp3 QchU Qc8R Qsj QSb Q8A QchZ Qa3 QeJ Qb6 QEI Q6D Q1x QwC.
End Qchk.
Module Qchl.
Import Q6v Q2t Qcge QMH QfO QAM QDu Q8p Qsj Qaz QbA QMV QO2 Qdo QZ QX2 Q9y QBa Q9x QSh QDd Qa3 QAx QgV Qu6 QIk QaR.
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
Import QaA QcI Qpp Qxf QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QgT QfG Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qaq Qas QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QfJ QsS Qck QbN QEI Qae Qea QdX QE4 Q9z Q5l QUt QU8 Q3E Qij Qag Qaf Qaa Qaj QQ Qa9 QY Qvv Qkm QaQ Qbd Q9G QCJ QeT.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcgf QchB QchC QchE QchD Qdh QwL QjH Qyc QzK Qvx Qq7.
Import QK0 QchF.
Import Qr7 Qag QeE QA6 Q6c Qbf Qac.
Import Q99 Q3i Q2G Qaz.
Import QchM QchR Qls Qmm QzW Qoh.
Import QchS QchV QchA.
Import QchW QchX QchY QcN Qb9 Qcj.
Import Qcha Qche Qca0 QzL QHB QWZ QfO QiG Qb7e QEd.
Import Qchh Qchi Qchg Qchf Qchj Qce0 Qbp3 QchU Qc8R Qsj QSb Q8A QchZ Qa3 QeJ Qb6 Q6D Q1x QwC.
Import Qpf Qib Qca QnM Qqw Qvv QgF QEI QO2 Q5E QX2 Q5U.
 
End Qchl.
Module Qchm.
Import QuI Quv Qus Qup QkO Q2G Q2t Qcgf QfO Qm0 Qcgg QDu Qcgh Q8A Qcam Qls Qmm QjH QAM Qea Qayz QaQ Qcgi Q5U Qa1 Q6D QaR Qiu QdB Qj3 QkN Qbx Qb6 Qsj Qkm Qas QcZ2 Qcgj QcbU QcbT QcbJ QcbK Qab QcTk Qdo QzW QY QAx QgV Qvm Qc8j Q29.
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
Import Qcj QNT Q6R Qcgk Q5j QaA QcI Qpp Qb2 QbP QeE Qar Qb5 QT QU Qdz Qca Qdp Qav QbF Qan QZ Qba QaF Qaj QaM Qex Qx2 QBL Qb7 QQ QbS QaK Qa6 Qcz Qcg QTm Qai Qcr Qeg Qaf QJ Qac Qqt QeT Qcgl Qcgm Q5E QMH QLL QGx QchA Qlz QCJ Qdt Qj3 QkG QkN QcN Qc0 Qcb Qb4 Qe9 Qct Qaa QN Qaq Qas QG Qa8 Qaz QaiD Qr7 QTK QfJ Qck QcH4 QbN Qae Qlg Qcu QtD.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Import QWP QchM QK0 QSb Q3i QuM Qqw Qfm QBH Qb6.
Import QchU Qcha Qchb Qc8j QcM.
Import Qchf QchV QchY QchS Qsj QzK QchA Qls Qmm QzL Qae.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YirM(sys x tailfin before b:S)p site bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first hp0 oldX ext:Yo sys tx ->code sys=Yh ->reached(Yi guestFn_process_unchecked_system_transaction)sys p before ->reached(Yi guestFn_process_unchecked_system_transaction)sys site x ->Yl b=Yl before ->Ywy sys sys before bs tx arr ->Yiqk sys bs tx arr oldX ->88<=w2n bs ->w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->Ybs x bs pl rows n bo arr tx log buf cell dir floor msg fence first ext packet(w2n stop-w2n packet) ->YJL x tailfin tx ->Yl9 tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->account_snapshot sys b bs tx ->Yb1 b tx ->
(forall area,Yih sys(YcS area) ->YdK x dir area) ->
(forall ix,FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yx ix)) ->YaB sys tx ix ->Yaw(fun c len=>c=buf/\len=64)ix/\
Yih sys(YcS(YcS(Yir7 ix)tx))) ->Yo5 before dir tx ->w2n msg+176<=w2n packet ->YirF b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX ->Yiqz sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX.
Proof.
intros HP C At Visit Frame Through Saved Small Low Fit Reg Past Publish Snap Fields Reads Index Limits Room Rest.
exact(YirA sys x tailfin before b p site bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX ext
HP C At Visit Frame Through Saved Small Low Fit Reg Past Publish Snap Fields Reads Index(YirG sys x tailfin before b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX
C At Frame Through Saved Room Fit Past Publish Limits Reads Index Rest)).
Qed.
Import Qchk Qchl QmA QiG QK0 Qchj QiL.
End Qchm.
Module Qchn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhH Qpp Qxf QoY QZ Qvv Qb8 Qac Qb9 Qn0 QN Qaq Qas Qkm QsS Qae Qcj QcF.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yh.
Import QcI QlS Qjp QeT QaI QaR.
 
Definition YirN(bs arr:word 64) (item:table_instance) :=forall b len,YZ item b len ->w2n b+len<=w2n bs \/w2n arr+128<=w2n b.
Lemma YirO(start s:state 64 HostMemory.HostMemory)bs arr tx msg fence first world item owns:Yba start world ->Ycf s world bs ->YaC s world item ->YirN bs arr item ->Y7 s bs tx msg fence first owns ->
(forall b len,YZ item b len ->w2n arr+128<=w2n b ->owns b len) ->YdW start s bs arr.
Proof.
intros Work Placed(h&Ptr&_&_&_&Cache)Gap(hp&old&fresh&warm&_&_&_&_&_&_&_&_&_&_&Bl&_&_&Group&_)Own.
exists h,world,item;refine(conj Ptr(conj Work(conj Cache(conj Placed _)))).
intros b len Seg;destruct(Gap b len Seg)as[Low|Late];[now left|right;split;[exact Late|]].
intros top xs Bind Ready r I c k Sg.
assert(Old:forall q,List.In q old ->List.In q((old++fresh)++warm)).
{ intros q J;apply in_or_app;left;apply in_or_app;now left. }
assert(E:xs=old).
{ refine(Yhx s top hp bs _ xs old Bind Bl _ _).
- intros q Iq;exact(YaQ s top q(Ready q Iq)).
- intros q Iq;exact(proj1(proj1 Group q(Old q Iq))). }
subst xs;exact(proj2(proj1 Group r(Old r I))b len c k(Own b len Seg Late)Sg).
Qed.
Import Qn7 Qag Qa2 QU QmJ ProtectedGlobal Qaut QQ QY Qd6 Qan.
Import pan_commonProps.
Lemma YirP key:
(key=strlit "ws" \/key=strlit "heap_ptr") ->call_global_check key(preserves_key key 5)YkN=true.
Proof. intros[-> | ->];vm_compute;reflexivity. Qed.
 
Theorem YirQ(start s t:state 64 HostMemory.HostMemory)bs arr tx msg fence first world item(owns:word 64->N->Prop)packet rv:mapped s ->Ya s(strlit "out")packet ->w2n bs<=w2n packet ->w2n packet+96<=dimword 64 ->Yba start world ->Ycf s world bs ->YaC s world item ->YirN bs arr item ->
(forall b len,YZ item b len ->w2n arr+128<=w2n b ->YV b len packet 96/\owns b len) ->Y7 t bs tx msg fence first owns ->evaluate(YkN,s)=(Some(panSem.Return rv),t) ->YdW start t bs arr.
Proof.
intros M Out Before End Work Place(hp&Ptr&A&Cap&Low&Cache)Gap Apart Tables Run.
assert(Keys:forall k,k=strlit "ws" \/k=strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;exact(YbI k _(Ybx k 5)YkN(YirP k K)s t _(proj1 M)Run). }
assert(Keep:forall a,w2n a+8<=w2n packet \/w2n packet+96<=w2n a ->memory t a=memory s a).
{ intros a Bound;refine(YeFn s t packet a rv(proj1 M)Out _ Run).
intros i I E;subst a;rewrite Yq in*by lia;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
pose proof Cache as(_& (_&Slot) &_&Room&Ready).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Limit&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
refine(YirO start t bs arr tx msg fence first world item owns Work _ _ Gap Tables(fun b len Seg Late=>proj2(Apart b len Seg Late))).
- exists lo,hi;split;[exact Min|].
apply(Yrr s t world bs lo hi(Yx item)Forest Eq Room).
intros a L R;apply Keep;left;lia.
- exists hp;split;[unfold Yo;rewrite Keys by auto;exact Ptr|].
refine(conj A(conj Cap(conj Low(Yiz s t hp hp world item Cache(N.le_refl _) (Keys _(or_introl eq_refl))Domain Byte _)))).
intros b len a Reg Cell;apply Keep;unfold YB in Cell.
destruct Reg as[(-> & ->)|Seg];[left;lia|].
destruct(Gap b len Seg)as[Earlier|Late];[left;lia|].
pose proof(proj1(Apart b len Seg Late))as Sep;unfold YV in Sep;lia.
Qed.
End Qchn.
Module Qcho.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhH Qpp Qxf QoY QZ Qvv Qb8 Qac Qb9 Qn0 QN Qaq Qas Qkm QsS Qae Qcj QcF.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yh.
Import QcI QlS Qjp QeT QaI QaR.
Import Qn7 Qag Qa2 QU QmJ ProtectedGlobal Qaut QQ QY Qd6 Qan.
Import pan_commonProps.
Import Qchn QFP Qauw.
Import list.
Theorem YirR(start s t:state 64 HostMemory.HostMemory)bs arr tx msg fence first world item(owns:word 64->N->Prop)packet bytes rv:mapped s ->Ya s(strlit "out")packet ->w2n msg+176<=w2n packet ->owns packet bytes ->96<=bytes ->Yba start world ->Ycf s world bs ->YaC s world item ->YirN bs arr item ->
(forall b len,YZ item b len ->w2n arr+128<=w2n b ->YV b len packet 96/\owns b len) ->Y7 s bs tx msg fence first owns ->evaluate(YkN,s)=(Some(panSem.Return rv),t) ->YdW start t bs arr.
Proof.
intros M Out Room Owned End Work Place Live Gap Apart Tables Run.
pose proof Tables as(hp&os&fs&ws&Ptr&Align&High&BsEnd&TxEnd&Fence&_&_&_&_&_&_&_&_&_&Bounds).
assert(Keys:forall k,List.In k Yrf ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof result_catalog_keys as Check;rewrite forallb_forall in Check.
exact(YbI k _(Ybx k 5)YkN(Check k K)s t _(proj1 M)Run). }
assert(Top:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
pose proof(proj2(proj2(Bounds packet bytes Owned)))as Region.
pose proof(w2n_lt hp)as Limit.
refine(YirQ start s t bs arr tx msg fence first world item owns packet rv
M Out ltac:(lia)ltac:(lia)Work Place Live Gap Apart _ Run).
refine(YeFc s t bs tx msg fence first hp hp owns packet bytes Tables Ptr Top Align(conj(N.le_refl _)High)Room Owned _ _ Domain Byte _).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a Bound Off;refine(YeFn s t packet a rv(proj1 M)Out _ Run).
intros i I E;subst a;rewrite Yq in*by lia;lia.
Qed.
End Qcho.
Module Q3b.
Import Qax.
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
Import Qud QcI Qn7 QY QT Qag QU Qca Qan QuR Qmr Qq2 QQ Qai Qaf Qc2 QJ QvP QeT QN Qas QG QdQ QjR Qae Qay.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QtJ QNy Qml QpE.
Import Qlo Qa9 QaH Qas Qa3 Qaq QY QaP QaN Qbp QjF QaV Qck Qaa QJ Qac Qa4 QbN Qkj QQ Qab Qam Qad Qdq QaB Qw1.
Import QTl QvE.
Import QW4 Qi9 QeD Qag ProtectedGlobal Qbt QwI QiB Qem Qaw.
Import extra.
Import Qkj QGG Q2s Qah QQ Qao Qbe QcD QG QL6 QA0 Qbu Qbn QagL.
Import QdN.
Lemma YirS(start s t:state 64 HostMemory.HostMemory)bs arr:
(forall a,memory t a=memory s a) ->
(forall k,List.In k[strlit "heap_ptr";strlit "ws"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->YdW start s bs arr ->YdW start t bs arr.
Proof.
intros Mem Keys Dom Byte(hp&world&item&H&Work&Cache&Place&Gap).
exists hp,world,item;refine(conj _(conj Work(conj _(conj _ _)))).
- unfold Yo;rewrite Keys by(now left);exact H.
- eapply Yiz;[exact Cache|lia|apply Keys;now right;left|exact Dom|exact Byte|intros;apply Mem].
- destruct Place as(lo&hi&L&Forest).
pose proof Cache as(_& (_&Slot) &_&Room&_).
exists lo,hi;split;[exact L|].
eapply Yrr;[exact Forest|exact Slot|exact Room|intros;apply Mem].
- intros b len Seg;destruct(Gap b len Seg)as[Early|[Late R]];[now left|right].
split;[exact Late|];eapply YeyA;[exact Dom|exact Byte|exact Mem|exact R].
Qed.
End Q3b.
Module Qchp.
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
Import QaB QT Qaai QagQ QaP QQ Qab Qaf QJ Qac Qfc Qbm QN Qae Qam Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation credit_body:=(Yi guestFn_create_ether).
Local Abbreviation lookup_body:=(Yi guestFn_get_account).
Local Abbreviation commit_body:=(Yi guestFn_modify_state_commit).
Import HostMemory.
Import QagR Q3b QeT QtJ QagP Qon QdQ Qcq Qca QN.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YirT(start x y:S)bs arr:Yl y=Yl x ->YdW start x bs arr ->YdW start y bs arr.
Proof.
intros E;apply(YirS start x y bs arr).
- intros a;exact(f_equal(fun s=>memory s a)E).
- intros k _;exact(f_equal(fun s=>FLOOKUP(globals s)k)E).
- exact(f_equal(@memaddrs 64 _)E).
- exact(f_equal(@be 64 _)E).
Qed.
Section Update.
Context(root:prog 64)(initial start:S)(bs arr:word 64).
Local Abbreviation Live:=(fun x:S=>YdW start x bs arr).
 
Definition YirU(x:S):=exists hp,Yo x hp/\w2n hp<=w2n Yz/\
forall y top,Yo y top ->w2n hp<=w2n top ->memaddrs y=memaddrs x ->be y=be x ->FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") ->
(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->Live y.
End Update.
End Qchp.
Module QuN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhH Qpp Qxf QoY QZ Qvv Qb8 Qac Qb9 Qn0 QN Qaq Qas Qkm QsS Qae Qcj QcF.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yh.
Import QcI QlS Qjp QeT QaI QaR.
Import Qn7 Qag Qa2 QU QmJ ProtectedGlobal Qaut QQ QY Qd6 Qan.
Import pan_commonProps.
Import Qchn QFP Qauw.
Import list.
Import Qcho Qchp Qbh QJ Qac Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition process_cache_exit(start s:S)bs arr tx msg fence first packet:=exists world item(owns:word 64->N->Prop)bytes,owns fence(w2n first-w2n fence) /\
(forall b len,YZ item b len ->YV msg 176 b len) /\
owns packet bytes/\96<=bytes/\
Yba start world/\Ycf s world bs/\
YaC s world item/\YirN bs arr item/\
(forall b len,YZ item b len ->w2n arr+128<=w2n b ->YV b len packet 96/\owns b len) /\
Y7 s bs tx msg fence first owns.
Lemma process_exit_frame(start x y:S)bs arr tx msg fence first packet:Yl y=Yl x ->process_cache_exit start x bs arr tx msg fence first packet ->process_cache_exit start y bs arr tx msg fence first packet.
Proof.
intros Frame(world&item&owns&bytes&Region&MsgGap&Own&End&Work&Place&Live&Gap&Apart&Tables).
exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
refine(conj Own(conj End(conj Work(conj _(conj _(conj Gap(conj Apart _))))))).
- change(Ycf(Yl y)world bs);rewrite Frame;exact Place.
- exact(Yqc x y world item Live(f_equal(fun s=>(memory s,globals s))Frame)
(f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame)).
- destruct Tables as(h&os&fs&ws&Ptr&A&Max&Bs&TxBound&Fence&Msg&Top&BG&TG&O&R&W&Group0&Unique&Bounds).
assert(G:Yc1 y h owns((os++fs)++ws)).
{ refine(YkI x y h h _ _ Group0(N.le_refl _)
(f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame)_).
intros;exact(f_equal(fun z=>memory z _)Frame). }
exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:match goal with|- ?Z=>let app:=eval pattern y in Z in lazymatch app with ?P _=>change(P(Yl y));rewrite Frame;assumption end end.
Qed.
Theorem process_exit_to_wrapper(start mid post last ret:S)bs arr tx msg fence first packet:mapped post ->Yl post=Yl mid ->Ya post(strlit "out")packet ->evaluate(YkN,post)=(Some(panSem.Return(ValWord packet)),last) ->Yl ret=Yl last ->w2n msg+176<=w2n packet ->process_cache_exit start mid bs arr tx msg fence first packet ->YdW start ret bs arr.
Proof.
intros M Frame Out Run Final Room Exit.
destruct(process_exit_frame start mid post bs arr tx msg fence first packet Frame Exit)as(world&item&owns&bytes&Region&MsgGap&Own&End&Work&Place&Live&Gap&Apart&Tables).
apply(YirT start last ret bs arr Final).
exact(YirR start post last bs arr tx msg fence first world item owns packet bytes _
M Out Room Own End Work Place Live Gap Apart Tables Run).
Qed.
End QuN.
Module QMG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhH Qpp Qxf QoY QZ Qvv Qb8 Qac Qb9 Qn0 QN Qaq Qas Qkm QsS Qae Qcj QcF.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yh.
Import QcI QlS Qjp QeT QaI QaR.
Import Qn7 Qag Qa2 QU QmJ ProtectedGlobal Qaut QQ QY Qd6 Qan.
Import pan_commonProps.
Import Qchn QFP Qauw.
Import list.
Import Qcho Qchp Qbh QJ Qac Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QuN Qod Q7s QZ6 QaA Qar Qc0 QbF Qbo Qfm QaD.
Lemma allocation_active(s:S)bs tx msg fence first(small owns:word 64->N->Prop):YaT s bs tx msg fence first owns ->
(forall b len,small b len ->owns b len) ->YaT s bs tx msg fence first small.
Proof.
intros(h&old&fresh&warm&H&A&Cap&BT&TF&FM&MF&FH&B&T&Bl&Tr&Wr&G&ND&Bounds)Cover.
exists h,old,fresh,warm;do 13(split;[assumption|]).
split;[|split;[exact ND|intros b len R;exact(Bounds b len(Cover b len R))]].
split;[|exact(proj2 G)].
intros r I;destruct(proj1 G r I)as(R&Sep);split;[exact R|].
intros b len c k Own;exact(Sep b len c k(Cover b len Own)).
Qed.
 
Theorem packet_cache_seed(start s en:S)bs pl rows n bo arr tx log buf msg fence first packet stop owns:Ync s bs pl rows n bo arr tx log buf msg fence first ->YdW start s bs arr ->YaT s bs tx msg fence first owns ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->table_heap_frame s en packet stop ->w2n packet+96<=w2n stop ->FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->process_cache_exit start en bs arr tx msg fence first packet/\
Ync en bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros(world&item&Gaps&Place&Live&Journal&Group)
(h&w&q&Hw&Work&W&_&Gap)Tables Cover Heap Span Key.
destruct Live as(hp&H&A&Cap&Low&Ready).
pose proof Ready as(Name& (_&Slot) &_&_&R).
destruct W as(Name0& (_&Slot0) &_&_&R0).
rewrite Name in Name0;injection Name0 as<-.
rewrite Slot in Slot0;injection Slot0 as Addr.
assert(E:item=q)by exact(Ya8 s hp h item q(YaQ _ _ _ R)(YaQ _ _ _ R0)Addr).
subst q.
pose proof(YiNP s bs pl rows n bo arr tx log _ msg fence first _(allocation_active s bs tx msg fence first _ owns Tables Cover)Group)as Protected.
pose proof Heap as[Before After Align Bounds Bs Ts D B Keep].
unfold Yo in Before,H;rewrite Before in H;injection H as<-.
pose proof Tables as(top&_&_&_&Ptr&_&_&BT&TF&FM&MF&FH&_).
unfold Yo in Ptr;rewrite Before in Ptr;injection Ptr as<-.
destruct(placed_cache_frame s en packet stop packet bs world item Heap(N.le_refl _)Key Ready Place ltac:(lia))as(_&NewPlace).
assert(NewLive:YaC en world item).
{ exists stop;refine(conj After(conj Align(conj(proj2 Bounds)(conj Low _)))).
refine(Yiz s en packet stop world item Ready(proj1 Bounds)Key D B _).
intros b len a Reg Cell;apply Keep;pose proof(Yk3 s packet world item Low Ready b len Reg);unfold YB in Cell;lia. }
set(base:=Ymu world item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
pose proof(Yd01 s en bs tx msg fence first packet stop base Protected Before After Align
ltac:(lia)Bs Ts D B Keep)as More.
split.
- exists world,item,(Yah base packet stop),(w2n stop-w2n packet).
split;[exact(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))|].
split;[intros b len Seg;exact(proj2(proj2(Gaps b len Seg)))|].
refine(conj(or_intror(conj eq_refl eq_refl))(conj _(conj Work(conj NewPlace(conj NewLive(conj _(conj _(YAE en bs tx msg fence first _ More)))))))).
+lia.
+intros b len Seg;destruct(Gap b len Seg)as[L|[L _]];auto.
+intros b len Seg Late;split;[|exact(or_introl(or_intror(or_intror Seg)))].
left;exact(proj2(proj2(Yk3 s packet world item Low Ready b len(or_intror Seg)))).
- exists world,item;refine(conj Gaps(conj NewPlace(conj NewLive(conj Journal _)))).
apply YAE.
exact(allocation_active en bs tx msg fence first base _ More(fun b len Own=>or_introl Own)).
Qed.
Import QSw.
Lemma creation_cache_frame(x y:S)bs pl rows n bo arr tx log buf msg fence first:Yl y=Yl x ->Ync x bs pl rows n bo arr tx log buf msg fence first ->Ync y bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Frame(world&item&Gaps&Place&Live&Journal&Group).
exists world,item;refine(conj Gaps(conj _(conj _(conj Journal(Yhg x y bs tx msg fence first _ Frame Group))))).
- change(Ycf(Yl y)world bs);rewrite Frame;exact Place.
- exact(Yqc x y world item Live(f_equal(fun s=>(memory s,globals s))Frame)
(f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame)).
Qed.
Lemma allocation_heap_frame(s x y:S)packet stop:table_heap_frame s x packet stop ->Yl y=Yl x ->table_heap_frame s y packet stop.
Proof.
intros H E;destruct H;constructor;try assumption.
all:match goal with|- ?Z=>let app:=eval pattern y in Z in lazymatch app with ?P _=>change(P(Yl y));rewrite E;assumption end end.
Qed.
End QMG.
Module Qchq.
Import QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaA Qar QY QU Qdz QbF Qjn QRx Qaj QQ QdJ QM4 Qmi QSS Qbr Qw1 QP9 QSx QQs Qab Qai QJ QQP QHh QYd QR0 QIz QgF Qic Qc0 Qa4 QN QG Qaz Qae QiB QFE Qtn.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QXp QiI Qag Qa7 Qgo QeH QGe QaR.
Import alignment.
Import HostMemory.
Import QXF QeT Qzw QAV Qod QTf Qan.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QG Qaf Qaa Qac QU Qbr QeD Qw1 Qb38 QiI Qb3A QaA QaR Qc0 QbF QdJ QiV Qar Qr7 QtD QiG Qys QfJ Qcq Qbs Qf0 Qcm QaP Qbo Qae QJ Qaz QaD QY Qlo QiB Qsh QaK Qca QgF QZ Qbv QaV Qaj Qa4 QQ Qab Qam Qad Qdq Qb3B QiL Qaq QbP.
Open Scope N_scope.
Import Qce5 QuN Qchp Qaus QcTD QC0 QxN QMG.
Section Children.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws:word 64).
Definition process_cache_child(entry:S)msg tx log buf dir floor fence first(regions:word 64->N->Prop):=forall en mid frame packet stop,let owns:=Yah regions packet stop in
let registered:=fun s=>Y7 s bs tx msg fence first owns/\
Ymf s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in(FLOOKUP(globals en)(strlit "journal_n")=FLOOKUP(globals entry)(strlit "journal_n")) ->
(forall p z,reached Ycj en p z ->Ybt z log) ->wrapper_packet_origin start lower Ycj en msg packet ->reached QG.entry_call start Ycj en ->evaluate(Ycj,en)=(Some(panSem.Return(ValWord frame)),mid) ->lower<=clock mid ->Ya en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->table_heap_frame entry en packet stop ->(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)key=FLOOKUP(globals entry)key) ->registered en ->Ync en bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start en bs arr tx msg fence first packet ->process_cache_exit start mid bs arr tx msg fence first packet.
Definition creation_cache_child(entry:S)msg tx log buf dir floor fence first(regions:word 64->N->Prop):=forall route last packet stop,let owns:=Yah regions packet stop in
let registered:=fun s=>Y7 s bs tx msg fence first owns/\
Ymf s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in
wrapper_packet_origin start lower YdG route msg packet ->reached QG.entry_call start YdG route ->evaluate(YdG,route)=(Some(panSem.Return(ValWord packet)),last) ->lower<=clock last ->Ya route(strlit "msg")msg ->Yj route msg 24=Word(n2w 0) ->Ya route(strlit "out")packet ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->table_heap_frame entry route packet stop ->(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals route)key=FLOOKUP(globals entry)key) ->
(forall key,List.In key YqC ->FLOOKUP(globals route)key=FLOOKUP(globals entry)key) ->reached Ybf entry YdG route ->registered route ->Ync route bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start route bs arr tx msg fence first packet ->YdW start last bs arr.
Definition wrapper_cache_children site ls ret val:=Yilo start lower bo arr pl rows n bs ws site ls ret val(fun entry ptr msg tx log buf dir floor fence first owns watch=>Ync site bs pl rows n bo arr tx log buf msg fence first ->YdW start entry bs arr ->
(sourceBase<=w2n ptr ->process_cache_child entry msg tx log buf dir floor fence first owns) /\
(ptr=n2w 0 ->creation_cache_child entry msg tx log buf dir floor fence first owns)).
Theorem wrapper_children_cache site ls ret val:mapped start ->wrapper_cache_children site ls ret val ->Yilp start lower bo arr pl rows n bs ws site ls ret val.
Proof.
intros M Steps key msg ptr tx log buf dir floor fence first s owns Sender SendCell Al At Enter Run Cut Layout
Journal Tables Cold Storage Pos Seed Warm SenderRegion Empty Dest Safe Owned Cache.
destruct(Steps key msg ptr tx log buf dir floor fence first Sender SendCell Al At Enter Run Cut Layout
Journal Tables Cold Storage Pos Seed Warm SenderRegion Empty Dest Safe Owned Cache)as(Process&Create).
destruct Layout as(Named&Region&Cell&Low&_&_&_&_&Cat).
assert(Visit:reached QG.entry_call start Ybf s)by(eapply reached_child;[exact At|eapply bound_run;exact Enter]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
destruct(YAW s ret val(proj1 Ms)Run)as(packet& -> &Hp&_).
assert(Origin:forall p en,reached Ybf s p en ->wrapper_packet_origin start lower p en msg packet).
{ intros p en To;exists site,ls,ret;exact(conj At(conj Enter(conj Run(conj Cut(conj Named(conj Hp To)))))). }
destruct(YiO3 s ret msg ptr packet bs pl rows n bo arr tx log buf ws dir floor fence first owns Ms Named Region Cell Tables Cat Run)as(route&last&stop&To&End&Frame&Msg&Target&Out&Room&Span&Heap&Keys&Globals&Init).
pose proof(YaO _ _ _ _ To)as T;rewrite Run,End in T;cbn[snd]in T.
pose proof(Yn _ _ _ _ _ _ Visit To)as AtRoute.
destruct(packet_cache_seed start s route bs pl rows n bo arr tx log buf msg fence first packet stop owns(creation_cache_frame site s bs pl rows n bo arr tx log buf msg fence first eq_refl Owned)Cache Tables(fun b len Own=>or_introl(or_introl Own))Heap Span(Globals(strlit "ws")ltac:(unfold YqC;cbn;tauto)))as(Placed&ColdCache).
destruct Low as[->|Low].
- apply(YirT start last ret bs arr Frame).
exact(Create eq_refl route last packet stop(Origin _ _ To)AtRoute
End ltac:(lia)Msg Target Out Room Span Heap Keys Globals To Init ColdCache Placed).
- pose proof(path_mapped _ _ _ _ M AtRoute)as Mr.
destruct(YeFk route last packet msg(proj1 Mr)Out Msg(Yd0Z route last msg ptr _ Msg Target Low End)End)as(en&mid&frame&post&Inside&Body&EnFrame&Message&ResultAt&Post&Bind&Result).
pose proof(YaO _ _ _ _ Inside)as Time;rewrite End,Body in Time;cbn[snd]in Time.
refine(process_exit_to_wrapper start mid post last ret bs arr tx msg fence first packet(path_mapped _ _ _ _ Mr ResultAt)Post Bind Result Frame Room _).
assert(Names:forall p z,reached Ycj en p z ->Ybt z log).
{ intros p z R.
exact(YlU Ybf s _ z log(proj1 Ms)ltac:(split;vm_compute;reflexivity) (Yn _ _ _ _ _ _ To(Yn _ _ _ _ _ _ Inside R)) (proj1 Journal)). }
assert(Count:FLOOKUP(globals en)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n")).
{ change(FLOOKUP(globals(Yl en))(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n")).
rewrite EnFrame;exact(Globals _(or_introl eq_refl)). }
refine(Process Low en mid frame packet stop Count Names(Origin _ _(Yn _ _ _ _ _ _ To Inside))
(Yn _ _ _ _ _ _ AtRoute Inside)Body ltac:(lia)Message Room Span(allocation_heap_frame s route en packet stop Heap EnFrame)_(Ygb route en bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first _ EnFrame Init)
(creation_cache_frame route en bs pl rows n bo arr tx log buf msg fence first EnFrame ColdCache)
(process_exit_frame start route en bs arr tx msg fence first packet EnFrame Placed)).
intros field I;change(FLOOKUP(globals(Yl en))field=FLOOKUP(globals s)field);rewrite EnFrame;exact(Keys field I).
Qed.
End Children.
End Qchq.
Module Qchr.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import ListNotations.
Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QaA QY Qdz QtA Qawy QcQ QLX Qr8 QaD Qxm QtH QEX QaH Qa9 Qb4G QaI QaxY Qas QaQ Qbq QaW Qtn.
Open Scope N_scope.
Import QMn Qt6 QmF Qcp Qfh Qdi QdO QDL Qxq QaR Qb8j.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaA QZ4 QlS QcI QhH Qfo Qar QY Qdz QaD Qfm QMn QJq Qc0 QaR Qaq Qas Qaz Qtn.
Open Scope N_scope.
Import Qod.
Theorem YirV(s:S)bs pl rows count bo arr tx log builder msg fence first:Yao s bs pl rows count bo arr tx log builder msg fence first ->sourceBase<=w2n bs ->w2n log+YJ<=w2n tx ->Ybt s log ->(storage_before s tx fence/\forall tab,Yj s tx 32=Word tab ->Yj s tab 64=Word(n2w 1)) ->Yzm s tx log ->exists address,Ybw s bs pl rows count bo arr tx first log(n2w 0)address builder msg fence first(w2n tx) [].
Proof.
intros Active Base LogBound(Journal&Cap) ((address&_& (_&Addr) &EmptyRoot&Low&_) &Next)
(History&rn&Count&Limit&Targets).
destruct Active as(hp&old&fresh&warm&Ptr&Al&Lim&Bs&Tx&Fence&Msg&Bound&BsName&Ts&Bl&Tr&Wa&Group&ND&Bounds).
destruct(Ybn s tx _ _(Build_record_table 32 20 24 8)Tr ltac:(cbn[tx_rows List.In];tauto))as(xs&outer&ys&Eq&Slot&Width&Stride).
assert(I:List.In outer((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
change(Yan s tx 32(Yx outer))in Slot.
assert(address=Yx outer)by(rewrite(proj2 Slot)in Addr;now injection Addr);subst address.
pose proof(proj1(proj1 Group outer I))as Ready.
assert(Row:YaP s hp outer)by exact(conj Ready(or_introl EmptyRoot)).
assert(Address:w2n log+YJ<=w2n(Yx outer))by lia.
assert(Terminal:Yhc s(Yx outer)(n2w(Yau outer)*n2w 8)%w(Yf8[])).
{ pose proof Ready as(_&_&_&_&_&_&_&_&pos&next&live&slots&Lay&Head&_).
pose proof(Head 64 next(or_intror(or_introl eq_refl)))as NextSlot.
pose proof(Next _(proj2 Slot))as E;rewrite(proj2 NextSlot)in E;injection E as ->.
eexists;exists(n2w 1).
destruct Lay as(_&_&_&_&_&_&_&_&Nodes&_);refine(conj Nodes(conj NextSlot _)).
intros i v Bound0;change(0<w2n i<1)in Bound0;lia. }
assert(Dir:YmL s tx hp log(n2w 0)outer[]).
{ refine(conj Ts(conj Slot(conj _(conj Al(conj Ptr(conj Lim(conj Journal(conj Cap(conj _ Terminal)))))))));[lia|].
refine(conj Row(conj Address(conj _ _)));[intros r[]|intros r q[]]. }
assert(NotOuter:forall i,w2n i<w2n rn ->Yj s(Yg2 log i)0=Word(Yx outer) ->False).
{ intros i Lt EqI;destruct(Targets i Lt)as(tab&key&val&Cell&_&_&off&Member& (_&At)).
rewrite EqI in Cell;injection Cell as<-.
rewrite map_app in ND;apply NoDup_app_remove_r in ND;rewrite map_app in ND;apply NoDup_app_remove_l in ND.
exact(Yhxs s tx fresh _ _ off Tr ND(proj2 Slot)Member At eq_refl). }
exists(Yx outer),[];split;[|apply YetJ].
exists rn;refine(conj Count(conj Limit(conj _(conj _(conj _(conj History(conj _ _))))))).
- exists hp,outer,[];refine(conj(fun _=>iff_refl _)(conj _(conj eq_refl(conj Dir(conj _(conj _ _))))));
[lia|intros i Lt E;exfalso;exact(NotOuter i Lt E)|intros i Lt E;exfalso;exact(NotOuter i Lt E)|intros r[]].
- intros i Lt;destruct(Targets i Lt)as(tab&key&val&Cell&Key&Old&Allowed).
exists tab,key,val;exact(conj Cell(conj Key(conj Old(or_introl Allowed)))).
- exists hp,old,fresh,warm;exact(conj Ptr(conj Al(conj Lim(conj Bs(conj Tx(conj Fence(conj Msg(conj Bound(conj BsName(conj Ts(conj Bl(conj Tr(conj Wa(conj Group(conj ND Bounds))))))))))))))).
- intros h os fs ws L;split;[|intros r m Bad;contradiction].
destruct L as(_&_&_&_&_&_&_&_&_&_&_&_&_&Gr&_);exact Gr.
- intros p(q&Bad&_);contradiction.
Qed.
 
Lemma YirW(s:S)bs pl rows n bo arr tx log buf msg fence first:sourceBase<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n log+YJ<=w2n tx ->Ybt s log ->
(storage_before s tx fence/\forall tab,Yj s tx 32=Word tab ->Yj s tab 64=Word(n2w 1)) ->Yzm s tx log ->Ync s bs pl rows n bo arr tx log buf msg fence first ->YpJ s bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Base Key Bound Names Cold Journal(ws&item&Loc&Placed&Cache&Gap&Group).
assert(Runtime:Yao s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ refine(Yej s bs tx msg fence first _ _ Group _).
intros b len R;left;exact R. }
destruct(YirV s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Runtime Base Bound Names Cold Journal)as(address&Rows).
pose proof Cache as(top&_&_&_&_&_& (_&Tab) &_&Room&_).
assert(Apart:Yfal ws item bs).
{ pose proof Placed as(lo&hi&_&tab&bound&kinds&live&child&Slot&End&_).
unfold Yj in Tab;rewrite Slot in Tab;injection Tab as Eq;subst tab.
intros b len[(-> & ->)|Seg];unfold YV;[lia|].
destruct(Loc b len Seg)as([Low|High] &_);lia. }
 
exists ws,(YE bs),(fun _ _=>False);split.
- exact(Yej s bs tx msg fence first _ _ Group(fun b len Bad=>False_rect _ Bad)).
- exists item,address,[];refine(conj(conj Placed _)(conj Loc(conj Gap(conj _(conj Rows _))))).
+refine(YPq s ws item _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Apart _ Group).
intros b len R;specialize(Apart b len R);unfold YV in*;lia.
+intros b len Bad;contradiction.
+intros q Bad;contradiction.
Qed.
End Qchr.
Module Qchs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhH Qpp Qxf QoY QZ Qvv Qb8 Qac Qb9 Qn0 QN Qaq Qas Qkm QsS Qae Qcj QcF.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yh.
Import QcI QlS Qjp QeT QaI QaR.
Import Qn7 Qag Qa2 QU QmJ ProtectedGlobal Qaut QQ QY Qd6 Qan.
Import pan_commonProps.
Import Qchn QFP Qauw.
Import list.
Import Qcho Qchp Qbh QJ Qac Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QavS QadN QadO QadM QadP QBZ Qdj QaF Qai Qap Qa2 ProtectedGlobal Qag Qfw QU QaB QG QQ Qab QN QT Qaf QJ Qah Qac Qaa.
Open Scope N_scope.
Local Opaque evaluate.
Import QuN QavU QcGl Qar QT Qdz QSK QHa Qxq QaU QQ Qab QdT Qao QJ QcZF QcZC Qb8k QcN QN Qaq Qae Qam QadP Qcu.
Open Scope N_scope.
Import alignment.
Import Qb8j Qb4L Qb6 Qb4G QaS Qqz QRh Qchn.
Local Example restore_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")9)(Yi guestFn_state_restore)=true.
Proof. vm_compute;reflexivity. Qed.
 
Definition cache_journal_clear(s:S) (bs arr tx log:word 64) :=forall world item,YaC s world item ->Ycf s world bs ->forall b len,YZ item b len ->w2n arr+128<=w2n b ->w2n tx<w2n b+len ->YFx s tx log b len.
Theorem restore_process_cache(start s t:S)bs pl rows n bo arr tx log buf address msg fence first floor packet rv prior:mapped s ->Yax s ->YbO bs tx log bo arr floor ->Yrx s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior ->YRk(w2n tx)prior ->cache_journal_clear s bs arr tx log ->evaluate(Yi guestFn_state_restore,s)=(Some(panSem.Return rv),t) ->process_cache_exit start s bs arr tx msg fence first packet ->process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M Links Bounds Live Floor Clear Run(world&item&owns&bytes&Region&MsgGap&Owned&End&Work&Place&Cache&Gap&Apart&Tables).
pose proof(YbI(strlit "ws")_(Ybx(strlit "ws")9)_ restore_ws s t _(proj1 M)Run)as Ws.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(Y2h s t _ Run)as(last&W&_& ->).
destruct(YLa s last bs pl rows n bo arr tx log buf address msg fence first floor
M Links Bounds(YUh s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior Live)W)as(_&_& (_&_&_&Grow) &Reserve&Pass).
pose proof(Reserve owns Tables)as New.
pose proof New as(top&_&_&_&Ht&At&Ct&_).
pose proof Cache as(hp&Ptr&A&Cap&Low&Ready).
pose proof Tables as(h&_&_&_&H&_&_&BT&TF&FM&MF&FH&_).
pose proof(YlQ s h hp H Ptr)as Eq;subst h.
destruct(Grow(w2n hp)(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Cap))))as(h1&P1&Le&_).
pose proof(YlQ last h1 top P1 Ht)as E1;subst h1.
assert(Below:forall b len a,88<=w2n b ->24<=len ->w2n b+len<=w2n tx ->YB b len a ->memory last a=memory s a).
{ intros b len a L Size Before C.
refine(proj2(Pass b len(fun _=>False)L Size _(QcZC.journal_before_transaction s bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior b len Live Floor Links Before))a C).
intros ht Ph;rewrite(YlQ s ht hp Ph Ptr);lia. }
pose proof Ready as(_& (_&Slot) &_&Room&_).
pose proof Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Limit&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Low88:88<=w2n world)by(unfold sourceBase in Low;lia).
apply(process_exit_frame start last(empty_locals last)bs arr tx msg fence first packet eq_refl).
exists world,item,owns,bytes.
do 5(split;[assumption|]).
split.
- exists lo,hi;split;[exact Min|].
apply(Yrr s last world bs lo hi(Yx item)Forest Eq Room).
intros a L U;apply(Below world(w2n bs-w2n world));unfold YB;lia.
- split;[|exact(conj Gap(conj Apart New))].
exists top;refine(conj Ht(conj At(conj Ct(conj Low _)))).
refine(Yiz s last hp top world item Ready Le Ws Dom Byte _).
intros b len a Reg Cell.
destruct(Yk3 s hp world item Low Ready b len Reg)as(L&Size&Fit).
destruct(N.le_gt_cases(w2n b+len)(w2n tx))as[Early|Late].
+exact(Below b len a L Size Early Cell).
+destruct Reg as[(-> & ->)|Seg];[lia|].
destruct(Gap b len Seg)as[Bad|Up];[lia|].
pose proof(proj2(Apart b len Seg Up))as O.
pose proof(Yf3z s bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior owns b len(fun _=>False)Live Tables O(Clear world item Cache Place b len Seg Up Late)ltac:(intros;contradiction)ltac:(intros;contradiction))as Track.
refine(proj2(Pass b len(fun _=>False)L Size _ Track)a Cell).
intros ht Ph;rewrite(YlQ s ht hp Ph Ptr);lia.
Qed.
End Qchs.
Module Qcht.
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
Import QcI Qxl Qb6 Qar QY Qxq Qba QbV QaD Qbx Qa1 Qb4G QqQ Qac Qah QtZ Qfm QcK9 Qq0 QZe QeN Qkk Ql7 QaI Qaq Qas Qae Qiu Qn9.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst.
Import Qid Qchs QIk.
 
Lemma YirX(s:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first frames:YfG bs pl rows n bo arr tx log buf msg fence first s frames ->cache_journal_clear s bs arr tx log/\
exists address,YjM s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx).
Proof.
intros(_&_&_&address&lo&prior&Le&Live&Floor&Gap).
split.
- intros world item Cache Place b len Seg Up Late cnt i hp r E Lt T H Ready No c k Part.
destruct Live as(count&inner&Name&_& (_&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &Hist&_).
rewrite Name in E;injection E as<-.
destruct(Hist i Lt)as(t&key&val&Sl&_&_&Known);rewrite T in Sl;injection Sl as<-.
destruct Known as[(off&Io&_&S)|[Eq|Reg]].
+exfalso;apply No;exists off;split;[cbn in Io|-*;tauto|exact S].
+exfalso;apply No;exists 32;split;[cbn;auto|congruence].
+destruct(N.le_gt_cases(w2n b+len)lo)as[Low|High].
*left;pose proof(Floor _ Reg);pose proof(Ypx s hp r c k Ready Part);lia.
*apply(Gap hp r H Ready Reg b len c k);[|exact Part].
right;split;[lia|exists world,item;auto].
- exists address,prior;split;[exact Live|].
intros p R;exact(N.le_trans _ _ _ Le(Floor p R)).
Qed.
End Qcht.
Module Qchu.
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
Import QJ Qaf Qac QT QN Qhm Qay Qam Qdj QaEz QaB QcJ QU QQ QaL QaG QZ Qaa QaF Qi7 Q5z Qrn Qe2 QdL.
Open Scope N_scope.
Import Parameters.
Import QG QiY QadM QBZ QkZ QaC Qde Qbr Qg2 Qabv QgE QadN QadO Qaj Qai QbE Qab QAl Qau QjL QQ.
Import lemmas.
Local Opaque evaluate Yh.
Import QadP QoR QdY Qaw QaY Qak Qda Qao QcR.
Lemma YirY {F}(s t:state 64 F)(P:state 64 F->Prop)lower:code s=Yh ->
(forall x y,Yl y=Yl x ->P x ->P y) ->
(forall q args x body ls rt v z,reached QdY.epilogue_call s q x ->YN q(strlit "state_restore")args ->QJ.entry_call x(strlit "state_restore")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(Some(panSem.Return v),z) ->lower<=clock z ->Yl call=Yl s ->P call ->P z) ->evaluate(QdY.epilogue_call,s)=(None,t) ->lower<=clock t ->P s ->P t.
Proof.
intros C Move Restore Run Cut Ps.
destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&rv&z&Args&L&Body&_& ->).
assert(Fn:FLOOKUP Yh(strlit "frame_epilogue")=Some([],(Yi guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn L)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(Hit:reached QdY.epilogue_call s(Yi guestFn_frame_epilogue)en).
{ eapply reached_child;[apply reached_root|apply called_run with(rt:=rt)].
exists vs;exact(conj Args(conj L(YkH _ _ _ _ Run))). }
cbv[Yi guestFn_frame_epilogue body]in Body,Hit.
lazymatch type of Body with evaluate(Seq ?p _,_)=_=>destruct(Ydv _ _ _ _ _(fun x y v H=>Yiq p eq_refl x y _ H)Body)as(mid&Choose&End);pose proof(reached_child _ _ _ _ _ _ Hit(seq_left_run _ _ en))as IfSite end.
assert(Final:Yl(set_locals(locals s)z)=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;try discriminate End;injection End as _<-;reflexivity. }
apply(Move mid _ Final).
assert(Pen:P en)by exact(Move s en eq_refl Ps).
rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose.
lazymatch type of IfSite with reached _ _(If ?g ?a ?b)_=>destruct(eval en g)as[[[w]| |]|]eqn:G in Choose;try discriminate Choose;pose proof(branch_run g a b en w G)as Arm end.
destruct(negb _)in Choose,Arm.
- pose proof(reached_child _ _ _ _ _ _ IfSite Arm)as Site.
destruct(YbE _ _ _ _ _ Choose Logic.I)as(vs2&p&locals2&shape2&value&out&Args2&Lookup&E&_& ->).
apply(Move out(set_locals(locals en)out)eq_refl).
refine(Restore _ _ en p locals2 shape2 value out Site(conj eq_refl eq_refl)_ E _ eq_refl(Move en(set_locals locals2(dec_clock en))eq_refl Pen)).
+exists vs2;exact(conj Args2(conj Lookup(YkH _ _ _ _ Choose))).
+pose proof(evaluate_clock _ _ _ _ End)as ClockEnd;cbn[set_locals clock]in Cut,ClockEnd|-*;lia.
- rewrite evaluate_eqn in Choose;injection Choose as<-;exact Pen.
Qed.
Import Qid Qcht Qu6 QfO Qchs Qxq Qb8k Qcu Qgf Qar.
Import HostMemory.
Lemma YirZ(s x:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first frames dir:Yl x=Yl s ->Yax s ->YyO s dir(w2n tx) ->YfG bs pl rows n bo arr tx log buf msg fence first s frames ->Yax x/\YyO x dir(w2n tx) /\cache_journal_clear x bs arr tx log/\
exists address,YjM x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx).
Proof.
intros Same Links Limit Head.
split;[exact(Ycc s x Same Links)|].
split;[exact(Yze s x dir(w2n tx)Same Limit)|].
apply(YirX x bs pl rows n bo arr tx log buf msg fence first frames).
exact(Yh5 bs pl rows n bo arr tx log buf msg fence first s x frames Same Head).
Qed.
End Qchu.
Module Qchv.
Import QbP QdW Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU Qd6 QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad.
Open Scope N_scope.
Import Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR Qb9 QaQ Qfh.
Import QcZZ Qlz QcTn Qayc QcN Qcu Qev QbNo QcZs QcZq Qmj Qcec Qar QaA Qsq.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qas QPm QcI QlS Qod QuN Qn7 QhH QOh QZ6 QcF.
Import Parameters.
Section Interval.
Variables(s t:S) (bs tx msg fence first hp top:word 64).
Hypotheses(H:Yo s hp) (End:Yo t top) (Al:aligned 3 top)
(Grow:w2n hp<=w2n top<=w2n Yz)
(Dom:memaddrs t=memaddrs s) (Byte:be t=be s).
Lemma cache_in_interval world item:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n world<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YaC s world item ->Ycf s world bs ->w2n bs<=w2n hp ->YaC t world item/\Ycf t world bs.
Proof.
intros W Keep(h&Ptr&A&Cap&Low&Ready) (lo&hi&Min&Forest)Bound.
pose proof(Yc3 s hp h H Ptr)as ->.
split.
- exists top;exact(conj End(conj Al(conj(proj2 Grow)(conj Low(YB8 s t hp top world item Ready(proj1 Grow)Dom Byte W Keep))))).
- pose proof Forest as(tab&_&_&_&_&Eq&Limit&_).
destruct Ready as(_& (_&Slot) &Size&Room&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(Yrr s t world bs lo hi(Yx item)Forest Eq Room).
intros;apply Keep;lia.
Qed.
Variables(pl rows n bo arr log buf:word 64).
Hypotheses(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))
(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))
(Mem:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a).
Lemma owning_interval(owns:word 64->N->Prop)world item:Y7 s bs tx msg fence first(Ymu world item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) ->Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns.
Proof.
intros(h&old&fresh&warm&Layout)(q&os&fs&ws&Target).
pose proof(Yc3 s hp h H(proj1 Layout))as ->.
pose proof(Yc3 s hp q H(proj1 Target))as ->.
pose proof Layout as(_&_&_&_&_&_&_&_&_&_&B&T&W&G&_).
pose proof Target as(_&_&_&_&_&_&_&_&_&_&B' &T' &W' &G' &_).
assert(E:old=os/\fresh=fs/\warm=ws).
{ split;[|split].
- refine(Yvz s hp hp bs _ _ _ B B' _ _);intros r I;
[refine(proj1(proj1 G r _))|refine(proj1(proj1 G' r _))];apply in_or_app;left;apply in_or_app;now left.
- refine(Yvz s hp hp tx _ _ _ T T' _ _);intros r I;
[refine(proj1(proj1 G r _))|refine(proj1(proj1 G' r _))];apply in_or_app;left;apply in_or_app;now right.
- refine(Yvz s hp hp msg _ _ _ W W' _ _);intros r I;
[refine(proj1(proj1 G r _))|refine(proj1(proj1 G' r _))];apply in_or_app;now right. }
destruct E as(<- & <- & <-).
assert(Lay:Ygq s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm).
{ destruct Layout as(P&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm& (Gr&Pairs) &ND&Bounds).
do 13(split;[assumption|]).
split;[split;[|exact Pairs]|split;[exact ND|intros b k O;exact(Bounds b k(or_introl O))]].
intros r I;destruct(Gr r I)as(R&Ap);split;[exact R|intros b k c l O P0;exact(Ap b k c l(or_introl O)P0)]. }
assert(Keep:forall a,Yh8 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a C;exact(Mem a(YIi s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a C)
(Ytc s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a C)). }
exact(YieQ s bs tx msg fence first hp old fresh warm owns Target t top End Al Grow BG TG Dom Byte Keep).
Qed.
End Interval.
Import QfM Qb8.
Theorem packet_interval(start s t:S)hp top bs pl rows n bo arr tx log buf msg fence first packet(other:word 64->N->Prop)world:Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord world) ->
(forall a,w2n world<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Y7 s bs tx msg fence first other ->Ync s bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start s bs arr tx msg fence first packet ->Y7 t bs tx msg fence first other/\
Ync t bs pl rows n bo arr tx log buf msg fence first/\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros H Top Al Grow Dom Byte BG TG W Name Mem More(w&item&Gaps&Place&Live&Journal&Group)
(u&q&owns&bytes&Region&MsgGap&Owned&End&Work&Placed&L&Gap&Apart&Tables).
destruct(live_cache_unique s w item u q Live L)as(-> & ->).
pose proof Live as(h&Ptr&_&_&_&Slot& (_&Eq) &_&Room&_).
rewrite Name in Slot;injection Slot as<-.
pose proof Group as(h0&_&_&_&Ptr0&_&_&BT&TF&FM&MF&FH&_).
pose proof(Yc3 s hp h0 H Ptr0)as ->.
assert(Low:w2n world<=w2n bs).
{ destruct Place as(_&_&_&tab&_&_&_&_&Value&Span&_).
unfold Yj in Eq;rewrite Value in Eq;injection Eq as ->;lia. }
destruct(cache_in_interval s t bs hp top H Top Al Grow Dom Byte world item W Mem Live Place ltac:(lia))as(New&P).
pose proof(owning_interval s t bs tx msg fence first hp top H Top Al Grow Dom Byte pl rows n bo arr log buf BG TG
ltac:(intros;apply Mem;lia))as Frame.
split;[exact(Frame other world item Group More)|split].
- exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ world item Group Group))))).
- exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ world item Group Tables)))))))).
Qed.
End Qchv.
Module QUv.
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
Import QFa QbWX QbWZ QxN QbeF QI1 QbeH Qar Qe0 QT Qag Qci QcR QjA QZ Qap QjW QaF Qaj QaD QaU QQ Qab QdT Qj8 Qw2 QdG Q5J Qaf Qao QJ Qbu Qah QhD QvA QqA QYG Qaa QN QdC QG QkT.
Open Scope N_scope.
Import Qm1 Qla Qas.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yh guestAst.
Import QOZ Qcf5 QaV QcR Qe0.
Section Effects.
Variable Reg:S->Prop.
Definition YTk(p:S)lower f:=forall site x args b ls rt v y,reached prologue p site x ->YN site f args ->QJ.entry_call x f args b ls rt ->reached prologue p b(set_locals ls(dec_clock x)) ->evaluate(b,set_locals ls(dec_clock x))=(v,y) ->Yaf v ->lower<=clock y ->Reg(set_locals ls(dec_clock x)) ->Reg y.
Definition Yira(p:S)lower:=YTk p lower(strlit "move_ether") /\
YTk p lower(strlit "run_precompile") /\
YTk p lower(strlit "emit_transfer_log").
Theorem Yirb(p z:S)r lower:
(forall x y,mapped x ->Yln x y ->Reg x ->Reg y) ->mapped p ->Reg p ->evaluate(prologue,p)=(r,z) ->Yaf r ->lower<=clock z ->Yira p lower ->Reg z.
Proof.
intros Frame Mp Init Run Flow Time(Move&Dispatch&Emit).
assert(Check:Yeh YGw prologue=true)by(vm_compute;reflexivity).
set(Tracked:=YinJ Reg).
assert(Data:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Tracked x ->Tracked y).
{ intros x y Eq Dom Byte;apply(YinM Reg x y);exact(conj(f_equal snd Eq)(conj Dom(conj Byte(fun a _=>f_equal(fun d=>fst d a)Eq)))). }
pose proof(YinL Reg Frame)as Force.
refine(Force z(Yux prologue p Tracked Data YGw _ Mp _ Check p r z(reached_root _ _)(YinK Reg p Mp Init)Run _)).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here x b ls rt v y At Prev Enter Body Good.
pose proof(path_mapped _ _ _ _ Mp At)as Mx.
refine(YinK Reg y(YQ _ _ _ _ Body Mx)_).
pose proof(YbN _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
pose proof(YaO _ _ _ _ Visit)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Writer:YTk p lower f)by(destruct(Y3D f Name)as[->|[->| ->]];assumption).
exact(Writer site x args b ls rt v y At Here Enter Visit Body Good ltac:(lia)
(Force _(Data x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Prev))).
Qed.
End Effects.
End QUv.
Module Qse.
Import Qcf3 Qcec Qij QeE QbP QcN QaA QuE Qdo.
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
Import QFa QbeK QxN QI1 QbmU Qar Qcs Qag Qci Qav QcR Qan Qap QaF Qaj Qco QaD QfX QQ QgI QRP QdG Qaf Qao QJ Qbu QhD QqA Qaa QN QdC QG QkT QuE Qdo.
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
Import QFa QbWX QbWZ QxN QbeF QI1 QbeH Qar Qe0 QT Qag Qci QcR QjA QZ Qap QjW QaF Qaj QaD QaU QQ Qab QdT Qj8 Qw2 QdG Q5J Qaf Qao QJ Qbu Qah QhD QvA QqA QYG Qaa QN QdC QG QkT.
Open Scope N_scope.
Import Qm1 Qla Qas.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yh guestAst.
Import Qchv Qae QY Qad Qb3K QqS QlS Qar QbP QUv QuN Qod Qb8 QcI QiG QaR QcN QaI.
Section Dispatch.
Variables(bo arr pl rows n bs cell msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Definition live_child_cache(start:S) (s:S):=
(Y7 s bs tx msg fence first owns/\
Ymf s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)) /\
Ync s bs pl rows n bo arr tx log buf msg fence first/\process_cache_exit start s bs arr tx msg fence first packet.
Theorem dispatch_cache_writer input ctxt s0 k p child lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let Reg:=live_child_cache start in
reached QG.entry_call start prologue p ->YF p child ->YH child ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->YTk Reg p lower(strlit "run_precompile").
Proof.
intros D start Reg Root Ev Fr BsLo ArrLo site x args b ls rt r y At Here Enter Visit Run Flow Time Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(YP _ _(proj1 M)_ _ Root)as Cp.
pose proof(YP _ _ Cp _ _ At)as C.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yal _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=Yhh)by(rewrite(Qci.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
set(en:=set_locals ls(dec_clock x))in*.
pose proof Init as((Tables&Registered) &Cold&Cache).
pose proof Cache as(ws&item&_&_&_&_&_&_& (Front&_) &_& (_&_&_&_&_&W&_) &_).
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&_).
assert(Le:w2n ws<=w2n bs).
{ destruct Cache as(w&q&_&_&_&_&_&_&_&
(_&_&_&tab&_&_&_&_&Value&Span&_) &
(_&_&_&_&_&Name& (_&Eq) &_&Room&_) &_).
rewrite W in Name;injection Name as<-.
unfold Yj in Eq;rewrite Value in Eq;injection Eq as ->;lia. }
pose proof(Yn _ _ _ _ _ _ Root Visit)as Hit.
destruct(YYn x y(strlit "run_precompile")args Yhh ls rt r(w2n hp)C(or_intror(or_introl eq_refl))Enter(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(top&End&Span).
assert(SB:sourceBase<=w2n YG)by(vm_compute;discriminate).
assert(Range:Ygg en)by(exists hp;split;[exact Ptr|split;[lia|auto]]).
pose proof(Yae _ _ _ D)as Base.
assert(Pure:Yhm Yhh=true)by(vm_compute;reflexivity).
destruct(Ywf QG.entry_call start 0(proj1 M)Base(Yvw start M Base)
(Yhh,en)Hit Pure _ _ Run(YZt r Flow)(N.le_0_l _)Range)as(other&Ptr' &_&_&Align).
rewrite End in Ptr';injection Ptr' as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Mem:forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory en a).
{ intros a Above Below;exact(YgzE input ctxt s0 k p en child ws hp a r y D Root Visit A Fr Front W Ptr Lim Above Below Run Flow). }
assert(All:forall key,List.In key YqC ->FLOOKUP(globals y)key=FLOOKUP(globals en)key).
{ intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;apply andb_true_iff in Check as[Pair B];apply andb_true_iff in Pair as[Cl Em];exact(Yar _ _ Cl(Yhh,en)C B _ _ Run). }
destruct(packet_interval start en y hp top bs pl rows n bo arr tx log buf msg fence first packet owns ws
Ptr End Align Span Dom Byte(All(strlit "bs")ltac:(cbn;tauto)) (All(strlit "ts")ltac:(cbn;tauto)) (All(strlit "ws")ltac:(cbn;tauto))W Mem Tables Cold Cache)as(Group&New).
split;[split;[exact Group|]|exact New].
destruct Cold as(w0&q0&_&_&_&_&Own).
refine(proj2(Yeq5 en y bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first hp top(w2n ws) (Ymu w0 q0 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)
(or_introl(Yki bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first))
(path_mapped _ _ _ _ M Hit) (conj Own Registered)Ptr End Align Span Le ltac:(lia)ltac:(lia)_ Dom Byte Mem)).
intros name[<-|[<-|[<-|[<-|[]]]]].
1,2:apply All;cbn;tauto.
- refine(Yar(strlit "bal_accounts")Yhr _(Yhh,en)C _ _ _ Run);vm_compute;reflexivity.
- refine(Yar(Yag false)Yhr _(Yhh,en)C _ _ _ Run);vm_compute;reflexivity.
Qed.
End Dispatch.
End Qse.
Module Qchw.
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QcGC QaV QAl QbG Qav Qb3n Q1W QSv Qic QcN QT QG QQ QJ Qaf Qab Qae QgF Qaq Qar QaA QbF.
Open Scope N_scope.
Import SourceSemantics.
Import Qb3R Qb3Q Qcy Qai QdX Qan QaR Qgs Qcz Qgc Qgn Qaa Qao Qbn QU Qad Qb1.
Import panProps.
Import Qb3P Qaj QiI.
Import finite_map.
Import string.
Import mlstring.
Import Qbs QDp Qb3p QdB Qtn QcH Qbo.
Import panLang.
Import QgI QTE Q9l QOv QdN Qbu Qb3o QZi QTJ Qas Qa3.
Local Opaque evaluate Yh guestAst.
Import QcGe QcGE QZi QbKy QcGF.
Local Abbreviation getter:=(Yi guestFn_get_account).
Theorem transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word 64->Prop)en key world:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start world ->w2n YG<=w2n world ->w2n world<=w2n bs ->w2n world<=w2n arr+128 ->w2n world<=floor ->wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->
(forall a,watch a ->w2n world<=w2n a) ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len/\YB b len a) ->Ya en(strlit "addr")key ->Yb6 20 owns key ->Yer0 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch getter.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Range Sub Covered Addr Operand.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
split;[exact(Y7a getter en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch(or_intror(or_introl eq_refl))Me Sub Covered(ex_intro _ key(conj Addr Operand)))|].
intros sub x z v Kind At Ev Cut R.
pose proof(Yn _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet sub x world D Origin At Nib)as(nib&Bound&Gap).
pose proof(YP _ _(proj1 M)_ _ To)as C.
split.
- exact(account_witness_mode false sub input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind ltac:(apply Sub;left;left;left;right;right;right;right;right;auto)D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P R Ev Cut).
- destruct(proj1 R)as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
intros a W;pose proof(Range a W);destruct(Covered a W)as(b&len&O& [_ BoundA]);pose proof(Fits b len O).
destruct Kind as[->| ->].
+apply(YjW x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
+apply(YDL x z a v C);[|exact Ev].
apply(YD1 input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.
Theorem transfer_read_frame(body:prog 64)world input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val:YU4 body ->YeN Ylr(phrase_tree_check YTa Y7e 7)body=true ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let registered:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start world ->w2n YG<=w2n world ->w2n world<=w2n bs ->wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->(forall a,watch a ->exists b len,owns b len/\YB b len a) ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(exists key,Ya en(strlit "addr")key/\Yb6 20 owns key) ->Yer0 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch body ->registered en ->commit_rows en tx fence ->commit_rows mid tx fence/\registered mid/\forall a,watch a ->memory mid a=memory en a.
Proof.
intros Source Checked D start registered U P Nib Sponge Pl Root At Run Cut Room Before Sub Key Updates Init Storage.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Protect:owns(n2w 88)(w2n bs+80-88)).
{ apply Sub;left;left;left;unfold Ybq;right;right;right;right;right;auto. }
assert(Empty:Yer0 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(fun _=>False)body).
{ split.
- intros site f args x child ls rt r z Pick Visit Here Enter call Ev Flow Cut0 R.
exact(conj(proj1(proj1 Updates site f args x child ls rt r z Pick Visit Here Enter Ev Flow Cut0 R))(fun _ E=>False_rect _ E)).
- intros p x z v Kind To Ev End Reg.
exact(conj(proj1(proj2 Updates p x z v Kind To Ev End Reg))(fun _ E=>False_rect _ E)). }
set(W:=fun u:state 64 HostMemory.HostMemory=>forall a,watch a ->memory u a=memory en a).
refine((fun out=>conj(proj1(proj1 out))(conj(proj1(proj2 out))(proj2(proj1 out))))(Yer4 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(fun _=>False)Room(Sub _ _(or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)body Checked(fun s=>commit_rows s tx fence/\W s)mid val _ _ _ Me Run Cut Empty Init(conj Storage(fun _ _=>eq_refl)))).
- intros s z h top Reg Frame(Q&Words).
split.
2:{ intros a Seen;rewrite<-(Words a Seen);apply(table_older_words _ _ _ _ Frame).
destruct(Before a Seen)as(b&len&O& [_ BoundA]).
destruct(proj1 Reg)as(h0&os&fs&wm&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as<-.
pose proof(Fit b len O);lia. }
exact(YOz s z bs tx msg fence first owns h top(proj1 Reg)Protect Frame Q).
- intros site f args x child ls rt r z ->Visit Here Enter call Ev Flow Cut0 R((S&h&Ptr&A) &Words).
split.
2:{ intros a Seen;exact(eq_trans(proj2(proj1 Updates site _ args x child ls rt r z eq_refl Visit Here Enter Ev Flow Cut0 R)a Seen)(Words a Seen)). }
destruct(YerN body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns h Source Me Sub Key site args x child ls rt r z Visit Here Enter Ev Flow Cut0 R(conj S A))as(Sz&Az).
pose proof(proj1(proj1 Updates site _ args x child ls rt r z eq_refl Visit Here Enter Ev Flow Cut0 R))as Rz.
pose proof(proj1 Rz)as(top&_&_&_&H&_).
split;[exact Sz|exists top;exact(conj H(YOo z bs tx msg fence first owns h top(proj1 Rz)H Az))].
- intros child x z v Kind To Ev End Reg(Q&Words).
destruct(proj2 Updates child x z v Kind To Ev End Reg)as(Rz&Keep).
split;[|intros a Seen;exact(eq_trans(Keep a Seen)(Words a Seen))].
pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&_&Max&TxLo&_&Fm&Ff&Fh&_&Ts&_).
pose proof(proj1 Rz)as(h0&os0&fs0&ws1&Top&_&_&_&_&_&_&_&_&TsZ&_).
pose proof(Yn _ _ _ _ _ _ At To)as Visit.
destruct(wrapper_path_nibble input ctxt s0 k lower body en msg packet child x world D Root To Nib)as(nib&Bound&Gap).
pose proof(YP _ _(proj1 M)_ _ Visit)as Code.
enough(Pair:storage_before z tx fence/\YPt z tx h).
{ split;[exact(proj1 Pair)|exists h0;exact(conj Top(YOo z bs tx msg fence first owns h h0(proj1 Rz)Top(proj2 Pair)))]. }
refine(YUd x z bs tx msg fence first owns h(proj1 Reg)Protect Ptr Q(proj1(evaluate_invariants _ _ _ _ Ev))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Ev))))(eq_trans TsZ(eq_sym Ts))_).
intros a L H;destruct Kind as[->| ->].
+apply(YjW x z a v Code);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia)Bound);try assumption;lia.
+apply(YDL x z a v Code);[|exact Ev].
apply(YD1 input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.
End Qchw.
Module Qchx.
Import Qad QaP QaR.
Import alignment.
Import Qak QbU Qa3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhH Qpp Qxf QoY QZ Qvv Qb8 Qac Qb9 Qn0 QN Qaq Qas Qkm QsS Qae Qcj QcF.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yh.
Import QcI QlS Qjp QeT QaI QaR.
Import Qn7 Qag Qa2 QU QmJ ProtectedGlobal Qaut QQ QY Qd6 Qan.
Import pan_commonProps.
Import Qchn QFP Qauw.
Import list.
Import Qcho Qchp Qbh QJ Qac Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QuN Qod Q7s QZ6 QaA Qar Qc0 QbF Qbo Qfm QaD.
Import Qxn QcGl Qn7 QcI QlS QZ QY.
Lemma live_placed_message_write(s t:S)bs hp top world item msg i:Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->w2n bs<=w2n msg ->w2n msg+176<=w2n hp ->i<=168 ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w i)%w ->memory t a=memory s a) ->
(forall b len,YZ item b len ->YV msg 176 b len) ->YaC s world item ->Ycf s world bs ->YaC t world item/\Ycf t world bs.
Proof.
intros H Top Al Span Before Room Off W D B Keep Gap(h&Ptr&_&_&Low&Ready) (lo&hi&Min&Forest).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof Forest as(tab&_&_&_&_&Eq&End&_).
pose proof Ready as(_& (_&Slot) &_&Earlier&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Address:w2n(msg+n2w i)%w=w2n msg+i)by(rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
split.
- exists top;refine(conj Top(conj Al(conj(proj2 Span)(conj Low _)))).
refine(Yiz s t hp top world item Ready(proj1 Span)W D B _).
intros b len a Reg Cell;apply Keep.
+pose proof(Yk3 s hp world item Low Ready b len Reg);unfold YB in Cell;lia.
+intros E;apply(f_equal w2n)in E;unfold YB in Cell.
destruct Reg as[(-> & ->)|Seg];[lia|destruct(Gap b len Seg);lia].
- exists lo,hi;split;[exact Min|].
apply(Yrr s t world bs lo hi(Yx item)Forest Eq Earlier).
intros;apply Keep;[lia|intros E;apply(f_equal w2n)in E;lia].
Qed.
Theorem packet_cache_message_write(start s t:S)hp top bs pl rows n bo arr tx log buf msg fence first packet i:Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->i<=168 ->i<>152 ->i<>160 ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall k,k=strlit "bs" \/k=strlit "ts" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w i)%w ->memory t a=memory s a) ->Ync s bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start s bs arr tx msg fence first packet ->Ync t bs pl rows n bo arr tx log buf msg fence first/\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros H Top Al Span Off AA AK W G D B Keep(world&item&Gaps&Place&Live&Journal&Group)
(w&q&owns&bytes&Region&MsgGap&Owned&End&Work&Placed&L&Gap&Apart&Tables).
pose proof Group as(h&_&_&_&Ptr&_&_&BT&TF&FM&MF&FH&_).
assert(h=hp)by(unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr;auto);subst h.
destruct(live_placed_message_write s t bs hp top world item msg i H Top Al Span ltac:(lia)ltac:(lia)Off W D B Keep(fun b len Seg=>proj2(proj2(Gaps b len Seg)))Live Place)as(New&P).
destruct(live_placed_message_write s t bs hp top w q msg i H Top Al Span ltac:(lia)ltac:(lia)Off W D B Keep MsgGap L Placed)as(NewQ&PQ).
split.
- exists world,item;refine(conj Gaps(conj P(conj New(conj Journal _)))).
exact(Yhr3 s t bs tx msg fence first _ hp top i Off AA AK Group(or_introl(or_intror(conj eq_refl eq_refl)))H Top Al Span G D B Keep).
- exists w,q,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj PQ(conj NewQ(conj Gap(conj Apart(Yhr3 s t bs tx msg fence first owns hp top i Off AA AK Tables Region H Top Al Span G D B Keep)))))))).
Qed.
End Qchx.
Module Qchy.
Import QwJ.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import panProps.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import QaA Qar QT QU Qdz QcGE QbF Qan Qaj QQ Qab Qai QdB Qbs QJ QXE QYv QCY Qcem QZi QcGc QcN Qic QcGe QcGF Qaa QN QG QCI QbLq Q1Y QdX Qcu.
Open Scope N_scope.
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation move:=(Yi guestFn_move_ether).
Local Opaque evaluate Yh guestAst.
Theorem Yirc input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower move en msg packet ->reached QG.entry_call start move en ->w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Yb6 20 owns sender ->Yb6 20 owns recipient ->Ybt en log ->YbO bs tx log bo arr floor ->commit_rows en tx fence ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yax en ->Yax t.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient QS QR Names Geo InitialRows Init Run Cut Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Globals:forall b u,reached move en b u ->forall key,List.In key transfer_table_bindings ->FLOOKUP(globals u)key=FLOOKUP(globals en)key).
{ intros b u At;exact(Ym9 en u move b(or_intror(or_intror eq_refl))(proj1 Me)At). }
assert(J:forall b u,reached move en b u ->Ybt u log).
{ intros b u At;destruct Names as(A&B);split;rewrite(Globals b u At);try assumption;cbn[transfer_table_bindings List.map List.In];tauto. }
assert(Protect:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;left;unfold Ybq;right;right;right;right;right;auto).
refine(proj2(proj1(proj2(Yhqn en t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _(fun _=>False)
(fun s=>commit_rows s tx fence/\Yax s)lower ret _ Me(conj InitialRows Links)Init(Sub _ _(or_intror(conj eq_refl eq_refl)))Room(fun _ E=>False_rect _ E)_ Run Cut)))).
- intros x z h top _ R Frame Upper(C&W);split.
+exact(YOz x z bs tx msg fence first owns h top(proj1 R)Protect Frame C).
+exact(YtM x z bs tx msg fence first owns h top(proj1 R)Frame W).
- intros b u v value[->| ->]At Body Time Reg(Rows&Held).
+assert(O:wrapper_packet_origin start lower getter u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex&C&N&Hp&Earlier);exists o,ls,ret0.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier At))))))). }
assert(Key:exists key,Ya u(strlit "addr")key/\Yb6 20 owns key).
{ destruct(YRG en u sender recipient(proj1 Me)At Sender Recipient)as[A|A];[exists sender|exists recipient];auto. }
destruct Key as(key&Addr&Operand).
pose proof(Yn _ _ _ _ _ _ Root At)as To.
pose proof(registered_account_read_updates getter(or_introl eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)u v value key D U P Nib Sponge Bl Arr Floor O To Body Time Room(fun _ E=>False_rect _ E)Sub(fun _ E=>False_rect _ E)Addr Operand)as Updates.
destruct(regular_account_read getter input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)u v value(or_intror(or_introl eq_refl))nonce_getter_checked D U P Nib Sponge Bl O To Body Time Room(fun _ E=>False_rect _ E)Sub(ex_intro _ key(conj Addr Operand))Updates Reg Rows)as(Next&End&W).
refine(conj End(conj(conj Next _)W)).
exact(proj1(YiVD getter(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u v value(fun _=>False)D U P Nib Sponge Bl Floor Arr(wrapper_under_output input ctxt s0 k lower _ _ _ _ D O)To Body Time Room Sub(fun _ E=>False_rect _ E)Updates(YiVF _(or_intror(or_introl eq_refl))u lower bs tx msg fence first owns key(path_mapped _ _ _ _ M To)ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto)Addr Operand)Reg Held)).
+assert(Key:exists key,Ya u(strlit "addr")key/\Yb6 20 owns key).
{ destruct(YNd en u sender recipient(proj1 Me)Sender Recipient At)as[A|A];[exists sender|exists recipient];auto. }
destruct Key as(key&Addr&Operand);destruct Geo as(BL&LB&BA&AT&AF);destruct(J _ u At)as(Ju&Cap).
destruct(Yimm u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value(path_mapped _ _ _ _ Me At)Addr Operand Sub Room BL ltac:(lia)ltac:(lia)ltac:(lia)Ju Cap Reg Rows Body Held)as(Next&End&L).
exact(conj End(conj(conj Next L)(fun _ E=>False_rect _ E))).
Qed.
End Qchy.
Module Qchz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgf QY QT QbFB QcR Qe5 Qf5 QZ QbD Qap Qak QaF QbG QaU QQ Qab Qbl QdG Qao QJ QaV Qac Qah QCY QbFE QcN QiL Q9e Qaa QN QP2 QkT QbAF QxC Qae Qbo Qcu Qgx QFP Qd2.
Open Scope N_scope.
Local Opaque evaluate Yh.
Section Transfers.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation reg s:=(@Ybs F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
 
Definition Yird(Inv:state 64 F->Prop):=
(forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Inv x ->Inv y) /\
(forall x y hp q r,mapped x ->table_heap_frame x y hp hp ->
(q=Yi guestFn_frame_exception \/globals y=globals x) ->evaluate(q,x)=(r,y) ->Inv x ->Inv y).
Definition Yire(Inv:state 64 F->Prop) (s:state 64 F)lower:=forall en,reached(Yi guestFn_frame_start)s prologue en ->Yl en=Yl s ->lower<=clock(snd(evaluate(prologue,en))) ->reg en ->forall site f args x body ls rt r z,Yfbd f=true ->YN site f args ->reached YuR(YC2 en msg)site x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->lower<=clock z ->reg x ->Yax x ->reg z ->Inv x ->Yax z/\Inv z.
Theorem Yirf(Inv:state 64 F->Prop)(s t:state 64 F)child rec ret lower(watch:word 64->Prop):watch(msg+n2w 104)%w ->
(forall a,watch a ->w2n a+8<=w2n packet \/YeF child rec a) ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->YF s child ->YH child ->Ybh s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Yj s msg 104=Word(n2w 0) ->Yj s child 112=Word msg ->Yfbm bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch s lower ->Yird Inv ->Inv s ->Yire Inv s lower ->evaluate(Yi guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->reg s ->Yax s ->reg t/\Yax t/\Inv t/\forall a,watch a ->memory t a=memory s a.
Proof.
intros CodeCell Safe M Owned Room Active Fr Empty Cur Low Gap Zero Link Sites(Data&Heap)Seed Actions Run Time Init Links.
set(G:=fun x:state 64 F=>reg x/\(forall a,watch a ->memory x a=memory s a) /\Yax x/\Inv x).
assert(Initial:G s)by exact(conj Init(conj(fun _ _=>eq_refl) (conj Links Seed))).
assert(Same:forall x y,Yl y=Yl x ->G x ->G y).
{ intros x y E(R&W&V&IX);split;[exact(Ygb x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
split;[intros a K;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a K))|split;[exact(Ycc x y E V)|]].
exact(Data x y(f_equal Yy E)(f_equal memaddrs E)(f_equal be E)IX). }
assert(Scratch:forall q(x y:state 64 F)r,mapped x ->YevB x y ->(q=Yi guestFn_frame_exception \/globals y=globals x) ->evaluate(q,x)=(r,y) ->(forall a,YeF child rec a ->memory y a=memory x a) ->G x ->G y).
{ intros q x y r Mx(Keys&Words)Kind Ex High(R&W&V&IX).
destruct(evaluate_invariants _ _ _ _ Ex)as(Dom&_&Byte&_).
pose proof(proj1 R)as(hp&os&fs&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
change(w2n hp<=scratchStart)in Max.
assert(Frame:table_heap_frame x y hp hp).
{ constructor;[exact Ptr|unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;lia]. }
split;[refine(YgM x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Mx R Owned Room Frame _ _);apply Keys;cbn;tauto|].
split;[|exact(conj(YtM x y bs tx msg fence first owns hp hp(proj1 R)Frame V)(Heap x y hp q r Mx Frame Kind Ex IX))].
intros a K;refine(eq_trans _(W a K));destruct(Safe a K)as[B|A];[apply Words;destruct(Fits _ _ Owned)as(_&_&Hi);lia|exact(High a A)]. }
assert(Move:forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->G x ->G y).
{ intros x y Mx Eq Dom Byte(R&W&V&IX);pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
pose proof(Data x y Eq Dom Byte IX)as IY;injection Eq as Mem Gl.
assert(H:table_heap_frame x y h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(YgM x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Mx R Owned Room H _ _);now rewrite Gl|split;[intros a K;rewrite Mem;exact(W a K)|exact(conj(YtM x y bs tx msg fence first owns h h(proj1 R)H V)IY)]]. }
destruct(YTE s t ret(proj1 M)Run)as(en&z&before&last&Entry&C&At&Path&Tail&End).
pose proof(path_mapped _ _ _ _ M At)as Men.
assert(Body:forall r,evaluate(prologue,en)=(r,z) ->Yaf r ->G z).
{ intros r Ev Good;assert(LinkEn:Yj en child 112=Word msg)by(exact(eq_trans(f_equal(fun z=>Yj z child 112)Entry)Link)).
assert(Aen:YF en child)by(change(YF(Yl en)child);now rewrite Entry).
assert(Den:memaddrs en(child+n2w 112)%w)by(exact(Ycg en child 112 Men Fr ltac:(lia)eq_refl)).
set(decl:=Dec(strlit "msg")One(Ya9(strlit "ev")112)(Seq YuR Ykq):prog 64).
assert(Decl:reached prologue en decl en).
{ change(reached(Seq panLang.Skip decl)en decl en);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue en(Seq YuR Ykq)(YC2 en msg)).
{ eapply reached_child;[exact Decl|apply dec_run;[exact(YW1 en child msg Aen Den LinkEn)|reflexivity]]. }
assert(Pre:reached prologue en YuR(YC2 en msg))by(eapply reached_child;[exact Both|constructor]).
refine(Yfbe en z child msg r G Men Aen Den LinkEn Move _ _(Same s en Entry Initial)Ev Good).
- intros x(_&W&_);unfold Yj;rewrite(W _ CodeCell);exact Zero.
- intros site f args Q Here x b ls rt o y Visit Px Enter Ex Flow.
pose proof(YaO _ _ _ _ At)as PrologueTime;rewrite Run in PrologueTime;cbn[snd]in PrologueTime.
pose proof(proj1 Px:reg x)as Rx.
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Pre(YbN _ _ _ _ _ _ _ _ _ Visit Here Enter)))as Nested.
pose proof(YaO _ _ _ _ Nested)as T;rewrite Run,Ex in T;cbn[snd]in T.
destruct(Sites en At Entry ltac:(lia) (proj1(Same s en Entry Initial))site f args x b ls rt o y Q Here Visit Enter Ex Flow ltac:(lia)Rx)as((Ry&Keep) &Logs).
split;[exact Ry|split;[intros a K;exact(eq_trans(Keep a K)(proj1(proj2 Px)a K))|]].
exact(Actions en At Entry ltac:(lia) (proj1(Same s en Entry Initial))site f args x b ls rt o y Q Here Visit Enter Ex Flow ltac:(lia)Rx(proj1(proj2(proj2 Px)))Ry(proj2(proj2(proj2 Px)))). }
assert(Work:G before/\FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\mapped before).
{ destruct Path as[(v&Ev&Done&E)|(err&handler&Ev&Err&E&Hcode&Catch)].
- split;[exact(Same z before E(Body _ Ev Logic.I))|].
split;[rewrite(f_equal(@globals _ _)E:globals before=globals z),(proj2(Yd0g en z _ C Ev)),(f_equal(@globals _ _)Entry:globals en=globals s);exact Cur|].
change(mapped(Yl before));rewrite E;exact(YQ _ _ _ _ Ev Men).
- destruct(Yhz handler before err Hcode Err Catch)as(v&ls&u&rv&_&Arg&Hand&Res).
set(h:=set_locals ls(dec_clock handler))in*.
assert(Eh:Yl h=Yl z)by exact E.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite Eh;exact(YQ _ _ _ _ Ev Men)).
pose proof(Yd0g en z _ C Ev)as(A&K).
assert(Ah:YF h child)by(unfold YF;rewrite(f_equal(@globals _ _)Eh:globals h=globals z),A,(f_equal(@globals _ _)Entry:globals en=globals s);exact Active).
assert(Kh:FLOOKUP(globals h)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal(@globals _ _)Eh:globals h=globals z),K,(f_equal(@globals _ _)Entry:globals en=globals s);exact Cur).
assert(Em:Ybh h)by(change(Ybh(Yl h));rewrite Eh;refine(Ytt _ en z _ _ _ Ev);change(Ybh(Yl en));now rewrite Entry).
pose proof(YevI h u child rec v rv Mh Em Ah Kh Fr Low Gap Arg Hand)as Foot.
split;[apply(Same u before Res);exact(Scratch _ h u _ Mh Foot(or_introl eq_refl)Hand(proj2(YnS h u child rec v rv Yrf handler_catalog_keys Mh Em Ah Kh Fr Gap Arg Hand)) (Same z h Eh(Body _ Ev eq_refl)))|].
split;[rewrite(f_equal(@globals _ _)Res:globals before=globals u);exact(proj1(proj2(YKU h u child rec rv(proj1 Mh)Ah Kh Hand)))|].
change(mapped(Yl before));rewrite Res;exact(YQ _ _ _ _ Hand Mh). }
destruct Work as(Gb&Kb&Mb);enough(G t)by exact(conj(proj1 H)(conj(proj1(proj2(proj2 H)))(conj(proj2(proj2(proj2 H)))(proj1(proj2 H))))).
apply(Same last t End).
destruct(YJV before last rec ret Kb Tail)as(Gl&Stores).
apply(Scratch Y4v before last(Some(panSem.Return ret))Mb);[|exact(or_intror Gl)|exact Tail| |exact Gb].
2:{ intros a A;destruct Stores as[E|(_&Keep)];[now rewrite E|exact(Keep a(proj2 A))]. }
split;[intros;now rewrite Gl|].
intros a LowA;destruct Stores as[E|(_&Writes)];[now rewrite E|apply Writes;intro Eq;subst a].
destruct Fr as(_&Top&_);change(w2n child+280<=2965299200)in Top.
rewrite Yq in LowA by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Transfers.
End Qchz.
Module Qci0.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qais QfI Qbe QaB QY QT QU Qvc QQ QaWS Qab Qac Qah Qaf QJ Qbm QN QdC Qa2b Qae Qbo Qam Qait Qay Qad.
Module Receiver.
Open Scope N_scope.
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation fields:=(Comb[One;One;One;One]).
Local Abbreviation end_return:=(panLang.Return(Const(n2w 0))).
Local Definition add_amount:prog 64:=panLang.Call(Some(Some(Local,strlit "nb"),None))(strlit "u256_add")
[panLang.Load fields(Op asm.Add[Var Local(strlit "r");Const(n2w 8)]);Var Local(strlit "amount")].
Local Definition commit_receiver:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")
[Var Local(strlit "recipient");Var Local(strlit "r")].
Definition receiver_balance_suffix:prog 64:=DecCall(strlit "r")One(strlit "get_account")[Var Local(strlit "recipient")]
(Seq(Y9B(strlit "r"))
(Seq add_amount(Seq(Ydcz(strlit "r"))(Seq commit_receiver end_return)))).
Local Example receiver_callees:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP Yh(strlit "u256_add")=Some([(strlit "a",fields);(strlit "b",fields)],
(Yi guestFn_u256_add,fields)) /\
FLOOKUP Yh(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yh.
Theorem Yirg {F}(s t:state 64 F)(R:state 64 F->Prop)ret:
(forall u v,Yl v=Yl u ->R u ->R v) ->
(forall u,R u ->exists hp,Yo u hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yz) ->
(forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->R v) ->mapped s ->R s ->
(forall ls rt last v,entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls rt ->evaluate(getter,set_locals ls(dec_clock s))=(Some(panSem.Return v),last) ->R last) ->
(forall en last v,reached receiver_balance_suffix s commit en ->R en ->evaluate(commit,en)=(Some(panSem.Return v),last) ->R last) ->evaluate(receiver_balance_suffix,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros Same GetHeap Carry Map Ready Read Commit Run.
unfold receiver_balance_suffix at 1 in Run.
destruct(YRv _ _ _ _ _ receiver_balance_suffix s s t ret(reached_root _ _)Run)as(vs&body&ls&shape&value&loaded&finish&Args&Lookup&_&ReadRun&AtCopy&Tail& ->).
pose proof(Yaj s _ _ _ _ _ _ _ _(proj1 Map)(proj1 receiver_callees)Lookup)as ->.
assert(EnterRead:entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls shape).
{ exists vs;refine(conj Args(conj Lookup _));intro Zero.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Lookup,Zero in Run;discriminate. }
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in*end.
assert(Live:R before)by exact(Same loaded before eq_refl(Read _ _ _ _ EnterRead ReadRun)).
destruct(GetHeap _ Live)as(hp&Ptr&Align&Hi).
destruct(YaD(Y9B(strlit "r"))_ before finish ret eq_refl Tail)as(copied&Copy&Suffix).
destruct(Ydd2 before copied(strlit "r")hp(path_mapped _ _ _ _ Map AtCopy)Ptr Align Hi Copy)as(Address&Fit&GlCopy&Heap&CopyHigh).
pose proof(reached_child _ _ _ _ _ _ AtCopy(seq_right_run _ _ _ _ Copy))as AtAdd.
destruct(YaD add_amount _ copied finish ret eq_refl Suffix)as(sum&Add&Rest).
destruct(Yc5 copied sum(Some(strlit "nb"))(strlit "u256_add")_ Add)as(fn&ls' &sh&v&out& (vals&Operands&L&Tick) &Calc&Data&Bind).
pose proof(YP _ _(proj1 Map)_ _ AtAdd)as C.
rewrite C in L.
pose proof(@Ytn F 8(strlit "u256_add")eq_refl vals fn ls' sh
L(set_locals ls'(dec_clock copied))out _ C Calc)as Pure.
assert(Arithmetic:Yy sum=Yy copied).
{ change(Yy(Yl sum)=Yy copied);rewrite Data;exact Pure. }
assert(SumPtr:Ya sum(strlit "r")hp).
{ unfold Ya in*;rewrite Bind;cbn[YD7];rewrite FLOOKUP_UPDATE;exact Address. }
destruct(YaUL copied sum(strlit "nb")(strlit "u256_add")_ _ _ _
ltac:(rewrite C;exact(proj1(proj2 receiver_callees)))Add)as(word&Bound&Width).
destruct(YaD(Ydcz(strlit "r"))_ sum finish ret eq_refl Rest)as(updated&Write&CommitTail).
assert(Room:w2n hp+56<dimword 64).
{ pose proof(proj2(table_heap_span _ _ _ _ Heap))as Limit.
change(w2n Yz)with 2952790016 in Limit.
change(dimword 64)with 18446744073709551616;lia. }
destruct(Ydd4 sum updated(strlit "r")hp word SumPtr Bound Width Room Write)as(Globals&Older).
destruct(evaluate_invariants _ _ _ _ Add)as(D1&_&E1&_).
destruct(evaluate_invariants _ _ _ _ Write)as(D2&_&E2&_).
destruct Heap as[Old Next Al Span Block Tx Dom Byte CopyKeep].
assert(Frame:table_heap_frame before updated hp(Yab hp(n2w 56))).
{ constructor.
- exact Old.
- unfold Yo;rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Next.
- exact Al.
- exact Span.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Block.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Tx.
- rewrite D2,D1;exact Dom.
- rewrite E2,E1;exact Byte.
- intros a Low;rewrite(Older a Low),(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyKeep a Low). }
assert(Names:globals updated=globals before|+(strlit "heap_ptr",ValWord(Yab hp(n2w 56)))).
{ rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact GlCopy. }
assert(HighFrame:forall a,scratchStart<=w2n a ->memory updated a=memory before a).
{ intros a High;rewrite(Ydd0 sum updated(strlit "r")hp word a SumPtr Bound Width ltac:(change(w2n hp+56<=w2n Yz);lia)High Write).
rewrite(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyHigh a High). }
assert(Updated:R updated).
{ apply(Carry before updated hp _(path_mapped _ _ _ _ Map AtCopy) (YQ _ _ _ _ Write(YQ _ _ _ _ Add(YQ _ _ _ _ Copy(path_mapped _ _ _ _ Map AtCopy))))Live Frame HighFrame);rewrite Names,FLOOKUP_UPDATE;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ AtAdd(seq_right_run _ _ _ _ Add))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ Write))as AtCommit.
destruct(YaD commit_receiver end_return updated finish ret eq_refl CommitTail)as(saved&Committed&Return).
apply Ypj in Return;subst finish.
destruct(Yc5 updated saved None(strlit "modify_state_commit")_ Committed)as(proc&locals' &result_shape&res&final&Entry&Call&Exit&_).
pose proof Entry as(argv&_&Look&_).
pose proof(Yaj updated _ _ _ _ _ _ _ _(YP _ _(proj1 Map)_ _ AtCommit)
(proj2(proj2 receiver_callees))Look)as ->.
assert(Entered:reached receiver_balance_suffix s commit(set_locals locals'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtCommit|apply seq_left_run]|eapply called_run;exact Entry]. }
refine(Same final _ _(Commit _ _ _ Entered(Same updated(set_locals locals'(dec_clock updated))eq_refl Updated)Call)).
exact Exit.
Qed.
End Receiver.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QagO QT QCZ QU QbLr Q7r QaD QQw QaN QQ Qa6 Qab Qe8 QdT Qah Q43 Qaf Qao QJ Qbu Qaa QN QdC Qaz Qbv Qam.
Open Scope N_scope.
Local Abbreviation move:= (Yi guestFn_move_ether).
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation getter:= (strlit "get_account").
Local Abbreviation recipient_args:= ([Var Local(strlit "recipient")]).
Local Example recipient_suffix_checked:prefix_target Ydcj[]move=Some receiver_balance_suffix/\
Ydcj receiver_balance_suffix=true/\YN receiver_balance_suffix getter recipient_args.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate.
Import QagP QbLp Qaiv Qaiu Qbo Qae Qad QcR Qfb QaU.
Import alignment.
Local Example move_writer_decls:FLOOKUP Yh(strlit "acct_copy")=Some([(strlit "a",One)],(Yi guestFn_acct_copy,One)) /\
FLOOKUP Yh(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)) /\
YeH(strlit "acct_copy")=true/\YeH(strlit "modify_state_commit")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QjF Qac.
Local Opaque Yh.
Theorem Yirh {F}(en t:state 64 F)(R:state 64 F->Prop)ret:mapped en ->R en ->
(forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v) ->
(forall u,R u ->exists hp,Yo u hp/\aligned 3 hp/\w2n hp<=w2n Yz) ->
(forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->R v) ->
(forall p args,YN p getter args ->YcF move en R p getter args) ->
(forall u v value,reached move en commit u ->R u ->evaluate(commit,u)=(Some(panSem.Return value),v) ->R v) ->evaluate(move,en)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros M Init Same Heap Carry Read Commit Run.
destruct recipient_suffix_checked as(Check&Mark&Call).
destruct(YgK _ _ _ _ Check move en en t ret(reached_root _ _)Run)as(s&last&Path&Found&_&Suffix).
assert(Live:R s).
{ refine(Ydcs en s receiver_balance_suffix R M Init Same _ _ Found(orb_true_intro _ _(or_intror Mark))).
- intros p Store x outcome y Site _ StoreRun Flow.
pose proof(fun pre At=>YddM en pre R M Init Same Read At)as Before.
destruct(YddN en x y p outcome M(fun pre At=>Heap _(Before pre At))Store Site StoreRun Flow)as(pre&hp&Entry&Gl&High&Frame).
apply(Carry pre y hp _(path_mapped _ _ _ _ M Entry) (YQ _ _ _ _ StoreRun(path_mapped _ _ _ _ M Site)) (Before _ Entry)Frame High);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros p f args Kind Here;unfold transfer_writer in Kind;repeat rewrite orb_true_iff in Kind.
destruct Kind as[[A|A]|A];apply bool_decide_spec in A;subst f;[exact(Read p args Here)| |].
all:intros x b ls rt r y Site Rx Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
+destruct(YcD x y _ args b ls rt r(proj1 Mx)(proj1(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yaj x _ _ _ _ _ _ _ _(proj1 Mx)(proj1 move_writer_decls)L)as ->.
set(u:=set_locals ls(dec_clock x))in*;assert(Ru:R u)by(exact(Same x u eq_refl eq_refl eq_refl Rx)).
destruct(Heap _ Ru)as(h&Ptr&Al&Max).
pose proof(Yfuw u y h v Mx Ptr Al Max Body)as Frame.
destruct(YdVq u y h v Mx Ptr Max Body)as(_&Span&Gl&Range).
assert(High:forall a,scratchStart<=w2n a ->memory y a=memory u a).
{ intros a A;apply Range;right;change(w2n Yz<=w2n a)in A;lia. }
apply(Carry u y h _ Mx(YQ _ _ _ _ Body Mx)Ru Frame High);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+destruct(YcD x y _ args b ls rt r(proj1 Mx)(proj2(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yaj x _ _ _ _ _ _ _ _(proj1 Mx)(proj1(proj2 move_writer_decls))L)as ->.
exact(Commit _ y v(YbN _ _ _ _ _ _ _ _ _ Site Here Enter)(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)Body). }
assert(End:R last).
{ refine(Receiver.Yirg s last R ret _ Heap Carry(path_mapped _ _ _ _ M Found)Live _ _ Suffix).
- intros u v E;exact(Same u v(f_equal(@Yy F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)).
- intros ls rt out v Enter Body;exact(Read _ _ Call s _ ls rt _ out Found Live Enter Body Logic.I).
- intros u out v At;exact(Commit u out v(Yn _ _ _ _ _ _ Found At)). }
destruct(YjU _ _ _ _ _ Path _ _ Suffix)as(done&Back&Frame);rewrite Run in Back;injection Back as<-.
exact(Same last t(f_equal(@Yy F)Frame)(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)End).
Qed.
End Qci0.
Module QMI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhH Qpp Qxf QoY QZ Qvv Qb8 Qac Qb9 Qn0 QN Qaq Qas Qkm QsS Qae Qcj QcF.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yh.
Import QcI QlS Qjp QeT QaI QaR.
Import Qn7 Qag Qa2 QU QmJ ProtectedGlobal Qaut QQ QY Qd6 Qan.
Import pan_commonProps.
Import Qchn QFP Qauw.
Import list.
Import Qcho Qchp Qbh QJ Qac Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QuN Qod Q7s QZ6 QaA Qar Qc0 QbF Qbo Qfm QaD.
Import Qxn.
Lemma live_placed_at_open(s t:S)bs hp top world item:table_heap_frame s t hp top ->w2n bs<=w2n hp ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->YaC s world item ->Ycf s world bs ->YaC t world item/\Ycf t world bs.
Proof.
intros Frame Bound W(h&Ptr&A&Cap&Low&Ready)Place.
pose proof(table_heap_before _ _ _ _ Frame)as H.
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(placed_cache_frame s t hp top hp bs world item Frame(N.le_refl _)W Ready Place Bound)as(New&Placed).
split;[|exact Placed].
destruct Frame as[Before After Align Bounds Bs Ts D B Keep].
exists top;refine(conj After(conj Align(conj(proj2 Bounds)(conj Low _)))).
refine(Yiz s t hp top world item Ready(proj1 Bounds)W D B _).
intros b len a Reg Cell;apply Keep.
pose proof(Yk3 s hp world item Low Ready b len Reg);unfold YB in Cell;lia.
Qed.
Theorem packet_cache_open(start s t:S)hp top bs pl rows n bo arr tx log buf msg fence first packet:table_heap_frame s t hp top ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->Ync s bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start s bs arr tx msg fence first packet ->Ync t bs pl rows n bo arr tx log buf msg fence first/\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros Frame W(world&item&Gaps&Place&Live&Journal&Group)
(w&q&owns&bytes&Region&MsgGap&Owned&End&Work&Placed&L&Gap&Apart&Tables).
pose proof Group as(h&_&_&_&Ptr&_&_&BT&TF&FM&MF&FH&_).
pose proof(table_heap_before _ _ _ _ Frame)as H.
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(live_placed_at_open s t bs hp top world item Frame ltac:(lia)W Live Place)as(New&P).
destruct(live_placed_at_open s t bs hp top w q Frame ltac:(lia)W L Placed)as(NewQ&PQ).
split.
- exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Ytw s t bs tx msg fence first _ hp top Group Frame))))).
- exists w,q,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj PQ(conj NewQ(conj Gap(conj Apart(Ytw s t bs tx msg fence first _ hp top Tables Frame)))))))).
Qed.
End QMI.
Module Qci1.
Import Qao.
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
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 QiG Qb2y QcN Qb30 QDp QTJ Qab Qac QZX Qb3p QWY QiL Qb3q QFQ QFt Qi5 Qtn QdB QbF QZ Qad.
Import panLang.
Import QZi Qbe Qew QCI QWn Qah Qbo QZ.
Import QKZ QiI Qb6 QcI QlS Qn7 QhH Qij Qse Qod QuN QfM Qcn Qag Qdz QbKy QqS QcF.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Opaque evaluate Yh guestAst.
Import Qchw QcGE Qic Q1W Qaj Qb8 QdX Qai QG.
Local Abbreviation move:=(Yi guestFn_move_ether).
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation opt:=(Yi guestFn_get_account_optional).
Section Transfer.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Theorem transfer_leaf_cache input ctxt s0 k lower p(s t:S)key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start p s ->lower<=clock t ->
((p=commit/\Ybt s log) \/ (p=getter/\wrapper_packet_origin start lower getter s msg packet)) ->mapped s ->Ya s(strlit "addr")key ->Yb6 20 owns key ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->YbO bs tx log bo arr floor ->commit_rows s tx fence ->evaluate(p,s)=(Some(panSem.Return ret),t) ->Live s ->commit_rows t tx fence/\Live t.
Proof.
intros D Start U P Root Time Kind M Addr(KeyFit&Query)Owned Room(BL&LB&BA&AT&AF)Rows Run((Tables&Catalog) & (w&item&Gaps&Place&Live0&Journal&Group) &
(u&q&other&bytes&Region&MsgGap&Own&End&Work&Placed&L&Gap&Apart&Extra)).
destruct(live_cache_unique s w item u q Live0 L)as(-> & ->).
set(X:=Ymu w item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
set(R:=fun b len=>owns b len \/X b len \/other b len).
assert(Full:Y7 s bs tx msg fence first R).
{ exact(Yij s bs tx msg fence first owns _ Tables(Yij s bs tx msg fence first X other Group Extra)). }
assert(Q:Yb6 20 R key).
{ split;[exact KeyFit|intros a A;destruct(Query a A)as(b&len&O&C);exists b,len;split;[now left|exact C]]. }
pose proof Live0 as(h&H&A&Max&Base&Ready).
pose proof Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Fit&_).
pose proof Ready as(_& (_&Slot) &_&Size&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
set(watch:=fun a=>w2n w<=w2n a/\exists b len,R b len/\YB b len a/\
~(w2n log<=w2n a<w2n log+YJ)).
assert(Sub:forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->R b len).
{ intros b len[B|(-> & ->)];[right;left;now left|now left]. }
assert(Cover:forall a,watch a ->exists b len,R b len/\YB b len a).
{ intros a(_&b&len&O&C&_);exists b,len;auto. }
assert(Post:commit_rows t tx fence/\
Ybs t bs pl rows n bo arr tx log buf ws dir floor msg fence first R packet(w2n stop-w2n packet) /\
forall a,watch a ->memory t a=memory s a).
{ destruct Kind as[(-> &J&Cap)|(-> &Origin)].
- exact(YfsP s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop R watch key ret
M Addr Q Sub Room(fun a Seen=>or_intror(Cover a Seen))ltac:(intros a(_&_&_&_&_&Outside);exact Outside)BL ltac:(lia)ltac:(lia)ltac:(lia)J Cap(conj Full Catalog)Rows Run).
- destruct Work as(Front&_&_&nib&Nib&Early).
assert(Order:Ybc start w)by(intros z Name;rewrite Nib in Name;injection Name as<-;exact Early).
subst start.
pose proof(transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop R watch s key w
D U P Order Front ltac:(lia)ltac:(lia)ltac:(lia)Origin Root(fun a Watch=>proj1 Watch)Sub Cover Addr Q)as Updates.
exact(transfer_read_frame getter w input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop R watch s t ret(or_intror(or_introl eq_refl))nonce_getter_checked D U P Order Front ltac:(lia)Origin Root Run Time Room Cover Sub(ex_intro _ key(conj Addr Q))Updates(conj Full Catalog)Rows). }
destruct Post as(Next& (New&Cat) &Keep).
split;[exact Next|].
pose proof New as(top&_&_&_&After&Al&Limit&_).
destruct(Yhw p s t(w2n h)ret(proj1 M)ltac:(destruct Kind as[(-> &_)|(-> &_)];reflexivity)ltac:(destruct Kind as[(-> &_)|(-> &_)];reflexivity)ltac:(destruct Kind as[(-> &_)|(-> &_)];reflexivity)
(ex_intro _ h(conj H(conj(N.le_refl _)Max)))Run)as(top' &Ptr&Grow&_).
unfold Yo in After;rewrite After in Ptr;injection Ptr as<-.
assert(Stable:Ycf t w bs).
{ exists lo,hi;split;[exact Min|].
apply(Yrr s t w bs lo hi(Yx item)Forest Eq Size).
intros a Low High;apply Keep;split;[lia|];exists(n2w 88),(w2n bs+80-88).
split;[right;left;left;apply Yki|].
unfold YB;change(w2n(n2w 88:word 64))with 88.
assert(88<=w2n w)by(change sourceBase with 2701131776 in Base;lia).
split;[split|];lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Cache:YaC t w item).
{ exists top;refine(conj After(conj Al(conj Limit(conj Base _)))).
refine(Yiz s t h top w item Ready Grow(Yar _ _(proj1 ws_pointer_after_init) (p,s) (proj1 M)ltac:(destruct Kind as[(-> &_)|(-> &_)];reflexivity)_ _ Run)Dom Byte _).
intros b len a Reg C;apply Keep;split.
{ destruct C as(Low&_);destruct Reg as[(-> & ->)|Seg];[lia|].
pose proof(YtY s h item(proj2(proj2(proj2(proj2 Ready))))b len Seg);lia. }
exists b,len.
split;[right;left;now right|split;[exact C|]].
unfold YB in C;destruct Reg as[(-> & ->)|Seg];[lia|].
destruct(Gap b len Seg);lia. }
split;[split;[exact(YdY t bs tx msg fence first R owns(fun _ _ O=>or_introl O)New)|exact Cat]|split].
+exists w,item;exact(conj Gaps(conj Stable(conj Cache(conj Journal(YdY t bs tx msg fence first R X(fun _ _ O=>or_intror(or_introl O))New))))).
+exists w,item,other,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Own(conj End(conj Work(conj Stable(conj Cache(conj Gap(conj Apart(YdY t bs tx msg fence first R other(fun _ _ O=>or_intror(or_intror O))New)))))))).
Qed.
End Transfer.
End Qci1.
Module Qci2.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qbo Qvd Q75 QaR QiG Qys QbP QQ QN QT Qgx QFP QQM Qeg Qap QZ QbD Qaq.
Open Scope N_scope.
Import QcN Qah QbM0 Qac QaV Qbu Qao QcR QJ Qaf Qaa Qfb QdT Qam Qab Qae Qad QU.
Import panProps.
Local Abbreviation move:=(Yi guestFn_move_ether).
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Example Yhqm:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",panLang.One)],(getter,panLang.One)) /\YeH(strlit "get_account")=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yh.
Import Qci0 QMI Qse QUv Qod QuN Qci QdG.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qci1 QbLq Q1Y QcGe Qdz QbKy Qic Qai QdB QlS QqS Qar QG.
Section Transfer.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Strong s:=(commit_rows s tx fence/\Live s).
Definition move_seed(s:S):=commit_rows s tx fence/\
exists sender recipient,Ya s(strlit "sender")sender/\Ya s(strlit "recipient")recipient/\
Yb6 20 owns sender/\Yb6 20 owns recipient.
Theorem transfer_seed_return input ctxt s0 k(en t:S)lower ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start move en ->wrapper_packet_origin start lower move en msg packet ->
(forall s,reached move en commit s ->Ybt s log) ->YbO bs tx log bo arr floor ->mapped en ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Live en ->move_seed en ->Live t.
Proof.
intros D Start U P Root Origin Journal Geo M Owned Room Run Cut Init(Rows&sender&recipient&Sender&Recipient&QS&QR).
set(R:=fun x:S=>exists y,mapped y/\Strong y/\Yy x=Yy y/\memaddrs x=memaddrs y/\be x=be y).
assert(Intro:forall x,mapped x ->Strong x ->R x)by(intros x Mx Px;exists x;auto).
assert(Heap:forall x,R x ->exists hp,Yo x hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yz).
{ intros x(y&My& (_& (Group&_) &_) &Data&_);destruct Group as(h&os&fs&ws0&Ptr&Al&Max&_).
exists h;split;[unfold Yo;rewrite(f_equal snd Data:globals x=globals y);exact Ptr|auto]. }
assert(Carry:forall u v hp top,mapped u ->Strong u ->table_heap_frame u v hp top ->FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->Strong v).
{ intros u v h top Mu(Initial&Ru&Cold&Cache)Frame W Names Ix.
split.
{ destruct Cold as(world&item&_&_&_&_&Tables).
exact(YOz u v bs tx msg fence first _ h top Tables(or_introl(Yki _ _ _ _ _ _ _ _ _ _ _))Frame Initial). }
split;[exact(YgM u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mu Ru Owned Room Frame Names Ix)|].
exact(packet_cache_open start u v h top bs pl rows n bo arr tx log buf msg fence first packet Frame W Cold Cache). }
assert(Extract:forall x,R x ->Strong x).
{ intros x(y&My&Py&Data&Dom&Byte).
destruct(Heap y(Intro y My Py))as(h&Ptr&Al&Max).
pose proof(f_equal snd Data:globals x=globals y)as G;pose proof(f_equal fst Data:memory x=memory y)as Mem.
apply(Carry y x h h My Py);[constructor;[exact Ptr|unfold Yo;now rewrite G|exact Al|lia|now rewrite G|now rewrite G|exact Dom|exact Byte|intros;now rewrite Mem]|now rewrite G|now rewrite G|now rewrite G]. }
assert(Same:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v).
{ intros u v Data Dom Byte(y&My&Py&D0&B&E);exists y;exact(conj My(conj Py(conj(eq_trans Data D0)(conj(eq_trans Dom B)(eq_trans Byte E))))). }
assert(Act:forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->R u ->R v).
{ intros b u v value Kind At Ex Ru;pose proof(Extract u Ru)as State.
pose proof(YaO _ _ _ _ At)as T;rewrite Run,Ex in T;cbn[snd]in T.
assert(Key:exists key,Ya u(strlit "addr")key/\Yb6 20 owns key).
{ destruct Kind as[->| ->].
- destruct(YRG en u sender recipient(proj1 M)At Sender Recipient)as[K|K];[exists sender|exists recipient];auto.
- destruct(YNd en u sender recipient(proj1 M)Sender Recipient At)as[K|K];[exists sender|exists recipient];auto. }
destruct Key as(key&Addr&Operand).
assert(Route:(b=commit/\Ybt u log) \/ (b=getter/\wrapper_packet_origin start lower getter u msg packet)).
{ destruct Kind as[->| ->];[right|left;exact(conj eq_refl(Journal _ At))].
destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier).
split;[reflexivity|exists o,ls,ret0].
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier At))))))). }
pose proof(transfer_leaf_cache start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k lower b u v key value D Start U P(Yn _ _ _ _ _ _ Root At)ltac:(lia)Route(path_mapped _ _ _ _ M At)Addr Operand Owned Room Geo(proj1 State)Ex(proj2 State))as End.
apply(Intro v(YQ _ _ _ _ Ex(path_mapped _ _ _ _ M At)));exact End. }
apply(fun Rt=>proj2(Extract t Rt));refine(Yirh en t R ret M(Intro en M(conj Rows Init))Same Heap _ _ _ Run).
- intros u v h top Mu Mv Ru Frame High W A I;exact(Intro v Mv(Carry u v h top Mu(Extract u Ru)Frame W A I)).
- intros site args Here x body ls rt r y At Rx Enter Body Flow;pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YcD x y _ args body ls rt r C(proj2 Yhqm)Enter Body Flow)as(value& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yaj x _ _ _ _ _ _ _ _ C(proj1 Yhqm)L)as ->.
exact(Act getter _ y value(or_introl eq_refl)(YbN _ _ _ _ _ _ _ _ _ At Here Enter)Body(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)).
- intros u v value At Ru Body;exact(Act commit u v value(or_intror eq_refl)At Body Ru).
Qed.
Definition move_seeds(p:S)lower:=forall site x args ls rt v y,reached prologue p site x ->YN site(strlit "move_ether")args ->QJ.entry_call x(strlit "move_ether")args move ls rt ->reached prologue p move(set_locals ls(dec_clock x)) ->evaluate(move,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->lower<=clock y ->Live(set_locals ls(dec_clock x)) ->move_seed(set_locals ls(dec_clock x)).
Lemma move_writer_from_seeds input ctxt s0 k(p:S)lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start prologue p ->wrapper_packet_origin start lower prologue p msg packet ->
(forall s,reached prologue p commit s ->Ybt s log) ->YbO bs tx log bo arr floor ->mapped p ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->move_seeds p lower ->YTk Live p lower(strlit "move_ether").
Proof.
intros D Start U P Root Origin Journal Geo Mp Owned Room Sites site x args b ls rt r y At Here Enter Visit Run Flow Time Init.
pose proof(YP _ _(proj1 Mp)_ _ At)as C.
assert(B:b=move)by(rewrite(Qci.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(YcD x y(strlit "move_ether")args move ls rt r C ltac:(vm_compute;reflexivity)Enter Run Flow)as(value& ->).
assert(O:wrapper_packet_origin start lower move(set_locals ls(dec_clock x))msg packet).
{ destruct Origin as(o&ls0&ret0&V&E&Ex0&C0&N&Hp&Earlier).
exists o,ls0,ret0;exact(conj V(conj E(conj Ex0(conj C0(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier Visit))))))). }
exact(transfer_seed_return input ctxt s0 k _ _ lower value D Start U P(Yn _ _ _ _ _ _ Root Visit)O(fun s Path=>Journal s(Yn _ _ _ _ _ _ Visit Path))Geo(path_mapped _ _ _ _ Mp Visit)Owned Room Run Time Init(Sites site x args ls rt value y At Here Enter Visit Run Time Init)).
Qed.
End Transfer.
End Qci2.
Module QCK.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics.
Import panProps.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import QaA Qgf Qar QY QT Qc7 Qdz QbFB QbAt QcGT QcR QbF QjA Qan QZ Qap QcGg QcGi QjW Qak Qbg QaF Qaj QaD QbG QaU QQ Qfb Qno Qab Qai Qbl QdB Qbs QdT QdG Q4w Qaf Qao QJ QcGd Qac QCY Qchy Qchz QZi QcN QiL QbAS Qic QcGe QcGf QYG Qaa QN Qaq QG Qae Qbo QjG Qam QbAR QdX Qcu.
Open Scope N_scope.
Local Abbreviation move:=(Yi guestFn_move_ether).
Import Parameters.
Import Qse Qci2 Qod QqS QbKy QlS QaA QaR Qac.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yh guestAst.
Definition transfer_fields(s:S)msg tx fence frame owns:=commit_rows s tx fence/\Yj s frame 112=Word msg/\
(exists src,Yj s msg 16=Word src/\Yb6 20 owns src) /\
(exists dst,Yj s msg 32=Word dst/\Yb6 20 owns dst).
Section Transfer.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Lemma transfer_fields_move(p:S)child lower:mapped p ->YF p child ->YH child ->Live p ->transfer_fields p msg tx fence child owns ->move_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p lower.
Proof.
intros Mp Ap Fr(RegP& (world&item&_&_&_&_&Tables) &_) (Rows&LinkP& (src&From&QS) &dst&Dst&QD)site x args ls rt v y Caller Here Enter At Run Time Init.
assert(Dp:memaddrs p(child+n2w 112)%w)by(exact(Ycg p child 112 Mp Fr ltac:(lia)eq_refl)).
destruct(Yhqp p x site args move ls rt child msg src dst Mp Caller Here Ap Dp LinkP From Dst Enter)as(_&Sender&Recipient).
set(en:=set_locals ls(dec_clock x)).
split;[|exists src,dst;auto].
pose proof(proj1 RegP)as(h&old&fresh&warm&Ptr&Al&Max&_).
pose proof(YdcZ p x site args(proj1 Mp)Caller Here)as Data.
pose proof(f_equal snd Data:globals en=globals p)as G.
assert(F:table_heap_frame p en h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite G|exact Al|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|exact(eq_trans(proj2(path_mapped _ _ _ _ Mp At))(eq_sym(proj2 Mp)))|exact(reached_byte_order _ _ _ _ At)|].
intros a _;exact(f_equal(fun m=>m a)(f_equal fst Data:memory en=memory p)). }
exact(YOz p en bs tx msg fence first _ h h Tables(or_introl(Yki _ _ _ _ _ _ _ _ _ _ _))F Rows).
Qed.
Lemma transfer_fields_launch(post launch p:S)hp child:Live post ->table_heap_frame post launch hp hp ->Yl p=Yl launch ->Yj p child 112=Yj post child 112 ->transfer_fields post msg tx fence child owns ->transfer_fields p msg tx fence child owns.
Proof.
intros(_& (world&item&_&_&_&_&Tables) &_)HF Eq Link(Rows&Msg& (src&From&QS) &dst&Dst&QD).
pose proof Tables as(h&_&_&_&Ptr&_&_&_&_&_&MF&FH&_).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ HF))as E;injection E as ->.
split.
- change(commit_rows(Yl p)tx fence);rewrite Eq.
exact(YOz post launch bs tx msg fence first _ hp hp Tables(or_introl(Yki _ _ _ _ _ _ _ _ _ _ _))HF Rows).
- split;[exact(eq_trans Link Msg)|].
assert(Keep:forall off,off<=32 ->Yj p msg off=Yj post msg off).
{ intros off Bound;rewrite(f_equal(fun z=>Yj z msg off)Eq:Yj p msg off=Yj launch msg off).
unfold Yj;apply(table_older_words _ _ _ _ HF);rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exists src;rewrite Keep by lia|exists dst;rewrite Keep by lia];auto.
Qed.
End Transfer.
End QCK.
Module Qci3.
Import QaW Qa9 Qaq Qas QaQ QU Qae Qtn QTJ Qb9 Qbq Qcj QbA Qa3 QcGe.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics.
Import panProps.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import QaA Qgf Qar QY QT Qc7 Qdz QbFB QbAt QcGT QcR QbF QjA Qan QZ Qap QcGg QcGi QjW Qak Qbg QaF Qaj QaD QbG QaU QQ Qfb Qno Qab Qai Qbl QdB Qbs QdT QdG Q4w Qaf Qao QJ QcGd Qac QCY Qchy Qchz QZi QcN QiL QbAS Qic QcGe QcGf QYG Qaa QN Qaq QG Qae Qbo QjG Qam QbAR QdX Qcu.
Open Scope N_scope.
Local Abbreviation move:=(Yi guestFn_move_ether).
Import Parameters.
Import Qse Qci2 Qod QqS QbKy QlS QaA QaR Qac.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yh guestAst.
Import QcGe Qb3o QCK QcGl.
Lemma Yiri(s t:S)bs tx msg fence first owns h top i:Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->Yo s h ->Yo t top ->w2n h<=w2n top ->i<=168 ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,w2n a+8<=w2n h ->a<>(msg+n2w i)%w ->memory t a=memory s a) ->commit_rows s tx fence ->commit_rows t tx fence.
Proof.
intros R Own Ptr Top Span Off D B Ts Keep(Storage&bound&Hb&Seed).
destruct R as(h0&os&fs&ws&H&_&_&Bt&Tf&Fm&Mf&First&_&_&_&Tx&_&Gr&_).
unfold Yo in Ptr,H,Hb;rewrite Ptr in H,Hb;injection H as<-;injection Hb as<-.
assert(Address:w2n(msg+n2w i)%w=w2n msg+i)by(rewrite Yq by(pose proof(w2n_lt h);lia);reflexivity).
split.
{ refine(YDo s t tx fence Storage D Ts _);intros;apply Keep;[lia|intros E;apply(f_equal w2n)in E;lia]. }
exists top;split;[exact Top|refine(Yhqq t tx h top _ Span)].
apply(YU0 s t tx h Seed D B).
- unfold Yj;apply Keep;[|intros E;apply(f_equal w2n)in E];repeat rewrite Yq in*by(pose proof(w2n_lt h);lia);lia.
- intros r Cell Ready b len a Seg[Lo Hi].
assert(Member:List.In YvG tx_rows)by(unfold YvG,tx_rows;cbn[List.In];tauto).
destruct(Ybn s tx _ fs _ Tx Member)as(xs&q&ys&Eq& (_&Field) &_).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq&Apart).
assert(Same:q=r).
{ apply(Ya8 s h h q r Rq(YaQ s h r Ready)).
change(Yj s tx 16=Word(Yx q))in Field;congruence. }
subst q;pose proof(Apart _ _ _ _ Own Seg)as Separation.
destruct(Yde s h r b len Ready Seg)as(L&H).
apply Keep;[lia|intros E;apply(f_equal w2n)in E;destruct Separation;lia].
Qed.
Theorem Yu8(s t:S)bs tx msg fence first owns h top i frame(reg:word 64->N->Prop):Y7 s bs tx msg fence first reg ->reg fence(w2n first-w2n fence) ->Yo s h ->Yo t top ->w2n h<=w2n top ->i<=168 ->i<>16 ->i<>32 ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,w2n a+8<=w2n h ->a<>(msg+n2w i)%w ->memory t a=memory s a) ->Yj t frame 112=Yj s frame 112 ->transfer_fields s msg tx fence frame owns ->transfer_fields t msg tx fence frame owns.
Proof.
intros R Own Ptr Top Span Off S16 S32 D B Ts Keep Link(Q&L&Src&Dst).
split;[exact(Yiri s t bs tx msg fence first reg h top i R Own Ptr Top Span Off D B Ts Keep Q)|].
destruct R as(h0&os&fs&ws&H&_&_&Bt&Tf&Fm&Mf&First&_).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
assert(Eq:forall j,j<=168 ->j<>i ->Yj t msg j=Yj s msg j).
{ intros j Range Diff;unfold Yj;apply Keep;[|intros E;apply(f_equal w2n)in E];repeat rewrite Yq in*by(pose proof(w2n_lt h);lia);lia. }
rewrite Link,(Eq 16 ltac:(lia)ltac:(lia)),(Eq 32 ltac:(lia)ltac:(lia));auto.
Qed.
End Qci3.
