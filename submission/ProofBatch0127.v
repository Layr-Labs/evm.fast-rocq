From Candidate Require Import ProofBatch0000 ProofBatch0007 ProofBatch0074 ProofBatch0036 ProofBatch0026 ProofBatch0002 ProofBatch0045 ProofBatch0035 ProofBatch0054 ProofBatch0003 ProofBatch0023 ProofBatch0018 ProofBatch0006 ProofBatch0024 ProofBatch0057 ProofBatch0021 ProofBatch0041 ProofBatch0028 ProofBatch0040 ProofBatch0012 ProofBatch0025 ProofBatch0037 ProofBatch0013 ProofBatch0039 ProofBatch0044 ProofBatch0056 ProofBatch0046 ProofBatch0001 ProofBatch0034 ProofBatch0011 ProofBatch0010 ProofBatch0022 ProofBatch0005 ProofBatch0029 ProofBatch0014 ProofBatch0055 ProofBatch0038 ProofBatch0009 ProofBatch0004 ProofBatch0043 ProofBatch0063 ProofBatch0091 ProofBatch0064 ProofBatch0067 ProofBatch0066 ProofBatch0058 ProofBatch0089 ProofBatch0084 ProofBatch0082 ProofBatch0078 ProofBatch0062 ProofBatch0081 ProofBatch0077 ProofBatch0123 ProofBatch0122 ProofBatch0092 ProofBatch0090 ProofBatch0124 ProofBatch0047 ProofBatch0093 ProofBatch0106 ProofBatch0083 ProofBatch0085 ProofBatch0051 ProofBatch0065 ProofBatch0073 ProofBatch0052 ProofBatch0120 ProofBatch0126 ProofBatch0087 ProofBatch0061 ProofBatch0086 ProofBatch0116 ProofBatch0020 ProofBatch0076 ProofBatch0095 ProofBatch0059 ProofBatch0072 ProofBatch0080 ProofBatch0119 ProofBatch0113 ProofBatch0094 ProofBatch0125 ProofBatch0070 ProofBatch0104 ProofBatch0103 ProofBatch0019 ProofBatch0088 ProofBatch0069 ProofBatch0053 ProofBatch0100 ProofBatch0101 ProofBatch0102 ProofBatch0098 ProofBatch0049 ProofBatch0097 ProofBatch0099 ProofBatch0096 ProofBatch0121 ProofBatch0071 ProofBatch0112 ProofBatch0111 ProofBatch0068 ProofBatch0075 ProofBatch0060 ProofBatch0114 ProofBatch0118 ProofBatch0108 ProofBatch0105.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation Challenge NatE Observations SubmissionModel.
From InitE.Guest Require Ast HostMemory.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list extra.
From Galette.HOL.src.list.src.list Require extra.
From Stdlib Require Lia.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
Module QcUT.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QQ QN QJ QazN QBc Qga QVq QQB Qa9d Qq5 QZ Qcc QlP QaL QaG Qbn Qbu QaF Qak Qbl Qap ProtectedGlobal Qag QY QU Qab QadO QbD QbX Qac.
Open Scope N_scope.
Local Opaque evaluate Yh YaI.
Lemma YiSE {F}(en:state 64 F)ev rec a:Yjo ev rec[] ->scratchStart<=w2n rec ->List.In a(YbOE ev rec) ->scratchStart<=w2n a/\forall i,List.In i[48;56;80] ->a<>(ev+n2w i)%w.
Proof.
intros((Floor&Roof&Align) &Gap&Tail)Low InA.
change(w2n ev+280<=2965299200)in Roof.
destruct InA as[<-|[<-|[<-|[]]]];split.
all:try(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
all:intros i[<-|[<-|[<-|[]]]]E;apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem YiSF {F}(en:state 64 F)ev rec msg cap:mapped en ->Yjo ev rec[] ->scratchStart<=w2n rec ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->forall q,Yec3 q=true ->Yd0 YaI en(fun s=>root_credit s ev rec cap)q.
Proof.
intros M Geo Low Ev Link Ext q Mark;pose proof(proj1 M)as C.
destruct q;cbn[Yec3]in Mark;try discriminate Mark.
intros s r t At Live Run Flow;pose proof(YKn _ _ _ _ _ Run Flow)as ->.
destruct(YcLq _ _ s t Run)as(dst&v&m&Dest&V&_).
pose proof(proj2(Ybl s t _ _ Run))as Gl.
apply(YbOF s t ev rec cap Live);try(now rewrite Gl).
intros a InA;destruct(YiSE en ev rec a Geo Low InA)as(Floor&Apart).
unfold YbRL in Mark;apply orb_true_iff in Mark as[Msg|Frm].
- destruct(YKz YWr Yob dispatch_writer_exclusion YaI
FEMPTY dispatch_message_shapes en s _ _ C ltac:(intros k sh Bad;discriminate Bad)At Msg v V)as(w& ->).
apply(proj2(proj2(YbK s t _ _ dst w Dest V Run))).
exact(proj1(YbRC en s ev msg a _ _ dst(ValWord w)C Ev(Ycg en ev 112 M(proj1 Geo)ltac:(lia)eq_refl)Link Ext Floor At Msg Dest V)).
- destruct(YKz Y27 Yob dispatch_frame_nested YaI
FEMPTY dispatch_frame_shapes en s _ _ C ltac:(intros k sh Bad;discriminate Bad)At Frm v V)as(w& ->).
apply(proj2(proj2(YbK s t _ _ dst w Dest V Run))).
destruct(YbRH _ _ Frm)as(i&Inside&Da);rewrite Da in Dest.
pose proof(proj2(Yal _ _(proj1 active_writer_table)_ _ _ _ C dispatch_keeps_ev At))as Same.
change(eval s(Yfs(strlit "ev")i)=Some(ValWord dst))in Dest.
rewrite(YdC s _ ev i(eq_trans Same Ev))in Dest;injection Dest as<-.
apply Apart;cbn in Inside|-*;tauto.
Qed.
End QcUT.
Module QcUU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qag Qc7 QVN Qdj Qno Qg2 Qaf QaF3 Qao QJ QN QG.
Open Scope N_scope.
Local Definition YiSG:=strlit "cur_cont".
Local Definition YiSH:=enabled(YFr YiSG).
Local Example depth_record_frame_checked:forallb(entry_ok YiSG YiSH)(functions guestAst)=true/\
keeps_key YiSG YiSH YaY=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YiSI {F}(start entry caller:state 64 F)site args:code start=Yh ->reached QG.entry_call start YaY entry ->reached YaY entry site caller ->YN site(strlit "compute_jumpdests")args ->Ybpe(globals caller).
Proof.
intros Code At LocalVisit Here.
pose proof(YP _ _ Code _ _ At)as EntryCode.
destruct(YE9 start entry Code At)as(_&rec&Current&Cap).
destruct depth_record_frame_checked as(Table&Body).
pose proof(proj2(Yal YiSG YiSH Table YaY entry _ _
EntryCode Body LocalVisit))as Same.
assert(Observe:YbqB site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
unfold YiSG in Same.
exists rec;split;[now rewrite Same|].
exact(YbqG entry caller(w2n rec)site EntryCode Cap LocalVisit Observe).
Qed.
End QcUU.
Module QcUV.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem panProps.
Import QcUU Qa5t QaEx QaAa Qkx QwG QqJ QZ Qap Qdd QbV Qa9d Qq5 QQ Qbl QJ QN Qac Qab QG Qdj Qga Qaa Qao Qbu Qno Qc7.
Open Scope N_scope.
Local Opaque evaluate Yh.
Theorem YiSJ {F}(start depth en:state 64 F)ev rec cap:mapped start ->reached QG.entry_call start YaY depth ->reached YaY depth YaI en ->Yjo ev rec[] ->forall site args,YN site(strlit "compute_jumpdests")args ->YcF YaI en(fun s=>root_credit s ev rec cap)site(strlit "compute_jumpdests")args.
Proof.
intros M Depth Inside Geo site args Here s b ls rt r t At Live Enter Run Flow.
pose proof(Yn _ _ _ _ _ _ Inside At)as Visit.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Depth Visit))as Ms.
destruct(YiSI start depth s site args(proj1 M)Depth Visit Here)as(actual&Cur&fp&sp&Fp&Sp&Range).
rewrite(proj1(proj2(proj1 Live)))in Cur;injection Cur as<-.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;destruct Enter as(vs&_&Look&_);rewrite(proj1 Ms)in Look.
exfalso;exact(Ynd 6 _ bitmap_no_error _ _ _ _ Look(set_locals ls(dec_clock s))t ex(proj1 Ms)Run). }
destruct(YbUw s t args b ls rt v Ms Enter Run)as(len& -> &Len&Fit).
destruct(Y2X(set_locals ls(dec_clock s))t len fp sp v(proj1 Ms)Len Fit Fp Sp(proj1 Range)Run)as(bm&_&_&End&Globals&Keep).
apply(YbOF s t ev rec cap Live).
- rewrite Globals,FLOOKUP_UPDATE;reflexivity.
- rewrite Globals,FLOOKUP_UPDATE;reflexivity.
- intros a Cases;apply Keep;right.
destruct Geo as((_&Roof&_) &Gap&_);change(w2n ev+280<=2965299200)in Roof.
destruct Range as[Order Limit];destruct Cases as[<-|[<-|[<-|[]]]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcUV.
Module QcUW.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qcw Qc8 Qch Qai Qau Qdj QG QJ QN QQ Qax.
Open Scope N_scope.
Definition YiSK(p:prog 64):=match p with|Seq panLang.Skip(Dec m One _(Dec t One _ _))=>bool_decide(m=strlit "msg") &&bool_decide(t=strlit "te")
|_=>false end.
Theorem YiSL {F}(start en:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YaY en ->lower<=clock en ->Y8 en.
Proof.
intros M B U P At Cut.
refine(YkO YiSK start en YaY lower _ _ _ _ _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- intros[];reflexivity.
- intros[]tail;reflexivity.
Qed.
End QcUW.
Module QcUX.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QcUT QazN QBc Qga Qn3 QaA3 QaA5 Qq5 Qa9d Q89 Qab Qbl Qcc QJ Qac Qaa QT QN QazL Qbu QQ QG Qbn QY QbX Qaf Qao Qax.
Open Scope N_scope.
Definition YiSM f:=Ymw f&& (YbQ1 f||YbRK f||YbRI f).
Local Opaque evaluate Yh YaI.
End QcUX.
Module QcUY.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QcUT QazN QBc Qga Qn3 QaA3 QaA5 Qq5 Qa9d Q89 Qab Qbl Qcc QJ Qac Qaa QT QN QazL Qbu QQ QG Qbn QY QbX Qao Qaf Qax.
Open Scope N_scope.
Import QcUX QrE QJx Qt4 QgI QA0 QdN Qbe QcD QcP Qao Qaf.
Definition YiSN(p:prog 64):=Ylr p||Yec3 p.
Definition YiSO(p:prog 64):=match p with|Call _ f _|DecCall _ _ f _ _=>YbeV p f|_=>true end.
Example funding_dispatch_plan:YeN YiSN YiSM YaI=true/\
List.forallb YiSO(invariant_sites YiSN YaI)=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yh YaI.
Definition YiSP {F}(en:state 64 F)ev rec cap:=forall site f args,List.In site(invariant_sites YiSN YaI) ->YN site f args ->YbeX f=true ->f<>strlit "compute_jumpdests" ->Ymw f=true ->YcF YaI en(fun s=>root_credit s ev rec cap)site f args.
Theorem YiSQ {F}(start en:state 64 F)ev rec msg cap:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaI en ->Yjo ev rec[] ->scratchStart<=w2n rec ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->YiSP en ev rec cap ->
(forall site args,List.In site(invariant_sites YiSN YaI) ->YN site(strlit "compute_jumpdests")args ->YcF YaI en(fun s=>root_credit s ev rec cap)site(strlit "compute_jumpdests")args) ->Yd0 YaI en(fun s=>root_credit s ev rec cap)YaI.
Proof.
intros M Base Root Geo Low Ev Link Ext Writes Bitmap.
pose proof(path_mapped _ _ _ _ M Root)as Me.
apply(YbPr YaI en _(fun x y=>YyX x y ev rec cap)YiSN YiSM YaI(proj1 funding_dispatch_plan)).
- intros site I Q;apply orb_true_iff in Q as[Pure|Store].
+exact(YbPz YaI en site ev rec cap(proj1 Me)Pure).
+exact(YiSF en ev rec msg cap Me Geo Low Ev Link Ext site Store).
- intros site f args I Allow Here;apply Bool.andb_true_iff in Allow as(Active&Cases).
destruct(YbQ1 f)eqn:Fee.
+unfold YbQ1 in Fee;apply orb_true_iff in Fee as[Fee|Fee];apply bool_decide_spec in Fee;subst f.
*exact(YbPl YaI en site args ev rec cap Me Geo).
*exact(YbPo YaI en site args ev rec cap Me Geo).
+destruct(decide(f=strlit "compute_jumpdests"))as[->|NonBitmap];[exact(Bitmap site args I Here)|].
destruct(YbeX f)eqn:Remaining;[exact(Writes site f args I Here Remaining NonBitmap Active)|].
apply(YbOG YaI en site f args ev rec cap(proj1 Me)Active).
intros s b ls rt At Enter a InA;destruct(YbRK f)eqn:Read.
*pose proof(YP _ _(proj1 Me)_ _ At)as C.
pose proof(Yer Y0W YbRK dispatch_readers_closed s f args b ls rt C Enter Read)as No.
split;intros e v st dst;[intros value R|intro R];pose proof(YaU Y0W YbRK dispatch_readers_closed _(set_locals ls(dec_clock s))_ st C No R)as Bad;discriminate Bad.
*destruct(decide(f=strlit "memcpy"))as[->|Different].
-- assert(Check:YiSO site=true)by(exact(proj1(forallb_forall _ _) (proj2 funding_dispatch_plan)site I)).
assert(Copy:YbeP site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];exact Check. }
apply YbeW in Copy;subst site;destruct Here as(_&Eq);change(YbeN=args)in Eq;subst args.
exact(YbeT start s b ls rt a M Base(Yn _ _ _ _ _ _ Root At)Enter(proj1(YiSE en ev rec a Geo Low InA))).
-- destruct(YbRQ f Cases)as[Fee'|Data].
++change(YbQ1 f=true)in Fee';congruence.
++pose proof(YbeY f Data Different);congruence.
Qed.
End QcUY.
Module QcUZ.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qau QcUT QcUW QcUY QZp QaMq Qi0 QaF3 QVN QaF6 Qno Qc7 QJx QQv Qdj Qga Qbl Qa9d Qq5 Qch Qc8 Qab QZ Qac QQ QG QN QJ Qbu Qao Qaa Qaf Qaj Qav Qcc Qag.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst YaI.
Lemma YiSR f:YbeX f=true ->f<>strlit "compute_jumpdests" ->List.In f YbeZ.
Proof.
unfold YbeX;rewrite existsb_exists;intros(g&In&E)Other;apply bool_decide_spec in E;subst g.
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];cbn;tauto.
Qed.
Theorem YiSS input ctxt s0 k depth en ev rec cap:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Y8 depth ->reached QG.entry_call start YaY depth ->reached YaY depth YaI en ->FLOOKUP(globals depth)(strlit "cur_cont")=Some(ValWord rec) ->Yjo ev rec[] ->scratchStart<=w2n rec ->
(forall a,List.In a(YbOE ev rec) ->Yd7M en a) ->YiSP en ev rec cap.
Proof.
intros D start Arena Depth Body Ptr Geo Low Tables.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(Qav.Yae _ _ _ D)as Base.
pose proof(YP _ _(proj1 M)_ _ Depth)as C.
pose proof(Yn _ _ _ _ _ _ Depth Body)as Root.
destruct(YE9 start depth(proj1 M)Depth)as(_&actual&Current&Init).
rewrite Ptr in Current;injection Current as<-.
intros site f args I Here Class NotBitmap Active s b ls rt r t At Live Enter Run Flow.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root At))as Cs.
assert(G:forall key,List.forallb(entry_ok key Ymw)(functions guestAst)=true ->FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key Keys;exact(Yar _ _ Keys(b,set_locals ls(dec_clock s))Cs(YAn _ _ Keys _ _ _ _ _ _ Cs Enter Active)r t Run). }
apply(YbOF s t ev rec cap Live(G _(proj1 active_writer_table)) (G _(proj2 active_writer_table))).
intros a InA;assert(Above:w2n rec<=w2n a).
{ destruct Geo as((_&Roof&_) &Gap&_);change(w2n ev+280<=2965299200)in Roof;destruct InA as[<-|[<-|[<-|[]]]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Order:Yge en a).
{ intros p u Seen Mark;pose proof(Yn _ _ _ _ _ _ Body Seen)as Hit.
destruct(YbqG depth u(w2n rec)p C Init Hit Mark)as(fp&sp&Fp&Sp&Bound).
split;[exists fp,sp;repeat split;try assumption;lia|exact(YbqM start depth u p M Base Depth Arena Hit Mark)]. }
exact(Yd7N input ctxt s0 k en a(memory s a)D Root ltac:(lia)Order(Tables a InA)site f args(YiSR f Class NotBitmap)Here s b ls rt r t At eq_refl Enter Run Flow).
Qed.
End QcUZ.
Module QcUa.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QcUZ QcUY QZp Qc6 Qae QG QT QN QJ Qao Qdj Qga Qq5 QQ Qch QJm Qaj Qav QoL Qa9d.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition YiST {F}(en:state 64 F) (ev rec:word 64):Prop:=forall a,List.In a(YbOE ev rec) ->Yd7M en a.
End QcUa.
Module QcUb.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QcUT QQB QaA5 Qbl Qa9d Qq5 Qbu Qah QQ QT QdN Qn3 Q89 QgI Qdj QN QJ Qac Qab QZ Qak QaG QaL Qdd QcY Q9h Qaf Qam QY QU Qbe QcD.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YiSU {F}(en:state 64 F)ev rec msg cap:mapped en ->Yjo ev rec[] ->scratchStart<=w2n rec ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->
(forall site f args,YDt f=true ->Qao.YN site f args ->YcF YaY en(fun s=>root_credit s ev rec cap)site f args) ->Yd0 YaY en(fun s=>root_credit s ev rec cap)YaY.
Proof.
intros M Geo Low Ev Link Ext Helpers.
refine(Yyp YaY en _(fun s t=>YyX s t ev rec cap)YZh YbQc _ _ YaY direct_prepare_plan).
- intros p H;apply orb_true_iff in H as[Pure|Store];[exact(YbPz _ _ _ _ _ _(proj1 M)Pure)|].
destruct(YbQb _ Store)as[->|[->| ->]].
+intros s r t At Live Run Flow;pose proof(YKn _ _ _ _ _ Run Flow)as ->.
pose proof(proj2(Ybl s t _ _ Run))as Gl.
apply(YbOF s t ev rec cap Live);try(now rewrite Gl).
intros a InA;destruct Geo as((_&Roof&_) &Gap&_);change(w2n ev+280<=2965299200)in Roof.
refine(Yr6 s t _ _ _(w2n ev+200) (path_mapped _ _ _ _ M At)
(YdC s _ ev 200(proj1(proj1 Live)))_ Run a _).
*rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*destruct InA as[<-|[<-|[<-|[]]]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+exact(YbPq YaY en ev rec cap Geo).
+intros s r t At Live Run Flow;pose proof(YKn _ _ _ _ _ Run Flow)as ->.
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(YboX en s ev msg(proj1 M)Ev(Ycg en ev 112 M(proj1 Geo)ltac:(lia)eq_refl)Link At)as LocalMsg.
destruct(Yj s ev 72)as[w]eqn:Read.
pose proof(YeI s ev 72 w(proj1(proj1 Live)) (Ycg s ev 72 Ms(proj1 Geo)ltac:(lia)eq_refl)Read)as Value.
destruct(YbK s t _ _ _ _(Ybe s _ msg(n2w 48)LocalMsg)Value Run)as(_&_&Keep).
pose proof(proj2(Ybl s t _ _ Run))as Gl;apply(YbOF s t ev rec cap Live);try(now rewrite Gl).
intros a InA;apply Keep;intro Eq;pose proof(proj1(YiSE en ev rec a Geo Low InA))as Floor.
subst a;rewrite Yq in Floor by(unfold scratchStart in Ext;change(dimword 64)with 18446744073709551616;lia);lia.
- intros site f args H Here;apply orb_true_iff in H as[Help|Read];[exact(Helpers site f args Help Here)|].
apply bool_decide_spec in Read;subst f;intros s b ls rt r z At Fund(vs&_&Lookup&_)Run Flow.
pose proof(YP _ _(proj1 M)_ _ At)as Cs.
assert(Fn:FLOOKUP Yh(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(Yi guestFn_frame_state_gas_used,One)))by(vm_compute;reflexivity).
pose proof(Yaj s _ _ _ _ _ _ _ _ Cs Fn Lookup)as ->.
exact(YyX s z ev rec cap(Ydq _(@Yhb F)
(Yi guestFn_frame_state_gas_used)eq_refl(set_locals ls(dec_clock s))z r Cs Run)Fund).
Qed.
End QcUb.
Module QcUc.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qn3 QaA3 QaA5 Qq5 Qa9d Qbl Qcc QJ Qac Qaa Qaf QN QT Qbu QQ Qao Q89 QgI QdN QJs Qam.
Open Scope N_scope.
Section Calls.
Variable spatial:funname->bool.
Variable writer_depth:nat.
Fixpoint funding_call_check(n:nat)(f:funname):bool:=if YbQ1 f then true else if Ymw f&&bounded_writers spatial writer_depth f then true else
match n with O=>false|S k=>match FLOOKUP Yh f with|Some(_,(body,_))=>YeN Ylr(funding_call_check k)body|None=>false end end.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64)(cap:N).
Hypothesis M:mapped start.
Hypothesis Geo:Yjo ev rec[].
Hypothesis Writers:forall site s f args b ls rt,reached root start site s ->YN site f args ->spatial f=true ->QJ.entry_call s f args b ls rt ->YbPy b(set_locals ls(dec_clock s))ev rec.
Local Opaque evaluate Yh guestAst.
End Calls.
End QcUc.
Module QcUd.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QcUT QQB QaA5 Qbl Qa9d Qq5 Qbu Qah QQ QT QdN Qn3 Q89 QgI Qdj QN QJ Qac Qab QZ Qak QaG QaL Qdd QcY Q9h Qaf Qam QY QU Qbe QcD.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import SourceSemantics.
Import QcUV QcUZ QcUa QcUY QcUb Qa9d QbX QoL QaA7 QqG QKd Qga QaF QQ QG Qac Qab Qaa Qaj Qav QbY Qao Qch Qc8 QcUc QCM QtK Qvr Q1p Qbt Qcc Qag QDU.
Definition YiSV f:=Yboy f||bool_decide(f=strlit "acct_new") ||bool_decide(f=strlit "sk_make").
Definition YiSW(p:prog 64):=match p with StoreByte a e=>Ybov a e|_=>false end.
Definition YiSX p:=Ylr p||YiSW p||copy_mark p.
End QcUd.
Module QcUe.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QiY QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN Qbf QDG QB7 Q50 QrL QZ.
Definition YiSY {F}(s:state 64 F)msg:=Ybj s msg 40<=16777216 \/Yj s msg 40=panSem.Word(n2w 30000000).
Import Quk QUr Qw3 Qai QvS.
Lemma YiSZ {F}(start last:state 64 F)msg:mapped start ->(forall s,clock last<=clock s ->reached QG.entry_call start Yho s ->Ya s(strlit "msg")msg ->YXr s msg/\YiSY s msg) ->reached QG.entry_call start(Yrb(strlit "process_message"))last ->Ya last(strlit "msg")msg ->YiSY last msg.
Proof.
intros M Source At Msg;destruct(YeG _ _ _ _ _ _ ordinary_route_checked(proj1 M)At)as(entry&R&Steps).
pose proof(YMJ _ _ _ _ _ Steps)as Earlier.
change(follows_route(YoK++[seq_first;conditional_no])Yho entry(Yrb(strlit "process_message"))last)in Steps.
destruct(YGZ _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
pose proof(YP _ _(proj1 M)_ _ R)as C.
destruct(YVo entry u p C Prefix)as(Slot& ->);apply YbS9 in Suffix;subst last.
assert(Name:Ya entry(strlit "msg")msg)by(unfold Ya;rewrite<-Slot;exact Msg).
destruct(Source entry Earlier R Name)as((hp&fp&sp&Ptr&Ord&End&_) &Gas).
assert(Reg:YpF entry msg)by(exists hp,fp,sp;auto).
pose proof(Yd7v entry u _ msg C Reg Prefix(msg+n2w 40)%w ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia))as Keep.
unfold YiSY,Ybj,Yj in*;now rewrite Keep.
Qed.
End QcUe.
Module QcUf.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qih QWG Qa9S QaG Qa9c Qa9d QbB Qd5.
Import list.
Import Parameters.
Import QiW QoV QV1 Qau QdA QG QbG Qe9 Qap.
Theorem YiSa {F}(s t:state 64 F)parent prev msg ret:mapped s ->Y8 s ->w2n msg+176<=scratchStart ->Ybh s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "kind")(n2w 0) ->Ya s(strlit "msg")msg ->evaluate(Yi guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists child rec,ret=ValWord child/\Yjo child rec[] /\root_credit t child rec(Ybj s msg 40) /\spendable t child=Ybj s msg 40.
Proof.
intros M Arena Range Empty Ev Cur K Msg E.
pose proof Arena as Arr;destruct Arr as(hp&fp&sp& (Hp&Fp&Sp) &Lo&High&Floor&Order&Top&Align).
assert(Gap:w2n msg+176<=w2n fp)by lia;assert(Fit:w2n msg+176<=dimword 64)by(pose proof(w2n_lt fp);lia).
destruct(Yj s msg 120)as[len]eqn:L;destruct(Yj s msg 40)as[reg]eqn:R;destruct(Yj s msg 48)as[bank]eqn:B.
pose proof(YGE s t parent msg fp sp len ret M Ev Msg Fp Sp Order(or_introl Gap)Fit L E)as Length.
destruct(YaxL s t parent prev msg len reg bank ret M Arena Range Ev Cur K Msg L Length R B E)as(child&rec& -> &Ct&Kind&Et&Sep&Room&Reg&Reserve&_).
destruct(Yaym s t parent(n2w 0)msg fp sp len reg bank(ValWord child)M Empty Ev(ex_intro _ prev Cur)K Msg Fp Sp Order(or_introl Gap)Fit L Length R B E)as(c&Eq&_&_&_&Spill);injection Eq as<-.
destruct(YbQJ s t _(proj1 M)ltac:(exists fp,sp;repeat split;assumption)E)as(c&Eq&Record);injection Eq as<-.
exists child,rec;split;[reflexivity|split;[split;[exact Record|split;[exact Sep|intros f[]]]|]].
assert(Same:spendable t child=Ybj s msg 40)by(unfold spendable,Ybj;rewrite Reg,Spill,R;cbn;lia).
split;[split;[exact(conj Et(conj Ct(spill_root t child rec Kind)))|lia]|exact Same].
Qed.
End QcUf.
Module QcUg.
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
Import QBW QbU QwF Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qih QWG Qa9S QaG Qa9c Qa9d QbB Qd5.
Import list.
Import Parameters.
Import QiW QoV QV1 Qau QdA QG QbG Qe9 Qap QbC QaK Qdj Qat QaE QlW.
Import QgP QgE QcP QaL QaG QaZ Qbe Qq5 QdN Qbu QaU Qbn Qao Qw2 Qa9d Q89 QgI Qcc QbX Qbt Qaa QoL QJm Quk Qw3 QaCt Qxe QB7 Qdg QEt Qbz.
Open Scope N_scope.
Local Opaque guestAst Yh evaluate.
Import Qav Qw3 Qdm Qdj QbC QcUe QcUf Qai Qab Qq5 QjM Qjc Qake Qa8 Qf9 QUr QoL QvS.
Definition YiSb {F}(s:state 64 F)child rec gas:=YpN s child rec/\spendable s child=gas/\exists n,Yzn 1 s=Some n/\gas+1<=n<=gas+2.
Lemma YiSc {F}(s:state 64 F)ev rec gas:Qq5.root_credit s ev rec gas ->spendable s ev=gas ->YiSb s ev rec gas.
Proof.
intros((E&C&Chain) &Bound)Value.
assert(Tag:Yj s rec 16=panSem.Word(n2w 0))by(inversion Chain;subst;try assumption;match goal with H:spill_chain _ _ _[] |- _=>inversion H end).
assert(Single:YpN s ev rec)by(exact(conj E(conj C Tag))).
split;[exact Single|split;[exact Value|]];rewrite(YdhF s ev rec Single);eexists;split;[reflexivity|].
unfold spendable in Value;unfold Ygh;destruct(_&&_)%bool;lia.
Qed.
Theorem YiSd input ctxt s0 k s lower(fallback:Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(forall proc msg,lower<=clock proc ->reached QG.entry_call start Ycj proc ->Ya proc(strlit "msg")msg ->
(YbQU proc msg/\YiSY proc msg) \/fallback) ->lower<=clock s ->reached QG.entry_call start prepared s ->fallback \/exists u child rec gas work,reached QG.entry_call start after_open_site u/\evaluate(preparation,u)=(None,s) /\
source_work YI preparation u=Some work/\Yjo child rec[] /\(gas<=16777216 \/gas=30000000) /\YiSb u child rec gas/\
((YiSb s child rec gas/\work=YbA6) \/exists en fin ret j,reached preparation u YaY en/\YiSb en child rec gas/\evaluate(YaY,en)=(Some(panSem.Return ret),fin) /\
source_work YI YaY en=Some j/\Yy s=Yy fin/\work=YbA5+j).
Proof.
intros D start Fund Time Site;assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
destruct(Ybda start s C Site)as(x&u&en&z&ret&T&Open&Enter&Body&Kind& (msg&Msg&Arg) &Same&Back&At&Prep).
destruct(YbdY start x msg C Open Arg)as(proc&Earlier&Process&Name&Frame).
destruct(Fund proc msg ltac:(lia)Process Name)as[(Operand&Amount)|Other].
{ right;pose proof(eq_trans Same Frame)as From.
destruct(YbQV proc en msg From Operand)as(Arena&Range&Cap).
pose proof From as Memory;apply(f_equal fst)in Memory;change(memory en=memory proc)in Memory.
set(gas:=Ybj en msg 40).
assert(Bound:gas<=16777216 \/gas=30000000).
{ unfold gas,Ybj,Yj;rewrite Memory;destruct Amount as[Low|Fixed];[now left|right;unfold Yj in Fixed;now rewrite Fixed]. }
pose proof(Yez input ctxt s0 k _ _ en(strlit "evm_empty")D Enter ltac:(cbn;auto))as Empty.
destruct(Yez input ctxt s0 k _ _ en(strlit "cur_cont")D Enter ltac:(cbn;auto))as(prev&Cur).
destruct(Yez input ctxt s0 k _ _ en(strlit "ev")D Enter ltac:(cbn;auto))as(parent&Ev).
destruct(YiSa en z parent prev msg ret(path_mapped _ _ _ _ M Enter)Arena Range Empty Ev Cur Kind Msg Body)as(child&rec&_&Geo&Credit&Bal).
assert(Copy:forall v:state 64 HostMemory.HostMemory,Yy v=Yy z ->YiSb v child rec gas).
{ intros v Eq;apply(YiSc v child rec gas(YyX z v _ _ _ Eq Credit)).
unfold spendable,Ybj,Yj;rewrite(f_equal fst Eq:memory v=memory z);exact Bal. }
destruct(YaL YI preparation u)as(work&W).
exists u,child,rec,gas,work;split;[exact At|split;[exact Prep|split;[exact W|split;[exact Geo|split;[exact Bound|split;[exact(Copy u Back)|]]]]]].
destruct(YBp u s work(YP _ _ C _ _ At)Prep W)as[(Eq&Price)|(e&f&v&j&_&Eq&Eval&Grade&Final&Price&_&R)].
- left;exact(conj(Copy s(eq_trans Eq Back))Price).
- right;exists e,f,v,j;exact(conj R(conj(Copy e(eq_trans Eq Back))(conj Eval(conj Grade(conj Final Price))))). }
now left.
Qed.
End QcUg.
Module QcUh.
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
Import QBW QbU QwF Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qih QWG Qa9S QaG Qa9c Qa9d QbB Qd5.
Import list.
Import Parameters.
Import QiW QoV QV1 Qau QdA QG QbG Qe9 Qap QbC QaK Qdj Qat QaE QlW.
Import QgP QgE QcP QaL QaG QaZ Qbe Qq5 QdN Qbu QaU Qbn Qao Qw2 Qa9d Q89 QgI Qcc QbX Qbt Qaa QoL QJm Quk Qw3 QaCt Qxe QB7 Qdg QEt Qbz.
Open Scope N_scope.
Local Opaque guestAst Yh evaluate.
Import Qav Qw3 Qdm Qdj QbC QcUe QcUf Qai Qab Qq5 QjM Qjc Qake Qa8 Qf9 QUr QoL QvS QcUg Qeg Qgx Qbr Qyu.
Definition YiSe {F}(cap:N)(start post:state 64 F):=exists u child rec gas work,reached QG.entry_call start after_open_site u/\evaluate(preparation,u)=(None,post) /\
source_work YI preparation u=Some work/\Yjo child rec[] /\(gas<=cap) /\YiSb u child rec gas/\
((YiSb post child rec gas/\work=YbA6) \/exists en fin ret j,reached preparation u YaY en/\YiSb en child rec gas/\evaluate(YaY,en)=(Some(panSem.Return ret),fin) /\
source_work YI YaY en=Some j/\Yy post=Yy fin/\work=YbA5+j).
End QcUh.
Module QcUi.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QcUT QQB QaA5 Qbl Qa9d Qq5 Qbu Qah QQ QT QdN Qn3 Q89 QgI Qdj QN QJ Qac Qab QZ Qak QaG QaL Qdd QcY Q9h Qaf Qam QY QU Qbe QcD.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import SourceSemantics.
Import Qau QcUW QcUV QcUZ QcUa QcUY QcUb Qa9d QbX QoL QaA7 QqG QKd Qga QaF QQ QG Qac Qab Qaa Qaj Qav QbY Qao Qch Qc8.
Definition YiSf {F}(en:state 64 F)ev rec cap:=
(forall site args,YN site(strlit "set_delegation")args ->YcF YaY en(fun s=>root_credit s ev rec cap)site(strlit "set_delegation")args) /\
(forall site s args b ls rt,reached YaY en site s ->YN site(strlit "set_delegation")args ->QJ.entry_call s(strlit "set_delegation")args b ls rt ->Ye0 b(set_locals ls(dec_clock s))(ev+n2w 112)%w).
End QcUi.
Module QcUj.
Import Base.
Import extra.
Import QrM QY QT Qag QbY Qc7 Qci QdM Qd5 Qd2 QkD Qcc QjA QZ QlN QjW QaF QbK Qaj QmZ QqP Qiz QoB Qrd QbG QaU QQ QbS QaK QnA Qdj Qk1 Qab Qai QaE Qbl QgI Qpv Qej Qj8 QdG QpW Qer QqU Qeg Qj4 Qaf QdF Qmh QJ Qac Qil Qb4 QmL Qct Qaa QN QG Qat Qd3 QkT Qp7 QlO Qgx QjG Qq1 Qam Qay QjM.
Import HostMemory.
Import QeZ QkQ Qi8 BBCopy QtP QqY Qqm Qdb Qav Qb0 Qaj Qta QQ Qai QtR QeX Que QN QjE QG QvH Qu9 QpF Qh9 Qi4 Quj Qvn Qve QtY QvK QvM QvO.
Import Parameters SourceSemantics.
Import Qre QaM Qaz Qq8 QsZ Qsf QsM QaD QsY Qs9 Qsx Qr3 QsQ Qoz QsP.
Import Qs8.
Import QU Qar.
Import FrameIterationWork.
Import Qbk.
Import Qba Qnu QbK Qcw QcM Qlw QoU Qh8 Qk9 QdE Qb0 QkJ Qd2 QaJ QZ Qac Qi2 QiC QnC Qlr QdH Qgv Qce Qdv Qnj Qpt Qae Qmj Qrb Qbh Qoo Qps Qan Qro QiM QiE QfL Qa8 Qqf Qfq Qr2 Qcr Qoc Qbx Qcg QcW Qat QaE Qa1 QbZ Qak QiR Qjc QmP QcF Qb8 QcE Qbi Qa7 QaB Qmp QcO Qdl QaT Qko QfS QsI Qdb QjD QnE Qnc QfP QgR.
Import QrN QeX QtR QoH Qn4 QgS Qox BBPc Qr9 BBJump BBSwap Qsl Qsm Qso Qrz Qqm BBCopy QqY Qfr Qe7 Qcb Qh4 QkD Qkv QvX QvY.
Import Qi4 QRQ QqG QaF Qah Qap QbMA QbIQ QbIN QbPj QbI5 QbI6 QbIC Qaa QJ Qao Qaf QG QbEB QbEE QQ QN QT QbEF Qab Qav Qaj Qyu Qam Qdj QY QKd QbJR QDb QaF6 Qau Qya Q7n QbX QZs QbNw Qc7 QbY Q6f QaK Qfe Qai QdL QbPs QbPq Qul QYa Q94 QX5 QNZ QNJ QcR QcUd QXw QjM QcUc QCM QtK Qvr Q1p Qbt Qcc Qag QDU.
Import panSem.
Import Qa9d Qbl Qcc QJ Qac Qaa Qaf QN QT Qbu QQ Qao QJs Qam QtK Qvr Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import Qga Q1p QVq QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEr Quf QKd QqG QNJ QNZ QtK QXw QCM QcUd.
Import ffi.
Import lemmas.
Import QBW QbU QwF Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qih QWG Qa9S QaG Qa9c Qa9d QbB Qd5.
Import list.
Import QiW QoV QV1 Qau QdA QG QbG Qe9 Qap QaK Qat QaE QlW.
Import QgP QgE QcP QaL QaG QaZ Qbe QdN Qbu QaU Qbn Qao Qw2 Qa9d Q89 QgI Qcc QbX Qbt Qaa QJm Quk QaCt Qxe QB7 Qdg QEt Qbz Qw3 Qdm Qdj QbC QcUe QcUf Qab Qq5 QjM Qjc Qake Qa8 Qf9 QUr QoL QvS QcUg Qeg Qgx Qbr Qyu QPW QacM Qc8 Qch Qai QcUh Qav QfZ.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QcUT QQB QaA5 Qbl Qa9d Qq5 Qbu Qah QQ QT QdN Qn3 Q89 QgI Qdj QN QJ Qac Qab QZ Qak QaG QaL Qdd QcY Q9h Qaf Qam QY QU Qbe QcD.
Import SourceSemantics.
Import QcUV QcUZ QcUa QcUY QcUb Qa9d QbX QoL QaA7 QqG QKd Qga QaF QQ QG Qac Qab Qaa Qaj Qav QbY Qao Qch Qc8 QcUi QcUW QdF QvW Qjz Qai Qau.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate.
 
Lemma YiSg input ctxt s0 k en addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yct en ->scratchStart<=w2n addr ->forall p u g xs q loc sh,reached Yct en p u ->YN p g xs ->YiSV g=true ->YbpC g=false ->QJ.entry_call u g xs q loc sh ->Ye0 q(set_locals loc(dec_clock u))addr.
Proof.
intros D start Root Floor p u g xs q loc sh Visit Call Class Un Entry.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
pose proof(YP _ _(proj1 M)_ _ Root)as C.
pose proof(Yn _ _ _ _ _ _ Root Visit)as All.
unfold YiSV in Class;repeat rewrite Bool.orb_true_iff in Class;destruct Class as[[More|Acct]|Sk].
- destruct(YbpD g More)as[Eq|[Eq|Other]];[subst g|subst g|rewrite Un in Other;discriminate Other].
+exact(Ybp9 start u p xs q loc sh addr M Base All Call Entry Floor).
+exact(YbpB input ctxt s0 k en p u xs q loc sh addr D Root Visit Call Entry Floor).
- apply bool_decide_spec in Acct;subst g.
assert(G:YhR start(strlit "empty_trie_root")).
{ change(YhR s0(strlit "empty_trie_root"));eapply(Y1A _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]. }
exact(Ybo9 start u p xs q loc sh addr M Base G All Call Entry Floor).
- apply bool_decide_spec in Sk;subst g.
destruct(Ybnx start M Base(Ybny _ _ D)p u All)as(buf&Buf&End).
destruct Entry as(vs&A&L&Tick);pose proof(YP _ _ C _ _ Visit)as Cu.
assert(Fn:FLOOKUP Yh(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yi guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
exact(Ybo0(set_locals loc(dec_clock u))buf addr Cu Buf ltac:(lia)).
Qed.
Definition YiSh {F} root(start:state 64 F)ev rec:=forall site s f args b ls rt,reached root start site s ->YN site f args ->YiSV f=true ->QZs.hash_site site f=true ->QJ.entry_call s f args b ls rt ->YbPy b(set_locals ls(dec_clock s))ev rec.
Definition YiSi f:=checked_writer_sites YiSV QZs.hash_site 12 panLang.Skip f.
Fixpoint marked_funding(n:nat)(f:funname):bool:=if YbQ1 f then true else if Ymw f&&YiSi f then true else
match n with O=>false|S k=>match FLOOKUP Yh f with|Some(_,(body,_))=>YeN Ylr(marked_funding k)body|None=>false end end.
Example marked_delegation_checked:YeN YiSX(marked_funding 10)Yct=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YiSj {F} root(start:state 64 F)ev rec:code start=Yh ->YiSh root start ev rec ->forall site s f args b ls rt a,reached root start site s ->YN site f args ->YiSi f=true ->QJ.entry_call s f args b ls rt ->List.In a(YbOE ev rec) ->Ye0 b(set_locals ls(dec_clock s))a.
Proof.
intros C Writers site s f args b ls rt a At Here Good Enter InA.
refine(YfXR YiSV QZs.hash_site root start a C(fun q u g xs p loc sh V H K Mk E=>Writers q u g xs p loc sh V H K Mk E a InA)12 site s f args b ls rt At Here _ Enter).
unfold YiSi in Good;cbn[checked_writer_sites]in Good|-*;destruct(YiSV f);[|exact Good].
unfold QZs.hash_site in Good|-*;destruct(bool_decide(f=strlit "keccak256"));[discriminate Good|reflexivity].
Qed.
Theorem YiSk {F} root(start:state 64 F)ev rec cap:mapped start ->Yjo ev rec[] ->YiSh root start ev rec ->forall fuel,forall site f args,marked_funding fuel f=true ->YN site f args ->YcF root start(fun s=>root_credit s ev rec cap)site f args.
Proof.
intros M Geo Writers;induction fuel as[|fuel IH];intros site f args Good Here;cbn[marked_funding]in Good.
all:destruct(YbQ1 f)eqn:Fee.
1,3:unfold YbQ1 in Fee;apply orb_true_iff in Fee as[Fee|Fee];apply bool_decide_spec in Fee;subst f;first[exact(YbPl root start site args ev rec cap M Geo)|exact(YbPo root start site args ev rec cap M Geo)].
all:destruct(Ymw f&&YiSi f)eqn:Space.
2:discriminate Good.
1,2:apply Bool.andb_true_iff in Space as[Active W];apply(YbOG root start site f args ev rec cap(proj1 M)Active);intros s b ls rt At Enter a InA;exact(YiSj root start ev rec(proj1 M)Writers site s f args b ls rt a At Here W Enter InA).
destruct(FLOOKUP Yh f)as[[ps[body sh]]|]eqn:Fn in Good;[|discriminate Good].
intros s b ls rt r t At Prior Enter E Flow;pose proof(YP _ _(proj1 M)_ _ At)as Cs.
pose proof Enter as(vs&A&L&Tick);pose proof(Yaj _ _ _ _ _ _ _ _ _ Cs Fn L)as ->.
assert(Inside:reached root start body(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(Yyp root start _(fun x y=>YyX x y ev rec cap)Ylr(marked_funding fuel) (fun p Pure=>YbPz root start p ev rec cap(proj1 M)Pure)IH body Good)as Keep.
apply(Keep _ _ _ Inside(YyX s(set_locals ls(dec_clock s))ev rec cap eq_refl Prior)E).
destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction.
Qed.
Theorem YiSl {F}(start en:state 64 F)ev rec cap:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yct en ->Yjo ev rec[] ->scratchStart<=w2n rec ->YiSh Yct en ev rec ->Yd0 Yct en(fun s=>root_credit s ev rec cap)Yct.
Proof.
intros M B Root Geo Low Writers;pose proof(path_mapped _ _ _ _ M Root)as Me.
refine(Yyp Yct en _(fun s t=>YyX s t ev rec cap)YiSX(marked_funding 10)_(YiSk Yct en ev rec cap Me Geo Writers 10)Yct marked_delegation_checked).
intros p Q;unfold YiSX in Q;repeat rewrite Bool.orb_true_iff in Q;destruct Q as[[Pure|Header]|Copy].
- exact(YbPz _ _ _ _ _ _(proj1 Me)Pure).
- destruct p;try discriminate Header;intros s r t At Live Run Flow.
pose proof(YP _ _(proj1 Me)_ _ At)as C.
apply(YbOF s t ev rec cap Live).
+exact(Yar _ _(proj1 active_writer_table) (StoreByte e e0,s)C eq_refl r t Run).
+exact(Yar _ _(proj2 active_writer_table) (StoreByte e e0,s)C eq_refl r t Run).
+intros a InA;assert(Floor:=proj1(YiSE en ev rec a Geo Low InA)).
refine(Yg3(StoreByte e e0)s a C _(StoreByte e e0,s)(reached_root _ _)eq_refl r t Run).
refine(YbRG(fun _ _=>false)Ybov(fun _=>false) (StoreByte e e0)s a Header _ _ _).
*intros site u f args b ls rt Visit Here Bad;discriminate Bad.
*intros ad va u dst val Visit Bad;discriminate Bad.
*intros ad va u dst Visit Mark Dest;exact(Ybow start u ad va dst a M B Floor(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Visit))Mark Dest).
- intros s r t At Live Run Flow.
destruct header_parents as(_&_&_&_&_&_&_&Parent).
pose proof(Y7Z _ _ _ _ _ _ Parent eq_refl(proj1 M)
(Yn _ _ _ _ _ _ Root At)Copy)as ->.
refine(YbMg Yct en _(fun x y=>YyX x y ev rec cap)None _ _ eq_refl _ s r t At Live Run Flow).
apply(YbOG Yct en Yboi(strlit "memcpy")copy_args ev rec cap(proj1 Me)eq_refl).
intros u b ls rt Hit Enter a InA;exact(Ybox start u Yboi copy_args b ls rt a M B(proj1(YiSE en ev rec a Geo Low InA)) (Yn _ _ _ _ _ _ Root Hit)eq_refl(conj eq_refl eq_refl)Enter).
Qed.
 
End QcUj.
Module QcUk.
Import QcUP.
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
Import QBW QbU QwF Qab QcR QbPj QZs Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Import Qga Q1p QVq.
Import Parameters.
Import QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEr Quf QKd QqG QCM QNJ QNZ QtK QXw QaEw QaEx QaEy QaEv QQ7 QaF3 Qno QVN QaF6 Qc7 Qau QaAa Qa5t Qkx QwG QqJ Qi0 QbPj QZs Qyu QdF Qh6 QZp Qej QcUS.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.
Theorem YiSm input ctxt s0 k en lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
setter_tables_from start(lower+1) ->lower<=clock(snd(evaluate(YaY,en))) ->YiRm en ->YiRt start en.
Proof.
intros D start Setters Last Sites ev rec msg Depth Root Gap Cells Floor Ext Value EntryArena.
destruct(YE9 start en(evaluate_decls_functions _ guestAst s0 D)Depth)as(Cursor&actual&Ptr&Init).
rewrite(proj1(proj2 Root))in Ptr;injection Ptr as<-.
assert(Raw:forall entry,reached YaY en Yct entry ->forall site s f args b ls rt,reached Yct entry site s ->YN site f args ->YbpC f=true ->QJ.entry_call s f args b ls rt ->forall addr,addr=(ev+n2w 112)%w \/addr=(rec+n2w 16)%w ->Ye0 b(set_locals ls(dec_clock s))addr).
{ intros entry Deleg site s f args b ls rt Visit Here _ Enter addr Field.
apply(YfXU Yct entry b _ addr(YbN _ _ _ _ _ _ _ _ _ Visit Here Enter)).
refine(YiRn input ctxt s0 k en entry ev msg addr D Sites Depth Deleg EntryArena(proj1 Root)ltac:(lia)Cells Value Ext _ _ _).
- destruct Field as[->| ->];rewrite Yq by(pose proof(proj1 Cells);lia);lia.
- apply(Yg5B start en rec _(evaluate_decls_functions _ guestAst s0 D)Depth(proj1(proj2 Root))).
destruct Field as[->| ->];rewrite Yq by(pose proof(proj1 Cells);lia);lia.
- intros i In Bad;apply(f_equal w2n)in Bad;destruct Field as[Eq|Eq];rewrite Eq in Bad;destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yq in Bad by(pose proof(proj1 Cells);lia);lia. }
pose proof(YbpE input ctxt s0 k en ev rec msg D Depth Root Gap Cells Floor Ext Value Raw)as Delegate.
assert(C:code en=Yh)by exact(YP _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Depth).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Depth)as Me.
intros site f args Helper Here;unfold YDt in Helper;apply orb_true_iff in Helper as[H|H];apply bool_decide_spec in H;subst f.
- apply(YbMq _ _ _ _ _ _ _ C);[vm_compute;reflexivity|].
intros s b ls rt At Enter Local;exact(proj2(Delegate _ _ _ _ _ _ At Here Enter)Local).
- intros s b ls rt r t At Credit Enter Run Flow;apply YbMp in Credit.
pose proof(YP _ _ C _ _ At)as Cs.
assert(Fn:FLOOKUP Yh(strlit "prepare_dispatch")=Some([],(YaI,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Args&L&Tick);pose proof(Yaj _ _ _ _ _ _ _ _ _ Cs Fn L)as ->.
set(entry:=set_locals ls(dec_clock s))in*.
assert(Body:reached YaY en YaI entry).
{ eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(V:Yj s ev 112=panSem.Word msg).
{ apply(Yboe en s ev msg site args C Value);try assumption.
apply(Ybog en ev msg Me(proj1 Root)Cells Value Ext ltac:(lia)).
intros q u xs p loc sh Visit Call E;exact(proj1(Delegate _ _ _ _ _ _ Visit Call E)). }
assert(Offset:w2n(rec+n2w 16)%w=w2n rec+16)by(apply Yq;pose proof(proj1 Cells);lia).
assert(Ord:Yge entry(rec+n2w 16)%w).
{ intros q u Seen Mark;split.
2:{ exact(YbqM start en u q M(Yae _ _ _ D)Depth EntryArena(Yn _ _ _ _ _ _ Body Seen)Mark). }
destruct(YbqG en u(w2n rec)q C Init(Yn _ _ _ _ _ _ Body Seen)Mark)as(fp&sp&Fp&Sp&Bound).
exists fp,sp;repeat split;try assumption;lia. }
assert(End:lower+1<=clock t+1)by(pose proof(YiRr _ _ _ _ _ _ Body Run)as T;lia).
pose proof(YbpY input ctxt s0 k entry ev msg(rec+n2w 16)%w r t D(Yn _ _ _ _ _ _ Depth Body)(proj1 Credit)Cells V Ext ltac:(lia)ltac:(lia)
(YbqO entry _ _(path_mapped _ _ _ _ Me Body)Ord) (Yd7N input ctxt s0 k entry(rec+n2w 16)%w(memory entry(rec+n2w 16)%w)D(Yn _ _ _ _ _ _ Depth Body)ltac:(lia)Ord(timed_setter_frames start entry t r(lower+1)_ Setters(Yn _ _ _ _ _ _ Depth Body)Run Flow End))Run Flow)as Mem.
assert(Allowed:Ymw(strlit "prepare_dispatch")=true)by(vm_compute;reflexivity).
assert(G:forall key,List.forallb(entry_ok key Ymw)(functions guestAst)=true ->FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key Table;exact(Yar _ _ Table(YaI,entry)Cs(YAn _ _ Table _ _ _ _ _ _ Cs Enter Allowed)r t Run). }
apply YbMp;destruct Credit as(E&Cur&K);unfold YpN;rewrite(G _(proj1 active_writer_table)),(G _(proj2 active_writer_table)).
split;[exact E|split;[exact Cur|unfold Yj;rewrite Mem;exact K]].
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QjG QaqV QjW QjA Qdj Qn3 QKd QqG QBc Qga QCM QrE QJx Qt4 QXw QNZ QtK QNJ QbY Qap Qd5 QY QbX Qcc Qag QQ Qaj Qav Qam Qaa QG QJ Qaf Qao QN QT QaEw Qi0 QaMq Qc7 QaF6 QVN Qau Qbt QaU Qab QZ QcR QbPj QbM4 Qyu QZs QdF Qh6 QZp Qej QcC9.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.
Local Example empty_dispatch_decl:FLOOKUP Yh(strlit "prepare_dispatch")=Some([],(YaI,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem YiSn input ctxt initial k en lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
setter_tables_from start(lower+1) ->lower<=clock(snd(evaluate(YaY,en))) ->YiRm en ->YhiD start en.
Proof.
intros D start Setters Last Sites ev msg a Depth Active Message Extent Record Cells Above Fresh
Arena Order cell Later Region p f args s body ls rt result z Helper Here Visit Entry Run Flow.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map Depth)as Me;pose proof(proj1 Me)as Code.
pose proof(YP _ _ Code _ _ Visit)as Cs.
assert(Delegated:forall q v xs bd loc sh,reached YaY en q v ->YN q(strlit "set_delegation")xs ->QJ.entry_call v(strlit "set_delegation")xs bd loc sh ->forall c,c=(ev+n2w 112)%w \/
(w2n a<w2n c/\Ye0F ev c) ->Ye0 bd(set_locals loc(dec_clock v))c).
{ intros q v xs bd loc sh At Call Enter cell' Choice.
assert(Fn:FLOOKUP Yh(strlit "set_delegation")=Some([],(Yct,One)))by(vm_compute;reflexivity).
assert(Id:bd=Yct).
{ destruct Enter as(vs&_&L&_);exact(Yaj _ _ _ _ _ _ _ _ _(YP _ _ Code _ _ At)Fn L). }
subst bd;pose proof(YbN _ _ _ _ _ _ _ _ _ At Call Enter)as Deleg.
refine(YiRn input ctxt initial k en _ ev msg cell' D Sites Depth Deleg Arena Active(proj1 Record)Cells Message Extent _ _ _).
- destruct Choice as[->|[Later' _]];[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Record);lia|lia].
- destruct Order as(fp&sp&Fp&Sp&R);exists fp,sp;split;[exact Fp|split;[exact Sp|]].
destruct Choice as[->|[Later' _]];[rewrite Yq by(pose proof(proj1 Cells);lia);destruct Fresh as(l&data&Below&Buffer&Header&_);lia|lia].
- intros i In Bad;apply(f_equal w2n)in Bad.
destruct Choice as[Eq|[Later' [Below|Eq]]];try rewrite Eq in Bad;destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yq in Bad by(pose proof(proj1 Cells);lia);lia. }
unfold YDt in Helper;apply orb_true_iff in Helper as[Name|Name];apply bool_decide_spec in Name;subst f.
- exact(Yg3 body(set_locals ls(dec_clock s))cell Cs(Delegated p s args body ls rt Visit Here Entry cell(or_intror(conj Later Region)))
(_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _ Cs Entry)result z Run).
- pose proof Entry as(vs&Operands&Lookup&Tick).
pose proof(Yaj _ _ _ _ _ _ _ _ _ Cs empty_dispatch_decl Lookup)as ->.
set(inner:=set_locals ls(dec_clock s))in*.
assert(Entered:reached YaY en YaI inner).
{ eapply reached_child;[exact Visit|].
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Entry).
- exact(bound_run _ _ _ _ _ _ _ _ _ Entry). }
pose proof(Yn _ _ _ _ _ _ Depth Entered)as Root.
assert(Value:Yj s ev 112=panSem.Word msg).
{ apply(Yboe en s ev msg p args Code Message);try assumption.
assert(Ace:w2n a<w2n ev)by(destruct Fresh as(l&data&Space&Buffer&Header&_);lia).
apply(Ybog en ev msg Me Active Cells Message Extent ltac:(lia)).
intros q u xs bd loc sh At Called Enter;exact(Delegated q u xs bd loc sh At Called Enter(ev+n2w 112)%w(or_introl eq_refl)). }
pose proof(proj2(Yal _ _(proj1 active_writer_table)YaY en _ _ Code depth_keeps_active Visit))as Current.
assert(Cur:FLOOKUP(globals inner)(strlit "ev")=Some(ValWord ev))by exact(eq_trans Current Active).
assert(Ord:Yge inner cell).
{ intros q u At Mark.
pose proof(Yn _ _ _ _ _ _ Entered At)as Within.
split;[|exact(YbqM start en u q Map(Qav.Yae _ _ _ D)Depth Arena Within Mark)].
destruct(YbqG en u(w2n a)q Code Order Within Mark)as(fp&sp&Fp&Sp&Range).
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
assert(Watched:scratchStart<=w2n cell)by lia.
assert(Away:forall i,i<=192 ->i<>88 ->cell<>(ev+n2w i)%w).
{ destruct Region as[Below|AtLog];[exact(YbpV ev cell Cells Below)|].
intros i Small Diff Eq;apply(f_equal w2n)in Eq;rewrite AtLog in Eq.
assert(Fit:w2n ev+280<=dimword 64).
{ destruct Record as(_&Room&_);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
rewrite !YvZ in Eq by lia;lia. }
assert(End:lower+1<=clock z+1)by(pose proof(YiRr _ _ _ _ _ _ Entered Run)as T;lia).
exact(YbpX input ctxt initial k inner ev msg cell result z
D Root Cur Cells Value Extent Watched Away(YbqO inner cell _(path_mapped _ _ _ _ Me Entered)Ord)
(Yd7N input ctxt initial k inner cell _ D Root Watched Ord(timed_setter_frames start inner z result(lower+1)cell Setters Root Run Flow End))Run Flow).
Qed.
Import Base.
Import extra.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qre QaM Qaz Qq8 QsZ Qsf QsM QaD QsY Qs9 Qsx Qr3 QsQ Qoz QsP.
Import Qs8.
Import QU Qar.
Import FrameIterationWork.
Import Qbk.
Import Qba Qnu QbK Qcw QcM Qlw QoU Qh8 Qk9 QdE Qb0 QkJ Qd2 QaJ QZ Qac Qi2 QiC QnC Qlr QdH Qgv Qce Qdv Qnj Qpt Qae Qmj Qrb Qbh Qoo Qps Qan Qro QiM QiE QfL Qa8 Qqf Qfq Qr2 Qcr Qoc Qbx Qcg QcW Qat QaE Qa1 QbZ Qak QiR Qjc QmP QcF Qb8 QcE Qbi Qa7 QaB Qmp QcO Qdl QaT Qko QfS QsI Qdb QjD QnE Qnc QfP QgR.
Import QrN QeX QtR QoH Qn4 QgS Qox BBPc Qr9 BBJump BBSwap Qsl Qsm Qso Qrz Qqm BBCopy QqY Qfr Qe7 Qcb Qh4 QkD Qkv QvX QvY.
Import Qi4 QRQ QqG QaF Qah Qap QbMA QbIQ QbIN QbPj QbI5 QbI6 QbIC Qaa QJ Qao Qaf QG QbEB QbEE QQ QN QT QbEF Qab Qav Qaj Qyu Qam Qdj QY QKd QbJR QDb QaF6 Qau Qya Q7n QbX QZs QbNw Qc7 QbY Q6f QaK Qfe Qai QdL QbPs QbPq Qul QYa Q94 QX5 QNZ QNJ QcR QcUd QXw QjM QcUc QCM QtK Qvr Q1p Qbt Qcc Qag QDU.
Import panSem.
Import Qa9d Qbl Qcc QJ Qac Qaa Qaf QN QT Qbu QQ Qao QJs Qam QtK Qvr Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import Qga Q1p QVq QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEr Quf QKd QqG QNJ QNZ QtK QXw QCM QcUd.
Import ffi.
Import lemmas.
Import QBW QbU QwF Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qih QWG Qa9S QaG Qa9c Qa9d QbB Qd5.
Import list.
Import QiW QoV QV1 Qau QdA QG QbG Qe9 Qap QaK Qat QaE QlW.
Import QgP QgE QcP QaL QaG QaZ Qbe QdN Qbu QaU Qbn Qao Qw2 Qa9d Q89 QgI Qcc QbX Qbt Qaa QJm Quk QaCt Qxe QB7 Qdg QEt Qbz Qw3 Qdm Qdj QbC QcUe QcUf Qab Qq5 QjM Qjc Qake Qa8 Qf9 QUr QoL QvS QcUg Qeg Qgx Qbr Qyu QPW QacM Qc8 Qch Qai QcUh Qav QfZ.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QcUT QQB QaA5 Qbl Qa9d Qq5 Qbu Qah QQ QT QdN Qn3 Q89 QgI Qdj QN QJ Qac Qab QZ Qak QaG QaL Qdd QcY Q9h Qaf Qam QY QU Qbe QcD.
Import SourceSemantics.
Import QcUV QcUZ QcUa QcUY QcUb Qa9d QbX QoL QaA7 QqG QKd Qga QaF QQ QG Qac Qab Qaa Qaj Qav QbY Qao Qch Qc8 QcUi QcUW QdF Qh6 QvW Qjz Qai Qau QcUj.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.
Theorem YiSo input ctxt s0 k en entry ev msg addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YiRm en ->reached QG.entry_call start YaY en ->reached YaY en Yct entry ->Y8 en ->YF en ev ->scratchStart<=w2n ev ->YdT ev ->Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n addr ->Yd8(w2n addr)(globals en) ->forall q u f xs b ls rt,reached Yct entry q u ->YN q f xs ->YbpC f=true ->QZs.hash_site q f=true ->QJ.entry_call u f xs b ls rt ->Ye0 b(set_locals ls(dec_clock u))addr.
Proof.
intros D start Raw Depth Deleg Arena Ev Low Cells Message Ext High Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Depth)as Me.
pose proof(Yn _ _ _ _ _ _ Depth Deleg)as At.
pose proof(eq_trans(proj2(Yal _ _(proj1 active_writer_table)_ en _ _(proj1 Me)depth_keeps_active Deleg))Ev)as Active.
destruct(YfBt en entry ev msg Me Ev Cells Message Deleg)as(te&count&Te&Count&Pos).
destruct(Raw ev msg te count Ev Low(proj1 Cells)Message Ext Te Count Pos entry Deleg)as(Recipient&Inputs).
assert(Dom:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 Me);apply(proj2 Cells);[lia|reflexivity]).
pose proof(Yg1V en entry ev msg Me Ev Dom Message Deleg Recipient)as Seed.
pose proof(Yfkb input ctxt s0 k entry D At(YiRj input ctxt s0 k entry ev D At Active Low(proj1 Cells)
(fun v V=>YbqM start en v YvV M(Yae _ _ _ D)Depth Arena(Yn _ _ _ _ _ _ Deleg V)eq_refl)Seed Inputs))as Tables.
intros q u f xs b ls rt Visit Here Other Mark Enter.
destruct(decide(f=strlit "keccak256"))as[->|Diff].
- pose proof(Yn _ _ _ _ _ _ At Visit)as All.
assert(Matched:YfXC q=true)by exact Mark.
pose proof(Y7Z _ YfXB Q94.hash_tail start u q(proj1 Q94.hash_parents)eq_refl(proj1 M)All Matched)as ->.
destruct Here as[_ EqArgs];subst xs;exact(YfXI input ctxt s0 k u b ls rt addr D All Enter High).
- exact(Yg5D input ctxt s0 k en entry q u f xs b ls rt addr D Depth Deleg Visit Here Enter High Order(Yg5E entry(YP _ _(proj1 M)_ _ At)Tables q u f xs b ls rt Visit Here Other Diff Enter addr)).
Qed.
Theorem YiSp input ctxt s0 k lower en ev rec msg gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->YiRm en ->reached QG.entry_call start YaY en ->lower<=clock en ->Yjo ev rec[] ->scratchStart<=w2n rec ->Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->root_credit en ev rec gas ->YiSf en ev rec gas.
Proof.
intros D start U P Raw Root Cut Geo Low Link Ext Credit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(proj1 Me)as C.
pose proof Geo as(Fr&Gap&_);pose proof Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
pose proof Credit as((Ev&Cur&_) &_).
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
assert(Cells:YdT ev).
{ apply YkQ;rewrite<-(proj2 Me);apply(Ycg en ev _ Me Fr);[lia|reflexivity|lia|reflexivity]. }
pose proof(YiSL start en lower M(Qav.Yae _ _ _ D)U P Root Cut)as Arena.
assert(Up:forall a,List.In a(YbOE ev rec) \/a=(ev+n2w 112)%w ->w2n rec<=w2n a).
{ intros a[[<-|[<-|[<-|[]]]]| ->];rewrite Yq by lia;lia. }
assert(Body:forall site s args b ls rt,reached YaY en site s ->YN site(strlit "set_delegation")args ->QJ.entry_call s(strlit "set_delegation")args b ls rt ->b=Yct/\reached YaY en Yct(set_locals ls(dec_clock s))).
{ intros site s args b ls rt At Here Enter;pose proof(YP _ _ C _ _ At)as Cs.
pose proof Enter as(vs&Args&Lookup&Tick).
assert(Fn:FLOOKUP Yh(strlit "set_delegation")=Some([],(Yct,One)))by(vm_compute;reflexivity).
pose proof(Yaj s _ _ _ _ _ _ _ _ Cs Fn Lookup)as ->;split;[reflexivity|].
eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
split.
- intros site args Here s b ls rt r z At Live Enter Run Flow.
destruct(Body site s args b ls rt At Here Enter)as(-> &Inside).
set(st:=set_locals ls(dec_clock s))in*.
pose proof(Yn _ _ _ _ _ _ Root Inside)as Top.
refine(YiSl start st ev rec gas M(Qav.Yae _ _ _ D)Top Geo Low _
st r z(reached_root _ _) (YyX s st ev rec gas eq_refl Live)Run _).
+intros p u f xs q loc sh Hit Call Class Mark Entry a InA.
pose proof(Up a(or_introl InA))as Ua.
destruct(YbpC f)eqn:Un.
*exact(YiSo input ctxt s0 k en st ev msg a D Raw Root Inside Arena Ev Lo Cells Link Ext ltac:(lia)
(Yg5B start en rec _(proj1 M)Root Cur Ua)p u f xs q loc sh Hit Call Un Mark Entry).
*assert(More:f<>strlit "keccak256")by(intros ->;discriminate Un).
refine(YiSg input ctxt s0 k st a D Top ltac:(lia)p u f xs q loc sh Hit Call Class Un Entry).
+destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction.
- intros site s args b ls rt At Here Enter.
destruct(Body site s args b ls rt At Here Enter)as(-> &Inside).
pose proof(Up _(or_intror eq_refl))as Ua.
refine(YiRn input ctxt s0 k en _ ev msg(ev+n2w 112)%w D Raw Root Inside Arena Ev Lo Cells Link Ext ltac:(lia)
(Yg5B start en rec _(proj1 M)Root Cur Ua)_).
intros i Li Eq;apply(f_equal w2n)in Eq;cbn[List.In]in Li.
repeat(destruct Li as[<-|Li];[rewrite !Yq in Eq by lia;lia|]);exact Li.
Qed.
 
End QcUk.
Module QcUl.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qak Qaf QU QgP QaT Qfe QbB Qc5 QaN Qah QcH QcV Qa4 Qdm QbC QlW QaM.
Local Opaque Yh guestAst evaluate.
Import Lia.
Import Qw3.
Open Scope N_scope.
Lemma YiSq {F}(v z:state 64 F):child_run YbMs v YbMr z ->clock z+1<=clock v.
Proof.
intros E;unfold YbMs in E;inversion E;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>destruct H as(? & ? & ? &Tick)end.
change(clock v-1+1<=clock v);lia.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>destruct H as(? & ? & ? &Tick)end.
match goal with H:evaluate(_,_)=(Some(panSem.Return _),?u)|-_=>pose proof(evaluate_clock _ _ _ _ H)as Le;change(clock u<=clock v-1)in Le;change(clock u+1<=clock v);lia end.
Qed.
Theorem YiSr {F}(start x:state 64 F):code start=Yh ->reached QG.entry_call start Yce x ->exists s z,clock x+1<=clock s/\
reached QG.entry_call start prepared s/\evaluate(Yq0,z)=(None,x) /\Yy z=Yy s/\exists w,Ya z(strlit "snapshot")w.
Proof.
intros Code X;destruct snapshot_origins as((D&P) & (D1&P1) & (D2&P2)).
destruct(Yf2 _ _ _ D P QG.entry_call start x Yce Code eq_refl eq_refl X eq_refl)as(p&z&At&Edge& [Mark|(f&a&ls&sh&Bad&_)]);[|discriminate Bad].
pose proof(YAr _ _ _ _ Edge)as T1.
apply YbN0 in Mark;subst p;unfold YbMr in Edge;inversion Edge;subst.
destruct(Yf2 _ _ _ D1 P1 QG.entry_call start z YbMr Code eq_refl eq_refl At eq_refl)as(p&v&R&Step& [Mark|(f&a&ls&sh&Bad&_)]);[|discriminate Bad].
pose proof(YAr _ _ _ _ Step)as T2.
apply YbN1 in Mark;subst p;pose proof(YiSq _ _ Step)as Tick.
assert(Mem:Yy z=Yy v/\exists w,Ya z(strlit "snapshot")w).
{ unfold YbMs in Step;inversion Step;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(args&_&L&_);assert(Fn:FLOOKUP Yh(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity);pose proof(Yaj _ _ _ _ _ _ _ _ _(YP _ _ Code _ _ R)Fn L)as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(args&_&L&_);assert(Fn:FLOOKUP Yh(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity);pose proof(Yaj _ _ _ _ _ _ _ _ _(YP _ _ Code _ _ R)Fn L)as Eq;match goal with B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rewrite Eq in B end end.
split;[|match goal with H:shape_of ?a=One|- _=>destruct(Yfh a H)as[w ->];exists w;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity end].
match goal with B:evaluate(panLang.Return _,?st)=(_,?last) |- _=>exact(Yf7(fun _=>false)ltac:(intros f Bad;discriminate Bad) (panLang.Return(Var Global(strlit "journal_n")))eq_refl st last _(YP _ _ Code _ _ R)B)end. }
destruct(Yf2 _ _ _ D2 P2 QG.entry_call start v YbMs Code eq_refl eq_refl R eq_refl)as(p&s&Prep&Before& [Mark|(f&a&ls&sh&Bad&_)]);[|discriminate Bad].
pose proof(YAr _ _ _ _ Before)as T3.
apply YbN2 in Mark;subst p;rewrite root_prepare_tail_shape in Before;inversion Before;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
exists s,z;split;[lia|auto].
Qed.
End QcUl.
Module QcUm.
Import QcUk QcUR QcUl.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab Qmy QbY QNd QQB Qdj QaL QaG QaE.
Import Parameters.
Import Qaa Q2q QvS QacL QaZZ Q9h Qw3 Qc8 Qai Qcw Qav Qau Qch QaEy Qkl Qe9 Qap Qej QdF Qh6 QcUS.
Theorem YiSs input ctxt s0 k x lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->setter_tables_from start(lower+1) ->YZp start lower ->lower<=clock x ->reached QG.entry_call start Yce x ->exists ev rec,YpN x ev rec/\w2n rec+104<=w2n ev/\YdT ev/\
YH ev/\scratchStart<=w2n rec.
Proof.
intros D start Prior Saved Setters Rows Low At;assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(YR _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
destruct(YiSr start x C At)as(s&z&Clock&Site&Store&Same&w&V).
destruct(Ybda start s C Site)as(opening&u&frame&done_&ret&Earlier&Open&Enter&Run&Kind& (msg&Msg&Op) &InData&OutData&Path&Prep).
destruct(YbdY start opening msg C Open Op)as(proc&Time&Process&Ptr&_).
pose proof(YcST start proc msg lower Map(YL3 start lower Map Base Prior Saved)ltac:(lia)Process Ptr)as Extent.
pose proof(YcRZ start opening root_open lower Map Base Prior Saved eq_refl Open ltac:(lia))as Arenas.
assert(A:Y8 frame)by(unfold Y8,YaK in*;rewrite(f_equal snd InData:globals frame=globals opening);exact Arenas).
destruct(Yez input ctxt s0 k QG.entry_call(Yi guestFn_frame_open)frame(strlit "ev")D Enter ltac:(cbn;auto))as(parent&Parent).
pose proof(Yez input ctxt s0 k QG.entry_call(Yi guestFn_frame_open)frame(strlit "cur_cont")D Enter ltac:(cbn;auto))as Cur.
destruct(Yd9J frame done_ parent(n2w 0)msg ret(path_mapped _ _ _ _ Map Enter)A Extent Parent Cur Kind Msg Run)as(ev&rec&Returned&Active&Record&Gap&Cells&Value&Floor&Away).
assert(FA:YbQI frame).
{ destruct A as(h&fp&sp& (_&Fp&Sp) &_&_&Lo&Order&Hi&_).
exists fp,sp;auto 8. }
destruct(YbQJ frame done_ ret(YP _ _ C _ _ Enter)FA Run)as(allocated&Exact&Layout).
rewrite Returned in Exact;injection Exact as<-.
destruct(YaXc frame done_ parent(n2w 0)msg ret Parent Cur Kind Msg Run)as(c&r&prev&_&Ec&Rc&_&_&Tag&_).
rewrite Active in Ec;injection Ec as<-;rewrite Record in Rc;injection Rc as<-.
assert(Pub:YpN u ev rec)by(exact(YbPi done_ u ev rec OutData(conj Active(conj Record Tag)))).
assert(Mu:mapped u)by exact(path_mapped _ _ _ _ Map Path).
assert(Foot:forall en,reached preparation u YaY en ->Yy en=Yy u ->YbQd en ev rec/\YbpZ en ev rec).
{ intros en Edge Eq;pose proof(YbPi u en ev rec Eq Pub)as Root;split.
- apply(YboY en ev rec msg(path_mapped _ _ _ _ Mu Edge)Root Cells);[|exact Away].
unfold Yj;rewrite(f_equal fst Eq:memory en=memory u),(f_equal fst OutData:memory u=memory done_);exact Value.
- assert(AtOpen:Y8 done_)by exact(YG7 frame done_ _(path_mapped _ _ _ _ Map Enter)A Run Logic.I).
assert(Entry:Y8 en).
{ unfold Y8,YaK in*;rewrite(f_equal snd Eq:globals en=globals u),(f_equal snd OutData:globals u=globals done_);exact AtOpen. }
assert(Pu:reached QG.entry_call start preparation u)by(eapply reached_child;[exact Path|apply seq_left_run]).
assert(Tu:lower<=clock u)by(pose proof(evaluate_clock _ _ _ _ Prep);lia).
apply(YiSm input ctxt s0 k en lower D Setters ltac:(pose proof(YiRs _ _ _ _ _ _ Prep Edge);lia) (Rows u en Pu Tu Edge Eq ltac:(rewrite Prep;cbn[snd];lia))ev rec msg);try assumption.
2:{ unfold Yj;rewrite(f_equal fst Eq:memory en=memory u),(f_equal fst OutData:memory u=memory done_);exact Value. }
eapply Yn;[eapply reached_child;[exact Path|apply seq_left_run]|exact Edge]. }
pose proof(YbPi s z ev rec Same(Ybpb u s ev rec Mu Pub Gap Cells Foot Prep))as(E&R&K).
destruct(YbK z x _ _ _ _(YdC z _ rec 24 R) (V:eval z(Var Local(strlit "snapshot"))=_)Store)as(_&_&Keep).
destruct(Ybl _ _ _ _ Store)as(_&G);exists ev,rec;split;[|exact(conj Gap(conj Cells(conj Layout Floor)))];unfold YpN;rewrite G;split;[exact E|split;[exact R|]].
unfold Yj;rewrite Keep;[exact K|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq].
Qed.
End QcUm.
Module QcUn.
Import QcUk QcUR QcUl.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab Qmy QbY QNd QQB Qdj QaL QaG QaE.
Import Parameters.
Import Qaa Q2q QvS QacL QaZZ Q9h Qw3 Qc8 Qai Qcw Qav Qau Qch QaEy Qkl Qe9 Qno Qc7 Qik QLN QT5 QjA QjW QaqU QaqV QY Qap Qd5 QjG Qej QdF Qh6 QcC9.
Theorem YiSt input ctxt s0 k x lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->setter_tables_from start(lower+1) ->YZp start lower ->lower<=clock x ->reached QG.entry_call start Yce x ->exists ev rec,FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) /\
YH ev/\scratchStart<=w2n rec/\w2n rec+104<=w2n ev/\YgX x ev(rec+n2w 103)%w.
Proof.
intros D start Prior Saved Setters Rows Low At.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(YR _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
destruct(YiSr start x C At)as(s&z&Clock&Site&Store&Same&w&Snapshot).
destruct(Ybda start s C Site)as(opening&u&frame&done_&ret&Earlier&Open&Enter&Run&Kind& (msg&Msg&Op) &InData&OutData&Path&Prep).
destruct(YbdY start opening msg C Open Op)as(proc&Time&Process&Ptr&_).
pose proof(YcST start proc msg lower Map(YL3 start lower Map Base Prior Saved)ltac:(lia)Process Ptr)as Extent.
pose proof(YcRZ start opening root_open lower Map Base Prior Saved eq_refl Open ltac:(lia))as Arenas.
assert(A:Y8 frame)by(unfold Y8,YaK in*;rewrite(f_equal snd InData:globals frame=globals opening);exact Arenas).
destruct(Yez input ctxt s0 k QG.entry_call(Yi guestFn_frame_open)frame(strlit "ev")D Enter ltac:(cbn;auto))as(parent&Parent).
pose proof(Yez input ctxt s0 k QG.entry_call(Yi guestFn_frame_open)frame(strlit "cur_cont")D Enter ltac:(cbn;auto))as Cur.
pose proof(path_mapped _ _ _ _ Map Enter)as Mf.
destruct(Yd9J frame done_ parent(n2w 0)msg ret Mf A Extent Parent Cur Kind Msg Run)as(ev&rec&Returned&Active&Current&Gap&Cells&Value&Floor&Away).
assert(FA:YbQI frame).
{ destruct A as(h&fp&sp& (_&Fp&Sp) &_&_&Lo&Order&Hi&_).
exists fp,sp;auto 8. }
destruct(YbQJ frame done_ ret(proj1 Mf)FA Run)as(allocated&Exact&Layout).
rewrite Returned in Exact;injection Exact as<-.
destruct(YcNJ frame done_ parent(n2w 0)msg ret Mf Parent Cur Kind Msg Run)as(other&linked&Other&_&Linked&_&_&Logs&AddressOrder).
rewrite Returned in Other;injection Other as<-;rewrite Current in Linked;injection Linked as<-.
set(a:=(rec+n2w 103)%w).
assert(Fit:w2n ev+280<=dimword 64).
{ destruct Layout as(_&Room&_);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
assert(A32:w2n a=w2n rec+103)by(unfold a;apply YvZ;lia).
assert(Above:scratchStart<=w2n a)by lia.
pose proof(YG7 frame done_ _ Mf A Run Logic.I)as DoneArena.
destruct(Ybpf frame done_ ret(proj1 Mf)Run)as(_&cursor&Key&Order).
rewrite Current in Key;injection Key as<-.
assert(OpenedOrder:Yd8(w2n a)(globals done_)).
{ destruct Order as(fp&sp&Fp&Sp&Range);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
assert(StartLogs:YgX done_ ev a).
{ apply(Ye0D done_ ev a Logs);intros l data L Data;pose proof(AddressOrder l data L Data);lia. }
assert(FromOpen:YgX u ev a).
{ apply(YtJ done_ u ev a Layout StartLogs);intros addr _;exact(f_equal(fun m=>m addr)(f_equal fst OutData)). }
pose proof(path_mapped _ _ _ _ Map Path)as Mu.
assert(PrepLogs:YgX s ev a).
{ refine(Ye0H u s ev a(proj1 Mu)Layout FromOpen _ Prep).
intros en result value Depth In Call.
assert(Dp:reached QG.entry_call start YaY en).
{ eapply Yn;[eapply reached_child;[exact Path|apply seq_left_run]|exact Depth]. }
assert(Ev:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev)).
{ rewrite(f_equal snd In:globals en=globals u),(f_equal snd OutData:globals u=globals done_);exact Active. }
assert(Message:Yj en ev 112=panSem.Word msg).
{ unfold Yj;rewrite(f_equal fst In:memory en=memory u),(f_equal fst OutData:memory u=memory done_);exact Value. }
assert(EnLogs:YgX en ev a).
{ apply(YtJ u en ev a Layout FromOpen);intros addr _;exact(f_equal(fun m=>m addr)(f_equal fst In)). }
assert(G:globals en=globals done_)by exact(eq_trans(f_equal snd In)(f_equal snd OutData)).
assert(EnArena:Y8 en)by(unfold Y8,YaK in*;rewrite G;exact DoneArena).
assert(EnOrder:Yd8(w2n a)(globals en))by(rewrite G;exact OpenedOrder).
intros cell Later Region.
pose proof(path_mapped _ _ _ _ Map Dp)as Men.
assert(Pu:reached QG.entry_call start preparation u)by(eapply reached_child;[exact Path|apply seq_left_run]).
assert(Tu:lower<=clock u)by(pose proof(evaluate_clock _ _ _ _ Prep);lia).
refine(Ye0K en result ev msg value cell Men Ev Message Cells Extent _ _(YiSn input ctxt s0 k en lower D Setters ltac:(pose proof(YiRs _ _ _ _ _ _ Prep Depth);lia) (Rows u en Pu Tu Depth In ltac:(rewrite Prep;cbn[snd];lia))ev msg a Dp Ev Message Extent Layout Cells Above EnLogs EnArena EnOrder cell Later Region)Call).
- lia.
- destruct Region as[Below| ->];[lia|rewrite YvZ by lia;lia].
}
assert(Curz:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite(f_equal snd Same:globals z=globals s).
rewrite(ProofBatch0066.QjG.Ye0L u s(strlit "cur_cont")(proj1 Mu)
(proj2 active_writer_table)(proj2 ProofBatch0066.QjG.depth_prepare_keeps_active_pair)Prep).
rewrite(f_equal snd OutData:globals u=globals done_);exact Current. }
assert(Evz:FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev)).
{ rewrite(f_equal snd Same:globals z=globals s).
rewrite(ProofBatch0066.QjG.Ye0L u s(strlit "ev")(proj1 Mu)
(proj1 active_writer_table)(proj1 ProofBatch0066.QjG.depth_prepare_keeps_active_pair)Prep).
rewrite(f_equal snd OutData:globals u=globals done_);exact Active. }
destruct(YbK z x(Yfs(strlit "cur_cont")24)(Var Local(strlit "snapshot"))
(rec+n2w 24)%w w(YdC z _ rec 24 Curz)Snapshot Store)as(_&_&Keep).
destruct(Ybl _ _ _ _ Store)as(_&Globals).
exists ev,rec;rewrite Globals;split;[exact Evz|split;[exact Curz|split;[exact Layout|split;[exact Floor|split;[exact Gap|]]]]].
assert(After:YgX x ev a).
{ apply(YtJ s x ev a Layout PrepLogs);intros addr Later.
rewrite Keep.
- exact(f_equal(fun m=>m addr)(f_equal fst Same)).
- intro Eq;apply(f_equal w2n)in Eq;rewrite YvZ in Eq by lia;lia. }
exact After.
Qed.
Theorem YiSu input ctxt s0 k x lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->setter_tables_from start(lower+1) ->YZp start lower ->lower<=clock x ->reached QG.entry_call start Yce x ->exists ev rec,FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) /\
YgX x ev(rec+n2w 16)%w.
Proof.
intros D start Prior Saved Setters Rows Low At.
destruct(YiSt input ctxt s0 k x lower D Prior Saved Setters Rows Low At)as(ev&rec&E&C&Fr&Floor&Gap&l&data&Older&Rest).
exists ev,rec;split;[exact E|split;[exact C|exists l,data;split;[|exact Rest]]].
destruct Fr as(_&Room&_);change scratchEnd with 2965299200 in Room.
rewrite YvZ in Older by(change(dimword 64)with 18446744073709551616;lia).
rewrite YvZ by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcUn.
Module QcUo.
Import Qbc.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Import Qga Q1p QVq.
Import Parameters.
Import QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEr Quf QKd QqG Qjx QaF QRm QdS QaBN.
Import QgG QyM Q9h Qabu Qjz QFj.
Import QtK Q6f Qbi QcA QaV Qay Qaco.
Import Lia.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma YiSv {F}(en t:state 64 F)rv:evaluate(Yd3h,en)=(Some(panSem.Return rv),t) ->clock t+1<=clock en.
Proof.
change(evaluate(Seq Skip(Seq Yd86 Yd87),en)=(Some(panSem.Return rv),t) ->clock t+1<=clock en).
rewrite Y6w;intro Run.
pose proof(YdBb _ _ _ _ _ _ Run)as NZ.
destruct(Ydv _ _ _ _ _(fun s z w E=>no_return_sound(Yd86,s)eq_refl _ _ E w eq_refl)Run)as(mid&Call&Rest).
destruct(YbE _ _ _ _ _ Call Logic.I)as(vs&p&ls&rt&v&u&_&_&Body&_& ->).
pose proof(evaluate_clock _ _ _ _ Body)as T;change(clock u<=clock en-1)in T.
pose proof(evaluate_clock _ _ _ _ Rest)as L;change(clock t<=clock u)in L;lia.
Qed.
Lemma YiSw:no_return depth_authorizations=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YiSx {F}(en fin entry:state 64 F)rv:code en=Yh ->evaluate(YaY,en)=(Some(panSem.Return rv),fin) ->reached YaY en Yct entry ->clock fin+1<=clock(snd(evaluate(Yct,entry))).
Proof.
intros C Run At.
destruct delegation_body_cut as(Closed&Init&End).
destruct(Yfo _ _ _ Closed _ _ _ _ C Init End At)as(site&x&Call&R&Sub).
rewrite depth_message_origin in R,Run;rewrite Y6w in Run.
destruct(Ya2 _ _ _ _ R)as[(<- &_)|(a&u&Edge&Tail)];[discriminate Call|];inversion Edge;subst.
- rewrite(YaU _ _ nested_delegation_excluded Skip _ _ _ C eq_refl Tail)in Call;discriminate.
- match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
destruct(Ya2 _ _ _ _ Tail)as[(<- &_)|(q&v&E&Path)];[discriminate Call|].
unfold YboW in E,Run;inversion E;subst.
destruct(Yd83 false _ _ _ _ _ _ _ Run)as(val1&z1&Read1&Body1& ->).
match goal with H:eval en _=Some _|- _=>rewrite H in Read1;injection Read1 as<- end.
rewrite depth_environment_shape in Path,Body1.
destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&v&Step&More)];[discriminate Call|];inversion Step;subst.
destruct(Yd83 false _ _ _ _ _ _ _ Body1)as(val2&z2&Read2&Body2& ->).
match goal with H:eval(set_var _ _ _)_=Some _|- _=>rewrite H in Read2;injection Read2 as<- end.
destruct(Ya2 _ _ _ _ More)as[(<- &_)|(q&v&Step' &Rest)];[discriminate Call|];inversion Step';subst.
+destruct(Ydv _ _ _ _ _(fun s z w E=>no_return_sound(depth_authorizations,s)YiSw _ _ E w eq_refl)Body2)as(after&Auth&Suffix).
pose proof(YiSv _ _ _ Suffix)as Tick.
pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ Rest Sub))as B.
rewrite Auth in B;exact(N.le_trans _ _ _ Tick B).
+assert(Code:code v=Yh)by(match goal with H:evaluate(depth_authorizations,_)=(None,_) |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ H)C)end).
pose proof(YaU _ _ nested_delegation_excluded _ _ _ _ Code dispatch_suffix_excludes Rest)as No;rewrite No in Call;discriminate Call.
Qed.
End QcUo.
Module QcUp.
Import QcUF QcUM QcUP.
Import Lia.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import QbNw QRQ QqG Qag Qcc QaF Qah Qap QbY QbMA QbIQ QbIN QbPj QbI5 QbI6 QtK QbIC Qaa QJ Qao Qaf QG QXw QcR QbEB QbEE QQ QN QT QbEF Qab Qav Qaj Qyu Qam Qdj QY QKd QbJR QDb.
Open Scope N_scope.
Local Opaque evaluate.
Import QaF6 Qau Qya Q7n QbX QZs QX5 QbNw Qc7 QbY QXw QNJ QNZ Q6f QaK Qfe Qai QdL QbPs QbPq Qul Qej QcUQ QcUo QcUD QaV QcUC.
Open Scope N_scope.
Definition YiSy {F}(start:state 64 F)lower:=forall prep en,reached QG.entry_call start preparation prep ->lower<=clock prep ->reached preparation prep YaY en ->Yy en=Yy prep ->
(exists rv fin,evaluate(YaY,en)=(Some(panSem.Return rv),fin) /\lower<=clock fin) ->YiRm en.
Theorem YiSz input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->Yg5Y start(lower+1) ->Y9D start(lower+1) ->YiQy start(lower+1) ->YiSy start lower.
Proof.
intros D start U P Catalog Create Writers prep en At Time Step Same(rv&fin&Result&Cut)ev msg te count Active Lo Hi Msg End Te Cnt Pos entry Visit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
split.
2:{ pose proof(Yn _ _ _ _ _ _ Step Visit)as ToEntry.
pose proof(YiSx en fin entry rv(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ At Step))Result Visit)as Bound.
assert(ClockEnd:lower+1<=clock fin+1)by lia.
destruct(YiR0 entry(YiRN entry(lower+1) (N.le_trans _ _ _ ClockEnd Bound)
(Writers prep en entry At Step Same Visit)))as(Cat&Gate&J&Dt&W).
exact(YiRl input ctxt s0 k entry D(Yn _ _ _ _ _ _ At ToEntry)Cat Gate J Dt W). }
exact(Yg5R input ctxt s0 k prep en lower ev msg te count D U P(Yg5a start(lower+1)M(Yae _ _ _ D)U P Catalog Create)At Time Same Active Msg Te Cnt Pos).
Qed.
End QcUp.
Module Qk6.
Import QcUF QcUM QaM.
Import Lia.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import QbNw QRQ QqG Qag Qcc QaF Qah Qap QbY QbMA QbIQ QbIN QbPj QbI5 QbI6 QtK QbIC Qaa QJ Qao Qaf QG QXw QcR QbEB QbEE QQ QN QT QbEF Qab Qav Qaj Qyu Qam Qdj QY QKd QbJR QDb.
Open Scope N_scope.
Local Opaque evaluate.
Import QaF6 Qau Qya Q7n QbX QZs QX5 QbNw Qc7 QbY QXw QNJ QNZ Q6f QaK Qfe Qai QdL QbPs QbPq Qul Qej QcUQ QcUo QcUD QaV QcUC.
Open Scope N_scope.
Import QcUp QcUR.
 
Definition Yh3 {F}(start:state 64 F)lower:=YZp start lower/\YiSy start lower.
Lemma Ynb {F}(start:state 64 F)low high:low<=high ->Yh3 start low ->Yh3 start high.
Proof.
intros Le(Exit&Ret);split.
- intros prep en At Time Step Same E;exact(Exit prep en At ltac:(lia)Step Same ltac:(lia)).
- intros prep en At Time Step Same(rv&fin&Done&Last).
exact(Ret prep en At ltac:(lia)Step Same(ex_intro _ rv(ex_intro _ fin(conj Done(N.le_trans _ _ _ Le Last))))).
Qed.
Theorem YiT0 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->Yg5Y start(lower+1) ->Y9D start(lower+1) ->YiQy start(lower+1) ->Yh3 start lower.
Proof.
intros D start U P Cat Create Sites.
exact(conj(YiRo input ctxt s0 k lower D U P Cat Create Sites)
(YiSz input ctxt s0 k lower D U P Cat Create Sites)).
Qed.
 
Theorem YiT1 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->Yg5Y start(lower+1) ->Y9D start(lower+1) ->
(lower<=clock start ->YiQy start(lower+1)) ->Yh3 start lower.
Proof.
intros D start U P Cat Create Sites.
destruct(N.le_gt_cases lower(clock start))as[InRange|Past].
- exact(YiT0 input ctxt s0 k lower D U P Cat Create(Sites InRange)).
- split;intros prep en At Time;pose proof(YaE _ _ _ _ At);lia.
Qed.
End Qk6.
Module QcUq.
Import QcUP Qej.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQB QaU Q9h QqG QgI Qbe Qah QcD Qdj Qn3 QdN Qbu QQ7 Qbn QbY Qap Qd5 QaG QaL Qak QY QU Qcc Qag QJ Qao Qaf Qab QQ Qbt QG QN QT QbX Qdd QcY Qam.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yh guestAst.
Import QaqV QaF Qacn QdH QaA5 Qbl Qaj Qaa QaM Qai Qau QbS.
Import QaK Qga Q0c QNz Qk1 QmL QbAM QX5 Qak7 Qe2 QdF Qh6 QZp Qi0 QqG QKd QtK QaEr QaF3 QbY QPW QJ Qao Qn3 QZ Qav Qacm Qbn Qah.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZs Qe2 QX5 Q0c QXw QcR QdF Qh6 Qap QAa QG QQ QT QN QJ QZ Qav Qaj QU QY Qaa Qac QdG Qn3 Qga QKd QCM Qvr QtK Quf QYa Q94 QJx QBc QJs Qao QQv Qmy QmL QVi Qw7 QC5 Qai QaK Qdj QbX Qah Qaf QqG QNJ QNZ Qag Qcc QVv QCq.
Open Scope N_scope.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qe2 QX5 Q0c QXw QdF Qh6 Qap QAa QG QQ QT QN QJ Qav Qaj QU QY Qaa Qac QdG Qn3 Qga QKd QCM Qvr QtK Quf QYa Q94 QJx QBc QJs Qao QQv Qmy QmL QVi Qw7 QC5 Qai QaK Qdj QbX Qah Qaf QqG QNJ QNZ Qag Qcc QVv QCq Qab QZ QcR QbPj QZs.
Open Scope N_scope.
Import Qn4 QbPj QaA9 QbH QPW QaF QAl QCb Qe2 QaF6 Qau Qaz Qap QRQ Qi0 QbD QbY QjG QdL.
Example opening_arena_check:arena_check(Yqn YbQn(strlit "frame_new"))Yfv=true.
Proof. vm_compute;reflexivity. Qed.
Import Qn4 QoH QcUp.
Definition YiT2 {F}(field:word 64->word 64->Prop)(start:state 64 F)lower:=forall prep en ev rec msg,reached QG.entry_call start preparation prep ->lower<=clock prep ->opened_child_layout prep ev ->FLOOKUP(globals prep)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec+104<=w2n ev ->reached preparation prep YaY en ->Yy en=Yy prep ->
(exists rv fin,evaluate(YaY,en)=(Some(panSem.Return rv),fin) /\lower<=clock fin) ->Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->
(forall a,a=(ev+n2w 112)%w \/field ev a ->YfBu en msg a).
Definition YiT3 {F}:=@YiT2 F Yevf.
Definition YiT4 {F}:=@YiT2 F YfBj.
Theorem YiT5 input ctxt s0 k lower(field:word 64->word 64->Prop):
(forall ev a,field ev a ->YfBk ev a) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->YiT2 field start lower ->forall s en fin ev rec v,reached QG.entry_call start preparation s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->reached preparation s YaY en ->Yy en=Yy s ->evaluate(YaY,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->forall a,field ev a ->memory fin a=memory en a.
Proof.
intros Class D start U P Setters Sites prep en fin ev rec v Site Ev Cur Fr Gap Inside Same Run Cut a Field.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Site Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me;pose proof(proj1 Me)as C.
assert(Time:lower<=clock prep)by(pose proof(YaE _ _ _ _ Inside);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(Yd9I input ctxt s0 k prep ev lower D U P Site Time Ev)as(msg&Value&Ext).
assert(A:YF en ev)by(unfold YF in*;now rewrite(f_equal snd Same:globals en=globals prep)).
assert(V:Yj en ev 112=panSem.Word msg)by(unfold Yj in*;now rewrite(f_equal fst Same:memory en=memory prep)).
assert(Cells:YdT ev)by(apply YkQ;rewrite<-(proj2 Me);apply(Ycg en ev _ Me Fr);[lia|reflexivity|lia|reflexivity]).
assert(Layout:opened_child_layout prep ev)by(exact(conj Fr(conj Ev(ex_intro _ rec(conj Cur Gap))))).
pose proof(Sites prep en ev rec msg Site Time Layout Cur Gap Inside Same(ex_intro _ v(ex_intro _ fin(conj Run Cut)))V Ext)as Auth.
assert(Init:Qacm.word_locals start).
{ change(Qacm.word_locals s0);eapply YfBo;[exact D|apply YdAt]. }
assert(Range:w2n ev+280<dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(High:w2n ev<=w2n a).
{ destruct(YfBl _ _(Class ev a Field))as(i&Fits& ->);rewrite Yq by(cbn in Fits;intuition lia);lia. }
assert(Away:forall i,List.In i[48;56;80;64;72;184;192] ->a<>(ev+n2w i)%w).
{ destruct(YfBl _ _(Class ev a Field))as(i&Fits& ->);intros j J Eq;apply(f_equal w2n)in Eq.
rewrite !Yq in Eq by(cbn in Fits,J;intuition lia);cbn in Fits,J;intuition lia. }
assert(Delegate:forall p s args b ls rt,reached YaY en p s ->YN p(strlit "set_delegation")args ->QJ.entry_call s(strlit "set_delegation")args b ls rt ->forall cell,cell=(ev+n2w 112)%w \/cell=a ->Ye0 b(set_locals ls(dec_clock s))cell).
{ intros p s args b ls rt At Here Enter cell Choice.
refine(YfBv input ctxt s0 k en ev msg cell D Hit A Cells V _ _ _ p s args b ls rt At Here Enter).
- destruct Choice as[->| ->];[rewrite Yq by lia|];pose proof(proj1 Fr);lia.
- intros i J;destruct Choice as[->| ->];[|apply Away;exact(in_or_app[48;56;80] [64;72;184;192]i(or_intror J))].
intro E;apply(f_equal w2n)in E;destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yq in E by lia;lia.
- apply Auth;destruct Choice as[->| ->];auto. }
apply(YfBn en fin ev msg v a Me A V Cells Fr Ext(Class ev a Field));[| |exact Run].
- intros p x At;exact(proj1(YdB0 QG.entry_call start p x(proj1 M)eq_refl Init(Yn _ _ _ _ _ _ Hit At))).
- intros site f args x body ls rt r z Sel Here At Enter Body Good.
unfold YDt in Sel;apply orb_true_iff in Sel as[S|S];apply bool_decide_spec in S;subst f.
+exact(Yg3 body(set_locals ls(dec_clock x))a(YP _ _ C _ _ At)
(Delegate site x args body ls rt At Here Enter a(or_intror eq_refl))(_,_) (reached_root _ _)
(Qbt.checked_callee _ _ _ _ _ _(YP _ _ C _ _ At)Enter)r z Body).
+pose proof Enter as(vs&Args&Lookup&Tick).
assert(Fn:FLOOKUP Yh(strlit "prepare_dispatch")=Some([],(YaI,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(YP _ _ C _ _ At)Fn Lookup)as ->.
set(entry:=set_locals ls(dec_clock x))in*.
assert(R:reached YaY en YaI entry).
{ eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(Msg:Yj x ev 112=panSem.Word msg).
{ apply(Yboe en x ev msg site args C V);try assumption.
apply(Ybog en ev msg Me A Cells V Ext(proj1 Fr)).
intros;eapply Delegate;try eassumption;now left. }
pose proof(proj2(Yal _ _(proj1 active_writer_table)_ en _ _ C depth_keeps_active At))as G.
pose proof(Ydfc start prep en entry lower ev rec a M(Yae _ _ _ D)U P Site Time Layout Inside Same R Cur ltac:(lia))as Ord.
pose proof(Yn _ _ _ _ _ _ Hit R)as Global.
assert(Floor:scratchStart<=w2n a)by(pose proof(proj1 Fr);lia).
assert(End:lower+1<=clock z+1)by(pose proof(YiRq _ _ _ _ _ _ _ _ Run R Body);lia).
exact(YfBq input ctxt s0 k entry ev msg a r z D Global(eq_trans G A)Cells Msg Ext Floor Away(YbqO entry a _(path_mapped _ _ _ _ Me R)Ord)
(Yd7N input ctxt s0 k entry a _ D Global Floor Ord(timed_setter_frames start entry z r(lower+1)a Setters Global Body Good End))Body Good).
Qed.
Theorem YiT6 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->YiT3 start lower ->YfBi start lower.
Proof. exact(YiT5 input ctxt s0 k lower Yevf(fun ev a H=>or_introl H)). Qed.
Definition YiT7 {F}(start:state 64 F)lower:=forall prep en ev rec msg,reached QG.entry_call start preparation prep ->lower<=clock prep ->opened_child_layout prep ev ->FLOOKUP(globals prep)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec+104<=w2n ev ->reached preparation prep YaY en ->Yy en=Yy prep ->
(exists rv fin,evaluate(YaY,en)=(Some(panSem.Return rv),fin) /\lower<=clock fin) ->Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->forall a,a=(ev+n2w 112)%w \/YfBk ev a ->Yg4D en msg a.
Theorem YiT8 input ctxt s0 k lower field:
(forall ev a,field ev a ->YfBk ev a) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YiT7 start lower ->YiT2 field start lower.
Proof.
intros Class D start Sites prep en ev rec msg Root Time Layout Cur Gap Depth Same Exit Msg Ext addr Choice.
assert(Field:addr=(ev+n2w 112)%w \/YfBk ev addr)by(destruct Choice;[now left|right;now apply Class]).
pose proof(Sites prep en ev rec msg Root Time Layout Cur Gap Depth Same Exit Msg Ext addr Field)as Raw.
intros te count T Cnt Pos entry InDeleg site s f args b ls rt Site Call Sel Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Root Depth)as Hit.
pose proof(Yn _ _ _ _ _ _ Hit InDeleg)as At.
destruct Layout as((Lo&Hi&Al) &Ev&_).
assert(Off:exists i,List.In i[112;8;16;232;24;32;40] /\ addr=(ev+n2w i)%w).
{ destruct Field as[Eq|F];[exists 112;split;[now left|exact Eq]|].
destruct(YfBl _ _ F)as(i&I&E);exists i;split;[now right|exact E]. }
destruct Off as(i&Off&Eq).
change(w2n ev+280<=2965299200)in Hi.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(High:scratchStart<=w2n addr)by(rewrite Eq,Yq by(cbn in Off;intuition lia);lia).
apply(YfXU Yct entry b(set_locals ls(dec_clock s))addr(YbN _ _ _ _ _ _ _ _ _ Site Call Enter)).
pose proof(proj2(Yal _ _(proj1 active_writer_table)_ en _ _(YP _ _(proj1 M)_ _ Hit)depth_keeps_active InDeleg))as G.
assert(Active:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(now rewrite(f_equal snd Same:globals en=globals prep)).
refine(YfXT input ctxt s0 k entry ev addr D At(eq_trans G Active)High _ _).
- intros j J Bad;rewrite Eq in Bad;apply(f_equal w2n)in Bad;rewrite !Yq in Bad by(cbn in Off,J;intuition lia).
cbn in Off,J;intuition lia.
- intros q u g xs body loc sh Visit Here SelG Diff E;destruct(YbpD g SelG)as[->|[->|Other]].
+exact(Ybp9 start u q xs body loc sh addr M(Yae _ _ _ D)(Yn _ _ _ _ _ _ At Visit)Here E High).
+exact(YbpB input ctxt s0 k entry q u xs body loc sh addr D At Visit Here E High).
+exact(Raw te count T Cnt Pos entry InDeleg q u g xs body loc sh Visit Here Other Diff E).
Qed.
Theorem YiT9 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->YiSy start lower ->YiT7 start lower.
Proof.
intros D start U P Raw prep en ev rec msg Root Time Layout Cur Gap Depth Same Exit Msg Ext addr Field
te count T Cnt Pos entry Deleg site s f args b ls rt Hit Here Class Diff Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Root Depth)as At.
pose proof(proj1 Layout)as Record.
assert(Active:YF en ev)by(unfold YF;rewrite(f_equal snd Same:globals en=globals prep);exact(proj1(proj2 Layout))).
assert(Room:w2n ev+280<=dimword 64)by(destruct Record as(_&Hi&_);unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Cells:YdT ev).
{ split;[exact Room|intros i Range Align;pose proof(path_mapped _ _ _ _ M At)as Me;rewrite<-(proj2 Me);exact(Yg1W en ev Me Record i ltac:(lia)Align)]. }
assert(Off:exists i,List.In i[112;8;16;232;24;32;40] /\ addr=(ev+n2w i)%w).
{ destruct Field as[Eq|F];[exists 112;split;[now left|exact Eq]|];destruct(YfBl _ _ F)as(i&I&E);exists i;split;[now right|exact E]. }
destruct Off as(i&Off& ->).
apply(YfXU Yct entry b _ _(YbN _ _ _ _ _ _ _ _ _ Hit Here Enter)).
refine(YiRn input ctxt s0 k en entry ev msg _ D(Raw prep en Root Time Depth Same Exit)At Deleg(preparation_depth_arenas start prep en lower M(Yae _ _ _ D)U P Root Time Same)Active(proj1 Record)Cells Msg Ext _ _ _).
- rewrite Yq by(cbn in Off;intuition lia);pose proof(proj1 Record);lia.
- apply(Yg5B start en rec _(proj1 M)At);[rewrite(f_equal snd Same:globals en=globals prep);exact Cur|].
rewrite Yq by(cbn in Off;intuition lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(cbn in Off,J;intuition lia);cbn in Off,J;intuition lia.
Qed.
End QcUq.
Module QcUr.
Import QcUp QcUP QcUq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbY QtK QbPj Qav QcR QZ QaF Qaj QQ Qab Qai QRQ QoH Qej Qaa QN QZs QG.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YiTA input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->YiSy start lower ->YiT2(fun ev a=>a=(ev+n2w 136)%w)start lower.
Proof.
intros D start U P Raw prep en ev rec msg Root Time Layout Cur Gap Depth Same Exit Msg Ext addr Field
te count T Cnt Pos entry Deleg site s f args b ls rt Hit Here Class Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Root Depth)as At.
pose proof(proj1 Layout)as Record.
assert(Active:YF en ev)by(unfold YF;rewrite(f_equal snd Same:globals en=globals prep);exact(proj1(proj2 Layout))).
assert(Room:w2n ev+280<=dimword 64)by(destruct Record as(_&Hi&_);unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Cells:YdT ev).
{ split;[exact Room|intros i Range Align;pose proof(path_mapped _ _ _ _ M At)as Me;rewrite<-(proj2 Me);exact(Yg1W en ev Me Record i ltac:(lia)Align)]. }
assert(Off:exists i,List.In i[112;136] /\ addr=(ev+n2w i)%w).
{ destruct Field as[Eq|Eq];[exists 112|exists 136];split;cbn;auto. }
destruct Off as(i&Off& ->).
apply(YfXU Yct entry b _ _(YbN _ _ _ _ _ _ _ _ _ Hit Here Enter)).
refine(YiRn input ctxt s0 k en entry ev msg _ D(Raw prep en Root Time Depth Same Exit)At Deleg(preparation_depth_arenas start prep en lower M(Yae _ _ _ D)U P Root Time Same)Active(proj1 Record)Cells Msg Ext _ _ _).
- rewrite Yq by(cbn in Off;intuition lia);pose proof(proj1 Record);lia.
- apply(Yg5B start en rec _(proj1 M)At);[rewrite(f_equal snd Same:globals en=globals prep);exact Cur|].
rewrite Yq by(cbn in Off;intuition lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(cbn in Off,J;intuition lia);cbn in Off,J;intuition lia.
Qed.
End QcUr.
Module QcUs.
Import QcUp QcUP QcUq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQB QaU Q9h QqG QgI Qbe Qah QcD Qdj Qn3 QdN Qbu QQ7 Qbn QbY Qap Qd5 QaG QaL Qak QY QU Qcc Qag QJ Qao Qaf Qab QQ Qbt QG QN QT QbX Qdd QcY Qam.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yh guestAst.
Import QaqV QaF Qacn QdH QaA5 Qbl Qaj Qaa QaM Qai Qau QbS.
Import QaK Qga Q0c QNz Qk1 QmL QbAM QX5 Qak7 Qe2 QdF Qh6 QZp Qi0 QqG QKd QtK QaEr QaF3 QbY QPW QJ Qao Qn3 QZ Qav Qacm Qbn Qah.
 
Theorem YiTB input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->YiT2(fun ev a=>a=(ev+n2w 136)%w)start lower ->forall prep en ev rec,reached QG.entry_call start preparation prep ->lower<=clock prep ->YF prep ev ->FLOOKUP(globals prep)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->reached preparation prep YaY en ->Yy en=Yy prep ->
(exists rv fin,evaluate(YaY,en)=(Some(panSem.Return rv),fin) /\lower<=clock fin) ->Ye0I en(ev+n2w 136)%w.
Proof.
intros D start U P Setters Sites prep en ev rec Site Time Ev Cur Fr Gap Inside Same Exit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Site Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me;pose proof(proj1 Me)as C.
destruct(Yd9I input ctxt s0 k prep ev lower D U P Site Time Ev)as(msg&Value&Ext).
assert(A:YF en ev)by(unfold YF in*;now rewrite(f_equal snd Same:globals en=globals prep)).
assert(V:Yj en ev 112=panSem.Word msg)by(unfold Yj in*;now rewrite(f_equal fst Same:memory en=memory prep)).
assert(Cells:YdT ev)by(apply YkQ;rewrite<-(proj2 Me);apply(Ycg en ev _ Me Fr);[lia|reflexivity|lia|reflexivity]).
assert(Layout:opened_child_layout prep ev)by(exact(conj Fr(conj Ev(ex_intro _ rec(conj Cur Gap))))).
pose proof(Sites prep en ev rec msg Site Time Layout Cur Gap Inside Same Exit V Ext)as Auth.
assert(Range:w2n ev+280<dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
set(a:=(ev+n2w 136)%w).
assert(Ha:w2n a=w2n ev+136)by(unfold a;rewrite Yq by lia;reflexivity).
assert(Away:forall i,List.In i[48;56;80;64;72;184;192] ->a<>(ev+n2w i)%w).
{ intros j J Eq;apply(f_equal w2n)in Eq;rewrite Ha,Yq in Eq by(cbn in J;intuition lia);cbn in J;intuition lia. }
assert(Delegate:forall p s args b ls rt,reached YaY en p s ->YN p(strlit "set_delegation")args ->QJ.entry_call s(strlit "set_delegation")args b ls rt ->forall cell,cell=(ev+n2w 112)%w \/cell=a ->Ye0 b(set_locals ls(dec_clock s))cell).
{ intros p s args b ls rt At Here Enter cell Choice.
refine(YfBv input ctxt s0 k en ev msg cell D Hit A Cells V _ _ _ p s args b ls rt At Here Enter).
- destruct Choice as[->| ->];[rewrite Yq by lia|rewrite Ha];pose proof(proj1 Fr);lia.
- intros i J;destruct Choice as[->| ->];[|apply Away;exact(in_or_app[48;56;80] [64;72;184;192]i(or_intror J))].
intro E;apply(f_equal w2n)in E;destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yq in E by lia;lia.
- apply Auth;destruct Choice as[->| ->];auto. }
intros site f args x body ls rt r z Sel Here At Enter Body Good.
unfold YDt in Sel;apply orb_true_iff in Sel as[S|S];apply bool_decide_spec in S;subst f.
- exact(Yg3 body(set_locals ls(dec_clock x))a(YP _ _ C _ _ At)
(Delegate site x args body ls rt At Here Enter a(or_intror eq_refl))(_,_) (reached_root _ _)
(Qbt.checked_callee _ _ _ _ _ _(YP _ _ C _ _ At)Enter)r z Body).
- pose proof Enter as(vs&Args&Lookup&Tick).
assert(Fn:FLOOKUP Yh(strlit "prepare_dispatch")=Some([],(YaI,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(YP _ _ C _ _ At)Fn Lookup)as ->.
set(entry:=set_locals ls(dec_clock x))in*.
assert(R:reached YaY en YaI entry).
{ eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(Msg:Yj x ev 112=panSem.Word msg).
{ apply(Yboe en x ev msg site args C V);try assumption.
apply(Ybog en ev msg Me A Cells V Ext(proj1 Fr)).
intros;eapply Delegate;try eassumption;now left. }
pose proof(proj2(Yal _ _(proj1 active_writer_table)_ en _ _ C depth_keeps_active At))as G.
pose proof(Ydfc start prep en entry lower ev rec a M(Yae _ _ _ D)U P Site Time Layout Inside Same R Cur ltac:(lia))as Ord.
pose proof(Yn _ _ _ _ _ _ Hit R)as Global.
assert(Floor:scratchStart<=w2n a)by(pose proof(proj1 Fr);lia).
assert(End:lower+1<=clock z+1)by(destruct Exit as(rv&fin&Run&Cut);pose proof(YiRq _ _ _ _ _ _ _ _ Run R Body);lia).
exact(YfBq input ctxt s0 k entry ev msg a r z D Global(eq_trans G A)Cells Msg Ext Floor Away(YbqO entry a _(path_mapped _ _ _ _ Me R)Ord)
(Yd7N input ctxt s0 k entry a _ D Global Floor Ord(timed_setter_frames start entry z r(lower+1)a Setters Global Body Good End))Body Good).
Qed.
End QcUs.
Module QcUt.
Import QcUp QcUP QcUq QcUs QcUk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QSf QY QT QbY Qc7 QaqV Qd5 Qav Qax Qcc QjA QZ QbD Qap QjW QfQ QaF Qaj Qco QbL QacL QV7 QbG QQ QbS QaK Q2q Qw3 Qdj QbDT QLN Qno Qk1 Qfl Qs5 Qab Qai QvS QaE QfE Qbl QPW QbBQ Qej QcC9 Q5J QdF Qh6 QJ Qah QpD Qkl Qb4 QmL Qfe Qe9 QbEz Qaa QN QG Qat QjG Qau.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yh guestAst.
Local Example prepare_heap_checks:YjY[]YaY=true/\Yhm YaY=true/\
excludes_site Yl1 Ymb YaY=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
 
Theorem YiTC input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->YiT2(fun ev a=>a=(ev+n2w 136)%w)start lower ->YiSy start lower ->forall prep en fin ev rec cut v,reached QG.entry_call start preparation prep ->lower<=clock prep ->YF prep ev ->FLOOKUP(globals prep)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->reached preparation prep YaY en ->Yy en=Yy prep ->scratchStart<=w2n cut ->w2n cut<w2n ev ->YgX en ev cut ->Y8 en ->Yd8(w2n cut)(globals en) ->Ycu en ev rec ->
(forall a,Yed en ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/(w2n cut<w2n a/\w2n a<w2n ev)) ->evaluate(YaY,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->Ycu fin ev rec/\(forall a,Yed fin ev a ->Yed en ev a) /\
memory fin(ev+n2w 88)%w=memory en(ev+n2w 88)%w.
Proof.
intros D start U P Setters Auth136 Rows prep en fin ev rec cut v Site Time Ev Cur Fr Gap Inside Same Low Below Fresh Arena Order Pk Where Run Exit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Site Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me;pose proof(proj1 Me)as C.
destruct(Yd9I input ctxt s0 k prep ev lower D U P Site Time Ev)as(msg&Value&Ext).
assert(A:YF en ev)by(unfold YF in*;now rewrite(f_equal snd Same:globals en=globals prep)).
assert(V:Yj en ev 112=panSem.Word msg)by(unfold Yj in*;now rewrite(f_equal fst Same:memory en=memory prep)).
assert(Cells:YdT ev)by(apply YkQ;rewrite<-(proj2 Me);apply(Ycg en ev _ Me Fr);[lia|reflexivity|lia|reflexivity]).
pose proof(YiTB input ctxt s0 k lower D U P Setters Auth136 prep en ev rec Site Time Ev Cur Fr Gap Inside Same(ex_intro _ v(ex_intro _ fin(conj Run Exit))))as Out136.
assert(Range:w2n ev+280<dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
pose proof(YQ _ _ _ _ Run Me)as Mf.
assert(Keep:forall a,Yed en ev a ->memory fin a=memory en a).
{ intros a O.
assert(Cell:scratchStart<=w2n a/\w2n a<w2n ev+192/\Ye0I en a).
{ destruct(Where a O)as[->|[->|(Hi&Lo)]].
- rewrite Yq by lia;split;[lia|split;[lia|]].
apply(YiSn input ctxt s0 k en lower D Setters ltac:(rewrite Run;exact Exit) (Rows prep en Site Time Inside Same(ex_intro _ v(ex_intro _ fin(conj Run Exit))))ev msg cut Hit A V Ext Fr Cells Low Fresh Arena Order);[rewrite Yq by lia;lia|right;reflexivity].
- rewrite Yq by lia;split;[lia|split;[lia|exact Out136]].
- split;[lia|split;[lia|]].
exact(YiSn input ctxt s0 k en lower D Setters ltac:(rewrite Run;exact Exit) (Rows prep en Site Time Inside Same(ex_intro _ v(ex_intro _ fin(conj Run Exit))))ev msg cut Hit A V Ext Fr Cells Low Fresh Arena Order a Hi(or_introl Lo)). }
destruct Cell as(Sc&Bl&Calls).
exact(Ye0K en fin ev msg v a Me A V Cells Ext Sc Bl Calls Run). }
assert(O88:Yed en ev(ev+n2w 88)%w)by(destruct Pk as(tab&keys&nodes&ord&cap&size&stride&P136&_);left;exists tab;split;[exact P136|left;reflexivity]).
split;[|split;[intros a O;exact(Y53 en fin ev rec a Pk Keep O)|exact(Keep _ O88)]].
apply(Yns en fin ev rec Pk(Yz6 en fin Me Mf));[|exact Keep].
intros low L;destruct prepare_heap_checks as(Marks&Pure&No).
exact(YVC YaY en fin low _ C Marks Pure No L Run I).
Qed.
 
Theorem YiTD input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->YiT2(fun ev a=>a=(ev+n2w 136)%w)start lower ->YiSy start lower ->forall prep s ev rec cut,reached QG.entry_call start preparation prep ->lower<=clock prep ->YF prep ev ->FLOOKUP(globals prep)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n cut ->w2n cut<w2n ev ->
(forall en,reached preparation prep YaY en ->Yy en=Yy prep ->YgX en ev cut/\Y8 en/\Yd8(w2n cut)(globals en)) ->Ycu prep ev rec ->
(forall a,Yed prep ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/(w2n cut<w2n a/\w2n a<w2n ev)) ->evaluate(preparation,prep)=(None,s) ->lower<=clock s ->Ycu s ev rec/\(forall a,Yed s ev a ->Yed prep ev a) /\
memory s(ev+n2w 88)%w=memory prep(ev+n2w 88)%w.
Proof.
intros D start U P Setters Auth136 Rows prep s ev rec cut Site Time Ev Cur Fr Gap Low Below Hyp Pk Where Run Exit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Mp.
pose proof(YQ _ _ _ _ Run Mp)as Ms.
destruct(QaE.YaL YI preparation prep)as(cost&Work).
destruct(YBp prep s cost(proj1 Mp)Run Work)as[(Same&_)|(en&z&value&i&Ce&In&Call&W&Out&Cost&Dom&Visit)].
- destruct(YfIb prep s ev rec Same Mp Ms Pk)as(A&B);split;[exact A|split;[exact B|exact(f_equal(fun m=>m(ev+n2w 88)%w)(f_equal fst Same))]].
- assert(Men:mapped en)by(split;[exact Ce|rewrite Dom;exact(proj2 Mp)]).
destruct(YfIb prep en ev rec In Mp Men Pk)as(Pen&Oen).
destruct(Hyp en Visit In)as(Fresh&Arena&Order).
destruct(YiTC input ctxt s0 k lower D U P Setters Auth136 Rows prep en z ev rec cut value
Site Time Ev Cur Fr Gap Visit In Low Below Fresh Arena Order Pen(fun a A=>Where a(Oen a A))Call ltac:(pose proof(Ya6 _ _ _ _ _ _ _ _ Visit Run Call);lia))as(Pz&Oz&Kz).
pose proof(YQ _ _ _ _ Call Men)as Mz.
destruct(YfIb z s ev rec Out Mz Ms Pz)as(Ps&Os).
split;[exact Ps|split;[intros a A;exact(Oen a(Oz a(Os a A)))|]].
rewrite(f_equal(fun m=>m(ev+n2w 88)%w)(f_equal fst Out:memory s=memory z)),Kz;exact(f_equal(fun m=>m(ev+n2w 88)%w)(f_equal fst In:memory en=memory prep)).
Qed.
 
Theorem YiTE input ctxt s0 k x lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->YiT2(fun ev a=>a=(ev+n2w 136)%w)start lower ->YiSy start lower ->YfBi start lower ->lower+1<=clock x ->reached QG.entry_call start Yce x ->exists ev rec l,FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) /\
YH ev/\scratchStart<=w2n rec/\w2n rec+104<=w2n ev/\Ycu x ev rec/\
(forall a,Yed x ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/(w2n rec+104<=w2n a/\w2n a<w2n ev)) /\
YCH x ev rec l/\Yj x ev 88=panSem.Word l.
Proof.
intros D start U P Setters Auth136 Rows OpF Low At.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(YR _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
destruct(YbdZ start x C At)as(s&z&Clock&Site&Store&Same&w&Snapshot).
destruct(Ybda start s C Site)as(opening&u&frame&done_&ret&Earlier&Open&Enter&Run&Kind& (msg&Msg&Op) &InData&OutData&Path&Prep).
destruct(YbdY start opening msg C Open Op)as(proc&Time&Process&Ptr&_).
pose proof(YcST start proc msg(lower+1)Map(YL3 start(lower+1)Map Base U P)ltac:(lia)Process Ptr)as Extent.
pose proof(YcRZ start opening root_open(lower+1)Map Base U P eq_refl Open ltac:(lia))as Arenas.
assert(A:Y8 frame)by(unfold Y8,YaK in*;rewrite(f_equal snd InData:globals frame=globals opening);exact Arenas).
destruct(Yez input ctxt s0 k QG.entry_call(Yi guestFn_frame_open)frame(strlit "ev")D Enter ltac:(cbn;auto))as(parent&Parent).
pose proof(Yez input ctxt s0 k QG.entry_call(Yi guestFn_frame_open)frame(strlit "cur_cont")D Enter ltac:(cbn;auto))as Prev.
pose proof(Yez input ctxt s0 k QG.entry_call(Yi guestFn_frame_open)frame(strlit "evm_empty")D Enter ltac:(cbn;auto))as EmptyFrame.
pose proof(path_mapped _ _ _ _ Map Enter)as Mf.
destruct(Yd9J frame done_ parent(n2w 0)msg ret Mf A Extent Parent Prev Kind Msg Run)as(ev&rec&Returned&Active&Current&Gap&Cells&Value&Floor&Away).
assert(FA:YbQI frame).
{ destruct A as(h&fp&sp& (_&Fp&Sp) &_&_&Lo&Order&Hi&_).
exists fp,sp;auto 8. }
destruct(YbQJ frame done_ ret(proj1 Mf)FA Run)as(allocated&Exact&Layout).
rewrite Returned in Exact;injection Exact as<-.
set(a:=(rec+n2w 103)%w).
assert(Fit:w2n ev+280<=dimword 64).
{ destruct Layout as(_&Room&_);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
assert(A32:w2n a=w2n rec+103)by(unfold a;apply YvZ;lia).
assert(Above:scratchStart<=w2n a)by lia.
assert(Below:w2n a<w2n ev)by lia.
pose proof(YG7 frame done_ _ Mf A Run Logic.I)as DoneArena.
destruct(Ybpf frame done_ ret(proj1 Mf)Run)as(_&cursor&Key&Order).
rewrite Current in Key;injection Key as<-.
assert(OpenedOrder:Yd8(w2n a)(globals done_)).
{ destruct Order as(fp&sp&Fp&Sp&Range);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
destruct(YcNJ frame done_ parent(n2w 0)msg ret Mf Parent Prev Kind Msg Run)as(other&linked&Other&_&Linked&_&_&Logs&AddressOrder).
rewrite Returned in Other;injection Other as<-;rewrite Current in Linked;injection Linked as<-.
assert(StartLogs:YgX done_ ev a).
{ apply(Ye0D done_ ev a Logs);intros l data L Data;pose proof(AddressOrder l data L Data);lia. }
assert(FromOpen:YgX u ev a).
{ apply(YtJ done_ u ev a Layout StartLogs);intros addr _;exact(f_equal(fun m=>m addr)(f_equal fst OutData)). }
pose proof(path_mapped _ _ _ _ Map Path)as Mu.
pose proof(YQ _ _ _ _ Run Mf)as Md.
assert(EmptyDone:Ybh done_).
{ pose proof(Yez input ctxt s0 k QG.entry_call _ u(strlit "evm_empty")D Path ltac:(cbn;auto))as(e&Ee).
exists e;rewrite<-(f_equal snd OutData:globals u=globals done_);exact Ee. }
destruct(YfAR input ctxt s0 k frame done_(n2w 0)msg ret D Enter Kind Msg Run DoneArena EmptyDone)as(child&rec' &Ret' &Cur' &_&Full).
rewrite Returned in Ret';injection Ret' as<-;rewrite Current in Cur';injection Cur' as<-.
pose proof(Full ltac:(destruct Layout as(_&Roof&_);lia))as Pd.
destruct(YfTC input ctxt s0 k frame done_(n2w 0)msg ret D Enter Kind Msg Run DoneArena EmptyDone)as(child&rec' &Ret' &Cur' &Where).
rewrite Returned in Ret';injection Ret' as<-;rewrite Current in Cur';injection Cur' as<-.
destruct(YfAn frame done_ parent(n2w 0)msg ret Mf EmptyFrame Parent Prev Kind Msg Run)as(child&rec' &l&Ret' &Cur' &L88&Pl).
rewrite Returned in Ret';injection Ret' as<-;rewrite Current in Cur';injection Cur' as<-.
destruct(YfIb done_ u ev rec OutData Md Mu Pd)as(Pu&Ou).
assert(Gu:globals u=globals done_)by exact(f_equal snd OutData).
assert(SiteU:reached QG.entry_call start preparation u)by(eapply reached_child;[exact Path|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Prep)as Tp.
assert(ActU:YF u ev)by(unfold YF;rewrite Gu;exact Active).
assert(CurU:FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gu;exact Current).
assert(Hyp:forall en,reached preparation u YaY en ->Yy en=Yy u ->YgX en ev a/\Y8 en/\Yd8(w2n a)(globals en)).
{ intros en Depth In.
assert(G:globals en=globals done_)by exact(eq_trans(f_equal snd In)(f_equal snd OutData)).
split;[|split;[unfold Y8,YaK in*;rewrite G;exact DoneArena|rewrite G;exact OpenedOrder]].
apply(YtJ u en ev a Layout FromOpen);intros addr _;exact(f_equal(fun m=>m addr)(f_equal fst In)). }
assert(WhereU:forall c,Yed u ev c ->c=(ev+n2w 88)%w \/c=(ev+n2w 136)%w \/(w2n a<w2n c/\w2n c<w2n ev)).
{ intros c O;destruct(Where c(Ou c O))as[E|[E|(Lo&Hi)]];[left;exact E|right;left;exact E|right;right;lia]. }
destruct(YiTD input ctxt s0 k lower D U P Setters Auth136 Rows u s ev rec a SiteU ltac:(lia)ActU CurU Layout Gap
Above Below Hyp Pu WhereU Prep ltac:(lia))as(Ps&Os&K88s).
assert(Ops:forall j,(j=8 \/j=232) ->memory s(ev+n2w j)%w=memory u(ev+n2w j)%w).
{ intros j J.
assert(Af:Yevf ev(ev+n2w j)%w)by(exists j;split;[destruct J as[-> | ->];cbn;tauto|reflexivity]).
destruct(YaL YI preparation u)as(jj&W).
destruct(YBp u s jj(proj1 Mu)Prep W)as[(Eq&_)|(en&fin&v&cost&C' &SameE&Body&Grade&End&_&_&Inside)].
- now rewrite(f_equal fst Eq:memory s=memory u).
- assert(Cut:lower<=clock fin)by(pose proof(Ya6 _ _ _ _ _ _ _ _ Inside Prep Body);lia).
rewrite(f_equal fst End:memory s=memory fin),(OpF u en fin ev rec v SiteU ActU CurU Layout Gap Inside SameE Body Cut _ Af).
now rewrite(f_equal fst SameE:memory en=memory u). }
pose proof(path_mapped _ _ _ _ Map At)as Mx.
pose proof(path_mapped _ _ _ _ Map Site)as Ms.
assert(Mz:mapped z).
{ destruct(evaluate_invariants _ _ _ _ Store)as(Dz&_&_&_&_&_&Cz&_).
split;[rewrite<-Cz;exact(proj1 Mx)|rewrite<-Dz;exact(proj2 Mx)]. }
assert(Sz:Yy z=Yy s)by exact Same.
destruct(YfIb s z ev rec Sz Ms Mz Ps)as(Pz&Oz).
assert(Curz:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite(f_equal snd Same:globals z=globals s).
rewrite(ProofBatch0066.QjG.Ye0L u s(strlit "cur_cont")(proj1 Mu)
(proj2 active_writer_table)(proj2 ProofBatch0066.QjG.depth_prepare_keeps_active_pair)Prep).
rewrite Gu;exact Current. }
assert(Evz:FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev)).
{ rewrite(f_equal snd Same:globals z=globals s).
rewrite(ProofBatch0066.QjG.Ye0L u s(strlit "ev")(proj1 Mu)
(proj1 active_writer_table)(proj1 ProofBatch0066.QjG.depth_prepare_keeps_active_pair)Prep).
rewrite Gu;exact Active. }
assert(WhereZ:forall c,Yed z ev c ->c=(ev+n2w 88)%w \/c=(ev+n2w 136)%w \/(w2n rec+104<=w2n c/\w2n c<w2n ev))by(intros c O;exact(Where c(Ou c(Os c(Oz c O))))).
destruct(YfbO z x ev rec w Mz Mx Curz Snapshot Store Layout Gap Pz WhereZ)as(Px&Ox&Kx).
destruct(YfbN z x rec w Curz Snapshot Store)as(Gx&_).
assert(Mzs:memory z=memory s)by exact(f_equal fst Same).
assert(Mud:memory u=memory done_)by exact(f_equal fst OutData).
assert(F8:forall j,(j=8 \/j=232) ->memory x(ev+n2w j)%w=memory done_(ev+n2w j)%w).
{ intros j J;rewrite(Kx j ltac:(destruct J as[-> | ->];auto)),Mzs,(Ops j J),Mud;reflexivity. }
assert(F88:memory x(ev+n2w 88)%w=memory done_(ev+n2w 88)%w)by(rewrite(Kx 88 ltac:(auto)),Mzs,K88s,Mud;reflexivity).
exists ev,rec,l;rewrite Gx.
split;[exact Evz|split;[exact Curz|split;[exact Layout|split;[exact Floor|split;[exact Gap|split;[exact Px|split]]]]]].
- intros c O;exact(WhereZ c(Ox c O)).
- split.
+intros base cap B8 B232;apply Pl;unfold Yj in*;[rewrite<-(F8 8(or_introl eq_refl));exact B8|rewrite<-(F8 232(or_intror eq_refl));exact B232].
+unfold Yj in*;rewrite F88;exact L88.
Qed.
End QcUt.
Module QcUu.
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
Import QG1 QbVv QbVx QY QT Qag Qa2 Qe5 Qd2 Qf5 Qcc QjA QZ QbD Qap QfQ QaF QbG QaU QQ Qs5 Qab Qj8 QdG Q5J Q5S QJ Qac Qah Qaa QN QG QbAF QlO QxC Qgx Qae QaV QV7.
Open Scope N_scope.
Local Opaque evaluate.
Import SourceSemantics.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Local Example heap_key_handler:forallb(fun k=>call_global_check k(preserves_key k 5)YmF)[strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YiTF input ctxt s0 k s t ev rec ret cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yi guestFn_frame_start)s ->Ybh s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ycu s ev rec ->
(forall a,Yed s ev a ->scratchStart<=w2n a) ->
(forall a,Yed s ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) ->
(forall en,reached(Yi guestFn_frame_start)s prologue en ->Yl en=Yl s ->forall r z,evaluate(prologue,en)=(r,z) ->Yaf r ->clock t<=clock z ->forall a,Yed s ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->YwM en a) ->evaluate(Yi guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->YgX s ev cut ->scratchStart<=w2n cut ->YgNK t ev/\
Ycu t ev rec/\(forall a,Yed t ev a ->Yed s ev a) /\
memory t(ev+n2w 8)%w=memory s(ev+n2w 8)%w/\memory t(ev+n2w 232)%w=memory s(ev+n2w 232)%w/\
memory t(ev+n2w 88)%w=memory s(ev+n2w 88)%w.
Proof.
intros D start M Rs Empty Act Cur Fr Gap Rlow Pk Scr Out Move Run Fresh High.
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
destruct(YTE _ _ _(proj1 Ms)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
pose proof(Yn _ _ _ _ _ _ Rs Site)as Ren.
assert(Mem:memory en=memory s)by exact(f_equal memory Entry).
assert(Glo:globals en=globals s)by exact(f_equal globals Entry).
assert(MG:Yy en=Yy s)by(unfold Yy;rewrite Mem,Glo;reflexivity).
destruct(YfIZ s s en ev rec MG Ms Men(conj Pk(conj(fun a A=>A)(conj eq_refl(conj eq_refl eq_refl)))))as(Pen&Oen&_&_&_).
assert(Ev:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))by exact Act.
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yar _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yar _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Cur. }
assert(Mid:exists rr,evaluate(prologue,en)=(rr,z) /\Yaf rr/\
FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals before)(strlit "heap_ptr")=FLOOKUP(globals z)(strlit "heap_ptr") /\
forall a,YeF ev rec a ->memory before a=memory z a).
{ destruct Path as[(v&B&_&S)|(v&handler&B&Err&S&Ch&Catch)].
- exists(Some(panSem.Return v));rewrite(f_equal globals S:globals before=globals z),(f_equal memory S:memory before=memory z).
split;[exact B|split;[exact Logic.I|split;[exact(proj2(Bind _ B))|split;[reflexivity|intros a _;reflexivity]]]].
- destruct(Yhz handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact S.
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YQ _ _ _ _ B Men)).
assert(Em:Ybh st).
{ change(Ybh(Yl st));rewrite Hst;change(YhR z(strlit "evm_empty")).
refine(Ytt _ en z _ _ _ B);change(Ybh(Yl en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(YnS st u ev rec err rv[strlit "heap_ptr"]heap_key_handler Mst Em V R Fr Gap Loc Hand)as(Keys&Safe).
destruct(YKU st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
exists(Some(panSem.Exception(strlit "EvmErr")v));rewrite(f_equal globals Res:globals before=globals u),(f_equal memory Res:memory before=memory u).
split;[exact B|split;[reflexivity|split;[exact Cu|split]]].
+rewrite(Keys _(or_introl eq_refl));exact(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))Gs).
+intros a Away;rewrite(Safe a Away);exact(f_equal(fun m=>m a)(f_equal memory Hst:memory st=memory z)). }
destruct Mid as(rr&B&Flow&Rb&Hb&Kb).
pose proof(YaO _ _ _ _ Site)as Zt;rewrite Run,B in Zt;cbn[snd]in Zt.
specialize(Move en Site Entry rr z B Flow Zt).
destruct(YJV _ _ _ _ Rb Tail)as(G&W).
assert(Gt:globals t=globals before)by(rewrite(f_equal globals End:globals t=globals last);exact G).
assert(Kt:forall a,YeF ev rec a ->memory t a=memory z a).
{ intros a Away;rewrite(f_equal memory End:memory t=memory last),<-(Kb a Away).
destruct W as[->|(_&Safe)];[reflexivity|exact(Safe a(proj2 Away))]. }
pose proof(YQ _ _ _ _ B Men)as Mz.
pose proof(YQ _ _ _ _ Run Ms)as Mt.
destruct(YfIa input ctxt s0 k en z rr ev rec D M Ren ltac:(unfold YF;rewrite Glo;exact Ev)Fr Pen(fun a A=>Scr a(Oen a A))(fun a A=>Out a(Oen a A))
(fun a A=>Move a ltac:(destruct A as[O|R];[left;exact(Oen a O)|right;exact R]))B Flow)as(Pz&Oz&K8&K232&K88).
assert(Hpz:exists hp,Yo z hp)by(destruct Pz as(tab&keys&nodes&ord&cap&size&stride&_&R&_);destruct(ready_heap z _ _ _ _ _ _ _ R)as(hp&H&_);exists hp;exact H).
destruct Hpz as(hp&Hpz).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Bank:forall j,(j=8 \/j=232 \/j=88) ->YeF ev rec(ev+n2w j)%w).
{ intros j J;split;[intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];destruct J as[-> |[-> | ->]];rewrite !Off in E by lia;lia|intro E;apply(f_equal(@w2n 64))in E;destruct J as[-> |[-> | ->]];rewrite Off,R32 in E by lia;lia]. }
assert(Keep:forall a,Yed z ev a ->memory t a=memory z a)by(intros a A;exact(Kt a(YfAp z ev rec hp a(YeM z ev rec Pz)Fr Hpz Rlow A))).
split.
2:{
split;[|split;[|split;[|split]]].
- apply(Yns z t ev rec Pz(Yz6 z t Mz Mt));[|exact Keep].
intros low(h&H&L);exists h;rewrite Gt,Hb;exact(conj H L).
- intros a A;apply Oen,Oz;exact(Y53 z t ev rec a Pz Keep A).
- rewrite(Kt _(Bank 8(or_introl eq_refl))),K8;exact(f_equal(fun m=>m(ev+n2w 8)%w)Mem).
- rewrite(Kt _(Bank 232(or_intror(or_introl eq_refl)))),K232;exact(f_equal(fun m=>m(ev+n2w 232)%w)Mem).
- rewrite(Kt _(Bank 88(or_intror(or_intror eq_refl)))),K88;exact(f_equal(fun m=>m(ev+n2w 88)%w)Mem).
}
assert(Fen:YgX en ev cut).
{ unfold YgX,Yj;rewrite Mem;exact Fresh. }
destruct(YgNQ input ctxt s0 k en z rr ev rec cut D M Ren
ltac:(unfold YF;rewrite Glo;exact Ev)Fr Pen(fun a A=>Move a(or_introl(Oen a A)))Fen High B Flow)as(l&data&Lo&Buf&Header&Slot&Data&Size).
exists l,data;split;[exact Lo|split;[exact Buf|split;[exact Header|]]].
assert(HeaderKeep:forall i,List.In i[0;16] ->Yj t l i=Yj z l i).
{ intros i I;apply Keep;right;exists l;split;[exact Slot|exists i;split;[cbn in I|-*;tauto|reflexivity]]. }
rewrite !HeaderKeep by(cbn;auto);split;[|auto].
unfold Yj;rewrite(Kt _(Bank 88(or_intror(or_intror eq_refl))));exact Slot.
Qed.
End QcUu.
Module QcUv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QSf QY QT QbY Qc7 QaqV Qd5 Qav Qax Qcc QjA QZ QbD Qap QjW QfQ QaF Qaj Qco QbL QacL QV7 QbG QQ QbS QaK Q2q Qw3 Qdj QbDT QLN Qno Qk1 Qfl Qs5 Qab Qai QvS QaE QfE Qbl QPW QbBQ Qej QcC9 Q5J QdF QJ Qah QpD Qkl Qb4 QmL Qfe Qe9 QbEz Qaa QN QG Qat QjG Qau.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yh guestAst.
Local Example prepare_heap_checks:YjY[]YaY=true/\Yhm YaY=true/\
excludes_site Yl1 Ymb YaY=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
 
 
 
End QcUv.
Module QcUw.
Import QcUR QcUm QcUn Qk6 QcUr QcUt QcUq QbNv QkT QU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qp7 Qgw Qmv QaG QZ QaU QbD QaF SiteTracker QbS Qaa QLN Qut QcZ.
Import Qxv QR7 QMi QgI Qag Qcc QbX Qci QlO QgP Qam Q1j QzQ Qd2 QQ1 QY QT Qd5 Qap Qak QnA Qai QdG QpW Qer Qaf QJ Qac Qb4 Qq5 QN QG QjG QXI QjM Q9P QbM4 QX5 Q6f Qct Qn3 Qdj QbY QjA QjW Qi0 QdF Qh6 QZp Qga QQ Qaj Qab Qao Qw7 QkT Qj4 QoB Qj8 Qc7.
Import Base.
Import panLang.
Import SourceSemantics.
Import QPQ QT QCZ QU Qan Qaj Q7r Q9O Qm5 QaD QQ QbS Qa6 Qfb Qab Qai QdT Q43 Qaf Qao QJ Qbu Qaa QN QdC QG Qaz Qbv Qam Q1Y Qn5 Q95 QY Qap Qbl QaF QdG QzQ Qj8 Qde QcR Qc7 QAZ Qcy Qah.
Import Parameters.
Import extra.
Import QQd Q4w Qbg Qer QdF Qh6 Qw7 QZs Q2D QXw QNZ QNJ QcR QbX QtK QqG QCM QKd Qa5 Qav.
Import QmZ Qej QXI Qq1 QdT QbDU QbAX QbAU QxV Qd5 QjM QvF Qfb Qm8 Qdu Qax QjG QbAW Qai Qc8 Qb4 Qq5 Qc7 Qct Qac QbS.
Import QjA SiteTracker.
Import Q6g Q1j QYG Qw2 QjW QZ Qj8 QaF QQ QlO Qd2 QbD QcA QaG QaV Qat QdN Qbu Qah QdG QW1 QG QJ Qaf QN QT Qao Qaa QaU Qbn QgI QR7 QnA Qap Qag Qcc Qak Qj4 QY Q8X Qpv QbQ0 QMi.
Import list.
Import Q8o QgI QgC QzN Qv4 QY2 Q8c QbB0 QbB1 QbB3 Q92 QbBD QxV QvF QoJ Qcc Qag Qap QG QJ Qao Qaf QN QT Qaa QiF Qci QaP QaU Qm8 SiteEm.
Import QR7 Qpv QbPv QbPw QbPx QbPy QbPz QnA QZ QpW Qp7 Qrd QqP Qj8 QmZ QjG QjW Qey.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import QOF QxE.
Local Opaque evaluate Yh guestAst.
Theorem YiTG input ctxt s0 k cut x en r fin ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->setter_tables_from start(cut+1) ->YZp start cut ->Yif start cut ->cut<=clock x ->reached QG.entry_call start Yce x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->reached QG.entry_call start prologue en ->Yl en=Yl x ->evaluate(prologue,en)=(r,fin) ->Yaf r ->cut<=clock fin ->forall cell,w2n rec<=w2n cell ->YwM en cell.
Proof.
intros D start U P Setters Auth Sites Time At Evx Curx Site Frame Run Flow TimeFin.
assert(C0:code start=Yh)by exact(evaluate_decls_functions _ _ _ D).
destruct(YiSs input ctxt s0 k x cut D U P Setters Auth Time At)as(ev' &rec' &Root&Gap&Cells&Fr&Lo).
pose proof Root as(E1&E2&_).
rewrite Evx in E1;injection E1 as<-;rewrite Curx in E2;injection E2 as<-.
pose proof Fr as(FLo&FRoof&_);change scratchEnd with 2965299200 in FRoof;change(scratchStart<=w2n ev)in FLo.
assert(Ge:globals en=globals x)by exact(f_equal(@globals _ _)Frame).
assert(Even:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Evx).
assert(Ce:code en=Yh)by exact(YP _ _ C0 _ _ Site).
destruct(Ye0O start x C0 At)as(saved&Current&Scratch).
rewrite Curx in Current;injection Current as<-.
destruct(Yj en ev 112)as[msg]eqn:Ptr.
intros cell Later.
destruct(classic(YiC en msg))as[Quiet|Busy].
{ assert(NoErr:r<>Some Error)by(intro E;subst r;contradiction).
destruct(Yays en fin ev msg r Even Ptr Run NoErr)as(D1&D2).
intros q caller args body ls rt Hit Here.
exact(False_rect _(Yht4 en caller q args ev msg Ce Even D1 Ptr D2 Quiet Hit Here)). }
assert(Scopes:forall w,scratchStart<=w2n w ->Yd8(w2n w)(globals en) ->YwM en w).
{ exact(Sites x en r fin ev rec msg Time At Site Frame Root Fr Lo Gap Run Flow TimeFin Ptr Busy). }
apply Scopes;[lia|].
rewrite Ge;destruct Scratch as(fp&sp&Fp&Sp&Range);exists fp,sp;repeat split;try assumption;lia.
Qed.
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
Import SourceSemantics.
Import Parameters.
Import Q8N QbVy QbVv QY QT Qag Qcc QjA QZ QbD Qap QfQ QaF Qaj Qh2 QbG QQ QaK Qs5 Qab Qai QbBQ Qj8 QdG Qaf QdF Qh6 Qmh QJ Qac Qah Qil Qb4 QmL QN QG QjG Qam Qay Qaa QcUu QcUv QoH Qn4 QaU Qej Qey Qer.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QxE.
Local Opaque evaluate Yh guestAst.
Theorem YiTH input ctxt s0 k x y ev rec cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start Yce x ->evaluate(Qb4.start_call,x)=(None,y) ->Ybh x ->YF x ev ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ycu x ev rec ->
(forall a,Yed x ev a ->scratchStart<=w2n a) ->
(forall a,Yed x ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) ->
(forall a,Yed x ev a ->w2n rec<=w2n a) ->YD QG.entry_call start cut ->YC QG.entry_call start cut ->setter_tables_from start(cut+1) ->YZp start cut ->Yif start cut ->cut<=clock y ->YgX x ev(rec+n2w 103)%w ->YgNK y ev/\
Ycu y ev rec/\(forall a,Yed y ev a ->Yed x ev a) /\
memory y(ev+n2w 8)%w=memory x(ev+n2w 8)%w/\memory y(ev+n2w 232)%w=memory x(ev+n2w 232)%w/\
memory y(ev+n2w 88)%w=memory x(ev+n2w 88)%w.
Proof.
intros D start M At Call Empty Act Cur Fr Gap Rlow Pk Scr Out Bound U P Se Auth Sites Time Fresh.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(YQ _ _ _ _ Call Mx)as My.
pose proof(evaluate_clock _ _ _ _ Call)as Le.
pose proof(YetC _ _ _ _ _ Call)as Tick.
destruct(YbE _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&last& [= <-] &L&Body&_& ->).
destruct(Qh2.YeQR)as(ps&Fn).
pose proof(Yaj x _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(En:QJ.entry_call x(strlit "frame_start")[](Yi guestFn_frame_start)ls sh).
{ exists[];split;[reflexivity|split;[exact L|exact Tick]]. }
assert(Act2:reached QG.entry_call start(Yi guestFn_frame_start)entry).
{ refine(reached_child _ _ Qb4.start_call x _ _ _(called_run _ _ _ _ _ _ _ En)).
exact(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)). }
pose proof(path_mapped _ _ _ _ M Act2)as Men.
assert(MG:Yy entry=Yy x)by reflexivity.
destruct(YfIb x entry ev rec MG Mx Men Pk)as(Pen&Oen).
assert(High:scratchStart<=w2n(rec+n2w 103)%w).
{ rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
assert(Move:forall en,reached(Yi guestFn_frame_start)entry prologue en ->Yl en=Yl entry ->forall r z,evaluate(prologue,en)=(r,z) ->Yaf r ->clock last<=clock z ->forall a,Yed entry ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->YwM en a).
{ intros en Here Frame r z Run Good Z a A.
change(cut<=clock last)in Time.
refine(YiTG input ctxt s0 k cut x en r z ev rec D U P Se Auth
Sites(N.le_trans _ _ _ Time Le)At Act Cur(Yn _ _ _ _ _ _ Act2 Here)Frame Run Good(N.le_trans _ _ _ Time Z)a _).
destruct A as[Own|[-> | ->]];[exact(Bound a(Oen a Own))| |];destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YiTF input ctxt s0 k entry last ev rec ret(rec+n2w 103)%w D M Act2 Empty Act Cur Fr Gap Rlow Pen(fun a A=>Scr a(Oen a A))(fun a A=>Out a(Oen a A))Move Body Fresh High)as(Log&Pl&Ol&K8&K232&K88).
split;[exact Log|].
pose proof(YQ _ _ _ _ Body Men)as Ml.
destruct(YfIb last(set_locals(locals x)last)ev rec eq_refl Ml My Pl)as(Py&Oy).
split;[exact Py|split;[intros a A;exact(Oen a(Ol a(Oy a A)))|split;[exact K8|split;[exact K232|exact K88]]]].
Qed.
Theorem YiTI input ctxt s0 k lower head:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->Yh3 start lower ->Yif start(lower+1) ->reached QG.entry_call start driver head ->lower+1<=clock head ->YIA head.
Proof.
intros D start U P Setters Rows Sites At Time ev rec Ev Cur.
pose proof(proj1(Ynb start lower(lower+1)ltac:(lia)Rows))as Auth.
pose proof(YiTA input ctxt s0 k lower D U P(proj2 Rows))as Auth136.
pose proof(YiT9 input ctxt s0 k lower D U P(proj2 Rows))as Fields.
pose proof(YiT6 input ctxt s0 k lower D U P Setters(YiT8 input ctxt s0 k lower _(fun ev a H=>or_introl H)D Fields))as OpF.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YR _ _ _ D)]).
destruct(YcME _ _ C At)as(x&y&Cl&Cy&Xt&Call&End).
assert(Cx:=YP _ _ C _ _ Xt).
assert(Eq:globals head=globals y)by exact(f_equal snd End).
unfold YF in Ev;rewrite Eq in Ev,Cur.
rewrite(Yar _ _(proj1 active_writer_table)(Qb4.start_call,x)Cx eq_refl _ _ Call)in Ev.
rewrite(Yar _ _(proj2 active_writer_table)(Qb4.start_call,x)Cx eq_refl _ _ Call)in Cur.
destruct(YiTE input ctxt s0 k x lower D U P Setters Auth136(proj2 Rows)OpF ltac:(lia)Xt)as(ev' &rec' &l&Evx&Curx&Fr&Rlow&Gap&Px&Where&Pl&L88).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev))in Ev;rewrite Evx in Ev;injection Ev as ->.
change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))in Cur;rewrite Curx in Cur;injection Cur as ->.
pose proof(Yez input ctxt s0 k _ _ x(strlit "evm_empty")D Xt ltac:(cbn;auto))as Empty.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Scr:forall a,Yed x ev a ->scratchStart<=w2n a)by(intros a A;destruct(Where a A)as[->|[->|(Lo&_)]];[rewrite Off by lia;lia|rewrite Off by lia;lia|lia]).
assert(Out:forall a,Yed x ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a)by(intros a A;destruct(Where a A)as[E|[E|(_&Hi)]];[left;exact E|right;left;exact E|right;right;left;exact Hi]).
destruct(YiSt input ctxt s0 k x(lower+1)D U P(Yix _ _ Setters)Auth ltac:(lia)Xt)as(e&r&E&R&_&_&_&Fresh).
rewrite Evx in E;injection E as<-;rewrite Curx in R;injection R as<-.
assert(Bound:forall a,Yed x ev a ->w2n rec<=w2n a)by(intros a A;destruct(Where a A)as[->|[->|(Lo&_)]];[rewrite Off by lia;lia|rewrite Off by lia;lia|lia]).
pose proof(path_mapped _ _ _ _ M Xt)as Mx.
pose proof(YQ _ _ _ _ Call Mx)as My.
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(YiTH input ctxt s0 k x y ev rec(lower+1)D M Xt Call Empty Evx Curx Fr Gap Rlow Px Scr Out Bound
U P(Yix _ _ Setters)Auth Sites ltac:(lia)Fresh)as((q&data&Above&_&_&Handle&Ptr&Cap) &Py&Oy&K8&K232&K88).
destruct(YfIb y head ev rec End My Mh Py)as(Ph&Oh).
pose proof(f_equal fst End:memory head=memory y)as Mhy.
assert(Slot:Yj head ev 88=panSem.Word l)by(unfold Yj in*;rewrite Mhy,K88;exact L88).
exists l;refine(conj Ph(conj _(conj Slot(conj(fun a A=>Scr a(Oy a(Oh a A)))_)))).
- intros base cap B8 B232;apply Pl;unfold Yj in*;[rewrite<-K8,<-Mhy;exact B8|rewrite<-K232,<-Mhy;exact B232].
- unfold Yj in*;rewrite Mhy in Slot|- *.
rewrite Handle in Slot;injection Slot as<-.
split;[exact Cap|intros d Read;rewrite Ptr in Read;injection Read as<-;exact Above].
Qed.
End QcUw.
Module QcUx.
Import QcUq QY.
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
Import QG Qiz Qmh Qai Qag Qcc Qb4 Qcg QJ Qaf QT QN Qaj QbG Qav QQ Qap QdM QaK QaF Qaa Qac Qba FrameIterationWork.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qrk Qh4 Qct Qa1 Qbx QKF QkD QMs Qk1 Qqn Qce Qcw Qau QtU Qno Qc7 QcM Qw3 Qg2 QJm QgP QgE QdZ Qam QZ Qak QQ QbD Qbl QPW Qab QbC QaG QaL.
Import Q0c QdF Qh6 QbK Qayl Qd3 QaiS QOq Qdf QbS Qao Qn3 Qc5F Qc8 ProtectedGlobal Qa2 QaX Qat QaE Qdj.
Theorem YiTJ input ctxt s0 k lower x ev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->YiT4 start lower ->reached QG.entry_call start Yce x ->YF x ev ->lower<=clock x ->Yad x ev.
Proof.
intros D start U P Setters Auth Xt Ex Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(YbdZ start x(proj1 M)Xt)as(post&z&T&Ready&Store&Eq&w&Snap).
destruct(Ybda start post(proj1 M)Ready)as(open&s&op&fin&out&_&_&_&_&_&_&_&_&After&Run).
assert(Site:reached QG.entry_call start preparation s)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(YeaZ input ctxt s0 k lower s D U P Site ltac:(lia))as(child&rec&Fr&Lo&Gap& (Ev&R&Empty&Stack) &Buf).
pose proof(YMT s post(YP _ _(proj1 M)_ _ Site)Run)as Keys.
destruct(Ybl _ _ _ _ Store)as(_&G).
assert(KeysX:forall key,key=strlit "ev" \/key=strlit "cur_cont" ->FLOOKUP(globals x)key=FLOOKUP(globals s)key).
{ intros key K;rewrite G,(f_equal snd Eq:globals z=globals post);auto. }
unfold YF in Ex,Ev;rewrite KeysX,Ev in Ex by auto;injection Ex as<-.
assert(Cz:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal snd Eq:globals z=globals post),Keys by auto;exact R).
destruct(YbK _ _ _ _ _ _(YdC z _ rec 24 Cz) (Snap:eval z(Var Local(strlit "snapshot"))=_)Store)as(_&_&Keep).
assert(Bpost:Yad post child).
{ destruct(YaL YI preparation s)as(j&W).
destruct(YBp s post j(YP _ _(proj1 M)_ _ Site)Run W)as[(Same&_)|(en&last&v&cost&C&Same&Body&Grade&End&_&_&Inside)].
- exact(Yem s post child Same Buf).
- apply(Yem last post child End).
apply(YiV en last child).
+exact(YbI _ _(@YmU _ _)_ depth_keeps_frame_floor en last _(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Site Inside))Body).
+intros i I;apply(YiT5 input ctxt s0 k lower YfBj(fun ev a H=>or_intror H)D U P Setters Auth s en last child rec v Site Ev R Fr Gap Inside Same Body).
*pose proof(Ya6 _ _ _ _ _ _ _ _ Inside Run Body);lia.
*exists i;split;[destruct I as[->|[->| ->]];cbn;auto|reflexivity].
+exact(Yem s en child Same Buf). }
apply(YiV z x child);[now rewrite G| |exact(Yem post z child Eq Bpost)].
intros i I;apply Keep;intro Bad;apply(f_equal w2n)in Bad;destruct Fr as(_&Hi&_);change(w2n child+280<=2965299200)in Hi.
unfold YmO in I;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcUx.
Module Qw8.
Import QcUR QcUm QcUn QcUq QcUx.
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
Import QrM QY QT Qag QbY Qc7 Qci QdM Qd5 Qd2 QkD Qcc QjA QZ QlN QjW QaF QbK Qaj QmZ QqP Qiz QoB Qrd QbG QaU QQ QbS QaK QnA Qdj Qk1 Qab Qai QaE Qbl QgI Qpv Qej Qj8 QdG QpW Qer QqU Qeg Qj4 Qaf QdF Qh6 Qmh QJ Qac Qil Qb4 QmL Qct Qaa QN QG Qat Qd3 QkT Qp7 QlO Qgx QjG Qq1 Qam Qay QjM.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import QxE.
Local Opaque evaluate Yh guestAst.
Theorem YHJ input ctxt initial k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
setter_tables_from start(lower+1) ->YZp start lower ->Yif start lower ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->forall s,lower<=clock s+1 ->reached QG.entry_call start Yb5u s ->Yne s.
Proof.
intros D start Setters Auth Sites U P.
apply(YcMF input ctxt initial k lower D).
- intros x Time At;exact(YiSs input ctxt initial k x lower D U P Setters Auth Time At).
- intros x en fin r ev rec Cut Origin Site Frame Root Record Floor Gap Run End Time.
assert(C0:code start=Yh)by exact(evaluate_decls_functions _ _ _ D).
assert(Re:YpN en ev rec)by(change(YpN(Yl en)ev rec);rewrite Frame;exact Root).
assert(Tag:w2n(rec+n2w 16)%w=w2n rec+16).
{ apply YvZ;destruct Record as(_&Room&_);unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia. }
destruct(Yj en ev 112)as[msg]eqn:Ptr;destruct(classic(YiC en msg))as[Quiet|Busy].
+destruct(Yd0g en fin r(YP _ _ C0 _ _ Site)Run)as[Ev Cur].
destruct Re as(E&C&T);split;[exact(eq_trans Ev E)|split;[exact(eq_trans Cur C)|]].
unfold Yj;rewrite(YfYx input ctxt initial k en ev msg(rec+n2w 16)%w r fin
D Site E Record ltac:(lia)ltac:(left;lia)Ptr Quiet Run End);exact T.
+destruct(YiSu input ctxt initial k x lower D U P Setters Auth Cut Origin)as(e&cursor&E&R&Fresh).
rewrite(proj1 Root)in E;injection E as<-;rewrite(proj1(proj2 Root))in R;injection R as<-.
assert(FreshEn:YgX en ev(rec+n2w 16)%w).
{ apply(YtJ x en ev _ Record Fresh);intros cell _;exact(f_equal(fun st=>memory st cell)Frame). }
refine(YfTK input ctxt initial k lower x en r fin ev rec D U P FreshEn Cut Origin Site Frame Root Record Floor Gap Run End Time _(Y1O(rec+n2w 16)%w ltac:(lia))).
exact(Sites x en r fin ev rec msg Cut Origin Site Frame Root Record Floor Gap Run End Time Ptr Busy).
Qed.
Theorem YiTK input ctxt s0 k cut x en r fin ev rec a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->setter_tables_from start(cut+1) ->YZp start cut ->Yif start cut ->cut<=clock x ->reached QG.entry_call start Yce x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->reached QG.entry_call start prologue en ->Yl en=Yl x ->evaluate(prologue,en)=(r,fin) ->Yaf r ->cut<=clock fin ->Yg5g ev a ->w2n ev<=w2n a ->memory fin a=memory en a.
Proof.
intros D start U P Setters Auth Sites Time At Evx Curx Site Frame Run Flow TimeFin Obs High.
assert(C0:code start=Yh)by exact(evaluate_decls_functions _ _ _ D).
destruct(YiSs input ctxt s0 k x cut D U P Setters Auth Time At)as(ev' &rec' &Root&Gap&Cells&Fr&Lo).
pose proof Root as(E1&E2&_).
rewrite Evx in E1;injection E1 as<-;rewrite Curx in E2;injection E2 as<-.
pose proof Fr as(FLo&FRoof&_);change scratchEnd with 2965299200 in FRoof;change(scratchStart<=w2n ev)in FLo.
assert(Above:scratchStart<=w2n a)by lia.
assert(Ge:globals en=globals x)by exact(f_equal(@globals _ _)Frame).
assert(Even:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Evx).
assert(Ce:code en=Yh)by exact(YP _ _ C0 _ _ Site).
destruct(Yj en ev 112)as[msg]eqn:Ptr;destruct(classic(YiC en msg))as[Quiet|Busy].
- exact(Yg6I input ctxt s0 k en ev msg a r fin D Site Even Fr Above Obs Ptr Quiet Run Flow).
- destruct(YiSu input ctxt s0 k x cut D U P Setters Auth Time At)as(e&cursor&E&R&Fresh).
rewrite Evx in E;injection E as<-;rewrite Curx in R;injection R as<-.
assert(Tag:w2n(rec+n2w 16)%w=w2n rec+16).
{ apply YvZ;change(dimword 64)with 18446744073709551616;lia. }
assert(FreshEn:YgX en ev(rec+n2w 16)%w).
{ apply(YtJ x en ev _ Fr Fresh);intros cell _;exact(f_equal(fun st=>memory st cell)Frame). }
destruct(Ye0O start x C0 At)as(saved&Current&Scratch).
rewrite Curx in Current;injection Current as<-.
assert(Scopes:forall w,scratchStart<=w2n w ->Yd8(w2n w)(globals en) ->YwM en w).
{ exact(Sites x en r fin ev rec msg Time At Site Frame Root Fr Lo Gap Run Flow TimeFin Ptr Busy). }
refine(YfTM input ctxt s0 k en fin r ev(rec+n2w 16)%w a cut D Site Even Fr FreshEn ltac:(lia)ltac:(lia)High Run Flow TimeFin _ _).
+intros site y args b ls rt o z AtY Call Entry Eval Good _ w Later.
assert(Ord:Yd8(w2n w)(globals en)).
{ rewrite Ge;destruct Scratch as(fp&sp&Fp&Sp&Range);exists fp,sp;repeat split;try assumption;lia. }
exact(Scopes w ltac:(lia)Ord site y args b ls rt AtY Call Entry o z Eval Good).
+intros site y args b ls rt o z AtY Call Entry Eval Good _.
assert(Ay:FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(Yal _ _(proj1 closed_active_frame)_ _ _ _ Ce(proj1 prologue_keeps_active)AtY));exact Even. }
assert(Cy:code y=Yh)by exact(YP _ _ Ce _ _ AtY).
assert(Target:b=Yhh)by(rewrite(Qci.entry_body y _ _ _ _ _ Cy Entry);reflexivity).
subst b.
exact(Yg6G input ctxt s0 k site y args ls rt ev a o z D(Qaa.Yn _ _ _ _ _ _ Site AtY)Call Entry Ay Fr Above Obs(Y1O a Above)Eval Good).
Qed.
Theorem YiTL input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->YfBi start lower ->setter_tables_from start(lower+1+1) ->YZp start(lower+1) ->Yif start(lower+1) ->forall head,reached QG.entry_call start driver head ->lower+1<=clock head ->Y4c head.
Proof.
intros D start U P Depth Setters Auth Sites.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
apply(Yg6O input ctxt s0 k lower D U P).
- intros s t ev Site E Time Run a A;destruct(YaL YI preparation s)as(j&W).
destruct(YBp s t j(YP _ _(proj1 M)_ _ Site)Run W)as[(Eq&_)|(en&fin&v&cost&C&Same&Body&Grade&End&_&_&Inside)].
+now rewrite(f_equal fst Eq:memory t=memory s).
+destruct(Yd9w input ctxt s0 k lower s D U P Site ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))as(child&rec&Ev&Fr&Cur&Lo&Gap).
unfold YF in E,Ev;rewrite Ev in E;injection E as<-.
assert(Cut:lower<=clock fin)by(pose proof(Ya6 _ _ _ _ _ _ _ _ Inside Run Body);lia).
rewrite(f_equal fst End:memory t=memory fin),(Depth s en fin child rec v Site Ev Cur Fr Gap Inside Same Body Cut a A).
now rewrite(f_equal fst Same:memory en=memory s).
- intros x y ev At E Time Call a A;pose proof(evaluate_clock _ _ _ _ Call)as Tick.
destruct(YWD input ctxt s0 k lower x ev D U P At ltac:(lia)E)as(rec&Fr&Cur&Lo&Gap).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Yez input ctxt s0 k _ _ x(strlit "evm_empty")D At ltac:(cbn;auto))as Empty.
assert(Cells:YdT ev)by(apply YkQ;rewrite<-(proj2 Mx);apply(Ycg x ev _ Mx Fr);[lia|reflexivity|lia|reflexivity]).
pose proof(proj1(Yevg ev rec a Fr Gap A))as Outside.
destruct(YbE _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&last&Args&L&Body&_& ->).
assert(Fn:FLOOKUP Yh(strlit "frame_start")=Some([],(Yi guestFn_frame_start,One)))by(vm_compute;reflexivity).
assert(NZ:clock x<>0)by(exact(YetC _ _ _ _ _ Call)).
pose proof(Yaj x _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct(classic(YjR x ev))as[Q|B].
+exact(proj2(YdAH en last ev rec ret Mx Empty E Cur Fr Gap Q Body)a Outside).
+assert(Entry:reached Yce x(Yi guestFn_frame_start)en).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
eapply called_run with(rt:=sh);exists vs;exact(conj Args(conj L NZ)). }
assert(Keep:forall pen z rr,reached(Yi guestFn_frame_start)en prologue pen ->Yl pen=Yl en ->evaluate(prologue,pen)=(rr,z) ->Yaf rr ->memory z a=memory pen a).
{ intros pen z rr Sub Same Do Good.
pose proof(Ya6 _ _ _ _ _ _ _ _ Sub Body Do)as T.
destruct A as(i&Ii& ->).
assert(Hi:w2n ev<=w2n(ev+n2w i)%w)by(assert(Ib:i<=232)by(cbn in Ii;destruct Ii as[<-|[<-|[<-|[]]]];lia);rewrite Yq by(pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;lia);lia).
refine(YiTK input ctxt s0 k(lower+1)x pen rr z ev rec _ D U P Setters Auth Sites ltac:(lia)At E Cur(Qaa.Yn _ _ _ _ _ _ At(Qaa.Yn _ _ _ _ _ _ Entry Sub))Same Do Good ltac:(change(lower+1<=clock last)in Time;lia)_ Hi).
left;right;exists i;split;[cbn in Ii;destruct Ii as[<-|[<-|[<-|[]]]];tauto|reflexivity]. }
exact(proj2(Y0D en last ev rec a ret Mx Empty E Cur Fr Gap Outside Keep Body)).
Qed.
Theorem YiTM input ctxt s0 k lower head ev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->YiT4 start lower ->YZp start(lower+1) ->Yif start(lower+1) ->reached QG.entry_call start driver head ->lower+1<=clock head ->YF head ev ->Yad head ev.
Proof.
intros D start U P Setters Auth Rows Sites At Time Active.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(YcME _ _(proj1 M)At)as(x&y&Cl&Cy&Xt&Call&End).
pose proof(path_mapped _ _ _ _ M Xt)as Mx.
assert(E:YF x ev).
{ unfold YF in*;rewrite(f_equal snd End:globals head=globals y)in Active.
rewrite(Yar _ _(proj1 active_writer_table)(Qb4.start_call,x)(proj1 Mx)eq_refl _ _ Call)in Active;exact Active. }
pose proof(YiTJ input ctxt s0 k lower x ev D U P Setters Auth Xt E ltac:(lia))as Buf.
destruct(YWD input ctxt s0 k lower x ev D U P Xt ltac:(lia)E)as(rec&Fr&Cur&Lo&Gap).
pose proof(Yez input ctxt s0 k _ _ x(strlit "evm_empty")D Xt ltac:(cbn;auto))as Empty.
apply(Yem y head ev End).
destruct(YbE _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&last&Args&L&Body&_& ->).
assert(Fn:FLOOKUP Yh(strlit "frame_start")=Some([],(Yi guestFn_frame_start,One)))by(vm_compute;reflexivity).
assert(NZ:clock x<>0)by(exact(YetC _ _ _ _ _ Call)).
pose proof(Yaj x _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
set(en:=set_locals ls(dec_clock x))in*;change(Yad last ev).
destruct(classic(YjR x ev))as[Q|B].
- exact(YdeN en last ev rec ret Mx Empty E Cur Fr Gap Q Body Buf).
- assert(Entry:reached Yce x(Yi guestFn_frame_start)en).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
eapply called_run with(rt:=sh);exists vs;exact(conj Args(conj L NZ)). }
apply(YiV en last ev);[exact(Yb6C(Yi guestFn_frame_start)en last _(proj1 Mx)ltac:(vm_compute;reflexivity)Body)| |exact Buf].
intros i I;set(a:=(ev+n2w i)%w).
assert(Outside:YeF ev rec a).
{ unfold a;destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;unfold YmO in I.
split;[intros off K Eq;apply(f_equal w2n)in Eq;cbn in K;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia]. }
assert(Keep:forall pen z rr,reached(Yi guestFn_frame_start)en prologue pen ->Yl pen=Yl en ->evaluate(prologue,pen)=(rr,z) ->Yaf rr ->memory z a=memory pen a).
{ intros pen z rr Sub Same Do Good;pose proof(Ya6 _ _ _ _ _ _ _ _ Sub Body Do)as T.
pose proof(evaluate_clock _ _ _ _ Call)as Tick.
assert(Hi:w2n ev<=w2n a)by(unfold a;unfold YmO in I;rewrite Yq by(pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;intuition lia);lia).
refine(YiTK input ctxt s0 k(lower+1)x pen rr z ev rec a D U P(Yix _ _ Setters)Rows Sites ltac:(change(clock head+1<=clock last)in Cy;lia)Xt E Cur(Qaa.Yn _ _ _ _ _ _ Xt(Qaa.Yn _ _ _ _ _ _ Entry Sub))Same Do Good ltac:(change(clock head+1<=clock last)in Cy;lia)_ Hi).
right;exists i;split;[exact I|reflexivity]. }
exact(proj2(Y0D en last ev rec a ret Mx Empty E Cur Fr Gap Outside Keep Body)).
Qed.
End Qw8.
Module QvA.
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
Import QOZ Q2F QbUs Qar QBg Qr8 QaD Qxn Qfm Qpf QhD QaR Qaq Qas Qae Qbo Qb6.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YBA(s t:S)bs pl rows n bo arr tx log buf msg fence first ws kb X:w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yln s t ->Yjc s bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yjc t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros B L Op(RT&item&address&inner& (Place&Prefix) &Gaps&Loc&High&Rows&Sep).
pose proof Prefix as((hp&H&A&Cap&_) &_).
pose proof Op as(G&D&Byte&K).
assert(Frame:table_heap_frame s t hp hp).
{ constructor;[exact H|unfold Yo;now rewrite G|exact A|exact(conj(N.le_refl _)Cap)|now rewrite G|now rewrite G|exact D|exact Byte|].
intros a End;apply K;exact(N.le_trans _ _ _ End Cap). }
split;[exact(Ytw s t bs tx msg fence first X hp hp RT Frame)|].
set(builder:=BuilderKeyBuffer buf).
exists item,address,inner;refine(conj _(conj Gaps(conj Loc(conj High(conj _ Sep))))).
- refine(YgLP s t ws item kb bs pl rows n bo arr tx log builder msg fence first hp hp
Place Prefix H _ A(conj(N.le_refl _)Cap)_ D Byte _).
+unfold Yo;now rewrite G.
+intros;now rewrite G.
+intros a End;apply K;exact(N.le_trans _ _ _ End Cap).
- exact(Yyr s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner B L Op Rows).
Qed.
 
Theorem YiTN(s t:S)bs pl rows n bo arr tx log buf msg fence first ws kb X:let builder:=BuilderKeyBuffer buf in
88<=w2n log ->w2n log+YJ<=w2n tx ->Yjc s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
(forall item address inner,Yop s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yto bs tx msg item ->Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner ->
(forall c k,YZ item c k ->YV log YJ c k) ->
(forall r,List.In r inner ->Yaw(YZ item)r) ->Yb8 s t bs tx msg fence first/\
Ybw t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner/\
exists post,Yop t ws post kb bs pl rows n bo arr tx log builder msg fence first/\
Yto bs tx msg post/\forall hp,Yo s hp ->YpP hp item post) ->Yjc t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros builder Low After(RT&item&address&inner&Cache&Gaps&Loc&High&Rows&Sep)Read.
assert(Clear:forall r,List.In r inner ->Yaw(YZ item)r).
{ intros q I b len c k Seg;exact(Sep q I b len c k(or_intror(or_intror Seg))). }
destruct(Read item address inner Cache Gaps Rows Loc Clear)as(Keep&Next&it&Pc&New&Grow).
pose proof Rows as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&_) &_).
pose proof Lay as(H&_&_&_&Tx&Fence&Msg&Bound&_).
specialize(Grow hp H).
split;[exact(Keep X RT)|].
exists it,address,inner;refine(conj Pc(conj New(conj _(conj _(conj Next _))))).
- exact(Grow log YJ Low ltac:(vm_compute;discriminate)ltac:(lia)Loc).
- intros b len Part.
destruct RT as(h&_&_&_&Hh&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yo in H,Hh;rewrite H in Hh;injection Hh as<-.
destruct(Bounds b len Part)as(Min&Size&End).
exact(Grow b len Min ltac:(lia)End(High b len Part)).
- intros q I b len c k Part Seg.
destruct Part as[P|[P|P]].
+exact(Sep q I b len c k(or_introl P)Seg).
+exact(Sep q I b len c k(or_intror(or_introl P))Seg).
+pose proof(proj1(YCS s bs pl rows n bo arr tx log builder msg fence first inner q Ext I hp old fresh warm Lay))as Rq.
destruct(YIN s hp q c k Rq Seg)as(Lc&Width&End).
pose proof(proj1 Rq)as Base;change(2701131776<=w2n(Yx q))in Base.
assert(Apart:forall d size,YZ item d size ->YV c k d size).
{ intros d size Hit;destruct(Clear q I d size c k Hit Seg);[right|left];assumption. }
destruct(Grow c k ltac:(lia)ltac:(lia)End Apart b len P);[right|left];assumption.
Qed.
End QvA.
Module QcUy.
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
Import QcI QhH QfM Qar QBg Qr8 Qd6 Qb9 Qfm QZe Qid QPm QeN Qkk QaR Qae QkL Qfo Qm3 Qn9 Qas.
Open Scope N_scope.
 
Lemma YiTO {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first h os fs ws owns:Ygq s bs pl rows n bo arr tx log builder msg fence first h os fs ws ->Ygq t bs pl rows n bo arr tx log builder msg fence first h os fs ws ->Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns.
Proof.
intros(H&_&_&_&_&_&_&_&_&_&O&R&W&Group&_)
(Pt&Al&Max&Bl&Tx&Fence&Msg&Top&Bs&Ts&Ot&Rt&Wt&Gt&Unique&_)
(h' &os' &fs' &ws' &H' &_&_&_&_&_&_&_&_&_&O' &R' &W' &Group' &_&Bounds').
unfold Yo in H';rewrite H in H';injection H' as<-.
assert(Os:os=os').
{ apply(Yvz s h h bs _ os os' O O');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
assert(Fs:fs=fs').
{ apply(Yvz s h h tx _ fs fs' R R');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))). }
assert(Ws:ws=ws').
{ apply(Yvz s h h msg _ ws ws' W W');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_intror I)))). }
subst os' fs' ws';exists h,os,fs,ws.
refine(conj Pt(conj Al(conj Max(conj Bl(conj Tx(conj Fence(conj Msg(conj Top(conj Bs(conj Ts(conj Ot(conj Rt(conj Wt(conj _(conj Unique Bounds'))))))))))))))).
split;[|exact(proj2 Gt)];intros item I;exact(conj(proj1(proj1 Gt item I))(proj2(proj1 Group' item I))).
Qed.
Theorem YiTP {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next:let builder:=BuilderKeyBuffer buf in
YfG bs pl rows n bo arr tx log buf msg fence first s frames ->
(forall ws item,YaC s ws item ->Ycf s ws bs ->Yto bs tx msg item ->YaC t ws item/\Ycf t ws bs) ->YeT s t bs tx msg fence first ->
(forall address lo inner,Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->
(Ycr s bs tx msg fence first frames ->forall p v,List.In(p,v)frames ->forall q,List.In q inner ->Yaw(YcJ s p)q) ->Ybw t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner) ->
(Ycr t bs tx msg fence first next ->forall p r,List.In(p,r)next ->forall b len,YcJ t p b len ->
(Ycr s bs tx msg fence first frames/\exists u v,List.In(u,v)frames/\YcJ s u b len) \/
(forall base,Yo s base ->w2n base<=w2n b)) ->YfG bs pl rows n bo arr tx log buf msg fence first t next/\
(forall owns,Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns).
Proof.
intros builder((ws&item&Gaps&Place&Cache&Tables) &Loc&High&address&lo&prior&Low&R&Fl&Apart)CC Move Rows Step.
destruct(CC ws item Cache Place Gaps)as(Live&Placed).
destruct(Y91 s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(inner&Prev&Reg).
pose proof Prev as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&_) &_).
assert(Same:forall owns,Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns).
{ intros owns Own;destruct(Move owns Own)as(more&Rt&Sub).
exact(Yej t bs tx msg fence first owns more Rt Sub). }
split;[|exact Same].
split;[exists ws,item;exact(conj Gaps(conj Placed(conj Live(Same _ Tables))))|].
split.
{ intros w q Curr;destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->);exact(Loc ws item Cache). }
split.
{ intros Res w q Curr p r I b len Rel.
destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->).
destruct(Step Res p r I b len Rel)as[(Old&u&v&Hit&Prev0)|New].
- exact(High Old ws item Cache u v Hit b len Prev0).
- intros d size Seg _;right.
destruct Cache as(h&H&_&_&Min&Ready).
exact(N.le_trans _ _ _(proj2(proj2(Yk3 s h ws item Min Ready d size(or_intror Seg))))(New h H)). }
assert(Clear:Ycr s bs tx msg fence first frames ->forall p v,List.In(p,v)frames ->forall q,List.In q inner ->Yaw(YcJ s p)q).
{ intros Res p v I q Hit b len c k Part Seg.
pose proof(proj1(YCS s bs pl rows n bo arr tx log builder msg fence first inner q Ext Hit hp old fresh warm Lay))as Rq.
refine(Apart hp q(proj1 Lay)Rq(Reg q Hit)b len c k(or_introl _)Seg).
split;[exact Res|exists p,v;auto]. }
destruct(Rows address lo inner Prev Clear)as(nextP& (rn&Data) &Floor).
exists address,lo,nextP;split;[exact Low|split;[exists rn,inner;exact Data|split;[exact Floor|]]].
destruct Data as(_&_&_&_& (top&os&fs&hot&Post) &_&Et&Cover).
intros h r Ht Ready Registered b len c k Alloc Seg.
destruct(Cover _ Registered)as(q&I&Eq).
destruct(YCS t bs pl rows n bo arr tx log builder msg fence first inner q Et I top os fs hot Post)as(Q&_).
assert(q=r)by exact(Ya8 t top h q r Q Ready Eq);subst q.
pose proof(proj1(YCS s bs pl rows n bo arr tx log builder msg fence first inner r Ext I hp old fresh warm Lay))as Rq.
destruct Alloc as[(Res&p0&v&Hit&Rel)|(Above&w&it&Curr&S)].
- destruct(Step Res p0 v Hit b len Rel)as[Prev0|New].
+exact(Apart hp r(proj1 Lay)Rq(Reg r I)b len c k(or_introl Prev0)Seg).
+right;exact(N.le_trans _ _ _(YP4 s hp r c k Rq Seg)(New hp(proj1 Lay))).
- destruct(live_cache_unique t ws item w it Live Curr)as(-> & ->).
refine(Apart hp r(proj1 Lay)Rq(Reg r I)b len c k(or_intror _)Seg).
split;[exact Above|exists ws,item;auto].
Qed.
Theorem YiTQ {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next:let builder:=BuilderKeyBuffer buf in
YfG bs pl rows n bo arr tx log buf msg fence first s frames ->
(forall ws item,YaC s ws item ->Ycf s ws bs ->Yto bs tx msg item ->YaC t ws item/\Ycf t ws bs) ->YeT s t bs tx msg fence first ->
(forall address lo inner,Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->Ybw t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner) ->
(Ycr t bs tx msg fence first next ->forall p r,List.In(p,r)next ->forall b len,YcJ t p b len ->Ycr s bs tx msg fence first frames/\exists u v,List.In(u,v)frames/\YcJ s u b len) ->YfG bs pl rows n bo arr tx log buf msg fence first t next/\
(forall owns,Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns).
Proof.
intros builder Head CC Move Rows Step.
refine(YiTP s t bs pl rows n bo arr tx log buf msg fence first frames next Head CC Move(fun a l i R _=>Rows a l i R)_).
intros Res p r I b len Rel;left;exact(Step Res p r I b len Rel).
Qed.
Theorem YiTR {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next:let builder:=BuilderKeyBuffer buf in
YfG bs pl rows n bo arr tx log buf msg fence first s frames ->
(forall ws item,YaC s ws item ->Ycf s ws bs ->Yto bs tx msg item ->YaC t ws item/\Ycf t ws bs) ->
(forall hp os fs hot,Ygq s bs pl rows n bo arr tx log builder msg fence first hp os fs hot ->Ygq t bs pl rows n bo arr tx log builder msg fence first hp os fs hot) ->
(forall address lo inner,Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->Ybw t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner) ->
(Ycr t bs tx msg fence first next ->forall p r,List.In(p,r)next ->forall b len,YcJ t p b len ->Ycr s bs tx msg fence first frames/\exists u v,List.In(u,v)frames/\YcJ s u b len) ->
(exists ws item,YaC s ws item/\YaC t ws item) /\
YfG bs pl rows n bo arr tx log buf msg fence first t next/\
(forall owns,Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns).
Proof.
intros builder Head CC Layout Rows Step.
split.
{ pose proof Head as((ws&item&Gap&Place&Cache&_) &_).
exists ws,item;exact(conj Cache(proj1(CC ws item Cache Place Gap))). }
refine(YiTQ s t bs pl rows n bo arr tx log buf msg fence first frames next Head CC _ Rows Step).
destruct Head as(_&_&_&address&lo&prior&Low&R&Fl&Apart).
destruct(Y91 s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(inner&Prev&Reg).
pose proof Prev as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&_) &_).
intros owns Own;exists owns;split;[|auto].
exact(YiTO s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm owns
Lay(Layout hp old fresh warm Lay)Own).
Qed.
End QcUy.
Module Q7i.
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
Import QkL QcI QhH QfM Qar Qr8 Qn9 Qac Qfm Qpf Qid QcUy QeN Qae.
Open Scope N_scope.
Definition Yrj {F}(s t:state 64 F):Prop:=forall hp ws item next,Yo s hp ->YaC s ws item ->YaC t ws next ->YpP hp item next.
Lemma YiTS {F}(s t:state 64 F)ws item next:YaC s ws item ->YaC t ws next ->
(forall hp,Yo s hp ->YpP hp item next) ->Yrj s t.
Proof.
intros A B Keep hp w i j H C D.
destruct(live_cache_unique s ws item w i A C)as(E&G);subst w i.
destruct(live_cache_unique t ws next ws j B D)as(_&Eq);subst j.
exact(Keep hp H).
Qed.
Lemma YiTT {F}(x a u y:state 64 F):Yl a=Yl x ->Yl y=Yl u ->Yrj a u ->Yrj x y.
Proof.
intros Entry End Move.
change(Yrj(Yl x)(Yl y));rewrite<-Entry,End;exact Move.
Qed.
Theorem YiTU {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next:let builder:=BuilderKeyBuffer buf in
YfG bs pl rows n bo arr tx log buf msg fence first s frames ->
(forall ws item,YaC s ws item ->Ycf s ws bs ->Yto bs tx msg item ->YaC t ws item/\Ycf t ws bs) ->YeT s t bs tx msg fence first ->
(forall address lo inner,Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->Ybw t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner) ->
(Ycr t bs tx msg fence first next ->forall p r,List.In(p,r)next ->forall b len,YcJ t p b len ->Ycr s bs tx msg fence first frames/\exists u v,List.In(u,v)frames/\YcJ s u b len) ->YfG bs pl rows n bo arr tx log buf msg fence first t next/\
Yrj s t.
Proof.
intros builder Head CC Move Rows Step.
split;[exact(proj1(YiTQ s t bs pl rows n bo arr tx log buf msg fence first frames next Head CC Move Rows Step))|].
destruct Head as((ws&item&Gap&Place&Cache&_) &_).
refine(YiTS s t ws item item Cache(proj1(CC ws item Cache Place Gap))_).
intros hp H b len _ _ _ Clear;exact Clear.
Qed.
End Q7i.
Module Qla.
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
Import QcI Q2F Qar Qr8 QaD Q7i Qfm QhD QaR Qaq Qas.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
 
Definition YgB:Type:=(table_instance* (N*word 64))%type.
Definition Yss(tx:word 64)(tag:YgB):N:=N.max(w2n tx) (fst(snd tag)).
Definition Ydu {F}(stamp:YgB)(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first ws kb(X:word 64->N->Prop):=let builder:=BuilderKeyBuffer buf in
Y7 s bs tx msg fence first X/\
exists item address inner,Yop s ws item kb bs pl rows n bo arr tx log builder msg fence first/\
Yto bs tx msg item/\
(forall c k,YZ item c k ->YV log YJ c k) /\
(forall b len,X b len ->forall c k,YZ item c k ->YV b len c k) /\
Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yss tx stamp)inner/\
(forall q,List.In q inner ->Yaw(fun b len=>X b len \/YnZ ws item b len)q) /\ item=fst stamp/\ address=snd(snd stamp).
Section Fixed.
Context {F:Type}(bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Local Abbreviation Pack:=(fun x:state 64 F=>Yjc x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Pin:=(fun stamp(x:state 64 F)=>Ydu stamp x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Lemma YWZ x:Pack x ->exists stamp,Pin stamp x.
Proof.
intros(R&item&address&L&P&G&J&H&Rows&Sep).
exists(item,(0,address));split;[exact R|].
exists item,address,L;unfold Yss;cbn[fst snd];rewrite N.max_0_r;exact(conj P(conj G(conj J(conj H(conj Rows(conj Sep(conj eq_refl eq_refl))))))).
Qed.
Lemma Y6L stamp x:Pin stamp x ->Pack x/\YaC x ws(fst stamp).
Proof.
intros(R&item&address&L&P&G&J&H&Rows&Sep&Eq&_).
subst item;split;[|exact(proj1(proj2 P))].
split;[exact R|].
exists(fst stamp),address,L;refine(conj P(conj G(conj J(conj H(conj _ Sep))))).
destruct Rows as(reg&Data&Low).
exists reg;split;[exact Data|].
intros ptr Registered;exact(N.le_trans _ _ _(N.le_max_l _ _) (Low ptr Registered)).
Qed.
Lemma YiTV x y:Pack x ->(forall stamp,Pin stamp x ->Pin stamp y) ->Pack y/\Yrj x y.
Proof.
intros Pre Keep;destruct(YWZ x Pre)as(stamp&Initial).
destruct(Y6L stamp y(Keep stamp Initial))as(Post&End).
split;[exact Post|].
refine(YiTS x y ws(fst stamp) (fst stamp) (proj2(Y6L stamp x Initial))End _).
intros base Top b len Min Size Bound Clear;exact Clear.
Qed.
End Fixed.
End Qla.
Module Qm1.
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
Import QcI QfM Q7i QvA Qla Qac QOZ Q2F QbUs Qar QBg Qr8 QaD Qxn Qfm Qpf QhD QaR Qaq Qas Qae Qbo Qb6.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Pin.
Context(stamp:YgB).
Local Abbreviation Pack:=(Ydu stamp).
Lemma Yyv(s t:S)bs pl rows n bo arr tx log buf msg fence first ws kb X:w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yln s t ->Pack s bs pl rows n bo arr tx log buf msg fence first ws kb X ->Pack t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros B L Op(RT&item&address&inner& (Place&Prefix) &Gaps&Loc&High&Rows&Sep&Stable).
pose proof Prefix as((hp&H&A&Cap&_) &_).
pose proof Op as(G&D&Byte&K).
assert(Frame:table_heap_frame s t hp hp).
{ constructor;[exact H|unfold Yo;now rewrite G|exact A|exact(conj(N.le_refl _)Cap)|now rewrite G|now rewrite G|exact D|exact Byte|].
intros a End;apply K;exact(N.le_trans _ _ _ End Cap). }
split;[exact(Ytw s t bs tx msg fence first X hp hp RT Frame)|].
set(builder:=BuilderKeyBuffer buf).
exists item,address,inner;refine(conj _(conj Gaps(conj Loc(conj High(conj _(conj Sep Stable)))))).
- refine(YgLP s t ws item kb bs pl rows n bo arr tx log builder msg fence first hp hp
Place Prefix H _ A(conj(N.le_refl _)Cap)_ D Byte _).
+unfold Yo;now rewrite G.
+intros;now rewrite G.
+intros a End;apply K;exact(N.le_trans _ _ _ End Cap).
- exact(Yyr s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yss tx stamp)inner B L Op Rows).
Qed.
Lemma pinned_frame(s t:S)bs pl rows n bo arr tx log buf msg fence first ws kb X:w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yl t=Yl s ->Pack s bs pl rows n bo arr tx log buf msg fence first ws kb X ->Pack t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros B L Eq;apply(Yyv s t bs pl rows n bo arr tx log buf msg fence first ws kb X B L).
apply(YfgK s s t Eq);repeat split;intros;reflexivity.
Qed.
End Pin.
End Qm1.
Module Qny.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qij Q0x QOZ Qxl QbmH QNO QbMY Qar QT Qag QU QbEY Qe5 QaJ Qf1 QaD QaU QbEV QQ Qbk QaE Qcr Qce QJ Qac Qah QhD QvA QoF Qil Qm3 QN Qat QEL Qad.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Y8R(s t:S)bs pl rows n bo arr tx log buf msg fence first ws kb X:w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yl t=Yl s ->Yjc s bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yjc t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros B L Eq;apply(YBA s t bs pl rows n bo arr tx log buf msg fence first ws kb X B L).
apply(YfgK s s t Eq);repeat split;intros;reflexivity.
Qed.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Lemma YiTW(s u:S)op bs pl rows n bo arr tx log buf msg fence first ws kb X:let Q:=fun x=>Ydu cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
mapped s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(YA,s)=(None,u) ->
(forall h t r,reached YA s(Yi(YaA op))h ->Yl h=Yl s ->evaluate(Yi(YaA op),h)=(r,t) ->Yaf r ->(forall v,r=Some(panSem.Return v) ->Yl u=Yl t) ->Q t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycl t)) ->Q u.
Proof.
intros Q M Before After K Fetch Call Step.
destruct(YaL YI YA s)as(j&W).
pose proof(YiN _ s s u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaZ s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(YaZ s(n2w op))=Yh)by exact(proj1 M).
destruct(Yha s u _ j(proj1 M)Fetch Call W)as(z&jj&J& [(rv&Run& -> &_)|(exn&hh&Run&Handler&HH&_)]).
- assert(Body:exists h t value,reached YA s(Yi(YaA op))h/\
Yl h=Yl s/\evaluate(Yi(YaA op),h)=(Some(panSem.Return value),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(Yfa1 _ s _ z op rv C Cen Hop DL Run)|exact(YfZi _ s _ z op rv A Cen Hop DL Run)]. }
destruct Body as(h&t&v&At&En&Hr&Fin).
exact(pinned_frame cacheTag t(set_locals(locals s)z)bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Fin(proj1(Step h t _ At En Hr I(fun _ _=>Fin)))).
- assert(Body:exists h t,reached YA s(Yi(YaA op))h/\
Yl h=Yl s/\evaluate(Yi(YaA op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(Yfa2 _ s _ z op exn C Cen Hop DL Run)|exact(YfZj _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h&t&At&En&Hr&Fin).
destruct(Step h t _ At En Hr eq_refl ltac:(intros;discriminate))as(Layout&Stack).
destruct(Stack exn eq_refl)as(ev&rec&Fr&Lo&Gap&St).
pose proof(YQ _(YaZ s(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught u exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(pinned_frame cacheTag t entry bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Fin Layout)as(RT&item&address&items& (Placed&Cache) &Gaps&Loc&High&Rows&Sep).
destruct(Yh7 t entry ev rec(f_equal(@Yy _)Fin)St)as(Ev&Cur&Empty&_).
destruct(YtI entry last ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
apply(pinned_frame cacheTag last u bs pl rows n bo arr tx log buf msg fence first ws kb X Before After End).
split;[exact(Yi0 entry last bs tx msg fence first X RT D B Keys ltac:(intros;apply Words;lia))|].
exists item,address,items;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Sep))))).
+apply(Yhe entry last ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Placed).
pose proof Cache as(_&_&_&hp&old&fresh&warm& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
intros q _ Bound;apply Words;change(w2n Yz)with scratchStart in Max;lia.
+refine(YxV ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first entry last _ _ D B _ Cache).
*intros key J0;apply Keys;apply in_or_app;now left.
*exact(Yar _ _(proj1 ws_pointer_after_init) (Yi guestFn_frame_exception,entry)(proj1 Mz)eq_refl _ _ Exec).
*intros q Bound;apply Words;lia.
+apply(Yfx9 bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(Yss tx cacheTag)items Before After entry last(Yi guestFn_frame_exception)_ Rows Exec).
*intros key In;apply Keys;apply in_or_app;now left.
*intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yar key allow _((Yi guestFn_frame_exception),entry)(proj1 Mz)_ _ _ Exec);destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
*intros q Bound;apply Words;lia.
Qed.
Lemma YiTX(s t:S)bs pl rows n bo arr tx log buf msg fence first ws kb X:w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->refund_path s t ->Ydu cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ydu cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros Before After Path(RT&item&address&L& (Placed&Prefix) &Gaps&Loc&High&Rows&Sep).
split.
{ clear -Path RT;revert RT.
induction Path as[x y(G&D&B&K)|stmt x y ev rec fuel r Check M Fr St Run Flow|stmt x y r Run Keys Low|x y z A IH B J];intro R.
- apply(Yi0 x y _ _ _ _ _ _ R D B);[intros;now rewrite G|exact K].
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct(Ytj stmt x y ev rec fuel r Check M Fr St Run Flow)as(_&Keys&Low).
refine(Yi0 x y _ _ _ _ _ _ R D B _ Low).
intros k I;apply Keys;apply in_or_app;now right.
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(Yi0 x y _ _ _ _ _ _ R D B _ Low).
intros k I;apply Keys;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- exact(J(IH R)). }
exists item,address,L;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Sep))))).
- apply(Yhe s t ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix Placed).
pose proof Prefix as(_&_&_&hp&_&_&_& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
change(w2n hp<=scratchStart)in Max.
intros q _ Bound;apply(Ygym s t Path);lia.
- exact(YHb s t ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Path Prefix).
- exact(YHc s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path Rows).
Qed.
End TrackCache.
End Qny.
Module QcUz.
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
Import QU QaJ Qde QcW FrameIterationWork QbZ Qak Qje QaE QaC Qa0 QJ Qac QN QzX Qat.
Open Scope N_scope.
Local Opaque evaluate Yh.
Theorem YiTY {F} root(start s t:state 64 F):code s=Yh ->reached root start YU s ->evaluate(YU,s)=(None,t) ->
(exists mid fin,reached root start Ybu mid/\evaluate(YfX,Ya0 s)=(None,mid) /\
Ya mid(strlit "done")(n2w 1) /\Yl mid=Yl s/\evaluate(Ybu,mid)=(None,fin) /\t=YcQ s fin(strlit "done")) \/
(exists pc u,let call:=Ybk(Ya0 s)pc in reached root start YA call/\
evaluate(YA,call)=(None,u) /\t=YjN s u pc/\
eval s(Ya9(strlit "ev")0)=Some pc/\forall j,~YbP s t j).
Proof.
intros C At E;destruct(YbMR _ _ _ _ _ _ _ _ At E)as(x&fin& [= <-] &Sq&B& ->).
destruct(Ya3 _ _ _ _ B)as(mid&Left&Right).
assert(Visit:reached root start YfX(Ya0 s))by(eapply reached_child;[exact Sq|apply seq_left_run]).
destruct(YbMS _ _ _ _ Visit Left)as[(D&Data)|(pc&u&Pc&Path&Call& ->)].
- left;exists mid,fin;split;[eapply reached_child;[exact Sq|eapply seq_right_run;exact Left]|auto 8].
- right;destruct(YaL YI YA(Ybk(Ya0 s)pc))as(n&N).
assert(D:Ya u(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(YahR(Ybk(Ya0 s)pc)u n C Call N);unfold Ybk,Ya0;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Right with evaluate(_,?st)=_=>set(last:=st)in*end.
assert(Dl:Ya last(strlit "done")(n2w 0)).
{ unfold last,YcQ,Ya;cbn[set_locals set_var locals res_var];repeat match goal with|-context[match ?x with Some _=>_|None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
destruct(YaL YI Ybu last)as(j&J);destruct(YahQ _ _ _ Dl Right J)as(-> &_).
exists pc,u;split;[exact Path|split;[exact Call|split;[reflexivity|split;[exact Pc|]]]].
intros j0(m&final&k&Sel&Done&_).
lazymatch type of Left with evaluate(_,_)=(None,?mid0)=>change(evaluate(YfX,Ya0 s)=(None,mid0))in Left end;rewrite Left in Sel;injection Sel as<-.
change(Ya last(strlit "done")(n2w 1))in Done.
unfold Ya in Done,Dl;rewrite Dl in Done;discriminate Done.
Qed.
End QcUz.
Module QcV0.
Import QcW QaE Qat QbV5 Qcr Qb4H Qbo Qae Qce Qar QkZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qp6 Qhr QdY QU Qxq QaJ FrameIterationWork Qba QbZ QcM QaD Qpy Qbx Qa1 QQ QaK Qcg Qab QaC Qaf QJ Qac Qiu Qb5K QN.
Import QcUz QcW Qje Qak.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Section PrefixFloor.
Context {F:Type}(head:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf address msg fence first:word 64)(low:N)(Live:state 64 F->Prop).
Let P:state 64 F->Prop:=Yg8 bs pl rows n bo arr tx log buf address msg fence first low.
 
Lemma YiTZ(a out:state 64 F) (op:word 8):w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped a ->Ycl a ->YeK a op ->eval a Yaq=Some(ValWord(w2w op)) ->evaluate(YA,a)=(None,out) ->P a ->P out.
Proof.
intros Before After M(ev&rec&Fe&Small&Gap&Stack)Price Fetch Call LiveA.
pose proof LiveA as(_& (_&_&_&_&_&_& (hp&_&_&_&Hp&Al&Hi&_) &_) &_).
destruct(YFI a out ev rec hp op Price Fetch M Fe Small Gap Stack Hp Hi Call)as(_&K&W).
pose proof(YgLk a out ev rec op M Fe Stack Price Fetch Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
refine(YetO a out hp hp bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first low LiveA _(J QkZ.journal_key ltac:(cbn;tauto)) (J(strlit "journal")ltac:(cbn;tauto))
(J(strlit "journal_cap")ltac:(cbn;tauto))Before After).
constructor;[exact Hp|unfold Yo;rewrite K by(cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Hi)|apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Byte|exact W].
Qed.
Definition YiTa {G}(x y u:state 64 G)pc:=y=YjN(dec_clock x)u pc/\
eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc/\
forall j,~YbP(dec_clock x)y j.
Definition YiTb:=forall x y,live_history Live head x ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<clock y ->Live x ->Live y ->P x ->
(forall j,YbP(dec_clock x)y j ->P y) /\
(forall pc u,let a:=Ybk(Ya0(dec_clock x))pc in
reached driver head YA a ->evaluate(YA,a)=(None,u) ->Yl y=Yl u ->lower<clock u ->YiTa x y u pc ->P a -> ~Yevq a ->forall op:word 8,eval a Yaq=Some(ValWord(w2w op)) ->Ycl a -> ~YeK a op ->P u).
Theorem YiTc:mapped head ->sourceBase<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n tx+72<=w2n address ->P head ->(forall a,Live a ->Ycl a) ->YiTb ->forall z,live_history Live head z ->Yam Yap z=true ->lower<clock z ->P z.
Proof.
intros M Low Before After Addr Seed Placed Steps z History On Time.
assert(Frame:forall x y:state 64 F,Yl y=Yl x ->P x ->P y)by(intros x y E;exact(YVa x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E)).
induction History as[|x y Previous IH Past Enabled Run Lx Ly].
- exact(Frame head(Yc0 head)eq_refl Seed).
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
specialize(IH Enabled ltac:(lia)).
destruct(Steps x y Previous Past Enabled Run On Time Lx(Ly On)IH)as(Child&Dispatch).
destruct(Qcg.YeL x Enabled)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _(Yck head x Past)(while_body_run _ _ _ w Guard NZ Cl))as At.
destruct(YiTY driver head _ _(YP _ _(proj1 M)_ _ At)At Run)as[(mid&fin&Site&Sel&Done&E&End& ->)|(pc&out&Site&Body& -> &Pc&NC)].
+destruct(YaL YI Ybu mid)as(j&W).
apply(Child(12+j)).
exists mid,fin,j;exact(conj Sel(conj Done(conj E(conj End(conj W(conj eq_refl(or_introl eq_refl))))))).
+set(a:=Ybk(Ya0(dec_clock x))pc)in*.
pose proof(Frame x a eq_refl IH)as Pa.
eapply(Frame out);[reflexivity|].
apply(Yew4 bs pl rows n bo arr tx log buf address msg fence first low Before After a out(path_mapped _ _ _ _ M Site)Body Pa).
intro Miss.
destruct(YSh a out Body)as(op&Fetch).
assert(Stack:Ycl a).
{ destruct(Placed x Lx)as(ev&rec&Fr&Small&Gap&S).
exists ev,rec;exact(conj Fr(conj Small(conj Gap(Yh7 x a ev rec eq_refl S)))). }
destruct(classic(YeK a op))as[Price|Rest].
*exact(YiTZ a out op Before After(path_mapped _ _ _ _ M Site)Stack Price Fetch Body Pa).
*exact(Dispatch pc out Site Body eq_refl Time(conj eq_refl(conj Pc NC))Pa Miss op Fetch Stack Rest).
Qed.
End PrefixFloor.
End QcV0.
Module Qx1.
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
Import QaA QgJ QEy Qij Qb4M Qn7 QbUv QEP QeH Qar QY Qag Qsq QaJ Qap QaT Qmp QayX Qwo QCC QaD Qbi Qmj Qd6 QQ Qab QmQ Qce QJ QcJd Qid QcUy QeN Qkk QaR QN Qaq QG Qaz Qbv Qfj Qae QbDb Qn9 QcI.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Example counter92:YR5(n2w 92)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yy9 input ctxt s0 k s bs tx log:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n bs+80<=w2n tx ->w2n(YE bs)+64<=w2n log.
Proof.
intros D start M Site Bs Ts J BT.
destruct dispatch_after_init_checked as(Closed&Init&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Init Bad Site)as(q&st&K&Visit&From).
pose proof(Yc4 Yd4 _ _ _ _(proj1 M)Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YCy input ctxt s0 k st _ s bs tx D Visit From Bs Ts BT)as(j&Fit&_&Name).
destruct(proj1 journal_globals_fixed)as(Stable&All).
rewrite(proj2(Yal _ _ All _ _ _ _(proj1(path_mapped _ _ _ _ M Visit))Stable From))in J.
rewrite J in Name;injection Name as<-;exact Fit.
Qed.
Theorem YiTd input ctxt s0 k s t ev rec bs pl rows n bo arr tx log buf msg fence first frames next:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 92)) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya5 s ev rec ->evaluate(YA,s)=(None,t) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YfG bs pl rows n bo arr tx log buf msg fence first s frames ->
(Ycr t bs tx msg fence first next ->forall p r,List.In(p,r)next ->forall b len,YcJ t p b len ->Ycr s bs tx msg fence first frames/\exists u v,List.In(u,v)frames/\YcJ s u b len) ->
(exists ws item,YaC s ws item/\YaC t ws item) /\
YfG bs pl rows n bo arr tx log buf msg fence first t next/\
(forall owns,Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns).
Proof.
intros D start M0 Site Fetch Fr Lo Gap Stack Call Before After Head Step.
pose proof Head as(_&_&_&ad&low&prior&_& (rn&L&_&_&_&_& (hp&old&fresh&warm&Lay) &_) &_).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Lay as(H&A&Max&BT&TF&FM&MF&FH&Bs&Ts&_).
destruct(Yfw input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as(Key&_).
pose proof Head as(_&_&_&z&l0&pri&_& (r0&ll&_&_& (h0&o&rr&_&_&_& (_&_&_&_&_&_&Name&_) &_) &_) &_).
pose proof(Yy9 input ctxt s0 k s bs tx log D M0 Site Bs Ts Name BT)as KeyGap.
change(w2n hp<=scratchStart)in Max.
destruct(YKh input ctxt s0 k s D Site)as(block&kb&Al0&B&Kb&Space).
rewrite Bs in B;injection B as<-.
assert(Sk:forall q u,reached YA s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ylm input ctxt s0 k s q u D Site R)as(b' &B' &K').
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)YA s q u(proj1 M)eq_refl R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
destruct(Y6G input ctxt s0 k s t ev rec kb(YE bs)D Site Fetch Fr Lo Gap Stack Kb Sk ltac:(lia)ltac:(lia)Call)as(_&G&Mem).
pose proof(YR9 s t _ M Fetch counter92 Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(W:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->YgLT bs log a ->memory t a=memory s a).
{ intros a Low End Safe;specialize(Safe Key KeyGap);apply Mem;[unfold YS5;lia|lia]. }
assert(Pt:Yo t hp)by(unfold Yo;rewrite G by(cbn;tauto);exact H).
refine(YiTR s t bs pl rows n bo arr tx log buf msg fence first frames next Head _ _ _ Step).
- intros ws item Cache Place Gaps.
pose proof(Yla s ws bs item Cache Place)as(_&Span).
destruct Cache as(h&H0&A0&Cap&L0&R).
pose proof(Yc3 s hp h H H0)as Eq;subst h.
pose proof(proj2(Yhy0 input ctxt s0 k s ws kb D Site(proj1 R)Kb))as Bottom.
split.
+exists hp;refine(conj Pt(conj A(conj Cap(conj L0 _)))).
refine(Yiz s t hp hp ws item R(N.le_refl _)_ Dom Byte _).
*exact(Yar _ _(proj1 ws_pointer_after_init) (YA,s) (proj1 M)eq_refl _ _ Call).
*intros c len q Seg Fit;apply Mem.
-- unfold YB,YS5 in*;destruct Seg as[(-> & ->)|Seg];[lia|].
pose proof R as(_&_&_&Room&Ready).
pose proof(YtY _ _ _ Ready _ _ Seg).
destruct(proj1(Gaps c len Seg));lia.
-- pose proof(Yk3 s hp ws item L0 R c len Seg)as(_&_&End).
unfold YB in Fit;lia.
+destruct Place as(l&u&Min&P).
pose proof P as(tab&b&i&v&c&S&Bound&_).
pose proof R as(_& (_&Slot) &_&Room&_).
unfold Yj in Slot;rewrite S in Slot;injection Slot as E.
exists l,u;split;[exact Min|].
apply(Yrr s t ws bs l u tab P S);[now rewrite E|].
intros;apply Mem;[unfold YS5;lia|lia].
- intros h os fs hot Layout;pose proof(Yc3 s hp h H(proj1 Layout))as Eq;subst h.
refine(YqZ s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp os fs hot Layout Pt A(conj(N.le_refl _)Max)_ _ Dom Byte _).
+apply G;cbn;tauto.
+apply G;cbn;tauto.
+intros q Cell;apply W.
*exact(YIi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout q Cell).
*exact(Ytc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout q Cell).
*intros K1 K2.
destruct Cell as[I|[I|[I|(r&c&len&I&Seg&Fq)]]];unfold YB in*;try lia.
pose proof Layout as(_&_&_&_&_&_&_&_&_&_&_&_&_&Group&_).
destruct(proj1 Group r I)as(_&Away).
assert(Region:YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first(YE bs)64)by(left;apply QgJ.active_key_region).
specialize(Away _ _ c len Region Seg);unfold YV in Away;lia.
- intros addr lo inner Rows.
refine(YgLU s t bs pl rows n bo arr tx first log(n2w 0)addr(BuilderKeyBuffer buf)msg fence first lo inner Before After G J Dom Byte _ Rows).
intros top x Ptr;pose proof(Yc3 s hp top H Ptr)as Eq;subst top;exact(W x).
Qed.
End Qx1.
Module QQZ.
Import QcW QaE Qat.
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
Import QTY QbUw QbUx QbV1 Qb4M QbUv Qp6 QiE Qar Qhr QdY Qag QU Qsq QaJ FrameIterationWork Qba QbZ QayX Qwo QCC QaD Qbx Qd6 Qa1 QQ QaK Qab Qcr QJ Qac QcV0 Qiu Qx1 Qb5K Qaa QN QhQ QG Qaz Qbv Qfj Qae QbDb.
Import QcTk Qdo QaR Qbh QaI QZ QY Qas Qaq QaA QgJ Qbs.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma YiTe {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns:Y7 s bs tx msg fence first owns ->
(forall b k,YS bs pl rows n bo arr tx log builder fence first b k ->owns b k) ->memaddrs t=memaddrs s ->be t=be s ->
(forall top a,Yo s top ->w2n bs<=w2n a ->w2n a+8<=w2n top ->YOY bs a ->YgLT bs log a ->memory t a=memory s a) ->account_snapshot s t bs tx.
Proof.
intros(hp&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Bl&_&_&Gr&_)Sub Dom Byte W.
change(w2n hp<=scratchStart)in Max.
refine(YiPl s t bs tx hp os Dom Byte Bl _ _).
- intros i J;unfold Yj;apply(W hp _ H);unfold YOY,YgLT;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros q I.
destruct(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))as(Q&Clear).
split;[exact Q|];intros b k a Seg Cell.
destruct Q as(Lo&_&Wide&Live).
destruct(Ycw s hp _ _ _ _ Live Lo Wide b k Seg)as(B&Size&End).
assert(Pre:owns(n2w 88)(w2n bs+80-88)).
{ apply Sub;left;left;unfold Ybq;right;right;right;right;right;auto. }
assert(Key:owns(YE bs)64).
{ apply Sub;left;exact(active_key_region bs pl rows n bo arr tx log builder). }
pose proof(Clear _ _ b k Pre Seg)as Low.
pose proof(Clear _ _ b k Key Seg)as Away.
unfold YB in Cell;unfold YV in Low,Away.
change(w2n(n2w 88:word 64))with 88 in Low.
apply(W hp _ H);unfold YOY,YgLT;lia.
Qed.
Lemma Y1B {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns:Y7 s bs tx msg fence first owns ->
(forall b k,YS bs pl rows n bo arr tx log builder fence first b k ->owns b k) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=scratchStart ->YOY bs a ->YgLT bs log a ->memory t a=memory s a) ->account_snapshot s t bs tx.
Proof.
intros Rt Sub Dom Byte W.
refine(YiTe s t bs pl rows n bo arr tx log builder msg fence first owns Rt Sub Dom Byte _).
destruct Rt as(hp&os&fs&ws&H&A&Max&_).
intros top a P Low End;unfold Yo in H,P;rewrite H in P;injection P as<-.
change(w2n hp<=scratchStart)in Max;apply W;lia.
Qed.
End QQZ.
Module QuE.
Import QEP QQZ Qdo Qla Qas Qae.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qij Q0x QOZ Qxl QbmH QNO QbMY Qar QT Qag QU QbEY Qe5 QaJ Qf1 QaD QaU QbEV QQ Qbk QaE Qcr Qce QJ Qac Qah QhD QvA QoF Qil Qm3 QN Qat QEL Qad.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cells.
Context(tag:YgB)(bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Local Abbreviation Pin:=(fun x:S=>Ydu tag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Lemma YiTf(x y:S)hp:Pin x ->Yo x hp ->memaddrs y=memaddrs x ->be y=be x ->
(forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a) ->Qdo.account_snapshot x y bs tx.
Proof.
intros(_&item&address&inner& (Placed&Cache) &_&_&_& (prior& (rn&_&_&_&_&RM&_) &_) &_)H Dom B Keep.
destruct(Yla x ws bs item(proj1 Cache)Placed)as(Wlo&Floor).
refine(YiTe x y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _ RM(fun _ _ W=>W)Dom B _).
intros h a Ph Low End _ _;unfold Yo in H,Ph;rewrite H in Ph;injection Ph as<-;apply Keep;lia.
Qed.
Lemma Y1Z(x y:S):Pin x ->memaddrs y=memaddrs x ->be y=be x ->
(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Qdo.account_snapshot x y bs tx.
Proof.
intros(_&item&address&inner&_&_&_&_& (prior& (rn&_&_&_&_&RM&_) &_) &_)Dom B Keep.
refine(Y1B x y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _ RM(fun _ _ W=>W)Dom B _).
intros a _ End _ _;exact(Keep a End).
Qed.
Lemma YiTg(x y:S):Pin x ->refund_path x y ->Qdo.account_snapshot x y bs tx.
Proof.
intros Seed Path.
assert(E:memaddrs y=memaddrs x/\be y=be x).
{ clear Seed;induction Path as[u v(_&D&B&_)|stmt u v ev rec fuel r Check M Fr St Run Flow|stmt u v r Run Keys Low|u v w A IH C J].
- exact(conj D B).
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);auto.
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);auto.
- exact(conj(eq_trans(proj1 J)(proj1 IH))(eq_trans(proj2 J)(proj2 IH))). }
exact(Y1Z x y Seed(proj1 E)(proj2 E)(Ygym x y Path)).
Qed.
End Cells.
End QuE.
Module QcV1.
Import QuE Qdo.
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
Import Qbg3 QbiV Qb6 QbiY QDN QbUs Qar QY QT QU Qcv QZ Qap QbA8 QaF QaD QQ Qxn QJ QCY QhD QvA QN Qbo Qcu Qad Qm1 Qla Qas Q7i QcI QfM.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:YgB).
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma YiTh(x y:T)bs pl rows n bo arr tx log buf msg fence first ws kb X hp stop:w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->table_heap_frame x y hp stop ->
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->Ydu cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ydu cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros BL LT F Keys(R&item&address&L& (Placed&Prefix) &Gaps&Loc&High&Rows&Saved).
pose proof F as[H T0 Al Span _ _ D B W].
split;[exact(Ytw x y bs tx msg fence first X hp stop R F)|].
exists item,address,L;refine(conj _(conj Gaps(conj Loc(conj High(conj _ Saved))))).
- exact(YgLP x y ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp stop
Placed Prefix H T0 Al Span Keys D B W).
- refine(YwG x y hp stop bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(Yss tx cacheTag)L Rows F _ BL LT).
intros k I;apply Keys;destruct I as[<-|[<-|[<-|[]]]];discriminate.
Qed.
Definition YiTi(en:T)child message bs pl rows n bo arr tx log buf msg fence first ws kb X:=forall x y rv hp len key,reached Qcv.finish_body en(Yi guestFn_set_code)x ->table_heap_frame en x hp(Yab hp(len+n2w 8)%w) ->mapped x ->YF x child ->FLOOKUP(globals x)(strlit "scratch_ptr")=FLOOKUP(globals en)(strlit "scratch_ptr") ->Yj x child 160=panSem.Word(n2w 0) ->Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->Ya x(strlit "addr")key ->Yj x message 32=panSem.Word key ->
(w2n child+280<=w2n(message+n2w 32)%w ->Yj x message 32=Yj en message 32) ->w2n len<=65536 ->w2n hp+w2n len<=w2n Yz ->Yb8 en x bs tx msg fence first ->Yax x ->evaluate(Yi guestFn_set_code,x)=(Some(panSem.Return rv),y) ->Ydu cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->exists ws1 kb1,Ydu cacheTag y bs pl rows n bo arr tx log buf msg fence first ws1 kb1 X/\account_snapshot x y bs tx.
Lemma YiTj(en mid:T)child message bs pl rows n bo arr tx log buf msg fence first ws kb X:w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped en ->YF en child ->YH child ->Yax en ->returned_deposit en en mid child message ->Ydu cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->YiTi en child message bs pl rows n bo arr tx log buf msg fence first ws kb X ->exists ws1 kb1,Ydu cacheTag mid bs pl rows n bo arr tx log buf msg fence first ws1 kb1 X/\account_snapshot en mid bs tx.
Proof.
intros BL LT M A Fr Links Ret Seed Publish.
pose proof(proj1 Seed)as R.
pose proof R as(hp&os&fs&warm&H&Al&Cap&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct(YgrX en en mid child message hp M A H Cap Ret)as(c&x&y&rv&len&key&At&Mc&Mx&Fee&Size&Small&Code&Len&Addr&Cell&Bound&Heap&Gl&High&Body&Back).
pose proof(YZr en c x child _ _ Fr Fee Heap)as Step.
destruct(YgrT en c x child _ Fee Gl High)as(Safe&W).
assert(Ax:YF x child)by(unfold YF;rewrite(proj2 Safe)by(cbn;tauto);exact A).
assert(Zero:Yj x child 160=panSem.Word(n2w 0)).
{ unfold Yj;rewrite W;[exact(proj1 Ret)| |].
all:destruct Fr as(L&Roof&_);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite Yq by lia;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yq in Eq by lia;lia. }
assert(Pass:Yb8 en x bs tx msg fence first).
{ intros Q Tq;destruct Step as[Ptr P Alx Span Bs Ts D B W0].
exact(Y6k en x bs tx msg fence first _ _ Q Q(fun _ _ I=>or_introl I)Tq Ptr P Alx Span Bs Ts D B W0). }
destruct Back as(MG&D&B).
assert(Msg:w2n child+280<=w2n(message+n2w 32)%w ->Yj x message 32=Yj en message 32).
{ intro Above;unfold Yj;apply W.
- pose proof(proj1 Fr);lia.
- intros i I Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_&Roof&_);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
cbn in I;rewrite(Yq child i)in Eq by lia;lia. }
assert(Keys:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x)k=FLOOKUP(globals en)k).
{ intros k Ne;rewrite Gl,FLOOKUP_UPDATE,(proj1 Fee).
unfold bool_decide;destruct(decide _);congruence||reflexivity. }
pose proof(YiTh en x bs pl rows n bo arr tx log buf msg fence first ws kb X _ _ BL LT Step Keys Seed)as Sx.
destruct(Publish x y rv hp len key At Step Mx Ax(proj2 Safe(strlit "scratch_ptr")ltac:(cbn;tauto))Zero Code Len Addr Cell Msg Small Bound Pass(YtM en x bs tx msg fence first X _ _ R Step Links)Body Sx)as(ws1&kb1&Sy&Sxy).
exists ws1,kb1;split.
2:{ refine(Ych en x mid bs tx _(Ych x y mid bs tx Sxy(Y1Z cacheTag bs pl rows n bo arr tx log buf msg fence first ws1 kb1 X y mid Sy D B(fun a _=>f_equal(fun m=>m a) (f_equal fst MG:memory mid=memory y))))).
destruct Step as[Ptr P Alx Span Bs Ts Dx Bx W0].
exact(YiTf cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X en x _ Seed Ptr Dx Bx(fun a _=>W0 a)). }
refine(Yyv cacheTag y mid bs pl rows n bo arr tx log buf msg fence first ws1 kb1 X BL LT _ Sy).
exact(conj(f_equal snd MG)(conj D(conj B(fun a _=>f_equal(fun m=>m a) (f_equal fst MG:memory mid=memory y))))).
Qed.
End TrackCache.
End QcV1.
Module QqA.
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
Import QaA QcI QbkM Qxl QEP Qar Qsq QaD QkZ Qmj Qd6 QmQ QhD QPm Qbh QaR QN Qaq Qae Qad.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque Yh evaluate.
Import ListNotations.
Lemma YiTk {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first h top os fs ws owns:w2n h<=w2n top ->Ygq s bs pl rows n bo arr tx log builder msg fence first h os fs ws ->Ygq t bs pl rows n bo arr tx log builder msg fence first top os fs ws ->Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns.
Proof.
intros Grow(H&_&_&_&_&_&_&_&_&_&O&R&W&Group&_)
(Pt&Al&Max&Bl&Tx&Fence&Msg&Top&Bs&Ts&Ot&Rt&Wt&Gt&Unique&_)
(h' &os' &fs' &ws' &H' &_&_&_&_&_&_&_&_&_&O' &R' &W' &Group' &_&Bounds').
unfold Yo in H';rewrite H in H';injection H' as<-.
assert(Os:os=os').
{ apply(Yvz s h h bs _ os os' O O');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
assert(Fs:fs=fs').
{ apply(Yvz s h h tx _ fs fs' R R');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))). }
assert(Ws:ws=ws').
{ apply(Yvz s h h msg _ ws ws' W W');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_intror I)))). }
subst os' fs' ws';exists top,os,fs,ws.
refine(conj Pt(conj Al(conj Max(conj Bl(conj Tx(conj Fence(conj Msg(conj Top(conj Bs(conj Ts(conj Ot(conj Rt(conj Wt(conj _(conj Unique _))))))))))))))).
2:{ intros b len I;specialize(Bounds' b len I);lia. }
split;[|exact(proj2 Gt)];intros item I;exact(conj(proj1(proj1 Gt item I))(proj2(proj1 Group' item I))).
Qed.
Lemma YKH(x z:state 64 HostMemory.HostMemory)hp stop bs pl rows n bo arr tx log buf msg fence first ws kb X:let builder:=BuilderKeyBuffer buf in
Yo x hp ->Yo z stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->memaddrs z=memaddrs x ->be z=be x ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ws";strlit "bs";strlit "ts"] ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a) ->Ydu cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ydu cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros builder P T Al Span D B0 Keys Before After Mem(RT&item&address&items& (Placed&Cache) &Gaps&Loc&High&Rows&Sep).
destruct(Yla x ws bs item(proj1 Cache)Placed)as(Wlo&Floor).
pose proof Cache as(_&_&_&p&old&fresh&warm&Lay&Apart).
pose proof(Yc3 x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_&_&_&BT&TF&FM&Top&FH&_).
assert(Bs:FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(Ts:FLOOKUP(globals z)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))by(apply Keys;cbn;tauto).
assert(Post:Ygq z bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ refine(YqZ x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm Lay T Al Span Bs Ts D B0 _).
intros a A;apply Mem;[pose proof(YIi x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A);lia|exact(Ytc x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)]. }
split;[exact(YiTk x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm X(proj1 Span)Lay Post RT)|].
exists item,address,items;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Sep))))).
- apply(Yhe x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros q Low End;apply Mem;lia.
- pose proof Cache as((h&H&_&_&Base&Ready) &Clear&Buf&_).
pose proof(Yc3 x hp h P H)as E;subst h.
split.
+exists stop;refine(conj T(conj Al(conj(proj2 Span)(conj Base _)))).
refine(Yiz x z hp stop ws item Ready(proj1 Span) (Keys(strlit "ws")ltac:(cbn;tauto))D B0 _).
intros b len a R C.
destruct(Yk3 x hp ws item Base Ready b len R)as(_&_&End).
unfold YB in C.
apply Mem;[|lia].
destruct R as[(-> &_)|Seg];[lia|].
destruct Ready as(_&_&_&Fit&Re).
pose proof(YtY x hp item Re b len Seg);lia.
+refine(conj Clear(conj Buf _)).
exists stop,old,fresh,warm;exact(conj Post Apart).
- pose proof Rows as(prior& (rn&_&_&_&_&_&_&Ext&_) &_).
refine(Ygug x z bs pl rows n bo arr tx first log _ address builder msg fence first(Yss tx cacheTag)hp old fresh warm items
Rows Lay After D B0 _ Bs Ts _(ex_intro _ stop(conj T(conj Al Span)))).
+intros k I;apply Keys;cbn in I|-*;tauto.
+pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
intros a[[B|[Tx|[M|(r&b&len&I&Seg&Cell)]]]|J];apply Mem;try solve[unfold YB in*;lia].
all:destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Rep);destruct(Ycw x hp _ _ _ _ Rep Base Wide b len Seg)as(Lb&_&End);assert(Early:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity);pose proof(proj2(proj1 Gr r I)_ _ _ _ Early Seg)as Away;unfold YB in Cell;unfold YV in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
End TrackCache.
End QqA.
Module QSr.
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
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem YiTl input ctxt initial k main sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in(forall p u,reached main sys p u ->FLOOKUP(globals u)YaH=FLOOKUP(globals(YcC start))YaH) ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_get_account_optional)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yba start ws ->w2n YG<=w2n bs ->forall key,(account_key_phase true s tx key/\YeW s bs key \/Ye6 s tx 8 20 key/\Ye6 s bs 72 20 key) ->Ya s(strlit "addr")key ->YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ycf s ws bs ->Ycf t ws bs/\YbG t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Origin Sys At U P Run Time Work Sponge key Mode Ka Prefix Placed.
pose proof Prefix as Initial.
pose proof(Qaa.Yn _ _ _ _ _ _ Sys At)as Visit.
pose proof(YP _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as Code.
pose proof(YEW s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
set(O:=Ymu ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;left;split;reflexivity).
destruct Prefix as((hp&H&Al&Lim&Low&C) &Gap&Buf&h&old&fresh&warm&Layout&_).
assert(RM:Yao s bs pl rows n bo arr tx log builder msg fence first)by(exists h,old,fresh,warm;exact Layout).
pose proof Placed as(l&r&Min&tab&_&_&_&_&Slot&Below&_).
pose proof(proj2(proj1(proj2 C)))as Tab.
unfold QY.Yj in Tab;rewrite Slot in Tab;injection Tab as ->.
pose proof(proj1(proj2(proj2(proj2 C))))as Span0.
assert(Early:w2n ws<=w2n bs)by lia.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(Qaj.YR guestAst _ initial D)).
assert(W:YGF(Yi guestFn_get_account_optional)s(fun u=>Yao u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first O/\frozen O ws s u)).
{ intros en last v AtW(Rm&Ro&Fz)Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct Work as(Front&_&_&nib&Nib&Before).
pose proof(eq_trans(Origin after_block_read en(Qaa.Yn _ _ _ _ _ _ At AtW))Nib)as NibNow.
pose proof Rm as(q&os&fs&warm' &Hq&Aq&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxk input ctxt initial k en last lower ws q nib v D Where U P ltac:(lia)Hq Aq ltac:(lia)Front NibNow Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
assert(BK:forall a,w2n bs<=w2n a ->w2n a+8<=w2n q ->memory last a=memory en a)by(intros;apply Keep;lia).
split;[exact(Y2k en last bs pl rows n bo arr tx log builder msg fence first q next Rm Hq Hn Aln Span BG TG Dom Be BK)|].
split;[exact(Yf5z en last bs tx msg fence first O q next Ro P88 Hq Hn Aln Span BG TG Dom Be BK)|].
intros a T;rewrite(Keep a(proj1 T)(Yfx2 ws en bs tx msg fence first O q a Ro Hq T));exact(Fz a T). }
assert(Done:Yao t bs pl rows n bo arr tx log builder msg fence first/\
Y7 t bs tx msg fence first O/\frozen O ws s t).
{ destruct Mode as[(Kp&Kb)|(Kp&Kb)].
- exact(Yfx1 ws(Yi guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O(path_mapped _ _ _ _ M Visit) (reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run).
- exact(resident_frozen(Yi guestFn_get_account_optional)s s t s ws key ret bs pl rows n bo arr tx log builder msg fence first O(path_mapped _ _ _ _ M Visit) (reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run). }
destruct Done
as((stop&_&_&_&Ptr&A&Cap&_) &Post&Keep).
split.
{ apply(Yhe s t ws bs item kb pl rows n bo arr tx log builder msg fence first Initial Placed).
intros a L Upper;apply Keep;split;[lia|].
exists(n2w 88),(w2n bs+80-88);split;[exact P88|].
change sourceBase with 2701131776 in Low;unfold YB;change(w2n(n2w 88:word 64))with 88;lia. }
refine(YPq t ws item kb bs pl rows n bo arr tx log builder msg fence first _ Gap Buf Post).
exists stop;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
destruct(YgJg s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)as(next&N&Grow&_).
unfold Yo in Ptr;rewrite Ptr in N;injection N as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
refine(Yiz s t hp stop ws item C Grow _ Dom B _).
- exact(Yar _ _(proj1 ws_pointer_after_init) (Yi guestFn_get_account_optional,s)Code eq_refl _ _ Run).
- intros b len a Reg Cell;apply Keep;split;[|exists b,len;exact(conj(or_intror Reg)Cell)].
destruct Cell as(L&_);destruct Reg as[(-> & ->)|Seg];[exact L|].
destruct C as(_&_&_&Bound&Ready).
pose proof(YtY s hp item Ready b len Seg);lia.
Qed.
Theorem YiTm input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start YA sys ->reached YA sys(Yi guestFn_get_account_optional)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yba start ws ->w2n YG<=w2n bs ->forall key,(account_key_phase true s tx key/\YeW s bs key \/Ye6 s tx 8 20 key/\Ye6 s bs 72 20 key) ->Ya s(strlit "addr")key ->YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ycf s ws bs ->Ycf t ws bs/\YbG t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys.
exact(YiTl input ctxt initial k YA sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D(fun p u=>YhyY input ctxt initial k sys p u D Sys)Sys).
Qed.
End QSr.
Module QWO.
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
Import Qjh QbI QaB Q1O QbTk Qxl Q2F QbjO Qbbl QDN QT QU Qbig Qav Qan Qr8 QaJ QaD QQ QbS Qs4 Qn5 Qc5 Q5I Qab Qai QbJ QJ Qb8 Qac QSr Qfc QgG QnS Qaa QN Qqq QG QRL Qag QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If Yqz Ygj panLang.Skip).
Theorem YiTn input ctxt s0 k lower main sys s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout key ret ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=fun x=>Yop x ws item kb bs pl rows n bo arr tx log builder msg fence first/\Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout in(forall p u,reached main sys p u ->FLOOKUP(globals u)YaH=FLOOKUP(globals(YcC start))YaH) ->mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_get_account)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->G s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n YG<=w2n bs ->Yba start ws ->
(account_key_phase true s tx key/\ YeW s bs key \/Ye6 s tx 8 20 key/\Ye6 s bs 72 20 key) ->Ya s(strlit "addr")key ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros D start G Origin Map Sys Path U P Tables B After Sponge Work Mode Addr Run Time.
pose proof(Qaa.Yn _ _ _ _ _ _ Sys Path)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
assert(Same:forall a b,Yl b=Yl a ->G a ->G b).
{ intros a b E(Pl&Rows);exact(conj(Yrn a b ws item kb bs pl rows n bo arr tx log builder msg fence first E Pl)
(YcN a b bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout B After E Rows)). }
assert(Optional:forall en last v,reached(Yi guestFn_get_account)s(Yi guestFn_get_account_optional)en ->Yl en=Yl s ->
(forall m,Ya s(strlit "addr")m ->Ya en(strlit "addr")m) ->G en ->evaluate(Yi guestFn_get_account_optional,en)=(Some(panSem.Return v),last) ->G last).
{ intros en last v At E Ad GE Get.
assert(ModeE:account_key_phase true en tx key/\YeW en bs key \/Ye6 en tx 8 20 key/\Ye6 en bs 72 20 key).
{ destruct Mode as[(Phase&Block)|(Phase&Block)].
- left;exact(conj(account_key_phase_frame true s en tx key E Phase)(Yio s en bs key E Block)).
- right;exact(conj(YnK s en tx 8 20 key E Phase)(YnK s en bs 72 20 key E Block)). }
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Get)as Cut.
destruct GE as((Place&Cache) &Rows).
split.
- exact(YiTl input ctxt s0 k main sys en last v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Origin Sys(Qaa.Yn _ _ _ _ _ _ Path At)U P Get ltac:(lia)Work Sponge key ModeE(Ad _ Addr)Cache Place).
- destruct ModeE as[(Tx&Bs)|(Tx&Bs)].
+exact(YgJl input ctxt s0 k en last v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout
D(Qaa.Yn _ _ _ _ _ _ Root At)U P Get ltac:(lia)Sponge B After key Tx Bs(Ad _ Addr)Rows).
+exact(YgaZ input ctxt s0 k en last v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout
D(Qaa.Yn _ _ _ _ _ _ Root At)U P Get ltac:(lia)Sponge B After key Tx Bs(Ad _ Addr)Rows). }
pose proof(reached_root(Yi guestFn_get_account)s)as Visit.
rewrite Yv1 in Visit,Run.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Get&Post&Tail&Frame&_).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(Yd2 _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0& -> &Lm& ->).
assert(Tm:G mid).
{ apply(Optional _ mid value Read eq_refl);[|exact(Same s(set_locals ls(dec_clock s))eq_refl Tables)|exact Get].
intros m Hm;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Hm;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Hm.
rewrite Hm in Args;injection Args as Em;subst m0;unfold Ya;cbn[set_locals locals];exact Lm. }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in*.
assert(Tb:G b)by exact(Same mid b eq_refl Tm).
destruct(YaD empty_test final_account b last ret eq_refl Tail)as(u&Test&End).
apply(Same u t(eq_trans Frame(YjL _ _ _ _ End))).
destruct(Yqs _ _ _ _ Test)as[(bit&Cond&Nonzero&Empty)| ->];[|exact Tb].
assert(At:reached(Yi guestFn_get_account)s Ygj b).
{ refine(reached_child _ _ empty_test b _ _(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run Yqz Ygj panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct Tb as((Place&Cache) &Rows).
pose proof Rows as(_& (_&_&_&_&_& (hp&os&fs&warm&H&A&Hi&BT&TF&FM&MF&FH&_) &_) &_).
pose proof(Qaa.Yn _ _ _ _ _ _ Root At)as Site.
destruct(Ygrl start b u hp Map(Yae _ _ _ D)Site H A Hi ltac:(lia)Empty)as(next&Alloc&Keys).
split.
{ destruct Alloc as[_ Pt Al Span BG TG Dom By Keep].
split.
- refine(Yhe b u ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place _).
intros;apply Keep;lia.
- exact(Ygsl b u ws item kb bs pl rows n bo arr tx log builder msg fence first hp next Cache H Pt Al Span(Ygaw b u(path_mapped _ _ _ _ Map Site)Empty)Dom By Keep). }
exact(YwG b u hp next bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout Rows Alloc(fun k I=>Ygaw b u(path_mapped _ _ _ _ Map Site)Empty k
ltac:(destruct I as[<-|[<-|[<-|[]]]];discriminate))B After).
Qed.
Theorem YiTo input ctxt s0 k lower sys s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout key ret ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=fun x=>Yop x ws item kb bs pl rows n bo arr tx log builder msg fence first/\Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout in
let main:=YA in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_get_account)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->G s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n YG<=w2n bs ->Yba start ws ->
(account_key_phase true s tx key/\ YeW s bs key \/Ye6 s tx 8 20 key/\Ye6 s bs 72 20 key) ->Ya s(strlit "addr")key ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros D start G main Map Sys.
exact(YiTn input ctxt s0 k lower main sys s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout key ret ws item kb
D(fun p u=>YhyY input ctxt s0 k sys p u D Sys)Map Sys).
Qed.
End QWO.
Module QcV2.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QEy QgK QeH Qag Qav Qaj Qa7 QaD Qb7 QQ Qa6 Qc9 Qaf QJ QaI QN QG Qaz Qbv.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YiTp input ctxt s0 k d body en bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yeo d ->reached Yeo d body en ->Yao en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->w2n(YE bs)+64<=w2n log/\Yak bs tx/\FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) /\
w2n bs+80<=w2n log/\w2n log+YJ<=w2n tx/\
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)).
Proof.
intros D start Visit Path R J.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof R as(h&old&fresh&warm&_&_&Limit&Positive&Tlo&Fence&Msg&Bound&B&T&_).
destruct(YCy input ctxt s0 k d _ en bs tx D Visit Path B T Positive)as(j&Low&High&Name).
destruct journal_globals_fixed as((Stable&JK) & (Fixed&CK)).
pose proof(YP _ _(proj1 M)_ _ Visit)as Cs.
rewrite(proj2(Yal _ _ JK _ _ _ _ Cs Stable Path)),Name in J;injection J as ->.
destruct(YAU start d M(Qav.Yae _ _ _ D)Visit)as(buf&actual&stop& (_&_&Cap&_) &_).
destruct(Qb7.initialized_block_key_address input ctxt s0 k d D Visit)as(base&BG&K).
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Path)),BG in B.
injection B as ->.
destruct initialized_tail_checked as(_&_&_&_&StableKey&Keeps&_).
pose proof(YlR bs ltac:(lia)).
split;[exact Low|]. split;[split;lia|]. split;[rewrite(proj2(Yal _ _ Keeps _ _ _ _ Cs StableKey Path));exact K|].
split;[lia|]. split;[exact High|].
rewrite(proj2(Yal _ _ CK _ _ _ _ Cs Fixed Path));exact Cap.
Qed.
End QcV2.
Module QcV3.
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
Import ListNotations.
Import Qjh Qhe QXT QbkL Qyf QD4 Qbf3 QbeT Qxl QHV Qee QCu Qb6 Q0f QEP QeH Qar QT QCZ QU QcLK Qan QaJ Qaj Qvc QQ QbS Qs4 Qn5 Qab Qai QJ Qb8 Qac Qah QcRE QWO Qny QhD QqA QnS Qaa QN Qaq QdC QG Qaz QcV2 Qij Qag Qa7 QlU QdD Qcz Qjg Qii Qmp Qbi QaT Qaf.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(Yi guestFn_increment_nonce).
Theorem YiTq sel ws kb input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log buf msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>Ybv u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>Ycv bs tx msg fence first u ca in
reached QG.entry_call boot Yeo d ->reached Yeo d nonce s ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ydu cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->Ydu cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros D boot builder Tables Key Root Rd U P M I Addr K J Floor Call Time Seed.
assert(Map:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(YP _ _(proj1 Map)_ _ Root)as C.
assert(Origin:forall p u,reached Yeo d p u ->FLOOKUP(globals u)YaH=FLOOKUP(globals(YcC boot))YaH).
{ intros p u Route.
assert(Stable:keeps_key YaH Ys1 Yeo=true)by(vm_compute;reflexivity).
rewrite(proj2(Yal _ _(proj1 nibble_key_checked)_ _ _ _ C Stable Route)).
exact(Y3n input ctxt initial k d D Root). }
pose proof Seed as(_&i0&a0&l0& (_& (h0&_&_&_&_& (Ws&_)) &_) &_).
rewrite(proj2(Yal _ _(proj1 ws_pointer_after_init)_ d _ s C(proj2 ws_pointer_after_init)Rd))in Ws.
destruct(Y5G input ctxt initial k d D Root)as(h_init&other&block&row&_&_&_&_&_&Work& (Other&_) &_).
rewrite Ws in Other;injection Other as<-.
destruct(YiTp input ctxt initial k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd(proj1 I)J)as(High&Order&_&Before&After&_).
pose proof(YiKN s bs pl rows n bo arr tx log builder msg fence first I Order)as IxS.
pose proof(Yn _ _ _ _ _ _ Root Rd)as Site.
assert(Read:forall g z val,reached nonce s(Yi guestFn_get_account)g ->Yl g=Yl s ->Ya g(strlit "addr")ca ->evaluate(Yi guestFn_get_account,g)=(Some(panSem.Return val),z) ->Tables z/\Key z/\Ydu cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ intros g z val At E Arg Get.
pose proof(Yel s g bs pl rows n bo arr tx log builder msg fence first(f_equal Yy E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(Yn _ _ _ _ _ _ Site At)as Visit.
assert(Kg:Key g).
{ destruct K as[Sep|Created];[now left|right].
exact(Yca s g _ _ _ _ _ _(Ya4 s g _ _ _ _ _ E)Created). }
assert(Both:Tables z/\Yb8 g z bs tx msg fence first/\
(forall a,YB msg 176 a ->memory z a=memory g a)).
{ destruct Kg as[Sep|Created].
- destruct(Y0x input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Sep Floor Get ltac:(lia))as(New&Keep&Words);auto.
- destruct(YZd input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Created Floor Get ltac:(lia))as(New&Keep&Words);auto. }
destruct Both as(New&Keep&Words).
split;[exact New|split].
- destruct Kg as[Sep|Created];[now left|right];exact(Yca g z _ _ _ _ _ _ Keep Created).
- destruct(pinned_frame cacheTag s g bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After E Seed)as(RT&item&address&items&Place&Gap0&Loc&Above&Rows&Sep).
split;[exact(Keep sel RT)|].
pose proof(YiKN g bs pl rows n bo arr tx log builder msg fence first L Order)as Ig.
assert(Mode:account_key_phase true g tx ca/\ YeW g bs ca \/Ye6 g tx 8 20 ca/\Ye6 g bs 72 20 ca).
{ destruct(Ywn bs tx msg fence first g ca Kg(proj2(proj2 Ig)))as[SepKey|Res];[left|now right].
apply(Yf5 g bs tx ca(proj2(proj2 Ig))).
destruct SepKey as[KeyLow|Upper];[exact(YoS g bs pl rows n bo arr tx log builder msg fence first ca Ig KeyLow)|now left]. }
destruct(YiTn input ctxt initial k lower Yeo d g z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yss tx cacheTag)items ca val ws item kb
D Origin Map Root(Yn _ _ _ _ _ _ Rd At)U P(conj Place Rows)Before After Floor Work Mode Arg Get ltac:(lia))as(Post&Next).
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))). }
unshelve epose proof(Yghg s t ret ca M Addr _ Call)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Arg&Get&At&A&Fresh&Frame&Body&End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live&Ix&Ord&Links) &Kz&Rz).
pose proof(Yse z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Ku:Key u).
{ destruct Kz as[Sep|Created];[now left|right].
exact(Yca z u _ _ _ _ _ _(fun X H=>proj1(Yxy z u _ _ _ _ _ hp top Frame X H))Created). }
pose proof(Yn _ _ _ _ _ _ Rd At)as Path.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)).
{ destruct(proj1 journal_globals_fixed)as(StableJ&JK).
rewrite(proj2(Yal _ _ JK _ _ _ _ C StableJ Path)),
<-(proj2(Yal _ _ JK _ _ _ _ C StableJ Rd));exact J. }
destruct(YiTp input ctxt initial k d _ u bs pl rows n bo arr tx log builder msg fence first D Root Path(proj1 New)Ju)as(_&_&Buf&_&_&Cap).
assert(Bu:Ydu cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ destruct Fresh as[Ptr Stop Al Span G Dom Byte Keep _].
refine(YKH cacheTag z u hp top bs pl rows n bo arr tx log buf msg fence first ws kb sel Ptr Stop Al Span Dom Byte _ Before After _ Rz).
- intros key Q;apply G;cbn in Q;repeat destruct Q as[<-|Q];try contradiction;discriminate.
- intros cell Start UpperBound;apply Keep;[pose proof(proj1 Work);lia|exact UpperBound]. }
destruct Bu as(RT&item&address&inner& (Placed&Cache) &Gap0&JGap&Above&Rows&Sep).
apply(pinned_frame cacheTag last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After End).
assert(ReadTx:YoB tx ca \/Ycb u bs tx msg fence first ca).
{ destruct Ku as[[Older|Upper]|Owned];[left;left;lia|left;now right|now right]. }
pose proof New as(Rm&Idx&Floors&All).
destruct(YgzT u last bs pl rows n bo arr tx log builder msg fence first v ca(path_mapped _ _ _ _ M At)Rm Idx Floors All Order Buf Before After Ju Cap A ReadTx Body)as(_&_&_&_&Move&_&Early).
split;[exact(Move sel RT)|].
assert(Gap:YtZ log inner item).
{ intros b0 len c0 size[(-> & ->)|(q0&In0&Seg)]Cell.
- exact(JGap c0 size Cell).
- pose proof(proj1 Sep q0 In0 c0 size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YV in*;tauto. }
destruct(Yla u ws bs item(proj1 Cache)Placed)as(Base&Span).
destruct(Yguf bs pl rows n bo arr tx log buf address msg fence first(Yss tx cacheTag)boot u last v ca inner ws item kb
Map(Yn _ _ _ _ _ _ Root Path)Base Span Gap Order High After New Buf Rows Cache A Ku Body)as(Rend&Cend).
exists item,address,inner;refine(conj(conj _ Cend)(conj Gap0(conj JGap(conj Above(conj Rend Sep))))).
apply(Yhe u last ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros cell Low Top;assert(Min:88<=w2n cell)by lia;exact(Early cell(conj Min Top)).
Qed.
End TrackCache.
End QcV3.
Module QcV4.
Import Qayc.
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
Import QaA QY QT QU QGl QZ QQ QcTk Qdo Qkt Qoy Qbh QaI QN Qaq Qas QaQ Qbq QaW.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
 
Lemma YiTr {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(access:bool)sp tab ret:Yao s bs pl rows n bo arr tx log builder msg fence first ->List.In sp(if access then message_access_rows else tx_rows) ->Yj s(if access then msg else tx)(record_offset sp)=Word tab ->mapped s ->Ya s(strlit "t")tab ->
((exists key value,Ya s(strlit "key")key/\Ya s(strlit "value")value/\
evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/evaluate(Yi guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->Qdo.account_snapshot s t bs tx.
Proof.
intros(hp&old&fresh&warm&H&Al&Lim&BT&TF&FM&Top&Fit&BG&TG&Block&Tx&Warm&Group&ND&Bounds)Sp Field M T Body.
assert(Binding:exists item,List.In item(fresh++warm) /\tab=Yx item).
{ destruct access.
- destruct(Ybn _ _ _ _ sp Warm Sp)as(pre0&item&rest0&Eq0&Sl&_).
exists item;split;[apply in_or_app;right;rewrite Eq0;apply in_elt|].
pose proof(proj2 Sl)as Read0;rewrite Field in Read0;now injection Read0.
- destruct(Ybn _ _ _ _ sp Tx Sp)as(pre0&item&rest0&Eq0&Sl&_).
exists item;split;[apply in_or_app;left;rewrite Eq0;apply in_elt|].
pose proof(proj2 Sl)as Read0;rewrite Field in Read0;now injection Read0. }
destruct Binding as(item&It& ->).
assert(In:List.In item((old++fresh)++warm))by(rewrite<-app_assoc;apply in_or_app;auto).
pose proof(proj1(proj1 Group item In))as Ready.
assert(Effect:memaddrs t=memaddrs s/\be t=be s/\
forall b len a,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->
(forall c k,YZ item c k ->YV b len c k) ->YB b len a ->memory t a=memory s a).
{ destruct Body as[(key&value&K&V&Run)|Run];destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);split;[exact D|split;[exact B|]|exact D|split;[exact B|]].
- intros b len a Low Size End Apart Cell.
assert(A:Yaw(fun x n=>x=b/\n=len)item).
{ intros x nn c k(-> & ->);apply Apart. }
exact(Ykr s t hp item key value ret Ready H Lim M T K V Run b len a Low Size End(proj1(Yfk _ _)A b len(conj eq_refl eq_refl))Cell).
- intros b len a Low Size End Apart Cell.
apply(YvN s t item hp ret Ready(proj1 M)T Run).
intros(c&k&Seg&C);pose proof(Apart c k Seg);unfold YB,YV in*;lia. }
destruct Effect as(D&B&Keep).
set(O:=YS bs pl rows n bo arr tx log builder fence first).
assert(Owned:forall b len a,O b len ->YB b len a ->memory t a=memory s a).
{ intros b len a Ob Cell;destruct(Bounds b len Ob)as(Low&Size&End).
exact(Keep b len a Low Size End(fun c k=>proj2(proj1 Group item In)b len c k Ob)Cell). }
refine(Y3s s t bs tx hp old D B Block _ _).
- intros i J;unfold Yj;apply(Owned bs 80);[left;left;left;auto|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros r Old.
assert(I:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
split;[exact(proj1(proj1 Group r I))|].
assert(Ne:Yx item<>Yx r).
{ rewrite<-app_assoc in ND;exact(not_eq_sym(YeYt old(fresh++warm)r item ND Old It)). }
intros b len a Seg Cell.
pose proof(proj2 Group item r In I Ne)as Peer.
destruct(proj1(proj1 Group r I))as(Base&_&Str&Rep).
destruct(Ycw s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
exact(Keep b len a Low Size End(fun c k=>Peer b len c k Seg)Cell).
Qed.
Lemma YiTs {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sp tab ret:Yao s bs pl rows n bo arr tx log builder msg fence first ->List.In sp tx_rows ->Yj s tx(record_offset sp)=Word tab ->mapped s ->Ya s(strlit "t")tab ->
((exists key value,Ya s(strlit "key")key/\Ya s(strlit "value")value/\
evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/evaluate(Yi guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->Qdo.account_snapshot s t bs tx.
Proof.
exact(YiTr s t bs pl rows n bo arr tx log builder msg fence first false sp tab ret).
Qed.
End QcV4.
Module QcV5.
Import QcV4 Qdo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qeb QaA Qbd QY QT QU QZ QaH QQ Qaw Qgl Qac QaI QN Qaq Qas QaQ Qae Qbq QaW Qcp Qad.
Open Scope N_scope.
Import QgT Qaio.
Theorem YiTt {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key:Yao s bs pl rows n bo arr tx log builder msg fence first ->List.In row tx_rows ->mapped s ->Ya s(strlit name)key ->evaluate(YdZ(record_offset row)name,s)=(None,t) ->Qdo.account_snapshot s t bs tx.
Proof.
intros G Member M Key Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
destruct(Ybn s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Ylk s t(record_offset row)name tx(Yx item)key(proj1 M)TG Slot Key Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx(record_offset row)=Word(Yx item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
refine(YdX s fin t bs tx Exit _).
refine(Ych s en fin bs tx(YdX s s en bs tx Entry(Yjd s bs tx))_).
refine(YiTs en fin bs pl rows n bo arr tx log builder msg fence first row _ rv(Ycm s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)Member SlotE Me T _).
left;exists key,(n2w 1);auto.
Qed.
End QcV5.
Module QcV6.
Import QWp QFF Qbh QT.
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
Import QbA Qbd QY QZ QMV Qa9 Qac Qb9 Qayc QaI QN QSh Qaq Qas Qkm QboF QaQ QaW Qcj QBa QDd Qdo QaA QTb QuY Qcp Qoy Qae Qa3 Qbq QQ QU QJ Qp2 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Lemma YiTu {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp r key value ret:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->Yj s bs 72=Word(Yx r) ->YaP s hp r ->
(YJX(Yx r)(array_order(table_arrays_at r))(YcX(table_arrays_at r))key hp(Yau r) \/YIZ hp r key) ->mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Qdo.account_snapshot s t bs tx.
Proof.
intros(h&old&fresh&warm&H&Al&Lim&BT&TF&FM&MF&FH&_&_&Bl&Tx&_&Group&ND&Bounds)Ptr Slot Tr Rel M T K V Run.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(Yzr _ _ _ Bl YaF ltac:(apply in_or_app;right;now left))as(q&I& (_&Field) &_).
change(Yj s bs 72=Word(Yx q))in Field.
rewrite Slot in Field;injection Field as Addr.
assert(InQ:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(r=q)by exact(Ya8 s hp hp r q(proj1 Tr)(proj1(proj1 Group q InQ))Addr).
subst q.
assert(Keep:forall b k a,YS bs pl rows n bo arr tx log builder fence first b k ->YB b k a ->memory t a=memory s a).
{ intros b k a Own Cell;destruct(Bounds b k Own)as(Low&Size&End).
exact(Ykr s t hp r key value ret(proj1 Tr)Ptr Lim M T K V Run b k a Low Size End(proj1(Yfk _ _)(proj2(proj1 Group r InQ))b k Own)Cell). }
assert(Fit:w2n bs+80<dimword 64)by(pose proof(w2n_lt tx);lia).
split.
- refine(YiPK s t bs tx hp old fresh warm Bl Tx(fun item J=>proj1(proj1 Group item(in_or_app _ _ _(or_introl J))))ND Fit _).
intros b k a[(-> & ->)|[(-> & ->)|(item&J&Ne&_&Seg)]]Cell.
+apply(Keep bs 80);[left;left;left;auto|exact Cell].
+apply(Keep tx 72);[left;right;auto|exact Cell].
+change(Yx item<>theWord(Yj s bs 72))in Ne;rewrite Slot in Ne.
assert(A:List.In item((old++fresh)++warm))by(apply in_or_app;now left).
destruct(proj1(proj1 Group item A))as(Base&_&Str&Live).
destruct(Ycw s hp _ _ _ _ Live Base Str b k Seg)as(Low&Size&End).
apply(Ykr s t hp r key value ret(proj1 Tr)Ptr Lim M T K V Run b k a Low Size End);[|exact Cell].
exact(proj1(Yfk _ _)(proj2 Group r item InQ A(not_eq_sym Ne))b k Seg).
- assert(Field:Yj t bs 72=Word(Yx r)).
{ rewrite<-Slot;unfold Yj;apply(Keep bs 80);[left;left;left;auto|].
unfold YB;rewrite Yq by lia;lia. }
assert(Shape:YaP t hp r \/exists nodes order stop,Yo t stop/\aligned 3 stop/\YaP t stop(relocated_row r hp nodes order)).
{ destruct Rel as[Public|Resident].
- exact(YdGH s t hp r key(Word value)ret Tr Ptr Al Lim Public M T K V Run).
- exact(YeKl s t hp r key value ret Tr Ptr Al Lim Resident M T K V Run). }
destruct Shape
as[Same|(ns&ord&stop&_&_&Grown)].
+exact(YiPD s t bs tx hp hp r r(proj1 Tr)Slot(proj1 Same)Field ltac:(lia)eq_refl(or_introl eq_refl)).
+exact(YiPD s t bs tx hp stop r(relocated_row r hp ns ord) (proj1 Tr)Slot(proj1 Grown)Field ltac:(lia)eq_refl(or_intror(N.le_refl _))).
Qed.
End QcV6.
Module QcV7.
Import QnS QWp Qa3 QaH.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qeb QaB Qcy QT QU QO4 QU2 QgT QQ Qn5 QML Qab Qgl QiQ QJ Qac QaI QN QaQ QXJ Qad.
Open Scope N_scope.
Import QcV6 QcV5 Qdo Qs4 QnK QZ Qcp QuY Qain Qas Qaq QY QaA QaW Qae.
Import SourceSemantics Parameters.
Local Opaque evaluate Yh guestAst.
Lemma YiTv {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key ret:Yao s bs pl rows n bo arr tx log builder msg fence first ->
(YeW s bs key \/Ye6 s bs 72 20 key) ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Qdo.account_snapshot s t bs tx.
Proof.
intros Tables Phase M K Run.
assert(Ready:exists hp item,Yo s hp/\Yan s bs 72(Yx item) /\
YaP s hp item/\ (YJX(Yx item)(array_order(table_arrays_at item))
(YcX(table_arrays_at item))key hp(Yau item) \/YIZ hp item key)).
{ destruct Phase as[Phase|(hp&item&P&S&R&Size&Rel)].
2:{ exists hp,item;exact(conj P(conj S(conj R(or_intror Rel)))). }
destruct Phase as[((hp&item&P&S&R&Size) &Above&Fit)|(hp&item&P&S&R&Size&Rel)].
- exists hp,item;split;[exact P|split;[exact S|split;[exact R|left;right;rewrite Size;auto]]].
- exists hp,item;exact(conj P(conj S(conj R(or_introl(or_introl Rel))))). }
destruct Ready as(hp&item&Ptr&Slot&Row&Rel).
pose proof Tables as(h&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Rest).
unfold Yo in H;rewrite Ptr in H;injection H as<-.
destruct(YoV s t bs(Yx item)ret(proj1 M)BG Slot Run)as(en&fin&rv&key' &Entry&Exit&Input&T&Key&V&Body).
unfold Ya in Input,K;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(Field:Yj en bs 72=Word(Yx item))by(change(Yj(Yl en)bs 72=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
refine(YdX s fin t bs tx Exit _).
refine(Ych s en fin bs tx(YdX s s en bs tx Entry(Yjd s bs tx))_).
exact(YiTu en fin bs pl rows n bo arr tx log builder msg fence first hp item key(n2w 1)rv(Ycm s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)Pe Field(Yib s en hp item Entry Row)Rel Me T Key V Body).
Qed.
Theorem YiTw {F} root(start s t:state 64 F)key ret bs pl rows n bo arr tx log builder msg fence first:let R:=fun u=>Yao u bs pl rows n bo arr tx log builder msg fence first in
mapped start ->reached root start block_lookup_tail s ->R s ->YeW s bs key ->Ya s(strlit "addr")key ->
(forall x y v,reached root start after_block_read x ->R x ->evaluate(after_block_read,x)=(Some(panSem.Return v),y) ->Qdo.account_snapshot x y bs tx) ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Qdo.account_snapshot s t bs tx.
Proof.
intros R Map Visit Tables Phase Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(Ypq _ _ s t key ret Visit(proj1 Ms)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&Key&Write&Next&_&AtWitness&Read&Exit)].
- exact(YdX s s t bs tx Frame(Yjd s bs tx)).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Ms).
pose proof(Ycm s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
assert(Tz:R marked).
{ destruct(ProofBatch0080.Qs4.Yf5l s mark bs key Entry Phase)as[(Linked&Lo&Hi)|Heap].
- exact(proj1(Y7B mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write)).
- exact(YdcR mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write). }
pose proof(Ycm marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)as Tb.
refine(YdX s done_ t bs tx Exit _).
refine(Ych s before done_ bs tx _(Witness before done_ ret AtWitness Tb Read)).
refine(YdX s marked before bs tx Next _).
refine(Ych s mark marked bs tx(YdX s s mark bs tx Entry(Yjd s bs tx))_).
exact(YiTv mark marked bs pl rows n bo arr tx log builder msg fence first key value
Tm(or_introl(ProofBatch0080.Qs4.Yf5l s mark bs key Entry Phase))Mm Key Write).
Qed.
Local Definition optional_tail:=YmT(Yi guestFn_get_account_optional).
Theorem YiTx {F} root(start s t:state 64 F)key ret bs pl rows n bo arr tx log builder msg fence first:let R:=fun u=>Yao u bs pl rows n bo arr tx log builder msg fence first in
mapped start ->reached root start(Yi guestFn_get_account_optional)s ->R s ->account_key_phase true s tx key ->YeW s bs key ->Ya s(strlit "addr")key ->
(forall x y v,reached root start after_block_read x ->R x ->evaluate(after_block_read,x)=(Some(panSem.Return v),y) ->Qdo.account_snapshot x y bs tx) ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->Qdo.account_snapshot s t bs tx.
Proof.
intros R Map Visit Tables Phase Block Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaD(YdZ 8 "addr")optional_tail s t ret eq_refl Run)as(u&Mark&Tail).
destruct(account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first key
Tables Phase Ms Addr Mark)as(Ru&PhaseU).
pose proof(ProofBatch0080.Qs4.Yf5m s u bs pl rows n bo arr tx log builder msg fence first key
Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start optional_tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YDM s u key Addr Mark)as Au.
pose proof(YiTt s u bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" key Tables(or_introl eq_refl)Ms Addr Mark)as Su.
destruct(Yya _ _ u t key ret AtTail(proj1 Mu)Au Tail)as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(YdX s u t bs tx Same Su).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Mu).
pose proof(Ycm u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
destruct(account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(Rmark&_).
pose proof(ProofBatch0080.Qs4.Yf5m mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(ProofBatch0080.Qs4.Yf5l u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
refine(YdX s last t bs tx Exit _).
refine(Ych s marked last bs tx _(YiTw root start marked last key value bs pl rows n bo arr tx log builder msg fence first Map AtBlock Rmark BlockZ(YDM mark marked key AddrM MarkM)Witness Read)).
refine(Ych s mark marked bs tx(YdX s u mark bs tx Entry Su)_).
exact(YiTt mark marked bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" key Rm(or_introl eq_refl)Mm AddrM MarkM).
Qed.
End QcV7.
Module QVL.
Import Qbbb QnS QcV5 QaQ QHV Qee QgB Qae QcV7 QQZ Qdo QaA QZ Qgl Qcy.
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
Import Qjh QbVA QbTi QbMg QT QU Qan Qr8 Qaj QaD QOL QQ QbS Qs4 Qn5 Q5I Qab Qai QJ Qaa Qbh QaI QNe QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem Y7x input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->Yao s bs pl rows n bo arr tx log builder msg fence first ->forall key,(account_key_phase true s tx key/\YeW s bs key \/Ye6 s tx 8 20 key/\Ye6 s bs 72 20 key) ->Ya s(strlit "addr")key ->Qdo.account_snapshot s t bs tx.
Proof.
intros D start Visit U P Run Time Sponge RM key Key Ka.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(R:=fun u:state 64 HostMemory.HostMemory=>Yao u bs pl rows n bo arr tx log builder msg fence first).
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
assert(All:R t/\Qdo.account_snapshot s t bs tx).
2:{ exact(proj2 All). }
refine(YMa input ctxt initial k(Yi guestFn_get_account)s s t ret(fun u=>R u/\Qdo.account_snapshot s u bs tx)D Visit(reached_root _ _)(conj RM(Yjd s bs tx))_ _ _ _ Run).
- intros u v E(A&B);exact(conj(Ycm u v _ _ _ _ _ _ _ _ _ _ _ _ E A)
(YdX s u v bs tx E B)).
- intros u((hp&_&_&_&H&Al&Hi&B&T&Fm&Mf&End&_) &_).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next(A&Snap)Fr.
split;[exact(YIn u v bs pl rows n bo arr tx log builder msg fence first hp next A Fr)|].
destruct Fr as[H _ _ _ _ _ Dom Byte Keep].
refine(Ych s u v bs tx Snap(YiTe u v bs pl rows n bo arr tx log builder msg fence first owns A(fun _ _ W=>W)Dom Byte _)).
intros top addr Ptr _ End _ _;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-;exact(Keep addr End).
- intros en last v At Fr Ad(A&Snap)Opt.
assert(Witness:forall x y rv,reached(Yi guestFn_get_account)s after_block_read x ->R x ->evaluate(after_block_read,x)=(Some(panSem.Return rv),y) ->R y/\Qdo.account_snapshot x y bs tx).
{ intros x y rv AtW Rm Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxk input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(YVD input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)|].
refine(YiTe x y bs pl rows n bo arr tx log builder msg fence first owns Rm(fun _ _ W=>W)Dom Be _).
intros top addr Ptr Low End _ _;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-;exact(Keep addr Low End). }
destruct Key as[(Kp&Kb)|Resident].
2:{ refine(Y8w bs pl rows n bo arr tx log builder msg fence first _ s Ms(fun z=>Qdo.account_snapshot s z bs tx)_ _ _ _ en last key v At A(YnK s en tx 8 20 key Fr(proj1 Resident))
(YnK s en bs 72 20 key Fr(proj2 Resident)) (Ad key Ka)Opt Snap).
- intros x y _ E Old;exact(YdX s x y bs tx E Old).
- intros x y addr Rx _ Mx _ Bind Write Old.
exact(Ych s x y bs tx Old(YiTt x y bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" addr Rx(or_introl eq_refl)Mx Bind Write)).
- intros x y addr rv Rx _ Mx B Bind Write Old.
exact(Ych s x y bs tx Old(YiTv x y bs pl rows n bo arr tx log builder msg fence first addr rv Rx(or_intror B)Mx Bind Write)).
- intros x y rv W Q E Old;destruct(Witness x y rv W Q E)as(Ry&Sxy).
exact(conj Ry(Ych s x y bs tx Old Sxy)). }
pose proof(account_key_phase_frame true s en tx key Fr Kp)as Phase.
pose proof(Yio s en bs key Fr Kb)as Block.
split.
+exact(Yf5o _ s en last key v bs pl rows n bo arr tx log builder msg fence first Ms At A Phase Block(Ad key Ka)
(fun x y rv W Q E=>proj1(Witness x y rv W Q E))Opt).
+exact(Ych s en last bs tx Snap(YiTx _ s en last key v bs pl rows n bo arr tx log builder msg fence first Ms At A Phase Block(Ad key Ka)
(fun x y rv W Q E=>proj2(Witness x y rv W Q E))Opt)).
Qed.
Theorem YiTy input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->YdR s bs pl rows n bo arr tx log builder msg fence first ->forall key,Ycv bs tx msg fence first s key ->Ya s(strlit "addr")key ->Qdo.account_snapshot s t bs tx.
Proof.
intros D start Visit U P Run Time Sponge Ix key Key Ka.
refine(Y7x input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge(proj1 Ix)key _ Ka).
destruct(Ywn bs tx msg fence first s key Key(proj2(proj2 Ix)))as[Sep|Resident];[left|now right].
assert(Mode:Yd6 s bs tx key).
{ destruct Sep as[Lo|Hi];[exact(YoS s bs pl rows n bo arr tx log builder msg fence first key Ix Lo)|now left]. }
exact(Yf5 s bs tx key(proj2(proj2 Ix))Mode).
Qed.
End QVL.
Module QcV8.
Import QVL QuE Qdo QcV7.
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
Import ListNotations.
Import QaA Qbbv Qbc0 Qbby Qbc1 Qbc2 Qbmw Qxl Qb6 Qbc6 Qfo QbcA Qbc5 QEP Qb9N Qar QT QU QRL Qan QaJ QaF Qaj QaD QgB Quu QQ QbS Qab Qai QJ Qb8 Qgl Qac Qny QhD QqA QnS Qaa QN QnQ QG Qae QdD Qcz.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(Yi guestFn_ws_storage_root_of).
Theorem YiTz sel ws kb main sys input ctxt s0 k(s t:S)sp key ret lower bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in(forall p u,reached main sys p u ->FLOOKUP(globals u)YaH=FLOOKUP(globals(YcC start))YaH) ->reached QG.entry_call start main sys ->reached main sys deploy_checks s ->Yba start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Ya s(strlit "addr")key ->Ye6 s bs 72 20 key ->YdR s bs pl rows n bo arr tx log builder msg fence first ->Ydu cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->Ydu cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel/\account_snapshot s t bs tx.
Proof.
intros D start builder Origin Sys Visit Work Before After U P Run Low Sp Floor Sponge Key Bk Ix Seed.
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ygbe _ _ _ _ _ _(reached_root _ _) (proj1 Ms)Key Run)as[Eq|(x&y&a&b&r&q&Rx&Ex&Kx&Mark&Ra&Ea&Read&Et)].
{ split;[|exact(YdX s s t bs tx Eq(Yjd s bs tx))]. exact(pinned_frame cacheTag s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Seed). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(Ycm s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(Yf62 x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)as(G&hp&H&Fit).
pose proof(YnK s x bs 72 20 key Ex Bk)as Bx.
pose proof(YgbE x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark(Yfp s x _ _ _ _ _ _ _ _ _ _ _ _ Ex Ix))as Iy.
pose proof(Yn _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct Work as(Front&_&_&nib&Nib&Below).
pose proof(eq_trans(Origin _ a(Yn _ _ _ _ _ _ Visit Ra))Nib)as Now.
pose proof R as(h&old&fresh&warm&Ptr&Al&Lim&Room&Tx&Fm&Mf&End&BG&_).
assert(Ka:forall name,List.In name Yw1 ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[rewrite(f_equal globals Ex:globals x=globals s);exact Sp|unfold Yw1;cbn[List.map List.In];tauto]. }
assert(Ha:Yo a hp)by(change(Yo(Yl a)hp);rewrite Ea;exact H).
pose proof(Ya6 _ _ _ _ _ _ _ _ Ra Run Read)as Time.
destruct(proj1 Iy)as(h2&os&fs&warm2&HH&Align&Hi&BT&TF&FM&MF&Fh&_).
unfold Yo in H,HH;rewrite H in HH;injection HH as<-.
destruct(pinned_frame cacheTag s x bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After Ex Seed)as(RT&item&address&items& (Placed&Prefix) &Gaps&Loc&High&Rows&Sep).
destruct(Yla x ws bs item(proj1 Prefix)Placed)as(LowWs&Top).
assert(Mid:Ydu cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ split.
- set(O:=YS bs pl rows n bo arr tx log builder fence first).
set(Both:=fun b len=>O b len \/sel b len).
pose proof(Yij x bs tx msg fence first O sel R RT)as Joined.
destruct(YgbA x y key r bs pl rows n bo arr tx log builder msg fence first
Mx R Bx Kx Mark Both Joined ltac:(left;left;left;left;split;reflexivity)ltac:(left;left;right;split;reflexivity)ltac:(left;right;split;reflexivity))as(Y&_).
exact(Yej y bs tx msg fence first sel Both Y(fun _ _ I=>or_intror I)).
- exists item,address,items;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Sep))))).
+apply(Yhe x y ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros cell A;apply(Yh09 ws x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark LowWs Top cell);lia.
+exact(YgbD x y key r bs pl rows n bo arr tx log builder msg fence first ws item kb Mx R Bx Kx Mark Prefix).
+exact(YgbH x y key r bs pl rows n bo arr tx log builder msg fence first first(n2w 0)address(Yss tx cacheTag)items Mx R Bx Kx Mark Before After Rows). }
destruct(YgbV input ctxt s0 k a b lower ws hp nib sp sp q D Root U P ltac:(lia)Ha Align ltac:(lia)Front Now Below Read Floor(N.le_refl _)Spa)as(stop&Out).
destruct Out as[H0 H1 Al0 Span Keys Dom Byte Keep _].
split.
2:{ pose proof(Ych s x y bs tx(YdX s s x bs tx Ex(Yjd s bs tx))
(YiTv x y bs pl rows n bo arr tx log builder msg fence first key r R(or_intror Bx)Mx Kx Mark))as Sy.
exact(YdX s b t bs tx Et(Ych s a b bs tx(YdX s y a bs tx Ea Sy)
(YiTf cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel a b hp(pinned_frame cacheTag y a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Ea Mid)H0 Dom Byte Keep))). }
apply(pinned_frame cacheTag b t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Et).
refine(YKH cacheTag a b hp stop bs pl rows n bo arr tx log buf msg fence first ws kb sel H0 H1 Al0 Span Dom Byte _ Before After Keep(pinned_frame cacheTag y a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Ea Mid)).
intros name N;apply Keys;unfold YgbM;cbn[List.map List.In]in N|-*;tauto.
Qed.
End TrackCache.
End QcV8.
Module QDe.
Import Qdo QuE.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiX Qei Qbe QxN Qar QyR Qe0 QT Qom Qa2 QU Q9f Qap QaL QaG QbU Q0E QaD QUH QEe Qbn QpQ QbNL QjX QrR Qyw QQ QqJ Qhy Qab Q4s Qao Qbu Qah Q8i QcRJ QcRL QcOQ QhD QvA QqA Qkx QhC QN SiteTracker QEL Qae Qam Qay Qad.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Lemma YiU0:forallb(fun k=>forallb(preserves_key k 7)Y28)YqC=true.
Proof. vm_compute;reflexivity. Qed.
Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Let builder:=BuilderKeyBuffer buf.
Local Abbreviation Live:=(Ysp a e o ev rec bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Bundle:=(fun x=>Ydu cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Definition Yrk(x:S):=Live x/\Bundle x/\account_snapshot a x bs tx.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Lemma YiU1(x z:S):YH ev ->w2n rec+104<=w2n ev ->globals z=globals x ->memaddrs z=memaddrs x ->be z=be x ->
(forall q,(forall i,List.In i(184::YjD) ->q<>(ev+n2w i)%w) ->memory z q=memory x q) ->Yrk x ->qbb o ev rec z ->Yrk z.
Proof.
intros Fr Gap G D B Keep(L&Ix&Snap)Iz.
split;[exact(YiKU a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z Fr Gap G D B Keep L Iz)|].
split.
2:{ refine(Ych a x z bs tx Snap(Y1Z cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x z Ix D B _)).
intros q H;apply Keep;intros i I;apply Yqj;[exact Fr|cbn[YjD List.In]in I;intuition lia|lia]. }
refine(Yyv cacheTag x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(conj G(conj D(conj B _)))Ix).
intros q H;apply Keep;intros i I;apply Yqj;[exact Fr|cbn[YjD List.In]in I;intuition lia|lia].
Qed.
Lemma YiU2(x z:S):YH ev ->w2n rec+104<=w2n ev ->Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Yrk x ->Yrk z.
Proof.
intros Fr Gap E D B L.
exact(YiU1 x z Fr Gap(f_equal snd E:globals z=globals x)D B(fun q _=>f_equal(fun m=>m q)(f_equal fst E:memory z=memory x))L(Ypi o x z ev rec E(proj1(proj1 L)))).
Qed.
Lemma YiU3(x z:S)dst val r:YH ev ->w2n rec+104<=w2n ev ->Yvv[64;72;184]dst val=true ->Yrk x ->evaluate(panLang.Store dst val,x)=(r,z) ->YaX r ->Yrk z.
Proof.
intros Fe Gap Sp L Body Fl.
pose proof(proj1(proj1 L))as Ix.
pose proof(YfzV x z o ev rec _ _ _ Sp Fe Gap Ix Body Fl)as Iz.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[w|]eqn:V;try(injection E as<- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Fl;contradiction).
injection E as<- _.
destruct(YAq _ _ _ x ev ptr w Sp(proj1(proj1(proj1(proj1 Ix))))A V)as(i&wv&In& -> & ->).
refine(YiU1 x z Fe Gap(proj2(Ybl _ _ _ _ Body))D B _ L Iz).
intros q Free;apply(proj2(proj2(YbK _ _ _ _ _ _ A V Body)));apply Free.
cbn[List.In YjD]in In|-*;tauto.
Qed.
Lemma YiU4(x z:S)r:mapped x ->YH ev ->w2n rec+104<=w2n ev ->Yrk x ->evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->YaX r ->Yrk z.
Proof.
intros Mx Fe Gap L Run Flow.
pose proof(YfzU x z o ev rec r Mx Fe Gap(proj1(proj1 L))Run Flow)as Iz.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(proj1(proj1(proj1(proj1 L))))as Sx.
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(Safe:@YDO HostMemory.HostMemory(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
{ assert(Ck:evm_error_free(evm_safe_callee 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])=true)by(vm_compute;reflexivity).
exact(YAt _(Ynd 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])Ck). }
assert(NR:Qay.normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];cbn;auto;try contradiction Flow.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Safe x z ex(proj1 Mx)Run). }
destruct(YbE _ _ x z r Run NR)as(vs&p&ls&sh&out&u&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yi guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y65 entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G&Keep)end.
lazymatch type of Iz with qbb _ _ _ ?y=>refine(YiU1 x y Fe Gap G D B _ L Iz)end.
intros q Free;apply Keep;intros i I;apply Free;cbn[YjD List.In]in I|-*;tauto.
Qed.
Lemma YiU5 root(h:S)site f args:mapped h ->YH ev ->w2n rec+104<=w2n ev ->
(f=strlit "charge_state_gas" \/f=strlit "credit_state_gas_refund") ->YN site f args ->YcF root h Yrk site f args.
Proof.
intros M Fr Gap Kind Here x p ls rt r z At L Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1 L))as Ix.
pose proof Enter as(vs&_&Found&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Free:forall q,(forall i,List.In i(184::YjD) ->q<>(ev+n2w i)%w) ->forall i,List.In i[64;72;192] ->q<>(ev+n2w i)%w).
{ intros q H i I;apply H;cbn[YjD List.In]in I|-*;tauto. }
destruct Kind as[->| ->].
- pose proof(YfzT root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)charge_lookup Found)as ->.
set(c:=set_locals ls(dec_clock x))in*.
refine(YiU1 x z Fr Gap(YfZe c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(YGH c z ev _ YbNz r(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))
(proj2(proj2 state_charge_writes_checked))charge_cw Run q(Free q H)).
- pose proof(YfzF root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)YfZd Found)as ->.
set(c:=set_locals ls(dec_clock x))in*.
refine(YiU1 x z Fr Gap(YfZf c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(YGH c z ev _[strlit "min"]r(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))
(proj2(proj2 credit_writes_checked))credit_cw Run q(Free q H)).
Qed.
Lemma YiU6 root(h:S)site f args:mapped h ->YH ev ->w2n rec+104<=w2n ev ->YcH f=true ->YN site f args ->YcF root h Yrk site f args.
Proof.
intros M Fr Gap Check Here x p ls rt r z At(L&BundleX&Snap)Enter Run Flow.
split;[exact(YiKZ a e o ev rec bs pl rows n bo arr tx log builder msg fence first root h site f args M Fr Gap Check Here x p ls rt r z At L Enter Run Flow)|].
pose proof(proj1(proj1(proj1 L)))as Sx.
destruct(YDF root h x ev rec M Fr site f args Check Here x p ls rt r z At(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Run Flow)as(_&Keys&Low).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof BundleX as((hp&_&_&_&Ptr&Al&Max&_) &_).
assert(Pt:Yo z hp).
{ unfold Yo;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact Ptr. }
split.
2:{ refine(Ych a x z bs tx Snap(YiTf cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x z hp BundleX Ptr D B _)).
intros q _ End;apply Low;change(w2n Yz)with scratchStart in Max;lia. }
refine(YKH cacheTag x z hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X Ptr Pt Al(conj(N.le_refl _)Max)D B _ Before After _ BundleX).
- intros key I.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs&_&Found&_);rewrite(proj1 Mx)in Found.
exact(Ybx key 7 f((proj1(forallb_forall _ _))((proj1(forallb_forall _ _))YiU0 key I)f(YBf f Check))vs p ls rt Found(set_locals ls(dec_clock x))z r(proj1 Mx)Run).
- intros q _ End;apply Low;change(w2n Yz)with scratchStart in Max;lia.
Qed.
Lemma YiU7(s t:S)stmt r writers:Yj9 YKv(YFs writers)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yrk s ->
(forall site f args,writers f=true ->YN site f args ->Yhn stmt s Yrk site f args) ->evaluate(stmt,s)=(r,t) ->YaX r ->Yrk t.
Proof.
intros Check M Fe Gap Init Writers Run Flow.
pose proof(fun x z=>YiU2 x z Fe Gap)as T.
refine(YEt stmt s Yrk(fun p=>YKv p||arithmetic_read_only(arithmetic_reader 5)p)
(YEP(YFs writers))M(fun x z _=>T x z)_ _ Check r t Init Run Flow).
- intros q Kind x r0 z Route Full Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(T x z(Ydq _(YbV 5)q Read x z r0(proj1 Mx)Body)D B Full). }
unfold YKv in Sp;apply Bool.orb_true_iff in Sp as[Rc|Sp].
+apply YfZV in Rc;subst q.
exact(YiU4 x z r0 Mx Fe Gap Full Body Fl).
+destruct q;try discriminate Sp.
exact(YiU3 x z _ _ r0 Fe Gap Sp Full Body Fl).
- intros site f args Reg Here.
apply orb_true_iff in Reg as[Ar|Reg].
{ apply Ytu;exact(reader_invocation stmt s Yrk f Ar T M site args Here). }
unfold YFs in Reg;rewrite !orb_true_iff in Reg.
destruct Reg as[[[[Stack|Lt]|Cg]|Credit]|Wr].
+apply Ytu.
exact(YiU6 stmt s site f args M Fe Gap Stack Here).
+apply bool_decide_spec in Lt;subst f.
assert(Ar:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply Ytu;exact(reader_invocation stmt s Yrk _ Ar T M site args Here).
+apply bool_decide_spec in Cg;apply Ytu.
exact(YiU5 stmt s site f args M Fe Gap(or_introl Cg)Here).
+apply bool_decide_spec in Credit;apply Ytu.
exact(YiU5 stmt s site f args M Fe Gap(or_intror Credit)Here).
+exact(Writers site f args Wr Here).
Qed.
End LocalWrite.
End TrackCache.
End QDe.
Module QcV9.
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
Import QaA Qbbb Qcy QT QU Qan Qaj QOL QQ QbS Qs4 Qn5 Qab Qai QJ QQZ QcV7 QcV5 Qdo QnS Qaa QaI QNe QN QG QaQ Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem YiU8 input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account_optional)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->Yao s bs pl rows n bo arr tx log builder msg fence first ->forall key,(account_key_phase true s tx key/\ YeW s bs key \/Ye6 s tx 8 20 key/\Ye6 s bs 72 20 key) ->Ya s(strlit "addr")key ->Yao t bs pl rows n bo arr tx log builder msg fence first/\
Qdo.account_snapshot s t bs tx.
Proof.
intros D start Visit U P Run Time Sponge RM key Mode Ka.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(R:=fun u:state 64 HostMemory.HostMemory=>Yao u bs pl rows n bo arr tx log builder msg fence first).
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
assert(Witness:forall x y rv,reached(Yi guestFn_get_account_optional)s after_block_read x ->R x ->evaluate(after_block_read,x)=(Some(panSem.Return rv),y) ->R y/\Qdo.account_snapshot x y bs tx).
{ intros x y rv AtW Rm Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxk input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(YVD input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)|].
refine(YiTe x y bs pl rows n bo arr tx log builder msg fence first owns Rm(fun _ _ W=>W)Dom Be _).
intros top addr Ptr Low End _ _;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-;exact(Keep addr Low End). }
destruct Mode as[(Phase&Block)|(Tx&Bl)].
- split.
+exact(Yf5o _ s s t key ret bs pl rows n bo arr tx log builder msg fence first Ms(reached_root _ _)RM Phase Block Ka(fun x y rv W Q E=>proj1(Witness x y rv W Q E))Run).
+exact(YiTx _ s s t key ret bs pl rows n bo arr tx log builder msg fence first Ms(reached_root _ _)RM Phase Block Ka(fun x y rv W Q E=>proj2(Witness x y rv W Q E))Run).
- refine(Y8w bs pl rows n bo arr tx log builder msg fence first _ s Ms(fun z=>Qdo.account_snapshot s z bs tx)_ _ _ _ s t key ret(reached_root _ _)RM
Tx Bl Ka Run(Yjd s bs tx)).
+intros x y _ E Old;exact(YdX s x y bs tx E Old).
+intros x y addr Rx _ Mx _ Bind Write Old.
exact(Ych s x y bs tx Old(YiTt x y bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" addr Rx(or_introl eq_refl)Mx Bind Write)).
+intros x y addr rv Rx _ Mx B Bind Write Old.
exact(Ych s x y bs tx Old(YiTv x y bs pl rows n bo arr tx log builder msg fence first addr rv Rx(or_intror B)Mx Bind Write)).
+intros x y rv W Q E Old;destruct(Witness x y rv W Q E)as(Ry&Sxy).
exact(conj Ry(Ych s x y bs tx Old Sxy)).
Qed.
End QcV9.
Module QcVA.
Import Qdo QcV4 QVL QaQ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh QbI QbW4 QZc QHV Qbfb Qee Qar QT Qkd Q9f QcMc Qnm Qan QaJ QbD Qap Qbp QaF Qaj QaD QgB Qbn Qsi QQ Qa6 Qs4 Qn5 Qab QBm Qai Qao QJ Qb8 QcOR QDe Q8i QWO QcPT Qny QhC QnS Qaa QN SiteTracker QG Qam.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Lemma YiU9 sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YbF h ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YF h ev ->Ybh h ->YdR h bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yak bs tx ->YN site(strlit "get_account")args ->Yhn(before_mark gc_m1 YbF)h(Yrk cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "get_account")args.
Proof.
intros Decl start builder Work Before After U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route(L&Seed&Snap)Enter Body Fl.
split;[exact(YiKG input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first site args
Decl U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route L Enter Body Fl)|].
destruct L as(_&_&_&Index&_).
pose proof(Yac _ _ _ _ Route)as At.
destruct(Yi8R h x site args(proj1 M)At Here)as(Path& ->).
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(YgkQ h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi8S h x ev Fr Clear)as Outer.
destruct(YBT h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
pose proof(Ylu bs tx msg fence first h x addr Pass Key0)as Key.
pose proof Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yd2 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr&_).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
destruct(Ysb a u h x z gc_m1 YbF site _ sender_args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs0&_&Found&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YoO(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(YhT(strlit "get_account")Dn _ _ _ _ Lookup(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Site Rp)as Into.
pose proof(Yis x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
pose proof(Ylu bs tx msg fence first h c addr(YuG h x c _ _ _ _ _ eq_refl Pass)Key0)as Kc.
destruct(pinned_frame cacheTag x c bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After eq_refl Seed)as(RT&item&address&items&Place&Gap0&Loc&Above&Rows&Sep).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 Decl)|exact(YR guestAst _ s0 Decl)]).
assert(Mode:account_key_phase true c tx addr/\ YeW c bs addr \/Ye6 c tx 8 20 addr/\Ye6 c bs 72 20 addr).
{ destruct(Ywn bs tx msg fence first c addr Kc(proj2(proj2 Ic)))as[SepKey|New];[left|now right].
apply(Yf5 c bs tx addr(proj2(proj2 Ic))).
destruct SepKey as[KeyLow|UpperKey];[exact(YoS c bs pl rows n bo arr tx log builder msg fence first addr Ic KeyLow)|now left]. }
destruct(YiTo input ctxt s0 k lower a c z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yss tx cacheTag)items addr rv ws item kb
Decl M0 Site Rp U P(conj Place Rows)Before After Floor Work Mode Addr Body Lz)as(Post&Next).
split.
2:{ exact(Ych a x z bs tx Snap(Ych x c z bs tx(YdX x x c bs tx eq_refl(Yjd x bs tx))
(Y7x input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first
Decl Into U P Body Lz Floor(proj1 Ic)addr Mode Addr))). }
split.
+exact(proj1(YiFs sel input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first
Decl Into U P Body Lz Floor addr(Ywn bs tx msg fence first c addr Kc(proj2(proj2 Ic)))Addr Ic sel RT)).
+exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))).
Qed.
Lemma YiUA sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YbF h ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YcB bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yak bs tx ->Yrk cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h ->evaluate(before_mark gc_m1 YbF,h)=(r,t) ->YaX r ->Yrk cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel t.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
refine(YiU7 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After h t _ r YZc(proj1 YiD6)M Fr Gap L _ Run Flow).
intros site f args Name Here;unfold YZc in Name;apply bool_decide_spec in Name;subst f.
destruct(proj1 L)as(((St&_) &_) &_&_&Ix&_).
destruct(proj1 St)as(Ev&_&Emp&_).
exact(YiU9 sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first site args
D Work Before After U P Site R DRun Low M Fr Gap Ev Emp Ix Target Floor Order Here).
Qed.
End TrackCache.
End QcVA.
Module QcVB.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qee Qcf QsL QjF QyR Qkd Q9f Qan QaJ Qap Qbp QaD QaU QCF Qbn QaN QQ Qa6 Qab Qai Qao QJ Qb8 Qac Qah QcOR QDe QcVA QcOQ QhC QN QG QR9.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(buf msg fence first ws kb:word 64)(sel:word 64->N->Prop).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Local Abbreviation Live:=(Yrk cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel).
Lemma creation_registered_stage(en:S)p mark c yes b(s t:S)r arm:mapped en ->YH ev ->w2n rec+104<=w2n ev ->prefix_target mark[]p=Some(Seq(If c yes panLang.Skip)b) ->
(forall y v,evaluate(before_mark mark p,s)=(v,y) ->YaX v ->Live y) ->Yj9 YKv(YFs arm)yes=true ->
(forall u,reached YbF en yes u ->forall site f args,arm f=true ->YN site f args ->Yhn yes u Live site f args) ->reached YbF en p s ->evaluate(p,s)=(r,t) ->Yaf r ->Live t \/exists m last,reached YbF en b m/\Live m/\evaluate(b,m)=(r,last) /\Yl t=Yl last.
Proof.
intros M Fr Gap Cut Prefix L ArmSites Root Run Flow.
assert(Cases:evaluate(before_mark mark p,s)=(r,t) \/exists u last,caller_path mark(Seq(If c yes panLang.Skip)b)u p s/\
reached YbF en(Seq(If c yes panLang.Skip)b)u/\evaluate(Seq(If c yes panLang.Skip)b,u)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(YgK _ _ _ _ Cut _ _ _ _ _ Root Run)as(u&last&Path&Site&_&Bind).
right;exists u,last;auto.
- exact(YDJ _ _ _ Cut _ _ _ _ _ _ Root Run). }
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Go:YaX r)by(destruct r;[exact Flow|exact Logic.I]).
destruct Cases as[Pre|(u&last&Path&Site&Bind)];[left;exact(Prefix t r Pre Go)|].
destruct(YjU _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfJ _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Prefix pre None Exec Logic.I)as Ipre.
assert(Iu:Live u).
{ pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(YQ _ _ _ _ Exec Ms)as Mp.
refine(YiU2 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After pre u Fr Gap(eq_sym Data)_ _ Ipre).
- rewrite(proj2 Mu),(proj2 Mp);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Site),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Exec)))),
(reached_byte_order _ _ _ _ Root);reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Arm:forall m v,evaluate(If c yes panLang.Skip,u)=(v,m) ->YaX v ->Live m).
{ intros m v E G;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:Guard;try(injection E as<- <-;cbn in G;contradiction).
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ Guard))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
- exact(YiU7 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After u m _ v arm L(path_mapped _ _ _ _ M Site)Fr Gap Iu(ArmSites u SiteB)E G).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<- <-;exact Iu. }
destruct(seq_split _ _ _ _ _ Bind)as[(m&Test&Rest)|(_&Test)].
- right;exists m,last;exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Test))
(conj(Arm m None Test Logic.I)(conj Rest Exit))).
- left;exact(YiU2 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After last t Fr Gap(f_equal(@Yy HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Arm last r Test Go)).
Qed.
End LocalWrite.
Lemma YiUB sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yba start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YbF h ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YcB bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yak bs tx ->Yrk cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h ->evaluate(YbF,h)=(r,t) ->Yaf r ->let P:=Yrk cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel in
P t \/exists m last,reached YbF h YgO m/\P m/\evaluate(YgO,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
destruct gc_cut1 as(C1&S1);rewrite S1 in C1.
refine(creation_registered_stage a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After h _ _ _ _ _ h t r(fun _=>false)M Fr Gap C1 _(proj1(proj2 YiD6))_(reached_root _ _)Run Flow).
- intros y v;exact(YiUA cacheTag sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first y v
D Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L).
- intros x _ site f args Bad;discriminate Bad.
Qed.
Lemma YiUC sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yba start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YbF h ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YcB bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yak bs tx ->Yrk cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h ->
(forall m,reached YbF h YgO m ->Yrk cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel m ->forall site f args,YND f=true ->YN site f args ->Yhn(before_mark gc_m2 YgO)m(Yrk cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site f args) ->
(forall x,reached YbF h gc_col x ->forall site args,YN site(strlit "increment_nonce")args ->Yhn gc_col x(Yrk cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "increment_nonce")args) ->evaluate(YbF,h)=(r,t) ->Yaf r ->let P:=Yrk cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel in
P t \/exists m last,reached YbF h YcT m/\P m/\evaluate(YcT,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L Reads Inc Run Flow.
destruct(YiUB sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first t r
D Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow)as[Done|(m&last&Visit&Im&Rest&Exit)];[now left|].
destruct gc_cut2 as(C2&S2);rewrite S2 in C2.
destruct YiD6 as(_&_&K&J).
assert(Prefix:forall y v,evaluate(before_mark gc_m2 YgO,m)=(v,y) ->YaX v ->Yrk cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel y).
{ intros y v;exact(YiU7 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After m y _ v YND
K(path_mapped _ _ _ _ M Visit)Fr Gap Im(Reads m Visit Im)). }
destruct(creation_registered_stage a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After h _ _ _ _ _ m last r
YPs M Fr Gap C2 Prefix J ltac:(intros x A site f args Name Here;unfold YPs in Name;apply bool_decide_spec in Name;subst f;exact(Inc x A site args Here))Visit Rest Flow)as[Done|(y&z&Hit&Iy&Body&Final)].
- left;exact(YiU2 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After last t Fr Gap(f_equal(@Yy HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)Done).
- right;exists y,z;exact(conj Hit(conj Iy(conj Body(eq_trans Exit Final)))).
Qed.
End TrackCache.
End QcVB.
Module QcVC.
Import Qdo QcV4 QVL QaQ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import QaA QbI QU7 Qhe Qxl Qb6 Qblo QbN9 QEP Qar QY QT QU Qkd QcLl QcLk QcLm Qlx Qap Qbp QaD QgB Quu Qsi QQ QgH QSw Qbl Qj0 Qao Qac Qbgg QDe QcRI QcRH Qny QhD QhC Qjq QN Qaq Qas SiteTracker QaQ Qae Qcp.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiUD sel ws kb(s t:S)ev bs pl rows n bo arr tx log buf msg fence first ca:let builder:=BuilderKeyBuffer buf in
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 168=Yj s msg 152 ->YjQ s msg 152 ->Ya s(strlit "contract_address")ca ->Ycb s bs tx msg fence first ca ->YdR s bs pl rows n bo arr tx log builder msg fence first ->evaluate(YtS,s)=(None,t) ->Ydu cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->Ydu cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel/\account_snapshot s t bs tx.
Proof.
intros builder Before After M Fr Ev Link Tr K Created I Run Seed.
pose proof(proj1(creation_warm_packet sel s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Created I Run))as Pass.
destruct(proj1 I)as(hp&old&fresh&warm&Ptr&Al&Lim&_).
destruct(Tr hp Ptr)as(r&Slot&Row).
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycg s ev 168 M Fr);[lia|reflexivity]).
destruct(Yi4y s t ev(Yx r)ca M K Ev(conj D(eq_trans Link Slot))Run)as(en&fin&rv&Entry&Exit&Names&Tab&Key&V&SetCall).
pose proof(Yfp s en _ _ _ _ _ _ _ _ _ _ _ _ Entry I)as(Rm&Cache&Idx).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en msg 152=Word(Yx r))by(rewrite(f_equal(fun x=>Yj x msg 152)Entry:Yj en msg 152=Yj s msg 152);exact Slot).
assert(H:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
pose proof(YhF s en hp r(f_equal memory Entry)(f_equal memaddrs Entry)(f_equal be Entry)Row)as Re.
pose proof(Yca s en bs tx msg fence first ca(Ya4 s en _ _ _ _ _ Entry)Created)as Ce.
pose proof(Yi4w en bs tx msg fence first ca hp r Ce SlotE H(proj1 Re))as Query.
pose proof(pinned_frame cacheTag s en bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After Entry Seed)as(_&item&address&inner& (Placed&Prefix) &Gaps&Loc&High&Rows&Sep).
split.
2:{ refine(YdX s fin t bs tx Exit(Ych s en fin bs tx(YdX s s en bs tx Entry(Yjd s bs tx))_)).
exact(YiTr en fin bs pl rows n bo arr tx log builder msg fence first true(Build_record_table 152 20 24 4) (Yx r)rv Rm(or_introl eq_refl)SlotE Me Tab(or_introl(ex_intro _ ca(ex_intro _(n2w 1)(conj Key(conj V SetCall)))))). }
apply(pinned_frame cacheTag fin t bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After Exit).
split.
- exact(Yhg t fin _ _ _ _ _ sel(eq_sym Exit)(proj1(Pass sel(proj1 Seed)))).
- exists item,address,inner;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Sep))))).
+destruct(Yla en ws bs item(proj1 Prefix)Placed)as(Low&Top).
destruct(Yi4x en fin bs tx msg fence first r hp ca(n2w 1)rv(YS bs pl rows n bo arr tx log builder fence first)ltac:(left;left;left;auto)ltac:(left;right;auto)ltac:(right;auto)Me Rm(or_introl SlotE)Re H Query Tab Key V SetCall)as(_&Keep&_).
apply(Yhe en fin ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros q Bound End;apply(Keep(n2w 88)(w2n bs+80-88)q ltac:(left;left;do 5 right;auto));unfold Qaq.YB;change(w2n(n2w 88:word 64))with 88;lia.
+exact(Ygne en fin ws item kb bs pl rows n bo arr tx log builder msg fence first
warm_fields(Build_record_table 152 20 24 4)r hp ca(n2w 1)rv
Prefix(or_introl eq_refl)SlotE Re H Al Lim Query Me Tab Key V SetCall).
+exact(YfyU en fin bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yss tx cacheTag)inner r hp ca(n2w 1)rv
Me After Rows(or_introl SlotE)Re H(or_intror Query)Tab Key V SetCall).
Qed.
Lemma YiUE sel ws kb(a e o s:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:let builder:=BuilderKeyBuffer buf in
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yj s ev 168=Yj s msg 152 ->YjQ s msg 152 ->Ya s(strlit "contract_address")ca ->Ycb s bs tx msg fence first ca ->YN site(strlit "warm_address")args ->Yhn(before_mark gc_m2 YgO)s(Yrk cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "warm_address")args.
Proof.
intros builder Before After M Fr Gap Link Tr K Created Here x p ls rt r z Route(L&Seed&Snap)Enter Body Fl.
split;[exact(YiKT a e o s ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
M Fr Gap Link Tr K Created Here x p ls rt r z Route L Enter Body Fl)|].
destruct L as(Ix&Quiet&Words&Idx&Pack).
assert(E:x=s/\args=QU7.YnY).
{ change(lreach(Seq YtS YV7)s site x)in Route.
destruct(YeD _ _ _ _ _ Route)as[[->_]|[L|(u&_&L)]];[contradiction Here| |].
- destruct(YeQJ _ _ _ _ _ _ L)as[[-> ->]|(dst&tag&key&h&body&ls' &rt' &exn&u&sh&Eq&_)];[|discriminate Eq].
split;[reflexivity|symmetry;exact(proj2 Here)].
- exfalso;exact(YgF _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)). }
destruct E as[-> ->].
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
destruct Enter as(vs&_&Look&_);rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
destruct(Yd2 _ _ _ _ _ _ _ _ Fn Look)as(addr&_&Addr& ->).
exact(Y2y(set_locals ls(dec_clock s))z ex(proj1 M)Body). }
destruct(YiKS s z p ls rt rv M Enter Body)as(t&Run&Exit).
pose proof(proj1(proj1 Ix))as Ex.
pose proof(proj1(proj1 Ex))as Ev.
destruct(YiUD sel ws kb s t ev bs pl rows n bo arr tx log buf msg fence first ca Before After M Fr Ev Link Tr K Created Idx Run Seed)as(Pin&Step).
exact(conj(pinned_frame cacheTag t z bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After(eq_sym Exit)Pin)
(YdX a t z bs tx(eq_sym Exit)(Ych a s t bs tx Snap Step))).
Qed.
End TrackCache.
End QcVC.
Module Qo6.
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
Import Qij Q0x QDc QOZ Qxl Q2F QbMY QDN Qar QT Qag QU QRo Qe5 Qf5 Qcc Qr8 QaJ QbD Qap QaF QaD QaU QQ Qbk Qab QaE Qce Qao QJ QaV Qac QoF Qil QN Qas QGf QbEw SiteTracker Qat Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh dispatcher guestAst.
Section Layout.
Context {F:Type}(s:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(ws:word 64)(item:table_instance)(L:list table_instance).
Definition Yz3(x:state 64 F):=Ybw x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L/\
Yop x ws item kb bs pl rows n bo arr tx log builder msg fence first.
Local Abbreviation Step:=Yz3.
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Lemma YiUF(x y:state 64 F):Yln x y ->Step x ->Step y.
Proof.
intros(G&D&B&W) (Rows&Place&Cache).
split.
- pose proof Rows as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
refine(YwG x y hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows _ _ Before After).
+constructor;[exact H|unfold Yo;rewrite G;exact H|exact A|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|exact D|exact B|].
intros a End;apply W;change(w2n hp<=scratchStart)in Max;lia.
+intros;now rewrite G.
- split.
2:refine(YxV ws item kb bs pl rows n bo arr tx log builder msg fence first x y _ _ D B W Cache);intros;now rewrite G.
refine(Yhe x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place _).
pose proof Cache as(_&_&_&hp&_&_&_& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
change(w2n hp<=scratchStart)in Max;intros;apply W;lia.
Qed.
Lemma YLP(x y:state 64 F):Yl y=Yl x ->Step x ->Step y.
Proof.
intros Eq;apply YiUF;apply(YfgK x x y Eq);repeat split;intros;reflexivity.
Qed.
End Layout.
End Qo6.
Module QcVD.
Import QcV9 Qdo QQZ QaA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbI Qbe QU7 Qhe Qb6 Qbbl Qar QT QU Qkd Q9f QcLn QcMe QcLl QcLm Qnm Qlx Qan QaJ Qap Qbp Qaj QaD QgB QaU Quu Qsi QQ QbS Qab Qai Qj0 Qao QJ Qb8 Qac QcRO QcRG QDe QcVB QcVC Qo6 QSr Qny QhC Qjq Qaa QN QkC SiteTracker QG.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Theorem created_alive_rows_placed input ctxt s0 k sys(en z o:S)ret lower kb bs pl rows n bo arr tx log buf address msg fence first lo target ws item items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
let C:=@Yz3 HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in
reached QG.entry_call start main sys ->reached main sys(Yi guestFn_is_account_alive)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yba start ws ->YdR en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->Ycb en bs tx msg fence first target ->C en ->evaluate(Yi guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z/\account_snapshot en z bs tx.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Layout Ix Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yi body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yi guestFn_get_account_optional)x)by(eapply reached_child;[exact Visit|cbn[Yi body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yi guestFn_get_account_optional)in Run end.
destruct(evaluate(Yi guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
assert(Child:reached(Yi guestFn_is_account_alive)en(Yi guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yi body guestFn_is_account_alive];econstructor;exact Enter]).
pose proof(Ya6 _ _ _ _ _ _ _ _ Child Whole B)as T.
pose proof(Yis en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(Ylf x bs tx msg fence first target(Yca en x _ _ _ _ _ _(Ya4 en x _ _ _ _ _ eq_refl)Mode)(proj2(proj2 I)))as(Kp&Kb).
destruct(YiU8 input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge(proj1 I)target(or_intror(conj Kp Kb))eq_refl)as(Ry&Sxy).
assert(Mid:C y).
{ destruct(YLP bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After en x eq_refl Live)as(Rows&Place&Cache).
split.
- exact(YgaZ input ctxt s0 k x y _ lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
D(Yn _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge Before After target Kp Kb eq_refl Rows).
- exact(YiTm input ctxt s0 k sys x y _ lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys At U P B ltac:(lia)Layout Sponge target(or_intror(conj Kp Kb))eq_refl Cache Place). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YQ _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydq _(YbV 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
split.
2:{ refine(Ych en x _ bs tx(YdX en en x bs tx eq_refl(Yjd en bs tx))_).
refine(Ych x y _ bs tx Sxy _).
lazymatch goal with|- account_snapshot y ?st bs tx=>refine(YdX y last st bs tx eq_refl _)end.
refine(Y1B y _ bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)Ry(fun _ _ W=>W)Dom Byte _).
intros q _ _ _ _;exact(f_equal(fun g=>fst g q)Data). }
apply(YiUF bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After y _);[|exact Mid].
refine(conj(f_equal snd Data)(conj Dom(conj Byte _))).
intros q _;exact(f_equal(fun g=>fst g q)Data).
Qed.
Lemma YiUG sel ws kb input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YgO s ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Y9E s ev bs tx msg fence first ca ->YN site(strlit "is_account_alive")args ->Yhn(before_mark gc_m2 YgO)s(Yrk cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "is_account_alive")args.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(L0&Bundle&Snap)Enter Body Fl.
split;[exact(YiKf input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
D U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route L0 Enter Body Fl)|].
destruct L0 as(Ix0&Quiet&Words&Ix&Pack).
pose proof(Yac _ _ _ _ Route)as At.
destruct(Ysb a u s x z gc_m2 YgO site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
change(lreach(Seq YtS YV7)s site x)in Route.
destruct(YeD _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(YgF _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QU7.YnY Yi57)w site x)in L.
destruct(YgU _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&_&_&_&_&Rest)].
2:{ exfalso;exact(YgF _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)). }
pose proof(proj2 Here)as Eq;subst args.
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&_&Ev&Link&Tr&K0&C0&I0&Floor&Order&_).
destruct(Y7b s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)as(Names&Created&_).
assert(K:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Names;exact K0).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YhT(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock w))z ex(proj1 Mx)Body). }
destruct(Yd2 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QU7.YnY extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock w))in*.
pose proof(Yfp w en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yca w en bs tx msg fence first ca(Ya4 w en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(Yn _ _ _ _ _ _ Site Rp)as V.
destruct(YeX w ev rec(proj1(proj1 Ix0)))as(sp&Sp&Lo&Hi).
destruct(YiKR(fun _ _=>True)input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first ca sp
D V U P Lz Floor Index Addr Cx Sp Lo Body)as(Pass&High).
destruct(pinned_frame cacheTag w en bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After eq_refl Bundle)as(RT&item&address&items&Place&Gap0&Loc&Above&Rows&Sep).
destruct(created_alive_rows_placed input ctxt s0 k a en z e rv lower kb bs pl rows n bo arr tx log buf address msg fence first(Yss tx cacheTag)ca ws item items
D Site Rp U P Lz Floor Before After Work Index Addr Cx(conj Rows Place)Body)as((Next&Post) &Step).
split;[|exact(Ych a w z bs tx Snap(Ych w en z bs tx(YdX w w en bs tx eq_refl(Yjd w bs tx))Step))].
split;[exact(proj1(Pass sel RT))|].
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))).
Qed.
Lemma YiUH sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yba start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YbF h ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->w2n rec+104<=w2n ev ->Y5Y h ev bs tx msg fence first ->Ya h(strlit "contract_address")ca ->Ycb h bs tx msg fence first ca ->YjQ h msg 152 ->Yrk cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h ->
(forall m,reached YbF h YgO m ->Y9E m ev bs tx msg fence first ca ->Yrk cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel m ->forall site args,YN site(strlit "account_deployable")args ->Yhn(before_mark gc_m2 YgO)m(Yrk cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "account_deployable")args) ->
(forall x,reached YbF h gc_col x ->forall site args,YN site(strlit "increment_nonce")args ->Yhn gc_col x(Yrk cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "increment_nonce")args) ->evaluate(YbF,h)=(r,t) ->Yaf r ->let P:=Yrk cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel in
P t \/exists m last,reached YbF h YcT m/\P m/\evaluate(YcT,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start Work Before After U P Site R DRun Low M Gap Sender K Created Tr L Deploy Inc Run Flow.
pose proof Sender as(pl0&rows0&n0&bo0&arr0&log0&b0&sp0&Fr&_&_&_&Target&Floor&Order&_).
refine(YiUC cacheTag sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first t r
D Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L _ Inc Run Flow).
intros m At Im site f args Name Here.
pose proof(proj2(Yi8X input ctxt s0 k lower a u h m ev bs tx msg fence first
D U P Site R DRun Low M Sender At)ca K Created Tr)as Seed.
pose proof(path_mapped _ _ _ _ M At)as Mm.
unfold YND in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
- apply bool_decide_spec in W;subst f.
destruct Seed as(pl1&rows1&n1&bo1&arr1&log1&b1&_&_&Link&T&Arg&C&_).
exact(YiUE cacheTag sel ws kb a e o m ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
Before After Mm Fr Gap Link T Arg C Here).
- apply bool_decide_spec in A;subst f.
exact(YiUG sel ws kb input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
D Work Before After U P Site(Yn _ _ _ _ _ _ R At)DRun Low Mm Fr Gap Seed Here).
- apply bool_decide_spec in B;subst f;exact(Deploy m At Seed Im site args Here).
Qed.
End TrackCache.
End QcVD.
Module QcVE.
Import QVL QuE Qdo QcV7.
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
Import QbI QbbZ QbZc QU7 Qhe Qbbv Qb6 Qar QT QU Qkd QcLw QcM3 QcLn QcMe QcLl QcLm Qlx Qan Qcx QaJ Qap QS1 Qbp QaF Qaj QaD QgB QaU Quu Qsi QQ QbS Qa6 Qfb Qab Qai Qbl Qj0 Qaf Qao QJ Qb8 Qac QcV8 QcRP QcRS QDe QcVD QWO QcPT Qny QhD Qby QhC Qfc QnS Qjq Qaa QN QkC SiteTracker QG.
Import QdD Qcz QRL.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma deploy_entry:Yi guestFn_account_deployable=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.
Theorem deploy_snapshot sel ws kb main sys input ctxt s0 k(en z:S)sp target ret lower bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in(forall p u,reached main sys p u ->FLOOKUP(globals u)YaH=FLOOKUP(globals(YcC start))YaH) ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_account_deployable)en ->Yba start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Yak bs tx ->Ya en(strlit "addr")target ->Ycb en bs tx msg fence first target ->YdR en bs pl rows n bo arr tx log builder msg fence first ->Ydu cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb sel ->Ydu cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Qdo.account_snapshot en z bs tx.
Proof.
intros D start builder Origin Sys Sub Work Before After U P Run Low Sp Floor Sponge Order Addr Created Ix Seed.
pose proof(Yn _ _ _ _ _ _ Sys Sub)as Visit.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
assert(C:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run,Sub.
destruct(YeS _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(Ce),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in*end.
pose proof(Ya6 _ _ _ _ _ _ _ _ ReadSite Run Get)as Time.
pose proof(Yn _ _ _ _ _ _ Visit ReadSite)as Root.
pose proof(Yca en e bs tx msg fence first target(Ya4 en e _ _ _ _ _ eq_refl)Created)as CeKey.
destruct(Yi6D input ctxt s0 k e mid target lower bs pl rows n bo arr tx log builder msg fence first value
D Root U P(Yfp en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)eq_refl(or_intror CeKey)Sponge Order Get ltac:(lia))as(Pass&Im&Cells&_).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:Ya x(strlit "addr")target)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
pose proof(Yfp mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Im)as Ixx.
pose proof(Yca e mid bs tx msg fence first target Pass CeKey)as(Al&_&Owned).
pose proof(proj2(YUH mid bs tx msg fence first target Owned Al(proj2(proj2 Im))))as Bk.
pose proof(YKR e mid sp value(path_mapped _ _ _ _ Map Root)Sp Get)as Sx.
pose proof(Ya6 _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
pose proof(Yfp en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ie.
destruct(Ylf e bs tx msg fence first target CeKey(proj2(proj2 Ie)))as(Tx&Bl).
destruct(pinned_frame cacheTag en e bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After eq_refl Seed)as(RT&item&address&items&Place&Gap0&Loc&Above&Rows&Sep).
destruct(YiTn input ctxt s0 k lower main sys e mid bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yss tx cacheTag)items target value ws item kb
D Origin Map Sys(Yn _ _ _ _ _ _ Sub ReadSite)U P(conj Place Rows)Before After Sponge Work(or_intror(conj Tx Bl))eq_refl Get ltac:(lia))as(Placed&Next).
pose proof(YiFs sel input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Get ltac:(lia)Sponge target(or_intror(conj Tx Bl))eq_refl Ie)as P1.
assert(Px:Ydu cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb sel).
2:{ destruct(YiTz cacheTag sel ws kb main sys input ctxt s0 k x last sp target ret lower bs pl rows n bo arr tx log buf msg fence first
D Origin Sys(Yn _ _ _ _ _ _ Sub Post)Work Before After U P Tail ltac:(lia)Sx Floor Sponge Key(YnK mid x _ _ _ _ eq_refl Bk)Ixx Px)as(Last&Snap).
split;[exact(pinned_frame cacheTag last z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Last)|].
pose proof(Y7x input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Get ltac:(lia)Sponge(proj1 Ie)target(or_intror(conj Tx Bl))eq_refl)as Read.
exact(YdX en last z bs tx Frame(Ych en x last bs tx(YdX en mid x bs tx eq_refl(Ych en e mid bs tx(YdX en en e bs tx eq_refl(Yjd en bs tx))Read))Snap)). }
apply(pinned_frame cacheTag mid x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl).
split;[exact(proj1(P1 sel RT))|].
exists item,address,items;exact(conj Placed(conj Gap0(conj Loc(conj Above(conj Next Sep))))).
Qed.
Theorem YiUI sel ws kb main sys input ctxt s0 k(en z:S)sp target ret lower bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in(forall p u,reached main sys p u ->FLOOKUP(globals u)YaH=FLOOKUP(globals(YcC start))YaH) ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_account_deployable)en ->Yba start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Yak bs tx ->Ya en(strlit "addr")target ->Ycb en bs tx msg fence first target ->YdR en bs pl rows n bo arr tx log builder msg fence first ->Ydu cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb sel ->Ydu cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros D start builder Origin Sys Sub Work Before After U P Run Low Sp Floor Sponge Order Addr Created Ix Seed.
exact(proj1(deploy_snapshot sel ws kb main sys input ctxt s0 k en z sp target ret lower bs pl rows n bo arr tx log buf msg fence first
D Origin Sys Sub Work Before After U P Run Low Sp Floor Sponge Order Addr Created Ix Seed)).
Qed.
Lemma YiUJ sel ws kb input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YgO s ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Y9E s ev bs tx msg fence first ca ->YN site(strlit "account_deployable")args ->Yhn(before_mark gc_m2 YgO)s(Yrk cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "account_deployable")args.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(L0&Bundle&Snap)Enter Body Fl.
split;[exact(YiKl input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
D U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route L0 Enter Body Fl)|].
destruct L0 as(Ix0&Quiet&Words&Ix&Pack).
pose proof(Yac _ _ _ _ Route)as At.
destruct(Ysb a u s x z gc_m2 YgO site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Route))as Mx.
change(lreach(Seq YtS YV7)s site x)in Route.
destruct(YeD _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(YgF _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QU7.YnY Yi57)w site x)in L.
destruct(YgU _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&E&Call&_&_&Rest)].
+exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+rewrite YgaC,YgaG in R.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(Ya6 _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&_&Ev&Link&Tr&K0&C0&I0&Floor&Order&_).
destruct(Y7b s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)as(Nw&CreatedW&Iw&_).
assert(Kw:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Nw;exact K0).
assert(Aw:YF w ev).
{ destruct(Yi4y s w ev(Yaa(memory s)ev 168)ca M K0 Ev(conj(Ycg s ev 168 M Fr ltac:(lia)eq_refl)(Ybp s ev 168))Warm)as(en&endw&rv&Entry&Exit&_&_&_&_&RunW).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
unfold YF;rewrite(f_equal globals Exit:globals w=globals endw),
(YWB en endw _(proj1 Me)RunW _(or_introl eq_refl)),
(f_equal globals Entry:globals en=globals s);exact Ev.
}
destruct(YiKh input ctxt s0 k lower w fin b l ty val ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca
D U P(Yn _ _ _ _ _ _ Site Hit)(YQ _ _ _ _ Warm M)Floor Iw CreatedW Kw Order Aw E Call ltac:(lia))as(Active&Iq&Cq&Kq).
set(q:=set_var(strlit "alive")val(set_locals(locals w)fin))in*.
assert(Mq:mapped q)by exact(YQ _ _ _ _ Call(YQ _ _ _ _ Warm M)).
destruct(Yi5f ev q x site args Mq Active Rest Here)as(G&Names& ->).
destruct(YiKi q x ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca Fr Active G Names Iq Cq Kq)as(Created&K).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yh(strlit "account_deployable")=Some([(strlit "addr",One)],(Yi guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yd2 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QU7.YnY extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjE(Yi guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Yfp x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yca x en bs tx msg fence first ca(Ya4 x en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(Yn _ _ _ _ _ _ Site Rp)as V.
destruct(YeX x ev rec(proj1(proj1 Ix0)))as(sp&Sp&Lo&Hi).
pose proof(proj1(proj1(proj1(proj1 Ix0))))as Ex.
destruct(deploy_snapshot sel ws kb YA a input ctxt s0 k en z sp ca rv lower bs pl rows n bo arr tx log buf msg fence first
D(fun p u=>YhyY input ctxt s0 k a p u D Site)Site Rp Work Before After U P Body Lz Sp Lo Floor Order Addr Cx Index(pinned_frame cacheTag x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Bundle))as(Pin&Step).
exact(conj Pin(Ych a x z bs tx Snap(Ych x en z bs tx(YdX x x en bs tx eq_refl(Yjd x bs tx))Step))).
Qed.
Lemma YiUK sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yba start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YbF h ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->w2n rec+104<=w2n ev ->Y5Y h ev bs tx msg fence first ->Ya h(strlit "contract_address")ca ->Ycb h bs tx msg fence first ca ->YjQ h msg 152 ->Yrk cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h ->
(forall x,reached YbF h gc_col x ->forall site args,YN site(strlit "increment_nonce")args ->Yhn gc_col x(Yrk cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "increment_nonce")args) ->evaluate(YbF,h)=(r,t) ->Yaf r ->let P:=Yrk cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel in
P t \/exists m last,reached YbF h YcT m/\P m/\evaluate(YcT,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start Work Before After U P Site R DRun Low M Gap Sender K Created Tr L Inc Run Flow.
pose proof Sender as(pl0&rows0&n0&bo0&arr0&log0&b0&sp0&Fr&_).
refine(YiUH cacheTag sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first ca t r
D Work Before After U P Site R DRun Low M Gap Sender K Created Tr L _ Inc Run Flow).
intros m At Seed Im site args Here.
exact(YiUJ sel ws kb input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
D Work Before After U P Site(Yn _ _ _ _ _ _ R At)DRun Low(path_mapped _ _ _ _ M At)Fr Gap Seed Here).
Qed.
End TrackCache.
End QcVE.
Module QcVF.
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
Import ListNotations.
Import Qhe QbkL QblA QD4 Qbn3 Qxl Qbev Qbmb QEP Qar QT QU QcLL QcLK QaJ Qaj QaD QQ Qab QJ QhD Qaa QN Qaq QdC QG Qaz.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiUL(s t:S)bs pl rows n bo arr tx log buf msg fence first addr ret ws kb sel:let builder:=BuilderKeyBuffer buf in
mapped s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->Ya s(strlit "addr")addr ->Ycb s bs tx msg fence first addr ->evaluate(Yi guestFn_mark_account_created,s)=(Some(panSem.Return ret),t) ->Ydu cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->Ydu cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros builder M Before After I A K Run(R&item&address&L& (Placed&Cache) &Gap&J&High&Rows&Sep).
destruct(YSP s t bs pl rows n bo arr tx log builder msg fence first addr ret M I A K Run)as(_&Move&_).
split;[exact(Move sel R)|].
destruct(Ygw5 s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yss tx cacheTag)L ws item kb addr ret
M Before After I A K Rows Cache Run)as(Next&Post).
exists item,address,L;refine(conj(conj _ Post)(conj Gap(conj J(conj High(conj Next Sep))))).
pose proof(proj1(Yla s ws bs item(proj1 Cache)Placed))as Base.
apply(Yhe s t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros cell Low Top;exact(Yh0R s t bs pl rows n bo arr tx log builder msg fence first addr ret M I A K Run cell ltac:(lia)Top).
Qed.
End TrackCache.
End QcVF.
Module QTV.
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
Import Qhe Qee Qar QT QU Qan Qa7 QaD QgB QdD QkZ QQ Qa6 Qcz Qai QJ Qb8 QcV3 QcVE QcVF Qla QhD QqA QN QdC QG Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiUM(x z:state 64 HostMemory.HostMemory)hp stop bs pl rows n bo arr tx log buf msg fence first ws kb X:let builder:=BuilderKeyBuffer buf in
Yo x hp ->Yo z stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->memaddrs z=memaddrs x ->be z=be x ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ws";strlit "bs";strlit "ts"] ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a) ->Yjc x bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yjc z bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros builder P T Al Span D B0 Keys Before After Mem Seed.
exact(proj1(YiTV bs pl rows n bo arr tx log buf msg fence first ws kb X x z Seed(fun stamp=>YKH stamp x z hp stop bs pl rows n bo arr tx log buf msg fence first ws kb X P T Al Span D B0 Keys Before After Mem))).
Qed.
Lemma YiUN(s t:S)bs pl rows n bo arr tx log buf msg fence first addr ret ws kb sel:let builder:=BuilderKeyBuffer buf in
mapped s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->Ya s(strlit "addr")addr ->Ycb s bs tx msg fence first addr ->evaluate(Yi guestFn_mark_account_created,s)=(Some(panSem.Return ret),t) ->Yjc s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->Yjc t bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros builder M Before After I A K Run Seed.
exact(proj1(YiTV bs pl rows n bo arr tx log buf msg fence first ws kb sel s t Seed(fun stamp=>YiUL stamp s t bs pl rows n bo arr tx log buf msg fence first addr ret ws kb sel M Before After I A K Run))).
Qed.
Lemma YiUO sel ws kb input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log buf msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>Ybv u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>Ycv bs tx msg fence first u ca in
reached QG.entry_call boot Yeo d ->reached Yeo d(Yi guestFn_increment_nonce)s ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->evaluate(Yi guestFn_increment_nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yjc s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->Yjc t bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros D boot builder Tables Key R T U P Map Tbl Addr Ke Jo Sp Run End Seed.
exact(proj1(YiTV bs pl rows n bo arr tx log buf msg fence first ws kb sel s t Seed(fun stamp=>YiTq stamp sel ws kb input ctxt initial k d s t ca lower bs pl rows n bo arr tx log buf msg fence first ret D R T U P Map Tbl Addr Ke Jo Sp Run End))).
Qed.
Lemma YiUP sel ws kb main sys input ctxt s0 k(en z:S)sp target ret lower bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in(forall p u,reached main sys p u ->FLOOKUP(globals u)YaH=FLOOKUP(globals(YcC start))YaH) ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_account_deployable)en ->Yba start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Yak bs tx ->Ya en(strlit "addr")target ->Ycb en bs tx msg fence first target ->YdR en bs pl rows n bo arr tx log builder msg fence first ->Yjc en bs pl rows n bo arr tx log buf msg fence first ws kb sel ->Yjc z bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros D start builder Nib Src Reach Work B L U P Run Time Hp Low Front Order Addr Created Look Seed.
exact(proj1(YiTV bs pl rows n bo arr tx log buf msg fence first ws kb sel en z Seed(fun stamp=>YiUI stamp sel ws kb main sys input ctxt s0 k en z sp target ret lower bs pl rows n bo arr tx log buf msg fence first D Nib Src Reach Work B L U P Run Time Hp Low Front Order Addr Created Look))).
Qed.
End QTV.
Module QcVG.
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
Import Q8N QT QbV QaD QkZ QQ Qcg QQM Qeg Qac Qny QcV1 QHx Qid QhD QqA QIG Qct QN Qbo QTV Qla.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
 
Lemma YiUQ(head:T)bs pl rows n bo arr tx log buf msg fence first ws kb X:w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yne(Yc0 head) ->YIA head ->Yjc head bs pl rows n bo arr tx log buf msg fence first ws kb X ->forall ev rec tail,YaM(Yc0 head)ev rec tail ->YfG bs pl rows n bo arr tx log buf msg fence first(Yc0 head) ((ev,rec)::tail).
Proof.
intros Before After Root Fields B ev rec tail Chain.
refine(YiLm(Yc0 head)bs pl rows n bo arr tx log buf msg fence first((ev,rec)::tail)ws kb X(Y8R head(Yc0 head)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl B)_).
intros p r I b len Alloc.
pose proof(Yi1X head b Root Fields ev rec tail Chain p r I b len Alloc);lia.
Qed.
Lemma YiUR(post launch en:T)hp bs pl rows n bo arr tx log buf msg fence first ws kb X:w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->table_heap_frame post launch hp hp ->Yfp3 post launch ->Yl en=Yl launch ->Yjc post bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yjc en bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros Before After Frame(Gl&_)In Old.
apply(Y8R launch en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After In).
refine(proj1(YiTV bs pl rows n bo arr tx log buf msg fence first ws kb X post launch Old _)).
intros tag Seed.
exact(YiTh tag post launch bs pl rows n bo arr tx log buf msg fence first ws kb X hp hp
Before After Frame(fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)Seed).
Qed.
End QcVG.
Module QuV.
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
Import ListNotations.
Import QaA Qey QcI Qjp QhH QfM Qar Qxq Qb5P QaD QaK Qcg Qai Qb4G Qej Qer QdF QJ QtZ Qfm QcKZ Qq0 Qie Qid QcT7 QaI Qb52 Qaq Qas QG Qae QcF QcVG QhD.
Open Scope N_scope.
Local Opaque evaluate guestAst.
 
Theorem YiUS {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first address ws item frames:YcW s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->YGp s tx log address ->YbX s bs ws item ->sourceBase<=w2n ws ->Ycf s ws bs ->w2n bs+80<=w2n log ->YfG bs pl rows n bo arr tx log buf msg fence first s frames.
Proof.
intros Active Seed W Low Place Before.
pose proof(Yk3 s bs ws item Low W)as Fit.
pose proof(Fit ws 40(or_introl(conj eq_refl eq_refl)))as(_&_&Bound).
destruct(Yevz s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first Active ltac:(lia) (N.le_refl _)Seed)as(hp&os&fs&ws0&J&Cap&Dir&Targets&Layout&Owners&Ext&Reg).
assert(Rt:Yao s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by(exists hp,os,fs,ws0;exact Layout).
pose proof(Yi1T s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item W Low Place Rt)as Cache.
split;[exact Cache|].
assert(Old:forall u r,YaC s u r ->forall c k,YZ r c k ->w2n c+k<=w2n bs).
{ intros u r C c k Seg.
pose proof Layout as(H&Al&Max&BT&TF&FM&MF&FH&_).
assert(Live:YaC s ws item).
{ exists hp;refine(conj H(conj Al(conj Max(conj Low _)))).
exact(Yiz s s bs hp ws item W ltac:(lia)eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)). }
pose proof(proj2(live_cache_unique s ws item u r Live C))as E.
subst r;exact(proj2(proj2(Fit c k(or_intror Seg)))). }
split;[intros u r C c k Seg;right;specialize(Old u r C c k Seg);lia|split].
- intros _ u r C p v I b len Rel c k Seg High.
pose proof Layout as(_&_&_&BT&TF&FM&_).
specialize(Old u r C c k Seg);lia.
- exists address,(w2n tx),nil;split;[lia|split].
+exists(n2w 0),nil;exact(conj J(conj Cap(conj Dir(conj Targets(conj Rt(conj Owners(conj Ext Reg))))))).
+split;[apply YetJ|intros h r H R(src& [] &_)].
Qed.
 
Definition storage_entry {F}(head:state 64 F)bs pl rows n bo arr tx log buf msg fence first:=let s:=Yc0 head in(exists address ws item,YcW s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
YGp s tx log address/\
YbX s bs ws item/\sourceBase<=w2n ws/\Ycf s ws bs) \/
(exists(old:state 64 F)ws item kb hp oldTx oldMsg address,YaC old ws item/\Yo old hp/\w2n hp<=w2n tx/\
YbG s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
Ycf s ws bs/\Yto bs oldTx oldMsg item/\
(forall b len,YZ item b len ->YV log YJ b len) /\
YjM s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx)) \/
(exists ws kb X,Yjc head bs pl rows n bo arr tx log buf msg fence first ws kb X) \/YhW bs pl rows n bo arr tx log buf msg fence first s.
End QuV.
Module QcVH.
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
Import QTY QbUw QbUx Qij Qb4M Qn7 QEP Qar QY Qag Qsq QaJ Qap Qwo QaD Qd6 QQ Qab Qce QJ Qid QcUy QeN Qkk QaR QN Qaq QG Qae Qn9 QcI.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YiUT input ctxt s0 k s t ev rec bs pl rows n bo arr tx log buf msg fence first frames next:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 64)) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya5 s ev rec ->evaluate(YA,s)=(None,t) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YfG bs pl rows n bo arr tx log buf msg fence first s frames ->
(Ycr t bs tx msg fence first next ->forall p r,List.In(p,r)next ->forall b len,YcJ t p b len ->Ycr s bs tx msg fence first frames/\exists u v,List.In(u,v)frames/\YcJ s u b len) ->
(exists ws item,YaC s ws item/\YaC t ws item) /\
YfG bs pl rows n bo arr tx log buf msg fence first t next/\
(forall owns,Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns).
Proof.
intros D start M0 Site Fetch Fr Lo Gap Stack Call Before After Head Step.
pose proof Head as(_&_&_&ad&low&prior&_& (rn&L&_&_&_&_& (hp&old&fresh&warm&Lay) &_) &_).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Lay as(H&A&Max&BT&TF&FM&MF&FH&Bs&Ts&_).
destruct(Yfw input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as(Key&_).
change(w2n hp<=scratchStart)in Max.
destruct(YgLV start s t ev rec _ bs M0 Site ancestor_byte_checked Fetch Fr Lo Gap Stack Bs ltac:(lia)Call)as(St&G&Mem).
pose proof(YR9 s t _ M Fetch YgLX Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(W:forall a,YOY bs a ->w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a B Below;apply Mem;[exact B|lia]).
assert(Pt:Yo t hp)by(unfold Yo;rewrite G by(cbn;tauto);exact H).
assert(Keep:forall h os fs hot,Ygq s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first h os fs hot ->Ygq t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first h os fs hot).
{ intros h os fs hot R;pose proof(Yc3 s hp h H(proj1 R))as Eq;subst h.
exact(YgLW s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp os fs hot
R Pt A(conj(N.le_refl _)Max)ltac:(apply G;cbn;tauto)ltac:(apply G;cbn;tauto)Dom Byte W). }
refine(YiTR s t bs pl rows n bo arr tx log buf msg fence first frames next Head _ Keep _ Step).
- intros ws item Cache Place Gaps.
pose proof(Yla s ws bs item Cache Place)as(_&Span).
destruct Cache as(h&H0&A0&Cap&L0&R).
pose proof(Yc3 s hp h H H0)as Eq;subst h.
split.
+exists hp;refine(conj Pt(conj A(conj Cap(conj L0 _)))).
refine(Yiz s t hp hp ws item R(N.le_refl _)_ Dom Byte _).
*exact(Yar _ _(proj1 ws_pointer_after_init) (YA,s) (proj1 M)eq_refl _ _ Call).
*intros c len q Seg Fit;apply W.
-- unfold YB,YOY in*;destruct Seg as[(-> & ->)|Seg];[lia|].
destruct(proj1(Gaps c len Seg));lia.
-- pose proof(Yk3 s hp ws item L0 R c len Seg)as(_&_&End).
unfold YB in Fit;lia.
+destruct Place as(l&u&Min&P).
pose proof P as(tab&b&i&v&c&S&Bound&_).
pose proof R as(_& (_&Slot) &_&Room&_).
unfold Yj in Slot;rewrite S in Slot;injection Slot as E.
exists l,u;split;[exact Min|].
apply(Yrr s t ws bs l u tab P S);[now rewrite E|].
intros;apply W;[left|];lia.
- intros address lo inner Rows.
exact(YgLZ s t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo inner hp old fresh warm
Before After G J Dom Byte W Lay(Keep hp old fresh warm Lay)Rows).
Qed.
End QcVH.
Module QcVI.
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
Import QbDa QcI Qn7 QfM Qar QY QbEc Qb8r QBg Qb4z Qsq Qxq Qt6 QaD QkZ QmQ Qb9 Qid QeN Qkk QqS Qbh QaI QaR Qas Qae Qad Qn9.
Open Scope N_scope.
 
Theorem YiUU {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first address prior hp stop:Yrx s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior ->Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->FLOOKUP(globals t)(strlit "journal_cap")=FLOOKUP(globals s)(strlit "journal_cap") ->memaddrs t=memaddrs s ->be t=be s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yrx t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior/\
forall h r,Yo t h ->Ybd t h r ->Yf8 prior(Yx r) ->Ybd s hp r.
Proof.
intros(rn&L&N&Cap&Dir&Targets& (h&old&fresh&warm&Lay) &Hist&Ext&Cover)Ptr Top Al Span Bs Ts J Log C Dom Byte Before After Keep.
pose proof(Yc3 s hp h Ptr(proj1 Lay))as E;subst h.
assert(W:Yeuw s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first rn prior L hp old fresh warm)by exact(conj N(conj Cap(conj Dir(conj Targets(conj Lay(conj Hist(conj Ext Cover))))))).
assert(Post:Yeuw t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first rn prior L stop old fresh warm).
{ apply(YfaM s t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first rn prior L hp old fresh warm stop
Before After W Top Al Span Bs Ts J Log C Dom Byte).
intros b len x R(Low&End).
destruct(YfaL s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first rn prior L hp old fresh warm W b len R)as(_&_&Bound).
apply Keep;[|lia].
pose proof Lay as(_&_&_&BT&TF&_).
destruct R as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(q&I&S)]]]];try lia.
pose proof(Yf4R s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm L q b len Lay Ext I S);lia. }
destruct Post as(Nt&Ct&Dt&Tt&Lt&Ht&Et&Vt).
split.
- exists rn,L;refine(conj Nt(conj Ct(conj Dt(conj Tt(conj _(conj Ht(conj Et Vt))))))).
exists stop,old,fresh,warm;exact Lt.
- intros h r P R Reg.
destruct(Cover _ Reg)as(q&I&Eq).
destruct(YCS t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first L q Et I stop old fresh warm Lt)as(Q&_).
assert(q=r)by exact(Ya8 t stop h q r Q R Eq);subst q.
exact(proj1(YCS s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first L r Ext I hp old fresh warm Lay)).
Qed.
Theorem YiUV {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next hp base:YfG bs pl rows n bo arr tx log buf msg fence first s frames ->Yo s hp ->FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->base<=w2n bs ->(forall ws item,YaC s ws item ->base<=w2n ws) ->
(forall a,base<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->FLOOKUP(globals t)(strlit "journal_cap")=FLOOKUP(globals s)(strlit "journal_cap") ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(Ycr t bs tx msg fence first next ->forall p r,List.In(p,r)next ->forall b len,YcJ t p b len ->
(Ycr s bs tx msg fence first frames/\exists u v,List.In(u,v)frames/\YcJ s u b len) \/w2n hp<=w2n b) ->
(exists ws item,YaC s ws item/\YaC t ws item) /\
YfG bs pl rows n bo arr tx log buf msg fence first t next/\
(forall owns,Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns).
Proof.
intros((ws&item&Gaps&Place&Cache&Tables) &Loc&High&address&lo&prior&Low&R&Fl&Apart)Ptr Kh Bs Ts Dom Byte Front Work Words Ws J L C Before After Step.
pose proof Cache as(h&H&Al&Max&BaseWs&W).
pose proof(Yc3 s hp h Ptr H)as Same;subst h.
assert(Top:Yo t hp)by(unfold Yo;rewrite Kh;exact Ptr).
pose proof(Work ws item Cache)as Bottom.
assert(Runtime:forall owns,Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns).
{ intros owns Own.
apply(YfUH s t bs tx msg fence first owns _ base Own Tables(or_introl(Yki bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first))Front Kh Bs Ts Dom Byte).
intros q P;pose proof(Yc3 s hp q Ptr P)as Eq;subst q;exact Words. }
pose proof(Yk3 s hp ws item BaseWs W)as Fit.
assert(Live:YaC t ws item).
{ exists hp;refine(conj Top(conj Al(conj Max(conj BaseWs _)))).
apply(Yiz s t hp hp ws item W(N.le_refl _)Ws Dom Byte).
intros b len a Seg(Begin&End);specialize(Fit b len Seg);apply Words;[|lia].
destruct Seg as[(-> & ->)|Seg];[lia|].
pose proof W as(_&_&_&Span&Ready).
pose proof(YtY s hp item Ready b len Seg);lia. }
split;[exists ws,item;auto|split;[|exact Runtime]].
split.
{ exists ws,item;refine(conj Gaps(conj _(conj Live(Runtime _ Tables)))).
destruct Place as(l&u&Min&P).
pose proof P as(tab&b&k&v&c&S&Bound&_).
pose proof W as(_& (_&Slot) &_&Span&_).
unfold Yj in Slot;rewrite S in Slot;injection Slot as E.
exists l,u;split;[exact Min|].
apply(Yrr s t ws bs l u tab P S);[now rewrite E|].
subst tab;destruct(Fit(Yx item)88(or_intror(or_introl(conj eq_refl eq_refl))))as(_&_&End).
intros;apply Words;lia. }
split.
{ intros w q Curr;destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->);exact(Loc ws item Cache). }
split.
{ intros Res w q Curr p r I b len Rel c k Seg New.
destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->).
destruct(Step Res p r I b len Rel)as[(Old&u&v&Hit&Prev)|Above].
- exact(High Old ws item Cache u v Hit b len Prev c k Seg New).
- right;pose proof(Fit c k(or_intror Seg));lia. }
destruct(YiUU s t bs pl rows n bo arr tx log buf msg fence first address prior hp hp
R Ptr Top Al(conj(N.le_refl _)Max)Bs Ts J L C Dom Byte Before After ltac:(intros;apply Words;lia))as(Rt&Back).
exists address,lo,prior;refine(conj Low(conj Rt(conj Fl _))).
intros h r Ht Ready Registered b len c k Alloc Seg.
pose proof(Back h r Ht Ready Registered)as Rq.
pose proof Rq as(Base&Width&Wide&Contents).
pose proof(Ycw s hp _ _ _ _ Contents Base Wide)as Bounds.
destruct Alloc as[(Res&p0&v&Hit&Rel)|(Above&w&it&Curr&S)].
- destruct(Step Res p0 v Hit b len Rel)as[Old|New].
+exact(Apart hp r Ptr Rq Registered b len c k(or_introl Old)Seg).
+right;destruct(Bounds c k Seg)as(_&_&Bound);lia.
- destruct(live_cache_unique t ws item w it Live Curr)as(-> & ->).
apply(Apart hp r Ptr Rq Registered b len c k);[right;split;[exact Above|exists ws,item;auto]|exact Seg].
Qed.
End QcVI.
Module QcVJ.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbV1 Qij QcI Qb4M QbV3 QfM QiM QiE QY Qag Qav Qfa Qb0 Qsq QaJ Qap QbK QayX Qoo QQ Qbk QJ QcJd Qid QN QhQ Qdv QG Qae Qau Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yh dispatcher guestAst.
Theorem YiUW input ctxt s0 k(s t:state 64 HostMemory.HostMemory) (op:word 8)ev rec hp
bs pl rows n bo arr tx log buf msg fence first frames:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA s ->
(Ykn op \/Ymy s(w2n op)) ->mapped s ->Y8 s ->Yaz s ev rec ->(Ymy s(w2n op) ->Yad s ev) ->eval s Yaq=Some(ValWord(w2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(YA,s)=(None,t) ->YfG bs pl rows n bo arr tx log buf msg fence first s frames ->
(forall key,List.In key Yl2 ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") /\
(forall key,List.In key Qb4M.rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
exists base,base<=w2n bs/\(forall ws item,YaC s ws item ->base<=w2n ws) /\
(forall a,base<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a).
Proof.
intros D start Ms Site Kind M Arena X Buffer Fetch Fr Gap Ptr Lim Call((ws&item&_& (lo&hi&_&tab&b&i&v&c&Gas&Bound&_) &Cache&_) &_).
pose proof Cache as(_&_&_&_&_&Name& (_&Slot) &_&Span&_).
unfold Yj in Slot;rewrite Gas in Slot;injection Slot as Eq;subst tab.
destruct(YKh input ctxt s0 k s D Site)as(block&kb&_&_&Key&_).
destruct(Yhy0 input ctxt s0 k s ws kb D Site Name Key)as((Front&_& (digits&Origin&Room) &_) &_).
assert(Each:forall w q,YaC s w q ->w2n ws<=w2n w).
{ intros w q Curr;destruct(live_cache_unique s ws item w q Cache Curr)as(-> & ->);lia. }
pose proof(Yar _ _(proj1 ws_pointer_after_init) (YA,s) (proj1 M)eq_refl _ _ Call)as Ws.
assert(Small:w2n ws<=w2n bs)by lia.
pose proof(YcE s ev rec X)as Floor.
destruct Kind as[Ar|Mem].
- assert(Low:YhA start ws).
{ intros d H;pose proof(Yc3 _ digits d Origin H)as Eq;subst d;exact Room. }
destruct(YgLf input ctxt s0 k s t op ws D Ms Site Ar Fetch Call Low(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Floor(conj Gap(proj1 X)))))))as(_&Keys&_&J&W).
split;[intros key I;apply Keys,in_or_app;now left|].
refine(conj Ws(conj J(ex_intro _(w2n ws)(conj Small(conj Each _))))).
change(w2n Yz)with scratchStart in Lim;intros;apply W;lia.
- pose proof(YSl start s Ms(Yae guestAst _ s0 D)Site)as Rdy.
destruct(YgFm input ctxt s0 k s t _ ev rec hp D Site Mem Rdy M Arena X(Buffer Mem)Fetch Fr Floor Gap Ptr Lim Call)as(_&Keys&W).
pose proof(YR9 s t _ M Fetch(YgLi s _ Mem)Call)as J.
refine(conj Keys(conj Ws(conj J(ex_intro _(w2n ws)(conj Small(conj Each _)))))).
intros;apply W;lia.
Qed.
End QcVJ.
Module QcVK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qi2 Qey QiM QiE Qar Qav Qgq Qh5 Qfa Qes Qan QaJ QZ QcW FrameIterationWork Qba QbZ QfQ Qak QbV QaF QbK Qaj QcM QaD QkZ Qbx Qa1 QQ QaK QbO Qab QjN Qai Qcw QaE Qcr QqQ Qej Qer QdF QJ Qac Qah QtZ Qx1 QcVH QcL8 Q8q Qq0 Q0Y QpG QlX Qie QuV Qid QcVI QcVJ QeN Qkk Qaa QaR QN QG Qat Qa8 QoS Qau.
Import Qiu QyH Qn9 QcI.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiUX input ctxt s0 k(x a u y:S)bs pl rows n bo arr tx log buf msg fence first(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->Yl a=Yl x ->Yl y=Yl u ->clock y<=clock x ->
((Ykn op \/Ymy a(w2n op)) \/w2n op=64 \/w2n op=92) ->w2n YG<=w2n bs ->Y8 a ->(forall ev,YF a ev ->Ymy a(w2n op) ->Yad a ev) ->eval a Yaq=Some(ValWord(w2w op)) ->evaluate(YA,a)=(None,u) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yro start bs pl rows n bo arr tx log buf msg fence first x ->
(exists ws item,YaC x ws item/\YaC y ws item) /\
YhW bs pl rows n bo arr tx log buf msg fence first y.
Proof.
intros D start Site Entry End Time Kind Front Arena Buffer Fetch Call Before After(Full&Old&Owned&Order&Store).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof Full as((ev&rec&tail&root&stack&Exec&Nest&Spill&Launch&_) &Pack).
pose proof(proj1 Exec)as(E&Cur&_).
assert(Cx:YaM x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(Pack ev rec tail Cx)as((l&X) &_).
assert(Ca:YaM a ev rec tail).
{ pose proof(f_equal(@globals 64 _)Entry:globals a=globals x)as G.
unfold YaM;rewrite G;exact(conj E(conj Cur(Yie x a ev rec _(f_equal(@memory 64 _)Entry)Spill))). }
pose proof(Yhq x a root stack ev rec tail l Nest(f_equal(@Yy _)Entry)(f_equal(@memaddrs 64 _)Entry)X)as Xa.
pose proof(proj2(proj1(Yil start x bs tx msg fence first Full Old Owned))ev rec tail Cx)as R.
pose proof(Yku x a bs tx msg fence first _(f_equal(@memory 64 _)Entry)
(f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry)R)as Ra.
destruct(YA0 x a bs tx msg fence first Entry Owned)as(owns&Rt&_).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&_).
pose proof(YEB x a Entry Order)as Ord.
destruct(YaN _ _ _ Nest)as((Fe&Gap&_) &_).
pose proof(proj1 Xa)as Sx.
specialize(Buffer ev(proj1 Ca)).
pose proof(Yh5 bs pl rows n bo arr tx log buf msg fence first x a _ Entry(Store ev rec tail Cx))as Sa.
assert(Class:(((Ykn op \/w2n op=64) \/w2n op=92) \/Ymy a(w2n op)))by tauto.
pose proof(Yyt x a msg Entry Old)as Floor.
pose proof(fun Q=>Yi33 input ctxt s0 k a u root stack ev rec tail l op bs tx msg fence first owns Q
D Site Class Front Buffer Arena Fetch Ma Nest Xa Ca Rt Call Floor)as Step.
destruct(Step _(conj(YiLj a ev rec tail Ca)Ord))as(Keep&Xu&Obs&Backward&_).
pose proof(YiLk a u ev rec tail root stack Ca Nest(proj1(proj1 Xu))Obs)as Cu.
assert(Back:Ycr u bs tx msg fence first((ev,rec)::tail) ->forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YcJ u p b len ->Ycr a bs tx msg fence first((ev,rec)::tail) /\
exists x0 y0,List.In(x0,y0)((ev,rec)::tail) /\YcJ a x0 b len).
{ intros _ p r I b len Rs;exact(conj Ra(Backward ev rec tail Cu p r I b len Rs)). }
assert(Both:(exists ws item,YaC a ws item/\YaC u ws item) /\
YfG bs pl rows n bo arr tx log buf msg fence first u((ev,rec)::tail) /\
(forall region,Y7 a bs tx msg fence first region ->Y7 u bs tx msg fence first region)).
{ destruct Kind as[Kind|[Block|Transient]].
2:{ change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Block in Fetch.
exact(YiUT input ctxt s0 k a u ev rec bs pl rows n bo arr tx log buf msg fence first _ _
D M Site Fetch Fe(YcE a ev rec Sx)Gap(proj1 Sx)Call Before After Sa Back). }
2:{ change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Transient in Fetch.
exact(YiTd input ctxt s0 k a u ev rec bs pl rows n bo arr tx log buf msg fence first _ _
D M Site Fetch Fe(YcE a ev rec Sx)Gap(proj1 Sx)Call Before After Sa Back). }
destruct(YiUW input ctxt s0 k a u op ev rec hp bs pl rows n bo arr tx log buf msg fence first _ D M Site Kind Ma Arena Sx Buffer Fetch Fe Gap Hp Hi Call Sa)as(Keys&Ws&J&base&Low&Work&Words).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
refine(YiUV a u bs pl rows n bo arr tx log buf msg fence first _ _ hp base Sa Hp(Keys(strlit "heap_ptr")ltac:(cbn;tauto)) (Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Dom Byte Low Work Words Ws(J journal_key ltac:(cbn;tauto)) (J(strlit "journal")ltac:(cbn;tauto)) (J(strlit "journal_cap")ltac:(cbn;tauto))Before After _).
intros C p r I b len Rs;left;exact(Back C p r I b len Rs). }
destruct Both as((ws&item&LiveA&LiveU) &Both).
split.
{ exists ws,item;change(YaC(Yl x)ws item/\YaC(Yl y)ws item).
rewrite<-Entry,End;exact(conj LiveA LiveU). }
exact(YiRv start x a u y root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first
Entry End Time Nest Spill Launch Xu Obs(proj1 Both)).
Qed.
Lemma YiUY start(x y:S)bs pl rows n bo arr tx log buf msg fence first:Yl y=Yl x ->clock y<=clock x ->Yro start bs pl rows n bo arr tx log buf msg fence first x ->YhW bs pl rows n bo arr tx log buf msg fence first y.
Proof.
intros Same Time(Full&Old&Owned&Order&Store).
intros e r rest(A&B&Ch).
rewrite(f_equal(@globals 64 _)Same:globals y=globals x)in A,B.
exact(Yh5 bs pl rows n bo arr tx log buf msg fence first x y _ Same(Store e r rest(conj A(conj B(Yie y x e r _(eq_sym(f_equal(@memory 64 _)Same))Ch))))).
Qed.
Definition YiUZ(a:S)(op:word 8):=Ykn op \/w2n op=64 \/w2n op=92 \/
(Ymy a(w2n op) /\forall ev,YF a ev ->Yad a ev).
Lemma YiUa a op:YiUZ a op ->
((Ykn op \/Ymy a(w2n op)) \/w2n op=64 \/w2n op=92) /\
(forall ev,YF a ev ->Ymy a(w2n op) ->Yad a ev).
Proof.
unfold YiUZ;intro H;split;[tauto|].
intros ev Act Mem.
destruct H as[Ar|[B|[T|(_&Ready)]]];[| | |exact(Ready ev Act)].
- assert(Fit:w2n op<=9 \/w2n op=74).
{ destruct Ar as[[<-|[<-|[<-|[<-|[<-|[]]]]]]|[<-|[<-|[]]]];lia. }
destruct Mem as[Eq|[(Eq&_)|[Eq|[([|] &Eq)|(Eq&_)]]]];cbn in Eq;lia.
- destruct Mem as[Eq|[(Eq&_)|[Eq|[([|] &Eq)|(Eq&_)]]]];cbn in Eq;lia.
- destruct Mem as[Eq|[(Eq&_)|[Eq|[([|] &Eq)|(Eq&_)]]]];cbn in Eq;lia.
Qed.
Section Prefix.
Context(start head:S)(lower:N)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let Inv:=Yro start bs pl rows n bo arr tx log buf msg fence first.
Definition YiUb(Live:S->Prop):=forall x y j,Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->source_work YI YU(dec_clock x)=Some j ->Live x ->live_history Live head x ->Live y ->Inv x ->Yl y<>Yl x ->
(YbP(dec_clock x)y j ->YhW bs pl rows n bo arr tx log buf msg fence first y) /\
(forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
~YbP(dec_clock x)y j ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->eval a Yaq=Some(ValWord(w2w op)) ->evaluate(YA,a)=(None,u) ->Yl y=Yl u ->
~YeK a op ->~YiUZ a op ->YhW bs pl rows n bo arr tx log buf msg fence first y).
End Prefix.
Theorem YiUc input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YiUb start head lower bs pl rows n bo arr tx log buf msg fence first Live ->YiRy start head lower bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros D start At U P Front Before After Rest x y j Past On Run Next Low W Lx History Ly Old.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(classic(Yl y=Yl x))as[Same|Diff].
{ pose proof(YiUY start x y bs pl rows n bo arr tx log buf msg fence first Same ltac:(lia)Old)as Done.
split;intros;exact Done. }
destruct(Rest x y j Past On Run Next Low W Lx History Ly Old Diff)as(Clean&Other).
split;[exact Clean|].
intros pc u op a NC Pc Site Fetch Call End No.
destruct(classic(YiUZ a op))as[Placed|R].
- destruct(YiUa a op Placed)as(Kind&Buffer).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(Ymp start x Yb7 lower M(Yae _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
exact(proj2(YiUX input ctxt s0 k x a u y bs pl rows n bo arr tx log buf msg fence first op
D Site eq_refl End ltac:(lia)Kind Front Arena Buffer Fetch Call Before After Old)).
- exact(Other pc u op NC Pc Site Fetch Call End No R).
Qed.
End QcVK.
Module QtC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qey QiM QfL Qar Qan QaJ QcW FrameIterationWork Qba QbZ Qak QaF QbK Qaj QaM QcM QaD Qbx Qa1 QQ QaK Qcg Qab Qai QaE Qcr Qej Qer QdF Qm9 QJ Qac QtZ Qov Qiu Qq0 Q0Y Qie QuV QcVK Qcb QN QG Qat.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prefix.
Context {F:Type}(start head:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let Inv:=Yro start bs pl rows n bo arr tx log buf msg fence first.
Definition YiUd(Live:state 64 F->Prop):=forall x y j,Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->source_work YI YU(dec_clock x)=Some j ->Live x ->live_history Live head x ->Live y ->Inv x ->Yl y<>Yl x ->
(YbP(dec_clock x)y j ->YhW bs pl rows n bo arr tx log buf msg fence first y) /\
(forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
~YbP(dec_clock x)y j ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->eval a Yaq=Some(ValWord(w2w op)) ->evaluate(YA,a)=(None,u) ->Yl y=Yl u ->
~YeK a op ->reached driver head YA a ->List.In(w2n op)Yfr ->YhW bs pl rows n bo arr tx log buf msg fence first y).
End Prefix.
 
Definition YiUe(head:S)lower(Live:S->Prop):=forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->lower<=clock x ->Live x ->live_history Live head x ->forall a(op:word 8),Yl a=Yl x ->reached driver head YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->Ymy a(w2n op) ->forall ev,YF a ev ->Yad a ev.
Theorem YiUf(start head:S)cut bs pl rows n bo arr tx log buf msg fence first Live:mapped start ->Yj5 head cut Live ->YiUe head(cut+1+1)Live ->YiUd start head(cut+1)bs pl rows n bo arr tx log buf msg fence first Live ->YiUb start head(cut+1)bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros M Fuel Buff Writers x y j Past On Run Next Low W Lx History Ly Old Diff.
destruct(Writers x y j Past On Run Next Low W Lx History Ly Old Diff)as(Clean&Other).
split;[exact Clean|].
intros pc u op a NC Pc Site Fetch Call End No Rest.
assert(Time:cut+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le;lia).
destruct(Qcg.YeL x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _(Yck head x Past)(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(proj1(path_mapped _ _ _ _ M Site))as Code.
assert(LocalSite:reached driver head YA a)by exact(YkU _ head(dec_clock x)y j pc Code Inside Run W NC Pc).
apply(Other pc u op NC Pc Site Fetch Call End No LocalSite).
apply(Yi3C a op);[|exact No|].
- intros[[[Ar|B]|T]|Mem];apply Rest;unfold YiUZ.
+now left.
+right;now left.
+right;right;now left.
+right;right;right;split;[exact Mem|exact(Buff x Past On ltac:(pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le;lia)Lx History a op eq_refl LocalSite Fetch No Mem)].
- intros Range;exact(YGv start a x(proj1 M)Site eq_refl(Fuel x Past On Time History a op eq_refl LocalSite Fetch(or_introl Range))).
Qed.
 
End QtC.
Module QcVL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import Qh8 QbRW Qi8 Qbii Qb5 QY QbBX Qlx Qcx Qba QaF QaM Q93 QcM QbBo Qbx Qa1 QaK Qab QJ Qaa QaI QN Qwm QG QbRX QbBY.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Lemma YiUg(head:S)bs pl rows n bo arr tx log builder msg fence first:Yao head bs pl rows n bo arr tx log builder msg fence first ->
(forall child,YF head child ->Ybg head child msg) ->forall bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,Yl3 bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head ->Yl3 bs pl rows n bo arr tx log builder msg fence first head.
Proof.
intros R Links bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(ev&rec&a&b&Fr&Lo&Gap&Stack&_&Rows&_).
exists ev,rec,a,b;exact(conj Fr(conj Lo(conj Gap(conj Stack(conj R(conj Rows(Links ev(proj1 Stack)))))))).
Qed.
Theorem YiUh input ctxt s0 k lower head bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ymg start lower ->Yhiq start lower ->reached QG.entry_call start driver head ->Yao head bs pl rows n bo arr tx log builder msg fence first ->
(forall child,YF head child ->Ybg head child msg) ->forall pre,Qbx.driver_prefix head pre ->Yam Yap pre=true ->lower<=clock pre ->Yl3 bs pl rows n bo arr tx log builder msg fence first pre.
Proof.
intros D start Awh CB At R Links pre Past On Time.
assert(Th:lower<=clock head)by(pose proof(YaE _ _ _ _(Yck head pre Past));lia).
destruct(Awh head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&Seed&_).
pose proof(YiUg head _ _ _ _ _ _ _ _ _ _ _ _ R Links _ _ _ _ _ _ _ _ _ _ _ _ Seed)as Root.
assert(C0:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YgC7 start head C0 At)as(x&y&_&Cy&Rx&Sy&Fr).
pose proof(YpC bs pl rows n bo arr tx log builder msg fence first head y(eq_sym Fr)Root)as Ly.
destruct(CB x y Rx Sy ltac:(lia)bs pl rows n bo arr tx log builder msg fence first Ly head At Fr Th)as(Fin&Oth).
apply(YpC bs pl rows n bo arr tx log builder msg fence first(dec_clock pre)pre eq_refl).
refine(YHY bs pl rows n bo arr tx log builder msg fence first head lower Mh Root Fin _ pre Past On Time).
intros s t op At' Fetch Res Run Low L.
pose proof(Yn _ _ _ _ _ _ At At')as Site.
destruct(classic(w2n op=231 \/w2n op=232))as[Sw|Nsw].
{ exact(YfJL s t(w2n op)_ _ _ _ _ _ _ _ _ _ _ _ Sw Fetch(path_mapped _ _ _ _ Mh At')L Run). }
destruct(classic(List.In(w2n op)YfJe))as[Ar|Nar].
{ exact(YfJg input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site Ar Fetch L Run). }
destruct(N.eq_dec(w2n op)92)as[E|N92].
{ exact(YfK2 input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site E Fetch L Run). }
destruct(N.eq_dec(w2n op)64)as[E|N64].
{ exact(leaf64 input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site E Fetch L Run). }
destruct(N.eq_dec(w2n op)74)as[E|N74].
{ exact(leaf74 input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site E Fetch L Run). }
destruct(N.eq_dec(w2n op)8)as[E|N8].
{ exact(leaf8 input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site E Fetch L Run). }
apply(Oth s t op At' Fetch);[|exact Res|exact Run|exact Low|exact L].
pose proof(YfJP s op Res)as R0.
apply YgC8;[exact R0| | |rewrite N2Nat.id;exact Nar|rewrite N2Nat.id;exact N92|rewrite N2Nat.id;exact N64|rewrite N2Nat.id;exact N74|rewrite N2Nat.id;exact N8];intro E;apply Nsw;apply(f_equal N.of_nat)in E;rewrite N2Nat.id in E;cbn in E;tauto.
Qed.
End QcVL.
Module QuL.
Import QkG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QaA Qh8 QbRW Qi8 QkL QiM QfL Qee Qfo Qdb QY Qav Qb0 QaJ QcW FrameIterationWork Qba QbZ Qak Qaj QaM QcM Quu Qbx Qa1 QQ QaK QbO Qje Qai Qcw QaE Qcr QJ QcOl QcPf Qkq QON Qre QRr Qaa QaI QaR QN QdC QG Qat Qaz QcN3 Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qb8G QcVL Qwm Qb5 Qdz Qhe Qm5 Qmq Qj3 QbV.
Definition YiUi {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=forall x y j,Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->Live x ->Live y ->cut<=clock y ->source_work YI YU(dec_clock x)=Some j ->YbS start x ->Ynz bs tx msg fence first x ->YbP(dec_clock x)y j ->YiEz x ->YeT x y bs tx msg fence first.
End QuL.
Module QcVM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QkL Qbkd Qb6 QY Qes Qn9 QbV Qqv QbO QjN Qzt Qac Qah Q8q Q0Y QpG QlX QHx QaR QN Qae.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Lemma YiUj(s t:S)ev rec tail l bs tx msg fence first hp more:YaM s ev rec tail ->YMY s more ->Y7 t bs tx msg fence first more ->xinv ev rec tail l t ->Ygv0 s t bs tx msg fence first ev hp ->exists X,Y7 t bs tx msg fence first X/\
(forall b len,more b len ->X b len) /\
forall h d c,Yj t ev 88=panSem.Word h ->Yj t h 0=panSem.Word d ->Yj t h 16=panSem.Word(n2w c) ->c<dimword 64 ->w2n d<scratchStart ->X d(8*c).
Proof.
intros C Old Rt(_& ((tab&keys&nodes&ord&max&size&stride&_&_&_&
(q&data&n&cap&Slot& (Data&_&Cap) &_&_&_&_&Room&_) &_) &_) &_)
(_&Vector).
assert(Small:cap<dimword 64)by(pose proof(w2n_lt q);lia).
destruct(Vector q data cap Slot Data Cap Small)as[(A&D&K)|(_&_&fresh&Post&Yes)].
- exists more;split;[exact Rt|split;[auto|]].
intros h d c Name Word Count Low Heap.
rewrite Slot in Name;injection Name as<-;rewrite Data in Word;injection Word as<-.
rewrite Cap in Count;injection Count as Eq;rewrite !N.mod_small in Eq by assumption;subst c.
apply(Old ev rec tail C ev rec(or_introl eq_refl));right;exists q,cap;auto 8.
- exists(fun b len=>more b len \/fresh b len);split.
+exact(Yij t bs tx msg fence first more fresh Rt Post).
+split;[auto|].
intros h d c Name Word Count Low Heap.
rewrite Slot in Name;injection Name as<-;rewrite Data in Word;injection Word as<-.
rewrite Cap in Count;injection Count as Eq;rewrite !N.mod_small in Eq by assumption;subst c.
now right.
Qed.
Theorem YiUk(s t:S)ev rec tail l root stack bs tx msg fence first hp:YaM s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yo s hp ->Ysk s msg ->Yr3 s bs tx msg fence first ->Yui s ->YeT s t bs tx msg fence first ->Ygv0 s t bs tx msg fence first ev hp ->rj_inv s ev rec tail l bs tx msg fence first t ->Ysk t msg/\Yr3 t bs tx msg fence first/\Yui t.
Proof.
intros C N(_& (_&Tl&_) &_)Ptr Floor(owns&R&Old)Order Move Headers(Xt& (del&Dt&DC) &Obs).
pose proof Headers as(Del&Log).
pose proof R as(h&_&_&_&H&_&_&_&_&_&MF&FH&_&_&_&_&_&_&_&Bounds).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
assert(Back:forall b len,YcJ t ev b len ->YcJ s ev b len \/w2n hp<=w2n b).
{ intros b len[D|(q&c&S0&Data&Size&Small&Heap&Len)].
- destruct(Del b len D);[left;now left|now right].
- destruct(Log q b c S0 Data Size Small)as[(A&V&Z)|(Above&_)];[left;right;exists q,c;auto 8|now right]. }
pose proof(proj1(proj1 Xt))as St.
split.
- refine(Yi1g s t ev rec tail root stack(Yi1f msg)C N Tl Floor St Obs _).
intros b len Item;destruct(Back b len Item)as[A|Fresh].
+exact(Floor ev rec tail C ev rec(or_introl eq_refl)b len A).
+unfold Yi1f;lia.
- split.
+destruct(Move owns R)as(more&Rt&Sub).
assert(P:YMY s more).
{ intros e c rest K p r I b len Item;exact(Sub b len(Old e c rest K p r I b len Item)). }
destruct(YiUj s t ev rec tail l bs tx msg fence first hp more C P Rt Xt Headers)as(X&RX&InX&Vec).
exists(fun b len=>X b len \/del b len);split.
*exact(Yij t bs tx msg fence first X del RX Dt).
*refine(Yi1g s t ev rec tail root stack(fun b len=>X b len \/del b len)C N Tl _ St Obs _).
-- intros e c rest K p r I b len Item;left;exact(InX b len(P e c rest K p r I b len Item)).
-- intros b len[D|(q&c&S0&Data&Cap&Small&Low& ->)].
++right;exact(proj1(DC ev rec(or_introl eq_refl)b len D)).
++left;exact(Vec q b c S0 Data Cap Small Low).
+refine(Yi1d s t ev rec tail root stack C N Tl Order St Obs _ _).
*intros Big q d A D Cap.
destruct(Log q d 1 A D Cap ltac:(reflexivity))as[(A0&D0&C0)|(_&Size&_)];[exact(Big q d A0 D0 C0)|lia].
*intros b len Item;destruct(Back b len Item)as[A|Fresh];[now left|right].
intros p r I a n W;pose proof(Bounds a n(Old ev rec tail C p r(or_intror I)a n W));lia.
Qed.
Theorem YiUl(start x a u y:S)root stack ev rec tail l bs tx msg fence first hp:Yl a=Yl x ->Yl y=Yl u ->clock y<=clock x ->YaM x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YuE start x ->Ysk x msg ->Yr3 x bs tx msg fence first ->Yui x ->xinv ev rec tail l a ->Yo a hp ->YeT a u bs tx msg fence first ->Ygv0 a u bs tx msg fence first ev hp ->rj_inv a ev rec tail l bs tx msg fence first u ->YuE start y/\Ysk y msg/\Yr3 y bs tx msg fence first/\Yui y.
Proof.
intros Begin End Time Chain Nest Full Floor Own Order Xa Ptr Move Headers J.
assert(C:YaM a ev rec tail).
{ destruct Chain as(E&R&Ch).
rewrite<-(f_equal(@globals 64 _)Begin:globals a=globals x)in E,R.
exact(conj E(conj R(Yie x a ev rec _(f_equal(@memory 64 _)Begin)Ch))). }
destruct(YiUk a u ev rec tail l root stack bs tx msg fence first hp C Nest Xa Ptr(Yyt x a msg Begin Floor)(YA0 x a bs tx msg fence first Begin Own)
(YEB x a Begin Order)Move Headers J)as(New&Owned&Ord).
destruct J as(Xu&_&Obs).
split.
- refine(Yi39 start x y ev rec tail l Full Chain Time _(Yhq u y root stack ev rec tail l Nest(f_equal(@Yy _)End)(f_equal(@memaddrs 64 _)End)Xu)).
intros p L;change(memory(Yl y)p=memory(Yl x)p);rewrite End,<-Begin;exact(Obs p L).
- exact(conj(Yyt u y msg End New)(conj(YA0 u y bs tx msg fence first End Owned)
(YEB u y End Ord))).
Qed.
End QcVM.
Module QcVN.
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
Import Qjt QbXd QbXg QbYP Qbki QDc QbXS QbXR QbYO QbkR Qbkf Qbkh QbXf QbhV QbhX Qee Qb6 QHf Qbhd QiA QY QT Qag Qcc Qan QaJ QZ QfQ QaF Qaj QcLA QaD QQ Qa6 QbO Qab Qai Qao QJ QaV Qac QpG Qaa Qm3 QN QdC SiteTracker QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Local Abbreviation move:= (Yi guestFn_move_ether).
Theorem YiUm input ctxt initial k main hp start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
YjO s bs tx msg fence first ev ->Yi1Y s ev ->reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped start ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "emit_transfer_log")args ->QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yo s hp ->Ygv3 s z ev l hp bs tx msg fence first.
Proof.
intros D boot Log Ample Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycu s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaN _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(YJN input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YCO h x site args At Here))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YFZ s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YR guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yac _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(Yal _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)YvW Trail))Eh)as Ex.
destruct En as(vs&_&L&_).
assert(Fn:FLOOKUP Yh(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yi guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Ygun input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YCO h x site args At Here))as Rel.
destruct(Prefix _(or_introl(or_introl eq_refl)))as(Tables&Cov&_).
destruct(Cov hp Hp)as(cursor&Ptr&Grow&_).
assert(Big:Yj s l 16<>panSem.Word(n2w 1)).
{ pose proof Packet as(tab&keys&nodes&ord&oc&size&stride&_&_&_&
(q&data&count&cap&S& (V0&V8&V16) &_) &_).
rewrite Slot in S;injection S as<-;exact(Ample l data Slot V0). }
destruct(Ygv5 input ctxt initial k s y z ev rec l v bs pl rows n bo arr tx log builder msg fence first cursor
D M0(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))Fr Ev Ex Packet Slot Header After
Log Big(fun owns Rt=>Ya4 x y _ _ _ _ _ eq_refl owns(proj1(Rel owns Rt)))
(proj1(Yel x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables))Ptr Call)as(SlotT&Origin).
split;[exact SlotT|].
intros data cap Data Size Small.
destruct(Origin data cap Data Size Small)as[Prev|(Above&Rest)];[now left|right;split;[lia|exact Rest]].
Qed.
Theorem YiUn input ctxt initial k main hp start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
YjO s bs tx msg fence first ev ->Yi1Y s ev ->reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped start ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "emit_transfer_log")args ->QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yo s hp ->Ygv8 s ev l hp bs tx msg fence first z.
Proof.
intros D boot Log Ample Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycu s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaN _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(YCO h x site args At Here)as Path.
pose proof(YJN input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path)as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YFZ s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(top&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
assert(hp=top)by(unfold Yo in Hp;rewrite Ptr in Hp;now injection Hp);subst top.
pose proof(YgR9 s ev rec bs tx msg fence first hp Fr Packet Log Hp Hi ltac:(lia)ltac:(lia))as Seed.
assert(Pre:YgRd s x ev tx msg).
{ split;[exact(proj1(proj2(Prefix _(or_introl(or_introl eq_refl)))))|].
intros tab Pub p Cell.
destruct(YgRm s ev rec l hp tab p Packet Fr Hp Slot Pub Cell)as[Watch|(base&len&Seg&Cell0)].
- exact(proj2(proj2(Prefix p Watch))).
- exact(Y0g input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path base len Seg p Cell0). }
destruct(YgRf input ctxt initial k s h x z hp ev rec bs pl rows n bo arr tx log builder msg fence first site args body ls rt v
D(Yn _ _ _ _ _ _ Sys Hit)Fr Eh Hp ltac:(lia)ltac:(lia)Packet Seed Header(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor)
(proj1(Prefix _(or_introl(or_introl eq_refl))))At Here En Call Pre)as(_&_&Keep).
split;[|split].
- destruct Packet as(tab&keys&nodes&ord&max&size&stride&Pub&_).
exact(Keep tab Pub _(or_intror(or_introl eq_refl))).
- intros base len(d&keys&nodes&ord&c&S0&K&N&O&C&Rest).
destruct Packet as(tab&ok&on&oo&oc&size&stride&Pub&_& (_&_&_&_&Roof) &_).
assert(Sz:Yj z ev 136=Word tab)by exact(eq_trans(Keep tab Pub _(or_intror(or_introl eq_refl)))Pub).
rewrite Sz in S0;injection S0 as<-.
assert(Copy:forall i,i<=80 ->Yj z tab i=Yj s tab i).
{ intros i Small;apply(Keep tab Pub);right;right;left.
rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
rewrite Copy in K,N,O,C by lia.
left;exists tab,keys,nodes,ord,c;auto 8.
- exact(YiUm input ctxt initial k main hp start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Log Ample Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp).
Qed.
Theorem YiUo input ctxt initial k main cursor start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
YjO s bs tx msg fence first ev ->Yi1Y s ev ->reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped start ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yo s cursor ->Ygv8 s ev l cursor bs tx msg fence first z.
Proof.
intros D boot Log Ample Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycu s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaN _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:Yb8 s x bs tx msg fence first).
{ refine(YgU4 h x site args(fun u=>Yb8 s u bs tx msg fence first)Mh _ _ _ At Here).
- intros u w Data Dm By Pre owns Rt.
refine(Yi0 u w bs tx msg fence first owns(Pre owns Rt)Dm By _ _).
+intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path owns Rt.
exact(proj1(Ygun input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path owns Rt)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(YJN input ctxt initial k main start h u s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YCO h u q argv A C))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YFZ s u ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YR guestAst _ initial D)).
pose proof(Yac _ _ _ _ A)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Trail C Ent)as Into.
pose proof(eq_trans(proj2(Yal _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)YvW Trail))Eh)as Ex.
destruct Ent as(vs&_&L&_).
assert(Fn:FLOOKUP Yh(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yi guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>set(y:=st)in*end.
exact(Ygpu input ctxt initial k s y w ev rec bs tx msg fence first val D M0(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))Fr Ex Packet Log Header(YeO s u y _ _ _ _ _ Pre(Ya4 u y _ _ _ _ _ eq_refl))R). }
destruct(Yi3E input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log(fun h' mid H E Path=>Y0g input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(cursor=hp)by(unfold Yo in Hp;rewrite Ptr in Hp;now injection Hp);subst cursor.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
refine(YgvC s h x z l ev rec tail bs tx msg fence first hp site args body ls rt v
Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call Slot Prev _).
refine(YgU4 h x site args(fun u=>Ygv3 s u ev l hp bs tx msg fence first)Mh _ _ _ At Here).
- intros u w Data Dm By Pre.
refine(Ygv4 s u w ev l hp bs tx msg fence first Pre _ _).
+unfold YgRB,Yj;rewrite(f_equal fst Data:memory w=memory u);auto.
+intros owns Rt;refine(Yi0 u w bs tx msg fence first owns Rt Dm By _ _).
*intros name _;now rewrite(f_equal snd Data:globals w=globals u).
*intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path.
pose proof(YJN input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path)as Prefix.
destruct(YFZ s mid ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as(Pub&Fields).
split;[exact(eq_trans Pub Slot)|].
intros data cap Data Size Small;rewrite(Fields l Slot)in Data,Size by(cbn;auto);now left.
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
refine(YiUm input ctxt initial k main hp start s h q argv u p ls0 rt0 val w root stack ev rec tail l
bs pl rows n bo arr tx log builder msg fence first a b lower D Log Ample Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq A C Ent R _ Ptr).
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ A)C Ent)as Into.
pose proof(Yn _ _ _ _ _ _ Hit Into)as Path.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Path))as Cut;rewrite R in Cut;exact Cut.
Qed.
End QcVN.
Module QcVO.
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
Import Qjt Qbkd Qbkm Qbkp Qbkh Qee QHf Qb5 Qfa Qes QaJ QbV QbK Qaj QcLA QaD Qqv QjB Qrs QQ QbO Qab Qai QJ QpG QcVN QeN QN QdC QG Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiUp input ctxt s0 k(s t:S)ev rec lower bs pl rows n bo arr tx log builder msg fence first root stack tail l hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->evaluate(YA,s)=(None,t) ->lower<=clock t ->Yf4 s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->YcB bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yu3 s ev rec ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YaM s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yo s hp ->Yad s ev ->Ycr s bs tx msg fence first((ev,rec)::tail) ->YjO s bs tx msg fence first ev ->Yui s ->Ygv0 s t bs tx msg fence first ev hp/\rj_inv s ev rec tail l bs tx msg fence first t.
Proof.
intros D start U P Site Fetch Run Time(Floor&Order&Handles)Links Target Journal(rt&sk&rest&ll&bs0&pl0&rows0&n0&bo0&arr0&tx0&lg&tag&old&f&low&a&b&
(_&_& (Startup&_&Access&_) &_) &_& (R0&Reads&Fields&Linked) &_)Before After Chain Nest X Hp Buf C Log O.
pose proof(proj1(proj1 Handles))as Tables.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct R0 as(_&_&_&_&_&_&_&_&_&_&_&_&Bs0&Ts0&_).
rewrite Bs in Bs0;injection Bs0 as<-.
rewrite Ts in Ts0;injection Ts0 as<-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(B:Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s).
{ exact(conj Nest(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj Startup(conj Tables(conj Access Links)))Handles))). }
assert(Init:Ybv s bs pl rows n bo arr tx log builder msg fence first)by
exact(conj Tables(conj Reads(conj Fields Linked))).
assert(Cut:lower<=clock(snd(evaluate(YA,s))))by(rewrite Run;exact Time).
pose proof(proj1(O ev rec tail Chain))as Big.
split.
2:{ exact(proj1(Yi3H input ctxt s0 k YA s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Site U P Ms(reached_root _ _)Fetch B Target Order Floor Cut Init Journal Log Buf(proj1(Yi1a s ev rec tail l O Chain X))t Run)). }
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof X as(Live& (Packet&_) &_&Slot).
refine(YgvA s ev l hp bs tx msg fence first t Slot _).
refine(YgvJ s ev rec l hp bs tx msg fence first YA s t lower
Ms(proj1 Live) (reached_root _ _)Fetch Fr Gap(YcE s ev rec Live)Slot Packet Cut _ Run).
intros h site name args x body ls ret v z Hit Eq Name At Here Pre En Call Bound.
change(List.In name(List.map strlit["warm_address";"is_account_alive";"get_account";"move_ether"] ++
[strlit "emit_transfer_log";strlit "htab_set"]))%list in Name.
apply in_app_or in Name as[Prefix|[<-|[<-|[]]]].
- exact(YgvG input ctxt s0 k YA s hp s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Site U P Ms(reached_root _ _)Fetch B Target Floor Order Cut Init Journal h site name args x body ls ret v z Hit Eq Prefix At Here En Call Bound Pre).
- exact(YiUn input ctxt s0 k YA hp s s h site args x body ls ret v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Log Big Site U P Before After Ms(reached_root _ _)Fetch B Target Order Floor Cut Init Journal Hit Eq At Here En Call Bound Hp).
- exact(YiUo input ctxt s0 k YA hp s s h site args x body ls ret v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Log Big Site U P Before After Ms(reached_root _ _)Fetch B Target Order Floor Cut Init Journal Hit Eq At Here En Call Bound Hp).
Qed.
End QcVO.
Module QcVP.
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
Import list.
Import Qbe QbUj QbHn QiA QyR Qe0 QY QT Q9f Qfa Qvl QZ Qap QaG QbU QFy QbNM Qh2 QaU Qgv Qor QUH Qbn QpQ QbNL QjX QrR QcK0 Qyw QQ QbS Qfb Qab Q4s QdT Qao QJ Qah QhC QN SiteTracker QkJ Qaz Qbv QcJy Qam.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Definition YiUq(ev p:word 64):=forall i,List.In i[64;72;96;192] ->p<>(ev+n2w i)%w.
Definition store_scratch {F}(s:state 64 F)ev rec l(x:state 64 F):=qbb s ev rec x/\placeP x ev rec l/\
forall p,YlY ev rec p ->w2n rec<=w2n p ->YiUq ev p ->cellP s ev rec p(memory s p) ->cellP x ev rec p(memory s p).
Lemma YiUr {F}(s x z:state 64 F)ev rec l:YH ev ->w2n rec+104<=w2n ev ->store_scratch s ev rec l x ->qbb s ev rec z ->
(forall p,w2n rec<=w2n p ->YiUq ev p ->memory z p=memory x p) ->store_scratch s ev rec l z.
Proof.
intros Fr Gap(_& (_&Bank&Handle) &Cells)Q Keep.
pose proof(proj1(proj1 Q))as St.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Symbol:forall i,List.In i[8;88;232] ->Yj z ev i=Yj x ev i).
{ intros i K;unfold Yj;apply Keep.
- rewrite Off by(cbn in K;intuition lia);cbn in K;intuition lia.
- intros j J Eq;apply(f_equal(@w2n 64))in Eq.
rewrite !Off in Eq by(cbn in K,J;intuition lia);cbn in K,J;intuition lia. }
split;[exact Q|];split.
- split;[exact St|];split.
+intros base cap B C;rewrite Symbol in B,C by(cbn;auto);exact(Bank base cap B C).
+rewrite Symbol by(cbn;auto);exact Handle.
- intros p Cl Hi Clear Init.
destruct(Cells p Cl Hi Clear Init)as(_&Away&Eq).
split;[exact St|split].
+intros base cap B C;rewrite Symbol in B,C by(cbn;auto);exact(Away base cap B C).
+exact(eq_trans(Keep p Hi Clear)Eq).
Qed.
Lemma YiUs {F}(s x z:state 64 F)ev rec l:YH ev ->w2n rec+104<=w2n ev ->store_scratch s ev rec l x ->
(forall k,List.In k QFy.frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall p,w2n rec<=w2n p ->memory z p=memory x p) ->store_scratch s ev rec l z.
Proof.
intros Fr Gap X Keys Words.
exact(YiUr s x z ev rec l Fr Gap X(YCh s x z ev rec Fr Gap Keys Words(proj1(proj1 X))(proj2(proj1 X)))
(fun p H _=>Words p H)).
Qed.
Lemma YiUt {F}(s t o:state 64 F)ev rec stmt r writers l:Yj9 refund96(YFs writers)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
(forall site f args,writers f=true ->YN site f args ->Yhn stmt s(store_scratch o ev rec l)site f args) ->store_scratch o ev rec l s ->evaluate(stmt,s)=(r,t) ->YaX r ->store_scratch o ev rec l t.
Proof.
intros Check M Fr Gap W Qs Run Flow.
set(Q:=store_scratch o ev rec l).
assert(Data:forall x y,Yy y=Yy x ->Q x ->Q y).
{ intros x y Eq(B&Pl&Cells).
split;[exact(Ypi o x y ev rec Eq B)|split;[exact(placeP_data x y ev rec l Eq Pl)|]].
intros p Cl Hi Clear Init;exact(cellP_data x y ev rec p _ Eq(Cells p Cl Hi Clear Init)). }
assert(Transfer:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y E _ _;exact(Data x y E)).
assert(Calls:forall site f args,YEP(YFs writers)f=true ->YN site f args ->Yhn stmt s Q site f args).
{ intros site f args B Here.
apply orb_true_iff in B as[Ar|B].
{ apply Ytu;exact(reader_invocation stmt s Q f Ar Transfer M site args Here). }
unfold YFs in B;rewrite !Bool.orb_true_iff in B;destruct B as[[[[Se|Lt]|Cg]|Cr]|Wg].
- apply Ytu;intros x b ls rt r0 z At(Ix&Ptr)En Body Fl.
split;[exact(YVV stmt s o ev rec site f args M Fr Gap Se Here x b ls rt r0 z At Ix En Body Fl)|].
destruct Ptr as(Pl&Cells).
split;[exact(Y3R stmt s ev rec l M Fr Gap site f args Se Here x b ls rt r0 z At Pl En Body Fl)|].
intros p Cl Hi Clear Init.
exact(YCq stmt s ev rec p _ M Fr Gap Cl site f args Se Here x b ls rt r0 z At(Cells p Cl Hi Clear Init)En Body Fl).
- apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply Ytu;exact(reader_invocation stmt s Q(strlit "u256_lt")Al Transfer M site args Here).
- apply bool_decide_spec in Cg;subst f;apply Ytu;intros x b ls rt r0 z At(Ix&Ptr)En Body Fl.
refine(YiUr o x z ev rec l Fr Gap(conj Ix Ptr) (YfzT stmt s o ev rec site args M Fr Gap Here x b ls rt r0 z At Ix En Body Fl)_).
intros addr _ Clear.
assert(Away:forall i,List.In i[64;72;192] ->addr<>(ev+n2w i)%w)by(intros i I;apply Clear;cbn in I|-*;tauto).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct En as(vs&_&Look&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)QUH.charge_lookup Look)as ->.
pose proof(proj1(proj1(proj1(proj1 Ix))))as Ev.
exact(YGH(set_locals ls(dec_clock x))z ev _ YbNz r0(proj1 Mx)Ev(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))(proj2(proj2 state_charge_writes_checked))charge_cw Body _ Away).
- apply bool_decide_spec in Cr;subst f;apply Ytu;intros x b ls rt r0 z At(Ix&Ptr)En Body Fl.
refine(YiUr o x z ev rec l Fr Gap(conj Ix Ptr) (YfzF stmt s o ev rec site args M Fr Gap Here x b ls rt r0 z At Ix En Body Fl)_).
intros addr _ Clear.
assert(Away:forall i,List.In i[64;72;192] ->addr<>(ev+n2w i)%w)by(intros i I;apply Clear;cbn in I|-*;tauto).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct En as(vs&_&Look&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)QUH.YfZd Look)as ->.
pose proof(proj1(proj1(proj1(proj1 Ix))))as Ev.
exact(YGH(set_locals ls(dec_clock x))z ev _[strlit "min"]r0(proj1 Mx)Ev(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))(proj2(proj2 credit_writes_checked))credit_cw Body _ Away).
- exact(W site f args Wg Here). }
refine(YevR stmt s Q Data(fun p=>refund96 p||arithmetic_read_only(arithmetic_reader 5)p)_ _ Calls stmt Check s r t(lr0 _ _)Qs Run Flow).
intros q Kind x r0 z Route Ix Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ exact(Data x z(Ydq _(YbV 5)q Read x z r0(proj1 Mx)Body)Ix). }
unfold refund96 in Sp;destruct q;try discriminate Sp.
refine(YiUr o x z ev rec l Fr Gap Ix(proj1(YhzN x z o ev rec _ _ r0(ev+n2w 112)%w(or_introl eq_refl)Sp Fr Gap(proj1 Ix)Body Fl))_).
intros addr _ Clear.
pose proof(proj1(proj1(proj1(proj1(proj1 Ix)))))as Ev.
lazymatch type of Body with evaluate(panLang.Store ?a ?e,x)=_=>pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try(injection E as<- <-;cbn in Fl;contradiction)end.
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Fl;contradiction).
injection E as<- _.
destruct(YAq _ _ _ x ev dst v Sp Ev A V)as(i&wv&In& -> & ->).
apply(proj2(proj2(YbK _ _ _ _ _ _ A V Body))).
apply Clear;cbn in In|-*;tauto.
Qed.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Theorem YiUu {F}(s h t:state 64 F)ev rec kb bs lower r l:mapped h ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n(YE bs)+52<=scratchStart ->
(forall p u,reached opcode h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yhza s h ev rec lower ->store_scratch s ev rec l h ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->store_scratch s ev rec l t.
Proof.
intros M Fr Gap Kb Fit Fits All Frames Live Run Good Time.
refine(YiUt h t s ev rec _ r YhzK l store_checked M Fr Gap _ Live Run _).
2:{ destruct r;[exact Good|contradiction]. }
intros site f args Ch Here.
unfold YhzK in Ch;apply orb_true_iff in Ch as[Ch|Ch].
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(W&Ptr)En Body Flow.
pose proof(YcE x ev rec(proj1(proj1 W)))as Floor.
destruct(Ywr guestFn_op_sstore h x z site args b ls rt o kb
ltac:(unfold YFz;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
refine(YiUs s x z ev rec l Fr Gap(conj W Ptr)_ _);[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit(N.le_trans _ _ _ Floor A)))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At(W&Ptr)En Body Flow.
pose proof(YcE x ev rec(proj1(proj1 W)))as Floor.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeH f=true)by(destruct Ch as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
destruct Ch as[->|Writers].
+pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YJB)as ->.
pose proof(All _ _(Yac _ _ _ _ At))as K.
destruct(YKi(set_locals ls(dec_clock x))z v(YE bs)C K
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia)Body)as(G&_&_&_&Words&_).
refine(YiUs s x z ev rec l Fr Gap(conj W Ptr)_ _);[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits(N.le_trans _ _ _ Floor A)))).
+pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Enter.
pose proof(Ya6 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
assert(In:List.In f YgLC)by(unfold YgLC;cbn[List.map List.In];intuition congruence).
destruct(Frames site f args x b ls rt v z In At Here W En Body ltac:(lia))as(G&Words).
exact(YiUs s x z ev rec l Fr Gap(conj W Ptr)G Words).
Qed.
End QcVP.
Module QcVQ.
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
Import QkL QbXw Qc7M QO6 QT Qko QLY Qgq Qfa Qes QaJ QZ Qap QfQ QbK Qaj Qwo QCC QaU Qgv QrR QcK0 QdE QQ QbS QbO Qs5 Qab Qai QJ Qac Qah QcK8 QcKT QcQ1 QcK6 QcK7 QcVP QUV QeN Qkk Qaa QN Qaq QG Qaz Qbv Qqu.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Theorem YiUv input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l aa ak:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->Yw2 lower s ev rec ->nested_frames root stack((ev,rec)::tail) ->Yad s ev ->Ycr s bs tx msg fence first((ev,rec)::tail) ->YeT s t bs tx msg fence first ->Yhzv start lower s ev rec msg ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall base len,Yev s p base len ->forall watch,YB base len watch ->Yi01 s lower ev rec msg watch) ->xinv ev rec tail l t/\Yd1 s t ev rec/\
(forall p,Yed s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Site Fetch Run X Fr Gap L U P Time Memory Nest Buf C Move Tables Extra.
pose proof X as(St& (Act&_) &Place).
pose proof(Yhzn input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log builder msg fence first aa ak D Site St Fr L Memory)as Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as(hp&old&fresh&warm&Hp&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
destruct(Yfw input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as(Left&Right).
change(w2n hp<=scratchStart)in Lim.
assert(Handler:forall h y r,reached YA s(Yi guestFn_op_sstore)h ->Yl h=Yl s ->evaluate(Yi guestFn_op_sstore,h)=(r,y) ->Yaf r ->store_scratch s ev rec l y).
{ intros h z r At E Body Flow.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Body)as Bound.
assert(All:forall p u,reached(Yi guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u Here;pose proof(Yn _ _ _ _ _ _ At Here)as Path.
destruct(Ylm input ctxt s0 k s p u D Site Path)as(b&Hb&Sk).
rewrite(YBN s u _(proj1 Ms)Path),Bs in Hb;injection Hb as<-;exact Sk. }
assert(K:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal(@globals _ _)E:globals h=globals s)).
refine(YiUu s h z ev rec kb bs lower r l Mh Fr Gap K ltac:(lia)ltac:(lia)All(Frames h At E)_ Body Flow ltac:(lia)).
split;[exact(Yg6 s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))|].
split;[exact(placeP_data s h ev rec l(f_equal(@Yy _)E)(conj St Place))|].
intros p _ _ _ Cell;exact(cellP_data s h ev rec p _(f_equal(@Yy _)E)Cell). }
destruct(YhzZ s t ev rec Fetch Ms Fr Gap St Buf(fun h At E _ _ y r Body Flow=>proj1(Handler h y r At E Body Flow))Run)as((_&Obs) &_).
pose proof(Yi1B s t ev rec l 85 _ _ sstore_route sstore_fn Fetch Ms Fr Gap(fun h y r At E Body Flow=>proj1(proj2(Handler h y r At E Body Flow)))Run)as Post.
assert(Keep:forall p,Yed s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
{ intros addr A High.
destruct(YEw s root stack ev rec tail l hp Nest X Hp Lim addr A High)as(Clear&Hand&_&Above&Live).
assert(Safe:YiUq ev addr).
{ intros i I Eq;apply(f_equal(@w2n 64))in Eq.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros j J;apply Yq;change(dimword 64)with 18446744073709551616;lia).
rewrite Off in Eq by(cbn in I;intuition lia).
destruct(YyH s ev rec hp addr(YeM s ev rec Act)Fr Hp A)as[Low|[Mid|[->| ->]]];rewrite ?Off in Eq by lia;cbn in I;intuition lia. }
refine(YhzG YA s s t ev rec 85 _ _ _ sstore_route sstore_fn(reached_root _ _)Fetch Ms Fr Gap(YcE s ev rec St)Hand _ Run).
intros h y r At E Body Flow;exact(proj2(proj2(Handler h y r At E Body Flow))addr Clear Above Safe Live). }
assert(Heap:forall p r,List.In(p,r)((ev,rec)::tail) ->forall base len,Yev s p base len ->forall addr,YB base len addr ->memory t addr=memory s addr).
{ intros p r Member base len Seg addr Cell.
refine(YiHS input ctxt s0 k s t ev rec tail lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Site Fetch Run Time St Buf Fr Gap L C Memory p r Member base len Seg addr Cell _).
refine(Yhzy input ctxt s0 k lower s ev rec msg addr D Site U P _(Yi02 start s lower ev rec msg addr Tables(Extra p r Member base len Seg addr Cell))).
rewrite Run;exact Time. }
pose proof(YhZe s t root stack ev rec tail l bs tx msg fence first hp Ms Run Nest Hp
X C Move Heap Post Obs Keep)as(New&_).
exact(conj New(conj Obs Keep)).
Qed.
End QcVQ.
Module QcVR.
Import Qr8 QDN QiI QcJr Qas.
Import QjX QcKW QT Qao SiteTracker.
Import QcK9 QcVM QcVO QpG Qtv Quz Qku QnR QjN Qh8 Qrs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import BBCopy Qee Qb6 QaJ Qba QbV QaF QbK Qaj Qbx Qa1 QQ QaK QbO Qab Qai QJ Qac QcKH Qkq Qiu Qsu QeX QcKi Qq0 QcVQ QcK8 Qmq QcKk Qtf Qj3 QkG QcPy QcL0 QeN Qkk QaR QN Qaq QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiUw input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->YqA start lower ->
(forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->lower<=clock x ->Live x ->forall a,Yl a=Yl x ->receipt_journal a bs pl rows n bo arr tx log builder msg fence first) ->
(forall x,Live x ->exists owns,Y7 x bs tx msg fence first owns/\Yi5 head msg owns) ->YiHU start head lower bs tx msg fence first(payment_history Live head)pl rows n bo arr log builder ->let Aux:=fun x=>Ynz bs tx msg fence first x/\YoC head bs msg x in
YiLd start head lower bs tx msg fence first Live Aux.
Proof.
intros D start U P At Sites RootAt Heap Edges Aux x y j Past On Run Next Lx H Ly Cut W Bank Full Floor Own Res Logs(Keys&Targets)pc u b a Pc Site Fetch Other Body End Here Bound NC EndFull No Writer Move Copy root stack ev rec tail l Nest Chain X Buf Order.
pose proof(history_next Live head x y H Past On Run Lx(fun _=>Ly))as Hy.
assert(Test:YiHL a b).
{ split;[split;[exact No|unfold Yi0f;tauto]|exact Writer]. }
pose proof(Edges x y j Past On Run Next(conj Lx H)(conj Ly Hy)Cut W Bank Keys Targets
pc u b(conj NC(conj Pc EndFull))Here Fetch Test Body ev rec tail Chain)as StoreCalls.
pose proof(YBr(dec_clock x)y j pc b Pc Fetch No Writer)as AS.
destruct(Yxv _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
assert(NCp:~(List.In(w2n b)[55;57;62;94;82;83] /\Yd9(dec_clock x)))by(intros[I _];contradiction).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 X)as Entry.
assert(TimeX:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock y<=clock x-1)in Tk;lia).
destruct(RootAt x Past On TimeX Lx a eq_refl)as(Tables&FloorR&LeftJ&RightJ&ActWarm&IxLive&CallerLinks&Jname&Jcap).
destruct(Heap x Lx)as(owns&RuntimeAtX&RootQuery).
assert(Target:Yk0 bs tx msg fence first x ev).
{ destruct(classic(YsX x ev rec tail))as[Saved|Missing].
- exact(Yt5 x bs tx msg fence first ev rec tail Chain Keys Saved).
- refine(Yuj head x bs tx msg fence first ev owns RootQuery RuntimeAtX _).
exact(Yuk head bs msg x ev rec tail Targets Chain Missing). }
pose proof ActWarm as(e&r&aa&ak&_&_&_&L).
pose proof L as((E&R&_) &T&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YF in E,A;rewrite A in E;injection E as<-.
pose proof(proj1(proj1 X))as(_&R0&_).
rewrite R0 in R;injection R as<-.
assert(Eq:Yl a=Yl x)by reflexivity.
assert(C:Ycr a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(region&Rt&All).
exists region;split;[exact(Ya4 x a bs tx msg fence first Eq region Rt)|].
intros p rr I base len Item;apply(All p rr I base len).
change(Yev(Yl x)p base len);rewrite<-Eq;exact Item. }
assert(Ba:Yad a ev)by(change(Yad(Yl a)ev);rewrite Eq;exact Buf).
split.
2:{ intro Byte.
pose proof(proj1(proj2(proj2 Sites)))as Destruct.
pose proof(Destruct head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body EndFull Fetch Byte ev rec Entry Fr Gap)as Fields255.
assert(Fa:eval a Yaq=Some(ValWord(n2w 255)))by(rewrite Fetch;unfold w2w;now rewrite Byte).
pose proof(Ylc input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first
D Site(Yic a _ _ _ _ _ _ _ _ _ _ _ _ Tables IxLive))as CallLayout.
pose proof(YpC bs pl rows n bo arr tx log builder msg fence first a(dec_clock x)eq_refl ActWarm)as Ax.
destruct(YWi x pc ev rec bs pl rows n bo arr tx log builder msg fence first Ax Entry)as(_&Links&W1&W2).
pose proof Tables as(hp&_&_&_&Ptr&_).
assert(Ca:YaM a ev rec tail).
{ destruct Chain as(Ev&Cur&Ch);exact(conj Ev(conj Cur(Yie x a ev rec _ eq_refl Ch))). }
destruct(YiUp input ctxt s0 k a u ev rec lower bs pl rows n bo arr tx log builder msg fence first root stack tail l hp
D U P Site Fa Body Bound CallLayout Links(YfP bs tx msg fence first x a ev eq_refl Target)Jname Fields255 LeftJ RightJ Ca Nest X Ptr Ba C(YsI x a bs tx msg fence first ev Eq(Logs ev rec tail Chain ev rec(or_introl eq_refl)))
(YEB x a Eq Order))as(Headers&J).
refine(YiUl start x a u y root stack ev rec tail l bs tx msg fence first hp Eq End _
Chain Nest Full Floor Own Order X Ptr Move Headers J).
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock y<=clock x-1)in Tk;lia. }
intro WriteOp.
destruct(StoreCalls WriteOp)as(Source&Protect).
pose proof(Protect C)as Clear.
pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Sites))))))as Writes.
pose proof(Writes head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body EndFull Fetch WriteOp ev rec Entry Fr Gap)as Cells.
assert(Fa:eval a Yaq=Some(ValWord(n2w 85)))by(rewrite Fetch;unfold w2w;now rewrite WriteOp).
pose proof(Yi2N input ctxt s0 k lower a ev rec bs pl rows n bo arr tx log builder msg fence first(write_guard a bs tx msg fence first((ev,rec)::tail))D Site(proj1(proj1 Entry))ActWarm IxLive(YfP bs tx msg fence first x a ev eq_refl Target)U P(path_mapped _ _ _ _ M Site)FloorR LeftJ RightJ(Yi2o input ctxt s0 k lower a ev rec bs pl rows n bo arr tx log builder msg fence first(write_guard a bs tx msg fence first((ev,rec)::tail))D Site(proj1(proj1 Entry))ActWarm IxLive CallerLinks(YfP bs tx msg fence first x a ev eq_refl Target)U P(path_mapped _ _ _ _ M Site)Jname ltac:(rewrite Body;exact Bound)Source))as Duties.
refine(YiUv input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l aa ak
D Site Fa Body X Fr Gap(proj2 L)U P Bound Cells Nest Ba C Move(Yi2D input ctxt s0 k lower a ev rec msg D Site U P ltac:(rewrite Body;exact Bound)
(path_mapped _ _ _ _ M Site) (Yi2M start lower a ev rec bs pl rows n bo arr tx log builder msg fence first(write_guard a bs tx msg fence first((ev,rec)::tail))Duties))_).
intros p r I base len Rel watch Cell.
refine(Yi06 a lower ev rec msg watch(Yi04 input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first((ev,rec)::tail)D Site ActWarm(proj1 Source)C Clear p r I base len Rel watch Cell)_ _).
2:{ intros h AtH EqH site args x' body ls rt v z Lex Call Q En Run' Time'.
apply(proj2(proj2(Duties h AtH EqH)site args x' body ls rt v z Lex Call Q En Run' Time')watch).
intros kb Kb Pass prior address lo items Guard Rows.
pose proof(Guard C p r I base len Rel)as Away.
destruct C as(owns0&RT&Above).
destruct(Above p r I base len Rel)as(Own0&High).
exists(Y86 base len),base,len,prior,address,lo,items.
split.
- apply Pass;refine(YdY a bs tx msg fence first owns0 _ _ RT).
intros b0 n0(-> & ->);exact Own0.
- refine(conj(conj eq_refl eq_refl)(conj High(conj Cell(conj Away _)))).
exact(YcN x' (set_locals ls(dec_clock x'))bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
LeftJ RightJ eq_refl Rows). }
intros h AtH EqH site args x' body ls rt v z Lex Call En Run' Time'.
pose proof(YfP bs tx msg fence first x a ev eq_refl Target)as Ta.
destruct(Yi2J input ctxt s0 k a h ev bs pl rows n bo arr tx log builder msg fence first
D Site AtH EqH(proj1(proj1 Entry))ActWarm IxLive Ta(proj1 Source))as(_&kb&cm&target&_&_&Kb&_&_&PtrH&CellH&_).
exact(proj2(Yi2n input ctxt s0 k lower a ev bs pl rows n bo arr tx log builder msg fence first(write_guard a bs tx msg fence first((ev,rec)::tail))D Site(proj1(proj1 Entry))ActWarm IxLive CallerLinks Ta U P ltac:(rewrite Body;exact Bound)
(path_mapped _ _ _ _ M Site)Jname Source
h AtH EqH kb cm target Kb PtrH CellH site(strlit "get_storage")args x' body ls rt v z(or_intror(or_intror eq_refl))Lex Call En Run' Time')eq_refl watch).
Qed.
End QcVR.
Module QcVS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh8 QGo Qb6 QaJ Qba QbV QaF QbK Qbx Qa1 Qai QJ Qac Qfm QcL3 QcKV Qq0 QcKU QeN Qkk QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiUx input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->lower<=clock x ->Live x ->forall a,Yl a=Yl x ->Yl3 bs pl rows n bo arr tx log builder msg fence first a) ->Yi1H start head lower bs pl rows n bo arr tx log builder msg fence first Live ->YiLb start head lower bs tx msg fence first Live(fun v=>v=84).
Proof.
intros D start U P Tables LoadAt x Prefix On TimeX LiveX a u op Eq Site Fetch Run Time Move Copy
root stack ev rec tail l Nest Chain Res X Buf Byte.
destruct(Tables x Prefix On TimeX LiveX a Eq)as(e&r&aa&ak&Fr&_&Gap&L).
pose proof L as((E&R&_) &T&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YF in E,A;rewrite A in E;injection E as<-.
pose proof(proj1(proj1 X))as(_&R0&_).
rewrite R0 in R;injection R as<-.
unfold w2w in Fetch;change(w2n op=84)in Byte;rewrite Byte in Fetch.
assert(C:Ycr a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns&Rt&All).
exists owns;split;[exact(Ya4 x a bs tx msg fence first Eq owns Rt)|].
intros p rr I b len Item;apply(All p rr I b len).
change(Yev(Yl x)p b len);rewrite<-Eq;exact Item. }
assert(Ba:Yad a ev)by(change(Yad(Yl a)ev);rewrite Eq;exact Buf).
destruct(LoadAt x Prefix On TimeX LiveX a u Eq Site Fetch Run Time ev rec tail Chain C)as(Owner&Apart).
destruct(Yi2u input ctxt s0 k a ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D Site(proj2 L)Owner)as(Head&Recipient).
refine(Yi1E input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l aa ak
D Site Fetch Run X Fr Gap(proj2 L)U P Time Head Nest Ba C Move _).
refine(Yi1G input ctxt s0 k lower a ev rec tail bs pl rows n bo arr tx log builder msg fence first aa ak
D Site U P _(proj1 X)Fr(proj2 L)_ Recipient C Apart).
- rewrite Run;exact Time.
- intros kb K.
destruct(Ymz input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first kb D Site Owner K)as(_&ws&item&_&Work&_&_&_&Pre&Sep).
exists ws,item;exact(conj Work(conj Sep(YcK a(Yl a)ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Pre))).
Qed.
End QcVS.
Module QcVT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qwk Qei Qbe Qwd QbHn QbSV QbHq QbHp QJb QbBg QT Qj2 Qfa Qb0 FirstDirectRows QGZ QAS QGc QaJ QZ Qap QFy QaD QaU QtV Qor QQ Qa6 QB2 Qbk QhC QaI QN SiteTracker Qaz Quh Qbv Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
 
Lemma YiUy {F}(h x z:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->YdA h x ev rec ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall a,scratchStart<=w2n a ->memory z a=memory x a) ->YdA h z ev rec.
Proof.
intros Fr Gap(Live&Obs)Keys Words.
pose proof(YcE x ev rec Live)as Lo.
split;[exact(YJy x z ev rec Fr Gap Keys(fun a A=>Words a(N.le_trans _ _ _ Lo A))Live)|].
intros a A;rewrite Words;[exact(Obs a A)|].
pose proof(YcE x ev rec Live)as Floor.
destruct A as[[(off&Small& ->)|Hi]_];[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia.
Qed.
Theorem YiUz {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb r:mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YEM ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->Yaz h ev rec ->evaluate(Yi guestFn_op_tstore,h)=(r,t) ->Yaf r ->YdA h t ev rec.
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Live Run Good.
refine(YfJh(Yi guestFn_op_tstore)h(fun x=>YdA h x ev rec)
(fun x y H _ _ W=>Yrp h x y ev rec H W)YKE _ M tstore_checked r t(conj Live(fun _ _=>eq_refl))Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YKE in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yzi f=true \/f=strlit "charge_gas").
{ unfold Ytd in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcH f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Ytu;intros x b ls rt o z At Bank En Body Flow.
exact(Ykf _ h h ev rec site f args M Fr Gap Stack Here x b ls rt o z At Bank En Body Flow).
- intros x b ls rt o z At W(vs&A&L&_)Body Flow.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C;rewrite C in L.
pose proof(YbV 8 f Ch vs b ls rt L(set_locals ls(dec_clock x))z o C Body)as D.
exact(Yrp h x z ev rec D W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
destruct(Ywr guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold YFz;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
apply(YiUy h x z ev rec Fr Gap W);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
apply(YiUy h x z ev rec Fr Gap W).
+exact(YfiV x z args b ls rt o(Yc2 _ _ _ _(proj1 M)At)En Body).
+assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
exact(YfiZ h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow).
Qed.
Theorem YiV0 {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first kb:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Yao s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->eval s Yaq=Some(ValWord(n2w 93)) ->evaluate(YA,s)=(None,t) ->YdA s t ev rec.
Proof.
intros Ms Fr Gap Live R Kb Lo Hi Before After J Cap Sk Order Fetch Run.
pose proof R as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&_).
change(w2n Yz)with scratchStart in Top.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fn:FLOOKUP Yh(strlit "op_tstore")=Some([],(Yi guestFn_op_tstore,One)))by(vm_compute;reflexivity).
set(h:=set_locals FEMPTY(dec_clock(YaZ s(n2w 93)))).
pose proof(YhM s h _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as Rh.
pose proof(YSm h bs pl rows n bo arr tx log builder msg fence first kb Lo Hi)as Apart.
pose proof(YSo h bs pl rows n bo arr tx log builder msg fence first ev kb(YSn h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(Action:forall z r,evaluate(dispatcher,YaZ s(n2w 93))=(r,z) ->Yaf r ->YdA s z ev rec).
{ intros z r Step Good.
refine(YyT(YaZ s(n2w 93))z _ _ _(fun x=>YdA s x ev rec)r tstore_route(Yxg _ _ Fn)eq_refl Ms _ _ Step Good).
- intros x y Eq B;exact(Yrp s x y ev rec Eq B).
- intros y o Body Flow.
exact(YiUz h y bs pl rows n bo arr tx log builder msg fence first ev rec kb o
Ms Ready(proj1(proj1 Live))Fr Gap Kb Fit Before After J Cap Sk Order Live Body Flow). }
exact(Y5x s t ev rec _ Fetch Ms Fr Gap Action Run).
Qed.
End QcVT.
Module QcVU.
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
Import QkL QbXw Qc7M Qc7L Qko Qgq Qfa Qb0 Qes QGZ QAS QGc QaJ Qap QbK Qaj Qwo QCC QaD Qgv QQ QbO Qbk Qs5 Qab QJ Qgl Qah QUV QcVT QeN Qkk QaI QN Qaq QG Qad.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yh dispatcher guestAst.
 
Theorem YiV1 input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 93)) ->evaluate(YA,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Yao s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->nested_frames root stack((ev,rec)::tail) ->Yad s ev ->Ycr s bs tx msg fence first((ev,rec)::tail) ->YeT s t bs tx msg fence first ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,Yev s p b len ->forall x,YB b len x ->memory t x=memory s x) ->xinv ev rec tail l t/\Yd1 s t ev rec/\
(forall p,Yed s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Site Fetch Run X Fr Gap R Before After J Cap Nest Buf C Move Heap.
pose proof X as(St&_&Place).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
pose proof R as(hp&old&fresh&warm&Hp&_&Lim&BFit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
destruct(Ylm input ctxt s0 k s _ _ D Site(reached_root _ _))as(b&B&Sk).
rewrite Bs in B;injection B as<-.
pose proof(Yfw input ctxt s0 k s bs tx D Site Bs Ts BFit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(YcE s ev rec St)as Low.
assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
assert(Hi:w2n kb+128<=w2n bs)by exact Space.
destruct(YhZd s t ev rec l bs pl rows n bo arr tx log builder msg fence first kb
Ms Fr Gap(conj(conj St Place)Buf)R Key LoK Hi Before After J Cap Sk Order Fetch Run)as(Post&_).
destruct(YiV0 s t ev rec bs pl rows n bo arr tx log builder msg fence first kb
Ms Fr Gap St R Key LoK Hi Before After J Cap Sk Order Fetch Run)as(_&Obs).
assert(Keep:forall p,Yed s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
{ intros addr A High.
destruct(YEw s root stack ev rec tail l hp Nest X Hp Lim addr A High)as(Clear&Hand&_&Above&Live).
refine(YVP _ start s t ev rec 93 _ ltac:(cbn;tauto)Site Fetch Ms Fr Gap Low Hand _ Run).
intros h y r Hit E Body Flow.
change(w2n Yz)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
pose proof(Ycm s h _ _ _ _ _ _ _ _ _ _ _ _ E R)as Rh.
pose proof(YSm h bs pl rows n bo arr tx log builder msg fence first kb LoK Hi)as Apart.
pose proof(YSo h bs pl rows n bo arr tx log builder msg fence first ev kb(YSn h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(G:globals h=globals s)by exact(f_equal(@globals _ _)E).
assert(Hst:Yaz h ev rec)by exact(Yep s h ev rec(f_equal(@Yy _)E)St).
rewrite<-(f_equal(@memory _ _)E:memory h=memory s).
refine(YhzH h y bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr(path_mapped _ _ _ _ M Hit)Ready(proj1(proj1 Hst))Fr Gap _ Fit Before After _ _ _ Order Low Hst Body Flow ltac:(lia)Clear _ _);try now rewrite G.
- rewrite(f_equal(@memory _ _)E:memory h=memory s);exact(cellP_data s h ev rec addr _(f_equal(@Yy _)E)Live).
- now left. }
pose proof(YhZe s t root stack ev rec tail l bs tx msg fence first hp Ms Run Nest Hp
X C Move Heap Post Obs Keep)as(New&_).
exact(conj New(conj Obs Keep)).
Qed.
End QcVU.
Module QcVV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import alignment.
Import QaA QgJ QbI Qbe QaB Qb6 QbHo QbEj Qd0 QT Q2P QtW QbHO QdI FirstDirectRows QIS Qsq Qvl QAS Qap QmI Qh2 QaD QaU QQ Qa6 Qfb Qaw Qvd QdT QFp QiF Qao QJ Qac QcJm QaI QaR QN Qaq QvT SiteTracker Qaz Qbv QaQ Qae Qay Qamr Qad.
Import QzJ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import extra.
Import ListNotations.
Import lemmas.
Local Example journal_parameters:sget(QiF.params(strlit "jset"))(strlit "key")=Some One/\
sget(QiF.params(strlit "jset"))(strlit "value")=Some One/\
sget(QiF.params(strlit "jdel"))(strlit "key")=Some One.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma packet_word_frame {F}(x y:state 64 F)bs tx log msg fence first addr:Yl y=Yl x ->journal_word x bs tx log msg fence first addr ->journal_word y bs tx log msg fence first addr.
Proof.
intros Eq(owns&b&n&R&Rest).
exists owns,b,n;exact(conj(Ya4 x y bs tx msg fence first Eq owns R)Rest).
Qed.
Theorem owner_jcall_packet {F}(u t:state 64 F)g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret addr:YeXd u args bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->g=strlit "jset" \/g=strlit "jdel" ->QJ.entry_call u g args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return ret),t) ->journal_word u bs tx log msg fence first addr ->memory t addr=memory u addr.
Proof.
intros(M&Ru&_&J&Cap&Ts&row&rest&Row& ->)Before After Hg En Run Item.
destruct(YeXY u g tx(record_offset row)rest b ls rt(proj1 M)Hg Ts En)as(tab&T&Slot).
pose proof(QvT.entry_sok _ _ _ _ _ _(proj1 M)En)as So.
set(s:=set_locals ls(dec_clock u))in*.
assert(Ms:mapped s)by(destruct M as(C&D);split;[exact C|exact D]).
pose proof(YhM u s _ _ _ _ _ _ _ _ _ _ _ _ Ru eq_refl eq_refl eq_refl eq_refl)as Rs.
destruct journal_parameters as(Sk&Sv&Dk).
destruct Hg as[->| ->].
- pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QIS.YeXa)as ->.
destruct(So _ _ Sk)as([[key]| |] &K&Sh);try discriminate Sh.
destruct(So _ _ Sv)as([[value]| |] &V&Shv);try discriminate Shv.
exact(packet_jset _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret value addr
Ms Rs Before After J Cap Row Slot T K V(reached_root _ s)Run(packet_word_frame u s bs tx log msg fence first addr eq_refl Item)).
- pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QIS.YeXb)as ->.
destruct(So _ _ Dk)as([[key]| |] &K&Sh);try discriminate Sh.
exact(packet_jdel _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret addr
Ms Rs Before After J Cap Row Slot T K(reached_root _ s)Run(packet_word_frame u s bs tx log msg fence first addr eq_refl Item)).
Qed.
Theorem transient_journal_packet {F}(e u:state 64 F)q g args bs pl rows n bo arr tx log builder msg fence first b ls rt r t addr:mapped e ->Yao e bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->sok(params(strlit "set_transient_storage"))e ->lreach(Yi guestFn_set_transient_storage)e q u ->YN q g args ->g=strlit "jset" \/g=strlit "jdel" ->QJ.entry_call u g args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(r,t) ->Yaf r ->journal_word u bs tx log msg fence first addr ->memory t addr=memory u addr.
Proof.
intros M R Before After J Cap Sk Order So L Here Kind Enter Run Flow Item.
pose proof(YeXf e u q g args bs pl rows n bo arr tx log builder msg fence first
M R Before After J Cap Sk Order So L Here Kind)as Owner.
assert(Quiet:YeH g=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
destruct(YcD u t g args b ls rt r(proj1(proj1 Owner))Quiet Enter Run Flow)as(ret& ->).
exact(owner_jcall_packet u t g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret addr
Owner Before After Kind Enter Run Item).
Qed.
Definition journal_tail_packet {F}(e:state 64 F)bs tx log msg fence first addr:=forall u t g args ret,lreach YAj e(panLang.Call(Some(None,None))g args)u ->g=strlit "jset" \/g=strlit "jdel" ->evaluate(Seq(panLang.Call(Some(None,None))g args)(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->journal_word u bs tx log msg fence first addr ->memory t addr=memory u addr.
Lemma transient_packet_tail {F}(e:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:mapped e ->Yao e bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->sok(params(strlit "set_transient_storage"))e ->journal_tail_packet e bs tx log msg fence first addr.
Proof.
intros M R Before After J Cap Sk Order So u t g args ret L Kind Run Item.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbE _ _ u mid None Call Logic.I)as(vs&b&ls&rt&v&z&A&D&Body&_& ->).
assert(En:QJ.entry_call u g args b ls rt).
{ exists vs;exact(conj A(conj D(Y2U _ _ _ _ _ Call))). }
exact(transient_journal_packet e u _ g args bs pl rows n bo arr tx log builder msg fence first b ls rt _ z addr
M R Before After J Cap Sk Order So L(conj eq_refl eq_refl)Kind En Body Logic.I Item).
Qed.
Theorem transient_packet_word {F}(e t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret a:mapped e ->Yao e bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->sok(params(strlit "set_transient_storage"))e ->evaluate(YAj,e)=(Some(panSem.Return ret),t) ->journal_word e bs tx log msg fence first a ->memory t a=memory e a.
Proof.
intros M R Before After J Cap Sk Order So Run Item.
change(memory t a=memory e a).
pose proof(transient_packet_tail e bs pl rows n bo arr tx log builder msg fence first a M R Before After J Cap Sk Order So)as Tail.
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv&Lv&Sv).
destruct(shape4 vv Sv)as(w1&w2&w3&w4& ->).
pose proof R as(h&_&_&_&Hp&_&Hi&_&TxF&FM&MF&FH&_).
destruct Item as(owns&base&len&Rt&O&High&Cell).
pose proof Rt as(hh&_&_&_&Ph&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bnd).
assert(E:hh=h)by(unfold Yo in Hp,Ph;rewrite Hp in Ph;now injection Ph);subst hh.
assert(Off:w2n(YE bs)+52<=w2n a/\w2n a+8<=w2n h).
{ pose proof(proj2(proj2(Bnd base len O)))as End;unfold YB in Cell;destruct High as[H|[H _]];destruct Order;lia. }
assert(Past:w2n(YE bs)+52<=w2n a)by(destruct Order;lia).
assert(Fit:w2n(YE bs)+52<=scratchStart)by(destruct Order;change scratchStart with 2952790016;rewrite YE2 in Hi;lia).
cbn[YAj Yi guestFn_set_transient_storage body]in Run.
destruct(YwB YAj e e t _ _ _ _ _ ret(lr0 _ _)Run)as(b1&ls1&rt1&v1&z1&t1&En1&Run1&L1&Post1& ->).
pose proof(Qh2.lookup_body e _ _ _ _ _ _ _ _ C En1 YeXe)as ->.
destruct(Yjw(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1&W1).
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in*.
destruct(YwB _ _ _ _ _ _ _ _ _ _ L1 Post1)as(b2&ls2&rt2&v2&z2&t2&En2&Run2&L2&Post2& ->).
pose proof(Yc2 _ _ _ _ C L1)as C1.
destruct En2 as(vs2&_&D2&_);rewrite C1 in D2.
pose proof(YbV 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in*.
change(memory t2 a=memory e a).
assert(Same:memory x2 a=memory e a).
{ change(memory z2 a=memory e a);rewrite W2;exact(W1 a(or_intror Past)). }
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2&_&Be2&_).
pose proof(YqH e bs tx msg fence first owns _ Rt R)as Both.
set(wide:=fun p k=>owns p k \/YS bs pl rows n bo arr tx log builder fence first p k).
assert(R2:Y7 x2 bs tx msg fence first wide).
{ refine(YfgT e x2 bs tx msg fence first wide Both _(proj1 Order)(proj2 Order)_ _ _ _).
- right;left;apply QgJ.active_key_region.
- change(globals z2=globals e);rewrite G2;exact G1.
- change(memaddrs z2=memaddrs e);rewrite Dom2;exact D1.
- change(be z2=be e);rewrite Be2;exact B1.
- intros p A;change(memory z2 p=memory e p);rewrite W2;exact(W1 p A). }
assert(Item2:journal_word x2 bs tx log msg fence first a).
{ exists wide,base,len;exact(conj R2(conj(or_introl O)(conj High Cell))). }
rewrite<-Same.
destruct(YfiX _ _ _ _ _ _ _ L2 Post2)as[(Ly&Ey)|[(Ln&En)|(u&Bad)]].
- exact(Tail x2 t2 _ _ ret(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))(or_intror eq_refl)Ey Item2).
- pose proof(Yc2 _ _ _ _ C Ln)as C2.
destruct(YwB _ _ _ _ _ _ _ _ _ _ Ln En)as(b4&ls4&rt4&v4&z4&t4& (vs4&A4&D4&_) &Run4&L4&Post4& ->).
rewrite C2 in D4.
destruct(Yd2 _ _ _ _ _ _ _ _ Yew D4)as(size& -> &N4& ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as<-.
destruct(YdU(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0&Pp&Room&Lim& -> &Mem&Gl).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yo e p0)in Pp;unfold Yo in Hp,Pp;rewrite Hp in Pp;injection Pp as<-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in*.
destruct(YaD(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5&E5&Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
change(memory t4 a=memory x2 a).
destruct(Y8S _ _ _ _ E5)as(_&G5&_&Writes).
assert(Keep:forall p,w2n p+8<=w2n h ->memory x5 p=memory x2 p).
{ intros p Old;rewrite Writes;[change(memory z4 p=memory x2 p);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite YnN in D.
injection D as<-;injection E as<-;apply YeN7;[lia|].
change(w2n h+8*4<dimword 64);rewrite YE2 in Lim;change(dimword 64)with 18446744073709551616;lia. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' &_&B4' &_).
destruct(evaluate_invariants _ _ _ _ E5)as(D5&_&B5&_).
assert(R5:Y7 x5 bs tx msg fence first wide).
{ refine(YFN x2 x5 bs tx msg fence first h(Yab h(n2w 32))wide R2 _ _ _ _ _ _ _ _ Keep).
- change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
- unfold Yo;rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- unfold Yab;apply aligned_align.
- split;[lia|exact Lim].
- rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- rewrite D5;exact D4'.
- rewrite B5;exact B4'. }
assert(Item5:journal_word x5 bs tx log msg fence first a).
{ exists wide,base,len;exact(conj R5(conj(or_introl O)(conj High Cell))). }
exact(eq_trans(Tail _ _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))(or_introl eq_refl)Rest Item5)(Keep a(proj2 Off))).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
Theorem tstore_site_packet {F}(h y t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt r addr:mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YEM ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->lreach(Yi guestFn_op_tstore)h p y ->YN p(strlit "set_transient_storage")args ->QJ.entry_call y(strlit "set_transient_storage")args b ls rt ->evaluate(b,set_locals ls(dec_clock y))=(r,t) ->Yaf r ->journal_word y bs tx log msg fence first addr ->memory t addr=memory y addr.
Proof.
intros M Rh Ev Fr Kb Fit Before After J Cap Sk Order L Here En Run Flow Item.
destruct(YeXn h y bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt
M Rh Ev Fr Kb Fit L Here En)as(Rq&Mc&Gc).
pose proof(Yc2 _ _ _ _(proj1 M)L)as C.
assert(Quiet:YeH(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Run Flow)as(ret& ->).
pose proof(QvT.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YeXo)as ->.
exact(transient_packet_word _ t bs pl rows n bo arr tx log builder msg fence first ret addr
Mc(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rq)Before After
ltac:(rewrite Gc;exact J)ltac:(rewrite Gc;exact Cap)ltac:(rewrite Gc;exact Sk)Order So Run(packet_word_frame y(set_locals ls(dec_clock y))bs tx log msg fence first addr eq_refl Item)).
Qed.
End QcVV.
Module QcVW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaA QbEx QT QzE QAS QZ Qap QlP QQ Qj0 Qao QJ QcJm Qjq QN SiteTracker Qae.
Import QzJ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import extra.
Import ListNotations.
Import lemmas.
Theorem tstore_packet_entry {F}(h y:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt addr:mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YEM ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->lreach(Yi guestFn_op_tstore)h p y ->YN p(strlit "set_transient_storage")args ->QJ.entry_call y(strlit "set_transient_storage")args b ls rt ->w2n kb+32<=w2n bs ->journal_word h bs tx log msg fence first addr ->journal_word y bs tx log msg fence first addr.
Proof.
intros M Rh Ev Fr Kb Fit L Hc En KeyFit(owns&base&len&R&Item&Floor&Cell).
pose proof(proj1 M)as C;pose proof(Yts ev Fr)as(EvHi&EvLo);change scratchEnd with 2965299200 in EvHi.
assert(Off:forall k a,k<=184 ->YEM ev kb a ->a<>(ev+n2w k)%w).
{ intros k a K(S&_)Q;subst a;rewrite Yq in S by(change(dimword 64)with 18446744073709551616;lia);lia. }
cbn[Yi guestFn_op_tstore body]in L.
Ltac nc E0 Hc:=rewrite E0 in Hc;cbn[YN]in Hc;first[(destruct Hc as[Q _];vm_compute in Q;discriminate Q)|destruct Hc].
apply YeD in L;destruct L as[[E0 _]|[L|(x1&E1&L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0&_);nc E0 Hc|].
destruct(reader_call h x1(strlit "require_not_static")[]C ltac:(vm_compute;reflexivity)E1)as(M1&G1&D1&B1&C1&_).
assert(C1':code x1=Yh)by(rewrite C1;exact C).
apply YgU in L;destruct L as[[E0 _]|(b2&ls2&rt2&v2&z2&En2&Run2&_&_&L)];[nc E0 Hc|].
destruct(YeXk x1 b2 ls2 rt2 v2 z2 ev C1' ltac:(rewrite G1;exact Ev)En2 Run2)as(G2&D2&B2&C2&M2).
set(x2:=set_var(strlit "kv")v2(set_locals(locals x1)z2))in L.
assert(Cx2:code x2=Yh)by exact(eq_trans C2 C1').
assert(Gx2:globals x2=globals h)by exact(eq_trans G2 G1).
apply YgU in L;destruct L as[[E0 _]|(b3&ls3&rt3&v3&z3&En3&Run3&_&_&L)];[nc E0 Hc|].
destruct(YeXk x2 b3 ls3 rt3 v3 z3 ev Cx2 ltac:(rewrite Gx2;exact Ev)En3 Run3)as(G3&D3&B3&C3&M3).
set(x3:=set_var(strlit "v")v3(set_locals(locals x2)z3))in L.
assert(Cx3:code x3=Yh)by exact(eq_trans C3 Cx2).
assert(Gx3:globals x3=globals h)by exact(eq_trans G3 Gx2).
apply YeD in L;destruct L as[[E0 _]|[L|(x4&E4&L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0&_);nc E0 Hc|].
destruct(YeXi x3 x4 _ ev Cx3 ltac:(rewrite Gx3;exact Ev)E4)as(G4&D4&B4&C4&L4&M4).
assert(Cx4:code x4=Yh)by(rewrite C4;exact Cx3).
assert(Gx4:globals x4=globals h)by(rewrite G4;exact Gx3).
apply YlZ in L;destruct L as[[E0 _]|(v5&Ev5&_&L)];[nc E0 Hc|].
cbn[eval]in Ev5;rewrite Gx4,Kb in Ev5;injection Ev5 as<-.
set(x5:=set_var(strlit "key")(ValWord kb)x4)in L.
apply YeD in L;destruct L as[[E0 _]|[L|(x6&E6&L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0&_);nc E0 Hc|].
destruct(YeXm x5 x6 _ _ kb Cx4 ltac:(unfold x5;lk;reflexivity)Fit E6)as(G6&D6&B6&C6&L6&M6).
assert(Cx6:code x6=Yh)by(rewrite C6;exact Cx4).
assert(Gx6:globals x6=globals h)by(rewrite G6;exact Gx4).
apply YlZ in L;destruct L as[[E0 _]|(v7&_&_&L)];[nc E0 Hc|].
set(x7:=set_var(strlit "target")v7 x6)in L.
apply YeD in L;destruct L as[[E0 _]|[L|(x8&_&L)]];[nc E0 Hc| |exfalso;refine(YmK _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity].
destruct(call_leaf _ _ _ _ _ L)as(_& ->).
exists owns,base,len;split;[|exact(conj Item(conj Floor Cell))].
pose proof(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)as Tables.
assert(Prefix:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity).
refine(YfbJ h x7 bs tx msg fence first owns _(w2n bs)R Tables Prefix(N.le_refl _)_ _ _ _ _ _).
- exact(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))Gx6).
- exact(f_equal(fun g=>FLOOKUP g(strlit "bs"))Gx6).
- exact(f_equal(fun g=>FLOOKUP g(strlit "ts"))Gx6).
- exact(eq_trans D6(eq_trans D4(eq_trans D3(eq_trans D2 D1)))).
- exact(eq_trans B6(eq_trans B4(eq_trans B3(eq_trans B2 B1)))).
- intros hp Hp a Lo Hi.
pose proof R as(top&_&_&_&H&_&Cap&_).
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
change(w2n hp<=scratchStart)in Cap.
assert(Side:YEM ev kb a)by(split;[lia|right;lia]).
change(memory x6 a=memory h a).
rewrite(M6 a(proj2 Side));change(memory x4 a=memory h a).
rewrite(M4 a(Off 64 a ltac:(lia)Side)(Off 184 a ltac:(lia)Side)).
change(memory z3 a=memory h a);rewrite(M3 a(Off 16 a ltac:(lia)Side)).
change(memory z2 a=memory h a);rewrite(M2 a(Off 16 a ltac:(lia)Side)).
rewrite M1;reflexivity.
Qed.
End QcVW.
Module QcVX.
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
Import Qei Qbe QkL Qwd QbN2 QbHn QbHq QbHp QT Qko Qd2 Qgq Qfa Qb0 Qes QGZ QAS QGc QaJ Qap QFy QbK Qaj Qwo QCC QaD QaU Qgv Qor QQ Qa6 QbO QB2 Qbk Qs5 Qab QJ Qgl Qah QcJm QcVU QTG QUV QcVV QcVW QhC QeN QaI QN Qaq SiteTracker QG QkJ Qaz Qbv Qad.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yh dispatcher guestAst.
Theorem transient_packet_body {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr:mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YEM ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->scratchStart<=w2n rec ->Yaz h ev rec ->evaluate(Yi guestFn_op_tstore,h)=(r,t) ->Yaf r ->w2n kb+32<=w2n bs ->YlY ev rec addr ->cellP h ev rec addr(memory h addr) ->journal_word h bs tx log msg fence first addr ->cellP t ev rec addr(memory h addr).
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Lo St Run Good.
intros Kgap Clear Live Mode.
pose proof(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)as R.
pose proof R as(hp&_&_&_&_&_&_&BT&TF&FM&Top&FitM&_).
assert(Bounds:w2n bs<=w2n addr/\w2n addr+8<=scratchStart).
{ destruct Mode as(owns&base&len& (top&_&_&_&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Bounds) &O&High&Cell).
pose proof(proj2(proj2(Bounds base len O)))as End.
change(w2n top<=scratchStart)in Lim;unfold YB in Cell;destruct High as[H|[H _]];destruct Order;lia. }
destruct Bounds as(AfterMsg&LowWord).
set(P:=fun x:state 64 F=>cellP x ev rec addr(memory h addr)).
assert(Move:forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y _ Eq _ _;exact(cellP_data x y ev rec addr _ Eq)).
refine(Y06(Yi guestFn_op_tstore)h P Move YKE _ M tstore_checked r t Live Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YKE in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yzi f=true \/f=strlit "charge_gas").
{ unfold Ytd in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcH f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Ytu;intros x b ls rt o z At Current En Body Flow.
exact(YCq _ h ev rec addr _ M Fr Gap Clear site f args Stack Here x b ls rt o z At Current En Body Flow).
- intros x b ls rt o z At W(vs&VsArgs&Lk&_)Body Flow.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Move x z(path_mapped _ _ _ _ M(Yac _ _ _ _ At)) (YbV 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
destruct(Ywr guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold YFz;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a)by(intros;apply Words;right;lia).
pose proof(YJy x z ev rec Fr Gap ltac:(intros;now rewrite G)High(proj1 Current))as Stack.
assert(Away:w2n kb+32<=w2n addr)by lia.
exact(YXw z ev rec _ _ LowWord Stack(eq_trans(Words addr(or_intror Away))(proj2(proj2 Current)))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a).
{ intros a Addr;exact(YfiZ h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a(N.le_trans _ _ _ Lo Addr)). }
pose proof(YJy x z ev rec Fr Gap(YfiV x z args b ls rt o(Yc2 _ _ _ _(proj1 M)At)En Body)High(proj1 Current))as Stack.
exact(YXw z ev rec _ _ LowWord Stack(eq_trans(tstore_site_packet h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o addr
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow(tstore_packet_entry h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt addr M Rh Ev Fr Kb Fit64 At Here En Kgap Mode))(proj2(proj2 Current)))).
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem transient_packet_observe input ctxt s0 k(s t:S)ev rec bs pl rows n bo arr tx log builder msg fence first addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 93)) ->evaluate(YA,s)=(None,t) ->Yaz s ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yao s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->journal_word s bs tx log msg fence first addr ->memory t addr=memory s addr.
Proof.
intros D start Site Fetch Run St Fr Gap R Before After J Cap Mode.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
pose proof R as(hp&old&fresh&warm&_&_&Lim&BFit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
destruct(Ylm input ctxt s0 k s _ _ D Site(reached_root _ _))as(b&B&Sk).
rewrite Bs in B;injection B as<-.
pose proof(Yfw input ctxt s0 k s bs tx D Site Bs Ts BFit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(YcE s ev rec St)as Low.
assert(Cells:YlY ev rec addr/\YeF ev rec addr/\cellP s ev rec addr(memory s addr)).
{ apply YUL;[exact Fr|exact Gap|exact St|].
destruct Mode as(owns&base&len& (top&_&_&_&_&_&Bound&_&_&_&_&_&_&_&_&_&_&_&_&Bounds) &O&High&Cell).
pose proof(proj2(proj2(Bounds base len O)))as End.
change(w2n top<=scratchStart)in Bound;unfold YB in Cell;lia. }
destruct Cells as(Clear&Hand&Live).
refine(YVP _ start s t ev rec 93 _ ltac:(cbn;tauto)Site Fetch Ms Fr Gap Low Hand _ Run).
intros h y r Hit E Body Flow.
assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
assert(Hi:w2n kb+128<=w2n bs)by exact Space.
change(w2n Yz)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
pose proof(Ycm s h _ _ _ _ _ _ _ _ _ _ _ _ E R)as Rh.
pose proof(YSm h bs pl rows n bo arr tx log builder msg fence first kb LoK Hi)as Apart.
pose proof(YSo h bs pl rows n bo arr tx log builder msg fence first ev kb(YSn h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(G:globals h=globals s)by exact(f_equal(@globals _ _)E).
assert(Hst:Yaz h ev rec)by exact(Yep s h ev rec(f_equal(@Yy _)E)St).
rewrite<-(f_equal(@memory _ _)E:memory h=memory s).
refine(transient_packet_body h y bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr(path_mapped _ _ _ _ M Hit)Ready(proj1(proj1 Hst))Fr Gap _ Fit Before After _ _ _ Order Low Hst Body Flow ltac:(lia)Clear _ _);try now rewrite G.
- rewrite(f_equal(@memory _ _)E:memory h=memory s);exact(cellP_data s h ev rec addr _(f_equal(@Yy _)E)Live).
- exact(packet_word_frame s h bs tx log msg fence first addr E Mode).
Qed.
Theorem YiV2 input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 93)) ->evaluate(YA,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Yao s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->nested_frames root stack((ev,rec)::tail) ->Yad s ev ->Ycr s bs tx msg fence first((ev,rec)::tail) ->YeT s t bs tx msg fence first ->xinv ev rec tail l t/\Yd1 s t ev rec/\
(forall p,Yed s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Site Fetch Run X Fr Gap R Before After J Cap Nest Buf C Move.
refine(YiV1 input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l
D Site Fetch Run X Fr Gap R Before After J Cap Nest Buf C Move _).
intros p r I b len Dseg addr Cell.
destruct C as(owns&Rt&All).
destruct(All p r I b len Dseg)as(O&Floor).
refine(transient_packet_observe input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first addr
D Site Fetch Run(proj1 X)Fr Gap R Before After J Cap _).
exists owns,b,len;exact(conj Rt(conj O(conj(or_introl Floor)Cell))).
Qed.
End QcVX.
Module QcVY.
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
Import QLP QbXw QbSQ QT Qd2 Qgq Qfa Qes QaJ QbK QaU Qgv Qqv QQ QbS QbO Qs5 QJ Qac QUV Qaa QN QGf QkJ Qae.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Theorem YiV3 {F} main(start a u:state 64 F)lower root stack ev rec tail l op bs tx msg fence first hp:List.In op YA5 ->reached main start YA a ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Yo a hp ->w2n hp<=scratchStart ->
(forall h y r,reached main start(Yi(Yt7 op))h ->reached YA a(Yi(Yt7 op))h ->Yl h=Yl a ->evaluate(Yi(Yt7 op),h)=(r,y) ->Yaf r ->lower<=clock y ->
(rj_inv h ev rec tail l bs tx msg fence first y/\Yad y ev) /\
forall p,Yed a ev p ->scratchStart<=w2n p ->YlY ev rec p ->YeF ev rec p ->YL1 ev p ->w2n rec<=w2n p ->cellP a ev rec p(memory a p) ->cellP y ev rec p(memory a p)) ->evaluate(YA,a)=(None,u) ->lower<=clock u ->xinv ev rec tail l u/\Yd1 a u ev rec/\
(forall p,Yed a ev p ->scratchStart<=w2n p ->memory u p=memory a p).
Proof.
intros Byte Site Fetch M Nest X Hp Hi Body Run Low.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcE a ev rec(proj1 X))as Floor.
assert(Post:forall h y r,reached YA a(Yi(Yt7 op))h ->Yl h=Yl a ->evaluate(Yi(Yt7 op),h)=(r,y) ->Yaf r ->
(rj_inv h ev rec tail l bs tx msg fence first y/\Yad y ev) /\
forall p,Yed a ev p ->scratchStart<=w2n p ->YlY ev rec p ->YeF ev rec p ->YL1 ev p ->w2n rec<=w2n p ->cellP a ev rec p(memory a p) ->cellP y ev rec p(memory a p)).
{ intros h y r Path Eq Eval Good.
exact(Body h y r(Yn _ _ _ _ _ _ Site Path)Path Eq Eval Good(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Path Run Eval))). }
destruct(YgFi YA a a u root stack ev rec tail l op bs tx msg fence first
Byte(reached_root _ _)Fetch M Nest(fun h y r Path Eq Eval Good=>proj1(Post h y r Path Eq Eval Good))Run)as((Xu&_&Obs) &_).
split;[exact Xu|split;[exact Obs|]].
intros p Own High.
destruct(YEw a root stack ev rec tail l hp Nest X Hp Hi p Own High)as(C&H&U&L&Cell).
exact(YVP YA a a u ev rec op p Byte(reached_root _ _)Fetch M Fr Gap Floor H(fun h y r Path Eq Eval Good=>proj2(Post h y r Path Eq Eval Good)p Own High C H U L Cell)Run).
Qed.
End QcVY.
Module QcVZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import Qjt QbYA QbSI Qgq Qfa QUU Qes Qan QaJ QbK Qaj Qgv Q1P QMD QcNa QdE QQ Qa6 QbO Qbk Qfq Qs5 Qab Qai QJ Qac Qah QcVY QeN QN QGf QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh dispatcher.
Theorem YiV4 input ctxt s0 k s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(op=49 \/op=63 \/op=59) ->reached QG.entry_call start YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n bs ->Yak bs tx ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycr s bs tx msg fence first((ev,rec)::tail) ->Yet s bs pl rows n bo arr tx log builder msg fence first ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->Yad s ev ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(YA,s)=(None,t) ->lower<=clock t ->xinv ev rec tail l t/\Yd1 s t ev rec/\
(forall p,Yed s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Kind At U V Floor Order N X0 R0 Ix L Buf Fetch Call Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1 X0)as St.
pose proof(YcE s ev rec St)as Lo.
pose proof(proj1 L)as(hp&old&fresh&warm&Hp&_&Lim&_).
assert(Byte:List.In op YA5)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
refine(YiV3 _ start s t lower root stack ev rec tail l op bs tx msg fence first hp
Byte At Fetch Ms N X0 Hp Lim _ Call Time).
intros h y r Visit Site Eq Run Good Ty.
destruct(Ygc s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq(conj N(conj(conj X0(conj R0(fun _ _=>eq_refl)))(conj(conj(proj1 St)L)Ix))))as(_& (X&R&_) &LF&Ih).
assert(Bh:Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h)by exact(conj N(conj(conj X(conj R(fun _ _=>eq_refl)))(conj LF Ih))).
split.
- split.
+destruct Kind as[->|[->| ->]].
*exact(YfgD input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Visit Bh Floor U V Run Good Ty).
*exact(YfgC input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Visit Bh Floor U V Run Good Ty).
*exact(Yfgi input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Order Visit Bh Floor U V Run Good Ty).
+assert(BufH:Yad h ev)by(change(Yad(Yl h)ev);rewrite Eq;exact Buf).
assert(Light:YnE h ev rec bs pl rows n bo arr tx log builder msg fence first a b h)by exact(conj(conj Fr Gap)(conj(conj(conj(proj1 X)(fun _ _=>eq_refl))BufH)(conj LF Ih))).
destruct Kind as[->|[->| ->]].
*exact(proj2(proj1(YiBG input ctxt s0 k _ YCF h y r lower ev rec bs pl rows n bo arr tx log builder msg fence first a b
D op_balance_shape(proj1 account_tails_checked)Visit Light U V Run Good Ty))).
*exact(proj2(proj1(YiBG input ctxt s0 k _ Qjt.hash_tail h y r lower ev rec bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodehash_shape(proj2 account_tails_checked)Visit Light U V Run Good Ty))).
*destruct size_checks as(Ct&Cc&Ka&Kc).
exact(proj2(proj1(YiBJ input ctxt s0 k _ YBz size_tail h y r lower ev rec bs pl rows n bo arr tx log builder msg fence first a b D
op_extcodesize_shape Ct Cc Ka Kc Order Visit Light Floor U V Run Good Ty))).
- intros addr _ _ Cls Hand Unt Rx Live.
pose proof(cellP_data s h ev rec addr(memory s addr)(f_equal(@Yy _)Eq)Live)as Ch.
destruct Kind as[->|[->| ->]].
+destruct YyG as(Cc&Ka&Kc).
exact(YgT8 false input ctxt s0 k _ Yj7 YCF h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _
D op_balance_shape(proj1 account_tails_checked)Cc Ka Kc(fun _=>Order)Visit Bh Floor U V Run Good Ty Cls Unt Rx Lo Ch).
+destruct YyG as(Cc&Ka&Kc).
exact(YgT8 false input ctxt s0 k _ Yj7 Qjt.hash_tail h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _
D op_extcodehash_shape(proj2 account_tails_checked)Cc Ka Kc(fun _=>Order)Visit Bh Floor U V Run Good Ty Cls Unt Rx Lo Ch).
+destruct(proj2 size_checks)as(Cc&Ka&Kc).
exact(YgT8 true input ctxt s0 k _ YBz size_tail h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _
D op_extcodesize_shape(proj1 size_checks)Cc Ka Kc(fun _=>Order)Visit Bh Floor U V Run Good Ty Cls Unt Rx Lo Ch).
Qed.
End QcVZ.
Module QcVa.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qei Qjt QbYA QZI QCV Q8z QbVl Qo3 Qpi Qe0 QY QT Qnj QbHZ QZ QbK QaU Qgv Qbn Qqv QQ QbO QeF Qab Qao QJ Qbu Qah QN QkC Qd3 Qam.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Section Window.
Context {F:Type}(h:state 64 F)(root:word 64)(stack:list(word 64))(ev rec:word 64)(tail:list(word 64*word 64))(l bs tx msg fence first addr:word 64).
Hypothesis Nest:nested_frames root stack((ev,rec)::tail).
Hypothesis Clear:Yex ev rec addr.
Definition copy_end_inv(x:state 64 F):=rj_inv h ev rec tail l bs tx msg fence first x/\Yad x ev/\cellP x ev rec addr(memory h addr).
Lemma buffer_end(x z:state 64 F)args p ls rt r:panSem.code x=Yh ->copy_end_inv x ->copy_span x ev args ->QJ.entry_call x(strlit "buffer_read")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->copy_end_inv z.
Proof.
intros Cy(J&Buf&Cell)Span En Body Flow.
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
- exact(YNO x z ev rec addr _ Fr Gap(proj1(proj2(proj2 Clear)))Cell(proj1(proj1 Jz))High).
Qed.
Lemma copy_end(x z:state 64 F)r:mapped x ->copy_end_inv x ->
(forall site args u,reached copy_guard x site u ->YN site(strlit "buffer_read")args ->Yad u ev ->copy_span u ev args) ->evaluate(Yz2,x)=(r,z) ->Yaf r ->copy_end_inv z.
Proof.
intros M B Span Run Good.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=copy_end_inv).
assert(Move:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H(I&Fp&K);exact(conj(YUg h s t root stack ev rec tail l bs tx msg fence first Nest E D H I)
(conj(Yem s t ev E Fp)(cellP_data s t ev rec addr _ E K))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yeh Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YN site f args ->YcF copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I&Fp&K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
exact(buffer_end u y args p ls rt o(proj1(path_mapped _ _ _ _ M At))
(conj I(conj Fp K))(Span site args u At Here Fp)Entry Body Flow). }
pose proof(Yux copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(YkV _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- exact(Guard _ _(reached_root _ _)B E Lf).
- destruct(Guard _ _(reached_root _ _)B E Logic.I)as(I&Buf&K).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ M S)as My.
assert(CheckPC:Yeh(effect_function YcH 3)copy_pc=true)by(vm_compute;reflexivity).
split;[exact(Ytp y z h root stack ev rec tail l bs tx msg fence first copy_pc 3 r CheckPC My Nest I R Lf)|].
split;[exact(proj2(Ysz copy_pc y z ev rec 3 r CheckPC My Fr(conj(proj1(proj1(proj1 I)))Buf)R Lf))|].
exact(Y1Y copy_pc y z ev rec 3 r addr _ CheckPC My Fr Gap(proj1 Clear)K R Lf).
Qed.
End Window.
End QcVa.
Module QcVb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qjt QbYA QZI QbZw QbHY QbSJ QbSO QbSP QCV Q8z QbY9 Qar QY QT QU Qkd Qnm Qh7 QUU Qan QZ QbK Qaj QaU Qgv Qqv QjX Q7x QQ QbS Qa6 QbO Qab Qai Qao QJ Qah QcVa Qbm Qaa QN QG Qd3 Qam Qau Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Theorem YiV5 input ctxt s0 k h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let fb:=Yi guestFn_op_extcodecopy in
reached QG.entry_call start fb h ->Yd9 h ->Yak bs tx ->Yad h ev ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yex ev rec addr ->scratchStart<=w2n rec ->cellP h ev rec addr(memory h addr) ->evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->rj_inv h ev rec tail l bs tx msg fence first t/\cellP t ev rec addr(memory h addr).
Proof.
intros D start fb Root Ready Order Buf Bh Sponge U P Clear Lo Cell Run Good Low.
pose proof Bh as(N&_).
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
destruct(YgWJ input ctxt s0 k YxI h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr
D Root Buf Bh U P Clear Lo Cell Run Good Low)as[Done|(Warm&x&last&a1&b1&S&M&Bf&Ba&Bx&WatchX&Addr&Rx&F)].
{ exact(conj(proj1(proj2(proj1 Done)))(proj2(proj2 Done))). }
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
pose proof(YgNr start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv addr
C Hit M Bx Bf Ba Ent Eval Clear WatchX)as WatchY.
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
assert(Fn:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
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
pose proof(watch_frame h y en _ _ _ _ _ _ _ _ Frame WatchY)as WatchEn.
pose proof(YNO en z ev rec addr _ Fr Gap(proj1(proj2(proj2 Clear))) (proj2 WatchEn)
(proj1(proj1 Jz))HighZ)as Cz.
pose proof(path_mapped _ _ _ _ Ms Root)as Mh.
assert(Span:forall site args w,reached copy_guard u site w ->YN site(strlit "buffer_read")args ->Yad w ev ->copy_span w ev args).
{ intros site args w Here AtCall Bw.
exact(Y66 h ev rec Mh Fr Gap(proj1(proj1(proj1(proj2 Bh))))Buf Ready h eq_refl(Y8E h ev(proj1 Mh)Warm Code)u Next site args w Here AtCall Bw). }
destruct(copy_end h root stack ev rec tail l bs tx msg fence first addr N Clear u fin r(path_mapped _ _ _ _ Mh Next)
(conj(Yjq z u h root stack ev rec tail l bs tx msg fence first N eq_refl Jz)(conj Bz Cz))Span Tail Good)as(Last&_&Field).
exact(conj(Yjq fin t h root stack ev rec tail l bs tx msg fence first N(eq_trans F Ft)Last)
(cellP_data fin t ev rec addr _(f_equal(@Yy _) (eq_trans F Ft))Field)).
Qed.
End QcVb.
Module QcVc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import BBCopy Qjt QbSO QbSP QbXw QO6 Qgq Qfa Qes Qan QaJ QZ QfQ QaF QbK Qaj Qgv Qqv QMD QcNj QcNk QdE QQ Qa6 QbO Qbk Qfq Qs5 Qab Qai QJ Qac Qah QcVb QcNd QcVY QeN QN QGf QG Qd3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh dispatcher.
Theorem YiV6 input ctxt s0 k s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yd9 s ->reached QG.entry_call start YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n bs ->Yak bs tx ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycr s bs tx msg fence first((ev,rec)::tail) ->Yet s bs pl rows n bo arr tx log builder msg fence first ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->Yad s ev ->eval s Yaq=Some(ValWord(n2w 60)) ->evaluate(YA,s)=(None,t) ->lower<=clock t ->xinv ev rec tail l t/\Yd1 s t ev rec/\
(forall p,Yed s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Ready At U V Floor Order N X0 R0 Ix L Buf Fetch Call Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1 X0)as St.
pose proof(YcE s ev rec St)as Lo.
pose proof(proj1 L)as(hp&old&fresh&warm&Hp&_&Lim&_).
assert(Byte:List.In 60 YA5)by(cbn;auto 8).
refine(YiV3 _ start s t lower root stack ev rec tail l 60 bs tx msg fence first hp
Byte At Fetch Ms N X0 Hp Lim _ Call Time).
intros h y r Visit Site Eq Run Good Ty.
destruct(Ygc s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq(conj N(conj(conj X0(conj R0(fun _ _=>eq_refl)))(conj(conj(proj1 St)L)Ix))))as(_& (X&R&_) &LF&Ih).
assert(Bh:Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h)by exact(conj N(conj(conj X(conj R(fun _ _=>eq_refl)))(conj LF Ih))).
assert(BufH:Yad h ev)by(change(Yad(Yl h)ev);rewrite Eq;exact Buf).
assert(Rh:Yd9 h).
{ intros child A;change(Yyk(memory(Yl h))child=true);rewrite Eq.
apply Ready;change(YF(Yl s)child);rewrite<-Eq;exact A. }
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i K;apply Yq;pose proof Fr as(_&Top&_);change scratchEnd with 2965299200 in Top.
change(dimword 64)with 18446744073709551616;lia. }
pose proof(proj1(proj1(proj2 X0)))as Full.
assert(Keep:forall p,Yed s ev p ->scratchStart<=w2n p ->rj_inv h ev rec tail l bs tx msg fence first y/\cellP y ev rec p(memory s p)).
{ intros p Own High.
destruct(YEw s root stack ev rec tail l hp N X0 Hp Lim p Own High)as(Cls&Hand&Unt&Rx&Cell).
assert(Skip:p<>(ev+n2w 32)%w/\p<>(ev+n2w 40)%w).
{ destruct(YyH s ev rec hp p(YeM s ev rec Full)Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Lim;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
rewrite<-(f_equal(@memory _ _)Eq:memory h=memory s).
refine(YiV5 input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b p
D Visit Rh Order BufH Bh Floor U V(conj Cls(conj Unt(conj Rx Skip)))Lo _ Run Good Ty).
rewrite(f_equal(@memory _ _)Eq:memory h=memory s);exact(cellP_data s h ev rec p _(f_equal(@Yy _)Eq)Cell). }
split;[split|intros p Own High _ _ _ _ _;exact(proj2(Keep p Own High))].
- refine(proj1(Keep(ev+n2w 88)%w _ _)).
+destruct Full as(tab&keys&nodes&ord&max&size&stride&Name&_).
left;exists tab;split;[exact Name|now left].
+rewrite Off by lia;lia.
- assert(Light:YnE h ev rec bs pl rows n bo arr tx log builder msg fence first a b h)by exact(conj(conj Fr Gap)(conj(conj(conj(proj1 X)(fun _ _=>eq_refl))BufH)(conj LF Ih))).
assert(Watch:YiBV ev msg ev 112)by(left;auto).
destruct(YiBg input ctxt s0 k h y r lower ev rec bs pl rows n bo arr tx log builder msg fence first a b ev 112 Watch
D Visit Order Light Floor U V Run Good Ty)as[Done|(Warm&Code&x&last&Path&Mx&Jx&Ptr&Tail&Frame)].
+exact(proj2(proj1 Done)).
+pose proof(path_mapped _ _ _ _ M Visit)as Mh.
destruct(YiBi x last h ev rec r msg ev 112 Watch Mx Fr Gap Jx Ptr(Y66 s ev rec Ms Fr Gap St Buf Ready h Eq(Y8E h ev(proj1 Mh)Warm Code)x Path)Tail Good)as(Q&Slot).
exact(Yem last y ev(f_equal(@Yy _)Frame)(proj2 Q)).
Qed.
End QcVc.
Module QcVd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb6 Qdz Qba QbK QcM QaK QbO QJ Qgl Qac Qq0 QcVX Qkk QN QcVZ Qai Qku Qh8 Qwo Qbx Qcg Qa1 QdV QdE Qan QaI QaJ QaF Qb0 QQ.
Import QcVc BBCopy QeN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiV7(v:N):=(v=49 \/v=63 \/v=59) \/v=60.
Lemma YiV8 input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->lower<=clock x ->Live x ->forall a,Yl a=Yl x ->w2n YG<=w2n bs/\Yl3 bs pl rows n bo arr tx log builder msg fence first a/\Yom a) ->YiLb start head lower bs tx msg fence first Live YiV7.
Proof.
intros D start U P Tables x Prefix On TimeX LiveX a u op Eq Site Fetch Run Time Move Copy
root stack ev rec tail l Nest Chain Res X Buf Byte.
destruct(Tables x Prefix On TimeX LiveX a Eq)as(Floor& (e&r&aa&ak&_&_&_&L) &Core).
pose proof L as((E&_) &T&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YF in E,A;rewrite A in E;injection E as<-.
pose proof T as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yfw input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
unfold w2w in Fetch.
assert(C:Ycr a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns&R&All).
exists owns;split;[exact(Ya4 x a bs tx msg fence first Eq owns R)|].
intros p rr I b len Item;apply(All p rr I b len).
change(Yev(Yl x)p b len);rewrite<-Eq;exact Item. }
assert(Ba:Yad a ev)by(change(Yad(Yl a)ev);rewrite Eq;exact Buf).
pose proof(Yic a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
destruct Byte as[Acc|Code].
- exact(YiV4 input ctxt s0 k a u(w2n op)lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Acc Site U P Floor Order Nest X C Handles(proj2 L)Ba Fetch Run Time).
- rewrite Code in Fetch.
exact(YiV6 input ctxt s0 k a u lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D(Copy(or_introl Code))Site U P Floor Order Nest X C Handles(proj2 L)Ba Fetch Run Time).
Qed.
End QcVd.
Module QwJ.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qb3Q QaA Qcy Qgo QbT Qar QT Qc7 QU QcGR QcGE Qb3n QcGT Qax QbF Qan Qap QcGS QaT QaF Qaj Qbi QQ Qcz Qk1 Qbr QTm QuU Qab Qai QdB QOq Qce Qaf QJ QZ9 Q1W QcN Qic Qaa QN QG QbK8 QdX Qad.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation pre_getter:=(Yi guestFn_get_pre_state_account).
Import Parameters.
 
Definition Ygl {F}(start:state 64 F)root en:=exists out,reached QG.entry_call start Yas out/\reached Yas out root en.
Lemma Y0L input ctxt s0 k root after p en pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygl start root after ->reached root after p en ->Ybc start pl ->exists nib,FLOOKUP(globals en)YaH=Some(ValWord nib) /\w2n nib+64<=w2n pl.
Proof.
intros D start(out&R&Sub)To Bound.
pose proof(Yn _ _ _ _ _ _ Sub To)as Later.
destruct(YEv input ctxt s0 k out p en D R Later)as(bs&nib&B&N&Fit).
exists nib;split;[exact N|apply(Bound nib);rewrite(Yk5 input ctxt s0 k out en p D R Later)in N;exact N].
Qed.
Theorem YiV9 input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->Ygl start getter en ->reached QG.entry_call start getter en ->
(forall x,reached getter en after_block_read x ->Yd8(w2n a)(globals x)) ->scratchStart<=w2n a ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")key ->Yb6 20 owns key ->Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->memory mid a=memory en a.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Order High Run Time Room Sub Addr Operand Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
set(watch:=fun _:word 64=>False).
assert(Updates:Yer0 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch getter).
{ split.
- exact(Y7a getter en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
watch(or_intror(or_introl eq_refl))Me Sub(fun _ E=>False_rect _ E) (ex_intro _ key(conj Addr Operand))).
- intros child x z v Kind At Ev Cut Reg.
destruct(Y0L input ctxt s0 k _ en child x pl D Origin At Nib)as(nib&Bound&Gap).
split;[|contradiction].
exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind ltac:(apply Sub;left;left;left;right;right;right;right;right;auto)D(Yn _ _ _ _ _ _ Root At)Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut). }
set(Q:=fun x:state 64 HostMemory.HostMemory=>memory x a=memory en a).
refine(proj1(Yer3 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch Room(Sub _ _(or_intror(conj eq_refl eq_refl))) (fun x(bad:watch x)=>False_rect _ bad)getter nonce_getter_checked Q mid val _ _ _ Me Run Time Updates Init eq_refl)).
- intros x z h top Reg Heap[Mem|(Site&v&Empty)]Prior;unfold Q in*;[now rewrite Mem|].
rewrite(YfqK input ctxt s0 k x z v a D(Yn _ _ _ _ _ _ Root Site)High Empty);exact Prior.
- intros site f args x body ls rt r z ->Visit Here Enter call Ev Flow Cut Reg Prior;unfold Q in*.
rewrite(YhqJ en x z getter site args body ls rt r bs tx msg fence first owns a(or_intror(or_introl eq_refl))Me Visit Here Enter(proj1 Reg)High Ev Flow);exact Prior.
- intros body x z v[->| ->]Site Ev Cut Reg Prior;unfold Q in*.
+destruct(Order x Site)as(fp&sp&Fp&Sp&Range).
destruct(proj1 Reg)as(h&os&fs&warm&Ptr&_&Max&BL&TL&MF&Fst&Limit&_).
destruct(Y0L input ctxt s0 k getter en after_block_read x pl D Origin Site Nib)as(nib&Bound&Gap).
enough(Above:w2n nib+64<=w2n a)by(rewrite(Ye0g input ctxt s0 k x z v nib a h sp lower D(Yn _ _ _ _ _ _ Root Site)High Ptr Max Sp(proj2 Range)U P Cut Bound Above Ev);exact Prior).
change(w2n Yz<=w2n a)in High;lia.
+destruct ProofBatch0118.QcGT.pre_read_excludes_storage as(Closed&Base&Mark);pose proof(YaU _ _ Closed _ _ _ _(proj1 Me)Base Site)as Off;congruence.
Qed.
Theorem YiVA input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->Ygl start getter en ->reached QG.entry_call start getter en ->YH ev ->w2n rec+104<=w2n ev ->Ya5 en ev rec ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")key ->Yb6 20 owns key ->Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Ya5 mid ev rec.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Fr Gap St Run Time Room Sub Addr Operand Init.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ C _ _ Root)as Ce.
pose proof St as(Ev&Cur&Empty&Stack).
pose proof Stack as(b&h&c&fp&top&_&_&_&_&_&_&_&Top&Fp&Lo&Ord&Hi).
assert(Ord0:Yd8(w2n ev)(globals en))by(exists fp,top;auto).
assert(Keys:=fun key I=>YhqO en mid _ key Ce I Run).
split;[unfold YF in*;rewrite Keys by(now left);exact Ev|split;[rewrite Keys by(right;now left);exact Cur|split]].
- destruct Empty as(w&E);exists w;rewrite Keys by(right;right;now left);exact E.
- apply(YfBP en mid ev Stack).
+intros a Field;pose proof(proj2(Yevg ev rec a Fr Gap Field))as Above.
assert(Order:Yd8(w2n a)(globals en))by(exists fp,top;split;[exact Fp|split;[exact Top|lia]]).
refine(YiV9 input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a
D U P Nib Sponge Bl Arr Floor Origin Root(fun x At=>YhqK en x _ Ce Order At)_ Run Time Room Sub Addr Operand Init).
exact(N.le_trans _ _ _(proj1 Fr)Above).
+destruct(YhqL en mid _ val Ce Ord0 Run)as(fp1&sp1&Fp1&Sp1&Range).
rewrite Keys in Fp1 by(right;right;right;now left);rewrite Fp in Fp1;injection Fp1 as<-.
exists fp,sp1;split;[rewrite Keys by(right;right;right;now left);exact Fp|auto].
Qed.
Lemma wrapper_under_output input ctxt s0 k lower root after msg packet:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
wrapper_packet_origin start lower root after msg packet ->Ygl start root after.
Proof.
intros D start(site&ls&ret&At&Enter&Run&Time&Named&Heap&Path).
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yh)as C.
assert(Wrapper:reached QG.entry_call start Ybf(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct block_output_dominates_messages as(Closed&Base&Bad&Only&_).
destruct(Yfo _ _ _ Closed _ _ _ _ C Base Bad Wrapper)as(q&out&Mark&R&Sub).
pose proof(Yc4 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exists out;exact(conj R(Yn _ _ _ _ _ _ Sub Path)).
Qed.
End QwJ.
Module QcVe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb3Q Qcy QbP QT Qag Qav Qan Qaj QQ Qcz Qai Qaf QJ Qwh Qcn QaR QN QG Qb3P Qcu Qgc Qgn.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yh.
Import lemmas.
Import alignment.
Import alignment.
Theorem YiVB body input ctxt s0 k en last lower bs tx msg fence first nib rv(owns:word 64->N->Prop):
(body=after_block_read \/body=Yi guestFn_ws_storage_root_of) ->owns(n2w 88)(w2n bs+80-88) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in
lo<=w2n bs ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Y7 en bs tx msg fence first owns ->evaluate(body,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->Yax en ->Yax last.
Proof.
intros Kind Prefix D start At Nib lo L U P Inv Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base;pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof Inv as(hp&os&fs&ws&Hp&Al&Hi&BsFit&TxFit&MF&Fst&Top&_).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;destruct Kind as[->| ->].
- apply(YjW en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in*;try assumption;lia.
- apply(YDL en last x rv C);[|exact Run].
apply(YD1 input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in*;try assumption;lia. }
destruct(Yhw body en last(w2n hp)rv C ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity)
(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keys:forall g,List.In g[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals last)g=FLOOKUP(globals en)g).
{ intros g In;pose proof witness_registration_names as All;rewrite forallb_forall in All;specialize(All g In).
apply andb_true_iff in All as(A&S);apply andb_true_iff in A as(G&W).
assert(K:keeps_key g YqG body=true)by(destruct Kind as[->| ->];assumption).
exact(Yar _ _ G(body,en)C K _ _ Run).
}
refine(YMZ en last bs tx msg fence first hp next owns hp 0 lo Inv Hp H(proj1 Span)ltac:(left;lia) (or_intror eq_refl)_ _ Dom Byte L(or_intror Prefix) (fun a X Y _=>Old a X Y)).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
Qed.
End QcVe.
Module QXE.
Import QwJ.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qb3Q QaA Qar QT QU Qb3n QbF Qan Qaj QaU QQ Qb3R Qab Qai QdB Qao QJ Qwh QcVe Q1W QcN Qic Qaa QaR QN QG Qbo QdX Qcu.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yh guestAst.
Import QcGE QcGF.
Section ReadLinks.
Variable deploy:prog 64.
Definition YiVC {F}(en:state 64 F)lower bs tx msg fence first owns:=forall site args x body ls rt r z,reached deploy en site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->Y7 call bs tx msg fence first owns ->Yax call ->Yax z.
Theorem YiVD(Choice:YU4 deploy)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val(watch:word 64->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->Ygl start deploy en ->reached QG.entry_call start deploy en ->evaluate(deploy,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(forall a,watch a ->w2n a+8<=w2n packet) ->Yer0 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch deploy ->YiVC en lower bs tx msg fence first owns ->Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Yax en ->Yax mid/\Ybs mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\(forall a,watch a ->memory mid a=memory en a).
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Before Updates Sets Init Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Included;left;left;left;right;right;right;right;right;auto).
refine(Yer4 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch Room(Included _ _(or_intror(conj eq_refl eq_refl)))Before
deploy ltac:(destruct Choice as[->|[->| ->]];[exact deployable_body_checked|exact nonce_getter_checked|exact ProofBatch0118.QcGF.pre_getter_checked])Yax mid val _ _ _ Me Run Time Updates Init Links).
- intros s t h top Reg Frame Q.
pose proof(proj1 Reg)as(h0&os&fs&ws0&Ptr&_&_&_&_&Fm&Ff&Fh&_).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as ->.
destruct Frame as[H T A S B G Dom Byte Keep].
exact(Yf3e s t bs tx msg fence first h top owns h 0(proj1 Reg)H T(proj1 S)ltac:(lia) (or_intror eq_refl)B G Dom Byte(fun a Bound _=>Keep a Bound)Q).
- intros site f args x body ls rt r z ->Site Args Enter call Body Flow Cut Reg Q.
exact(Sets site args x body ls rt r z Site Args Enter Body Flow Cut(proj1 Reg)Q).
- intros child x z v Kind At Ev Cut Reg Q.
destruct(Y0L input ctxt s0 k _ en child x pl D Origin At Nib)as(nib&Bound&Gap).
exact(YiVB child input ctxt s0 k x z lower bs tx msg fence first nib v owns Kind Prefix D(Yn _ _ _ _ _ _ Root At)Bound ltac:(lia)U P(proj1 Reg)Ev Cut Q).
Qed.
Theorem YiVE(Choice:YU4 deploy)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->Ygl start deploy en ->reached QG.entry_call start deploy en ->evaluate(deploy,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(exists key,Ya en(strlit "addr")key/\Yb6 20 owns key) ->YiVC en lower bs tx msg fence first owns ->Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Yax en ->Ybs mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yax mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key Sets Init Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Included;left;left;left;right;right;right;right;right;auto).
refine((fun result=>conj(proj1(proj2 result))(proj1 result))(YiVD Choice input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val(fun _=>False)D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included(fun _ E=>False_rect _ E)_ Sets Init Links)).
- split.
+exact(Y7a deploy en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)Choice Me Included(fun _ E=>False_rect _ E)Key).
+intros child x z v Kind At Ev Cut Reg.
destruct(Y0L input ctxt s0 k _ en child x pl D Origin At Nib)as(nib&Bound&Gap).
split;[|contradiction].
exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind Prefix D(Yn _ _ _ _ _ _ Root At)Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
Qed.
End ReadLinks.
End QXE.
Module QYv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qgg Qc6 Qbd QT QU Qb3n QcR QQ Qab QdB QdT QXE Qb8g QN QaQ Qam.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation setter:=(Yi guestFn_htab_set).
Theorem YiVF {F} deploy(Source:YU4 deploy)(en:state 64 F)lower bs tx msg fence first(owns:word 64->N->Prop)arg:mapped en ->owns bs 80 ->owns tx 72 ->Ya en(strlit "addr")arg ->Yb6 20 owns arg ->YiVC deploy en lower bs tx msg fence first owns.
Proof.
intros M B T0 Addr Operand site args x body ls rt r z At Here Enter call Ev Flow Cut Reg Links.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcD x z(strlit "htab_set")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Ev Flow)as[v ->].
pose proof(YbN deploy en site x _ args body ls rt At Here Enter)as Inside.
assert(Fn:FLOOKUP Yh(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(YerH deploy en call Source(proj1 M)Inside)as(field&holder&dst&key&Kind&Fields).
pose proof Reg as(h&os&fs&warm&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct Kind as[->| ->];cbn[YDU YUy]in Fields;destruct Fields as(G&_&Slot&Dst&Key&Val).
- rewrite Ts in G;injection G as<-;pose proof(Y20 deploy en call arg key Source(proj1 M)Addr Inside Key)as ->.
exact(Yf3v call z bs tx msg fence first owns false(Build_record_table 8 20 24 32)dst arg(n2w 1)v Reg B T0 Links ltac:(intro E;discriminate E)ltac:(left;reflexivity)Slot Mx Dst Key Val(proj1 Operand) (proj2 Operand)Ev).
- rewrite Bs in G;injection G as<-;pose proof(Y20 deploy en call arg key Source(proj1 M)Addr Inside Key)as ->.
exact(Yf3v call z bs tx msg fence first owns true YaF
dst arg(n2w 1)v Reg B T0 Links(fun _=>eq_refl)ltac:(apply in_or_app;right;left;reflexivity)Slot Mx Dst Key Val(proj1 Operand) (proj2 Operand)Ev).
Qed.
End QYv.
Module Q4o.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaA Qar QY QT QU QT0 Qdz QOm QcGP QcGE QcGO Qav QbF Qan QZ Qaj QaD QQ QcGB QDD Qab Qai QbQT QcGr QdB QJ QaV Qac Qah QZi QcGN QCR QcGH QcN QKZ QcGC Qic QiI Qb3o QcGF Qaa QaR Qaq QhQ QG Qaz QdX QaN Qdm QcH.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Definition YiVG {F}(en:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns(seen:word 64->Prop):=let reg:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes in(forall a,seen a ->w2n a+8<=w2n packet) /\
(forall(s t:state 64 F),mapped s ->Yy s=Yy en ->memaddrs s=memaddrs en ->be s=be en ->
(forall key,Yj en msg 32=Word key ->Ya s(strlit "target")key) ->evaluate(YtH(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->reg s ->Yhpl t bs tx msg fence first owns/\reg t/\forall a,seen a ->memory t a=memory s a) /\
Yhpm en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns seen/\ Yhpu en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns seen.
Section Creation.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Definition YiVH msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop):=forall en mid val packet stop,let child:=Yi guestFn_process_create_message in
let owns:=Yah base packet stop in
let registered:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
Ya en(strlit "msg")msg ->YCe en bs tx log msg fence first owns ->wrapper_packet_origin start lower child en msg packet ->reached QG.entry_call start child en ->evaluate(child,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->registered en ->forall target sender(YKj:word 64->N->Prop),let protected:=fun b len=>owns b len \/YKj b len in
Yj en msg 32=Word target ->Yj en msg 16=Word sender ->Y7 en bs tx msg fence first protected ->Yb6 20 protected target ->Yb6 20 protected sender ->let seen:=fun a=>watch a \/a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YQJ msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w in
YiVG en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen/\
(forall st,caller_path(Yn9(strlit "process_message"))Ye5 st creation_body en ->lower<=clock st ->commit_rows st tx fence).
End Creation.
Theorem YiVI input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->YhA start pl ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->(forall a,watch a ->w2n pl<=w2n a) ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
(forall a,watch a ->exists b len,base b len/\YB b len a) ->YbO bs tx log bo arr floor ->(forall a,watch a ->~(w2n log<=w2n a<w2n log+YJ)) ->w2n(YE bs)+52<=w2n arr+128 ->
(forall a,watch a ->w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->YhrH start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch ->YiVH start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch.
Proof.
intros D start U P Digit Nib Sponge Bl Arr Floor Low Included Covered Bounds Away KeyEnd Scratch Sources en mid val packet stop child owns registered Named(Seed&Names&Env&Zero&Loc&SenderSeed)Origin Root Run Time Room Fit Before Init target sender YKj protected TargetCell SenderCell TargetTables TargetQuery SenderQuery seen. unfold child in Root,Origin,Run.
pose proof(Sources en mid val packet stop Origin Root Run Time Room Fit Before Named Zero Env Seed Init
target YKj TargetCell TargetTables TargetQuery)as Published.
assert(Protect:forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->protected b len).
{ intros b len[B|I];left;[left;now apply Included|now right]. }
pose proof TargetTables as(h0&os0&fs0&ws0&Ptr0&_&_&Bt&Tf&Fm&Mf&_).
assert(BoundTarget:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite Yq by(pose proof(w2n_lt packet);lia);reflexivity).
assert(BoundRecipient:w2n(msg+n2w 24)%w=w2n msg+24)by(rewrite Yq by(pose proof(w2n_lt packet);lia);reflexivity).
assert(FieldSpan:forall a,a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YQJ msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w ->w2n fence<=w2n a/\w2n a+8<=w2n msg+176).
{ intros a[->|[->|[Field|[->| ->]]]];[lia|lia|exact(YhpF en msg fence a(proj1 Env)Field)|rewrite Yq by(pose proof(w2n_lt packet);lia);lia|rewrite Yq by(pose proof(w2n_lt packet);lia);lia]. }
assert(BeforeSeen:forall a,seen a ->w2n a+8<=w2n packet)by(intros a[W|Fields];[exact(Before a W)|pose proof(FieldSpan a Fields);lia]).
assert(LowSeen:forall a,seen a ->w2n pl<=w2n a)by(intros a[W|Fields];[exact(Low a W)|pose proof(FieldSpan a Fields);lia]).
assert(AwaySeen:forall a,seen a ->~(w2n log<=w2n a<w2n log+YJ)).
{ intros a[W|Fields];[exact(Away a W)|pose proof(FieldSpan a Fields)as FieldRange;destruct Bounds as(_&H&BoArr&ArrTx&_);lia]. }
assert(Saved:forall a,seen a ->exists b len,protected b len/\YB b len a).
{ intros a[A|Fields].
- destruct(Covered a A)as(b&len&R&C);exists b,len;exact(conj(or_introl(or_introl R))C).
- exists fence,(w2n first-w2n fence);split;[apply Protect;left;right;auto|pose proof(FieldSpan a Fields);unfold YB;lia]. }
assert(BroadKey:YhpI en bs tx msg fence first protected).
{ exists target,(fun _ _=>False);split;[exact TargetCell|split].
- apply(YdY en bs tx msg fence first protected _);[intros b len[O|[]];exact O|exact TargetTables].
- destruct TargetQuery as(FitK&Words);split;[exact FitK|].
intros a W;destruct(Words a W)as(b&len&O&C);exists b,len;exact(conj(or_introl O)C). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(Nonce:Yhpn en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen(fun st=>commit_rows st tx fence)).
{ intros nonce fin v key extra wide NAt NEv NEnd Key Query Nr Cold;split.
2:{ intros u z value Visit Arg R C Ev.
pose proof(Yn _ _ _ _ _ _ NAt Visit)as Path.
destruct(YlU(Yi guestFn_process_create_message)en _ u log(proj1(path_mapped _ _ _ _ M Root))ltac:(split;reflexivity)Path Names)as(J&Cap).
destruct Bounds as(Lo&End&Hi&Tx&Lim).
pose proof(proj1 R)as(h&os&fs&warmRows&Ptr&_).
assert(Ready:commit_rows u tx fence).
{ split;[exact(proj1 C)|exists h;exact(conj Ptr(YOo u bs tx msg fence first wide fence h(proj1 R)Ptr(proj2 C)))]. }
refine(YfsQ u z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen key value(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Path))(Arg key Key)Query _ Room _ AwaySeen
Lo ltac:(lia)ltac:(lia)ltac:(lia)J Cap R Ready Ev).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b&len&Rb&FitB);exists b,len;exact(conj(or_introl Rb)FitB). }
intros getter z value GAt Arg R ColdG Ev.
pose proof(Yn _ _ _ _ _ _ NAt GAt)as Path.
pose proof(YaO _ _ _ _ GAt)as T;rewrite NEv,Ev in T;cbn[snd]in T.
refine(nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen getter z value key
D U P Nib Sponge Bl Arr Floor _(Yn _ _ _ _ _ _ Root Path)Ev ltac:(lia)Room(fun a W=>conj(LowSeen a W)(BeforeSeen a W))_ _(Arg key Key)Query R ColdG).
- destruct Origin as(site&ls&ret&V&E&Ex&C&N&Hp&Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier Path))))))).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b&len&Rb&C);exists b,len;exact(conj(or_introl Rb)C). }
set(reg:=fun st:state 64 HostMemory.HostMemory=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first protected packet(w2n stop-w2n packet)).
assert(Mark:forall s t,mapped s ->Yy s=Yy en ->memaddrs s=memaddrs en ->be s=be en ->
(forall key,Yj en msg 32=Word key ->Ya s(strlit "target")key) ->evaluate(YtH(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->reg s ->Yhpl t bs tx msg fence first protected/\reg t/\forall a,seen a ->memory t a=memory s a).
{ intros s t Ms Data Dom Byte Target Eval R.
destruct(YhqH en s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected
Protect Ms R BroadKey Data Dom Byte Target Eval)as(Cold&NamedKey&KeptKey&Rt&Keep).
split;[exact(conj NamedKey(conj KeptKey(Cold(proj1 Seed))))|].
split;[exact Rt|intros a W;destruct(Saved a W)as(b&len&O&C);exact(Keep b len a O C)]. }
assert(RouteRows:forall st,caller_path(Yn9(strlit "process_message"))Ye5 st creation_body en ->lower<=clock st ->commit_rows st tx fence).
{ exact((fun s Path Cut=>YhqF en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen s(fun st=>commit_rows st tx fence)
(path_mapped _ _ _ _ M Root)Named(proj1(proj1 Seed))Path Cut(Protect _ _(or_intror(conj eq_refl eq_refl)))Room BeforeSeen
ltac:(intros x y E Q;change(commit_rows(Yl y)tx fence);now rewrite E)ltac:(intros x y Ms Data Dom Byte Bound Eval Rx;destruct(Mark x y Ms Data Dom Byte Bound Eval Rx)as(K&Ry&_);exact(conj K Ry))Nonce(conj TargetTables(proj2 Init)))). }
assert(Hashed:Yhpz en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen).
{ refine(YhqE en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen(path_mapped _ _ _ _ M Root)_ Names Bounds Room BeforeSeen _ AwaySeen _(fun u V=>wrapper_path_key input ctxt s0 k lower _ en msg packet _ u D Origin V)KeyEnd _(or_intror(or_introl eq_refl)) (ex_intro _ target(conj TargetCell TargetQuery))_).
- exact Protect.
- exact Saved.
- intros extra x out key v Cover Visit Arg Query R Ev Cut.
refine(Yhpx input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop extra seen x out v key
D U P Nib Sponge Bl Arr Floor _(Yn _ _ _ _ _ _ Root Visit)Ev Cut Room(fun a W=>conj(LowSeen a W)(BeforeSeen a W))_ _ Arg Query R).
+destruct Origin as(site&ls&ret&V&E&Ex&C&N&Hp&Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier Visit))))))).
+intros b len B;apply Cover,Protect;exact B.
+intros a W;destruct(Saved a W)as(b&len&Rb&C);exists b,len;exact(conj(Cover _ _ Rb)C).
- intros a[W|Fields];[exact(Scratch a W)|right;pose proof(FieldSpan a Fields)as FieldRange;destruct Bounds as(_&_&_&TxEnd&_);lia].
- destruct Published as((Opened&Replay) &Deposit);split;[split;[|exact Replay]|exact Deposit].
exact(YhrF input ctxt s0 k lower en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen
D U P Origin Root(Protect _ _(or_intror(conj eq_refl eq_refl)))Room Fit BeforeSeen Saved Digit Nib Sponge Bl Arr Floor LowSeen Protect(or_intror(or_intror(or_introl eq_refl))) (or_intror(or_introl eq_refl))Zero(ex_intro _ target(conj TargetCell TargetQuery)) (or_intror(or_intror(or_intror(or_intror(or_intror eq_refl))))) (ex_intro _ sender(conj SenderCell SenderQuery)) (or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))Env(fun a W=>or_intror(or_intror(or_intror(or_introl W))))AwaySeen Bounds Names RouteRows Replay Opened). }
assert(Calls:Yhpu en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen).
{ refine(Yhq0 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen start
M(Yae _ _ _ D)Root _(Protect _ _(or_intror(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)ltac:(lia)_ Hashed).
- left;left;apply Included;left;left;right;right;right;right;right;auto.
- intros a W;pose proof(LowSeen a W);pose proof(BeforeSeen a W);lia. }
split;[|exact RouteRows].
exact(conj BeforeSeen(conj Mark(conj(YhqG en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen(fun st=>commit_rows st tx fence)Nonce)Calls))). Qed.
End Q4o.
Module QcVf.
Import QQO.
Import Base Classical.
Import words.
Import panSem.
Import Qbo Qmi QY QZ.
Import alignment.
Open Scope N_scope.
Import QT0 QdB.
Definition YiVJ(msg te a:word 64):=YQJ msg te a \/a=(msg+n2w 24)%w \/a=(msg+n2w 32)%w \/a=(msg+n2w 16)%w.
Definition YiVK {F}(s:state 64 F)msg te owns:=YhpG s msg te/\Yj s msg 24=Word(n2w 0) /\
(exists key,Yj s msg 32=Word key/\Yb6 20 owns key) /\
Yy7 s msg/\(exists sender,Yj s msg 16=Word sender/\Yb6 20 owns sender/\aligned 3 sender/\owns sender 24).
Lemma YiVL {F}(s t:state 64 F)msg te owns:YiVK s msg te owns ->
(forall a,YiVJ msg te a ->memory t a=memory s a) ->YiVK t msg te owns.
Proof.
intros(E&Zero& (k&Addr&Q) &Loc&src&FromCell&Src)Keep.
split;[apply(YhpH s t msg te E);intros a W;apply Keep;now left|].
split;[unfold Yj;rewrite(Keep _(or_intror(or_introl eq_refl)));exact Zero|].
split.
- exists k;split;[unfold Yj;rewrite(Keep _(or_intror(or_intror(or_introl eq_refl))));exact Addr|exact Q].
- split;[exact(YII s t msg(Keep _(or_intror(or_intror(or_introl eq_refl))))Loc)|].
exists src;split;[unfold Yj;rewrite(Keep _(or_intror(or_intror(or_intror eq_refl))));exact FromCell|exact Src].
Qed.
Lemma YiVM {F}(s:state 64 F)msg te owns a:YiVK s msg te owns ->YiVJ msg te a ->w2n te<=w2n a/\w2n a+8<=w2n msg+176.
Proof.
intros Seed[Env|Rest];[exact(YhpF s msg te a(proj1(proj1 Seed))Env)|].
destruct(proj1(proj1 Seed))as(Cap&Gap&_).
change(w2n msg+176<=2952790016)in Cap.
destruct Rest as[->|[->| ->]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YiVN {F}(s t:state 64 F)msg te owns h:YiVK s msg te owns ->w2n msg+176<=w2n h ->table_heap_frame s t h h ->YiVK t msg te owns.
Proof.
intros Seed Room Frame;apply(YiVL s t msg te owns Seed).
intros a W;apply(table_older_words _ _ _ _ Frame).
pose proof(YiVM s msg te owns a Seed W);lia.
Qed.
End QcVf.
Module QcVg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgf QbQW QY QT QU QcR Qap QbG QaU QaN QQ QcGB QcH QaK Qdm Qab QbQT QcG8 Qao QJ QaV Qac Qah QCY QcN QiL QbQV Qaa Qae Qbo Qcu Qtn Qad QcGC Q4o QcVf Qqz.
Open Scope N_scope.
Local Example finish_body:YnD(strlit "create_finish")=Yi guestFn_create_finish.
Proof. vm_compute;reflexivity. Qed.
Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop).
Local Abbreviation reg s:=(Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation linked s:=(reg s/\Yax s).
Definition YiVO:=
(forall(s t:state 64 F),mapped s ->Yy s=Yy entry ->memaddrs s=memaddrs entry ->be s=be entry ->
(forall key,Yj entry msg 32=Word key ->Ya s(strlit "target")key) ->evaluate(YtH(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->linked s ->Yhpl t bs tx msg fence first owns/\linked t).
Definition YiVP:=
(forall s t,reached creation_body entry(YtH(strlit "increment_nonce")[Var Local(strlit "target")])s ->Yhpl s bs tx msg fence first owns ->linked s ->evaluate(YtH(strlit "increment_nonce")[Var Local(strlit "target")],s)=(None,t) ->lower<=clock t ->linked t).
Definition YiVQ:=
(forall q args s child ls rt r z,reached creation_body entry q s ->YN q(strlit "state_restore")args ->QJ.entry_call s(strlit "state_restore")args child ls rt ->let call:=set_locals ls(dec_clock s)in evaluate(child,call)=(r,z) ->Yaf r ->lower<=clock z ->linked call ->Yax z/\Yka call z).
Definition YiVR:=
(forall s ls rt child z,caller_path(Yn9(strlit "process_message"))Ye5 s creation_body entry ->reached creation_body entry Ye5 s ->QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Ycj ls rt ->let call:=set_locals ls(dec_clock s)in Ya call(strlit "msg")msg ->evaluate(Ycj,call)=(Some(panSem.Return(ValWord child)),z) ->lower<=clock z ->linked call ->reg z ->YiVK call msg fence owns ->linked z).
Variable watch:word 64->Prop.
Definition YiVS:=
(forall site fin hp len value,reached creation_body entry(Yi guestFn_set_code)site ->Yhpt entry msg watch site hp ->Ya site(strlit "code")hp ->Ya site(strlit "code_len")len ->w2n len<=65536 ->w2n hp+w2n len<=w2n Yz ->evaluate(Yi guestFn_set_code,site)=(Some(panSem.Return value),fin) ->lower<=clock fin ->linked site ->linked fin).
Theorem YiVT last val:mapped entry ->evaluate(creation_body,entry)=(Some(panSem.Return val),last) ->lower<=clock last ->owns packet bytes ->w2n msg+176<=w2n packet ->YhR entry(strlit "evm_empty") ->
(forall s t fr,reached creation_body entry QaK.Ycj s ->evaluate(QaK.Ycj,s)=(Some(panSem.Return(ValWord fr)),t) ->YH fr) ->Ya entry(strlit "msg")msg ->storage_before entry tx fence ->YiVK entry msg fence owns ->(forall a,YiVJ msg fence a ->watch a) ->YiVG entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch ->YiVO ->YiVP ->YiVQ ->YiVR ->YiVS ->linked entry ->linked last.
Proof.
intros M Run Time Owned Room Empty Place Msg Storage Fields Observed(Before&SavedMark&SavedNonce& (SavedProcess&SavedRestore) &SavedInstall)Mark Nonce Restore Process Install Init.
set(P:=fun s:state 64 F=>linked s/\forall a,watch a ->memory s a=memory entry a).
assert(Same:forall s t,Yl t=Yl s ->P s ->P t).
{ intros s t E((R&W) &Old);split;[split|intros a K;exact(eq_trans(f_equal(fun z=>memory z a)E)(Old a K))];[exact(Ygb s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycc s t E W). }
assert(Heap:forall s,P s ->exists h,Yo s h/\alignment.aligned 3 h/\w2n h<=w2n Yz).
{ intros s(((G&_) &_) &_);destruct G as(h&old&fresh&warm&Ptr&Al&Max&_);exists h;auto. }
assert(Transfer:forall s t h,mapped s ->table_heap_frame s t h h ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->P s ->P t).
{ intros s t h Ms Fr A I((R&W) &Old);split;[split|];[exact(YgM s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr A I)| |].
exact(YtM s t bs tx msg fence first owns _ _(proj1 R)Fr W).
pose proof(proj1 R)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(table_heap_before _ _ _ _ Fr)as Eq;pose proof(eq_trans(eq_sym Ptr)Eq)as Ident;injection Ident as<-.
intros a K;rewrite(table_older_words _ _ _ _ Fr);[exact(Old a K)|pose proof(Before a K);pose proof(Fits packet bytes Owned);lia]. }
assert(Move:forall s t,mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E D B Ps;destruct(Heap _ Ps)as(h&Ptr&Al&Max).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
apply(Transfer s t h Ms);[constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact D|exact B|intros a _;now rewrite Mem]|now rewrite Gl|now rewrite Gl|exact Ps]. }
refine(proj1(Yhpf entry last val P M Run Same Move _ Empty Heap Transfer _ _ Place msg tx fence(fun s=>Yhpl s bs tx msg fence first owns)Msg Storage _ _ _(conj Init(fun _ _=>eq_refl)))).
- intros s v Ms Ps.
destruct(Heap s Ps)as(h&Ptr&A&Lim).
assert(Names:forall k,k<>strlit "ev" ->FLOOKUP(globals(set_global(strlit "ev")v s))k=FLOOKUP(globals s)k).
{ intros k K;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ev"=k));congruence. }
apply(Transfer s _ h Ms);[|apply Names;discriminate|apply Names;discriminate|exact Ps].
constructor;[exact Ptr|unfold Yo;rewrite Names by discriminate;exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|apply Names;discriminate|apply Names;discriminate|reflexivity|reflexivity|reflexivity].
- intros q args Here s child ls rt r z At(L&Old)Enter E Flow.
pose proof(YbN creation_body entry q s(strlit "state_restore")args child ls rt At Here Enter)as Visit.
pose proof(YaO _ _ _ _ Visit)as T;rewrite Run,E in T;cbn[snd]in T.
pose proof(Same s(set_locals ls(dec_clock s))eq_refl(conj L Old))as(Lc&Oc).
destruct(SavedRestore q args s child ls rt r z At Here Enter E Flow ltac:(lia)(proj1 Lc))as(Rz&Keep).
exact(conj(conj Rz(proj1(Restore q args s child ls rt r z At Here Enter E Flow ltac:(lia)Lc)))(fun a K=>eq_trans(Keep a K)(Oc a K))).
- intros q args s body ls rt r z child message Original BoundMsg Here At Ps Active Fr Enter E Flow.
unfold Ya in Original,Msg;rewrite Msg in Original;injection Original as<-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Fn:body=Yi guestFn_create_finish).
{ rewrite(YDT _ _ _ _ _ _(proj1 Ms)Enter).
exact finish_body. }
subst body;set(call:=set_locals ls(dec_clock s))in*.
pose proof(YbN creation_body entry q s _ args _ ls rt At Here Enter)as Visit.
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
+destruct(Yg8a P child Fr Move Heap Transfer call z ret Ms Active(Same s call eq_refl Ps)E)as(len&site&done_&Path&Narg&Small&MsgSlot&Act&ExecInit&Exec&Close).
apply Close;pose proof(Yn _ _ _ _ _ _ Visit Path)as To.
assert(Result:reg done_/\Yax done_/\forall a,watch a ->memory done_ a=memory site a).
{ refine(Yf3f site done_ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch len _(path_mapped _ _ _ _ M To)Owned Room Before Narg Small _ Exec I(proj1(proj1 ExecInit))(proj2(proj1 ExecInit))).
intros x fin hp v Step Code Len Range Ptr Addr Rx Ex Link.
pose proof(Yn _ _ _ _ _ _ To Step)as AtSet.
pose proof(YaO _ _ _ _ AtSet)as T;rewrite Run,Ex in T;cbn[snd]in T.
assert(Bound:w2n msg+176<=w2n hp).
{ pose proof(proj1(proj1(proj1 ExecInit)))as(h&os&fs&ws0&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(eq_trans(eq_sym H)Ptr)as Equal;injection Equal as<-;pose proof(Bounds packet bytes Owned);lia. }
assert(Origin:Yhpt entry msg watch x hp).
{ exists call,site,done_,ret;refine(conj Visit(conj Path(conj Exec(conj Step(conj Ptr(conj Addr(conj _(conj Bound(proj2 ExecInit))))))))).
unfold Ya;rewrite MsgSlot;exact BoundMsg. }
destruct(Install x fin hp len v AtSet Origin Code Len Small Range Ex ltac:(lia)(conj Rx Link))as(G&C).
exact(conj G(conj C(proj2(SavedInstall x fin hp len v AtSet Origin Code Len Small Range Ex ltac:(lia)Rx)))). }
exact(conj(conj(proj1 Result)(proj1(proj2 Result)))(fun a K=>eq_trans(proj2(proj2 Result)a K)(proj2 ExecInit a K))).
+change(tag=strlit "EvmErr")in Flow;subst tag.
exact(Yg8f P child Fr Move Heap Transfer call z err Ms(conj(Same s call eq_refl Ps)Active)E).
- intros s t Ms Data Dom Byte Named Eval(Ps&Old).
destruct(SavedMark s t Ms Data Dom Byte Named Eval(proj1 Ps))as(_&_&Keep).
destruct(Mark s t Ms Data Dom Byte Named Eval Ps)as(Key&Pt);exact(conj(conj Pt(fun a K=>eq_trans(Keep a K)(Old a K)))Key).
- intros s t At Key(Ps&Old)Eval;pose proof(YaO _ _ _ _ At)as T;rewrite Run,Eval in T;cbn[snd]in T.
destruct(Yhpp entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch s t(path_mapped _ _ _ _ M At)At ltac:(lia)Key(proj1 Ps)Owned Room Before SavedNonce Eval)as(Rt&Keep).
exact(conj(Nonce s t At Key Ps Eval ltac:(lia))(fun a K=>eq_trans(Keep a K)(Old a K))).
- intros s ls rt fr z Path At Enter Name(R&W)Ev.
pose proof(YbN creation_body entry Ye5 s(strlit "process_message") [Var Local(strlit "msg")]Ycj ls rt At ltac:(split;reflexivity)Enter)as Inside.
pose proof(YaO _ _ _ _ Inside)as Cut;rewrite Run,Ev in Cut;cbn[snd]in Cut.
pose proof(Same s(set_locals ls(dec_clock s))eq_refl(conj R W))as(Lc&Oc).
destruct(SavedProcess s ls rt fr z Path At Enter Name Ev ltac:(lia)(proj1 Lc)Oc)as(Final&Cells).
exact(conj(Process s ls rt fr z Path At Enter Name Ev ltac:(lia)Lc Final(YiVL entry(set_locals ls(dec_clock s))msg fence owns Fields(fun a K=>Oc a(Observed a K))))(fun a K=>eq_trans(Cells a K)(Oc a K))).
Qed.
End Registration.
End QcVg.
Module QcVh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgf Qag Qb5x QmY QbD QaF QQ QaK QaE Qcr Qac Qms QCY QoF Qb5t QcN QiL Qpq QN Qat Qae Qbo Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Lemma YiVU(s t:state 64 F):mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->evaluate(Yo9,s)=(None,t) ->G s ->G t.
Proof.
intros M Owned Room Run(Reg&Links);pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keys:forall k,keeps_key k(fun _=>false)Yo9=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Q;refine(Yar k(fun _=>false)_(Yo9,s)(proj1 M)Q _ _ Run).
apply forallb_forall;intros item _;reflexivity. }
pose proof(YOc _ _ Run)as Mem.
pose proof(proj1 Reg)as(hp&os&fs&warm&Ptr&Al&Max&_).
assert(Heap:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold Yo;rewrite Keys by reflexivity;exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;reflexivity|apply Keys;reflexivity|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[|exact(YtM s t bs tx msg fence first owns hp hp(proj1 Reg)Heap Links)].
apply(YgM s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Heap);apply Keys;reflexivity.
Qed.
Theorem YiVV(s t:state 64 F)rv lower:mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->L s ->
(~YzW s ->~YAy s ->YZ5 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->G t.
Proof.
intros M Owned Room Initial Sites Run Cut.
assert(Same:forall x y,Yl y=Yl x ->G x ->G y).
{ intros x y E(R&W);split;[exact(Ygb x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycc x y E W). }
destruct(YaL YI driver s)as(k&Work).
destruct(classic(YzW s))as[Stopped|More].
{ destruct(proj2(YexP s t rv k M Stopped Run Work))as[E|(ep&fin&E&Root&Back)].
- exact(Same s t E(proj1 Initial)).
- assert(Me:mapped ep)by(change(mapped(Yl ep));now rewrite E).
exact(Same fin t Back(YiVU ep fin Me Owned Room Root(Same s ep E(proj1 Initial)))). }
destruct(classic(YAy s))as[Ready|Other].
2:{ exact(Yi0U bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s t rv lower M Owned Room Initial(Sites More Other)Run Cut). }
refine(proj2(Yexd s t rv k G M Ready Run Work Same _ _(proj1 Initial))).
- intros x y Mx Root;exact(YiVU x y Mx Owned Room Root).
- intros en last err v Eq Arg Body(Re&W).
destruct Ready as(ev&rec&w&Ev&Fr&Low&Emp&Cur&Gap&Rest).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Eq;exact M).
assert(A:YF en ev)by(change(YF(Yl en)ev);rewrite Eq;exact Ev).
assert(Em:Ybh en)by(change(Ybh(Yl en));rewrite Eq;exact Emp).
assert(Cr:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal(@globals _ _)Eq:globals en=globals s);exact Cur).
destruct(YtI en last ev rec err v Me Em A Fr Cr Low Gap Arg Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
pose proof(proj1 Re)as(hp&os&fs&warm&Ptr&Al&Max&_);change(w2n hp<=scratchStart)in Max.
assert(Frame:table_heap_frame en last hp hp).
{ constructor;[exact Ptr|unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;lia]. }
split;[|exact(YtM en last bs tx msg fence first owns hp hp(proj1 Re)Frame W)].
refine(YgM en last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Me Re Owned Room Frame _ _);apply Keys;cbn;tauto.
Qed.
End Driver.
End QcVh.
Module QcVi.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import extra.
Import Qgf Qhr QT QjT Qe5 QBF Qcv QaU QQ Qab QaC Qcr QJ Qac Qms QcPd QoF QcN QiL QN QzX Qay Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Local Abbreviation move:=(YiGH bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns).
Lemma YiVW s t:mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->evaluate(YwS,s)=(None,t) ->L s ->L t.
Proof.
intros Ms Owned Room Run(R&ev&rec&Fr&Low&Gap&Ez&Cz&Bz&Sz).
destruct(YbE _ _ s t None Run Logic.I)as(vs&b&ls&sh&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "frame_exception")=Some([(strlit "err",One)],(Yi guestFn_frame_exception,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(YayN _ _ Shape)as(err& ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
pose proof(YWw en u ev rec err rv Ms Bz Ez Fr Cz Gap Sz eq_refl Body)as Su.
destruct(YtI en u ev rec err rv Ms Bz Ez Fr Cz Low Gap eq_refl Body)as(Keys&Wu).
pose proof(proj1(proj1 R))as(hp&os&fs&warm&Ptr&Al&Max&_).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
split.
- exact(Yi0T bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s(set_locals(locals s)u)hp
Ms Owned Room Dom Byte Ptr Keys(fun p B=>Wu p ltac:(lia))R).
- exists ev,rec;exact(conj Fr(conj Low(conj Gap Su))).
Qed.
Definition YiVX(ep:state 64 F)lower:=forall en r z,reached YfN ep finish_body en ->child_run YGS(set_var(strlit "err2")(ValWord(n2w 0))ep)finish_body en ->Yl en=Yl ep ->evaluate(finish_body,en)=(r,z) ->Yaf r ->lower<=clock z ->G en ->L z.
Lemma YiVY ep t lower:mapped ep ->owns packet bytes ->w2n msg+176<=w2n packet ->evaluate(YfN,ep)=(None,t) ->lower<=clock t ->G ep ->YiVX ep lower ->L t.
Proof.
intros M Own Room Arm Cut(Reg&Links)Body.
destruct(YbMR _ _ _ _ _ _ _ _(reached_root YfN ep)Arm)as(v&u& [= <-] &Invoke&Run& ->).
destruct(Yg9v _ _ _ _(proj1(path_mapped _ _ _ _ M Invoke))Invoke Run)as(en&Here&Edge&Entry&Out).
change(Yl en=Yl ep)in Entry.
assert(Ge:G en).
{ split;[exact(Ygb ep en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Reg)|exact(Ycc ep en Entry Links)]. }
change(lower<=clock u)in Cut.
destruct Out as[(rv&z&Ret&Exit&Time)|(exn&z&Throw& (h&last&Caught&H&Err&Hand&End) &Time)].
- exact(move z(YcQ ep u(strlit "err2"))Exit(Body en _ z Here Edge Entry Ret Logic.I ltac:(lia)Ge)).
- apply(move last(YcQ ep u(strlit "err2"))End).
exact(YiVW h last(path_mapped _ _ _ _ M Caught)Own Room Hand(move z h H(Body en _ z Here Edge Entry Throw eq_refl ltac:(lia)Ge))).
Qed.
End Driver.
End QcVi.
Module QcVj.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbH QT QU QmG Qap QaF QQ Qab QJ QcTn QcN Q76 Qb4B Qayc QN Qb9k Qae Qcu.
Open Scope N_scope.
Local Abbreviation success:=(Yi guestFn_incorporate_child_on_success).
Local Opaque evaluate Yh guestAst.
Section Merge.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
End Merge.
End QcVj.
Module QcVk.
Import panLang.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qbd QY QT Qa2 QZ Qd6 QQ QbDE QaE Qb9 Q7S QcN Qayc QN Qaq Qas Qat QaQ Qae Qea Qbq QaW QeQ Qcp Qcu.
Open Scope N_scope.
Import QcTn.
Import SourceSemantics Parameters.
Local Opaque evaluate Yh.
Section Rollback.
Context {F:Type}(call:state 64 F)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
End Rollback.
End QcVk.
Module QcVl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qom QU QcR QbD Qap QakJ QakK Qak QaF QaU QQ QTD Qhy QaE QdT QbB QJ QcTn Qwh Q7w QcN Q9Z Q8b Qayc Qbh QN Qaq QvT Qat Qae Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters.
Import alignment.
Section Retdata.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation reg s:=(@Ybs F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Lemma YiVZ(s t:state 64 F)ev dst cap len rv:mapped s ->w2n msg+176<=w2n packet ->YF s ev ->YH ev ->Ya s(strlit "n")len ->eval s(Ya9(strlit "ev")216)=Some(ValWord cap) ->eval s(Ya9(strlit "ev")144)=Some(ValWord dst) ->len<>n2w 0 ->w2n len<=w2n cap ->Yevl bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns s dst(w2n cap) ->evaluate(Yi guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->Yax s ->Yax t.
Proof.
intros M Room Ev Fr Arg Cap Dst NZ Fits(After&Bounds&Separated&Catalog)Run(Tables&Original)Links.
pose proof Tables as(hp&os&fs&ws0&Ptr&Al&Max&BsEnd&TxEnd&Fence&Msg&FF&_).
pose proof(Bounds hp Ptr)as Fit.
pose proof(Ydgt s t len rv M Arg Run)as Len.
assert(Small:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Len;change(dimword 64)with 18446744073709551616;lia).
destruct(YaL YI(Yi guestFn_set_retdata)s)as(k&Work).
destruct(Ydg3 s t ev dst cap len rv k(proj1 M)Ev Arg Cap Dst NZ Fits Small ltac:(pose proof(w2n_lt hp);lia)Run Work)as(_&Keys&_&Keep).
assert(Top:Yo t hp)by(unfold Yo;rewrite Keys;exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Outside:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n dst \/w2n dst+w2n cap<=w2n a) ->memory t a=memory s a).
{ intros a Low Sep;apply Keep;[destruct Sep;[left|right];lia|apply(Yqj ev 152 a Fr);[lia|change(w2n hp<=scratchStart)in Max;lia]]. }
destruct Tables as(h&old&fresh&warm&L).
change(YGt s bs tx msg fence first h old fresh warm owns)in L.
pose proof L as(H&_&_&_&_&_&_&_&_&_&Block&Tx&Warm&Gr&_).
pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as<-.
refine(YiPs s t bs tx msg fence first hp old fresh warm owns L _ Keys Dom Byte Links).
intros a[B|[T|[MsgCell|(r&b&n0&I&Seg&Cell)]]];apply Outside;unfold YB in*;try lia;try(left;lia).
- destruct(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I))))as(Base&Width&Wide&Live).
destruct(Ycw s hp _ _ _ _ Live Base Wide b n0 Seg)as(_&_&End);lia.
- pose proof(Separated hp old fresh warm Ptr Block Tx Warm Gr r(in_or_app _ _ _(or_introl I))b n0 Seg)as Far.
unfold YV in Far;destruct Far;[right|left];lia.
Qed.
Theorem YiVa(x z:state 64 F)args body ls rt r ev:mapped x ->owns packet bytes ->w2n msg+176<=w2n packet ->YF x ev ->YH ev ->Ybh x ->QJ.entry_call x(strlit "set_retdata")args body ls rt ->let call:=set_locals ls(dec_clock x)in(forall len cap,Ya call(strlit "n")len ->eval call(Ya9(strlit "ev")216)=Some(ValWord cap) ->len<>n2w 0 ->w2n len<=w2n cap ->exists dst,eval call(Ya9(strlit "ev")144)=Some(ValWord dst) /\
Yevl bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call dst(w2n cap)) ->evaluate(body,call)=(r,z) ->Yaf r ->reg call/\Yax call ->reg z/\Yax z.
Proof.
intros M Owned Room Ev Fr Ew Enter call Reuse Run Flow(Reg&Links).
split.
- exact(proj1(Yg8F bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns(fun _=>False)x z args body ls rt r ev M Owned Room ltac:(intros a Bad;destruct Bad)Ev Fr Ew Enter Reuse Run Flow Reg)).
- destruct Ew as(empty&Empty).
pose proof(proj1 Reg)as(hp&os&fs&warm&Layout).
change(YGt call bs tx msg fence first hp os fs warm owns)in Layout.
pose proof Layout as(Ptr&Al&Max&BsEnd&TxEnd&Fence&Msg&FF&_&_&_&_&_&Gr&_).
pose proof(YDT x _ args body ls rt(proj1 M)Enter)as B.
assert(Decl:YnD(strlit "set_retdata")=Yi guestFn_set_retdata)by(vm_compute;reflexivity).
rewrite Decl in B;subst body.
destruct(QvT.entry_sok x _ args _ ls rt(proj1 M)Enter(strlit "n")One ltac:(vm_compute;reflexivity))as(val&N&Shape).
destruct(Yfh val Shape)as(len& ->).
destruct(YcD x z(strlit "set_retdata")args(Yi guestFn_set_retdata)ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Run Flow)as(rv& ->).
assert(Arg:Ya call(strlit "n")len)by exact N.
assert(Away:forall a,w2n a+8<=scratchStart ->forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w).
{ intros a Low i In;apply(Yqj ev i a Fr);[destruct In as[<-|[<-|[<-|[]]]]|];lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(decide(len=n2w 0))as[->|Nonzero].
+destruct(Y65 call z ev empty rv Arg Ev Empty Run)as(G&W).
refine(Yf3e call z bs tx msg fence first hp hp owns packet bytes(proj1 Reg)Ptr _(N.le_refl _)Room(or_introl Owned)_ _ Dom Byte _ Links).
*unfold Yo;now rewrite G.
*now rewrite G.
*now rewrite G.
*intros a Low _;apply W;apply Away;change(w2n hp<=scratchStart)in Max;lia.
+destruct(YCC call ev 216 M Fr Ev ltac:(lia)eq_refl)as(cap&Cap).
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|ReuseCase].
2:{ destruct(Reuse len cap Arg Cap Nonzero ReuseCase)as(dst&Dst&Area).
exact(YiVZ call z ev dst cap len rv M Room Ev Fr Arg Cap Dst Nonzero ReuseCase Area Run Reg Links). }
pose proof(Ydgt call z len rv M Arg Run)as Len.
assert(Small:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Len;change(dimword 64)with 18446744073709551616;lia).
pose proof Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
destruct(YdgA call z ev hp len cap rv(proj1 M)Ev Ptr Max Lo ltac:(change(dimword 64)with 18446744073709551616;lia)Arg Cap Grow Small Run)as(Keys&Bounds&Destination&Used&Capacity&W).
set(top:=Y93 hp len)in*.
assert(Keep:forall a,w2n a+8<=w2n hp ->memory z a=memory call a).
{ intros a Low;apply W;[now left|apply Away;change(w2n hp<=scratchStart)in Max;lia]. }
refine(Yf3e call z bs tx msg fence first hp top owns packet bytes(proj1 Reg)Ptr _ ltac:(lia)Room(or_introl Owned)_ _ Dom Byte(fun a Bound _=>Keep a Bound)Links);unfold Yo;rewrite Keys,FLOOKUP_UPDATE;reflexivity.
Qed.
End Retdata.
End QcVl.
Module Qqb.
Import QhF Qb5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhr QcR Q0s QMF Qcv FrameIterationWork QbD Qap QaF QbG QaU Qbn QQ Qnr Qhy Qab Qcr Qao QJ QaV Qbu Qac Qah QcVi Qms QcN Qaa QN QP2 Ql3 QbX Qcu.
Import Q86 QhC SiteTracker QAK QQz Qbwf.
Import QcKB QcKC.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters.
Import QcVj QMv Q76 QG QT QU QAv Q7S QcVk Q7w QcVl Q7z QdT QOw.
Import extra.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let step:=fun s t=>G s ->G t.
Lemma YiVb(p:prog 64)x y o:mapped x ->owns packet bytes ->w2n msg+176<=w2n packet ->YevB x y ->evaluate(p,x)=(o,y) ->step x y.
Proof.
intros M Owned Room(Keys&Words)E R.
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
pose proof(proj1(proj1 R))as(hp&os&fs&warm&Ptr&Al&Max&_).
change(w2n hp<=scratchStart)in Max.
exact(Yi0T bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x y hp
M Owned Room Dom Byte Ptr Keys(fun p B=>Words p ltac:(lia))R).
Qed.
Definition YiVc(root:prog 64)(start:state 64 F)lower:=forall site args x body ls rt r z,reached root start site x ->YN site(strlit "state_restore")args ->QJ.entry_call x(strlit "state_restore")args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->step call z.
Definition YiVd(call z:state 64 F) :=owns bs 80/\owns tx 72/\owns fence(w2n first-w2n fence) /\
exists kid h ac sk,Ya call(strlit "child")kid/\YH kid/\
YeV call h kid ac sk/\Ybg call kid msg/\G z.
Definition YiVe(z:state 64 F) (call:state 64 F) :=G z/\forall a,w2n a+8<=w2n tx ->memory z a=memory call a.
Definition YiVf(r:option(result 64)) (x call z:state 64 F) (f:funname) (args:list(exp 64)):=if bool_decide(f=strlit "set_retdata")then
G call ->exists ev,YF x ev/\YH ev/\
(args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->Yg8D bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call ev)else if bool_decide(f=strlit "rollback_child_access")then(~exists child,Ya call(strlit "child")child/\YIp(memory call)child 168 264/\YIp(memory call)child 176 272) ->G call ->YiVd call z
else if bool_decide(f=strlit "incorporate_child_on_success")then
G call ->exists parent,YF call parent/\YH parent/\(~Yevd call parent ->YiVe z call)else if bool_decide(f=strlit "create_finish")then
G call ->exists child,YF call child/\YH child/\
(forall v,r=Some(panSem.Return v) ->Yi0A call bs tx msg fence first child)else step call z.
Lemma YiVg initial site x body ls rt f args r z lower:mapped initial ->reached QG.entry_call initial site x ->YN site f args ->lower<=clock z ->mapped x ->owns packet bytes ->w2n msg+176<=w2n packet ->Ybh x ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->YE6 call lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns body ->YiVf r x call z f args ->step call z.
Proof.
intros M0 Visit SiteName Time Mx Owned Room Empty Enter call Body End All Site R.
unfold YiVf in Site.
destruct(bool_decide(f=strlit "set_retdata"))eqn:Rd.
- apply bool_decide_spec in Rd;subst f.
destruct(Site R)as(ev&Active&Placed&Reuse).
refine(YiVa bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
x z args body ls rt r ev Mx Owned Room Active Placed Empty Enter _ Body End R).
intros len cap Arg Cap NZ Fits.
destruct(decide(args=[Var Local(strlit "empty");panLang.Const(n2w 0)]))as[->|Nonliteral].
+destruct(QarJ.Ye4h x _ body ls rt(proj1 Mx)Enter)as(src&size&Args&_&N).
cbn[extra.OPT_MMAP]in Args;destruct(eval x(Var Local(strlit "empty")))in Args;[|discriminate].
injection Args as _ E;subst size;change(FLOOKUP ls(strlit "n")=Some(ValWord len))in Arg.
exfalso;apply NZ;unfold ValWord in N,Arg;congruence.
+exact(Yg8E bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns(set_locals ls(dec_clock x))ev len cap Mx Active Placed(Reuse Nonliteral)Cap NZ Fits).
- destruct(bool_decide(f=strlit "rollback_child_access"))eqn:UndoAccess.
+apply bool_decide_spec in UndoAccess;subst f.
destruct(YcD x z(strlit "rollback_child_access")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
assert(B:body=Yi guestFn_rollback_child_access)by(rewrite(YDT _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
lazymatch type of Site with(~?P0 ->_)=>destruct(classic P0)as[Matched|Different]end.
*destruct Matched as(child&Ch&Ac&St).
exact(YiVb _ call z _ Mx Owned Room(YevU call z child rv Mx Ch Ac St Body)Body R).
*destruct(Site Different R)as(_&_&_&_&_&_&_&_&_&_&_&Post);exact Post.
+destruct(bool_decide(f=strlit "incorporate_child_on_success"))eqn:Success.
2:{ destruct(bool_decide(f=strlit "create_finish"))eqn:Create;[|exact(Site R)].
apply bool_decide_spec in Create;subst f.
destruct(Site R)as(child&Active&Placed&Publish).
assert(B:body=Yi guestFn_create_finish)by(rewrite(YDT _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body;exact(Yi0B call lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns z child r
Mx Owned Room Active Placed Publish All Body End Time R). }
apply bool_decide_spec in Success;subst f.
destruct(Site R)as(parent&Active&Placed&Nonempty).
destruct(YcD x z(strlit "incorporate_child_on_success")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
assert(B:body=Yi guestFn_incorporate_child_on_success)by(rewrite(YDT _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
destruct(classic(Yevd call parent))as[Zero|Other].
2:{ exact(proj1(Nonempty Other)). }
exact(YiVb _ call z _ Mx Owned Room(proj1(Yeve call z parent rv Mx Active Placed Zero Body))Body R).
Qed.
Definition YiVh(en:state 64 F)lower:=forall site f args x body ls rt r z,finish_allow f=true ->lreach Qcv.finish_body en site x ->YN site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->match Yz1 f with|finish_other=>f<>strlit "state_restore" ->f<>strlit "create_finish" ->YiVf r x call z f args|finish_stack|finish_copy=>G call ->YOH x f args|_=>True end.
Theorem YiVi(initial en z:state 64 F)r lower:mapped initial ->reached QG.entry_call initial Qcv.finish_body en ->mapped en ->Ybh en ->owns packet bytes ->w2n msg+176<=w2n packet ->YiVc Qcv.finish_body en lower ->YE6 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Qcv.finish_body ->Yi0G en bs tx msg fence first ->YiVh en lower ->evaluate(Qcv.finish_body,en)=(r,z) ->Yaf r ->lower<=clock z ->step en z.
Proof.
intros M0 Root M EmptyAtEntry Owned Room Restore All(kid&rec&parent&Active&Cur&Par&Fk&Fp&Creation)Calls Run Flow Cut Init.
set(P:=fun x:state 64 F=>exists y,mapped y/\G y/\Yy x=Yy y/\memaddrs x=memaddrs y/\be x=be y).
assert(Intro:forall x,mapped x ->G x ->P x)by(intros x Mx Gx;exists x;auto).
assert(Move:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y A D B(u&Mu&Gu&Ax&Dx&Bx);exists u;exact(conj Mu(conj Gu(conj(eq_trans A Ax)(conj(eq_trans D Dx)(eq_trans B Bx))))). }
assert(Get:forall x,P x ->G x).
{ intros x(y&My& (Ry&W) &E&D&B);injection E as Mem Gl.
pose proof(proj1 Ry)as(h&os&fs&ws0&Ptr&Al&Max&_).
refine(Yi0T bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns y x h
My Owned Room D B Ptr _ _(conj Ry W));intros;[now rewrite Gl|now rewrite Mem]. }
assert(Carry:forall x y,mapped y ->step x y ->P x ->P y).
{ intros x y My S Px;exact(Intro y My(S(Get x Px))). }
assert(Time:forall p x o y,reached Qcv.finish_body en p x ->evaluate(p,x)=(o,y) ->lower<=clock y).
{ intros p x o y At E;pose proof(YaO _ _ _ _ At)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
assert(Plan:ProofBatch0063.QhC.YwE Qcv.finish_body en P Qcv.finish_body).
{ refine(YevS Qcv.finish_body en P M Move _ _ _ _).
- intros x y E;apply(Move x y);[exact(f_equal(@Yy F)E)|exact(f_equal(@memaddrs 64 F)E)|exact(f_equal(@be 64 F)E)].
- intros k e K x o y Lex Px E Out;pose proof(Yac _ _ _ _ Lex)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y(YQ _ _ _ _ E Mx));[|exact Px].
refine(YiVb _ x y o Mx Owned Room _ E).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[v|];[|injection E as<- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as<- <-;[|contradiction].
split;[|reflexivity]. intros key In;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE.
destruct(decide(k=key));[subst key|reflexivity]. destruct K as[->| ->];cbn in In;repeat destruct In as[In|In];try contradiction;injection In as In;discriminate In.
- intros de dv H x o y Lex Px E Out;pose proof(Yac _ _ _ _ Lex)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y(YQ _ _ _ _ E Mx));[|exact Px].
refine(YiVb _ x y o Mx Owned Room _ E).
split.
2:{ destruct(YfSH en x _ kid rec parent(proj1 M)Active Cur Par Fk Fp Lex)as(ev&Ev&Fr).
destruct(YqU _ _ _ _ _ At EmptyAtEntry)as(empty&Name).
intros a Low;cbn[Yedd]in H;destruct(Yju de)as[k|]eqn:Off in H;[|discriminate H].
destruct(store_step _ _ _ _ _ E)as[(_& ->)|(_&dst&val&m&Dst&Val&Write& ->)];[reflexivity|].
assert(Word:w2n k<280/\exists w,val=ValWord w).
{ destruct dv;cbn[return_value]in H;try discriminate H.
- apply andb_true_iff in H as[O _];apply N.eqb_eq in O;split;[lia|exact(YV0 _ _ _ Val)].
- destruct v;cbn in H;try discriminate H;apply andb_true_iff in H as[O K];apply N.eqb_eq in O;apply bool_decide_spec in K;subst.
split;[lia|exact(Ydir _ _ _ Name _ Val)]. }
destruct Word as(Offset&w& ->);refine(YCn _ _ _ _ _ _ _ Write).
rewrite(YdAm x de k ev dst Off Ev Dst);cbn;split;[apply(Yqj ev(w2n k)a Fr Offset);lia|exact Logic.I]. }
intros key _;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _<-;reflexivity.
- intros site f args Pick Here x body ls rt o y Lex Px Enter Body End.
pose proof(Yac _ _ _ _ Lex)as At.
pose proof(YbN _ _ _ _ _ _ _ _ _ At Here Enter)as Inside.
apply(Carry(set_locals ls(dec_clock x))y(YQ _ _ _ _ Body(path_mapped _ _ _ _ M Inside))).
+pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Calls site f args x body ls rt o y Pick Lex Here Enter Body End(Time _ _ _ _ Inside Body))as Site.
intros R;assert(Choice:YOH x f args \/step(set_locals ls(dec_clock x))y).
{ destruct(Yz1 f)eqn:Kind.
- left;unfold YOH;rewrite Kind;exact Logic.I.
- left;unfold YOH;rewrite Kind;exact(YfSH en x site kid rec parent(proj1 M)Active Cur Par Fk Fp Lex).
- left;exact(Site R).
- left;exact(Site R).
- exfalso;rewrite(YhIR f Kind)in Here;exact(Yftz en x site args Lex Here).
- right;destruct(decide(f=strlit "state_restore"))as[->|Diff].
+exact(Restore site args x body ls rt o y At Here Enter Body End(Time _ _ _ _ Inside Body)).
+assert(Other:YiVf o x(set_locals ls(dec_clock x))y f args).
{ destruct(decide(f=strlit "create_finish"))as[->|No];[|exact(Site Diff No)].
destruct(Yi0F en x site args rec kid bs tx msg fence first body ls rt(proj1 Mx)Cur Active Creation Lex Here Enter)as(Ac&Key).
intros _;exists kid;exact(conj Ac(conj Fk(fun _ _=>Key))). }
exact(YiVg initial site x body ls rt f args o y lower M0(Yn _ _ _ _ _ _ Root At)Here(Time _ _ _ _ Inside Body)Mx Owned Room(YqU _ _ _ _ _ At EmptyAtEntry)Enter Body End(Yi0C en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Qcv.finish_body body _ Inside All)Other). }
destruct Choice as[Layout|Keep];[|exact(Keep R)].
exact(YiVb body(set_locals ls(dec_clock x))y o Mx Owned Room(YevN x y f args body ls rt o Mx(YqU _ _ _ _ _ At EmptyAtEntry)Enter Layout Body End)Body R).
+exact(Move x _ eq_refl eq_refl eq_refl Px). }
apply(Get z);refine(Plan _ _ _(lr0 _ _)(Intro en M Init)Run _).
destruct r as[[]|];cbn in Flow|-*;auto.
Qed.
Definition YiVj(ep:state 64 F)lower:=forall en r z,reached YfN ep Qcv.finish_body en ->child_run YGS(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcv.finish_body en ->Yl en=Yl ep ->evaluate(Qcv.finish_body,en)=(r,z) ->Yaf r ->lower<=clock z ->G en ->YiVh en lower/\Ycl z.
Theorem YiVk initial a ep lower:mapped initial ->reached QG.entry_call initial Ybu a ->mapped a ->Ybh a ->owns packet bytes ->w2n msg+176<=w2n packet ->reached Ybu a YfN ep ->YiVc YfN ep lower ->YE6 ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns YfN ->
(forall en,Yl en=Yl ep ->Yi0G en bs tx msg fence first) ->YiVj ep lower ->YiVX bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower.
Proof.
intros M0 Root M Empty Owned Room Arm Restore All Frames Sites en r z Here Edge Entry Run Flow Time Ge.
destruct(Sites en r z Here Edge Entry Run Flow Time Ge)as(Writers&Stack).
split;[|exact Stack].
pose proof(Yn _ _ _ _ _ _ Arm Here)as At.
refine(YiVi initial en z r lower M0(Yn _ _ _ _ _ _ Root At) (path_mapped _ _ _ _ M At)
(YqU _ _ _ _ _ At Empty)Owned Room _(Yi0C ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns YfN _ _ Here All) (Frames en Entry)Writers Run Flow Time Ge).
intros site args x body ls rt o y Hit.
exact(Restore site args x body ls rt o y(Yn _ _ _ _ _ _ Here Hit)).
Qed.
End Body.
End Qqb.
Module QcVm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgf Qhr QdY QIq QU Qb8n QhU QaJ FrameIterationWork QQ QcH QaK Qab Qcr QJ QcVg Qms QcVh QkN QcN QiL QcGC Qaa QN Qcu.
Import Qqb QMv QwM Qqz.
Open Scope N_scope.
Local Opaque evaluate Yh.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Definition YiVl(s:state 64 F)lower:=
(forall a b,reached driver s Ybu a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybu,a)=(None,b) ->lower<=clock b ->YdE L s a lower ->L a ->forall ep,evaluate(QdY.epilogue_call,a)=(None,ep) ->eval ep YkZ=Some(ValWord(n2w 0)) ->evaluate(YfN,ep)=(None,b) ->G ep ->Yka a ep ->reached Ybu a YfN ep ->YiVc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns YfN ep lower ->YE6 ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns YfN ->G b/\(Ya b(strlit "go")(n2w 0) \/L b)) /\
(forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->evaluate(YA,a)=(None,b) ->lower<=clock b ->YdE L s a lower ->L a ->L b).
Theorem YiVm entry s lower watch:mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->reached creation_body entry driver s ->Yhpr entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch ->YiVQ entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ->YE6 entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns creation_body ->YiVl s lower ->YZ5 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower.
Proof.
intros M Owned Room Root Save Restore All(Child&Dispatch).
split;[|exact Dispatch].
intros a b At Done E Cut Origin(Ga&Sa).
pose proof(path_mapped _ _ _ _ M At)as Ma.
destruct(Yevr a b Done E)as(ep&_&Epi&Exit).
assert(Time:lower<=clock ep).
{ destruct Exit as[(_&Run)|(_&_&Run)];pose proof(evaluate_clock _ _ _ _ Run);lia. }
assert(Post:G ep/\Yka a ep).
{ refine(Yf4G a ep(fun s=>G s/\Yka a s)lower(proj1 Ma)_ _ Epi Time(conj Ga(YmE _ _ eq_refl))).
- intros x y Q((Rx&W) &Px);split;[|exact(YoD a x y Px(YmE x y Q))].
split;[exact(Ygb x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Rx)|].
exact(Ycc x y Q W).
- intros q args x body ls rt v z Visit Here Enter call Eval Tz(Gc&Pc).
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _(Yhqh a Done)Visit)))as Hit.
destruct(Restore q args x body ls rt(Some(panSem.Return v))z Hit Here Enter Eval Logic.I Tz Gc)as(Lz&Pz).
split;[|exact(YoD a call z Pc Pz)].
split;[exact(proj1(Save q args x body ls rt(Some(panSem.Return v))z Hit Here Enter Eval Logic.I Tz(proj1 Gc)))|exact Lz]. }
destruct Post as(Ge&Protected).
destruct Exit as[(_&Run)|(Kind&Path&Arm)].
- split;[|left;exact(YbMN ep b Run)].
exact(YiVU bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep b(YQ _ _ _ _ Epi Ma)Owned Room Run Ge).
- apply(Child a b At Done E Cut Origin(conj Ga Sa)ep Epi Kind Arm Ge Protected Path).
2:{ exact(Yi0C entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns creation_body _ _(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Path))All). }
intros q args x body ls rt r z Visit Here Enter call Eval Flow Tz Gc.
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Visit)))as Hit.
split;[exact(proj1(Save q args x body ls rt r z Hit Here Enter Eval Flow Tz(proj1 Gc)))|exact(proj1(Restore q args x body ls rt r z Hit Here Enter Eval Flow Tz Gc))].
Qed.
End Driver.
End QcVm.
Module QcVn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbV3 QiM Qdb QA6 Qag Qav Qb0 Qan QaJ Qba QaF QbK QcM Qoo Qbx QQ QaK Qbk Qab Qai Qcw Qcr QJ Qac QoF Qaa QN QG QEI Qae Qau Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yh dispatcher guestAst.
Lemma YiVn input ctxt s0 k head pre s t lower v hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->reached driver head YA s ->Qbx.driver_prefix head pre ->lower+1<=clock pre ->Yl s=Yl pre ->YbS start pre ->Yo s hp ->w2n hp<=w2n Yz ->Ycl s ->Ymy s v ->eval s Yaq=Some(ValWord(n2w v)) ->evaluate(YA,s)=(None,t) ->Ycl t/\
(forall key,List.In key YiF ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros D start M U P Root At Prefix Cut Eq Bank H Lim(child&r&Fr&Lo&Gap&E' &R' &_)Kind Fetch Call.
pose proof(Yae guestAst _ s0 D)as Base.
destruct Bank as(ev&rec&tail&root&stack&X0&_&_&_&_&Buf0&_).
pose proof(Ymp start pre Yb7 lower M Base U P eq_refl(Yn _ _ _ _ _ _ Root(Yck head pre Prefix))ltac:(lia))as A.
assert(Arena:Y8 s)by(change(Y8(Yl s));now rewrite Eq).
assert(X:Yaz s ev rec)by(change(Yaz(Yl s)ev rec);now rewrite Eq).
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);now rewrite Eq).
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof(proj1 X)as(E&R&_);unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YgFm input ctxt s0 k s t v ev rec hp D Site Kind(YSl start s M Base Site)Ms Arena X Buf Fetch Fr Lo Gap H Lim Call)as(St&Keys&W).
destruct memory_route_keys as(KT&KF&KA).
split;[exists ev,rec;exact(conj Fr(conj Lo(conj Gap St)))|split].
- intros key I;apply in_app_iff in I as[I|[<-|[<-|[]]]].
+exact(Keys key I).
+exact(Yar _ _(proj1 accounts_key_preserved)(YA,s)(proj1 Ms)KA _ _ Call).
+exact(Yar _ _(proj1 system_account_index_name)(YA,s)(proj1 Ms)KF _ _ Call).
- exact W.
Qed.
End QcVn.
Module QsJ.
Import QwJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QkL Qar QT Qdz QbF Qan QaJ Qaj QQ Qab Qai Qcr QJ QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic Qaa QN QhQ QG Qaz QdX Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YiVo input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)root site a b(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->YhA start pl ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->Ygl start root site ->reached QG.entry_call start root site ->reached root site YA a ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n(YE bs)+64<=w2n arr+128 ->YbO bs tx log bo arr floor ->eval a Yaq=Some(ValWord(w2w op)) ->w2n op=71 ->Ym2 owns a ->evaluate(YA,a)=(None,b) ->lower<=clock b ->let live:=fun x=> (Ybs x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yax x) /\Ycl x in
live a ->live b.
Proof.
intros D start U P Digit Nib Sponge Bl Floor Arr Packet Root Route Room Sub KeyEnd Geo Fetch Byte Identified E Time live Live.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct Live as(Ga&ev&rec&Fr&Small&Gap&St).
destruct(Identified ev(proj1 St))as(current&target&Fit&Link&Field&Query).
change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Byte in Fetch.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
refine((fun out=>conj(proj1 out)(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Small(conj Gap(proj2 out)))))))
(YiGF bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns ev rec a b current target(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Root Route))Fr Small Gap Owned Room Fetch Fit Link Field _(conj Ga St)E)).
intros x z v Here Name((R&Prev) &Stack)Run.
assert(Cut:lower<=clock z)by(pose proof(YaO _ _ _ _ Here)as T;rewrite E,Run in T;exact(N.le_trans _ _ _ Time T)).
pose proof(Yn _ _ _ _ _ _ Route Here)as Get.
pose proof(Yn _ _ _ _ _ _ Root Get)as To.
assert(O:Ygl start(Yi guestFn_get_account)x).
{ destruct Packet as(out&A&V);exists out;exact(conj A(Yn _ _ _ _ _ _ V Get)). }
split.
- exact(YiVE _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x z v
D U P Nib Sponge Bl Floor Arr O To Run Cut Room Sub(ex_intro _ target(conj Name Query))
(YiVF _(or_intror(or_introl eq_refl))x lower bs tx msg fence first owns target(path_mapped _ _ _ _ M0 To)ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto)Name Query)R Prev).
- exact(YiVA input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x z v target ev rec
D U P Nib Sponge Bl Arr Floor O To Fr Gap Stack Run Cut Room Sub Name Query R).
Qed.
Theorem YO2 input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)root site a b(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->YhA start pl ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->Ygl start root site ->reached QG.entry_call start root site ->reached root site YA a ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n(YE bs)+64<=w2n arr+128 ->YbO bs tx log bo arr floor ->eval a Yaq=Some(ValWord(w2w op)) ->w2n op=71 ->Ym2 owns a ->evaluate(YA,a)=(None,b) ->lower<=clock b ->
(Ybs a bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yax a) /\Ycl a ->YeT a b bs tx msg fence first.
Proof.
intros D start U P Digit Nib Sponge Bl Floor Arr Packet Root Route Room Sub KeyEnd Geo Fetch Byte Identified E Time Live.
refine(YiGB bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns a b Live _).
intros wide Incl Init.
refine(YiVo input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide root site a b op
D U P Digit Nib Sponge Bl Floor Arr Packet Root Route Room(fun p len H=>Incl p len(Sub p len H))KeyEnd Geo Fetch Byte _ E Time Init).
intros ev Active.
destruct(Identified ev Active)as(current&target&Fit&Link&Field&Small&Q).
exists current,target;split;[exact Fit|split;[exact Link|split;[exact Field|split;[exact Small|]]]].
intros addr Word;destruct(Q addr Word)as(p&len&R&C).
exists p,len;exact(conj(Incl p len R)C).
Qed.
End QsJ.
Module Qrf.
Import QwJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qar Qhr QT QdY QU QbF QhU Qan QaJ FrameIterationWork QaF Qaj QoG QQ QaK Qab Qai Qcr QJ QaV Q3P QXE QYv QcVm QkN Q3Y QcN Qic Qaa Qah QY QN QG Qa8 QdX Qcu.
Import QcPd QcPb QhQ QiE QcPa Qdz QcPc Qaz Qms QcVi Qqb.
Import QcVn QiM QfL Qdb BBCopy Qlr QiC Qbx Qa1 Qba Qac.
Import QcKC QsJ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Definition YiVp(start s:state 64 F)lower:=
(forall a b,reached driver s Ybu a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybu,a)=(None,b) ->lower<=clock b ->YdE L s a lower ->L a ->forall ep,evaluate(QdY.epilogue_call,a)=(None,ep) ->eval ep YkZ=Some(ValWord(n2w 0)) ->evaluate(YfN,ep)=(None,b) ->G ep ->
(exists pre,Qbx.driver_prefix s pre/\Yam Yap pre=true/\
lower+1<=clock pre/\Yl a=Yl pre/\YbS start pre/\
Yi0H pre bs tx msg fence first) /\
YiVj bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower) /\
(forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->~Ykn op ->w2n op<>64 ->YHL(w2n op) ->~(w2n op=71/\Ym2 owns a) ->
(forall ev,YF a ev ->Yt1(w2w op)<=Ybj a ev 16/\(Ybj a ev 16=0 ->w2n op=71)) ->Yy a<>Yy s ->evaluate(YA,a)=(None,b) ->lower<=clock b ->YdE L s a lower ->L a ->
(List.In(w2n op)Yfr ->YiGG bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower) /\
(~List.In(w2n op)Yfr ->
(exists pre,Qbx.driver_prefix s pre/\Yam Yap pre=true/\
lower+1<=clock pre/\Yl a=Yl pre/\YbS start pre) /\
((w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) ->Yd9 a) /\
((w2n op=82 \/w2n op=83) ->forall ev,YF a ev ->YKC(memory a)ev=true))).
End Driver.
Theorem YiVq input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)root site head:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->YhA start pl ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->Ygl start root site ->reached QG.entry_call start root site ->reached root site driver head ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n(YE bs)+64<=w2n arr+128 ->YbO bs tx log bo arr floor ->
(forall ev,YF head ev ->Ybj head ev 16=0) ->Ym2 owns head ->YiVp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns start head lower ->YiVl bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns head lower.
Proof.
intros D start U P Digit Nib Sponge Bl Floor Arr Packet Root Head Room Sub KeyEnd Geo EmptyHead TargetHead(Finish&Other).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Root Head))as Mhead.
split.
{ intros a b At Done E Cut Origin Start ep Epi Kind Arm Ge Protected Path Restore All.
destruct(Finish a b At Done E Cut Origin Start ep Epi Kind Arm Ge)as((pre&_&_&_&Same&Bank&Seed) &Calls).
pose proof(YiVk bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns start a ep lower
M0(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Head At)) (path_mapped _ _ _ _ Mhead At)ltac:(destruct Start as(_&ev&rec&Fr&Small&Gap&Ev&Cur&Empty&_);exact Empty)
(Sub _ _(or_intror(conj eq_refl eq_refl)))Room Path Restore All(fun en Entry=>Yi0I start pre a ep en bs tx msg fence first(proj1(path_mapped _ _ _ _ Mhead At))Same Bank Seed Epi Kind Entry Protected)Calls)as Body.
pose proof(YQ _ _ _ _ Epi(path_mapped _ _ _ _ Mhead At))as Mep.
pose proof(YiVY bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns ep b lower
Mep(Sub _ _(or_intror(conj eq_refl eq_refl)))Room Arm Cut Ge Body)as End.
exact(conj(proj1 End)(or_intror End)). }
intros a b op At Fetch No E Time Origin Live.
pose proof(Yn _ _ _ _ _ _ Head At)as Route.
destruct(classic(Ykn op))as[Ar|NotAr].
{ exact(YiG8 input ctxt s0 k bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns a b op
D M0(Yn _ _ _ _ _ _ Root Route)Ar Fetch E Digit
ltac:(apply Sub;left;left;left;right;right;right;right;right;auto)Bl Floor Arr Live). }
destruct(N.eq_dec(w2n op)64)as[Hash|Hash].
{ change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Hash in Fetch.
exact(YiG6 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns start a b
M0(Yn _ _ _ _ _ _ Root Route)Fetch E(fun x len X=>Sub x len(or_introl X))Geo Live). }
destruct(N.eq_dec(w2n op)92)as[Temp|Temp].
{ change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Temp in Fetch.
exact(YiGA input ctxt s0 k a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)D M0(Yn _ _ _ _ _ _ Root Route)Fetch E(fun x len X=>Sub x len(or_introl X))KeyEnd Geo Live). }
pose proof(YgD1 a op NotAr Hash Temp No)as Cases.
assert(Ne:w2n op<>74)by(intro Yes;apply NotAr;right;rewrite Yes;cbn;auto).
destruct(classic(w2n op=71/\Ym2 owns a))as[(Byte&Identified)|Missing].
2:{ assert(Operands:forall ev,YF a ev ->Yt1(w2w op)<=Ybj a ev 16/\(Ybj a ev 16=0 ->w2n op=71)).
{
intros ev Active;destruct(Yest a op ev No Active)as(Enough&Empty).
split;[exact Enough|intro Zero;destruct(Empty Zero)as[Same|[Bad|[]]];congruence]. }
assert(Different:Yy a<>Yy head).
{
intro Same;pose proof(f_equal snd Same:globals a=globals head)as Gl;pose proof(f_equal fst Same:memory a=memory head)as Mem.
assert(Active:forall ev,YF a ev ->YF head ev)by(unfold YF;now rewrite Gl).
destruct Live as(_&ev&rec&Fr&Small&Gap&St).
pose proof(proj1 St)as Ev;apply Missing;split.
- apply(proj2(Operands ev Ev)).
unfold Ybj,Yj;rewrite Mem;exact(EmptyHead ev(Active ev Ev)).
- intros frame Ef;destruct(TargetHead frame(Active frame Ef))as(current&target&Fit&Link&Field&Q).
exists current,target;unfold Yj in*;now rewrite Mem. }
destruct(Other a b op At Fetch No NotAr Hash Cases Missing Operands Different E Time Origin Live)as(Write&Read).
destruct(classic(List.In(w2n op)Yfr))as[Writer|Reader].
{ exact(YiGJ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns a b op lower Fetch(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Root Route)) (Sub _ _(or_intror(conj eq_refl eq_refl)))Room(Write Writer)E Time Live). }
destruct(Read Reader)as((pre&Prefix&On&Cut&Eq&Bank) &Copy&Store).
assert(Kind:Ymy a(w2n op)).
{ unfold Ymy.
destruct Cases as[Bad|[Ranges|[LoadOp|[HashOp|[Ret|Rev]]]]].
- contradiction.
- assert(Split:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ cbn in Ranges;intuition congruence. }
destruct Split as[C|S];[right;left;exact(conj C(Copy C))|right;right;right;right;exact(conj S(Store S))].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev. }
refine(YiG9 input ctxt s0 k a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)D M0(Yn _ _ _ _ _ _ Root Route)_ E(fun x len X=>Sub x len(or_introl X))KeyEnd Geo Live).
intros hp Ptr Max Stack.
destruct(YiVn input ctxt s0 k head pre a b lower(w2n op)hp D M0 U P(Yn _ _ _ _ _ _ Root Head)At Prefix Cut Eq Bank Ptr Max Stack Kind Fetch E)as(Post&Keys&W).
split;[exact Post|split;[exact Keys|]].
intros addr Low _ End;apply W;lia. }
exact(YiVo input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns root site a b op
D U P Digit Nib Sponge Bl Floor Arr Packet Root Route Room Sub KeyEnd Geo Fetch Byte Identified E Time Live).
Qed.
End Qrf.
Module Qjk.
Import QY QtZ Qfo QcVR QcVS QcKV QcVd Qq0 QeZ Q0Y Qtf QkG QcKE Qcg Qct.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import BBCopy QfL QiE Qdb Qhr QdY QU QhU QaJ FrameIterationWork Qba QaF QoG Qbx Qa1 QaK Qcr QJ Qah Qrf QcKG Qms Qqb Qkq QcPd QkN QcN QN QG Qa8 Qlr Qcu.
Import Qiu QcKH QaR QhQ QaA Qar Qdz Qaz Qan QcKI QZL Qsu QiL Qgf Qce Qac QON QeX Qlc QQ QcPf Qov QcPY Qaa QuL Qb5 Qj3 QrY.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition YiVr {F}(Live:state 64 F->Prop)head bs msg x:=payment_history Live head x/\YoC head bs msg x.
Definition Yhj {F}(start head:state 64 F)bs pl rows n bo arr tx log buf msg fence first(Live:state 64 F->Prop)x:=
(YbS start x/\Ynz bs tx msg fence first x) /\
payment_packet start bs tx msg fence first x/\(YoC head bs msg x/\Yj x msg 32=Yj head msg 32) /\
(Qbx.driver_prefix head x ->Live x ->forall a,Yl a=Yl x ->receipt_journal a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
Definition YiVs {F}(start:state 64 F) (lower:N) :=forall head bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes(owns:word 64->N->Prop),let Live:=fun s:state 64 F=>(Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s) /\Ycl s in
reached QG.entry_call start driver head ->YhA start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YE bs)+64<=w2n arr+128 ->YbO bs tx log bo arr floor ->
(forall x,reached driver head Yb7 x ->Ybt x log) ->Y7 head bs tx msg fence first owns ->Yi5 head msg owns ->
(forall child,YF head child ->Ybg head child msg) ->
(Yne(Yc0 head) ->YoC head bs msg(Yc0 head)) ->Yj5 head lower Live ->
(YiLZ head(lower+1)bs tx msg fence first Live/\
YiLc start head(lower+1)bs tx msg fence first Live pl rows n bo arr log buf/\
Yi1H start head(lower+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(fun x=>payment_history Live head x/\Ynz bs tx msg fence first x/\YoC head bs msg x) /\
YiHU start head(lower+1)bs tx msg fence first(payment_history Live head)pl rows n bo arr log(BuilderKeyBuffer buf)) ->
(YiUi start head(lower+1)bs tx msg fence first(payment_history Live head) ->YiGP start head(lower+1)bs tx msg fence first(YiVr Live head bs msg)) /\
(((YiF9 start head(lower+1)bs tx msg fence first(YiVr Live head bs msg) ->Yi0r start head(lower+1)bs tx msg fence first(YiVr Live head bs msg)) ->Yi0o start head(lower+1)bs tx msg fence first(YiVr Live head bs msg)) ->forall x,live_history Live head x ->Yam Yap x=true ->lower+1<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first Live x).
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Definition YiVt(start s:state 64 F)lower:=Yj5 s lower L/\
(YiLc start s(lower+1)bs tx msg fence first L pl rows n bo arr log buf/\
YiHX start s(lower+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first L) /\
YiUi start s(lower+1)bs tx msg fence first(payment_history L s) /\
(forall a b,reached driver s Ybu a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybu,a)=(None,b) ->lower<=clock b ->YdE L s a lower ->L a ->forall ep,evaluate(QdY.epilogue_call,a)=(None,ep) ->eval ep YkZ=Some(ValWord(n2w 0)) ->evaluate(YfN,ep)=(None,b) ->G ep ->YiVj bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower) /\
(forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->~Ykn op ->w2n op<>64 ->YHL(w2n op) ->~(w2n op=71/\Ym2 owns a) ->
(forall ev,YF a ev ->Yt1(w2w op)<=Ybj a ev 16/\(Ybj a ev 16=0 ->w2n op=71)) ->Yy a<>Yy s ->evaluate(YA,a)=(None,b) ->lower<=clock b ->YdE L s a lower ->L a ->
(List.In(w2n op)Yfr ->Y8c bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)).
Lemma YiVu(start s:state 64 F)lower:code start=Yh ->reached QG.entry_call start driver s ->
(forall ev,YF s ev ->Ybj s ev 16=0) ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->Ym2 owns s ->YzM bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->Yj5 s lower L ->
(forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->~Ykn op ->w2n op<>64 ->YHL(w2n op) ->~(w2n op=71/\Ym2 owns a) ->
(forall ev,YF a ev ->Yt1(w2w op)<=Ybj a ev 16/\(Ybj a ev 16=0 ->w2n op=71)) ->Yy a<>Yy s ->evaluate(YA,a)=(None,b) ->lower<=clock b ->YdE L s a(lower+1) ->L a ->
(List.In(w2n op)Yfr ->Y8c bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)) ->YiLZ s(lower+1)bs tx msg fence first L.
Proof.
intros Code At Empty M Own Room Target Balance Fuel Dispatch.
pose proof(YiGM bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower
M Own Room Empty Target Balance Dispatch)as Regions.
assert(Pass:YiLZ s(lower+1)bs tx msg fence first L).
{ intros x Past On Time Lx Hist a u op Eq Here Fetch No Writer Call BoundU.
assert(Copy:(w2n op=60 \/List.In(w2n op)Ym5) ->Yd9 a).
{ intro Need;exact(proj1(YGv start a x Code(Yn _ _ _ _ _ _ At Here)Eq(Fuel x Past On ltac:(lia)Hist a op Eq Here Fetch(or_intror Need)))). }
split;[|exact Copy].
refine(Regions a u op Here Fetch No Writer Call ltac:(lia)
(ex_intro _ x(conj Past(conj On(conj Time(conj Eq Hist)))))
(YiGH bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x a Eq Lx)_).
revert Copy Writer;generalize(w2n op);clear - a;intros v Copy Writer.
unfold YNZ.
destruct(classic(v=60 \/List.In v Ym5))as[Special|Ordinary].
- specialize(Copy Special);tauto.
- cbn in Writer,Ordinary|-*;intuition congruence. }
exact Pass.
Qed.
Lemma YiVv(start s:state 64 F)lower:YiVs start lower ->code start=Yh ->reached QG.entry_call start driver s ->YhA start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YE bs)+64<=w2n arr+128 ->YbO bs tx log bo arr floor ->
(forall x,reached driver s Yb7 x ->Ybt x log) ->Y7 s bs tx msg fence first owns ->Yi5 s msg owns ->
(Yne(Yc0 s) ->YoC s bs msg(Yc0 s)) ->
(forall child,YF s child ->Ybg s child msg) ->
(forall ev,YF s ev ->Ybj s ev 16=0) ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->Ym2 owns s ->YzM bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->Yj5 s lower L/\
(YiLc start s(lower+1)bs tx msg fence first L pl rows n bo arr log buf/\
YiHX start s(lower+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first L) /\
YiUi start s(lower+1)bs tx msg fence first(payment_history L s) ->
(forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->~Ykn op ->w2n op<>64 ->YHL(w2n op) ->~(w2n op=71/\Ym2 owns a) ->
(forall ev,YF a ev ->Yt1(w2w op)<=Ybj a ev 16/\(Ybj a ev 16=0 ->w2n op=71)) ->Yy a<>Yy s ->evaluate(YA,a)=(None,b) ->lower<=clock b ->YdE L s a(lower+1) ->L a ->
(List.In(w2n op)Yfr ->Y8c bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)) ->forall x,live_history L s x ->Yam Yap x=true ->lower+1<=clock x ->Yhj start s bs pl rows n bo arr tx log buf msg fence first L x.
Proof.
intros Seed Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance(Fuel&Move&Step)Dispatch.
destruct Move as(Packet&Access).
destruct(YiHY start s(lower+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first L At
ltac:(pose proof(proj1 Geo);lia)
(fun x H=>Yej x bs tx msg fence first _ owns(proj1(proj1(proj1 H)))Sub)Access)as(LoadAt&Edges).
pose proof(YiVu start s lower Code At Empty M Own Room Target Balance Fuel Dispatch)as Pass.
destruct(Seed s bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Links0 Initial Fuel(conj Pass(conj Packet(conj LoadAt Edges))))as(Build&Prefix).
pose proof(YiGT start s lower bs tx msg fence first L Fuel)as OldMeter.
assert(Meter:YiG3 start s(lower+1)bs tx msg fence first(YiVr L s bs msg)).
{ intros x y j Past On Run Next Lx Ly;exact(OldMeter x y j Past On Run Next(proj1 Lx) (proj1 Ly)). }
pose proof(YiGR start s(lower+1)bs tx msg fence first(YiVr L s bs msg)
(fun y H=>ex_intro _ owns(proj1(proj1(proj1(proj1(proj1 H))))))Meter(Build Step))as Other.
pose proof(YiGN bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower(YoC s bs msg)M Own Room Empty Target Balance
Dispatch Other)as Ready.
assert(Reduce:(YiF9 start s(lower+1)bs tx msg fence first(YiVr L s bs msg) ->Yi0r start s(lower+1)bs tx msg fence first(YiVr L s bs msg)) ->Yi0o start s(lower+1)bs tx msg fence first(YiVr L s bs msg)).
{ intro Lift;exact(YiG4 start s(lower+1)bs tx msg fence first(YiVr L s bs msg)Meter(Lift Ready)). }
exact(Prefix Reduce).
Qed.
Lemma YiVw(start s:state 64 F)lower:YiVs start lower ->code start=Yh ->reached QG.entry_call start driver s ->YhA start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YE bs)+64<=w2n arr+128 ->YbO bs tx log bo arr floor ->
(forall x,reached driver s Yb7 x ->Ybt x log) ->Y7 s bs tx msg fence first owns ->Yi5 s msg owns ->
(Yne(Yc0 s) ->YoC s bs msg(Yc0 s)) ->
(forall child,YF s child ->Ybg s child msg) ->
(forall ev,YF s ev ->Ybj s ev 16=0) ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->Ym2 owns s ->YzM bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->YiVt start s lower ->YiVp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower.
Proof.
intros Seed Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance(Fuel&Move&Step&Finish&Dispatch).
pose proof(YiVv start s lower Seed Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance(conj Fuel(conj Move Step)) (fun a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time O=>Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time(Ylz _ _ _ _ O)))as Heads.
split.
- intros a b A Done E Time Origin Live ep Ep Kind Arm Ge.
split;[|exact(Finish a b A Done E Time Origin Live ep Ep Kind Arm Ge)].
destruct Origin as(pre&Past&On&Cut&Same&History).
destruct(Heads pre History On Cut)as((Bank&Keys) &_).
exists pre;exact(conj Past(conj On(conj Cut(conj Same(conj Bank(Yi0K bs tx msg fence first pre Keys)))))).
- intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live.
pose proof(Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live)as Write.
split;[intro I;exact(Write I owns(or_introl eq_refl) (fun _ _ X=>X))|intro Reader].
destruct Origin as(pre&Past&On&Cut&Same&History).
split;[exists pre;exact(conj Past(conj On(conj Cut(conj Same(proj1(proj1(Heads pre History On Cut)))))))|].
assert(Span:List.In(w2n op)YgCp ->Yd9 a/\forall ev,YF a ev ->YKC(memory a)ev=true).
{ intro Range;exact(YGv start a pre Code(Yn _ _ _ _ _ _ At A)Same(Fuel pre Past On Cut History a op Same A Fetch(or_introl Range))). }
split;intro Byte;assert(Range:List.In(w2n op)YgCp)by(unfold YgCp;cbn[List.In];intuition congruence).
+exact(proj1(Span Range)).
+exact(proj2(Span Range)).
Qed.
End Driver.
End Qjk.
Module Qu8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qey QfL QiE Qdb Qar Qb5 Qdz Qan QaJ Qba QaF QbK QoG QaD Qa1 QQ QaK Qcg Qai Qcr Qej Qer QdF QJ Qac Qah QtZ QuL Qov Qms Qjk Qkq Qiu Qsu Qlc Qq0 QuV QtC Qj3 QkG QkN QcN Qct QaR QN QhQ QG Qa8 Qaz Qcu QrY.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
End Driver.
End Qu8.
Module QcVo.
Import QcUw Qk6 Qw8 QcUq Qkf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qey QkF Q8N Qar Qgq QkD Qh5 Qfa Qes QaJ QcW FrameIterationWork Qba QbZ Qak QbV QaF Qaj QcM QaD Qbx Qa1 QQ QaK QbO Qcg Qab QjN Qzt Qai QaE Qcr QzT QqQ QoH Qej Qer QdF Qh6 Qm9 QJ Qac Qah QtZ Q8q Qq0 Q0Y QpG QlX QHx Qid QyH Qct Qaa QN Qn4 QG Qat Qa8.
Import Qiu QrY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qie QxE.
Local Opaque evaluate Yh guestAst.
Theorem YiVx input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->YD QG.entry_call start(cut+1) ->YC QG.entry_call start(cut+1) ->setter_tables_from start(cut+1) ->Yh3 start cut ->Yif start(cut+1) ->cut+1<=clock head ->
(Yne(Yc0 head) ->YIA head ->forall ev rec tail,YaM(Yc0 head)ev rec tail ->YfG bs pl rows n bo arr tx log buf msg fence first(Yc0 head) ((ev,rec)::tail)) ->Yro start bs pl rows n bo arr tx log buf msg fence first(Yc0 head).
Proof.
intros D start At U P Ready Auth Prologue Low Head.
pose proof(YiTI input ctxt s0 k cut head D U P Ready Auth Prologue At Low)as Seed.
pose proof Prologue as Transfers.
pose proof(proj1(Ynb start cut(cut+1)ltac:(lia)Auth))as Rows.
pose proof(YHJ input ctxt s0 k(cut+1)D(Yix _ _ Ready)Rows Transfers U P head ltac:(lia)At)as Root.
pose proof(YiT9 input ctxt s0 k cut D U P(proj2 Auth))as Fields.
pose proof(YiTL input ctxt s0 k cut D U P(YiT6 input ctxt s0 k cut D U P Ready(YiT8 input ctxt s0 k cut _(fun ev a H=>or_introl H)D Fields))
(Yix _ _ Ready)Rows Transfers head At Low)as RootPlace.
exact(YiS0 input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first
D At U P ltac:(lia)Root RootPlace Seed Head).
Qed.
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
Import ListNotations.
Import QaA Qey QcI Qjp QhH QfM Qar Qxq Qb5P QaD QaK Qcg Qai Qb4G Qej Qer QdF Qh6 QJ QtZ Qfm QcKZ Qq0 Qie Qid QcT7 QaI Qb52 Qaq Qas QG Qae QcF QcVG QhD.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import QuV QxE.
Local Opaque evaluate guestAst.
Theorem YiVy input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first(Live:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->YD QG.entry_call start(cut+1) ->YC QG.entry_call start(cut+1) ->setter_tables_from start(cut+1) ->Yh3 start cut ->Yif start(cut+1) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(cut+1<=clock head ->storage_entry head bs pl rows n bo arr tx log buf msg fence first) ->YiRx start head(cut+1)bs tx msg fence first Live ->YiRy start head(cut+1)bs pl rows n bo arr tx log buf msg fence first Live ->YiLc start head(cut+1)bs tx msg fence first Live pl rows n bo arr log buf/\
YiHX start head(cut+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Live.
Proof.
intros D start At U P Ready Auth Prologue Before After Initial Packets Steps.
refine(YiRz input ctxt s0 k head(cut+1)bs pl rows n bo arr tx log buf msg fence first Live D At Before After _ Packets Steps).
intro Time;refine(YiVx input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first D At U P Ready Auth Prologue Time _).
intros Root Fields ev rec tail Chain.
destruct(Initial Time)as[(address&ws&item&Active&Seed&W&Low&Place)|[
(old&ws&item&kb&hp&oldTx&oldMsg&address&Cache&H&Early&Prefix&Place&Gaps&Journal&State)|[(ws&kb&X&Bundle)|Chains]]].
- exact(YiUS(Yc0 head)bs pl rows n bo arr tx log buf msg fence first address ws item _ Active Seed W Low Place Before).
- exact(YiNo old head bs pl rows n bo arr tx log buf msg fence first ws item kb hp oldTx oldMsg address
Root Fields Cache H Early Prefix Place Gaps Journal ltac:(lia)State ev rec tail Chain).
- exact(YiUQ head bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Root Fields Bundle ev rec tail Chain).
- exact(Chains ev rec tail Chain).
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qi2 Qey QiM QiE Qar Qav Qgq Qh5 Qfa Qes Qan QaJ QZ QcW FrameIterationWork Qba QbZ QfQ Qak QbV QaF QbK Qaj QcM QaD QkZ Qbx Qa1 QQ QaK QbO Qab QjN Qai Qcw QaE Qcr QqQ Qej Qer QdF Qh6 QJ Qac Qah QtZ Qx1 QcVH QcL8 Q8q Qq0 Q0Y QpG QlX Qie QuV Qid QcVI QcVJ QeN Qkk Qaa QaR QN QG Qat Qa8 QoS Qau.
Import Qiu QyH Qn9 QcI.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Import QcVK QxE.
Local Opaque evaluate Yh guestAst.
Theorem YiVz input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first(Live:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->YD QG.entry_call start(cut+1) ->YC QG.entry_call start(cut+1) ->setter_tables_from start(cut+1) ->Yh3 start cut ->Yif start(cut+1) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(cut+1<=clock head ->storage_entry head bs pl rows n bo arr tx log buf msg fence first) ->YiRx start head(cut+1)bs tx msg fence first Live ->YiUb start head(cut+1)bs pl rows n bo arr tx log buf msg fence first Live ->YiLc start head(cut+1)bs tx msg fence first Live pl rows n bo arr log buf/\
YiHX start head(cut+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Live.
Proof.
intros D start At U P Ready Auth Prologue Front Before After Initial Packets Steps.
exact(YiVy input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first Live
D At U P Ready Auth Prologue Before After Initial Packets(YiUc input ctxt s0 k head(cut+1)bs pl rows n bo arr tx log buf msg fence first Live
D At U P Front Before After Steps)).
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qey QiM QfL Qar Qan QaJ QcW FrameIterationWork Qba QbZ Qak QaF QbK Qaj QaM QcM QaD Qbx Qa1 QQ QaK Qcg Qab Qai QaE Qcr Qej Qer QdF Qh6 Qm9 QJ Qac QtZ Qov Qiu Qq0 Q0Y Qie QuV QcVK Qcb QN QG Qat.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Import QtC QxE.
Local Opaque evaluate Yh guestAst.
Theorem YiW0 input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first(Live:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->YD QG.entry_call start(cut+1) ->YC QG.entry_call start(cut+1) ->setter_tables_from start(cut+1) ->Yh3 start cut ->Yif start(cut+1) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(cut+1<=clock head ->storage_entry head bs pl rows n bo arr tx log buf msg fence first) ->Yj5 head cut Live ->YiRx start head(cut+1)bs tx msg fence first Live ->YiUe head(cut+1+1)Live ->YiUd start head(cut+1)bs pl rows n bo arr tx log buf msg fence first Live ->YiLc start head(cut+1)bs tx msg fence first Live pl rows n bo arr log buf/\
YiHX start head(cut+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Live.
Proof.
intros D start At U P Ready Auth Prologue Front Before After Initial Fuel Packets Buff Steps.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
exact(YiVz input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first Live
D At U P Ready Auth Prologue Front Before After Initial Packets(YiUf start head cut bs pl rows n bo arr tx log buf msg fence first Live M Fuel Buff Steps)).
Qed.
Theorem YiW1 input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first(Live:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->YD QG.entry_call start(cut+1) ->YC QG.entry_call start(cut+1) ->setter_tables_from start(cut+1) ->Yh3 start cut ->Yif start(cut+1) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(cut+1<=clock head ->storage_entry head bs pl rows n bo arr tx log buf msg fence first) ->Yj5 head cut Live ->
(forall high,cut<=high ->
(YiLc start head(high+1+1)bs tx msg fence first Live pl rows n bo arr log buf/\
YiHX start head(high+1+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Live) ->YiRx start head(high+1)bs tx msg fence first Live/\
YiUe head(high+1+1)Live/\
YiUd start head(high+1)bs pl rows n bo arr tx log buf msg fence first Live) ->YiLc start head(cut+1)bs tx msg fence first Live pl rows n bo arr log buf/\
YiHX start head(cut+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Live.
Proof.
intros D start At U P Ready Auth Prologue Front Before After Initial Fuel Rule.
enough(All:forall(budget:nat)high,cut<=high ->clock head<high+1+N.of_nat budget ->YD QG.entry_call start(high+1) ->YC QG.entry_call start(high+1) ->YiLc start head(high+1)bs tx msg fence first Live pl rows n bo arr log buf/\
YiHX start head(high+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Live)by exact(All(N.to_nat(clock head))cut ltac:(lia)ltac:(lia)U P).
induction budget as[|budget IH];intros high H Size Uh Ph.
- split.
+intros x y j Past On Run Next Lx Hx Ly Low.
pose proof(YaE _ _ _ _(Yck head x Past))as Le.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T;lia.
+intros x Past On Time.
pose proof(YaE _ _ _ _(Yck head x Past));lia.
- destruct(Ycp _ _ _ Uh Ph)as(Up&Sp).
destruct(Rule high H(IH(high+1)ltac:(lia)ltac:(lia)Up Sp))as(Packets&Buff&Steps).
refine(YiW0 input ctxt s0 k head high bs pl rows n bo arr tx log buf msg fence first Live
D At Uh Ph(setter_tables_up _(cut+1) (high+1)ltac:(lia)Ready)_(Y4B _(cut+1)(high+1)ltac:(lia)Prologue)Front Before After _ _ Packets Buff Steps).
+exact(Ynb start cut high H Auth).
+intro Time;exact(Initial ltac:(lia)).
+intros x Past On Time;exact(Fuel x Past On ltac:(lia)).
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qey QfL QiE Qdb Qar Qb5 Qdz Qan QaJ Qba QaF QbK QoG QaD Qa1 QQ QaK Qcg Qai Qcr Qej Qer QdF Qh6 QJ Qac Qah QtZ QuL Qov Qms Qjk Qkq Qiu Qsu Qlc Qq0 QuV QtC Qj3 QkG QkN QcN Qct QaR QN QhQ QG Qa8 Qaz Qcu QrY.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qu8 QxE.
Local Opaque evaluate Yh guestAst.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Lemma YiW2(start s:state 64 HostMemory.HostMemory)lower:
(forall high,lower<=high ->YiVs start(high+1)) ->code start=Yh ->reached QG.entry_call start driver s ->YhA start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YE bs)+64<=w2n arr+128 ->YbO bs tx log bo arr floor ->
(forall x,reached driver s Yb7 x ->Ybt x log) ->Y7 s bs tx msg fence first owns ->Yi5 s msg owns ->
(Yne(Yc0 s) ->YoC s bs msg(Yc0 s)) ->
(forall child,YF s child ->Ybg s child msg) ->
(forall ev,YF s ev ->Ybj s ev 16=0) ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->Ym2 owns s ->YzM bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->Yj5 s lower L ->YiUi start s(lower+1)bs tx msg fence first(payment_history L s) ->
(forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->~Ykn op ->w2n op<>64 ->YHL(w2n op) ->~(w2n op=71/\Ym2 owns a) ->
(forall ev,YF a ev ->Yt1(w2w op)<=Ybj a ev 16/\(Ybj a ev 16=0 ->w2n op=71)) ->Yy a<>Yy s ->evaluate(YA,a)=(None,b) ->lower<=clock b ->YdE L s a(lower+1) ->L a ->
(List.In(w2n op)Yfr ->Y8c bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)) ->forall input ctxt s0 k,evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->Yh3 start lower ->Yif start(lower+1) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(lower+1<=clock s ->storage_entry s bs pl rows n bo arr tx log buf msg fence first) ->
(forall high,lower<=high ->
(YiLc start s(high+1+1)bs tx msg fence first L pl rows n bo arr log buf/\
YiHX start s(high+1+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first L) ->
(forall x,live_history L s x ->Yam Yap x=true ->high+1+1<=clock x ->Yhj start s bs pl rows n bo arr tx log buf msg fence first L x) ->YiLZ s(lower+1)bs tx msg fence first L ->YiUd start s(high+1)bs pl rows n bo arr tx log buf msg fence first L) ->YiLc start s(lower+1)bs tx msg fence first L pl rows n bo arr log buf/\
YiHX start s(lower+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first L.
Proof.
intros Seed Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Fuel Step Dispatch input ctxt s0 k D Eq U P Ready Auth Prologue Front Before After Entry Rule.
subst start.
refine(YiW1 input ctxt s0 k s lower bs pl rows n bo arr tx log buf msg fence first L
D At U P Ready Auth Prologue Front Before After Entry Fuel _).
intros high H Pair.
assert(Heads:forall x,live_history L s x ->Yam Yap x=true ->high+1+1<=clock x ->Yhj(set_clock k s0)s bs pl rows n bo arr tx log buf msg fence first L x).
{ refine(YiVv bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns(set_clock k s0)s(high+1) (Seed high H)Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target _(conj _(conj Pair _))_).
- intros a u op A Fetch Byte T Run Time;exact(Balance a u op A Fetch Byte T Run ltac:(lia)).
- intros x Past On Time;exact(Fuel x Past On ltac:(lia)).
- intros x y j Past On Run Next Lx Ly Time;exact(Step x y j Past On Run Next Lx Ly ltac:(lia)).
- intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time(pre&Past&On&Cut&Same&Hist)Live Writer wide W SubW steps dest fn args ret Route Here res z Run Flow EndTime.
assert(Earlier:lower+1+1<=clock pre)by lia.
exact(Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E ltac:(lia)
(ex_intro _ pre(conj Past(conj On(conj Earlier(conj Same Hist)))))Live Writer wide W SubW steps dest fn args ret Route Here res z Run Flow ltac:(lia)). }
split;[intros x Hist On Time;exact(proj1(proj2(Heads x Hist On Time)))|].
split;[|exact(Rule high H Pair Heads(YiVu bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns(set_clock k s0)s lower Code At Empty M Own Room Target Balance Fuel Dispatch))].
intros x Past On Time Lx Hist a op Same Here Fetch No Mem ev Active.
destruct(proj1(proj1(Heads x Hist On Time)))as(e&r&tail&root&stack&Exec&_&_&_&_&Buf&_).
change(Yad(Yl a)ev);rewrite Same.
pose proof(proj1(proj1 Exec))as E;unfold YF in E,Active.
rewrite(f_equal(@globals 64 _)Same:globals a=globals x),E in Active;injection Active as<-;exact Buf.
Qed.
End Driver.
End QcVo.
Module QAh.
Import Qny QuE Qdo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qij Q0x QOZ Qxl QbmH QNO QbMY Qar QT Qag QU QbEY Qe5 QaJ Qf1 QaD QaU QbEV QQ Qbk QaE Qcr Qce QJ Qac Qah QhD QvA QoF Qil Qm3 QN Qat QEL Qad.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Lemma YiW3(s u:S)op bs pl rows n bo arr tx log buf msg fence first ws kb X:let Q:=fun x=>Ydu cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
mapped s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(YA,s)=(None,u) ->
(forall h t r,reached YA s(Yi(YaA op))h ->Yl h=Yl s ->evaluate(Yi(YaA op),h)=(r,t) ->Yaf r ->(forall v,r=Some(panSem.Return v) ->Yl u=Yl t) ->(Q t/\Qdo.account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycl t)) ->Q u/\Qdo.account_snapshot s u bs tx.
Proof.
intros Q M Before After K Fetch Call Step.
split.
{ refine(YiTW cacheTag s u op bs pl rows n bo arr tx log buf msg fence first ws kb X M Before After K Fetch Call _).
intros h t r At Eq Run Flow End.
destruct(Step h t r At Eq Run Flow End)as((P&_) &Err);exact(conj P Err). }
destruct(YaL YI YA s)as(j&W).
pose proof(YiN _ s s u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaZ s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(YaZ s(n2w op))=Yh)by exact(proj1 M).
destruct(Yha s u _ j(proj1 M)Fetch Call W)as(z&jj&J& [(rv&Run& -> &_)|(exn&hh&Run&Handler&HH&_)]).
- assert(Body:exists h t value,reached YA s(Yi(YaA op))h/\
Yl h=Yl s/\evaluate(Yi(YaA op),h)=(Some(panSem.Return value),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(Yfa1 _ s _ z op rv C Cen Hop DL Run)|exact(YfZi _ s _ z op rv A Cen Hop DL Run)]. }
destruct Body as(h&t&v&At&En&Hr&Fin).
exact(YdX s t(set_locals(locals s)z)bs tx Fin(proj2(proj1(Step h t _ At En Hr I(fun _ _=>Fin))))).
- assert(Body:exists h t,reached YA s(Yi(YaA op))h/\
Yl h=Yl s/\evaluate(Yi(YaA op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(Yfa2 _ s _ z op exn C Cen Hop DL Run)|exact(YfZj _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h&t&At&En&Hr&Fin).
destruct(Step h t _ At En Hr eq_refl ltac:(intros;discriminate))as((Layout&Snap) &Stack).
destruct(Stack exn eq_refl)as(ev&rec&Fr&Lo&Gap&St).
pose proof(YQ _(YaZ s(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught u exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Yh7 t entry ev rec(f_equal(@Yy _)Fin)St)as(Ev&Cur&Empty&_).
destruct(YtI entry last ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
refine(YdX s last u bs tx End _).
refine(Ych s entry last bs tx(YdX s t entry bs tx Fin Snap)_).
exact(Y1Z cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X entry last(pinned_frame cacheTag t entry bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Fin Layout)D B(fun a Bound=>Words a ltac:(lia))).
Qed.
End TrackCache.
End QAh.
Module QcVp.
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
Import QaA Qbac Qar QY QT QU Qr8 QZ QaD QQ Qab QJ QcTk QcV4 Qdo QbL4 Qi5 Qbh QaI QN Qaq QG Qaz QaQ Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Lemma region_snapshot {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp reg len:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->memaddrs t=memaddrs s ->be t=be s ->YS bs pl rows n bo arr tx log builder fence first reg len ->w2n bs+80<=w2n reg ->w2n reg+len<=w2n tx ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n reg \/w2n reg+len<=w2n a) ->memory t a=memory s a) ->Qdo.account_snapshot s t bs tx.
Proof.
intros(top&old&fresh&warm&Ptr&_&_&BT&TF&FM&MF&FH&_&_&Bl&Tx&W&Group&_)H D B Own Before After Keep.
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
refine(Y3s s t bs tx hp old D B Bl _ _).
- intros i J;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros r Old.
assert(I:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
split;[exact(proj1(proj1 Group r I))|].
intros b size x Seg Cell.
destruct(proj1(proj1 Group r I))as(Base&_&Str&Rep).
destruct(Ycw s hp _ _ _ _ Rep Base Str b size Seg)as(_&_&End).
pose proof(proj2(proj1 Group r I)reg len b size Own Seg)as Apart.
unfold YB in Cell;unfold YV in Apart;apply Keep;lia.
Qed.
Theorem YiW4 {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first rowfloor kbuf address lo L tab ret:mapped start ->Ybw s bs pl rows n bo arr tx rowfloor log kbuf address(BuilderKeyBuffer buf)msg fence first lo L ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yj s tx 64=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")(YE bs) ->
((exists value,Ya s(strlit "value")value/\reached QG.entry_call start(Yi guestFn_jset)s/\
evaluate(Yi guestFn_jset,s)=(Some(panSem.Return ret),t)) \/
(reached QG.entry_call start(Yi guestFn_jdel)s/\
evaluate(Yi guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->Yao t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Qdo.account_snapshot s t bs tx.
Proof.
intros Ms(prior& (rn&N&_&D&_&R&O&_) &_)Before After Slot T K Cases Post.
set(owns:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
assert(Own:owns log YJ)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_).
pose proof D as(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_).
assert(Fit:w2n log+YJ<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct Cases as[(value&V&At&Run)|(At&Run)].
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YDE QG.entry_call start s t hp log tab(YE bs)value ret M H Lim Fit J Cap T K V At Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
destruct(YgXO s en bs tx log msg fence first hp next _ rn tab owns
M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
refine(Ych s en t bs tx(region_snapshot s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp log YJ R H De Be Own Before After(fun a E Gap=>Jf a(or_introl E)ltac:(lia)))_).
refine(YdX en fin t bs tx Ft _).
refine(YiTs en fin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(Build_record_table 64 52 56 8)tab rv Pen
ltac:(cbn;auto 10)Se(path_mapped _ _ _ _ Ms AtE)Te _).
left;exists(YE bs),value;auto.
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(Yfse QG.entry_call start s t hp log tab(YE bs)rn ret M H Lim Fit J Cap T K N At Run)as[Same|(en&fin&rv&next&AtE&Ev&Ft&Te&Ke&Aln&Span&Ge&De&Be&Jf)].
+destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(region_snapshot s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp log YJ R H Dom Byte Own Before After _).
intros a _ _;rewrite(f_equal fst Same:memory t=memory s);reflexivity.
+destruct(YgXO s en bs tx log msg fence first hp next _ rn tab owns
M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
refine(Ych s en t bs tx(region_snapshot s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp log YJ R H De Be Own Before After(fun a E Gap=>Jf a(or_introl E)ltac:(lia)))_).
refine(YdX en fin t bs tx Ft _).
refine(YiTs en fin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(Build_record_table 64 52 56 8)tab rv Pen
ltac:(cbn;auto 10)Se(path_mapped _ _ _ _ Ms AtE)Te _).
now right.
Qed.
End QcVp.
Module QcVq.
Import QzJ.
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
Import QgJ QbI Qbe QaB QDN QbN0 QbHo QbEj QbMy Qd0 Qar QT QU QtW QdI QIS Qsq Qvl Qr8 QmI Qh2 QaD QQ Qa6 Qbb Qaw Qab QFp QiF Qaf Qao QbLA QJ Qgl QcVp Qdo Qaa QaI QN SiteTracker QG Qaz Qbv QFs Qae Qay Qamr Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import ListNotations.
Import list.
Import alist.
Lemma YiW5 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:let buf:=YE bs in
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdH s t(w2n buf)52 ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Qdo.account_snapshot s t bs tx.
Proof.
intros buf Low High G D B W RM.
pose proof RM as(hp&old&fresh&warm&H&_).
refine(region_snapshot s t bs pl rows n bo arr tx log builder msg fence first hp buf 64 RM H D B _ Low High _).
- left;apply active_key_region.
- intros a End Away;apply W;lia.
Qed.
Theorem YiW6 {F}(start u t:state 64 F)f rest ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L:let args:=YfyA::Var Local(strlit "k")::rest in
let site:=panLang.Call(Some(None,None))f args in
let builder:=BuilderKeyBuffer buf in
mapped start ->reached QG.entry_call start site u ->f=strlit "jset" \/f=strlit "jdel" ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ya u(strlit "k")(YE bs) ->Ybw u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->Yao t bs pl rows n bo arr tx log builder msg fence first ->Qdo.account_snapshot u t bs tx.
Proof.
intros args site builder M At Kind Before After Key Rows Run Post.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbE _ _ u mid None Call Logic.I)as(vs&b&ls&rt&v&z&A&D&Body&_& ->).
assert(En:QJ.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(Y2U _ _ _ _ _ Call))). }
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof Rows as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_) &_).
pose proof Lay as(_&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
destruct(YeXY u f tx 64 _ b ls rt C Kind Ts En)as(tab&T&Slot).
pose proof(Yfy9 u f YfyA rest b ls rt _ C Kind Key En)as K.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(YcN u en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rows)as Inp.
refine(Ych u en _ bs tx(YdX u u en bs tx eq_refl(Yjd u bs tx))_).
refine(YdX en z(empty_locals(set_locals(locals u)z))bs tx eq_refl _).
refine(YiW4 start en z bs pl rows n bo arr tx log buf msg fence first
floor kbuf address lo L tab v M Inp Before After Slot T K _(Ycm(empty_locals(set_locals(locals u)z))z _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)).
assert(Here:YN site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(QiF.call_child _ _ _ _ _ _ _ Here En))as Visit.
destruct Kind as[->| ->].
- pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YeXa)as ->.
destruct(Yfsk false start en(proj1 M)Visit)as(_&_&_&_&Value).
destruct(Value eq_refl)as(val&V).
left;exists val;exact(conj V(conj Visit Body)).
- pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YeXb)as ->.
right;exact(conj Visit Body).
Qed.
Theorem YiW7 {F}(start e t:state 64 F)bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret:let builder:=BuilderKeyBuffer buf in
let P:=fun s=>Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start YAj e ->Yak bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->sok(params(strlit "set_transient_storage"))e ->P e ->evaluate(YAj,e)=(Some(panSem.Return ret),t) ->Yao t bs pl rows n bo arr tx log builder msg fence first ->Qdo.account_snapshot e t bs tx.
Proof.
intros builder P M0 At(Early&_)KeyGap After Sk So Rows Run Post.
assert(Before:w2n bs+80<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M0 At)as M.
pose proof Rows as(_& (_&_&_&_&_&R&_) &_).
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv&Lv&Sv).
destruct(shape4 vv Sv)as(w1&w2&w3&w4& ->).
pose proof R as(h&_&_&_&Hp&Al&Hi&_&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bnd).
assert(Fit:w2n(YE bs)+52<=scratchStart)by(change scratchStart with 2952790016;rewrite YE2 in Hi;lia).
cbn[YAj Yi guestFn_set_transient_storage body]in Run.
destruct(YwB YAj e e t _ _ _ _ _ ret(lr0 _ _)Run)as(b1&ls1&rt1&v1&z1&t1&En1&Run1&L1&Post1& ->).
pose proof(Qh2.lookup_body e _ _ _ _ _ _ _ _ C En1 YeXe)as ->.
destruct(Yjw(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1&W1).
pose proof(YED(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk ltac:(pose proof(w2n_lt tx);lia)Run1)as Ekey.
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in*.
destruct(YwB _ _ _ _ _ _ _ _ _ _ L1 Post1)as(b2&ls2&rt2&v2&z2&t2&En2&Run2&L2&Post2& ->).
pose proof(Yc2 _ _ _ _ C L1)as C1.
destruct En2 as(vs2&_&D2&_);rewrite C1 in D2.
pose proof(YbV 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in*.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2&_&B2&_).
assert(W:forall a,w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a ->memory x2 a=memory e a).
{ intros a Good;change(memory z2 a=memory e a);rewrite W2;exact(W1 a Good). }
assert(R2:P x2).
{ exact(YDw e x2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
Early KeyGap After(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1)W Rows). }
pose proof(YiW5 e x2 bs pl rows n bo arr tx log builder msg fence first Early ltac:(lia)
(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1)W R)as Pair2.
assert(K2:Ya x2(strlit "k")(YE bs)).
{ unfold Ya,x2,x1;lk;now rewrite Ekey. }
lazymatch goal with|-Qdo.account_snapshot _ ?last _ _=>pose proof(Ycm last t2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)as Tables2;refine(YdX e t2 last bs tx eq_refl _)end.
destruct(YfiX _ _ _ _ _ _ _ L2 Post2)as[(Ly&Ey)|[(Ln&En)|(u&Bad)]].
- refine(Ych e x2 t2 bs tx Pair2 _).
exact(YiW6 start x2 t2(strlit "jdel") []ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L
M0 ltac:(exact(Yn _ _ _ _ _ _ At(Yac _ _ _ _(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl)Before After K2 R2 Ey Tables2).
- pose proof(Yc2 _ _ _ _ C Ln)as C2.
destruct(YwB _ _ _ _ _ _ _ _ _ _ Ln En)as(b4&ls4&rt4&v4&z4&t4& (vs4&A4&D4&_) &Run4&L4&Post4& ->).
rewrite C2 in D4.
destruct(Yd2 _ _ _ _ _ _ _ _ Yew D4)as(size& -> &N4& ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as<-.
destruct(YdU(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0&Pp&Room&Lim& -> &Mem&G4).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yo e p0)in Pp;unfold Yo in Hp,Pp;rewrite Hp in Pp;injection Pp as<-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in*.
destruct(YaD(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5&E5&Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
destruct(Y8S _ _ _ _ E5)as(Names&G5&_&Writes).
assert(Keep:forall a,w2n a+8<=w2n h ->memory x5 a=memory x2 a).
{ intros a Earlier.
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite YnN in D.
injection D as<-;injection E as<-;apply YeN7;[exact Earlier|].
change(w2n h+8*4<dimword 64);pose proof(w2n_lt(Yab h(n2w 32)));lia. }
set(stop:=Yab h(n2w 32))in*.
assert(G:globals x5=globals x2|+ (strlit "heap_ptr",ValWord stop))by exact(eq_trans G5 G4).
assert(RestG:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals x2)k).
{ intros k Ne;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' &_&B4&_).
destruct(evaluate_invariants _ _ _ _ E5)as(D5&_&B5&_).
assert(R5:P x5).
{ refine(YwG x2 x5 h stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L R2 _ _ Before After).
- constructor.
+unfold Yo;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+unfold Yo;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
+unfold stop,Yab;apply aligned_align.
+lia.
+apply RestG;discriminate.
+apply RestG;discriminate.
+exact(eq_trans D5 D4').
+exact(eq_trans B5 B4).
+exact Keep.
- intros k In;apply RestG;destruct In as[<-|[<-|[<-|[]]]];discriminate. }
lazymatch goal with|-Qdo.account_snapshot _ ?last _ _=>pose proof(Ycm last t4 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Tables2)as Tables4;refine(YdX e t4 last bs tx eq_refl _)end.
assert(K5:Ya x5(strlit "k")(YE bs))by(unfold Ya;rewrite Names;unfold x4;lk;exact K2).
refine(Ych e x2 t4 bs tx Pair2 _).
refine(Ych x2 x5 t4 bs tx _ _).
+pose proof R2 as(_& (_&_&_&_&_&RM2&_) &_).
pose proof R5 as(_& (_&_&_&_&_&RM5&_) &_).
refine(region_snapshot x2 x5 bs pl rows n bo arr tx log builder msg fence first h log YJ RM2 _(eq_trans D5 D4') (eq_trans B5 B4)ltac:(left;left;right;right;right;left;right;split;reflexivity)Before After(fun a E _=>Keep a E)).
unfold Yo;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+exact(YiW6 start x5 t4(strlit "jset") [Var Local(strlit "v")]ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L
M0 ltac:(exact(Yn _ _ _ _ _ _ At(Yac _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl)Before After K5 R5 Rest Tables4).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End QcVq.
Module QcVr.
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
Theorem YiW8 {F}(start h t:state 64 F)bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ev rec kb r:let builder:=BuilderKeyBuffer buf in
let Q:=fun x=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start(Yi guestFn_op_tstore)h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YEM ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->
(forall tab,Yj h tx 64=Word tab ->w2n log+YJ<=w2n tab) ->Ya5 h ev rec ->Q h ->evaluate(Yi guestFn_op_tstore,h)=(r,t) ->Yaf r ->Q t/\Qdo.account_snapshot h t bs tx/\(forall a,Yfzs bs pl rows n bo arr tx log builder fence first kb a ->memory t a=memory h a) /\Ya5 t ev rec.
Proof.
intros builder Q M0 Site Rh Ev Fr Gap Kb Low Kgap KeyGap After Sk Order Floor Live Rows Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Rows as(_& (_&_&_& (hp0&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_) &_&
(hp&_&_&_&_&_&Max&_&TxEnd&FM&MF&FH&_&_&_&_&_&_&_&Bnd) &_) &_).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fit:w2n kb+32<=scratchStart)by(change scratchStart with 2952790016;change(w2n Yz)with 2952790016 in Max;lia).
assert(Adr:YB tx 72(tx+n2w 64)%w)by(unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
assert(Tx:forall a,Yfzs bs pl rows n bo arr tx log builder fence first kb a ->w2n a+8<=scratchStart)by(intros a(_&_&_&b&len&Rg&Cell);pose proof(Bnd b len Rg);unfold YB in Cell;change scratchStart with 2952790016;change(w2n Yz)with 2952790016 in Max;lia).
set(P:=fun x=>Q x/\Qdo.account_snapshot h x bs tx/\(forall a,Yfzs bs pl rows n bo arr tx log builder fence first kb a ->memory x a=memory h a) /\Ya5 x ev rec).
assert(Move:forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B(Rx&PairX&Slot&Current).
split;[|split].
2:{ pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
pose proof RM as(top&_&_&_&Ptr&_).
refine(Ych h x y bs tx PairX(region_snapshot x y bs pl rows n bo arr tx log builder msg fence first top log YJ RM Ptr D B
ltac:(left;left;right;right;right;left;right;split;reflexivity)Before After _)).
intros a _ _;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
2:{ split;[rewrite(f_equal fst E:memory y=memory x);exact Slot|exact(Yh7 x y ev rec E Current)]. }
refine(Yyr x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rx).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
refine(Y06(Yi guestFn_op_tstore)h P Move YKE _ M tstore_checked r t(conj Rows(conj(Yjd h bs tx)(conj(fun _ _=>eq_refl)Live)))Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YKE in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yzi f=true \/f=strlit "charge_gas").
{ unfold Ytd in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcH f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Ytu;intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
destruct(YDF _ h x ev rec M Fr site f args Stack Here x b ls rt o z At(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(StackZ&Keys&LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[|split].
2:{ pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
pose proof RM as(top&_&_&_&Ptr&_&MaxX&_).
refine(Ych h x z bs tx PairX(region_snapshot x z bs pl rows n bo arr tx log builder msg fence first top log YJ RM Ptr D B
ltac:(left;left;right;right;right;left;right;split;reflexivity)Before After _)).
intros a End _;apply LowW;exact(N.le_trans _ _ _ End MaxX). }
2:{ split;[intros i Hi;rewrite LowW by exact(Tx i Hi);exact(Slot i Hi)|exact StackZ]. }
pose proof Rx as(_& (_&_&_&_&_& (top&_&_&_&Ptr&A&Lim&_) &_) &_).
refine(YwG x z top top bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rx _ _ Before After).
+constructor;[exact Ptr|unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+intros key In;destruct En as(vs&_&Lookup&_).
pose proof(path_mapped _ _ _ _ M At)as Mx;rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(Ybx key 7 f((proj1(forallb_forall _ _))Check f(YBf f Stack))vs b ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- intros x b ls rt o z At W(vs&A&Lk&_)Body Flow.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Move x z(path_mapped _ _ _ _ M(Yac _ _ _ _ At)) (YbV 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
destruct(Ywr guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold YFz;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[exact(Y7n x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)|split].
+pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
pose proof RM as(top&_&_&_&Ptr&_).
refine(Ych h x z bs tx PairX(YiTe x z bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)RM(fun _ _ W=>W)D B _)).
intros hi a _ L0 _ _ _;apply Words;right;lia.
+split.
*intros i Hi;rewrite Words by exact(proj1 Hi);exact(Slot i Hi).
*apply(Yfzr x z ev rec Fr Current);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YeXn h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt
M Rh Ev Fr Kb Fit64 At Here En)as(_&_&G).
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
destruct(YfyD start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret
M0(reached_child _ _ _ _ _ _ Hit(QiF.call_child _ _ _ _ _ _ _ Here En))Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>Floor tab(eq_trans(eq_sym(Slot(tx+n2w 64)%w(Yfzt bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd(or_introl Adr))))F0))So(YcN x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)Body)as(Rz&PairEn&Keep).
split;[exact Rz|split].
+pose proof Rz as(_& (_&_&_&_&_&RMz&_) &_).
refine(Ych h x z bs tx PairX _).
refine(Ych x en z bs tx(YdX x x en bs tx eq_refl(Yjd x bs tx))_).
exact(YiW7 start en z bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret
M0(reached_child _ _ _ _ _ _ Hit(QiF.call_child _ _ _ _ _ _ _ Here En))Order KeyGap After ltac:(rewrite G;exact Sk)So(YcN x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)Body RMz).
+split;[|exact End].
intros i Hi;pose proof Hi as(_&KeyAway&Away&b0&len&Rg&Cell).
exact(eq_trans(Keep b0 len i Rg Cell Away KeyAway)(Slot i Hi)).
Qed.
End QcVr.
Module QcVs.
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
Import QaA QbqP QbqO QbMY QDN Qar QY Qko QGZ QAS QGc Qr8 QaJ Qap Qwo QCC QaD QQ Qab Qce QJ Qgl Qah QQZ Qx1 QcVr Qdo QaI QN QG QaQ Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition dispatch_snapshot {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first(y:state 64 F):=Yao y bs pl rows n bo arr tx log builder msg fence first/\
Qdo.account_snapshot s y bs tx.
Lemma YiW9 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:let Q:=dispatch_snapshot s bs pl rows n bo arr tx log builder msg fence first in
forall x y,YTB x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y.
Proof.
intros Q;intros x y[F0|(_&D0&B0&Keys&_)]Mem(RM&Snap).
- split;[exact(Ycm x y _ _ _ _ _ _ _ _ _ _ _ _ F0 RM)|exact(YdX s x y bs tx F0 Snap)].
- split.
+exact(proj1(Yh6H bs pl rows n bo arr tx log builder msg fence first x x y(conj RM(Yh6A x x bs tx msg eq_refl))D0 B0(fun key J=>Keys key(in_or_app _ _ _(or_introl J)))Mem)).
+refine(Ych s x y bs tx Snap(Y1B x y bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)RM(fun _ _ W=>W)D0 B0 _)).
intros a _ End _ _;exact(Mem a End).
Qed.
Theorem YiWA input ctxt s0 k s t ev rec bs pl rows n bo arr tx log buf msg fence first floor kbuf address lo items:let builder:=BuilderKeyBuffer buf in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA s ->w2n log+YJ<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ya5 s ev rec ->Yax s ->Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->eval s Yaq=Some(ValWord(n2w 93)) ->evaluate(YA,s)=(None,t) ->Qdo.account_snapshot s t bs tx.
Proof.
intros builder D start M Site After Fr Gap Lim Live Links Rows Fetch Run.
pose proof Rows as(_& (_&_&_& (_&_&_&_&_&_& (_&_&_&_&_&_&Journal&_) &_) &_&R&_) &_).
pose proof R as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_&_&_&_&_&Bnd).
pose proof(proj1(Links bs tx Bs Ts))as Fields.
assert(Floor:forall tab,Yj s tx 64=Word tab ->w2n log+YJ<=w2n tab).
{ intros tab Slot;pose proof(Fields(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
pose proof(Yfw input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&Low&Al&B&Key&Hi).
rewrite Bs in B;injection B as<-.
destruct(Ylm input ctxt s0 k s _ _ D Site(reached_root _ _))as(b&B&K0).
rewrite Bs in B;injection B as<-.
assert(Lo:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof(Yy9 input ctxt s0 k s bs tx log D M Site Bs Ts Journal BT)as KeyGap.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(Q:=dispatch_snapshot s bs pl rows n bo arr tx log builder msg fence first).
pose proof(YiW9 s bs pl rows n bo arr tx log builder msg fence first)as Keep.
assert(Result:Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\Q t/\Ya5 t ev rec).
2:{ exact(proj2(proj1(proj2 Result))). }
refine(Y8e Q Keep QG.entry_call start s t ev rec 93 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
ltac:(cbn;auto 9)Site Fetch(path_mapped _ _ _ _ M Site)Fr Gap Lim Before After _ Run).
intros h y r Hit Eq Body Good.
pose proof(YcN s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_& (_&_&_&_&_&Rh&_) &_).
pose proof(YSm h bs pl rows n bo arr tx log builder msg fence first kb Lo Hi)as Apart.
pose proof(YSo h bs pl rows n bo arr tx log builder msg fence first ev kb(YSn h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(Yh7 s h ev rec(f_equal(@Yy _)Eq)Live)as Stack.
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(F:forall tab,Yj h tx 64=Word tab ->w2n log+YJ<=w2n tab).
{ unfold Yj;rewrite(f_equal(@memory 64 _)Eq:memory h=memory s);exact Floor. }
destruct(YiW8 start h y bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo items ev rec kb r
M Hit Ready(proj1 Stack)Fr Gap
ltac:(rewrite G;exact Key)Lo ltac:(lia)KeyGap After ltac:(rewrite G;exact K0)Order F Stack H Body Good)as(Ry&Snap&Same&St).
split;[exact Ry|split;[|exact St]].
pose proof Ry as(_& (_&_&_&_&_&RB&_) &_).
exact(conj RB(Ych s h y bs tx(YdX s s h bs tx Eq(Yjd s bs tx))Snap)).
Qed.
End QcVs.
Module QcVt.
Import QcV4 Qdo Qgl QaI.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qmf QaB Qjt QlS QGo Qjp QbHN Qar QY QT QU Qcx QZ Qap QQ QgH QbO Qbl Qac Qby Qbm Ql9 QN Qas QaQ QcY QhO Qae Qcp Q68 Qad Q2F.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import alignment.
Theorem YiWB {F}(s t:state 64 F)ev bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first r addr ret:YH ev ->Yao s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 168=Word(Yx r) ->Yj s msg 152=Word(Yx r) ->Ya s(strlit "addr")addr ->evaluate(Yi guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Qdo.account_snapshot s t bs tx.
Proof.
intros Fr C M Ev S168 S152 Addr Run.
set(tab:=Yx r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycg s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Yaa(memory s)ev 168))by apply Ybp.
assert(Tab:Yaa(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaD warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Yc5 s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Ygp 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeI s ev 168(Yaa(memory s)ev 168)Ev D(Ybp s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yh(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
refine(YdX s fin t bs tx FrT _).
refine(Ych s en fin bs tx(YdX s s en bs tx eq_refl(Yjd s bs tx))_).
refine(YiTr en fin bs pl rows n bo arr tx log builder msg fence first true(Build_record_table 152 20 24 4) (Yx r)rv(Ycm s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl C) (or_introl eq_refl)S152 M eq_refl _).
left;exists addr,(n2w 1);exact(conj eq_refl(conj eq_refl SetCall)).
Qed.
Theorem YiWC {F}(s t:state 64 F)ev bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first r addr c ret:YH ev ->Yao s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 168=Word(Yx r) ->Yj s msg 152=Word(Yx r) ->Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->evaluate(Yi guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->Qdo.account_snapshot s t bs tx.
Proof.
intros Fr C M Ev S168 S152 Addr Cw Run.
change(evaluate(panLang.Seq(panLang.If YJj YY5 panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaD(panLang.If YJj YY5 panLang.Skip)_ s t ret eq_refl Run)as(u&Guard&End).
assert(EndFrame:Yl t=Yl u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
refine(YdX s u t bs tx EndFrame _).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YJj eval]in Guard;unfold Ya in Cw;rewrite Cw in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(Yc5 s u None _ _ Guard)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &WCall&Inner&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in*end.
refine(YdX s fin u bs tx Inner _).
refine(Ych s en fin bs tx(YdX s s en bs tx eq_refl(Yjd s bs tx))_).
exact(YiWB en fin ev bs pl rows n bo arr tx log builder msg fence first r addr rv Fr(Ycm s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl C)M Ev S168 S152 eq_refl WCall).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as<-;exact(Yjd s bs tx).
Qed.
Lemma YiWD {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b c ck:mapped s ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(YEe ck,s)=(None,t) ->Qdo.account_snapshot s t bs tx.
Proof.
intros M(N&Ix&LF&LH)Addr Cw E.
destruct(YaN _ _ _ N)as((Fr&_&_) &_).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YxR s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj s ev 168=Word(Yx a))by(rewrite TA;apply Ybp).
assert(S152:Yj s msg 152=Word(Yx a))by(rewrite TA,(proj1 Links);apply Ybp).
destruct(Yc5 s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,Cw;rewrite Addr,Cw in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yi guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
refine(YdX s z t bs tx Ft _).
refine(Ych s en z bs tx(YdX s s en bs tx eq_refl(Yjd s bs tx))_).
exact(YiWC en z ev bs pl rows n bo arr tx log builder msg fence first a(ev+n2w 240)%w c rv Fr(Ycm s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)M Act S168 S152 eq_refl eq_refl Body).
Qed.
End QcVt.
Module QcVu.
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
Import Qjh QbMW Qij QlS QcI Qjp QhH Qxl Qbbd Qcy Qar QT Qag QU QRL Qan QaJ QS1 Qaj QQ QbS Qs4 Qn5 Qxn Q5I QSw QWq Qab Qai QmQ Qaf QJ Qb8 Qgl QnS Qaa Qbh QaI QaR QNe QN Qaq QG Qae Qbo QxJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Lemma YiWE(base:word 64)input ctxt initial k sys s t ret0 lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first(owns:word 64->N->Prop)(s0:state 64 HostMemory.HostMemory):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret0),t) ->lower<=clock t ->reached QG.entry_call start YA sys ->reached YA sys(Yi guestFn_get_account)s ->Yba start base ->owns base 40 ->w2n YG<=w2n bs ->owns(n2w 88)(w2n bs+80-88) ->YGF(Yi guestFn_get_account)s(fun u=>Yao u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first owns/\frozen owns base s0 u).
Proof.
intros D start Root U P Run Low Sys At Work Below Sponge P88 en last v AtW(Rm&Ro&Fz)Read.
destruct(Yf60 input ctxt initial k s t ret0 lower bs pl rows n bo arr tx log builder msg fence first owns D Root U P Run Low Sponge P88 en last v AtW(conj Rm Ro)Read)as(Rl&Rol).
split;[exact Rl|split;[exact Rol|]].
pose proof(Qaa.Yn _ _ _ _ _ _ Root AtW)as Visit.
destruct Work as(Front&_&_&nib&Nib&Before).
pose proof(eq_trans(YhyY input ctxt initial k sys after_block_read en D Sys(Qaa.Yn _ _ _ _ _ _ At AtW))Nib)as NibNow.
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
pose proof Ro as(h&os&fs&ws&Hh&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yo in Hh,H;rewrite H in Hh;injection Hh as<-.
pose proof(Bounds base 40 Below)as Fit.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxk input ctxt initial k en last lower base hp nib v D Visit U P ltac:(lia)H Al ltac:(lia)Front NibNow Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
intros a T;rewrite(Keep a(proj1 T)(Yfx2 base en bs tx msg fence first owns hp a Ro H T));exact(Fz a T).
Qed.
Local Lemma tracked_account(base:word 64)input ctxt initial k root scope s t ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
let RM:=fun u=>Yao u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>Y7 u bs tx msg fence first owns in
reached QG.entry_call start root scope ->reached root scope(Yi guestFn_get_account)s ->RM s ->RO s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n YG<=w2n bs ->forall key,(account_key_phase true s tx key/\YeW s bs key \/Ye6 s tx 8 20 key/\Ye6 s bs 72 20 key) ->Ya s(strlit "addr")key ->YGF root scope(fun u=>RM u/\RO u/\frozen owns base s u) ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->RM t/\RO t/\frozen owns base s t.
Proof.
intros D start RM RO Root Visit Tables TablesO BsR TxR MsgR Sponge key Mode Ka Witness Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
refine(YMa input ctxt initial k root scope s t ret(fun u=>RM u/\RO u/\frozen owns base s u)D Root Visit(conj Tables(conj TablesO(fun a _=>eq_refl)))_ _ _ _ Run).
- intros u v E(A&B&C);exact(conj(Ycm u v bs pl rows n bo arr tx log builder msg fence first E A)(conj(Yhg u v bs tx msg fence first owns E B)(frozen_frame owns base s u v E C))).
- intros u(Live&_);destruct Live as(hp&old&fresh&warm&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u v hp next(A&B&C)Fr;split;[exact(YIn u v bs pl rows n bo arr tx log builder msg fence first hp next A Fr)|split;[exact(Ytw u v bs tx msg fence first owns hp next B Fr)|]].
intros a T;rewrite(table_older_words _ _ _ _ Fr a(Yfx2 base u bs tx msg fence first owns hp a B(table_heap_before _ _ _ _ Fr)T));exact(C a T).
- intros en last v At Fr Ad(A&B&C)Opt.
destruct Mode as[(Kp&Kb)|(Kp&Kb)].
2:{ exact(resident_frozen root scope en last s base key v bs pl rows n bo arr tx log builder msg fence first owns
Ms At A B C BsR TxR MsgR(YnK s en tx 8 20 key Fr Kp)
(YnK s en bs 72 20 key Fr Kb)(Ad key Ka)Witness Opt). }
pose proof(account_key_phase_frame true s en tx key Fr Kp)as Phase.
pose proof(Yio s en bs key Fr Kb)as Block.
pose proof(Ad key Ka)as Addr.
exact(Yfx1 base root scope en last s key v bs pl rows n bo arr tx log builder msg fence first owns Ms At A B C BsR TxR MsgR Phase Block Addr Witness Opt).
Qed.
Theorem YiWF input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start YA sys ->reached YA sys(Yi guestFn_get_account)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yba start ws ->w2n YG<=w2n bs ->forall key,(account_key_phase true s tx key/\YeW s bs key \/Ye6 s tx 8 20 key/\Ye6 s bs 72 20 key) ->Ya s(strlit "addr")key ->YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ycf s ws bs ->Ycf t ws bs/\
YbG t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys At U P Run Time Work Sponge key Mode Ka Prefix Placed.
pose proof(Qaa.Yn _ _ _ _ _ _ Sys At)as Visit.
pose proof(YP _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as Code.
pose proof(YEW s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
set(O:=Ymu ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;left;split;reflexivity).
pose proof Prefix as((hp&H&Al&Lim&Low&C) &Gap&Buf&h&old&fresh&warm&Layout&_).
assert(RM:Yao s bs pl rows n bo arr tx log builder msg fence first)by(exists h,old,fresh,warm;exact Layout).
destruct(tracked_account ws input ctxt initial k(Yi guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O
D Visit(reached_root _ _)RM Tables BsR TxR MsgR Sponge key Mode Ka(YiWE ws input ctxt initial k sys s t ret lower bs pl rows n bo arr tx log builder msg fence first O s
D Visit U P Run Time Sys At Work WsR Sponge P88)Run)as((stop&_&_&_&Ptr&A&Cap&_) &Post&Keep).
split.
{ apply(Yhe s t ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros a L U0;apply Keep;split;[lia|].
exists(n2w 88),(w2n bs+80-88);split;[exact P88|].
unfold YB;change(w2n(n2w 88:word 64))with 88.
change sourceBase with 2701131776 in Low;lia. }
refine(YPq t ws item kb bs pl rows n bo arr tx log builder msg fence first _ Gap Buf Post).
exists stop;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
destruct(YfaC s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)as(next&N&Grow&_).
unfold Yo in Ptr;rewrite Ptr in N;injection N as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
refine(Yiz s t hp stop ws item C Grow _ Dom B _).
- exact(Yar _ _(proj1 ws_pointer_after_init) (Yi guestFn_get_account,s)Code eq_refl _ _ Run).
- intros b len a Reg Cell;apply Keep;split;[|exists b,len;exact(conj(or_intror Reg)Cell)].
destruct Cell as(L&_);destruct Reg as[(-> & ->)|Seg];[exact L|].
destruct C as(_&_&_&Bound&Ready).
pose proof(YtY s hp item Ready b len Seg);lia.
Qed.
End QcVu.
Module QcVv.
Import QVL QcVt Qdo QQZ QaA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh Qei Qjt QW6 QbHS Q0x QbVB QOZ Qxl Q2F QbVP QDN QbVJ QbHN Qar Qe0 QU Qkd Qnm Qav Qan Qr8 QaJ QZ QcA Qaj QnW QaD QgB QaU Qbn Qqv QdV QQ QbS QbO QeF Qab Qai Qce QJ Qb8 QeI Qac Qah QcVu Qaa QN QkC QG QEL Qau Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Theorem YiWG input ctxt s0 k fb T chg(ext:bool)sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b floor kbuf address lo items ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq YxE(panLang.DecCall(if ext then strlit "code" else strlit "a")(YQp ext)(YwP ext)[panLang.Var Local(strlit "addr")]T))))) ->Yeh(effect_function YcH 3)T=true ->
(Yeh(effect_function YcH 2)chg=true/\
keeps_local(strlit "addr")chg=true/\keeps_local(strlit "c")chg=true) ->reached QG.entry_call start main sys ->reached main sys fb h ->Yba start ws ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->let C:=fun x=>Yop x ws item kb bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in(ext=true ->forall en z v aa ak,reached main sys(YA7 ext)en ->Y8 en ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(YA7 ext,en)=(Some(panSem.Return v),z) ->lower<=clock z ->Rows en ->C en ->(Ya5 z ev rec/\Rows z/\C z) /\Qdo.account_snapshot en z bs tx) ->Rows h ->C h ->(Ya5 t ev rec/\Rows t/\C t) /\(Qdo.account_snapshot h t bs tx).
Proof.
intros D start main Shape Ct Ch Sys At Work Bh Sponge U P Run Good Low Before After C Rows Code Init Ch0.
set(Snap:=fun x=>Qdo.account_snapshot h x bs tx).
assert(Advance:forall x y,Rows x ->Snap x ->memaddrs y=memaddrs x ->be y=be x ->
(forall q,w2n q+8<=scratchStart ->memory y q=memory x q) ->Snap y).
{ intros x y(_& (_&_&_&_&_&RM&_) &_)Prior Dom Byte W.
refine(Ych h x y bs tx Prior(Y1B x y bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)RM(fun _ _ Z=>Z)Dom Byte _)).
intros q _ End _ _;exact(W q End). }
assert(Op:forall x y,Rows x ->Snap x ->Yln x y ->Snap y).
{ intros x y R X(_&D0&B0&W);exact(Advance x y R X D0 B0 W). }
pose proof(Yjd h bs tx)as Start.
assert(Transport:forall x y,Yl y=Yl x ->
(Ya5 x ev rec/\Rows x/\C x) /\(Snap x) ->(Ya5 y ev rec/\Rows y/\C y) /\(Snap y)).
{ intros x y Eq((St&Rx&Cx) &Prev).
split;[|exact(YdX h x y bs tx Eq Prev)].
split;[exact(Yh7 x y ev rec(f_equal(@Yy _)Eq)St)|].
split;[exact(YcN x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Rx)|].
exact(Yrn x y ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Cx). }
assert(Operand:forall x y,Yln x y ->C x ->C y).
{ intros x y(G&Dom&Byte&Keep) (Placed&Cache).
split.
- apply(Yhe x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
pose proof Cache as(_&_&_&hp&old&fresh&warm& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
intros q _ Bound;apply Keep;change(w2n Yz)with scratchStart in Max;lia.
- refine(YxV ws item kb bs pl rows n bo arr tx log builder msg fence first x y _ _ Dom Byte Keep Cache);intros;now rewrite G. }
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaN _ _ _ N)as((Fr&_&_) &_).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YfgN _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[(DoneInv& (_&Done) &_)|(u1&l1&_&S1&M1&B1& (_&Keep1) &_&_&R1&F1)];[split;[|exact(Op h t Init Start Done)];exact(conj(proj1(proj1(proj2(proj2 DoneInv))))(conj(Yyr h t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Done Init)(Operand h t Done Ch0)))|apply(Transport l1 t F1)].
pose proof(Op h u1 Init Start Keep1)as Snap1.
pose proof(Yyr h u1 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Keep1 Init)as Rows1.
pose proof(Operand h u1 Keep1 Ch0)as C1.
destruct(YfgQ _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2& (_&Keep2) &_&A2&_&R2&F2);apply(Transport l2 l1 F2).
pose proof(Op u1 u2 Rows1 Snap1 Keep2)as Snap2.
pose proof(Yyr u1 u2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Keep2 Rows1)as Rows2.
pose proof(Operand u1 u2 Keep2 C1)as C2.
destruct(YfgO _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[(DoneInv& (_&Done) &_)|(u3&l3&c&S3&M3&B3& (_&Keep3) &_&Loc3&R3&F3)];[split;[|exact(Op u2 l2 Rows2 Snap2 Done)];exact(conj(proj1(proj1(proj2(proj2 DoneInv))))(conj(Yyr u2 l2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Done Rows2)(Operand u2 l2 Done C2)))|apply(Transport l3 l2 F3)].
pose proof(Op u2 u3 Rows2 Snap2 Keep3)as Snap3.
pose proof(Yyr u2 u3 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Keep3 Rows2)as Rows3.
pose proof(Operand u2 u3 Keep3 C2)as C3cache.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YkV _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ split.
2:{ destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
exact(Advance u3 l3 Rows3 Snap3 Dom Byte(proj2(proj2(Ytj chg u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Lf)))). }
split;[exact(proj1(Ytj chg u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Lf))|].
split;[|exact(YgMD ws item kb bs pl rows n bo arr tx log builder msg fence first chg u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Lf C3cache)].
exact(YfgJ chg u3 l3 ev rec 2 _ bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Cc M3 Fr(proj1 LF3)E Lf Before After Rows3). }
pose proof(YfgJ chg u3 u4 ev rec 2 _ bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Cc M3 Fr(proj1 LF3)E Logic.I Before After Rows3)as Rows4.
pose proof(YgMD ws item kb bs pl rows n bo arr tx log builder msg fence first chg u3 u4 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Logic.I C3cache)as C4cache.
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
assert(Snap4:Snap u4).
{ destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
exact(Advance u3 u4 Rows3 Snap3 Dom Byte(proj2(proj2(Ytj chg u3 u4 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Logic.I)))). }
pose proof(Ych h u4 u5 bs tx Snap4(YiWD u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5))as Snap5.
pose proof(YgMN u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")ws item kb
M4(conj N(conj I4(conj LF4(proj2 IS4))))C4cache A4 C4 E5)as C5.
destruct(YNr u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&_&Keep5&aa&ak&B5).
pose proof(YgM2 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")floor kbuf address lo items M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 Before After Rows4)as Rows5.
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
apply(Transport last l3 Ft).
pose proof(Yjq u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(YeX en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Ygc h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
assert(Site:reached main sys(YA7 ext)en).
{ eapply Yn;[exact At|rewrite Shape;exact In]. }
assert(RowsE:Rows en)by exact(YcN u5 en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl Rows5).
pose proof(Yrn u5 en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl C5)as Cen.
assert(Both:(Ya5 z ev rec/\Rows z/\C z) /\Qdo.account_snapshot en z bs tx).
{ destruct ext.
- exact(Code eq_refl en z v aa ak Site Arena5 Ben Kaddr Body ltac:(lia)RowsE Cen).
- pose proof(YiTy input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)Sponge(proj1(proj2(proj2(proj2 Ben)))) (ev+n2w 240)%w(or_introl(or_intror(conj Hi Fit)))Kaddr)as Sz.
split;[|exact Sz].
assert(Key:Yd6 en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(Yf5 en bs tx _(YdO u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
pose proof(YNN input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
split;[exact(proj1(proj1(proj1 Iz)))|].
split.
2:{ exact(YiWF input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys Site U P Body ltac:(lia)Work Sponge _(or_introl(conj Kp Kb))Kaddr(proj2 Cen) (proj1 Cen)). }
exact(YgLt input ctxt s0 k en z v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items D(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)Sponge Before After _ Kp Kb Kaddr RowsE). }
destruct Both as(HZ&Sz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
pose proof(path_mapped _ _ _ _ Ms Next)as M6.
pose proof(Yh7 z u6 ev rec eq_refl(proj1 HZ))as St6.
split.
2:{
pose proof(Ych h en z bs tx(YdX h u5 en bs tx eq_refl Snap5)Sz)as Pass.
destruct(evaluate_invariants _ _ _ _ Tail)as(Dom&_&Byte&_).
refine(Advance u6 last _(YdX h z u6 bs tx eq_refl Pass)Dom Byte(proj2(proj2(Ytj T u6 last ev rec 3 r Ct M6 Fr St6 Tail Lf)))).
exact(YcN z u6 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl(proj1(proj2 HZ))). }
split;[exact(proj1(Ytj T u6 last ev rec 3 r Ct M6 Fr St6 Tail Lf))|].
split.
2:{ exact(YgMD ws item kb bs pl rows n bo arr tx log builder msg fence first T u6 last ev rec 3 r Ct M6 Fr St6 Tail Lf(Yrn z u6 ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl(proj2(proj2 HZ)))). }
exact(YfgJ T u6 last ev rec 3 r bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Ct(path_mapped _ _ _ _ Ms Next)Fr(Yh7 z u6 ev rec eq_refl(proj1 HZ))Tail Lf Before After(YcN z u6 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl(proj1(proj2 HZ)))).
Qed.
End QcVv.
Module QcVw.
Import Qgl QaW QQZ QcV5 Qdo QaI QaA QaQ Qao.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qeb Qbe QaB QbVF QOZ QDN QbN0 QT QU Qbc QdI Qr8 Qbg QMS QaD Qr1 QQ QcH Qaw Qab QbB Qah Q5O Q0O QN Qaz Qam Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yh guestAst.
Theorem YiWH {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ret:let buf:=YE bs in
Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->YfR s tx buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n log ->w2n log+YJ<=w2n tx ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->evaluate(Yi guestFn_get_code,s)=(Some(panSem.Return ret),t) ->Qdo.account_snapshot s t bs tx.
Proof.
intros buf Prefix Cache Lo Hi After M Buf Run.
assert(Floor:w2n buf+64<=w2n tx)by lia.
assert(BeforeLog:w2n bs+80<=w2n log)by lia.
pose proof Prefix as(_& (_&_&_&_&_& (hp&_&_&_&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_) &_) &_).
assert(Interval:forall x y:state 64 F,Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->memaddrs y=memaddrs x ->be y=be x ->
(forall p,w2n p+8<=w2n buf \/w2n buf+64<=w2n p ->memory y p=memory x p) ->Qdo.account_snapshot x y bs tx).
{ intros x y(_& (_&_&_&_&_&RM&_) &_)Dom Byte K.
refine(Y1B x y bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)RM(fun _ _ W=>W)Dom Byte _).
intros p _ _ _ Safe;exact(K p(Safe Lo Hi)). }
destruct(YN7 _(YbV 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(Interval s t Prefix D B(fun c _=>f_equal(fun m=>m c)(f_equal fst Data))).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
assert(Pre:Ybw en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items).
{ refine(Yyr s en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items BeforeLog After _ Prefix).
exact(conj Ge(conj De(conj Be(fun c _=>f_equal(fun m=>m c)(f_equal fst Before))))). }
assert(Ce:YfR en tx buf)by(apply(Yxf s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybb _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(Yfh val(Yo8 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yh(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yi guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(YQh entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yz);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(Yjw entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yz);lia)Make)as(Gz&Around).
pose proof(YDw entry z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Lo Hi After Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around(YcN en entry bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items BeforeLog After eq_refl Pre))as Ck.
assert(Centry:YfR entry tx buf)by(exact(Yxf en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(Ydbp entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaD(YdZ 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(YQ _ _ _ _ Write Mu)as Mm;pose proof(YQ _ _ _ _ Run M)as Mt.
pose proof(Ydq _(YbV 8)YIy(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yy t=Yy mid)by(rewrite Final,Close;exact LastData).
assert(Cu:YfR u tx buf)by(exact(Yxf z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
pose proof(YgLy u mid bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items buf Mu After(YcN z u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items BeforeLog After eq_refl Ck)Cu Key Write)as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
refine(Ych s mid t bs tx _(Interval mid t Imid D B(fun c _=>f_equal(fun m=>m c)(f_equal fst All)))).
pose proof Ck as(_& (_&_&_&_&_&RM&_) &_).
refine(Ych s u mid bs tx _(YiTt u mid bs pl rows n bo arr tx log builder msg fence first(Build_record_table 40 52 56 8) "k" buf(Qgl.Ycm z u _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)ltac:(cbn;auto 8)Mu Key Write)).
refine(YdX s z u bs tx eq_refl _).
refine(Ych s en z bs tx(Interval s en Prefix De Be(fun c _=>f_equal(fun m=>m c)(f_equal fst Before)))_).
destruct(evaluate_invariants _ _ _ _ Make)as(Dom&_&Byte&_).
refine(Interval en z Pre Dom Byte _).
intros p Gap;apply Around;lia.
Qed.
End QcVw.
Module QcVx.
Import QVL QcVw Qdo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh QwN Qjt QbVG QbVB QbXp Q2F QbVR Qb6 QDN Qar QT QU QbHQ Qan Qr8 QaJ Qaj QPA QO4 QaD QgB QRH Qr1 QQ QbS Qa6 Qab Qai QJ Qb8 QeI Qgl Qac QcVu QcRl QhD Qaa QaI QN QG Qaz Qam.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Theorem YiWI input ctxt s0 k sys ex ef v lower floor kbuf address lo items bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target ws row kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys(Yi guestFn_ext_code_of)ex ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->Ybw ex bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->Yao ex bs pl rows n bo arr tx log builder msg fence first ->YfR ex tx(YE bs) ->YbZ ex bs tx ->Yak bs tx ->Ya ex(strlit "addr")target ->Yd6 ex bs tx target ->evaluate(Yi guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->Yba start ws ->Yop ex ws row kb bs pl rows n bo arr tx log builder msg fence first ->Yop ef ws row kb bs pl rows n bo arr tx log builder msg fence first/\
Ybw ef bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\ Qdo.account_snapshot ex ef bs tx.
Proof.
intros D start Sys Visit U P Time Sponge Gap After Prefix RM C Idx Order Addr Mode Run Work Pc.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(Qaa.Yn _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yi guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yh1 _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Idxen:YbZ en bs tx)by exact(YdO ex en _ _ eq_refl Idx).
assert(Key:Yd6 en bs tx target).
{ destruct Mode as[H|(A&B)];[now left|right].
exact(conj(YKg true ex en tx target eq_refl A)(YDY ex en bs target eq_refl B)). }
destruct(Yf5 en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yao en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycm ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
assert(Get:reached YA sys(Yi guestFn_get_account)en).
{ eapply Yn;[exact Visit|rewrite Sh;exact In]. }
pose proof(Yrn ex en ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Pc)as Cen.
pose proof(YiWF input ctxt s0 k sys en z v1 lower ws row kb bs pl rows n bo arr tx log builder msg fence first
D Sys Get U P Body ltac:(lia)Work Sponge target(or_introl(conj Kp Kb))Kaddr(proj2 Cen)(proj1 Cen))as PlaceZ.
pose proof(YgLt input ctxt s0 k en z v1 lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items D(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)Sponge Before After target Kp Kb Kaddr(YcN ex en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl Prefix))as CacheZ.
destruct(Y92 input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(Qaa.Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(Yi9 ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yao u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycm z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:YfR u1 tx(YE bs))by exact(Yi9 z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yi guestFn_ext_code_of=Yi guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yh1 _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yh(strlit "get_code")=Some(ps,(Yi guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yao en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycm u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:YfR en2 tx(YE bs))by exact(Yi9 u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yi guestFn_ext_code_of)ex(Yi guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YOE input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(get_code_rows en2 z2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items v2(YcN z en2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl CacheZ)C2(proj1 Order)Gap After Me2 Sk Body2)as Cache2.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
split.
{ pose proof(YgMR en2 z2 ws row kb bs pl rows n bo arr tx log builder msg fence first v2(Yrn z en2 ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl PlaceZ)C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Place2.
refine(Yrn z2 ef ws row kb bs pl rows n bo arr tx log builder msg fence first _ Place2).
exact(eq_trans Ft1(eq_trans Ft2 Final)). }
split.
2:{
pose proof(Y7x input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)Sponge
RMen target(or_introl(conj Kp Kb))Kaddr)as Sacc.
pose proof(YiWH en2 z2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items v2(YcN z en2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl CacheZ)C2(proj1 Order)Gap After Me2 Sk Body2)as Scode.
refine(Ych ex en ef bs tx(YdX ex ex en bs tx eq_refl(Yjd ex bs tx))_).
refine(Ych en en2 ef bs tx(YdX en z en2 bs tx eq_refl Sacc)_).
exact(YdX en2 z2 ef bs tx(eq_trans Ft1(eq_trans Ft2 Final))Scode). }
apply(YcN last1 ef bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Ft1).
apply(YcN last2 last1 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Ft2).
exact(YcN u2 last2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Final(YcN z2 u2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl Cache2)).
Qed.
Lemma YiWJ input ctxt s0 k lower sys ex ef v bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys(Yi guestFn_ext_code_of)ex ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock ef ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->Yba start ws ->YNK ex bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->evaluate(Yi guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->Ydu cacheTag ex bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yb8 ex ef bs tx msg fence first/\
Ydu cacheTag ef bs pl rows n bo arr tx log buf msg fence first ws kb X/\account_snapshot ex ef bs tx.
Proof.
intros D start Sys Visit U P Time Gap After Work(key&Floor&Order& (RM&Cache&Idx) &Addr&Lookup)Run(RT&item&address&inner&Pc&Gaps&Loc&High&Rows&Sep).
assert(Keep:Yb8 ex ef bs tx msg fence first).
{ intros own R;exact(proj1(YiLD X input ctxt s0 k ex ef v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first key
D(Yn _ _ _ _ _ _ Sys Visit)U P Time Floor RM Cache Idx Order Addr Lookup Run own R)). }
split;[exact Keep|].
destruct(YiWI input ctxt s0 k sys ex ef v lower first(n2w 0)address(Yss tx cacheTag)inner bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first key ws item kb
D Sys Visit U P Time Floor Gap After Rows RM Cache Idx Order Addr Lookup Run Work Pc)as(Post&Next&Snap).
split;[split;[exact(Keep X RT)|]|exact Snap].
exists item,address,inner;exact(conj Post(conj Gaps(conj Loc(conj High(conj Next Sep))))).
Qed.
End TrackCache.
End QcVx.
Module QcVy.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q2F Qar QT QU Qan Qr8 QaJ QaD Qr1 Qa6 Qai QJ Qb8 QeI QcVx Qdo QaI QN QG Qaz Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Theorem YiWK input ctxt s0 k sys ex ef v lower floor kbuf address lo items bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target ws row kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys(Yi guestFn_ext_code_of)ex ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->Ybw ex bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->Yao ex bs pl rows n bo arr tx log builder msg fence first ->YfR ex tx(YE bs) ->YbZ ex bs tx ->Yak bs tx ->Ya ex(strlit "addr")target ->w2n Yz<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yi guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->Yba start ws ->Yop ex ws row kb bs pl rows n bo arr tx log builder msg fence first ->Yop ef ws row kb bs pl rows n bo arr tx log builder msg fence first/\
Ybw ef bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\ Qdo.account_snapshot ex ef bs tx.
Proof.
intros D start Sys Visit U P Time Sponge Gap After Prefix RM C Idx Order Addr High Fit Run Work Pc.
exact(YiWI input ctxt s0 k sys ex ef v lower floor kbuf address lo items bs pl rows n bo arr tx log builder msg fence first target ws row kb
D Sys Visit U P Time Sponge Gap After Prefix RM C Idx Order Addr(or_introl(conj High Fit))Run Work Pc).
Qed.
End QcVy.
Module QcVz.
Import QEL QVL QcVt Qdo QQZ QaA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qei Qjt QbHS Q0x QZI QbHT QOZ Qxl Q2F QbVP QDN QbVJ QbHN Qpi Qar Qe0 QY QU Qav Qr8 QcA QbK Qaj QnW QaD QaU Qbn Qqv QdV QQ QbS QbO QeF Qab Qai QJ Qac Qbm Qaa QN QG Qau Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Theorem YiWL input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b floor kbuf address lo items ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(copy_prefix q)h ->Yad h ev ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->let Place:=fun x=>Yop x ws item kb bs pl rows n bo arr tx log builder msg fence first in
Place h ->Ybw h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->evaluate(copy_prefix q,h)=(r,t) ->Yaf r ->lower<=clock t ->Qdo.account_snapshot h t bs tx/\Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\Place t \/YzX(copy_prefix q)h ev(strlit "warm_after_charge") /\
(exists u last aa ak,Qdo.account_snapshot h u bs tx/\reached(copy_prefix q)h q u/\mapped u/\Yad u ev/\Y8 u/\
Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\Ybw u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\Place u/\
Ya u(strlit "addr")(ev+n2w 240)%w/\evaluate(q,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start Root Buf Bh U P Before After Place Init Rows Run0 Good Low.
set(Floors:=fun x:state 64 HostMemory=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items).
set(Snap:=fun x=>Qdo.account_snapshot h x bs tx).
assert(Advance:forall x y,Floors x ->Snap x ->memaddrs y=memaddrs x ->be y=be x ->
(forall cell,w2n cell+8<=scratchStart ->memory y cell=memory x cell) ->Snap y).
{ intros x y(_& (_&_&_&_&_&RM&_) &_)Prior Dom Byte W.
refine(Ych h x y bs tx Prior(Y1B x y bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)RM(fun _ _ Z=>Z)Dom Byte _)).
intros cell _ End _ _;exact(W cell End). }
assert(Op:forall x y,Floors x ->Snap x ->Yln x y ->Snap y).
{ intros x y R X(_&D0&B0&W);exact(Advance x y R X D0 B0 W). }
pose proof(Yjd h bs tx)as Start.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Operand:forall x y,Yln x y ->Place x ->Place y).
{ intros x y(G&Dom&Byte&Keep) (Placed&Cache).
split.
- apply(Yhe x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
pose proof Cache as(_&_&_&hp&old&fresh&warm& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
intros ptr _ Bound;apply Keep;change(w2n Yz)with scratchStart in Max;lia.
- refine(YxV ws item kb bs pl rows n bo arr tx log builder msg fence first x y _ _ Dom Byte Keep Cache);intros;now rewrite G. }
destruct(Yfgn h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)as[(Done& (K&H) &_)|(u3&l3&c&S3&M3&Buf3&B3& (K3&H3) &A3&C3&R3&F3)].
{ left;split;[exact(Op h t Rows Start H)|];split;[exact Done|];split;[exact(Yyr h t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After H Rows)|exact(Operand h t H Init)]. }
pose proof(Operand h u3 H3 Init)as Cache3.
pose proof(Yyr h u3 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After H3 Rows)as Rows3.
assert(Ch:Yeh(effect_function YcH 2)Yfe=true/\
keeps_local(strlit "addr")Yfe=true/\keeps_local(strlit "acc")Yfe=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
pose proof(Op h u3 Rows Start H3)as Snap3.
destruct(YkV _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ left;split.
{ destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
exact(YdX h l3 t bs tx F3(Advance u3 l3 Rows3 Snap3 Dom Byte(proj2(proj2(Ytj Yfe u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Lf))))). }
split.
2:{ split.
{ exact(YcN l3 t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After F3(YfgJ Yfe u3 l3 ev rec 2 _ bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Cc M3 Fr(proj1 LF3)E Lf Before After Rows3)). }
{ exact(Yrn l3 t ws item kb bs pl rows n bo arr tx log builder msg fence first F3(YgMD ws item kb bs pl rows n bo arr tx log builder msg fence first Yfe u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Lf Cache3)). } }
apply(Ygc h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YPp h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Yfe 2 _ Cc M3 B3 E Lf). }
pose proof(YfgJ Yfe u3 u4 ev rec 2 _ bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Cc M3 Fr(proj1 LF3)E Logic.I Before After Rows3)as Rows4.
pose proof(YgMD ws item kb bs pl rows n bo arr tx log builder msg fence first Yfe u3 u4 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Logic.I Cache3)as Cache4.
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
pose proof(YgM2 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")floor kbuf address lo items
M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 Before After Rows4)as Rows5.
pose proof(YgMN u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")ws item kb
M4(conj N(conj I4(conj LF4(proj2 IS4))))Cache4 A4 C4 E5)as Cache5.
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
assert(Snap4:Snap u4).
{ destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
exact(Advance u3 u4 Rows3 Snap3 Dom Byte(proj2(proj2(Ytj Yfe u3 u4 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Logic.I)))). }
pose proof(Ych h u4 u5 bs tx Snap4(YiWD u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5))as Snap5.
exists u5,l3,aa,ak;split;[exact Snap5|];split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[exact Rows5|].
exact(conj Cache5(conj A5(conj R5 F3))).
Qed.
End QcVz.
Module QcW0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qei Qjt QZI Q8z QbVl QOZ Qo3 Qpi Qe0 QY QT Qnj QbHZ QZ Qap QbK QaU Qbn Qqv QQ QbO QeF Qab Qce Qao QJ Qbu Qah QN QkC Qd3 Qam.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Section Window.
Context {F:Type}(h:state 64 F)(root:word 64)(stack:list(word 64))(ev rec:word 64)(tail:list(word 64*word 64))(l bs tx msg fence first:word 64).
Hypothesis Nest:nested_frames root stack((ev,rec)::tail).
Variable Q:state 64 F->Prop.
Hypothesis Keep:forall x y,Yln x y ->Q x ->Q y.
Hypothesis Pc:forall x y r,Yeh(effect_function YcH 3)copy_pc=true ->mapped x ->YH ev ->Ya5 x ev rec ->evaluate(copy_pc,x)=(r,y) ->YaX r ->Q x ->Q y.
Definition YiWM(x:state 64 F):=rj_inv h ev rec tail l bs tx msg fence first x/\Yad x ev/\Q x.
Lemma YiWN(x z:state 64 F)args p ls rt r:panSem.code x=Yh ->YiWM x ->copy_span x ev args ->QJ.entry_call x(strlit "buffer_read")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->YiWM z.
Proof.
intros Cy(J&Buf&Cell)Span En Body Flow.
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
- exact(Keep x z(conj G(conj D(conj B Low)))Cell).
Qed.
Lemma YiWO(x z:state 64 F)r:mapped x ->YiWM x ->
(forall site args u,reached copy_guard x site u ->YN site(strlit "buffer_read")args ->Yad u ev ->copy_span u ev args) ->evaluate(Yz2,x)=(r,z) ->Yaf r ->YiWM z.
Proof.
intros M B Span Run Good.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=YiWM).
assert(Move:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H(I&Fp&K);exact(conj(YUg h s t root stack ev rec tail l bs tx msg fence first Nest E D H I)
(conj(Yem s t ev E Fp)(Keep s t(conj(f_equal snd E)(conj D(conj H(fun a _=>f_equal(fun m=>m a)(f_equal fst E:memory t=memory s)))))K))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yeh Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YN site f args ->YcF copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I&Fp&K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
exact(YiWN u y args p ls rt o(proj1(path_mapped _ _ _ _ M At))
(conj I(conj Fp K))(Span site args u At Here Fp)Entry Body Flow). }
pose proof(Yux copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(YkV _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- exact(Guard _ _(reached_root _ _)B E Lf).
- destruct(Guard _ _(reached_root _ _)B E Logic.I)as(I&Buf&K).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ M S)as My.
assert(CheckPC:Yeh(effect_function YcH 3)copy_pc=true)by(vm_compute;reflexivity).
split;[exact(Ytp y z h root stack ev rec tail l bs tx msg fence first copy_pc 3 r CheckPC My Nest I R Lf)|].
split;[exact(proj2(Ysz copy_pc y z ev rec 3 r CheckPC My Fr(conj(proj1(proj1(proj1 I)))Buf)R Lf))|].
exact(Pc y z r CheckPC My Fr(proj1(proj1(proj1 I)))R Lf K).
Qed.
End Window.
End QcW0.
Module QcW1.
Import Qdo QQZ QaA Qye Qi2 QEL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qei BBCopy Qjt QZI QbHY QbVj QbSJ QbSO QbSP Q8z QbY9 QOZ Q2F QbVe QDN Qar Qe0 QY QT QU Qkd Qnm Qh7 QUU Qan Qr8 QaJ QZ Qap QbK Qaj QaD QaU Qbn QjX Q7x QQ QbS Qa6 QbO QeF Qab Qai Qce Qao QJ Qb8 Qah QcVz QcW0 QcVy Qbm Qaa QN QG Qd3 Qaz Qam Qau Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Theorem YiWP input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b floor kbuf address lo items ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let fb:=Yi guestFn_op_extcodecopy in
reached QG.entry_call start YA sys ->reached YA sys fb h ->Yd9 h ->Yak bs tx ->Yad h ev ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->Yba start ws ->evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->let Rows:=fun x=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
let Place:=fun x=>Yop x ws item kb bs pl rows n bo arr tx log builder msg fence first in
Rows h ->Place h ->(Ya5 t ev rec/\Rows t/\Place t) /\Qdo.account_snapshot h t bs tx.
Proof.
intros D start fb Sys At Ready Order Buf Bh Sponge U P KeyGap After Work Run Good Low Rows Place Init Cache.
set(Snap:=fun x=>Qdo.account_snapshot h x bs tx).
assert(Advance:forall x y,Rows x ->Snap x ->memaddrs y=memaddrs x ->be y=be x ->
(forall q,w2n q+8<=scratchStart ->memory y q=memory x q) ->Snap y).
{ intros x y(_& (_&_&_&_&_&RM&_) &_)Prior Dom Byte W.
refine(Ych h x y bs tx Prior(Y1B x y bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)RM(fun _ _ Z=>Z)Dom Byte _)).
intros q _ End _ _;exact(W q End). }
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof Bh as(N&_).
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
destruct(YiWL input ctxt s0 k YxI h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items ws item kb
D Root Buf Bh U P Before After Cache Init Run Good Low)as[(SnapT&Done)|(Warm&x&last&a1&b1&SnapX&S&M&Bf&Ba&Bx&RowsX&CacheX&Addr&Rx&F)].
{ split;[|exact SnapT];exact(conj(proj1(proj1(proj1(proj1(proj2(proj1 Done))))))(proj2 Done)). }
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
pose proof(YgMo start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv floor kbuf address lo items
C Hit M Bx Bf Ba Ent Eval Before After RowsX)as RowsY.
pose proof(YgMh start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv ws item kb
C Hit M Bx Bf Ba Ent Eval CacheX)as CacheY.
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
assert(Fn:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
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
destruct(YiWK input ctxt s0 k sys en z v lower floor kbuf address lo items bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w ws item kb
D Sys(Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge KeyGap After(YcN y en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Frame RowsY)RM CodeCache Idx Order Kaddr Hi Fit Body Work(Yrn y en ws item kb bs pl rows n bo arr tx log builder msg fence first Frame CacheY))as(CacheZ&RowsZ&Sc).
assert(Sy:Snap y).
{ set(ue:=set_locals ls0(dec_clock x))in*.
assert(ReachedExp:reached QG.entry_call start Yda ue).
{ eapply reached_child;[exact Hit|econstructor;exact Ent]. }
destruct(Yr0 start ue C ReachedExp)as(amount&Arg&Small).
destruct(Ypu ue y ev rec amount rv M Fr Gap Ba Bf(proj1(proj1(proj1(proj2 Bx))))Arg Small Eval)as(_&_&_&_&_&LowY).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&Byte&_).
exact(Advance x y RowsX SnapX Dom Byte LowY). }
pose proof(Ych h en z bs tx(YdX h y en bs tx Frame Sy)Sc)as Sz.
pose proof(path_mapped _ _ _ _ Ms Root)as Mh.
assert(Span:forall site args w,reached copy_guard u site w ->YN site(strlit "buffer_read")args ->Yad w ev ->copy_span w ev args).
{ intros site args w Here AtCall Bw.
exact(Y66 h ev rec Mh Fr Gap(proj1(proj1(proj1(proj2 Bh))))Buf Ready h eq_refl(Y8E h ev(proj1 Mh)Warm Code)u Next site args w Here AtCall Bw). }
set(Qp:=fun st=>Rows st/\Place st/\Snap st).
assert(Keep:forall x y,Yln x y ->Qp x ->Qp y).
{ intros x0 y0 H(R0&P0&S0);split.
- exact(Yyr x0 y0 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After H R0).
- destruct H as(G&Dom&Byte&K).
split;[|exact(Advance x0 y0 R0 S0 Dom Byte K)].
refine(YgMg ws item kb bs pl rows n bo arr tx log builder msg fence first x0 y0 _ _ Dom Byte K P0);intros;now rewrite G. }
assert(Pc:forall x y r,Yeh(effect_function YcH 3)copy_pc=true ->mapped x ->YH ev ->Ya5 x ev rec ->evaluate(copy_pc,x)=(r,y) ->YaX r ->Qp x ->Qp y).
{ intros x0 y0 r1 C1 M1 F1 St E1 L1(R1&P1&S1);split.
- exact(YfgJ copy_pc x0 y0 ev rec 3 r1 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items C1 M1 F1 St E1 L1 Before After R1).
- split.
2:{ destruct(evaluate_invariants _ _ _ _ E1)as(Dom&_&Byte&_).
exact(Advance x0 y0 R1 S1 Dom Byte(proj2(proj2(Ytj copy_pc x0 y0 ev rec 3 r1 C1 M1 F1 St E1 L1)))). }
exact(YgMD ws item kb bs pl rows n bo arr tx log builder msg fence first copy_pc x0 y0 ev rec 3 r1 C1 M1 F1 St E1 L1 P1). }
destruct(YiWO h root stack ev rec tail l bs tx msg fence first N Qp Keep Pc u fin r(path_mapped _ _ _ _ Mh Next)
(conj(Yjq z u h root stack ev rec tail l bs tx msg fence first N eq_refl Jz)(conj Bz(conj(YcN z u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl RowsZ)
(conj(Yrn z u ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl CacheZ)(YdX h z u bs tx eq_refl Sz)))))Span Tail Good)as(Last&_&Rf0&Pf0&Sf0).
pose proof(eq_trans F Ft)as EndFrame.
split;[|exact(YdX h fin t bs tx EndFrame Sf0)].
split;[exact(Yh7 fin t ev rec(f_equal(@Yy _)EndFrame)(proj1(proj1(proj1 Last))))|].
exact(conj(YcN fin t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After EndFrame Rf0)
(Yrn fin t ws item kb bs pl rows n bo arr tx log builder msg fence first EndFrame Pf0)).
Qed.
End QcW1.
Module QcW2.
Import QcVs Qdo QaI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import Qjt Q2F QbMY QbV8 QbSI QDN QT Qfa QUU Qes Qan Qr8 QaJ QZ Qaj QaD QaU QdE QQ QbS Qa6 QbO Qbk Qfq Qab Qai Qce QJ Qb8 Qac QcVv QcVy QeN Qaa QN QGf QG Qaz Qad.
Import BBCopy QbK QaF QcW1.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh dispatcher.
Theorem YiWQ input ctxt s0 k s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb floor kbuf address lo items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in((op=49 \/op=63 \/op=59) \/op=60) ->(op=60 ->Yd9 s) ->Yad s ev ->reached QG.entry_call start YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n bs ->Yak bs tx ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycr s bs tx msg fence first((ev,rec)::tail) ->Yet s bs pl rows n bo arr tx log builder msg fence first ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(YA,s)=(None,t) ->lower<=clock t ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->Yba start ws ->let Rows:=fun x=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
let C:=fun x=>Yop x ws item kb bs pl rows n bo arr tx log builder msg fence first in
Rows s ->C s ->(Rows t/\C t) /\(Qdo.account_snapshot s t bs tx).
Proof.
intros D start Kind Ready0 Buf At U V Floor Order N X0 R0 Ix L Fetch Call Time GapKey After Work Rows C Init Pc.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1 X0)as St.
pose proof(YcE s ev rec St)as Lo.
pose proof(proj1 L)as(hp&old&fresh&warm&Hp&_&Lim&_).
assert(Byte:List.In op YA5)by(destruct Kind as[[->|[->| ->]]| ->];cbn;auto 8).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Branch:forall h y r,reached YA s(Yi(Yt7 op))h ->Yl h=Yl s ->evaluate(Yi(Yt7 op),h)=(r,y) ->Yaf r ->
(Ya5 y ev rec/\Rows y/\C y) /\(Qdo.account_snapshot h y bs tx)).
2:{ pose(Q:=fun y=>dispatch_snapshot s bs pl rows n bo arr tx log builder msg fence first y).
assert(Return:Rows t/\Q t/\Ya5 t ev rec).
{ refine(Y8e Q(fun x y Frame W P0=>YiW9 s bs pl rows n bo arr tx log builder msg fence first x y Frame W P0)YA s s t ev rec op bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
Byte(reached_root _ _)Fetch Ms Fr Gap Lo Before After _ Call).
intros h y r Hit E Body Good.
destruct(Branch h y r Hit E Body Good)as((H&Ry&_) &Snap).
pose proof Ry as(_& (_&_&_&_&_&RM&_) &_).
refine(conj Ry(conj _ H)).
exact(conj RM(Ych s h y bs tx(YdX s s h bs tx E(Yjd s bs tx))Snap)). }
split;[split;[exact(proj1 Return)|]|exact(proj2(proj1(proj2 Return)))].
refine(YgLn YA s s t op ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first
Byte(reached_root _ _)Fetch Ms Fr Lo Gap _ Call).
intros h y r Hit E Body Good.
destruct(Branch h y r Hit E Body Good)as((H&_&Cy) &_);exact(conj H Cy). }
intros h y r Site Eq Run Good.
pose proof(Ya6 _ _ _ _ _ _ _ _ Site Call Run)as Sub.
assert(Ty:lower<=clock y)by lia.
pose proof(Yrn s h ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Pc)as Ch0.
pose proof(YcN s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Init)as Rh.
destruct(Ygc s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq(conj N(conj(conj X0(conj R0(fun _ _=>eq_refl)))(conj(conj(proj1 St)L)Ix))))as(_& (X&R&_) &LF&Ih).
assert(Bh:Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h)by exact(conj N(conj(conj X(conj R(fun _ _=>eq_refl)))(conj LF Ih))).
destruct Kind as[Kind| ->].
2:{ pose proof(Ready0 eq_refl)as Ready.
assert(BufH:Yad h ev)by(change(Yad(Yl h)ev);rewrite Eq;exact Buf).
assert(ReadyH:Yd9 h).
{ intros child A;change(Yyk(memory(Yl h))child=true);rewrite Eq.
apply Ready;change(YF(Yl s)child);rewrite<-Eq;exact A. }
exact(YiWP input ctxt s0 k s h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items ws item kb
D At Site ReadyH Order BufH Bh Floor U V GapKey After Work Run Good Ty Rh Ch0). }
destruct Kind as[->|[->| ->]].
- exact(YiWG input ctxt s0 k _ YCF Yj7 false s h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items ws item kb
D op_balance_shape(proj1 account_tails_checked)YyG At Site Work Bh Floor U V Run Good Ty Before After ltac:(intro E;discriminate E)Rh Ch0).
- exact(YiWG input ctxt s0 k _ Qjt.hash_tail Yj7 false s h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items ws item kb
D op_extcodehash_shape(proj2 account_tails_checked)YyG At Site Work Bh Floor U V Run Good Ty Before After ltac:(intro E;discriminate E)Rh Ch0).
- refine(YiWG input ctxt s0 k _ size_tail YBz true s h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items ws item kb
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)At Site Work Bh Floor U V Run Good Ty Before After _ Rh Ch0).
intros _ en z v aa ak AtCode Arena Ben Addr Body Low RowsEn CacheEn.
pose proof Ben as(_&Jen&_& (RM&CacheCode&Idx) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof(Yfgd input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w
D(Qaa.Yn _ _ _ _ _ _ At AtCode)U V Low Floor N Jen RM CacheCode Idx Order Addr Hi Fit Body)as Jz.
destruct(YiWK input ctxt s0 k s en z v lower floor kbuf address lo items bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w ws item kb
D At AtCode U V Low Floor GapKey After RowsEn RM CacheCode Idx Order Addr Hi Fit Body Work CacheEn)as(Cz&Rz&SnapZ).
exact(conj(conj(proj1(proj1(proj1 Jz)))(conj Rz Cz))SnapZ).
Qed.
Theorem YiWR input ctxt s0 k s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb floor kbuf address lo items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in((op=49 \/op=63 \/op=59) \/op=60) ->(op=60 ->Yd9 s) ->Yad s ev ->reached QG.entry_call start YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n bs ->Yak bs tx ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycr s bs tx msg fence first((ev,rec)::tail) ->Yet s bs pl rows n bo arr tx log builder msg fence first ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(YA,s)=(None,t) ->lower<=clock t ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->Yba start ws ->let Rows:=fun x=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
let C:=fun x=>Yop x ws item kb bs pl rows n bo arr tx log builder msg fence first in
Rows s ->C s ->Rows t/\C t.
Proof.
intros D start Kind Ready0 Buf At U V Floor Order N X0 R0 Ix L Fetch Call Time GapKey After Work Rows C Init Pc.
exact(proj1(YiWQ input ctxt s0 k s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb floor kbuf address lo items
D Kind Ready0 Buf At U V Floor Order N X0 R0 Ix L Fetch Call Time GapKey After Work Init Pc)).
Qed.
End QcW2.
