From Candidate Require Import ProofBatch0085 ProofBatch0000 ProofBatch0021 ProofBatch0023 ProofBatch0046 ProofBatch0003 ProofBatch0007 ProofBatch0006 ProofBatch0039 ProofBatch0054 ProofBatch0057 ProofBatch0058 ProofBatch0043 ProofBatch0002 ProofBatch0013 ProofBatch0024 ProofBatch0001 ProofBatch0082 ProofBatch0028 ProofBatch0036 ProofBatch0072 ProofBatch0035 ProofBatch0025 ProofBatch0066 ProofBatch0032 ProofBatch0012 ProofBatch0011 ProofBatch0064 ProofBatch0034 ProofBatch0073 ProofBatch0052 ProofBatch0049 ProofBatch0004 ProofBatch0037 ProofBatch0010 ProofBatch0022 ProofBatch0045 ProofBatch0018 ProofBatch0055 ProofBatch0014 ProofBatch0056 ProofBatch0047 ProofBatch0084 ProofBatch0063 ProofBatch0038 ProofBatch0029 ProofBatch0040 ProofBatch0042 ProofBatch0050 ProofBatch0053 ProofBatch0020 ProofBatch0051 ProofBatch0044 ProofBatch0041 ProofBatch0062 ProofBatch0081 ProofBatch0005 ProofBatch0026 ProofBatch0060 ProofBatch0077 ProofBatch0008 ProofBatch0078 ProofBatch0067 ProofBatch0061 ProofBatch0009 ProofBatch0074 ProofBatch0079 ProofBatch0083 ProofBatch0076 ProofBatch0059 ProofBatch0080 ProofBatch0070 ProofBatch0065 ProofBatch0071 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0069 ProofBatch0068 ProofBatch0027 ProofBatch0075 ProofBatch0019.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend Require backend_common.
From Stdlib Require ZArith.
From Galette.HOL.src.combin Require combin.
Module QbGu.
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
Import QT QN QG QJ Qao.
Open Scope N_scope.
Import QaG Qab QY QbFw.
Import QaP QrX Qaq Qf2 Qaf Qae Qcf.
Import QbG1 Qan Qko QL6 QbG5 QMW.
Local Opaque evaluate.
Import Qvk Qag QbG6.
Import QbGA Qbg QnX QaW QbGB QbGF QZj Qcs QbGI QbGJ QbA QbGO QbGP QbGQ QbGV QbGY QbGW Qwc QbGZ QbGc QMG QbGj QbGi QbBa QbGq QIB QbGs QbGr QbGC QbGm QbGt.
Local Lemma remaining_cases name:List.In name Yfb9 ->name=YfbO \/List.In name YfbT \/name=Y0a \/name=YYT \/name=pR \/name=mR.
Proof.
unfold Yfb9,YfbO,YfbT,Y0a,YYT,pR,mR.
cbn[List.map List.In];intuition congruence.
Qed.
  Theorem Yfcv input ctxt s0 k f s head child bs hp a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh f)s -> (f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->reached(Yh f)s(Yh guestFn_frame_start)head ->YF head child ->YH child ->FLOOKUP(globals head)(strlit "bs")=Some(ValWord bs) ->Yn head hp ->w2n hp<=scratchStart ->w2n bs<=w2n a ->w2n a+8<=w2n hp ->YfaA head a.
Proof.
intros D start Site Kind Reach ActiveHead Fr Name Ptr High Above Bound.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0085.QbGB.quiet_after_init as(Closed&Init&Static&Delegate&K).
assert(Bad:Yfu Yea ProofBatch0085.QbGB.Yfai ProofBatch0085.QbGB.Yfaj(Yh f)=false)by(destruct Kind as[->| ->];assumption).
destruct(Yfz _ _ _ Closed _ _ _ _ C Init Bad Site)as(q&st&Q&InitAt&Path).
pose proof(Yc3 Yea _ _ _ _ C InitAt Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(Yfah input ctxt s0 k st D InitAt)as(base&Bs&Front&Rooms).
pose proof(YJ _ _ C _ _ InitAt)as Cs.
pose proof(reached_trans _ _ _ _ _ _ Path Reach)as ToHead.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Root.
rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)ToHead))in Name.
rewrite Bs in Name;injection Name as<-.
assert(HeadRooms:YHZ head(w2n a)).
{ refine(YfaV _ _ _ head _ _ Cs K ToHead Rooms _);lia. }
refine(Yfcu head hp a(YJ _ _ C _ _ Root) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)High)))_).
intros site u args ls rt p name actual als art Visit Here Dispatch entry At Called Family Enter handler Code Same Floor.
assert(G:globals entry=globals head)by exact(f_equal snd Same).
assert(A:YF entry child)by(unfold YF;rewrite G;exact ActiveHead).
assert(Below:w2n a<w2n child)by(destruct Fr as(L&_);lia).
assert(HR:YHZ handler(w2n a))by(unfold YHZ;change(globals handler)with(globals entry);rewrite G;exact HeadRooms).
assert(Caller:reached QG.entry_call start p entry).
{ eapply reached_trans;[exact Site|];eapply reached_trans;[exact Reach|].
exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _ Visit(call_child site u _ args _ ls rt Here Dispatch))At). }
assert(Mark:YNT p=true).
{ destruct p;cbn[YN]in Called;try contradiction;destruct Called as[->_];exact Family. }
destruct(YeOg input ctxt s0 k p entry D Caller Mark)as(M&_&Gsha).
destruct(decide(name=strlit "pre_sha256"))as[->|Different].
{ assert(B:Qf2.bodyof(strlit "pre_sha256")=Yh guestFn_pre_sha256)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(YfaI entry actual als art child _(w2n hp)M Gsha Enter A Fr Below ltac:(lia)_ Floor).
all:lia. }
destruct(decide(name=strlit "pre_ripemd160"))as[->|OtherName].
{ assert(Actual:reached QG.entry_call start(Yh guestFn_frame_start)head).
{ exact(reached_trans _ _ _ _ _ _ Site Reach). }
destruct(YeRg input ctxt s0 k _ head D Actual)as(h&x&pad&RG).
destruct(YfaW head _ h x pad HeadRooms RG)as(H&X&Ppad).
assert(Ge:YFa entry h x pad)by(unfold YFa;rewrite G;exact RG).
assert(B:Qf2.bodyof(strlit "pre_ripemd160")=Yh guestFn_pre_ripemd160)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(YfaT entry actual als art child _(w2n hp)h x pad Code Ge Enter A Fr Below H X Ppad _ Floor).
lia. }
destruct(decide(name=strlit "pre_blake2f"))as[->|NoBlake].
{ assert(Full:Yft(Qf2.bodyof b2R)handler a).
{ refine(Yfb3 entry actual als art child a Code Enter A Fr Below ltac:(lia)HR _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(YhE _ handler _ Code Full(Qf2.bodyof b2R,handler) (reached_root _ _)(checked_callee entry _ _ _ _ _(proj1 M)Enter)res final Eval). }
destruct(YfbA name Family NoBlake OtherName Different)as[ClosedCase|Remaining].
2: {
assert(FrontA:w2n YG<=w2n a)by lia.
destruct(YeOq input ctxt s0 k st _ head D InitAt ToHead)as(ws&digitBase&Ws&Bs' &Fit).
rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)ToHead))in Bs'.
rewrite Bs in Bs';injection Bs' as<-.
assert(W:FLOOKUP(globals entry)(strlit "u256_ws")=Some(ValWord ws))by(rewrite G;exact Ws).
assert(Alloc:forall y sh xs tail' z,reached(Qf2.bodyof name)handler(DecCall y sh(strlit "alloc")xs tail')z ->exists ptr,Yn z ptr/\w2n a+8<=w2n ptr<=scratchStart).
{ intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
destruct(remaining_cases name Remaining)as[->|[InBn|[->|[->|[->| ->]]]]].
- exact(YfbN YfbR kzg_in entry actual als art child a(proj1 kzg_check)YfbS M Gsha FrontA Enter A Fr Below Alloc).
- pose proof(Yfbl entry name actual als art child a InBn(proj1 M)Enter A Fr Below Alloc)as Full.
intros res final Eval _;exact(YhE _ handler _ Code Full(Qf2.bodyof name,handler) (reached_root _ _)(checked_callee entry _ _ _ _ _(proj1 M)Enter)res final Eval).
- exact(Yfbx entry actual als art child a ws M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- destruct(YeOk input ctxt s0 k p entry D Caller Mark)as(_&Layout).
exact(Yfc9 entry actual als art child a ws Layout FrontA M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- refine(YfcR entry actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros sub z VisitZ;apply(YfFA input ctxt s0 k p entry D Caller Mark sub z).
exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root p entry) (call_child p entry _ actual _ als art Called Enter))VisitZ).
- destruct(Yfcs input ctxt s0 k st D InitAt)as(headerBase&Bs' &hdr&Header&Limit).
rewrite Bs in Bs';injection Bs' as<-.
assert(MemberH:List.In(header_key,96)statT)by(right;right;left;reflexivity).
unfold root_keeps in K;rewrite forallb_forall in K.
assert(Hh:FLOOKUP(globals head)header_key=Some(ValWord hdr)).
{ rewrite(proj2(Yai _ _(YHI _ _ MemberH)_ _ _ _ Cs(K _ MemberH)ToHead));exact Header. }
refine(Yfcm entry actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros key span v[Eq|[]]V;injection Eq as<- <-.
change(FLOOKUP(globals handler)header_key=Some(ValWord v))in V.
assert(HG:globals handler=globals head)by exact(f_equal snd Same);rewrite HG in V.
rewrite Hh in V;injection V as<-;unfold YlA;lia. }
assert(Full:Yft(Qf2.bodyof name)handler a).
{ refine(Yfb8 entry name actual als art child a ClosedCase Family Code Enter A Fr Below _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(YhE _ handler _ Code Full(Qf2.bodyof name,handler) (reached_root _ _)(checked_callee entry _ _ _ _ _(proj1 M)Enter)res final Eval).
Qed.
End QbGu.
Module QbGv.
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
Import QT.
Open Scope N_scope.
Import QQ Qao Qa3 Qoa Qa6 QJ Qk5 QaM Ql3 Qbm.
Import alignment.
Import Qac QY Qar Qah Qaa QG QJ.
Import SourceSemantics Parameters.
Import Qae.
Import QdH ProtectedGlobal Qau Qa8.
Import QdD Qqp QSx QeY QbFt QbFu Qan QbFw.
Theorem Yfcw input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ybl s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YZ s ->child_arena s rec ->YjY ev rec tail ->Ye0 s bs pl rows n bo arr tx log builder rootmsg fence first ->Ydh s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->evaluate(Ybl,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->Ymv s ->w2n YG<=w2n bs ->exists head child cr,reached Ybl s(Yh guestFn_frame_start)head/\ YH child/\scratchStart<=w2n cr/\w2n cr+104<=w2n child/\ Ye0 head bs pl rows n bo arr tx log builder rootmsg fence first/\ YgF head child cr bs pl rows n bo arr tx log builder rootmsg fence first a b/\ ((forall hp,Yn head hp ->w2n hp<=scratchStart ->forall addr,w2n bs<=w2n addr ->w2n addr+8<=w2n hp ->YfaA head addr) ->Yder t bs pl rows n bo arr tx log builder rootmsg fence first).
Proof.
intros D start Site Ev Arenas Ar Geo Ix G Run Q Floor.
destruct(Yfa7 input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b D Site Ev Arenas Ar Geo Ix G Run Q)as(head&last&out&child&cr&R&Fr&Sep&Low&Gap&Ih&Live&Quiet&Body&End&St&Finish).
exists head,child,cr;split;[exact R|split;[exact Fr|split;[exact Low|split;[exact Gap|split;[exact Ih|split;[exact Live|]]]]]].
intro Calls;apply Finish.
pose proof(reached_trans _ _ _ _ _ _ Site R)as At.
apply(Yfa6 input ctxt s0 k head last out bs pl rows n bo arr tx log builder rootmsg fence first D At Ih Floor Body).
intros hp Ptr Roof addr Above Below.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(proj1 Live)as(Active&Cur&Empty&_).
refine(YfaC head last child cr out addr(path_mapped _ _ _ _ M At)Empty Active Cur Fr Gap _ Quiet(Calls hp Ptr Roof addr Above Below)Body).
destruct Fr as(Base&Fit&_);change(w2n child+280<=2965299200)in Fit.
split.
- intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst addr;rewrite Yo in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;subst addr;rewrite Yo in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbGv.
Module QbGw.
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
Import QT.
Open Scope N_scope.
Import Qao Qa3 Qoa Qa6 QJ Qk5 QaM Ql3 Qbm.
Import alignment.
Import QY Qar QG QJ.
Import SourceSemantics Parameters.
Import QdH ProtectedGlobal Qau Qa8.
Import Qqp QSx QeY Qan QbGu QbGv.
  Theorem Yfcx input ctxt s0 k f caller s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh f)caller -> (f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->reached(Yh f)caller Ybl s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YZ s ->child_arena s rec ->YjY ev rec tail ->Ye0 s bs pl rows n bo arr tx log builder rootmsg fence first ->Ydh s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->evaluate(Ybl,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->Ymv s ->w2n YG<=w2n bs ->Yder t bs pl rows n bo arr tx log builder rootmsg fence first.
Proof.
intros D start Site Kind Into Ev Arenas Ar Geo Ix G Run Q Floor.
destruct(Yfcw input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b D(reached_trans _ _ _ _ _ _ Site Into)Ev Arenas Ar Geo Ix G Run Q Floor)as(head&child&cr&R&Fr&Low&Gap&Ih&Live&Finish).
apply Finish;intros hp Ptr High addr Above Below.
destruct Live as((Active&_) &Tables&_).
destruct Tables as(h&old&fresh&warm&_&_&_&_&_&_&_&_&Name&_).
exact(Yfcv input ctxt s0 k f caller head child bs hp addr D Site Kind(reached_trans _ _ _ _ _ _ Into R)Active Fr Name Ptr High Above Below).
Qed.
End QbGw.
Module QbGx.
Import Qai Qaa.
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
Import QQ QY Qgy Qg4 QaX QG Qae.
Import SourceSemantics.
Import Qac Qah QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qaa Qdh Qac Qhf Qan Qgr Qag QbY Qab Qay Qau Qcg Qfw Qa8.
Import alignment.
Import alignment.
Import Qa9 Qcg QBo QacQ Qacb Qao Qjm Qb0 QAs Q5L QxH QaK Qbi Qay Qxx QgT Qgo.
Local Opaque guestAst Yi evaluate.
Import Q9a QajU Qacb Qjm Qb0 Qaja QAs Qbu Qao Q5L QxH.
Lemma ordered_region_links {F}(s t:state 64 F)child msg(fence first:word 64):YH child ->w2n fence<=w2n msg ->w2n msg+176<=w2n first -> (forall a,w2n child<=w2n a ->memory t a=memory s a) -> (forall a,w2n fence<=w2n a ->w2n a+8<=w2n first ->memory t a=memory s a) ->Ybh s child msg ->Ybh t child msg.
Proof.
intros(Hi&Fit&Al)Lo End Above Below Links.
assert(C:forall i,i<280 ->Y8(memory t)child i=Y8(memory s)child i).
{ intros i Small;unfold Y8;f_equal;apply Above;rewrite Yo by(change(w2n child+280<=2965299200)in Fit;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(B:forall i,i+8<=176 ->Y8(memory t)msg i=Y8(memory s)msg i).
{ intros i Small;unfold Y8;f_equal;apply Below;rewrite Yo by(pose proof(w2n_lt first);lia);lia. }
unfold Ybh in*;rewrite !C,!B by lia;exact Links.
Qed.
Import QbFT Qb9o QbFP.
Theorem Yfcy {scope:prog 64} input ctxt s0 k sys en ex ef target value child floor a b sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope en ->reached scope en(Yh guestFn_ext_code_of)ex ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yd7 ex bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->Ya ex(strlit "addr")target ->Yem ex bs tx target ->FLOOKUP(globals ex)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->YH child ->Ybh ex child msg ->Yfs ex floor child a b ->w2n bs<=w2n(Yq a) ->w2n bs<=w2n(Yq b) ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->exists next,Yfs ef next child a b.
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Sp Cap Fr Links Rows LA LB Run.
set(buf:=YD bs).
pose proof(reached_trans _ _ _ _ _ _ Active Sub)as Site.
pose proof Ix as(Tables&C&A&Bidx).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(Yd7h _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&Matched&_&_&Memory&_).
assert(Rm:Yam mark bs pl rows n bo arr tx log builder msg fence first)by(eapply Ycs;[exact Entry|exact Tables]).
assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Me).
pose proof(Y46 mark after bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(YjJ ex mark _ _ Entry C) (or_introl eq_refl)eq_refl Mm Addr Mark)as Ca.
pose proof(Ydby input ctxt s0 k sys ex mark after result rv target lower bs pl rows n bo arr tx log builder msg fence first D Sys Site U P Time Floor Ix Order Mode Entry Addr Mark Ca After Tail)as(Rr&Cr&Ir).
assert(Phase:account_key_phase true mark tx target).
{ apply(account_key_phase_frame true ex mark tx target Entry);destruct Mode as[(Hi&Fit)|(H&_)];[left;auto|right;exact H]. }
assert(Sm:FLOOKUP(globals mark)(strlit "scratch_ptr")=Some(ValWord sp))by(change(FLOOKUP(globals(Yj mark))(strlit "scratch_ptr")=Some(ValWord sp));now rewrite Entry).
pose proof(Yox ex mark _ _(f_equal(@memory _ _)Entry)Links)as Lm.
destruct(YfZA input ctxt s0 k sys en mark after result target rv child floor a b sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active(reached_trans _ _ _ _ _ _ Sub After)Rm Phase Mm Addr Mark Sm Cap Fr Lm(Yi2 ex mark _ _ _ _ Entry Rows)LA LB Floor U P Time Tail)as(hr&RowR).
pose proof Rr as(hp&old&fresh&warm&H&Al&Hi&BsFit&TxFit&Fence&Msg&First&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(Y0g start lookup next M(Yac _ _ _ D)Root Hn)as An.
destruct(Ym4 input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof Tables as(h0&o&f&w&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yai _ _(proj1 Qdh.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Rk:Yam lookup bs pl rows n bo arr tx log builder msg fence first)by(eapply(YXt result lookup _ _ _ _ _ _ _ _ _ _ _ _ hp next Rr H Hn An Span);try assumption;now rewrite B,B0,BG).
assert(Lr:Ybh result child msg).
{ apply(ordered_region_links mark result child msg fence first Fr Fence Msg);[| |exact Lm].
- intros cell Bound;apply(Yf4A input ctxt s0 k sys en mark after result target rv cell sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active(reached_trans _ _ _ _ _ _ Sub After)Rm Phase Mm Addr Mark Sm ltac:(lia)ltac:(pose proof(proj1 Fr);lia)U P Time Tail).
- intros cell Lo End;exact(YfZ6 input ctxt s0 k sys en mark after result target rv cell lower bs pl rows n bo arr tx log builder msg fence first D Sys Active(reached_trans _ _ _ _ _ _ Sub After)Rm Phase Mm Addr Mark Lo End Floor U P Time Tail). }
destruct(YFI result bs pl rows n bo arr tx log builder msg fence first child hr a b Rr RowR(proj1 Lr)(proj2 Lr))as(h' &H' &_&_&Reb).
assert(Eq:hp=h')by(unfold Yn in H,H';rewrite H in H';now injection H');subst h'.
assert(Above:forall cell,scratchStart<=w2n cell ->memory lookup cell=memory result cell)by(intros cell High;exact(Yd7z input ctxt s0 k _ ex result lookup cell D(reached_trans _ _ _ _ _ _ Sys Site)Matched High)).
pose proof(YdZo result lookup hp child a b Reb Fr Dom Byte Old Above)as RowsK.
assert(Lk:Ybh lookup child msg).
{ apply(ordered_region_links result lookup child msg fence first Fr Fence Msg);[| |exact Lr];intros;[apply Above;pose proof(proj1 Fr);lia|apply Old;lia]. }
destruct(YdcK lookup codefin bs pl rows n bo arr tx log builder msg fence first cv hp child a b(path_mapped _ _ _ _ M Root)Rk Buf(proj1 Order)(proj2 Order)Fr RowsK Lk Code)as(stop&RowsF).
exists stop;exact(Yi2 codefin ef _ _ _ _ Exit RowsF).
Qed.
End QbGx.
Module QbGy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeF QaT Qae Qad Qab QU Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import QaD Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qat Qbe Qak Q6t QPV Qbc Qaj Qac Qec QcU QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG Qyo Q9V Qay QDn Qbi Qaiq QgT Qaiu QaK Qajb.
Theorem Yfcz {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let buf:=YD bs in let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in R s ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->forall a,w2n fence<=w2n a ->w2n a+8<=w2n first ->memory t a=memory s a.
Proof.
intros buf R Tables Lo Floor M Buf Run a Low End.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
assert(Bound:w2n buf+64<=w2n Yy)by lia.
destruct(YPZ _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- exact(f_equal(fun pair=>fst pair a)Data).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(Re:R en).
{ refine(YXt s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp Tables Ptr _ Al(conj(N.le_refl _)Lim)_ _ _ _ _).
- unfold Yn;now rewrite Ge.
- now rewrite Ge.
- now rewrite Ge.
- rewrite(proj2 Me);exact(eq_sym(proj2 M)).
- exact(reached_byte_order _ _ _ _ At).
- intros x _;exact(f_equal(fun pair=>fst pair x)Before). }
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybc _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfD val(YpH _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YRf entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);destruct(YjT entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as(Gz&Around);assert(Rentry:R entry)by(eapply(Ycs en entry);[reflexivity|exact Re]);pose proof(YdZw entry z bs pl rows n bo arr tx log builder msg fence first Rentry Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Rz end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaE(Yec 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaT).
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdD _(Yb3 8)YI0(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
assert(Ru:R u)by(eapply(Ycs z u);[unfold u;reflexivity|exact Rz]).
assert(Member:List.In code_row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
rewrite Mem,(YdcL u mid bs pl rows n bo arr tx log builder msg fence first code_row "k" buf Ru Member Mu Key Write fence(w2n first-w2n fence)a(or_intror(conj eq_refl eq_refl))ltac:(unfold YC;lia)).
change(memory z a=memory s a);rewrite(Around a ltac:(right;lia));exact(f_equal(fun pair=>fst pair a)Before).
Qed.
End QbGy.
Module QbGz.
Import Qai.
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
Import QQ QY Qgy Qg4 QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdh Qac Qhf Qan Qgr Qag QbY Qab Qay Qau Qcg Qfw Qa8.
Import alignment.
Import alignment.
Import Qa9 Qcg QBo QacQ Qao QaK Qbi Qay Qxx QgT Qgo.
Local Opaque guestAst Yi evaluate.
Import Q9a QajU QbGy QbFP.
Theorem Yfd0 {scope:prog 64} input ctxt s0 k sys en ex ef target value addr lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope en ->reached scope en(Yh guestFn_ext_code_of)ex ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yd7 ex bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->Ya ex(strlit "addr")target ->Yem ex bs tx target ->w2n fence<=w2n addr ->w2n addr+8<=w2n first ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->memory ef addr=memory ex addr.
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Low End Run.
set(buf:=YD bs).
pose proof(reached_trans _ _ _ _ _ _ Active Sub)as Site.
pose proof Ix as(Tables&C&A&Bidx).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(Yd7h _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&Matched&_&_&Memory&_).
assert(Rm:Yam mark bs pl rows n bo arr tx log builder msg fence first)by(eapply Ycs;[exact Entry|exact Tables]).
assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Me).
pose proof(Y46 mark after bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(YjJ ex mark _ _ Entry C) (or_introl eq_refl)eq_refl Mm Addr Mark)as Ca.
pose proof(Ydby input ctxt s0 k sys ex mark after result rv target lower bs pl rows n bo arr tx log builder msg fence first D Sys Site U P Time Floor Ix Order Mode Entry Addr Mark Ca After Tail)as(Rr&Cr&Ir).
assert(Phase:account_key_phase true mark tx target).
{ apply(account_key_phase_frame true ex mark tx target Entry);destruct Mode as[(Hi&Fit)|(H&_)];[left;auto|right;exact H]. }
pose proof(YfZ6 input ctxt s0 k sys en mark after result target rv addr lower bs pl rows n bo arr tx log builder msg fence first D Sys Active(reached_trans _ _ _ _ _ _ Sub After)Rm Phase Mm Addr Mark Low End Floor U P Time Tail)as Hr.
pose proof Rr as(hp&old&fresh&warm&H&Al&Hi&BsFit&TxFit&Fence&Msg&First&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
assert(Hk:memory lookup addr=memory result addr)by(apply Old;lia).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(Y0g start lookup next M(Yac _ _ _ D)Root Hn)as An.
destruct(Ym4 input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof Tables as(h&o&f&w&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yai _ _(proj1 Qdh.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Rk:Yam lookup bs pl rows n bo arr tx log builder msg fence first)by(eapply(YXt result lookup _ _ _ _ _ _ _ _ _ _ _ _ hp next Rr H Hn An Span);try assumption;now rewrite B,B0,BG).
pose proof(Yfcz lookup codefin bs pl rows n bo arr tx log builder msg fence first cv Rk(proj1 Order)(proj2 Order)(path_mapped _ _ _ _ M Root)Buf Code addr Low End)as Hf.
change(memory(Yj ef)addr=memory(Yj ex)addr);rewrite Exit,<-Entry;change(memory codefin addr=memory mark addr);now rewrite Hf,Hk,Hr.
Qed.
End QbGz.
Module QbH0.
Import Qai.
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
Import QQ QY Qgy Qg4 QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdh Qac Qhf Qan Qgr Qag QbY Qab Qay Qau Qcg Qfw Qa8.
Import alignment.
Import alignment.
Import Qa9 Qcg QBo QacQ Qacb Qao QaK Qbi Qay Qxx QgT Qgo.
Local Opaque guestAst Yi evaluate.
Import Q9a QajU QajV Qacb Qb9o.
Theorem Yfd1 {scope:prog 64} input ctxt s0 k sys en ex ef target value addr sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope en ->reached scope en(Yh guestFn_ext_code_of)ex ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yd7 ex bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->Ya ex(strlit "addr")target ->Yem ex bs tx target ->FLOOKUP(globals ex)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->memory ef addr=memory ex addr.
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Sp Cap High Run.
set(buf:=YD bs).
pose proof(reached_trans _ _ _ _ _ _ Active Sub)as Site.
pose proof Ix as(Tables&C&A&Bidx).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(Yd7h _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&Matched&_&_&Memory&_).
assert(Rm:Yam mark bs pl rows n bo arr tx log builder msg fence first)by(eapply Ycs;[exact Entry|exact Tables]).
assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Me).
pose proof(Y46 mark after bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(YjJ ex mark _ _ Entry C) (or_introl eq_refl)eq_refl Mm Addr Mark)as Ca.
pose proof(Ydby input ctxt s0 k sys ex mark after result rv target lower bs pl rows n bo arr tx log builder msg fence first D Sys Site U P Time Floor Ix Order Mode Entry Addr Mark Ca After Tail)as(Rr&Cr&Ir).
assert(Phase:account_key_phase true mark tx target).
{ apply(account_key_phase_frame true ex mark tx target Entry);destruct Mode as[(Hi&Fit)|(H&_)];[left;auto|right;exact H]. }
assert(Sm:FLOOKUP(globals mark)(strlit "scratch_ptr")=Some(ValWord sp))by(change(FLOOKUP(globals(Yj mark))(strlit "scratch_ptr")=Some(ValWord sp));now rewrite Entry).
pose proof(Yf4A input ctxt s0 k sys en mark after result target rv addr sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active(reached_trans _ _ _ _ _ _ Sub After)Rm Phase Mm Addr Mark Sm Cap High U P Time Tail)as Hr.
pose proof(Yd7z input ctxt s0 k _ ex result lookup addr D(reached_trans _ _ _ _ _ _ Sys Site)Matched High)as Hk.
pose proof Rr as(hp&old&fresh&warm&H&Al&Hi&BsFit&TxFit&Fence&Msg&First&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(Y0g start lookup next M(Yac _ _ _ D)Root Hn)as An.
destruct(Ym4 input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof Tables as(h&o&f&w&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yai _ _(proj1 Qdh.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Rk:Yam lookup bs pl rows n bo arr tx log builder msg fence first)by(eapply(YXt result lookup _ _ _ _ _ _ _ _ _ _ _ _ hp next Rr H Hn An Span);try assumption;now rewrite B,B0,BG).
pose proof(Ydc2 lookup codefin bs pl rows n bo arr tx log builder msg fence first cv Rk(proj1 Order)(proj2 Order)(path_mapped _ _ _ _ M Root)Buf Code addr High)as Hf.
change(memory(Yj ef)addr=memory(Yj ex)addr);rewrite Exit,<-Entry;change(memory codefin addr=memory mark addr);now rewrite Hf,Hk,Hr.
Qed.
End QbH0.
Module QbH1.
Import Qai Qaa.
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
Import Qgy Qg4 QaX QG.
Import SourceSemantics.
Import QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qaa Qhf Qan QbY Qab Qau Qfw Qa8.
Import alignment.
Import alignment.
Import Qa9 Qao Qb0 Qgo.
Local Opaque guestAst Yi evaluate.
Import Qao Qbu Qb0 QbH0 QbGz.
Theorem Yfd2 {scope:prog 64} input ctxt s0 k sys en ex ef target value(ev:word 64)child sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope en ->reached scope en(Yh guestFn_ext_code_of)ex ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yd7 ex bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->Ya ex(strlit "addr")target ->Yem ex bs tx target ->FLOOKUP(globals ex)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->w2n ev<=w2n child ->YH child ->Ybh ex child msg ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->Ybh ef child msg.
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Sp Cap Below(Hi&Roof&Al)Links Run.
pose proof Ix as((hp&old&fresh&warm&H&A&Lim&Bs&Tx&Fence&Msg&First&_) &_).
assert(High:forall i,i<280 ->Y8(memory ef)child i=Y8(memory ex)child i).
{ intros i Small;unfold Y8;f_equal.
apply(Yfd1 input ctxt s0 k sys en ex ef target value _ sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode Sp);[| |exact Run].
all:rewrite Yo by(change(w2n child+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Low:forall i,i+8<=176 ->Y8(memory ef)msg i=Y8(memory ex)msg i).
{ intros i Small;unfold Y8;f_equal.
apply(Yfd0 input ctxt s0 k sys en ex ef target value _ lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode);[| |exact Run].
all:rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
unfold Ybh in*;rewrite !High,!Low by lia;exact Links.
Qed.
End QbH1.
Module QbH2.
Import Qai Qaa.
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
Import Qgy Qg4 QaX QG.
Import SourceSemantics.
Import QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qaa Qhf Qan Qag QbY Qab Qau Qfw Qa8.
Import alignment.
Import alignment.
Import Qa9 Qao Qgo.
Local Opaque guestAst Yi evaluate.
Import QdS QbE Qej Qao QkZ.
Example ext_keeps_frame_pointer:keeps_key YZL Yb6f(Yh guestFn_ext_code_of)=true.
Proof. vm_compute;reflexivity. Qed.
Import QbH0.
Theorem Yfd3 {scope:prog 64} input ctxt s0 k sys en ex ef target value ev lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope en ->reached scope en(Yh guestFn_ext_code_of)ex ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yd7 ex bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->Ya ex(strlit "addr")target ->Yem ex bs tx target ->Yg8 ex ev ->YH ev ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->(forall i,i<280 ->Yl ef ev i=Yl ex ev i) /\(Yae ex ev ->Yae ef ev).
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Stack Fr Run.
destruct Stack as(base&height&cap&fp&sp&_&_&_&_&_&_&_&Sp&_&_&_&Below).
destruct Fr as(High&End&Al).
assert(Cells:forall i,i<280 ->Yl ef ev i=Yl ex ev i).
{ intros i Small;unfold Yl.
apply(Yfd1 input ctxt s0 k sys en ex ef target value _ sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode Sp);[| |exact Run].
all:rewrite Yo by(change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact Cells|apply Yjs].
- assert(Code:code start=Yi)by exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D).
exact(Yb6g _ ex ef _(YJ _ _(YJ _ _(YJ _ _ Code _ _ Sys)_ _ Active)_ _ Sub)ext_keeps_frame_pointer Run).
- intros i Off;apply Cells;destruct Off as[->|[->| ->]];lia.
Qed.
End QbH2.
Module QbH3.
Import Qai.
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
Import QQ QY Qgy Qg4 QaX QG Qad.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac Qhf Qan Qar QbY Qab Qau Qfw Qa8.
Import alignment.
Import alignment.
Import Qa9 Qao Qgo.
Local Opaque guestAst Yi evaluate.
Import QbE Qao QkZ QajZ QajW QMm Qcn Ql3 QbH2.
Theorem Yfd4 {scope:prog 64} input ctxt s0 k sys en ex ef target value ev rec lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope en ->reached scope en(Yh guestFn_ext_code_of)ex ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yd7 ex bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->Ya ex(strlit "addr")target ->Yem ex bs tx target ->YZ ex ->Ya7 ex ev rec ->child_arena ex rec ->YH ev ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->YZ ef/\Ya7 ef ev rec/\child_arena ef rec/\(Yae ex ev ->Yae ef ev).
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Arenas Stack Child Fr Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _ M Sys)Active)Sub)as Me.
destruct(Yfd3 input ctxt s0 k sys en ex ef target value ev lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode(proj2(proj2(proj2 Stack)))Fr Run)as(Fields&Buffer).
destruct(YdcJ ex ef ev rec value Me Stack Child Fields Run)as(St&Ch).
split;[|exact(conj St(conj Ch Buffer))].
destruct(Ydbv input ctxt s0 k sys ex ef lower target value bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Active Sub)U P Time Floor Ix Order Key Mode Run)as((next&old&fresh&warm&H&Al&Lim&BsFit&TxFit&Fence&Msg&First&_) &_).
destruct Arenas as(hp&fp&top& (Hp&Fp&Sp) & (_&_&A&B&C&_&Af&As_)).
exists next,fp,top;split.
- split;[exact H|split;[|exact(YdcH ex ef top value Me Sp Run)]].
change(FLOOKUP(globals ef)YZL=Some(ValWord fp));rewrite(Yb6g _ ex ef _(proj1 Me)ext_keeps_frame_pointer Run);exact Fp.
- assert(Low:sourceBase<=w2n YG)by(vm_compute;discriminate).
unfold YbA;change(w2n Yy)with scratchStart in Lim;repeat split;assumption||lia.
Qed.
End QbH3.
Module QbH4.
Import Qai.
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
Import QY Qgy Qg4 QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qhf Qan QbY Qab Qau Qfw Qa8.
Import alignment.
Import alignment.
Import Qa9 Qao Qjm Qgo.
Local Opaque guestAst Yi evaluate.
Import QbE Qao Qp6 Qjm QbH1 QbH3.
Theorem Yfd5 {scope:prog 64} input ctxt s0 k sys en ex ef target value ev rec root lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope en ->reached scope en(Yh guestFn_ext_code_of)ex ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yd7 ex bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->Ya ex(strlit "addr")target ->Yem ex bs tx target ->YH ev ->YH root ->w2n ev<=w2n root ->Ygh ex ev rec root bs pl rows n bo arr tx log builder msg fence first -> (forall hp a b,Yfs ex hp root a b ->exists next,Yfs ef next root a b) ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->Ygh ef ev rec root bs pl rows n bo arr tx log builder msg fence first/\(Yae ex ev ->Yae ef ev).
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Fr Root Geo(A&Ch&St&Links&a&b&G& (hp&Rows) &RL)RowsAfter Run.
destruct(Yfd4 input ctxt s0 k sys en ex ef target value ev rec lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode A St Ch Fr Run)as(Ae&Se&Ce&Buffer).
destruct(Ydbv input ctxt s0 k sys ex ef lower target value bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Active Sub)U P Time Floor Ix Order Key Mode Run)as(Re&_).
destruct(proj2(proj2(proj2 St)))as(base&height&cap&fp&sp&_&_&_&_&_&_&_&Sp&_&_&_&Cap).
pose proof(Yfd2 input ctxt s0 k sys en ex ef target value ev ev sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode Sp Cap(N.le_refl _)Fr Links Run)as L.
pose proof(Yfd2 input ctxt s0 k sys en ex ef target value ev root sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode Sp Cap Geo Root RL Run)as Rl.
split;[|exact Buffer];split;[exact Ae|split;[exact Ce|split;[exact Se|split;[exact L|]]]].
exists a,b;exact(conj Re(conj(RowsAfter hp a b Rows)Rl)).
Qed.
End QbH4.
Module QbH5.
Import Qai Qaa.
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
Import Qgy Qg4 QaX QG.
Import SourceSemantics.
Import QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qaa Qhf Qan QbY Qab Qau Qfw Qa8.
Import alignment.
Import alignment.
Import Qa9 Qao Qjm Qgo.
Local Opaque guestAst Yi evaluate.
Import QbE Qp6 Qjm Qbu Qao.
Definition ordered_message_handles {F}(s:state 64 F)(bs msg:word 64):=w2n bs<=w2n(Y8(memory s)msg 152) /\w2n bs<=w2n(Y8(memory s)msg 160).
Import QbGx QbGz QbH4.
Theorem Yfd6 {scope:prog 64} input ctxt s0 k sys en ex ef target value ev rec root lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope en ->reached scope en(Yh guestFn_ext_code_of)ex ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yd7 ex bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->Ya ex(strlit "addr")target ->Yem ex bs tx target ->YH ev ->YH root ->w2n ev<=w2n root ->Ygh ex ev rec root bs pl rows n bo arr tx log builder msg fence first ->ordered_message_handles ex bs msg ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->Ygh ef ev rec root bs pl rows n bo arr tx log builder msg fence first/\ordered_message_handles ef bs msg/\(Yae ex ev ->Yae ef ev).
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Fr Root Geo Setup Handles Run.
pose proof Setup as(_&_&St&_&a&b&R&_&RootLinks).
pose proof(proj2(proj2(proj2 St)))as(base&height&cap&fp&sp&_&_&_&_&_&_&_&Sp&_&_&_&Cap).
assert(Rows:forall hp a b,Yfs ex hp root a b ->exists next,Yfs ef next root a b).
{ intros hp ra rb Rows;pose proof Rows as(A&B&_);destruct Handles as(La&Lb);destruct RootLinks as(L&S).
apply(Yfcy input ctxt s0 k sys en ex ef target value root hp ra rb sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode Sp ltac:(lia)Root(conj L S)Rows);[rewrite A,L;exact La|rewrite B,S;exact Lb|exact Run]. }
destruct(Yfd5 input ctxt s0 k sys en ex ef target value ev rec root lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode Fr Root Geo Setup Rows Run)as(SetupT&Buffer).
split;[exact SetupT|split;[|exact Buffer]].
destruct R as(h&old&fresh&warm&H&Al&Lim&Bs&Tx&Fence&Msg&First&_).
assert(Keep:forall i,i+8<=176 ->Y8(memory ef)msg i=Y8(memory ex)msg i).
{ intros i Small;unfold Y8;f_equal;apply(Yfd0 input ctxt s0 k sys en ex ef target value _ lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode);[| |exact Run];rewrite Yo by(pose proof(w2n_lt h);lia);lia. }
unfold ordered_message_handles in*;rewrite !Keep by lia;exact Handles.
Qed.
End QbH5.
Module QbH6.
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
Import QT.
Open Scope N_scope.
Import QQ Qao Qa3 Qoa Qa6 QJ QaM Qaj Qax QeA.
Import alignment.
Import QG QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal.
Import Qab Qaj QLu QaM Qg7 QaT Qau Qa8 Qbs Qrl Qbb Qao Qbc QIL QDd Q0p Qaje QaS.
Theorem Yfd7 {F}(s t:state 64 F)bs msg ret:mapped s ->evaluate(Yjt,s)=(Some(panSem.Return ret),t) -> (forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->ordered_message_handles z bs msg/\YaK(w2n msg+176)(globals z)) ->ordered_message_handles t bs msg.
Proof.
intros M Run Code.
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]YdF7,s)=(Some(panSem.Return ret),t))in Run.
pose proof(Yaod _ _ _ _ _ _ _ _ Run)as Tick.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&Args&Look&Call&Tail&Exit).
destruct(Code b ls rt val z ltac:(exists vs;auto)Call)as(Bz&Hz).
apply(Ydda last t bs msg);[now rewrite Exit|].
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
assert(Mm:mapped mid)by exact(YI _ _ _ _ Call M).
change(evaluate(DecCall(strlit "v")One(strlit "is_valid_delegation")[RField 0(Var Local(strlit "code"));RField 1(Var Local(strlit "code"))]YdF8,mid)=(Some(panSem.Return ret),last))in Tail.
destruct(Ybc _ _ _ _ _ _ _ _ Tail)as(ws&pc&l&ty&v&y&fin&A&L&Validate&Decision&End).
rewrite(proj1 Mm)in L.
pose proof(Yb3 12 _(proj1 delegation_readers)ws pc l ty L(set_locals l(dec_clock mid))y _(proj1 Mm)Validate)as Ec.
apply(Ydda fin last bs msg);[now rewrite End|].
lazymatch type of Decision with evaluate(_,?st)=_=>set(gate:=st)in*end.
assert(Mg:mapped gate)by exact(YI _ _ _ _ Validate Mm).
assert(Bg:ordered_message_handles gate bs msg)by exact(Ydda z gate bs msg Ec Bz).
assert(Hg:YaK(w2n msg+176)(globals gate))by(destruct Hz as(h&Hp&Hi);exists h;split;[change(FLOOKUP(globals y)(strlit "heap_ptr")=Some(ValWord h));rewrite(f_equal snd Ec:globals y=globals mid);exact Hp|exact Hi]).
change(evaluate(Seq YTZ YdF9,gate)=(Some(panSem.Return ret),fin))in Decision.
rewrite evaluate_eqn in Decision;cbn[evaluate_body]in Decision;rewrite fix_clock_evaluate in Decision.
destruct(evaluate(YTZ,gate))as[[r|]after]eqn:Guard in Decision.
- injection Decision as -> <-;exact(Ydda gate after bs msg(YdD _(Yb3 12)YTZ(proj1(proj2 delegation_readers))gate after _(proj1 Mg)Guard)Bg).
- pose proof(YdD _(Yb3 12)YTZ(proj1(proj2 delegation_readers))gate after _(proj1 Mg)Guard)as Data.
assert(Ha:YaK(w2n msg+176)(globals after))by(destruct Hg as(h&Hp&Hi);exists h;split;[rewrite(f_equal snd Data:globals after=globals gate);exact Hp|exact Hi]).
rewrite cost_buffer_shape in Decision;destruct(Yddb after fin(strlit "da")YdFB YdFA bs msg ret(YI _ _ _ _ Guard Mg)Ha(Ydda gate after bs msg Data Bg)Decision)as(u&out&Mu&Bu&Q&Eq).
apply(Ydda out fin bs msg(f_equal(@Yx _)Eq)).
exact(Ydda u out bs msg(YdD _(Yb3 12)YdFA(proj2(proj2 delegation_readers))u out _(proj1 Mu)Q)Bu).
Qed.
End QbH6.
Module QbH7.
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
Import QT QN.
Open Scope N_scope.
Import QQ Qao Qa3 Qoa Qa6 QJ QaM Qak.
Import alignment.
Import Qbu Qaa QJ.
Import SourceSemantics Parameters.
Import Qae.
Import QAs ProtectedGlobal Qau Qa8.
Import Qab QLu QaM Qp6 Qcs Qadk QbA Qb9 QIL QCI Q0h Qbk Qjh Qadw Qa6.
Lemma gas_keeps_warm_key {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:YH ev ->Ygh s ev rec root bs pl rows n bo arr tx log builder msg fence first ->globals t=globals s -> (forall addr,(forall i,List.In i[64;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr) ->Yx5 s(Y8(memory s)ev 168)key ->Yx5 t(Y8(memory t)ev 168)key.
Proof.
intros Fr(_&_&_& (Av&Sv) &a&b&Tables& (floor&Rows) &A&B)Gl Mem(hp&Hp&Rel).
destruct(YFI s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(h&H&Al&Limit&Pa&Pb&Wa&Wb&Ra&_).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
pose proof(proj1 Ra)as(_&_&_&_&_&_&_&End&pos&next&live&slots& ((HL&NR&_) &_) &_).
assert(Tab:Y8(memory s)ev 168=Yq a)by congruence.
assert(Hd:Y8(memory t)ev 168=Y8(memory s)ev 168).
{ unfold Y8;rewrite Mem;[reflexivity|]. intros i[<-|[<-|[]]]E;apply Qa6.YdC in E;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Word:forall i,i<=80 ->Y8(memory t)(Yq a)i=Y8(memory s)(Yq a)i).
{ intros i Small;unfold Y8;rewrite Mem;[reflexivity|]. intros j J;apply Yq3;[exact Fr|cbn in J;intuition lia|rewrite Yo by(pose proof(w2n_lt hp);lia);change(w2n hp<=scratchStart)in Limit;lia]. }
exists hp;split;[unfold Yn;now rewrite Gl|]. rewrite Hd,Tab in*;now rewrite !Word by lia.
Qed.
Definition delegation_charge:prog 64:=panLang.Call(Some(None,None))(strlit "charge_gas")[RField 2(Var Local(strlit "dl"))].
Import Qaje Qbu.
Theorem Yfd8 {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Ygh s ev rec root bs pl rows n bo arr tx log builder msg fence first ->ordered_message_handles s bs msg ->evaluate(delegation_charge,s)=(None,t) ->ordered_message_handles t bs msg.
Proof.
intros M Fr Live Handles E;destruct(Ydi s t None _ _ E)as(p&ls&rt&rv&z&Enter&Run&Frame&Loc).
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(Gl:globals t=globals s)by(change(globals(Yj t)=globals s);rewrite Frame;exact(YdEJ en z _ _(or_intror eq_refl)(proj1 M)Run)).
assert(Mem:forall addr,(forall i,List.In i[64;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr).
{ intros addr Away;change(memory(Yj t)addr=memory s addr);rewrite Frame.
assert(Safe:Yft(Yh guestFn_charge_gas)en addr).
{ apply(YCY(Yh guestFn_charge_gas)en ev(YdB[]) [64;184]addr(proj1 M) (proj1(proj1(proj2(proj2 Live)))) (Yz6[]0 eq_refl) (Yxj[]_ eq_refl)eq_refl Away). }
exact(YhE(Yh guestFn_charge_gas)en addr(proj1 M)Safe(_,en)(reached_root _ _) (QbA.checked_callee _ _ _ _ _ _(proj1 M)Enter)_ z Run). }
pose proof Live as(_&_&_&_&a&b& (hp&old&fresh&warm&H&Al&Lim&Bs&Tx&Fence&Msg&First&_) &_).
assert(Keep:forall j,j+8<=176 ->Y8(memory t)msg j=Y8(memory s)msg j).
{ intros j Small;unfold Y8;f_equal;apply Mem;intros i In Eq.
destruct Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof;apply(f_equal w2n)in Eq.
destruct In as[<-|[<-|[]]];rewrite !Yo in Eq by(pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in*;lia);change(w2n hp<=scratchStart)in Lim;lia. }
unfold ordered_message_handles in*;rewrite !Keep by lia;exact Handles.
Qed.
End QbH7.
Module QbH8.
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
Import QT QN.
Open Scope N_scope.
Import QU QQ Qao Qa3 Qoa Qa6 QJ QaM Qaj Qak.
Import alignment.
Import Qbu QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qau Qa8.
Import Qab Qaj QLu QaM Qp6 QIL QCI Q0h QF6 Qbk Q3X Qadw Qa6 Q52 Q0w Qajs QbFb QbH7 Qaje Q0p.
Lemma Yfd9 {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:mapped s ->YH ev ->YH root ->Ygh s ev rec root bs pl rows n bo arr tx log builder msg fence first ->ordered_message_handles s bs msg ->Ya s(strlit "code_address")key ->Yx5 s(Y8(memory s)ev 168)key ->evaluate(delegated_warm,s)=(None,t) ->ordered_message_handles t bs msg.
Proof.
intros M Fr Root Live Handles Word Key E;destruct(Ydi s t None _ _ E)as(p&ls&rt&rv&z&Enter&Run&Frame&Loc).
pose proof(Y9o s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
apply(Ydda z t bs msg(f_equal(@Yx _)Frame)).
exact(YfZc en z ev rec root bs pl rows n bo arr tx log builder msg fence first key rv Fr Root M(Yo0 s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live)Handles Addr ltac:(right;right;exists key;auto)Run).
Qed.
Theorem YfdA {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first ret:mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->Ygh s ev rec root bs pl rows n bo arr tx log builder msg fence first ->ordered_message_handles s bs msg ->YdFI s ev ret ->FLOOKUP(locals s)(strlit "dl")=Some ret -> (forall key fee,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->Ya s(strlit "code_address")key) ->evaluate(YVj,s)=(None,t) ->ordered_message_handles t bs msg.
Proof.
intros M Fr Root Geo Live Handles Priced Dl Project E.
change(evaluate(If(Cmp NotEqual(RField 0(Var Local(strlit "dl")))(panLang.Const(n2w 0))) (Seq delegation_charge delegated_warm)panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Dl in E.
destruct Priced as[(other& ->)|(key&fee&R&Placed)].
- change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as<-;exact Handles.
- pose proof(Project key fee R)as Word;subst ret.
change(evaluate(Seq delegation_charge delegated_warm,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(delegation_charge,s))as[[r|]mid]eqn:C in E;[discriminate|].
destruct(YdFK s mid ev rec root bs pl rows n bo arr tx log builder msg fence first key M Fr Root Geo Live Placed C)as(Pm&At&L).
pose proof(Yfd8 s mid ev rec root bs pl rows n bo arr tx log builder msg fence first M Fr Live Handles C)as Keep.
assert(Wm:Ya mid(strlit "code_address")key)by(unfold Ya;now rewrite L).
exact(Yfd9 mid t ev rec root bs pl rows n bo arr tx log builder msg fence first key(YI _ _ _ _ C M)Fr Root Pm Keep Wm At E).
Qed.
End QbH8.
Module QbH9.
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
Import lemmas.
Import alignment.
Import asm.
Import SourceSemantics Parameters.
Import Qai QN QT QJ QaM Qc7.
Import QU QaS ProtectedGlobal.
Import QG QQ Qak Qaj QY Qgy QaX Qad Qac Qah QaT Qan Qhf QbY Qab Qau Qfw Qa8 Qa9 Qao Qa3 Qoa Qa6 QLu Qp6 QIL QCI Q0h QDd Q3X Qbe Q0w QER Qaji Qajn QbE Qajr Qgo QEa Q8R Qajv.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaje QbH6 QbH8 QaS Qh1 Qtj QbH5.
Theorem YfdB {scope:prog 64} input ctxt s0 k sys dispatch anchor origin s t lower name rest orig ev rec root bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope dispatch ->mapped origin ->YdUF scope dispatch anchor origin ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let P:=fun u=>Ygh u ev rec root bs pl rows n bo arr tx log builder msg fence first in let Ready:=fun u=>Yd7 u bs pl rows n bo arr tx log builder msg fence first in ordered_message_handles s bs msg ->reached anchor origin(price_and_warm name rest)s ->P s ->Ready s ->Ya s name orig ->w2n Yy<=w2n orig ->w2n orig+20<=dimword 64 ->evaluate(price_and_warm name rest,s)=(None,t) ->exists u last key,reached anchor origin rest u/\P u/\(Yae s ev ->Yae u ev) /\Ready u/\ordered_message_handles u bs msg/\Ya u(strlit "code_address")key/\Yem u bs tx key/\evaluate(rest,u)=(None,last) /\Yj t=Yj last.
Proof.
intros D start main Sys Active M Origins U Saved Time Floor Order Fr Root Geo P Ready Handles At Live Ix Original High Fit Run.
assert(Mstart:mapped start).
{ split.
- exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D).
- exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D). }
pose proof(path_mapped _ _ _ _ M At)as Ms.
unfold price_and_warm in At,Run.
destruct(YBz _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&val&z&last&Args&L&CallAt&Call&Shape&BodyAt&Body& ->).
set(en:=set_locals ls(dec_clock s))in*.
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjt,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fd L)as ->.
assert(RealPrice:reached scope dispatch Yjt en).
{ apply(Origins _ _(strlit "calculate_delegation_cost") [Var Local name]Yjt ls rt At(conj eq_refl eq_refl));exists vs;split;[exact Args|split;[exact L|exact(YH1 _ _ _ _ _ _ _ Run)]]. }
assert(Same:forall x y:state 64 _,Yj y=Yj x ->P x ->P y).
{ intros x y E;apply(Yo0 x y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
assert(Aen:Ya en(strlit "addr")orig).
{ cbn[extra.OPT_MMAP eval]in Args;rewrite Original in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 Ms),Fd in L;destruct(_&&_)%bool in L;[injection L as<- <-|discriminate L];reflexivity. }
assert(PriceEntry:forall pc l sh v z,QJ.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]pc l sh ->evaluate(pc,set_locals l(dec_clock en))=(Some(panSem.Return v),z) ->P z/\(Yae s ev ->Yae z ev) /\ordered_message_handles z bs msg/\YaK(w2n msg+176)(globals z)).
{ intros pc l sh v y Entry E;pose proof Entry as(ws&Arg&Look&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms:code en=Yi)Fc Look)as ->.
assert(R:reached anchor origin(Yh guestFn_ext_code_of)(set_locals l(dec_clock en)))by(eapply reached_child;[exact CallAt|eapply bound_run;exact Entry]).
cbn[extra.OPT_MMAP eval]in Arg;rewrite Aen in Arg;injection Arg as<-.
unfold lookup_code in Look;rewrite(proj1 Ms:code en=Yi),Fc in Look;destruct(_&&_)%bool in Look;[injection Look as Loc _|discriminate Look].
assert(Arg0:Ya(set_locals l(dec_clock en))(strlit "addr")orig)by(subst l;reflexivity).
destruct(Yfd6 input ctxt s0 k sys dispatch(set_locals l(dec_clock en))y orig v ev rec root lower bs pl rows n bo arr tx log builder msg fence first D Sys Active ltac:(eapply reached_child;[exact RealPrice|eapply bound_run;exact Entry])U Saved Time Floor(Yi1 s(set_locals l(dec_clock en))_ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)Order Arg0(or_introl(conj High Fit))Fr Root ltac:(destruct Geo as[->|G];lia) (Same s(set_locals l(dec_clock en))eq_refl Live)Handles E)as(Py&Hy&By).
split;[exact Py|split;[exact By|split;[exact Hy|]]].
destruct Py as(_&_&_&_&a&b& (h&old&fresh&warm&H&Al&Lim&Bs&Tx&Fence&Msg&First&_) &_);exists h;split;[exact H|lia]. }
assert(Inner:forall pc l sh v z,QJ.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]pc l sh ->evaluate(pc,set_locals l(dec_clock en))=(Some(panSem.Return v),z) ->P z)by(intros;apply(proj1(PriceEntry _ _ _ _ _ H H0))).
assert(Hz:ordered_message_handles z bs msg)by(apply(Yfd7 en z bs msg val Ms Call);intros pc l sh v y Entry E;exact(proj2(proj2(PriceEntry pc l sh v y Entry E)))).
pose proof(YdFC en z ev rec root bs pl rows n bo arr tx log builder msg fence first val Ms Fr Root(Same s en eq_refl Live)Call Inner)as Pz.
pose proof(YdFJ en z ev rec root bs pl rows n bo arr tx log builder msg fence first val Ms Fr Root(Same s en eq_refl Live)Call Inner)as Placed.
destruct(Ydcw input ctxt s0 k sys en z lower orig val bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Active RealPrice)U Saved Time Floor(Yi1 s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)Order Aen High Fit Call)as(Iz&Pr).
lazymatch type of Body with evaluate(_,?st)=_=>set(mid:=st)in*end.
assert(Dl:FLOOKUP(locals mid)(strlit "dl")=Some val)by(unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold after_price in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body.
destruct(eval mid(RField 1(Var Local(strlit "dl"))))as[YbpA|]eqn:Addr in Body;[|discriminate Body].
destruct(bool_decide _)eqn:Sh in Body;[apply bool_decide_spec in Sh|discriminate Body].
lazymatch type of Body with context[evaluate(_,?st)]=>set(g:=st)in*end.
destruct(evaluate(Seq YVj rest,g))as[r out]eqn:Tail in Body;injection Body as E1 E2;subst r last.
assert(G:reached anchor origin(Seq YVj rest)g)by(eapply reached_child;[exact BodyAt|apply dec_run;assumption]).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail;destruct(evaluate(YVj,g))as[[res|]u]eqn:Gate in Tail;[discriminate Tail|].
assert(Project:forall key fee,val=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key).
{ intros key fee R;cbn[eval]in Addr;rewrite Dl,R in Addr;injection Addr as<-;apply YaT. }
destruct(Ydd2 g u ev rec root bs pl rows n bo arr tx log builder msg fence first val(path_mapped _ _ _ _ M G)Fr Root Geo(Same z g eq_refl Pz) (Yi1 z g _ _ _ _ _ _ _ _ _ _ _ _ Iz eq_refl eq_refl eq_refl) (Ydcr z g _ _ _ Pr eq_refl eq_refl eq_refl) (YXg z g ev val eq_refl Placed)Dl Project Gate)as(Iu& (flag&key&fee&Form&Ku) &Loc).
assert(Kg:Ya g(strlit "code_address")key).
{ cbn[eval]in Addr;rewrite Dl,Form in Addr;injection Addr as<-;apply YaT. }
exists u,out,key;split;[eapply reached_child;[exact G|apply seq_right_run;exact Gate]|split].
- exact(YdFM g u ev rec root bs pl rows n bo arr tx log builder msg fence first val(path_mapped _ _ _ _ M G)Fr Root Geo(Same z g eq_refl Pz) (YXg z g ev val eq_refl Placed)Dl Project Gate).
- split.
+intros Buf;apply(YdcV g u ev rec root bs pl rows n bo arr tx log builder msg fence first val(path_mapped _ _ _ _ M G)Fr Root Geo(Same z g eq_refl Pz) (YXg z g ev val eq_refl Placed)Dl Project Gate).
apply(Ydcp en z ev val Ms Fr Call);intros pc l sh v y Entry E;destruct(PriceEntry pc l sh v y Entry E)as(Py&By&_);destruct(proj1 Py)as(h&fp&sp& (Hp&_) &_&Hi&_);split;[exact(By Buf)|exists h;exact(conj Hp Hi)].
+split;[exact Iu|split;[|split;[unfold Ya;now rewrite Loc|exact(conj Ku(conj Tail eq_refl))]]].
exact(YfdA g u ev rec root bs pl rows n bo arr tx log builder msg fence first val(path_mapped _ _ _ _ M G)Fr Root Geo(Same z g eq_refl Pz)Hz(YXg z g ev val eq_refl Placed)Dl Project Gate).
Qed.
End QbH9.
Module QbHA.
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
Import lemmas.
Import alignment.
Import asm.
Import SourceSemantics Parameters.
Import Qai QN QT QJ QaM Qc7.
Import QU ProtectedGlobal.
Import QG QQ QY Qgy QaX Qad Qac Qah QaT Qan Qhf QbY Qab Qau Qfw Qa8 Qa9 Qao Qa3 Qoa Qa6 QLu Qp6 QIL QCI Q0h QER QbE Qgo QEa Qajv.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q8r Qaje Qh1 Qtj QbH5 QbH9.
Theorem YfdC {scope:prog 64} input ctxt s0 k sys dispatch anchor origin s t lower name rest orig ev rec root bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope dispatch ->mapped origin ->YdUF scope dispatch anchor origin ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let P:=fun u=>Ygh u ev rec root bs pl rows n bo arr tx log builder msg fence first in let Ready:=fun u=>Yd7 u bs pl rows n bo arr tx log builder msg fence first in ordered_message_handles s bs msg ->reached anchor origin(price_and_warm name(Ydd3 rest))s ->P s ->Ready s ->Ya s name orig ->w2n Yy<=w2n orig ->w2n orig+20<=dimword 64 ->evaluate(price_and_warm name(Ydd3 rest),s)=(None,t) ->exists u last,reached anchor origin rest u/\P u/\(Yae s ev ->Yae u ev) /\Ready u/\ordered_message_handles u bs msg/\evaluate(rest,u)=(None,last) /\Yj t=Yj last.
Proof.
intros D start main Sys Active M Origins U Saved Time Floor Order Fr Root Geo P Ready Handles Site Live Ix Original High Fit Run.
destruct(YfdB input ctxt s0 k sys dispatch anchor origin s t lower name(Ydd3 rest)orig ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Active M Origins U Saved Time Floor Order Fr Root Geo Handles Site Live Ix Original High Fit Run)as(u&last&key&Bind&Pu&Bu&Iu&Hu&Key&Mode&Body&Exit).
unfold Ydd3 in Bind,Body.
destruct(YBz _ _ _ _ _ _ _ _ _ Bind Body)as(vs&b&ls&rt&val&z&fin&Args&L&At&Call&Shape&RestAt&Tail&E).
assert(Mstart:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ M Bind)as Mu.
assert(Real:reached scope dispatch b(set_locals ls(dec_clock u))).
{ apply(Origins _ _(strlit "ext_code_of")[Var Local(strlit "code_address")]b ls rt Bind(conj eq_refl eq_refl));exists vs;split;[exact Args|split;[exact L|exact(YH1 _ _ _ _ _ _ _ Body)]]. }
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Yfd6 input ctxt s0 k sys dispatch en z key val ev rec root lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Real U Saved Time Floor(Yi1 u en _ _ _ _ _ _ _ _ _ _ _ _ Iu eq_refl eq_refl eq_refl)Order eq_refl(YB4 u en _ _ _ Mode eq_refl eq_refl eq_refl)Fr Root ltac:(destruct Geo as[->|G];lia) (Yo0 u en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Pu)Hu Call)as(Pz&Hz&Bz).
pose proof(Ydbv input ctxt s0 k sys en z lower key val bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Active Real)U Saved Time Floor(Yi1 u en _ _ _ _ _ _ _ _ _ _ _ _ Iu eq_refl eq_refl eq_refl)Order eq_refl(YB4 u en _ _ _ Mode eq_refl eq_refl eq_refl)Call)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in*end.
exists v,fin;split;[exact RestAt|split;[exact(Yo0 z v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Pz)|split;[intros Buf;exact(Bz(Bu Buf))|split;[exact(Yi1 z v _ _ _ _ _ _ _ _ _ _ _ _ Iz eq_refl eq_refl eq_refl)|split;[exact Hz|split;[exact Tail|rewrite Exit,E;reflexivity]]]]]].
Qed.
End QbHA.
Module QbHB.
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
Import QT QN.
Open Scope N_scope.
Import QQ Qao Qa3 Qoa Qa6 QJ QaM Qaj.
Import alignment.
Import Qar QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qau Qa8.
Import Qab Qaj QLu QaM Qp6 Qadj Qb9 QIL QCI Q0h Qjh Qa6 QpZ Qbr QY8 Qbs.
Definition expansion_names:=YdB(map strlit["frame_mem_alloc";"memzero"]).
Lemma expansion_arenas {F}(s t:state 64 F)ret:mapped s ->YZ s ->evaluate(Yh guestFn_extend_memory,s)=(Some(panSem.Return ret),t) ->YZ t.
Proof.
intros M A E;refine(Yv0 expansion_names _(Yh guestFn_extend_memory)eq_refl s t _ M A E Logic.I).
intros f Allow vs b ls sh L x y val Mx Ax Run;change(bool_decide(strlit "frame_mem_alloc"=f)||(bool_decide(strlit "memzero"=f)||false)=true)in Allow.
repeat rewrite orb_true_iff in Allow;destruct Allow as[X|[X|X]];[apply bool_decide_spec in X|apply bool_decide_spec in X|discriminate X];subst f.
- assert(Fn:FLOOKUP Yi(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yh guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]. exact(Yazl(set_locals ls x)y val(proj1 Mx)Ax Run).
- assert(Fn:FLOOKUP Yi(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
destruct Ax as(h&fp&sp&Ptr&Ord);exists h,fp,sp;split;[unfold YaI;rewrite(YbSW(set_locals ls x)y _(proj1 Mx)Run);exact Ptr|exact Ord].
Qed.
Definition expansion_global_keys:=map strlit["heap_ptr";"bs";"ts";"scratch_ptr";"ev";"cur_cont";"evm_empty"].
Definition expansion_memory {F}(s t:state 64 F)ev:= (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) /\ (forall a,w2n ev<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->memory t a=memory s a).
Import Qae5 Qadj QjZ Qyl QeY.
Definition YfdD {F}(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:=Ygh s ev rec root bs pl rows n bo arr tx log builder msg fence first/\Ye0 s bs pl rows n bo arr tx log builder msg fence first.
Lemma YfdE {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->YfdD s ev rec root bs pl rows n bo arr tx log builder msg fence first ->YfdD t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof. intros E D B(P&Ix);exact(conj(Yo0 s t ev rec root bs pl rows n bo arr tx log builder msg fence first E D B P)(lookup_handles_data s t bs pl rows n bo arr tx log builder msg fence first Ix E D B)). Qed.
Theorem YfdF {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->YZ t -> (forall k,List.In k expansion_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->expansion_memory s t ev ->YfdD s ev rec root bs pl rows n bo arr tx log builder msg fence first ->YfdD t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr Root Geo Arenas Keys D B Mem(Live&Ix);split;[exact(YdFY s t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Geo Arenas Keys D B Mem Live)|].
apply(YUp s t bs pl rows n bo arr tx log builder msg fence first Ix);try assumption;[intros k In;apply Keys;cbn in In|-*;tauto|exact(proj1 Mem)].
Qed.
Theorem YfdG {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall addr,(forall i,List.In i[32;64;72;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr) ->YfdD s ev rec root bs pl rows n bo arr tx log builder msg fence first ->YfdD t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr Root Geo Gl D B Mem(Live&Ix);split;[exact(YdE9 s t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Geo Gl D B Mem Live)|].
apply(YUp s t bs pl rows n bo arr tx log builder msg fence first Ix);try assumption;[intros;now rewrite Gl|].
intros addr H;apply Mem;intros i In;apply Yq3;try exact Fr;cbn in In;intuition lia.
Qed.
End QbHB.
Module QbHC.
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
Import QT.
Open Scope N_scope.
Import QQ Qao Qa3 Qoa QaN QaI Qa6 QJ QaM.
Import alignment.
Import Qaf QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qau Qa8.
Import Qab QLu Qjy QaM QIL Qbc.
Import Qjh QCI Q0h QLg Q8h QIc QaN QaI Qb9 Qa6 QaG QbE.
Definition buffer_setup_leaf(p:prog 64):=(match p with panLang.Store a e=>Ywn[64;72;184]a e|_=>false end)||arithmetic_read_only(arithmetic_reader 5)p.
Definition buffer_warm_leaf op(p:prog 64):bool:=buffer_setup_leaf p||match p with|panLang.Call _ f _=>bool_decide(f=strlit "warm_address") &&bool_decide(p=YdFO(Yhu op)) |DecCall _ _ f _ _=>bool_decide(f=strlit "calculate_delegation_cost") &&bool_decide(p=price_and_warm(Yhu op)(YdFQ op)) |_=>false end.
Lemma buffer_warm_leaf_cases op p:buffer_warm_leaf op p=true ->buffer_setup_leaf p=true \/p=YdFO(Yhu op) \/p=price_and_warm(Yhu op)(YdFQ op).
Proof.
unfold buffer_warm_leaf;rewrite orb_true_iff;intros[L|C];[left;exact L|right];destruct p;try discriminate C;apply andb_true_iff in C as[_ Eq];apply bool_decide_spec in Eq;auto.
Qed.
Example buffer_warm_sites op:op=244 \/op=250 ->fallthrough_check(buffer_warm_leaf op)YdF1(Yot op)=true/\ keeps_operand_on_descent(Yhu op)(buffer_warm_leaf op)(Yot op)=true/\ fallthrough_check buffer_setup_leaf YdF1(YdFQ op)=true.
Proof. intros[->| ->];vm_compute;repeat match goal with|-context[excluded_middle_informative ?P]=>let yes:=fresh in let No:=fresh in destruct(excluded_middle_informative P)as[yes|No];[|exfalso;apply No;reflexivity]end;auto. Qed.
Import Qajw QbHB QjZ Qyl.
Lemma YfdH {F}op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first q:mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->buffer_setup_leaf q=true ->YdE6(Yot op)s(fun u=>YfdD u ev rec root bs pl rows n bo arr tx log builder msg fence first/\Yae u ev)q.
Proof.
intros M Fr Root Order Q x y R((P&Ix) &Buf)Run.
destruct(Ydd6 op s ev rec root bs pl rows n bo arr tx log builder msg fence first q M Fr Root Order Q x y R(conj P Buf)Run)as(Py&By).
split;[split;[exact Py|]|exact By].
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Ex:YF x ev)by exact(proj1(proj1(proj2(proj2 P)))).
apply orb_true_iff in Q as[Store|Read].
- destruct q;try discriminate Store;pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of Run with evaluate(panLang.Store ?a ?e,_) =_=>destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try discriminate E end.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(YBC _ _ _ x ev dst v Store Ex A V)as(i&scalar&J& -> & ->).
apply(YUp x y bs pl rows n bo arr tx log builder msg fence first Ix);try assumption.
+intros;now rewrite(proj2(Ybm _ _ _ _ Run)).
+intros addr Small;apply(proj2(proj2(YbQ _ _ _ _ _ _ A V Run)));apply Yq3;try exact Fr;cbn in J;intuition lia.
- apply(lookup_handles_data x y bs pl rows n bo arr tx log builder msg fence first Ix);[exact(YdD _(Yb3 5)q Read x y None(YJ _ _(proj1 M)_ _ R)Run)|exact Dom|exact Byte].
Qed.
End QbHC.
Module QbHD.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QpZ QQ QaN QaI Qam Qao Qar QaD.
Import string.
Import mlstring.
Open Scope N_scope.
Import QU Qae6 QbHB.
Lemma YfdI {F}(s t:state 64 F)dst len base size ev rec root bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->eval s dst=Some(ValWord base) ->eval s len=Some(ValWord(n2w size)) ->scratchStart<=w2n base ->w2n base+size<=w2n ev ->evaluate(YGF dst len,s)=(None,t) ->let P:=fun u=>YfdD u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->locals t=locals s/\ P t.
Proof.
intros M Fr Root Order D N Low High Run P Live.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(YQv s t dst len base size(proj1 M)D N ltac:(change(size+32<18446744073709551616);lia)ltac:(pose proof(w2n_lt ev);lia)Run)as(L&G&W).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
split;[exact L|]. apply(YfdF s t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Order);try assumption.
- destruct(proj1(proj1 Live))as(h&fp&top&Ptr&Ord);exists h,fp,top;split;[unfold YaI in*;now rewrite G|exact Ord].
- intros k _;now rewrite G.
- split;[intros a A;apply W;left;lia|intros a A _ _;apply W;right;lia].
Qed.
Lemma YfdJ {F}(s t:state 64 F)e w ev rec root bs pl rows n bo arr tx log builder msg fence first:YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->eval s e=Some(ValWord w) ->evaluate(panLang.Store(YfH(strlit "ev")32)e,s)=(None,t) ->let P:=fun u=>YfdD u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->P t.
Proof.
intros Fr Root Order V Run P Live.
pose proof(YdJ s _ ev 32(proj1(proj1(proj2(proj2(proj1 Live))))))as Addr.
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
apply(YfdG s t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Order(proj2(Ybm _ _ _ _ Run))Dom End);[|exact Live].
intros a H;apply(proj2(proj2(YbQ _ _ _ _ _ _ Addr V Run)));apply H;cbn;auto.
Qed.
Lemma YfdK {F}(s t:state 64 F)dst len base size newlen rv ev rec root bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->eval s dst=Some(ValWord base) ->eval s len=Some(ValWord(n2w size)) ->scratchStart<=w2n base ->w2n base+size<=w2n ev ->Ya s(strlit "nlen")newlen ->evaluate(YdFb dst len,s)=(Some(panSem.Return rv),t) ->let P:=fun u=>YfdD u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->P t.
Proof.
intros M Fr Root Order D N Low High New Run P Live.
destruct(YaE(YGF dst len)_ _ _ _ eq_refl Run)as(u&Clear&Rest).
destruct(YaE(panLang.Store(YfH(strlit "ev")32) (Var Local(strlit "nlen")))_ _ _ _ eq_refl Rest)as(v&Store&End).
destruct(YfdI s u dst len base size ev rec root bs pl rows n bo arr tx log builder msg fence first M Fr Root Order D N Low High Clear Live)as(Loc&Pu).
assert(V:eval u(Var Local(strlit "nlen"))=Some(ValWord newlen))by(change(Ya u(strlit "nlen")newlen);unfold Ya in*;now rewrite Loc).
pose proof(YfdJ u v _ newlen ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Order V Store Pu)as Pv.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;first[exact Pv|exact(YfdE v(empty_locals v)ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Pv)].
Qed.
End QbHD.
Module QbHE.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QQ Qao.
Import string.
Import mlstring.
Open Scope N_scope.
Import Ast.
Import asm.
Import Qae6 QU QT Qa1 Qbe QZ Qbm Qc2 QiF Qmc QaB9 QiH.
Local Opaque evaluate.
Definition expand_quantity:=Var Local(strlit "expand_by"):exp 64.
Definition expansion_cond:=Cmp Lower(Var Local(strlit "cap"))(Var Local(strlit "nlen")):exp 64.
Definition clear_address:=Op Add[YgZ 24;Var Local(strlit "len")]:exp 64.
Definition growth_arm:=match Ydc with Seq _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(If _ p _)_))))=>p|_=>panLang.Skip end.
Definition capacity_body:=Seq(If expansion_cond growth_arm panLang.Skip)(YdFb clear_address expand_quantity).
Definition expansion_decls:=Dec(strlit "len")One(YgZ 32)(Dec(strlit "cap")One(YgZ 40) (Dec(strlit "nlen")One(Op Add[Var Local(strlit "len");expand_quantity])capacity_body)).
Example expansion_split:Ydc=Seq(If(Cmp Equal expand_quantity(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip)expansion_decls.
Proof. reflexivity. Qed.
Import Q4X QbHB QbHD.
Theorem YfdL {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first(base len cap size:N)rv:mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->Yl s ev 24=Word(n2w base) ->Yl s ev 32=Word(n2w len) ->Yl s ev 40=Word(n2w cap) ->Ya s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->scratchStart<=base ->len+size<=cap ->base+cap<=w2n ev ->evaluate(Ydc,s)=(Some(panSem.Return rv),t) ->let P:=fun u=>YfdD u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->P t.
Proof.
intros M Fr Root Order Base Len Cap Size NZ Floor Enough Limit Run P Live.
pose proof(proj1(proj1(proj2(proj2(proj1 Live)))))as Ev.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64)then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,YbZI in Run by(rewrite YW5 by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1&u1&R1&B1& ->).
rewrite(Ye4 s ev 32 _ Ev(Ycn s ev 32 M Fr ltac:(lia)eq_refl)Len)in R1;injection R1 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2&u2&R2&B2& ->).
change(eval s(YgZ 40)=Some v2)in R2.
rewrite(Ye4 s ev 40 _ Ev(Ycn s ev 40 M Fr ltac:(lia)eq_refl)Cap)in R2;injection R2 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3&u3&R3&B3& ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:Ya cstate(strlit "len")(n2w len))by(apply Yat;[discriminate|apply YaT]).
assert(CS:Ya cstate(strlit "expand_by")(n2w size))by(apply Yat;[discriminate|apply Yat;[discriminate|exact Size]]).
change(eval cstate(Y7c "len" "expand_by")=Some v3)in R3.
rewrite(Y29 _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as<-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:Ya entry(strlit "len")(n2w len))by(apply Yat;[discriminate|apply Yat;[discriminate|apply YaT]]).
assert(C:Ya entry(strlit "cap")(n2w cap))by(apply Yat;[discriminate|apply YaT]).
assert(New:Ya entry(strlit "nlen")(n2w(len+size)))by apply YaT.
assert(Sz:Ya entry(strlit "expand_by")(n2w size))by(repeat(apply Yat;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 0))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if((n2w cap:word 64) <+n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));rewrite(@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_<? _)eqn:H;[apply N.ltb_lt in H;lia|reflexivity]. }
unfold capacity_body in B3;rewrite YbZI in B3 by(rewrite YW5 by exact Test;rewrite evaluate_eqn;reflexivity).
assert(A:eval entry clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(Ye4 entry ev 24 _ Ev(Ycn s ev 24 M Fr ltac:(lia)eq_refl)Base)as Slot.
remember(YgZ 24)as expr in Slot|-;unfold clear_address;fold expr||idtac;rewrite<-Heqexpr;cbn[eval extra.OPT_MMAP];rewrite Slot,L.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
assert(Pe:P entry)by exact(YfdE s entry ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live).
pose proof(YfdK entry u3 clear_address expand_quantity(n2w(base+len))size(n2w(len+size))rv ev rec root bs pl rows n bo arr tx log builder msg fence first M Fr Root Order A Sz ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)New B3 Pe)as Pu.
unfold P;apply(YfdE u3);[reflexivity|reflexivity|reflexivity|exact Pu].
Qed.
End QbHE.
Module QbHF.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qae5 QpZ QQ QaN QaI Qam Qao Qar.
Import string.
Import mlstring.
Open Scope N_scope.
Import Ast.
Import asm.
Import QU QT QZ Qbm Qc2 QiF.
Local Opaque evaluate.
Import Qak3 QaZ QpZ Qjh Qaa.
Definition capacity_delta:=Op Sub[Var Local(strlit "ncap");Var Local(strlit "cap")]:exp 64.
Definition slack_start:=Op Add[YgZ 24;Var Local(strlit "cap")]:exp 64.
Definition install_capacity:=panLang.Store(YfH(strlit "ev")40)(Var Local(strlit "ncap")).
Definition reserve_and_clear:=Seq(YddH capacity_delta)(Seq(YGF slack_start capacity_delta)install_capacity).
Lemma eval_capacity_delta {F}(s:state 64 F)cap nc:Ya s(strlit "cap")cap ->Ya s(strlit "ncap")nc ->eval s capacity_delta=Some(ValWord(nc-cap)%w).
Proof. intros C N;cbn[capacity_delta eval extra.OPT_MMAP];rewrite N,C;reflexivity. Qed.
Import Qak5 QbHB.
Lemma YfdM {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first(fp sp base cap nc:word 64):mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->w2n cap<=w2n nc ->Yl s ev 24=Word base ->Ya s(strlit "cap")cap ->Ya s(strlit "ncap")nc ->evaluate(reserve_and_clear,s)=(None,t) ->let P:=fun u=>YfdD u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->P t/\locals t=locals s/\Yl t ev 24=Word base/\w2n base+w2n nc<=w2n ev.
Proof.
intros M Fr Root Order Fp Sp Ord Below Floor Covered Grow Base Cap New Run P Live.
destruct(Ya2 _ _ _ _ Run)as(u&Alloc&Rest);destruct(Ya2 _ _ _ _ Rest)as(v&Clear&Store).
destruct(YddI s u _ fp sp(nc-cap)%w(proj1 M)(proj1(proj1 Live))Fp Sp Ord(eval_capacity_delta s cap nc Cap New)Alloc)as(Room&Au&Lu&Mu&ptr&Gu).
pose proof(w2n_lt ev)as Fit;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite word_sub_w2n in Room by(apply WORD_LS;exact Grow).
assert(Keys:forall k,List.In k expansion_global_keys ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k I;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst k;cbn in I;intuition discriminate|reflexivity]. }
assert(Ev:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;auto 9);exact(proj1(proj1(proj2(proj2(proj1 Live)))))).
assert(Cu:Ya u(strlit "cap")cap)by(unfold Ya;now rewrite Lu).
assert(Nu:Ya u(strlit "ncap")nc)by(unfold Ya;now rewrite Lu).
pose proof(YI _ _ _ _ Alloc M)as Mapped.
assert(D:eval u slack_start=Some(ValWord(base+cap)%w)).
{ assert(Slot:eval u(YgZ 24)=Some(ValWord base)).
{ apply(Ye4 u ev);[exact Ev|apply(Ycn u ev 24 Mapped Fr ltac:(lia)eq_refl)|unfold Yl;rewrite Mu;exact Base]. }
unfold slack_start;remember(YgZ 24)as expr in Slot|- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Cu.
change(Some(ValWord(base+(cap+n2w 0))%w)=Some(ValWord(base+cap)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
set(amount:=w2n(nc-cap)%w).
assert(Count:eval u capacity_delta=Some(ValWord(n2w amount)))by(unfold amount;rewrite n2w_w2n;exact(eval_capacity_delta u cap nc Cu Nu)).
assert(Bytes:amount=w2n nc-w2n cap)by(unfold amount;rewrite word_sub_w2n by(apply WORD_LS;exact Grow);reflexivity).
assert(Start:w2n(base+cap)%w=w2n base+w2n cap)by(unfold word_add;rewrite w2n_n2w,N.mod_small by lia;reflexivity).
destruct(YQv u v slack_start capacity_delta(base+cap)%w amount(proj1 Mapped)D Count ltac:(change(amount+32<18446744073709551616);lia)ltac:(lia)Clear)as(Lv&Gv&W).
pose proof(proj1(Ybm _ _ _ _ Store))as Lt;pose proof(proj2(Ybm _ _ _ _ Store))as Gt.
assert(Addr:eval v(YfH(strlit "ev")40)=Some(ValWord(ev+n2w 40)%w))by(apply YdJ;now rewrite Gv).
assert(Nv:eval v(Var Local(strlit "ncap"))=Some(ValWord nc))by(change(Ya v(strlit "ncap")nc);unfold Ya;now rewrite Lv).
pose proof(proj2(proj2(YbQ _ _ _ _ _ _ Addr Nv Store)))as Wt.
assert(At:YZ t).
{ destruct Au as(h&f&top&Ptr&Good);exists h,f,top;split;[unfold YaI;rewrite Gt,Gv;exact Ptr|exact Good]. }
assert(High:forall a,w2n ev<=w2n a ->a<>(ev+n2w 40)%w ->memory t a=memory s a).
{ intros a H Diff;rewrite Wt by exact Diff;rewrite W by(right;lia);now rewrite Mu. }
split;[|split;[congruence|split;[|lia]]].
- pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
apply(YfdF s t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Order At);try assumption.
+intros k I;rewrite Gt,Gv;apply Keys;exact I.
+split;[intros a H;rewrite Wt by(apply Yq3;try exact Fr;lia);rewrite W by(left;lia);now rewrite Mu|intros a H _ Dif;exact(High a H Dif)].
- unfold Yl;rewrite High;[exact Base|rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia|intro E;apply(proj1(Qa6.YdC ev 24 40 eq_refl eq_refl))in E;discriminate E].
Qed.
End QbHF.
Module QbHG.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QQ Qao Qaj.
Import string.
Import mlstring.
Open Scope N_scope.
Import Ast.
Import asm.
Import QU QT Qbe QZ QiH.
Local Opaque evaluate.
Import Q4X QaZ Qak5 QaB.
Definition cap_name:=strlit "ncap".
Definition growth_choice:=match growth_arm with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end.
Definition initial_capacity:=match growth_arm with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Definition proposed_capacity(c len:word 64):=if w2n c<? w2n len then(len+n2w 1024)%w else c.
Definition choice_state {F}(s:state 64 F)(c len:word 64):=if w2n c<? w2n len then set_var cap_name(ValWord(len+n2w 1024)%w)s else s.
Lemma doubled_capacity {F}(s:state 64 F)cap:Ya s(strlit "cap")cap ->eval s initial_capacity=Some(ValWord(cap*n2w 2)%w).
Proof. intro C;cbn[initial_capacity growth_arm Ydc Yh guestFn_extend_memory body eval extra.OPT_MMAP];rewrite C;reflexivity. Qed.
Lemma capacity_choice_run {F}(s t:state 64 F)c len:Ya s cap_name c ->Ya s(strlit "nlen")len ->evaluate(growth_choice,s)=(None,t) ->t=choice_state s c len.
Proof.
intros C L E.
change(evaluate(If(Cmp Lower(Var Local cap_name)(Var Local(strlit "nlen"))) (Assign Local cap_name(Op Add[Var Local(strlit "nlen");panLang.Const(n2w 1024)]))panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite C,L in E.
cbn[ValWord]in E;change(word_cmp Lower c len)with(c<+len)%w in E;rewrite word_lo_w2n in E;unfold choice_state.
destruct(w2n c<? w2n len);cbn[ValWord]in E.
- change(bool_decide(n2w 1=n2w 0:>word 64))with false in E;cbn iota in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E;rewrite L in E;cbn in E;destruct(is_valid_value _ _ _ _)in E;[|discriminate E].
change(n2w 1024+n2w 0:word 64)%w with(n2w 1024:word 64)in E;injection E as<-;reflexivity.
- change(bool_decide(n2w 0=n2w 0:>word 64))with true in E;cbn iota in E;rewrite evaluate_eqn in E;injection E as<-;reflexivity.
Qed.
Lemma proposed_room c len:w2n len+1024<dimword 64 ->w2n len<=w2n(proposed_capacity c len).
Proof.
intros Fit;unfold proposed_capacity;destruct(w2n c<? w2n len)eqn:Small;[|apply N.ltb_ge in Small;exact Small].
unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1024:word 64))with 1024;rewrite N.mod_small by lia;lia.
Qed.
Import Qak8 QbHB QbHF.
Theorem YfdN {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first(fp sp base cap newlen:word 64):mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->w2n cap<=w2n newlen ->w2n newlen+1024<dimword 64 ->Yl s ev 24=Word base ->Ya s(strlit "cap")cap ->Ya s(strlit "nlen")newlen ->evaluate(growth_arm,s)=(None,t) ->let P:=fun u=>YfdD u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->P t/\Yl t ev 24=Word base/\w2n base+w2n newlen<=w2n ev/\ (forall k w,k<>cap_name ->Ya s k w ->Ya t k w).
Proof.
intros M Fr Root Order Fp Sp Ord Below Floor Covered Increase Safe Base Cap New Run P Live.
change(evaluate(Dec cap_name One initial_capacity(Seq growth_choice reserve_and_clear),s)=(None,t))in Run.
destruct(YdW _ _ _ _ _ _ Run)as(v&u&Calc&Body& ->).
rewrite(doubled_capacity s cap Cap)in Calc;injection Calc as<-.
set(d:=(cap*n2w 2)%w);set(en:=set_var cap_name(ValWord d)s).
change(evaluate(Seq growth_choice reserve_and_clear,en)=(None,u))in Body.
destruct(Ya2 _ _ _ _ Body)as(mid&Choose&Rest).
assert(L:Ya en(strlit "nlen")newlen)by(apply Yat;[discriminate|exact New]).
pose proof(capacity_choice_run en mid d newlen(YaT _ _ _)L Choose)as Eq;subst mid.
set(after:=choice_state en d newlen)in*;set(nc:=proposed_capacity d newlen).
assert(Cover:w2n newlen<=w2n nc)by apply(proposed_room _ _ Safe).
assert(Keep:forall k w,k<>cap_name ->Ya s k w ->Ya after k w).
{ intros k w Dif H;unfold after,choice_state;destruct(_<? _);repeat(apply Yat;[congruence|]);exact H. }
assert(Nc:Ya after cap_name nc)by(unfold after,choice_state,nc,proposed_capacity;destruct(_<? _);apply YaT).
assert(Ca:Ya after(strlit "cap")cap)by(apply Keep;[discriminate|exact Cap]).
assert(Same:Yx after=Yx s)by(unfold after,choice_state;destruct(_<? _);reflexivity).
assert(Dom:memaddrs after=memaddrs s)by(unfold after,choice_state;destruct(_<? _);reflexivity).
assert(Endian:be after=be s)by(unfold after,choice_state;destruct(_<? _);reflexivity).
assert(Ma:mapped after)by(unfold after,choice_state;destruct(_<? _);exact M).
pose proof(YfdE s after ev rec root bs pl rows n bo arr tx log builder msg fence first Same Dom Endian Live)as Pa.
assert(Gl:globals after=globals s)by exact(f_equal snd Same).
assert(Ba:Yl after ev 24=Word base)by(unfold Yl;rewrite(f_equal fst Same:memory after=memory s);exact Base).
destruct(YfdM after u ev rec root bs pl rows n bo arr tx log builder msg fence first fp sp base cap nc Ma Fr Root Order ltac:(now rewrite Gl)ltac:(now rewrite Gl)Ord Below Floor Covered ltac:(lia)Ba Ca Nc Rest Pa)as(Pu&Lu&Bu&Room).
split;[unfold P;apply(YfdE u);[reflexivity|reflexivity|reflexivity|exact Pu]|].
split;[exact Bu|split;[lia|]].
intros k w Dif H;apply Ycy;[congruence|unfold Ya;rewrite Lu;apply Keep;assumption].
Qed.
End QbHG.
Module QbHH.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QQ Qao QaD.
Import string.
Import mlstring.
Open Scope N_scope.
Import Ast.
Import asm.
Import QU QT Qa1 Qbe QZ Qbm Qc2 QiF Qmc QaB9 QiH.
Local Opaque evaluate.
Import Q4X QbHB QbHD QbHG.
Theorem YfdO {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first(base len cap size:N)(fp sp:word 64)rv:mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->Yl s ev 24=Word(n2w base) ->Yl s ev 32=Word(n2w len) ->Yl s ev 40=Word(n2w cap) ->Ya s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=base ->base+cap<=w2n fp ->cap<len+size ->len+size+1024<dimword 64 ->evaluate(Ydc,s)=(Some(panSem.Return rv),t) ->let P:=fun u=>YfdD u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->P t.
Proof.
intros M Fr Root Order Base Len Cap Size NZ Fp Sp Ord Below Floor Limit Growing Safe Run P Live.
pose proof(proj1(proj1(proj2(proj2(proj1 Live)))))as Ev.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64)then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,YbZI in Run by(rewrite YW5 by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1&u1&R1&B1& ->).
rewrite(Ye4 s ev 32 _ Ev(Ycn s ev 32 M Fr ltac:(lia)eq_refl)Len)in R1;injection R1 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2&u2&R2&B2& ->).
change(eval s(YgZ 40)=Some v2)in R2.
rewrite(Ye4 s ev 40 _ Ev(Ycn s ev 40 M Fr ltac:(lia)eq_refl)Cap)in R2;injection R2 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3&u3&R3&B3& ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:Ya cstate(strlit "len")(n2w len))by(apply Yat;[discriminate|apply YaT]).
assert(CS:Ya cstate(strlit "expand_by")(n2w size))by(apply Yat;[discriminate|apply Yat;[discriminate|exact Size]]).
change(eval cstate(Y7c "len" "expand_by")=Some v3)in R3.
rewrite(Y29 _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as<-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:Ya entry(strlit "len")(n2w len))by(apply Yat;[discriminate|apply Yat;[discriminate|apply YaT]]).
assert(C:Ya entry(strlit "cap")(n2w cap))by(apply Yat;[discriminate|apply YaT]).
assert(New:Ya entry(strlit "nlen")(n2w(len+size)))by apply YaT.
assert(Sz:Ya entry(strlit "expand_by")(n2w size))by(repeat(apply Yat;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 1))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if((n2w cap:word 64) <+n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 1:word 64)));rewrite(@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_<? _)eqn:H;[reflexivity|apply N.ltb_ge in H;lia]. }
unfold capacity_body in B3.
destruct(YaE(If expansion_cond growth_arm panLang.Skip)_ _ _ _ eq_refl B3)as(mid&Branch&Tail).
rewrite(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite Test in Branch.
change(bool_decide(n2w 1=n2w 0:>word 64))with false in Branch;cbn iota in Branch.
assert(Pe:P entry)by exact(YfdE s entry ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live).
destruct(YfdN entry mid ev rec root bs pl rows n bo arr tx log builder msg fence first fp sp(n2w base)(n2w cap)(n2w(len+size))M Fr Root Order Fp Sp Ord Below ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)Base C New Branch Pe)as(Pm&Bm&Room&Keep).
rewrite !w2n_n2w,!N.mod_small in Room by lia.
assert(Mm:mapped mid)by exact(YI _ _ _ _ Branch(M:mapped entry)).
assert(Lm:Ya mid(strlit "len")(n2w len))by(apply Keep;[discriminate|exact L]).
assert(A:eval mid clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(Ye4 mid ev 24 _(proj1(proj1(proj2(proj2(proj1 Pm))))) (Ycn mid ev 24 Mm Fr ltac:(lia)eq_refl)Bm)as Slot.
unfold clear_address;remember(YgZ 24)as expr in Slot|- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Lm.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
pose proof(YfdK mid u3 clear_address expand_quantity(n2w(base+len))size(n2w(len+size))rv ev rec root bs pl rows n bo arr tx log builder msg fence first Mm Fr Root Order A(Keep(strlit "expand_by")(n2w size)ltac:(discriminate)Sz)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) (Keep(strlit "nlen")(n2w(len+size))ltac:(discriminate)New)Tail Pm)as Pu.
unfold P;apply(YfdE u3);[reflexivity|reflexivity|reflexivity|exact Pu].
Qed.
End QbHH.
Module QbHI.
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
Import QT.
Open Scope N_scope.
Import QU QQ QZ Qao Qa3 Qoa Qa6 QJ QaM.
Import alignment.
Import Qac Qbu Qcl QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qau Qa8.
Import Qab QLu Qjy QaM QIL QCI QiH.
Import QSb QbE QbHB QbHE QbHH.
Lemma YfdP {F} op(u v out:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first val: (op=244 \/op=250) ->mapped u ->YH ev ->w2n rec+104<=w2n ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->reached(Yot op)u Ydc v ->YfdD v ev rec root bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(locals v)(strlit "expand_by")<>Some(ValWord(n2w 0:word 64)) ->evaluate(Ydc,v)=(Some(panSem.Return val),out) ->Yae v ev ->YfdD out ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Op Mu Ev Gap Fr Order R Pv Nonzero Expand(fp&Fp&Floor&Len&Cap).
pose proof(path_mapped _ _ _ _ Mu R)as Mv;destruct(YdG0 op u v Op(proj1 Mu)R)as(amount&Sz&Bound).
destruct(proj1(proj2(proj1 Pv)))as(f&sp&Fp' &Sp&Ord&Below);rewrite Fp in Fp';injection Fp' as<-.
pose proof(proj1(proj2 Ev))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Safe:w2n(Y8(memory v)ev 32)+w2n amount+1024<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
set(base:=Y8(memory v)ev 24)in*;set(len:=Y8(memory v)ev 32)in*;set(cap:=Y8(memory v)ev 40)in*.
assert(B:Yl v ev 24=Word(n2w(w2n base)))by(rewrite n2w_w2n;apply Ybt).
assert(L:Yl v ev 32=Word(n2w(w2n len)))by(rewrite n2w_w2n;apply Ybt).
assert(C:Yl v ev 40=Word(n2w(w2n cap)))by(rewrite n2w_w2n;apply Ybt).
assert(Sz':Ya v(strlit "expand_by")(n2w(w2n amount)))by(now rewrite n2w_w2n).
assert(NZ:n2w(w2n amount)<>(n2w 0:word 64))by(intro E;apply Nonzero;rewrite<-E;exact Sz').
destruct(N.le_gt_cases(w2n len+w2n amount)(w2n cap))as[Within|Grow].
- exact(YfdL v out ev rec root bs pl rows n bo arr tx log builder msg fence first(w2n base)(w2n len)(w2n cap)(w2n amount)val Mv Ev Fr Order B L C Sz' NZ Floor Within ltac:(lia)Expand Pv).
- exact(YfdO v out ev rec root bs pl rows n bo arr tx log builder msg fence first(w2n base)(w2n len)(w2n cap)(w2n amount)fp sp val Mv Ev Fr Order B L C Sz' NZ Fp Sp Ord ltac:(lia)Floor Cap Grow Safe Expand Pv).
Qed.
End QbHI.
Module QbHJ.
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
Import QT QN.
Open Scope N_scope.
Import QQ Qao Qa3 Qoa Qa6 QJ QaM Qaj Qak.
Import alignment.
Import Qac QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qau Qa8.
Import Qab Qaj QLu Qjy QaM QIL Qb9 QHF Qaq QCI QLg QiH.
Import Qoa Q0h Qbc QaG QQ QaMh QdS QbE Qa6 Qae4 Qak1 QakC Qadz Q8r Qajw.
Definition remaining_setup_call f:=YdF1 f&&negb(bool_decide(f=strlit "ext_code_of")).
Example remaining_setup_checks op:op=244 \/op=250 ->fallthrough_check(buffer_warm_leaf op)remaining_setup_call(Yot op)=true/\ fallthrough_check buffer_setup_leaf remaining_setup_call(Ydd4 op)=true.
Proof. intros[->| ->];vm_compute;repeat match goal with|-context[excluded_middle_informative ?P]=>let yes:=fresh in let No:=fresh in destruct(excluded_middle_informative P)as[yes|No];[|exfalso;apply No;reflexivity]end;auto. Qed.
Import QakD QbHB QbHI QzK.
Theorem YfdQ {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first: (op=244 \/op=250) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let P:=fun v=>YfdD v ev rec root bs pl rows n bo arr tx log builder msg fence first in forall q f args,remaining_setup_call f=true ->YN q f args ->YdE7(Yot op)s(fun v=>P v/\Yae v ev)q f args.
Proof.
intros Op M Fr Gap Root Order P q f args Allow Here x p ls rt rv z R(Px&B)Entry Run.
assert(Same:forall x y:state 64 F,Yj y=Yj x ->P x ->P y).
{ intros u v E;exact(YfdE u v ev rec root bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)E) (f_equal(@memaddrs _ _)E) (f_equal(@be _ _)E)). }
apply andb_true_iff in Allow as[Allow NotExt];apply andb_true_iff in Allow as[Allowed Exclude];pose proof(path_mapped _ _ _ _ M R)as Mx;pose proof(YdFN _ _ _ _ _ _ _ _ _ R Here Entry)as Site.
set(en:=set_locals ls(dec_clock x))in*;assert(Pen:P en)by exact(Same x en eq_refl Px).
assert(Be:Yae en ev)by exact(Yee x en ev eq_refl B).
pose proof Entry as(vs&_&L&_);assert(Ev:YF x ev)by exact(proj1(proj1(proj2(proj2(proj1 Px))))).
apply orb_true_iff in Allowed as[Named|Read].
2:{ rewrite(proj1 Mx)in L;pose proof(Yb3 12 f Read vs p ls rt L en z _(proj1 Mx)Run)as Data.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_);split;[exact(YfdE en z ev rec root bs pl rows n bo arr tx log builder msg fence first Data D Byte Pen)|exact(Yee en z ev Data Be)]. }
unfold YdEB in Named;apply Ym0 in Named;destruct Named as[<-|[<-|Names]].
+split;[exact(YddT x z ev rec root bs pl rows n bo arr tx log builder msg fence first _ args p ls rt _ Mx Fr Root Order(or_introl eq_refl)Px Entry Run)|exact(Ydbz x z(strlit "charge_gas")args p ls rt ev _ eq_refl Mx Ev Entry Run B)].
+split;[exact(YddT x z ev rec root bs pl rows n bo arr tx log builder msg fence first _ args p ls rt _ Mx Fr Root Order(or_intror eq_refl)Px Entry Run)|].
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],(Y94,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
exact(Yee x z ev(YddE en z ev rv Mx Fr Ev Run)B).
+destruct Names as[<-|[<-|[<-|[<-|[]]]]];try discriminate Exclude.
*discriminate NotExt.
*assert(Fe:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydc,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fe L)as ->.
destruct(classical_dec(FLOOKUP(locals en)(strlit "expand_by")=Some(ValWord(n2w 0:word 64))))as[Zero|NZ].
-- pose proof(YdEx en z rv Zero Run)as Eq;split;[exact(Same en z Eq Pen)|exact(Yee en z ev(f_equal(@Yx _)Eq)Be)].
-- split;[exact(YfdP op s en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Op M Fr Gap Root Order Site Pen NZ Run Be)|exact(YddS op s en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Op M Fr Gap Root Order Site(proj1 Pen)NZ Run Be)].
Qed.
End QbHJ.
Module QbHK.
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
Import lemmas.
Import alignment.
Import asm.
Import SourceSemantics Parameters.
Import Qai Qaa QN QT QJ QaM Qc7.
Import QU ProtectedGlobal.
Import QG QQ Qaj QY Qgy QaX Qad Qac Qah QaT Qan Qhf QbY Qab Qau Qfw Qa8 Qa9 Qao Qa3 Qoa Qa6 QLu Qjy Qly QIL QCI Q0h QbE QdS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q8r.
Import ProtectedGlobal Qau Qa8.
Import Qab Qaj QLu Qjy QaM QIL Qly.
Import Qa6 QCI Q0h Qajx QdS QbE Qh1 QakD Qajw QbHA QbHC QbHJ QbHB QbFc.
Theorem YfdR {scope:prog 64} input ctxt s0 k sys dispatch op s t lower ev rec root bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope dispatch ->reached scope dispatch(Ypv op)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx -> (op=244 \/op=250) ->YH ev ->w2n rec+104<=w2n ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let name:=Yhu op in let P:=fun u=>YfdD u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->Yae s ev ->Ya s name(ev+n2w 240)%w ->evaluate(Yot op,s)=(None,t) ->P t/\Yae t ev.
Proof.
intros D start main Sys Active Parent U Saved Time Floor Order Op Fr Gap Root Geo name P Ps Buf Key Run.
assert(Mstart:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _ Mstart Sys)Active)Parent)as M.
assert(Origins:YdUF scope dispatch(Yot op)s).
{ intros q x f args b ls rt At Here Enter;eapply reached_trans;[exact Parent|exact(Y7m YgC(Ypv op)s q x f args b ls rt At Here Enter)]. }
set(J:=fun u=>P u/\Yae u ev).
assert(Same:forall x y:state 64 _,Yj y=Yj x ->J x ->J y).
{ intros x y E(Px&B);split;[apply(YfdE x y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)|exact Px]|exact(Yee x y ev(f_equal(@Yx _)E)B)]. }
pose proof(YfdH op s ev rec root bs pl rows n bo arr tx log builder msg fence first)as Leaf.
pose proof(YfdQ op s ev rec root bs pl rows n bo arr tx log builder msg fence first Op M Fr Gap Root Geo)as Call.
destruct(buffer_warm_sites op Op)as(_&Keeps&_);destruct(remaining_setup_checks op Op)as(Checked&Tail).
refine(YdF0(Yot op)s J(Yhu op)(ev+n2w 240)%w Same(buffer_warm_leaf op)remaining_setup_call _ _ _ Checked Keeps s t(reached_root _ _) (conj Ps Buf)Key Run).
- intros q Allow x y R(Px&B)Word E;destruct(buffer_warm_leaf_cases _ _ Allow)as[L|[Orig|Priced]].
+exact(Leaf q M Fr Root Geo L x y R(conj Px B)E).
+subst q;split;[exact(YfZd x y(Yhu op)ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M R)Fr Root Px Word E)|exact(Ydd7 x y(Yhu op)ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M R)Fr Root(proj1 Px)Word E B)].
+subst q;destruct(proj2 Px)as(Ix&Handles).
pose proof(Ydd5 op Op)as Hb;rewrite Hb in R,E.
assert(Room:w2n(ev+n2w 240)%w=w2n ev+240)by(rewrite Yo;[reflexivity|pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia]).
destruct(YfdC input ctxt s0 k sys dispatch(Yot op)s x y lower(Yhu op)(Ydd4 op)(ev+n2w 240)%w ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Active M Origins U Saved Time Floor Order Fr Root Geo Handles R(proj1 Px)Ix Word ltac:(change(w2n Yy)with scratchStart;pose proof(proj1 Fr);lia)ltac:(pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia)E)as(u&last&At&Pu&Bu&Iu&Hu&Rest&Eq).
apply(Same last y Eq);exact(YdE8(Yot op)s J Same buffer_setup_leaf remaining_setup_call(fun q C=>Leaf q M Fr Root Geo C)Call _ Tail u last At(conj(conj Pu(conj Iu Hu))(Bu B))Rest).
- intros site f args Allow Here x b ls rt rv y R Px _ Enter E;exact(Call site f args Allow Here x b ls rt rv y R Px Enter E).
Qed.
End QbHK.
Module QbHL.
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
Import QT.
Open Scope N_scope.
Import QQ Qao Qa3 Qoa Qa6 QJ QaM Qaj Qbm Qba.
Import alignment.
Import Qac QY Qah QG QJ.
Import SourceSemantics Parameters.
Import Qbj ProtectedGlobal Qau Qa8.
Import Qab Qaj QLu Qjy Qfo QFf Qly QaM QCI Qp6 QbE QeY QbFk Qyl QFI QbDt QqO QbGw QSx QbHK Qai Qan Qa9 QGd Qcn.
Theorem YfdS {scope:prog 64} input ctxt s0 k sys dispatch op s t ret lower ev rec tail root bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope dispatch ->reached scope dispatch(Yh(Yax op))s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx -> (op=244 \/op=250) ->YjY ev rec tail ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let P:=fun u=>Ygh u ev rec root bs pl rows n bo arr tx log builder msg fence first in Ye0 s bs pl rows n bo arr tx log builder msg fence first ->P s ->Yae s ev ->evaluate(Yh(Yax op),s)=(Some(panSem.Return ret),t) ->Yder t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Sys Active Handler U Saved Time Floor Order Op Geo Fr SeparatedRanges ready Entries Live Buf Run.
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active Handler))as Site.
pose proof Live as(Ars&Ar&Stack&Links&a&b&G).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YfZo op s t ev rec tail root ret bs pl rows n bo arr tx log builder msg fence first a b ltac:(tauto)Ms Ars Ar Geo Fr SeparatedRanges Stack(conj Buf Entries)Links G Run)as(u&last&Suffix&Body&End&Key&Bu&ArsU&ArU&StU&LinkU&GU).
assert(Cut:prefix_target YgC[] (Ypv op)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ylp(Ypv op)))after_started))by(destruct Op as[->| ->];reflexivity).
destruct(YfR1 op _ u last ret Op eq_refl Cut(path_mapped _ _ _ _ Ms Suffix)Body)as(pre&en&mid&flag&Prefix&Data&Inner&Call&Args&Exit&SuffixTransfer).
pose proof(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Suffix Inner))as At.
assert(AtU:ready u)by(exact(conj ArsU(conj ArU(conj StU(conj LinkU(ex_intro _ a(ex_intro _ b GU))))))).
destruct Bu as(Bu&Iu).
destruct(YfdR input ctxt s0 k sys dispatch op u pre lower ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Active(reached_trans _ _ _ _ _ _ Handler Suffix)U Saved Time Floor Order Op(proj1 Geo)(proj1(proj2 Geo))Fr SeparatedRanges(conj AtU Iu)Bu Key Prefix)as((Pre&Ipre) &Bpre).
assert(En:ready en).
{ apply(Yo0 pre en ev rec root bs pl rows n bo arr tx log builder msg fence first(eq_sym Data));[rewrite(YbJ _ _ _ _ Inner),(proj1(evaluate_invariants _ _ _ _ Prefix));reflexivity|rewrite(reached_byte_order _ _ _ _ Inner),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Prefix))));reflexivity|exact Pre]. }
assert(Ien:Ye0 en bs pl rows n bo arr tx log builder msg fence first).
{ apply(lookup_handles_data pre en bs pl rows n bo arr tx log builder msg fence first Ipre(eq_sym Data));[rewrite(YbJ _ _ _ _ Inner),(proj1(evaluate_invariants _ _ _ _ Prefix));reflexivity|rewrite(reached_byte_order _ _ _ _ Inner),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Prefix))));reflexivity]. }
destruct En as(ArsE&ArE&StE&LinkE&ac&sk&GE).
destruct(classic(flag=ValWord(n2w 1)))as[One|Zero].
2: { assert(Rejected:Yex t ev rec bs pl rows n bo arr tx log builder msg fence first).
{ pose proof(YfQv en mid ev rec flag bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M At)(proj1 Geo)(conj StE Ien)Call Zero)as(_&Im).
exact(YkI last t ev rec bs pl rows n bo arr tx log builder msg fence first End(SuffixTransfer ev rec bs pl rows n bo arr tx log builder msg fence first(proj1 Geo)Im)). }
destruct Rejected as(S&It);split;[exact It|exists ev,rec;split;[exact(proj1 Geo)|split;[|exact(conj(proj1(proj2 Geo))S)]]].
destruct Live as((hp&fp&sp& (_&Fp&Sp) &_&_&Low&Ord&_) & (f&top&Fp' &Sp' &Inside) &_).
rewrite Sp in Sp';injection Sp' as<-;lia.
}
pose proof(eq_trans End(Exit One))as Eq;subst flag.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(Yfcx input ctxt s0 k _ s en mid ev rec tail bs pl rows n bo arr tx log builder msg fence first ac sk D Site Kind(reached_trans _ _ _ _ _ _ Suffix Inner) (proj1 StE)ArsE ArE Geo Ien(YdDN en bs pl rows n bo arr tx log builder msg fence first root ev ac sk GE(proj1 Geo)LinkE)Call Args Floor)as(Im&child&cr&Fc&Low&Gap&St).
split;[exact(YMG mid t bs pl rows n bo arr tx log builder msg fence first Eq Im)|].
exists child,cr;split;[exact Fc|split;[exact Low|split;[exact Gap|]]].
exact(YiI mid t child cr(f_equal(@Yx _)Eq)St).
Qed.
End QbHL.
Module QbHM.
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
Import lemmas.
Import alignment.
Import asm.
Import SourceSemantics Parameters.
Import Qai QN QT QJ Qaf QaM Qc7.
Import ProtectedGlobal.
Import QG Qaj QY Qgy QaX QaT Qan Qhf QbY Qab Qau Qfw Qa8 Qa9 Qao Qap Qaz Qbm Qa3 Qoa Qa6 Qcn QLu Qp6 QIL QCI Q0h QbE QdS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal Qau Qa8.
Import Qab Qaj QLu QaM Qp6 QIL.
Import Qa6 QCI Q0h QbE.
Import QeY.
Import QaH Qaz Qap Qbd Qcn QSx QgH QaF FrameIterationWork QdS.
Import QbHL.
Theorem YfdT input ctxt s0 k sys head op s t lower ev rec tail root bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx -> (op=244 \/op=250) ->YjY ev rec tail ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->eval s Yaq=Some(ValWord(n2w op)) ->Ye0 s bs pl rows n bo arr tx log builder msg fence first ->Ygh s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Yae s ev ->evaluate(Yz,s)=(None,t) ->Yder t bs pl rows n bo arr tx log builder msg fence first \/ (exists exn z,evaluate(dispatcher,YaY s(n2w op))=(Some(Exception(strlit "EvmErr")exn),z)).
Proof.
intros D start main Sys Drive Site U P Time Floor Order Op Sep Fr Geo Fetch Ix Live Buf Call.
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=Yi)by(exact(YJ _ _ Cs _ _(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Drive Site)))).
pose proof(YiG driver head s t(n2w op)C Site Fetch Call)as Ds.
destruct(YaB YE Yz s)as(j&W).
destruct(Yg2 s t(n2w op)j C Fetch Call W)as(z&cost&Price& [(rv&Run& -> &_)|(exn&h&Fail&_)]).
2:{ right;exists exn,z;exact Fail. }
destruct(YerF driver head(YaY s(n2w op))z op rv Op C eq_refl Ds Run)as(en&last&ret&Hen&Entry&Body&End).
pose proof(f_equal(@Yx _)Entry:Yx en=Yx s)as Data.
pose proof(YfdS input ctxt s0 k sys head op en last ret lower ev rec tail root bs pl rows n bo arr tx log builder msg fence first D Sys Drive Hen U P Time Floor Order Op Sep Fr Geo(YMG s en bs pl rows n bo arr tx log builder msg fence first Entry Ix) (Yo0 s en ev rec root bs pl rows n bo arr tx log builder msg fence first Data(f_equal(@memaddrs _ _)Entry)(f_equal(@be _ _)Entry)Live)(Yee s en ev Data Buf)Body)as Good.
assert(Same:Yj(set_locals(locals s)z)=Yj last)by exact End.
assert(Transfer:Yder last bs pl rows n bo arr tx log builder msg fence first ->Yder(set_locals(locals s)z)bs pl rows n bo arr tx log builder msg fence first).
{ intros(I&active&ptr&F&Low&Gap&St);split;[exact(YMG last _ bs pl rows n bo arr tx log builder msg fence first Same I)|exists active,ptr;split;[exact F|split;[exact Low|split;[exact Gap|change(Ya7(Yj(set_locals(locals s)z))active ptr);now rewrite Same]]]]. }
left;exact(Transfer Good).
Qed.
End QbHM.
Module QbHN.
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
Open Scope N_scope.
Import Parameters.
Import QJ QT QN QQ Qab QaF FrameIterationWork.
Local Opaque evaluate Yi.
Import QSx QqO Q9u QE8 Qf6.
  Lemma YfdU {F}(s z t:state 64 F)exn bs pl rows n bo arr tx log builder msg fence first:mapped z ->Yder z bs pl rows n bo arr tx log builder msg fence first ->evaluate(YwR,set_var(strlit "err")exn(set_locals(locals s)z))=(None,t) ->Yder t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M(Ix&ev&rec&Fr&Low&Gap&Stack)Catch.
set(caught:=set_var(strlit "err")exn(set_locals(locals s)z))in*.
destruct(Yie caught t exn(proj1 M)eq_refl Catch)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YkI z entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl(conj Stack Ix))as((Ev&Cur&Empty&Placed) &G).
pose proof(YYh entry u ev rec err v M Empty Ev Fr Cur Gap Placed Arg Body)as St.
pose proof(Ydei entry u ev rec err v bs pl rows n bo arr tx log builder msg fence first M G Empty Ev Fr Cur Low Gap Arg Body)as Iu.
destruct(YkI u t ev rec bs pl rows n bo arr tx log builder msg fence first End(conj St Iu))as(S&I).
split;[exact I|exists ev,rec;auto].
Qed.
End QbHN.
Module QbHO.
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
Import lemmas.
Import alignment.
Import asm.
Import SourceSemantics Parameters.
Import Qai QN QT QJ QaM Qc7.
Import QU ProtectedGlobal.
Import QG QQ Qaj QY Qgy QaX Qac Qah QaT Qan Qhf QbY Qab Qau Qfw Qa8 Qa9 Qao Qap Qaz Qbm Qa3 Qoa Qa6 QLu Qfo Qp6 QIL QCI Q0h QbE QdS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal Qau Qa8.
Import Qab Qaj QLu Qfo QaM Qp6 QIL.
Import Qa6 QCI Q0h QbE.
Import QeY.
Import QaH Qaz Qap QSx QgH QaF FrameIterationWork QdS.
Import QuJ QaR Qa4 QbFg Qbq QnR QbHM QbF3 QbHN QqO QY QbM.
Theorem YfdV input ctxt s0 k sys head ended rv lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->let L:=fun st=>Yder st bs pl rows n bo arr tx log builder msg fence first in L head -> (forall a b,reached driver head Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<=clock b ->~YdCp a ->L a ->Ye0 b bs pl rows n bo arr tx log builder msg fence first/\(Ya b(strlit "go")(n2w 0) \/L b)) -> (forall a b(op:word 8),reached driver head Yz a ->eval a Yaq=Some(ValWord(w2w op)) ->~Yden a op ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->L a -> ((w2n op<>244/\w2n op<>250) ->L b) /\ ((w2n op=244 \/w2n op=250) ->exists ev rec tail root,YjY ev rec tail/\YH root/\(root=ev \/w2n ev+280<=w2n root) /\Ygh a ev rec root bs pl rows n bo arr tx log builder msg fence first/\Yae a ev) /\ ((w2n op=244 \/w2n op=250) ->forall ev rec tail root en last exn,YjY ev rec tail ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->reached driver head(Yh(Yax(w2n op)))en ->Ygh en ev rec root bs pl rows n bo arr tx log builder msg fence first ->Yae en ev ->Ye0 en bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh(Yax(w2n op)),en)=(Some(Exception(strlit "EvmErr")exn),last) ->lower<=clock last ->L last)) ->evaluate(driver,head)=(Some(panSem.Return rv),ended) ->lower<=clock ended ->forall x,driver_prefix head x ->reached driver head Yb9 x/\Ye0 x bs pl rows n bo arr tx log builder msg fence first/\(Yan Yar x=true ->L(dec_clock x)).
Proof.
intros D start main Sys Hd U P Cut Floor Order L Live Finish Residual Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
apply(YfZj head ended rv lower bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Hd))Live Finish);try assumption.
intros a b op At Fetch Other Step Bound La.
destruct(Residual a b op At Fetch Other Step Bound La)as(Ordinary&Layout&Exit).
destruct(classic(w2n op=244 \/w2n op=250))as[Call|Different];[|apply Ordinary;tauto].
destruct(Layout Call)as(ev&rec&tail&root&Sep&Fr&Geo&Ready&Buf).
destruct(YfdT input ctxt s0 k sys head(w2n op)a b lower ev rec tail root bs pl rows n bo arr tx log builder msg fence first D Sys Hd At U P Cut Floor Order Call Sep Fr Geo Fetch(proj1 La)Ready Buf Step)as[Done|[exn[z Fail]]];[exact Done|].
assert(Ma:mapped a)by(exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hd At)))).
pose proof(YiG Yz a a b(n2w(w2n op)) (proj1 Ma) (reached_root _ _)Fetch Step)as Ds.
destruct(YfXW Yz a(YaY a(n2w(w2n op)))z(w2n op)exn Call(proj1 Ma)eq_refl Ds Fail)as(en&last&Hen&Entry&Body&End).
pose proof(f_equal(@Yx _)Entry:Yx en=Yx a)as Data.
pose proof(Ya8 _ _ _ _ _ _ _ _ Hen Step Body)as TimeLast.
pose proof(Exit Call ev rec tail root en last exn Sep Fr Geo(reached_trans _ _ _ _ _ _ At Hen) (Yo0 a en ev rec root bs pl rows n bo arr tx log builder msg fence first Data(f_equal(@memaddrs _ _)Entry)(f_equal(@be _ _)Entry)Ready) (Yee a en ev Data Buf) (YMG a en bs pl rows n bo arr tx log builder msg fence first Entry(proj1 La))Body(N.le_trans _ _ _ Bound TimeLast))as(I&child&ptr&F&Low&Gap&Stack).
destruct(YaB YE Yz a)as(j&W).
destruct(Yg2 a b(n2w(w2n op))j(proj1 Ma)Fetch Step W)as(z' &cost&Price& [(val&Run' &_)|(err&h&Run' &Catch&_)]).
- rewrite Fail in Run';discriminate Run'.
- rewrite Fail in Run';injection Run' as<- <-.
refine(YfdU a z b exn bs pl rows n bo arr tx log builder msg fence first(YI _(YaY a(n2w(w2n op)))_ _ Fail Ma)_ Catch).
destruct(YkI last z child ptr bs pl rows n bo arr tx log builder msg fence first End(conj Stack I))as(Sz&Iz).
split;[exact Iz|exists child,ptr;auto].
Qed.
End QbHO.
Module QbHP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import QlM Qak Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QaM QRk QLT QoC QCI QlM QfP.
Import extra.
Local Example masked_quiet:YeZ(strlit "to_address_masked")=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma YfdW {F} key sh f args q root(start s t:state 64 F)err price:YsM f=Some price ->code s=Yi ->reached root start(DecCall key sh f args q)s ->evaluate(DecCall key sh f args q,s)=(Some(Exception(strlit "EvmErr")err),t) ->Yx t=Yx s \/exists mid last,YyC s mid key f args/\reached root start q mid/\ evaluate(q,mid)=(Some(Exception(strlit "EvmErr")err),last) /\Yj t=Yj last.
Proof.
intros Price C Site E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Entry:QJ.entry_call s f args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
- destruct(_&&_)%bool eqn:Sh;[|discriminate E];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r last]eqn:Tail;injection E as -> <-.
right;exists(set_var key v(set_locals(locals s)z)),last;split.
+exists vs,b,ls,rt,v,z;exact(conj A(conj L(conj Call eq_refl))).
+split;[eapply reached_child;[exact Site|eapply continuation_run;eassumption]|exact(conj Tail eq_refl)].
- injection E as -> -> <-.
unfold YsM in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
+apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn L)as Eq;subst b.
left;exact(YQ0(set_locals ls(dec_clock s))z _ _ C Call).
+destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate Price].
exfalso;exact(Yj1(b,set_locals ls(dec_clock s))C(Ysy _ _ _ _ _ _ C Entry masked_quiet)_ _ Call err eq_refl).
Qed.
End QbHP.
Module QbHQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qcn QnC QdD Qfo Qjy QaM QQ QRk QLT QSG QCI QbFh QbE QeY QbHP QqO Qyl.
Section BufferedTracking.
Variable operand_name:mlstring.
Theorem YfdX {F} fuel p root(start s t:state 64 F)ev rec ret tail n(bound:bool)bs pl rows count bo arr tx log builder msg fence first a b:scan_message_operands fuel p=(tail,n) ->mapped s ->YH ev -> (Yae s ev/\Ye0 s bs pl rows count bo arr tx log builder msg fence first) ->YgF s ev rec bs pl rows count bo arr tx log builder msg fence first a b ->reached root start p s -> (bound=true ->Ya s operand_name(ev+n2w 240)%w) ->evaluate(p,s)=(Some(Exception(strlit "EvmErr")ret),t) ->Yex t ev rec bs pl rows count bo arr tx log builder msg fence first \/exists u last,reached root start tail u/\evaluate(tail,u)=(Some(Exception(strlit "EvmErr")ret),last) /\Yj t=Yj last/\ (Yae u ev/\Ye0 u bs pl rows count bo arr tx log builder msg fence first) /\YgF u ev rec bs pl rows count bo arr tx log builder msg fence first a b/\YpI s u ev/\globals u=globals s/\(scanned_to operand_name fuel p bound=true ->Ya u operand_name(ev+n2w 240)%w).
Proof.
revert p s t tail n bound;induction fuel as[|k IH];intros p s t tail n bound Scan M Fr Buf Live Site Prev Run.
Ltac YY1 Scan s t:=right;injection Scan as<- <-;exists s,t;split;[assumption|split;[assumption|split;[reflexivity|split;[assumption|split;[assumption|split;[intros addr _;reflexivity|split;[reflexivity|assumption]]]]]]].
- YY1 Scan s t.
- destruct p;try solve[YY1 Scan s t].
lazymatch type of Scan with context[scan_message_operands _(DecCall _ _ ?name _ ?q)]=>set(f:=name)in*;set(rest:=q)in*end.
cbn[scanned_to];cbn[scan_message_operands]in Scan;destruct(YsM f)as[cost|]eqn:Price;[|YY1 Scan s t].
destruct(scan_message_operands k rest)as[q consumed]eqn:Next;injection Scan as<- <-.
destruct(YfdW _ _ _ _ _ _ _ _ _ _ _ Price(proj1 M)Site Run)as[Same|(mid&last&Bind&At&Body&End)].
{ left;destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);split.
- exact(YiI s t ev rec Same(proj1 Live)).
- exact(lookup_handles_data s t _ _ _ _ _ _ _ _ _ _ _ _(proj2 Buf)Same D B). }
destruct(YZZ s mid _ f _ ev rec cost bs pl rows count bo arr tx log builder msg fence first a b Price M Fr Live Bind)as(New&Hi&Gl).
assert(Mid:mapped mid)by(destruct Bind as(vs&body&ls&rt&val&z&_&_&Call& ->);exact(YI _ _ _ _ Call M)).
pose proof(YdEG operand_name s mid ev bound _ f _ M(proj1(proj1 Live))Bind Prev)as NextTo.
pose proof(YfZk s mid _ f _ ev cost Price M Fr(proj1(proj1 Live))Bind(proj1 Buf))as Bmid.
pose proof(Y18 s mid _ f _ ev cost bs pl rows count bo arr tx log builder msg fence first Price M Fr(proj1(proj1 Live))Bind(proj2 Buf))as Hmid.
destruct(IH rest mid last q consumed _ Next Mid Fr(conj Bmid Hmid)New At NextTo Body)as[Early|(u&fin&Reach&Eval&Data&Bu&Group&High&Gend&To)].
{ left;exact(YkI last t ev rec _ _ _ _ _ _ _ _ _ _ _ _ End Early). }
right.
exists u,fin;split;[exact Reach|split;[exact Eval|split;[rewrite End;exact Data|split;[exact Bu|split;[exact Group|]]]]].
split;[intros addr H;rewrite(High addr H);exact(Hi addr H)|split;[exact(eq_trans Gend Gl)|exact To]].
Qed.
End BufferedTracking.
Theorem YfdY {F} op(s t:state 64 F)ev rec ret bs pl rows n bo arr tx log builder msg fence first a b: (op=241 \/op=242 \/op=244 \/op=250) ->mapped s ->YH ev ->(Yae s ev/\Ye0 s bs pl rows n bo arr tx log builder msg fence first) ->YgF s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->evaluate(Yh(Yax op),s)=(Some(Exception(strlit "EvmErr")ret),t) ->Yex t ev rec bs pl rows n bo arr tx log builder msg fence first \/exists u last,reached(Yh(Yax op))s(Ypv op)u/\ evaluate(Ypv op,u)=(Some(Exception(strlit "EvmErr")ret),last) /\Yj t=Yj last/\ (Yae u ev/\Ye0 u bs pl rows n bo arr tx log builder msg fence first) /\YgF u ev rec bs pl rows n bo arr tx log builder msg fence first a b/\YpI s u ev/\globals u=globals s/\Ya u(Yhu op)(ev+n2w 240)%w.
Proof.
intros Op M Fr Buf Live Run;unfold Ypv,YcMp.
destruct(scan_message_operands 8(Yh(Yax op)))as[q price]eqn:Cut;cbn.
destruct(YfdX(Yhu op)8 _ _ s s t ev rec ret q price false bs pl rows n bo arr tx log builder msg fence first a b Cut M Fr Buf Live(reached_root _ s)ltac:(discriminate)Run)as[Early|(u&last&R&E&Frame&Bu&G&Hi&Gl&Key)];[left;exact Early|right].
exists u,last;exact(conj R(conj E(conj Frame(conj Bu(conj G(conj Hi(conj Gl(Key(call_operands_track_to op Op))))))))).
Qed.
End QbHQ.
Module QbHR.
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
Import QT.
Open Scope N_scope.
Import QU QQ Qao Qa3 Qoa Qa6 QJ QaM Ql3 Qbm.
Import alignment.
Import Qar QJ.
Import SourceSemantics Parameters.
Import Qcn QGd QdH Qb0 ProtectedGlobal Qau Qa8.
Import QnC Qab QLu Qjy Qfo QCI QbFi QbE QeY QbFj QbHQ QqO.
Theorem YfdZ {F} op(s t:state 64 F)ev rec tail root ret bs pl rows n bo arr tx log builder msg fence first a b: (op=241 \/op=242 \/op=244 \/op=250) ->mapped s ->YZ s ->child_arena s rec ->YjY ev rec tail ->YH root -> (root=ev \/w2n ev+280<=w2n root) ->Ya7 s ev rec ->(Yae s ev/\Ye0 s bs pl rows n bo arr tx log builder msg fence first) ->Ybh s ev msg ->Ydh s bs pl rows n bo arr tx log builder msg fence first root a b ->evaluate(Yh(Yax op),s)=(Some(Exception(strlit "EvmErr")ret),t) ->Yex t ev rec bs pl rows n bo arr tx log builder msg fence first \/exists u last,reached(Yh(Yax op))s(Ypv op)u/\ evaluate(Ypv op,u)=(Some(Exception(strlit "EvmErr")ret),last) /\Yj t=Yj last/\ Ya u(Yhu op)(ev+n2w 240)%w/\(Yae u ev/\Ye0 u bs pl rows n bo arr tx log builder msg fence first) /\YZ u/\child_arena u rec/\Ya7 u ev rec/\Ybh u ev msg/\ Ydh u bs pl rows n bo arr tx log builder msg fence first root a b.
Proof.
intros Op M Arenas Ar Geo Fr Place Stack Buf Links G Run.
pose proof(YdDN s bs pl rows n bo arr tx log builder msg fence first root ev a b G(proj1 Geo)Links)as Child.
destruct(YfdY op s t ev rec ret bs pl rows n bo arr tx log builder msg fence first a b Op M(proj1 Geo)Buf(conj Stack Child)Run)as[Done|(u&last&R&Body&Eq&Bu& (St&New) &High&Gl&Key)];[left;exact Done|right].
exists u,last;split;[exact R|split;[exact Body|split;[exact Eq|]]].
split;[exact Key|split;[exact Bu|]].
split;[destruct Arenas as(h&f&top&Ptr&Ord);exists h,f,top;split;[unfold YaI in*;now rewrite Gl|exact Ord]|].
split;[unfold child_arena in*;now rewrite Gl|split;[exact St|split;[exact(proj2(proj2 New))|]]].
destruct Place as[->|Above];[exact New|].
destruct(YdDn s u ev root High Fr Above)as(KeepA&KeepB).
assert(Share:Ybh u root msg).
{ destruct G as(_& (floor&A&B&_) &_);destruct New as(_& (hp&Pa&Pb&_) & (At&Bt));unfold Ybh;split;congruence. }
exact(YdDN u bs pl rows n bo arr tx log builder msg fence first ev root a b New Fr Share).
Qed.
End QbHR.
Module QbHS.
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
Import lemmas.
Import alignment.
Import asm.
Import SourceSemantics Parameters.
Import Qai QN QT QJ QaM Qc7.
Import QU ProtectedGlobal.
Import QG QQ QY Qgy QaX Qac Qah QaT Qan Qhf QbY Qab Qau Qfw Qa8 Qa9 Qao Qbm Qa3 Qoa Qa6 QLu Qjy Qp6 QIL QCI Q0h QbE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal Qau Qa8.
Import Qab QLu Qjy QaM Qp6 QIL.
Import Qa6 Q0h QbE.
Import QeY.
Import QaH QSx QaF FrameIterationWork.
Import QuJ QaR Qa4 Qbq QnR QqO QY QbM QbHO QbHR QLT QCI.
Theorem Yfda input ctxt s0 k sys head ended rv lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->let L:=fun st=>Yder st bs pl rows n bo arr tx log builder msg fence first in L head -> (forall a b,reached driver head Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<=clock b ->~YdCp a ->L a ->Ye0 b bs pl rows n bo arr tx log builder msg fence first/\(Ya b(strlit "go")(n2w 0) \/L b)) -> (forall a b(op:word 8),reached driver head Yz a ->eval a Yaq=Some(ValWord(w2w op)) ->~Yden a op ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->L a -> ((w2n op<>244/\w2n op<>250) ->L b) /\ ((w2n op=244 \/w2n op=250) ->exists ev rec tail root,YjY ev rec tail/\YH root/\(root=ev \/w2n ev+280<=w2n root) /\Ygh a ev rec root bs pl rows n bo arr tx log builder msg fence first/\Yae a ev) /\ ((w2n op=244 \/w2n op=250) ->forall ev rec tail root en last exn,YjY ev rec tail ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->reached driver head(Ypv(w2n op))en ->Ya en(Yhu(w2n op))(ev+n2w 240)%w ->Ygh en ev rec root bs pl rows n bo arr tx log builder msg fence first ->Yae en ev ->Ye0 en bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ypv(w2n op),en)=(Some(Exception(strlit "EvmErr")exn),last) ->lower<=clock last ->L last)) ->evaluate(driver,head)=(Some(panSem.Return rv),ended) ->lower<=clock ended ->forall x,driver_prefix head x ->reached driver head Yb9 x/\Ye0 x bs pl rows n bo arr tx log builder msg fence first/\(Yan Yar x=true ->L(dec_clock x)).
Proof.
intros D start main Sys Hd U P Cut Floor Order L Live Finish Residual Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
apply(YfdV input ctxt s0 k sys head ended rv lower bs pl rows n bo arr tx log builder msg fence first D Sys Hd U P Cut Floor Order Live Finish);try assumption.
intros a b op At Fetch Other Step Bound La.
destruct(Residual a b op At Fetch Other Step Bound La)as(Ordinary&Layout&Exit).
split;[exact Ordinary|split;[exact Layout|]].
intros Call ev rec tail root en last exn Geo Fr Place Site Ready Buf Ix Body TimeLast.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hd Site)))as Me.
pose proof Ready as(Ars&Ar&Stack&Links&ac&sk&G).
destruct(YfdZ(w2n op)en last ev rec tail root exn bs pl rows n bo arr tx log builder msg fence first ac sk ltac:(tauto)Me Ars Ar Geo Fr Place Stack(conj Buf Ix)Links G Body)as[(S&I)|(u&z&Reach&Eval&End&Key& (Bu&Iu) &Au&Cu&Su&Lu&Gu)].
- split;[exact I|exists ev,rec;split;[exact(proj1 Geo)|split;[|exact(conj(proj1(proj2 Geo))S)]]].
destruct Ready as((hp&fp&sp& (_&Fp&Sp) &_&_&Low&Ord&_) & (f&top&Fp' &Sp' &Inside) &_).
rewrite Sp in Sp';injection Sp' as<-;lia.
- pose proof(Ya8 _ _ _ _ _ _ _ _ Reach Body Eval)as Tz.
destruct(Exit Call ev rec tail root u z exn Geo Fr Place(reached_trans _ _ _ _ _ _ Site Reach)Key(conj Au(conj Cu(conj Su(conj Lu(ex_intro _ ac(ex_intro _ sk Gu))))))Bu Iu Eval(N.le_trans _ _ _ TimeLast Tz))as(I&child&ptr&F&Low&Gap&St).
destruct(YkI z last child ptr bs pl rows n bo arr tx log builder msg fence first End(conj St I))as(S&J).
split;[exact J|exists child,ptr;auto].
Qed.
End QbHS.
Module QbHT.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaM Qaz QbZ QQ QSV.
Open Scope N_scope.
Import finite_map.
Import QN Qly QJ Qa5.
Local Opaque evaluate source_work Yi Yh.
Import asm.
Import QAD QjP Qab QEZ Qqp Qcx Qjy Qaj Qac Qao QfP QFI QSE.
Local Example YbvU:evm_free YeZ after_started=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yfdb {F} op(s t:state 64 F)err: (op=244 \/op=250) ->mapped s ->evaluate(Ypv op,s)=(Some(Exception(strlit "EvmErr")err),t) ->evaluate(Yot op,s)=(Some(Exception(strlit "EvmErr")err),t) \/exists pre en mid,evaluate(Yot op,s)=(None,pre) /\Yx pre=Yx en/\ reached(Ypv op)s(Yh guestFn_generic_call)en/\ Ymv en/\ evaluate(Yh guestFn_generic_call,en)=(Some(Exception(strlit "EvmErr")err),mid) /\ Yj t=Yj mid.
Proof.
intros Kind M Run.
assert(Cut:prefix_target YgC[] (Ypv op)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ylp(Ypv op)))after_started))by(destruct Kind as[->| ->];reflexivity).
destruct(YEM _ _ _ Cut _ _ _ _ _ _(reached_root _ s)Run)as[Early|(site&last&Path&Site&Bind)];[left;exact Early|right].
destruct(Ykr _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
rewrite evaluate_eqn in Bind;cbn[evaluate_body]in Bind.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Bind].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate Bind].
destruct(clock site=?0)eqn:Tick;[discriminate Bind|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Bind.
assert(Q:Ymv(set_locals ls(dec_clock site))).
{ assert(Installed:lookup_code Yi(strlit "generic_call")vs=Some(b,(ls,rt)))by(now rewrite<-(proj1 M),<-(YlT _ _ _ _ Site)).
pose proof(YdE4 op site vs b ls rt Kind Args Installed)as T;destruct T as(tr&addr&a&c&d&e&size&Tr&Ca&V&_&Z);exists tr,addr,a,c,d,e;auto 6. }
pose proof Look as Fn;rewrite(YlT _ _ _ _ Site),(proj1 M)in Fn;apply YapC in Fn;subst b.
assert(Entry:QJ.entry_call site(strlit "generic_call")(fst(Ylp(Ypv op)))(Yh guestFn_generic_call)ls rt)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ _ _ _ _ Entry))as At.
destruct(evaluate(Yh guestFn_generic_call,_))as[[r|]mid]eqn:Body;[destruct r|];try discriminate Bind.
- destruct(_&&_)%bool;[|discriminate Bind].
destruct(evaluate(after_started,_))as[r fin]eqn:Tail;injection Bind as ->_.
exfalso;refine(Yj1(after_started,_)_ YbvU _ _ Tail err eq_refl).
exact(proj1(YI _ _ _ _ Body(path_mapped _ _ _ _ M At))).
- injection Bind as -> -> <-.
exists pre,(set_locals ls(dec_clock site)),mid;exact(conj Exec(conj Data(conj At(conj Q(conj Body Exit))))).
Qed.
End QbHT.
Module QbHU.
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
Import lemmas.
Import alignment.
Import asm.
Import SourceSemantics Parameters.
Import Qai QN QT QJ QaM Qc7.
Import QU ProtectedGlobal.
Import QG QQ QY Qgy QaX Qac Qah QaT Qan Qhf QbY Qab Qau Qfw Qa8 QcX Qj9 Qa9 QQf QAz Qao Qbm Qa3 Qoa Qa6 Qk5 Qba Qbj QLu Qjy Qqp Qp6 QIL QCI Q0h QbE QdS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qbj ProtectedGlobal Qau Qa8.
Import Qab QLu Qjy QaM Qp6 QIL.
Import Qa6 Q0h QbE.
Import QeY.
Import QaH QSx QaF FrameIterationWork QdS.
Import QuJ QaR Qa4 Qbq QnR QqO QY QbM QLT QCI QbHS QbHT QbHK Qqp Qyl.
Theorem Yfdc input ctxt s0 k sys head ended rv lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->let L:=fun st=>Yder st bs pl rows n bo arr tx log builder msg fence first in L head -> (forall a b,reached driver head Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<=clock b ->~YdCp a ->L a ->Ye0 b bs pl rows n bo arr tx log builder msg fence first/\(Ya b(strlit "go")(n2w 0) \/L b)) -> (forall a b(op:word 8),reached driver head Yz a ->eval a Yaq=Some(ValWord(w2w op)) ->~Yden a op ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->L a -> ((w2n op<>244/\w2n op<>250) ->L b) /\ ((w2n op=244 \/w2n op=250) ->exists ev rec tail root,YjY ev rec tail/\YH root/\(root=ev \/w2n ev+280<=w2n root) /\Ygh a ev rec root bs pl rows n bo arr tx log builder msg fence first/\Yae a ev) /\ ((w2n op=244 \/w2n op=250) ->forall ev rec tail root en last exn,YjY ev rec tail ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->reached driver head(Ypv(w2n op))en ->Ya en(Yhu(w2n op))(ev+n2w 240)%w ->Ygh en ev rec root bs pl rows n bo arr tx log builder msg fence first ->Yae en ev ->Ye0 en bs pl rows n bo arr tx log builder msg fence first -> (evaluate(Yot(w2n op),en)=(Some(Exception(strlit "EvmErr")exn),last) ->lower<=clock last ->L last) /\ (forall g,reached(Ypv(w2n op))en Ybl g ->Ygh g ev rec root bs pl rows n bo arr tx log builder msg fence first ->Yae g ev ->Ye0 g bs pl rows n bo arr tx log builder msg fence first ->Ymv g ->evaluate(Ybl,g)=(Some(Exception(strlit "EvmErr")exn),last) ->lower<=clock last ->L last))) ->evaluate(driver,head)=(Some(panSem.Return rv),ended) ->lower<=clock ended ->forall x,driver_prefix head x ->reached driver head Yb9 x/\Ye0 x bs pl rows n bo arr tx log builder msg fence first/\(Yan Yar x=true ->L(dec_clock x)).
Proof.
intros D start main Sys Hd U P Cut Floor Order L Live Finish Residual Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
apply(Yfda input ctxt s0 k sys head ended rv lower bs pl rows n bo arr tx log builder msg fence first D Sys Hd U P Cut Floor Order Live Finish);try assumption.
intros a b op At Fetch Other Step Bound La.
destruct(Residual a b op At Fetch Other Step Bound La)as(Ordinary&Layout&Exit).
split;[exact Ordinary|split;[exact Layout|]].
intros Call ev rec tail root en last exn Geo Fr Place Site Key Ready Buf Ix Body TimeLast.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hd Site)))as Me.
destruct(Yfdb(w2n op)en last exn Call Me Body)as[Early|(pre&g&mid&Prefix&Data&Reach&Quiet&Throw&End)].
- exact(proj1(Exit Call ev rec tail root en last exn Geo Fr Place Site Key Ready Buf Ix)Early TimeLast).
- destruct(YfdR input ctxt s0 k sys head(w2n op)en pre lower ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Hd Site U P Cut Floor Order Call(proj1 Geo)(proj1(proj2 Geo))Fr Place(conj Ready Ix)Buf Key Prefix)as((Pre&Ipre) &Bpre).
assert(Dom:memaddrs g=memaddrs pre)by(rewrite(YbJ _ _ _ _ Reach),(proj1(evaluate_invariants _ _ _ _ Prefix));reflexivity).
assert(Byte:be g=be pre)by(rewrite(reached_byte_order _ _ _ _ Reach),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Prefix))));reflexivity).
pose proof(Ya8 _ _ _ _ _ _ _ _ Reach Body Throw)as Tmid.
destruct(proj2(Exit Call ev rec tail root en mid exn Geo Fr Place Site Key Ready Buf Ix)g Reach(Yo0 pre g ev rec root bs pl rows n bo arr tx log builder msg fence first(eq_sym Data)Dom Byte Pre) (Yee pre g ev(eq_sym Data)Bpre) (lookup_handles_data pre g bs pl rows n bo arr tx log builder msg fence first Ipre(eq_sym Data)Dom Byte)Quiet Throw(N.le_trans _ _ _ TimeLast Tmid))as(I&child&ptr&F&Low&Gap&St).
destruct(YkI mid last child ptr bs pl rows n bo arr tx log builder msg fence first End(conj St I))as(S&J).
split;[exact J|exists child,ptr;auto].
Qed.
End QbHU.
Module QbHV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qam.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 Qmk Qj4 Qbb.
Import asm.
Import lemmas.
Import QbDq QbDr Qsu QCe QuO QqO QbDs QbDx QfP.
Local Example refund_quiet:evm_free YeZ Yqz=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yfdd {F}(s t:state 64 F)ev rec rv bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Yex s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(YR8,s)=(Some(Exception evm_tag rv),t) ->Yex t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr I Run;rewrite reject_refund_shape in Run.
destruct(YGY(Yvo 64 "gas")_ s t rv(proj1 M)eq_refl Run)as(u&A&Rest).
destruct(YGY(Yvo 72 "reservoir")_ u t rv(proj1(YI _ _ _ _ A M))eq_refl Rest)as(v&B&End).
destruct(YGY Yqz _ v t rv(proj1(YI _ _ _ _ B(YI _ _ _ _ A M)))refund_quiet End)as(w&Cond&Push).
pose proof(YfQs s u ev rec(YfH(strlit "ev")64)(Op Add[Ybb(strlit "ev")64;Var Local(strlit "gas")])bs pl rows n bo arr tx log builder msg fence first eq_refl Fr I A)as Iu.
pose proof(YfQs u v ev rec(YfH(strlit "ev")72)(Op Add[Ybb(strlit "ev")72;Var Local(strlit "reservoir")])bs pl rows n bo arr tx log builder msg fence first eq_refl Fr Iu B)as Iv.
pose proof(YI _ _ _ _ B(YI _ _ _ _ A M))as Mv.
pose proof(YfQt v w ev rec bs pl rows n bo arr tx log builder msg fence first Mv Fr Iv Cond)as Iw.
exact(YrN YKe w t ev rec 2 _ bs pl rows n bo arr tx log builder msg fence first reject_push_effect(YI _ _ _ _ Cond Mv)Fr Iw Push eq_refl).
Qed.
End QbHV.
Module QbHW.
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
Import QT QN.
Open Scope N_scope.
Import Qao Qa3 Qoa Qa6 QJ QaM Qk9.
Import alignment.
Import Qaa QJ.
Import SourceSemantics Parameters.
Import Qql.
Import MessageFields QqO QjZ QR9 QaG Qcn.
Local Opaque evaluate Yi.
Lemma Yfde {F}(s t:state 64 F)ev rec gas bank val bs pl rows n bo arr tx log builder msg fence first:code s=Yi ->YH ev ->Yex s ev rec bs pl rows n bo arr tx log builder msg fence first ->YapN s gas bank ->evaluate(Yh guestFn_child_message,s)=(Some(panSem.Return val),t) -> (exists m,val=ValWord m) /\ Yex t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C Fr((Ev&Cur& (empty&Empty) &Stack) &Ix)Args Run.
pose proof Stack as(base&height&cap&fp&sp&_&_&_&_&_&_&_&Sp&Fp&Floor&Ord&Top).
destruct(YSx s t fp sp val C Sp Fp Ord Run)as(m&V&Low&High&Globals).
destruct(YX6 s t fp sp gas bank val C Sp Fp Ord Args Run)as(region&Above&End&Keep).
assert(Key:forall k,k<>strlit "scratch_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite Globals,FLOOKUP_UPDATE;match goal with|-context[if ?b then _ else _]=>destruct b eqn:E end;[congruence|reflexivity]. }
split;[now exists m|split].
- unfold Ya7,YF;rewrite Key by discriminate;split;[exact Ev|].
rewrite Key by discriminate;split;[exact Cur|split].
+exists empty;rewrite Key by discriminate;exact Empty.
+apply(Yf9V s t ev Stack).
*intros a(i&In& ->);apply Keep;right.
pose proof(proj1(proj2 Fr))as Fit;change(w2n ev+280<=2965299200)in Fit.
assert(i<=232)by(destruct In as[<-|[<-|[<-|[]]]];lia).
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
*exists fp,m;split;[rewrite Key by discriminate;exact Fp|].
rewrite Globals,FLOOKUP_UPDATE;split;[reflexivity|lia].
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YUp s t bs pl rows n bo arr tx log builder msg fence first Ix _ D B _).
+intros k In;apply Key;destruct In as[<-|[<-|[<-|[]]]];discriminate.
+intros a H;apply Keep;left;lia.
Qed.
End QbHW.
Module QbHX.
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
Import QT QN.
Open Scope N_scope.
Import QU QQ Qao Qa3 Qoa Qa6 Qsu QJ Qk5 Qn2 QsO QaM Qcx Qaj Qa5 Qba QtG.
Import alignment.
Import Qn2 QJ.
Import SourceSemantics Parameters.
Import QFS.
Import MessageFields QqO.
Local Opaque evaluate Yi.
Import QbHW QSE Qlh QAp QfP QbDz QjP Qbj.
Lemma Yfdf {F}(s t:state 64 F)ev rec err bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Yex s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(snd YyH,s)=(Some(Exception evm_tag err),t) ->Yex t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr I Run.
destruct(YEM _ _ _ QFS.child_binding_cut _ _ _ _ _ _(reached_root _ s)Run)as[Early|(v&last&Path&Here&Bind)].
{ destruct(evaluate_invariants _ _ _ _ Early)as(D&_&B&_).
exact(YdeS s t ev rec bs pl rows n bo arr tx log builder msg fence first(Ygp _(@Yd3e F)_ child_prefix_is_read_only s t _(proj1 M)Early)D B I). }
destruct(Ykr _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(w&Prefix&Data).
pose proof(Ygp _(@Yd3e F)_ child_prefix_is_read_only s w None(proj1 M)Prefix)as Keep.
pose proof(YdeS s v ev rec bs pl rows n bo arr tx log builder msg fence first(eq_trans(eq_sym Data)Keep)(YbJ _ _ _ _ Here)(Qbj.reached_byte_order _ _ _ _ Here)I)as Iv.
assert(Cv:code v=Yi)by(rewrite(YlT _ _ _ _ Here);exact(proj1 M)).
unfold child_msg_site,Ybl in Bind,Here;rewrite YapW in Bind,Here.
assert(Avoid:@YbOB F(strlit "child_message")).
{ intros vs p ls rt Look x y ex Code Bad;destruct(YKJ x vs p ls rt Look)as(-> &_).
exact(Yj1(Yh guestFn_child_message,x)Code ltac:(vm_compute;reflexivity)_ _ Bad ex eq_refl). }
destruct(Yd6X true _ _ _ _(strlit "cm")One(strlit "child_message")YapV launch_tail err Cv Avoid Here Bind)as(vs&b&ls&rt&val&mid&fin&Args&Look&R&Body&Launch&Tail&End).
rewrite Cv in Look;destruct(YKJ(dec_clock v)vs b ls rt Look)as(-> &gas&bank&Typed).
destruct(Yfde(set_locals ls(dec_clock v))mid ev rec gas bank val bs pl rows n bo arr tx log builder msg fence first Cv Fr(YkI v(set_locals ls(dec_clock v))ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Iv)Typed Body)as([m ->] &Im).
lazymatch type of Tail with evaluate(_,?u)=_=>set(site:=u)in*end.
assert(Cm:Ya site(strlit "cm")m)by(unfold site,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Cs:code site=Yi)by(rewrite(YlT _ _ _ _ Launch);exact(proj1 M)).
pose proof(YfR7 site fin m err Cs Cm Tail)as Same.
apply(YkI fin t ev rec bs pl rows n bo arr tx log builder msg fence first(eq_trans Exit End)).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&B&_).
exact(YdeS site fin ev rec bs pl rows n bo arr tx log builder msg fence first Same D B(YkI mid site ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Im)).
Qed.
End QbHX.
Module QbHY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qbj Qac.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 Qmk Qj4 Qbb.
Import asm.
Import lemmas.
Import Q62 QqO Qbj Qk5 QbDx QbHV QbHX QfP.
Theorem Yfdg {F}(s t:state 64 F)ev rec err bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Yex s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ybl,s)=(Some(Exception evm_tag err),t) ->Yex t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr I Run;pose proof(proj1 I)as(Ev&Cur& (empty&Empty) &Placed).
destruct(YfR4 s t ev empty err(proj1 M)Ev Empty Run)as(u&last&branch&Cases&At&Branch&End&Gl&Mem).
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:Yex u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ apply(YfQr s u ev rec bs pl rows n bo arr tx log builder msg fence first Fr Gl);[now rewrite(proj2 Mu),(proj2 M)|exact(Qbj.reached_byte_order _ _ _ _ At)| |exact I].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Ykh List.In]in*;tauto. }
apply(YkI last t ev rec bs pl rows n bo arr tx log builder msg fence first End).
destruct Cases as[->| ->].
- exact(Yfdd u last ev rec err bs pl rows n bo arr tx log builder msg fence first Mu Fr Iu Branch).
- exact(Yfdf u last ev rec err bs pl rows n bo arr tx log builder msg fence first Mu Fr Iu Branch).
Qed.
End QbHY.
Module QbHZ.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QT QJ.
Open Scope N_scope.
Local Opaque evaluate.
Import Qab Qaq QU QIL QaO Qbe Q0h QfP.
Section exceptional.
Context {F:Type}(root:prog 64)(start:state 64 F)(P Q:state 64 F->Prop)(key:mlstring)(w:word 64).
Variable transfer:forall x y,Yj y=Yj x ->P x ->P y.
Variable exit_frame:forall x y,Yj y=Yj x ->Q x ->Q y.
Variables(leaf:prog 64->bool)(allow:funname->bool).
Hypothesis normal:forall p,fallthrough_check leaf allow p=true ->keeps_operand_on_descent key leaf p=true ->forall x t,reached root start p x ->P x ->Ya x key w ->evaluate(p,x)=(None,t) ->P t.
Hypothesis calls:forall site f args,allow f=true ->YN site f args ->YdEz root start P key w site f args.
Hypothesis leaves:forall q,leaf q=true ->forall x t err,reached root start q x ->P x ->Ya x key w ->evaluate(q,x)=(Some(Exception evm_tag err),t) ->Q t.
Hypothesis throws:forall site f args,allow f=true ->YN site f args ->forall x b ls rt err t,reached root start site x ->P x ->Ya x key w ->QJ.entry_call x f args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(Exception evm_tag err),t) ->Q t.
Theorem Yfdh p:fallthrough_check leaf allow p=true ->keeps_operand_on_descent key leaf p=true ->forall x t err,reached root start p x ->P x ->Ya x key w ->evaluate(p,x)=(Some(Exception evm_tag err),t) ->Q t.
Proof.
induction p;cbn[fallthrough_check keeps_operand_on_descent];lazymatch goal with|-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:H;[intros _ _ x t err R Px Key E;exact(leaves q H x t err R Px Key E)|]end;try discriminate.
- intros Check Keep x t err R Px Key E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval x e)as[v|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:S in E;[apply bool_decide_spec in S|discriminate].
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st)in E end.
destruct(evaluate(p,en))as[r z]eqn:B in E;injection E as -> <-.
eapply(exit_frame z);[reflexivity|];apply andb_true_iff in Keep as[No Sh];eapply(IHp Check Sh en z err);[eapply reached_child;[exact R|eapply dec_run;eassumption]|exact(transfer x en eq_refl Px)|apply Yat;[apply YdEy;exact No|exact Key]|exact B].
- intros Check Keep x t err R Px Key E;apply andb_true_iff in Check as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,x))as[[r|]z]eqn:L in E;apply andb_true_iff in Keep as[Frame AB];apply andb_true_iff in AB as[KA KB].
{ injection E as -> <-;exact(IHp1 A KA x z err(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))Px Key L). }
apply(IHp2 B KB z t err);[exact(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ L))|apply(normal p1 A KA x z);[eapply reached_child;[exact R|constructor]|exact Px|exact Key|exact L]|unfold Ya;rewrite(Ybf key p1 Frame x z None L Logic.I);exact Key|exact E].
- intros Check Keep x t err R Px Key E;apply andb_true_iff in Check as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[[[cond]| |]|]eqn:V in E;try discriminate.
apply andb_true_iff in Keep as[KA KB];pose proof(branch_run e p1 p2 x cond V)as Path;destruct(negb _)in E,Path;[exact(IHp1 A KA x t err(reached_child _ _ _ _ _ _ R Path)Px Key E)|exact(IHp2 B KB x t err(reached_child _ _ _ _ _ _ R Path)Px Key E)].
- destruct o as[[dst handler]|];try discriminate;destruct dst,handler;try discriminate.
intros Check Keep x t err R Px Key E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|discriminate].
destruct(clock x=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:B in E;[destruct r|];try discriminate.
{ destruct(negb _)in E;discriminate. }
injection E as -> -> <-.
eapply(exit_frame z);[reflexivity|];lazymatch type of R with reached _ _ ?site _=>eapply(throws site _ _ Check(conj eq_refl eq_refl)x b ls rt err z R Px Key)end;[exists vs;auto|exact B].
- intros Check Keep x t err R Px Key E;apply andb_true_iff in Check as[Allow Check].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|discriminate];destruct(clock x=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:B in E;[destruct r|];try discriminate.
2:{ injection E as -> -> <-.
eapply(exit_frame z);[reflexivity|];lazymatch type of R with reached _ _ ?site _=>eapply(throws site _ _ Allow(conj eq_refl eq_refl)x b ls rt err z R Px Key)end;[exists vs;auto|exact B]. }
destruct(_&&_)%bool eqn:Sh in E;[apply andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T|discriminate].
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st)in E end;destruct(evaluate(p,en))as[o u]eqn:Body in E;injection E as -> <-.
lazymatch type of L with lookup_code _ ?f _=_=>lazymatch type of A with extra.OPT_MMAP _ ?args=_=>assert(Enter:QJ.entry_call x f args b ls rt)by(exists vs;auto)end end.
assert(At:reached root start p en)by(eapply reached_child;[exact R|eapply continuation_run;[exact Enter|exact B|exact S|exact T]]).
eapply(exit_frame u);[reflexivity|];apply andb_true_iff in Keep as[No Shd];apply(IHp Check Shd en u err At);[apply(transfer z en eq_refl)|apply Yat;[apply YdEy;exact No|exact Key]|exact Body].
lazymatch type of R with reached _ _ ?site _=>eapply(calls site _ _ Allow(conj eq_refl eq_refl)x b ls rt _ z R Px Key)end;[exists vs;auto|exact B].
Qed.
End exceptional.
End QbHZ.
Module QbHa.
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
Import QT QN.
Open Scope N_scope.
Import QQ Qao Qa3 Qoa Qa6 QJ QaM Qaj Qak.
Import alignment.
Import QG QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qau Qa8.
Import Qab Qaj QLu QaM QIL Qb9 QHF QCI.
Import Qoa Q0h Qbc QQ Qa6 Qajw QbHJ QfP Q2k.
Lemma Yfdi {F}(x t:state 64 F)f args b ls rt err:mapped x ->remaining_setup_call f=true ->QJ.entry_call x f args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(Exception evm_tag err),t) ->Yx t=Yx x.
Proof.
intros M Allow Entry Run.
pose proof Entry as(vs&_&L&_).
set(en:=set_locals ls(dec_clock x))in*.
assert(Quiet:YeZ f=true ->False).
{ intro Q;exact(Yj1(b,en) (proj1 M) (Ysy x f args b ls rt(proj1 M)Entry Q)_ _ Run err eq_refl). }
apply andb_true_iff in Allow as[Allow NotExt];apply andb_true_iff in Allow as[Allowed Exclude].
apply orb_true_iff in Allowed as[Named|Read].
2:{ rewrite(proj1 M)in L;exact(Yb3 12 f Read vs b ls rt L en t _(proj1 M)Run). }
unfold YdEB in Named;apply Ym0 in Named;destruct Named as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];try discriminate Exclude;try discriminate NotExt;try solve[exfalso;apply Quiet;vm_compute;reflexivity].
assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
exact(YbNh en t _ err(proj1 M)Run).
Qed.
Lemma Yfdj {F}(x t:state 64 F)q err:mapped x ->buffer_setup_leaf q=true ->evaluate(q,x)=(Some(Exception evm_tag err),t) ->Yx t=Yx x.
Proof.
intros M Allow Run;apply orb_true_iff in Allow as[Store|Read].
- destruct q;try discriminate Store;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
repeat match type of Run with context[match ?v with _=>_ end]=>destruct v;try discriminate Run end.
- exact(YdD _(Yb3 5)q Read x t _(proj1 M)Run).
Qed.
End QbHa.
Module QbHb.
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
Import lemmas.
Import alignment.
Import asm.
Import SourceSemantics Parameters.
Import Qai Qaa QN QT QJ Qaf QaM Qc7.
Import QU ProtectedGlobal.
Import QG QQ Qaj QY Qgy QaX Qad Qac Qah QaT Qan Qhf QbY Qab Qau Qfw Qa8 Qa9 Qao Qa3 Qoa Qa6 QLu Qjy Qly QIL QCI Q0h QbE QdS Qajv.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q8r.
Import ProtectedGlobal Qau Qa8.
Import Qab Qaj QLu Qjy QaM QIL Qly.
Import Qa6 QCI Q0h Q8h QIc Qajx Qajv QdS QbE Qh1 QakD Qajw QbHA QbHC QbHJ QbHB QbFc QbHZ QbHa QfP.
Theorem Yfdk {scope:prog 64} input ctxt s0 k sys dispatch op s t err lower ev rec root bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope dispatch ->reached scope dispatch(Ypv op)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx -> (op=244 \/op=250) ->YH ev ->w2n rec+104<=w2n ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let name:=Yhu op in let P:=fun u=>YfdD u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->Yae s ev ->Ya s name(ev+n2w 240)%w -> (forall x y ex,reached(Yot op)s(price_and_warm name(YdFQ op))x ->P x/\Yae x ev ->Ya x name(ev+n2w 240)%w ->evaluate(price_and_warm name(YdFQ op),x)=(Some(Exception evm_tag ex),y) ->P y/\Yae y ev) ->evaluate(Yot op,s)=(Some(Exception evm_tag err),t) ->P t/\Yae t ev.
Proof.
intros D start main Sys Active Parent U Saved Time Floor Order Op Fr Gap Root Geo name P Ps Buf Key Price Run.
assert(Mstart:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _ Mstart Sys)Active)Parent)as M.
assert(Origins:YdUF scope dispatch(Yot op)s).
{ intros q x f args b ls rt At Here Enter;eapply reached_trans;[exact Parent|exact(Y7m YgC(Ypv op)s q x f args b ls rt At Here Enter)]. }
set(J:=fun u=>P u/\Yae u ev).
assert(Same:forall x y:state 64 _,Yj y=Yj x ->J x ->J y).
{ intros x y E(Px&B);split;[apply(YfdE x y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)|exact Px]|exact(Yee x y ev(f_equal(@Yx _)E)B)]. }
pose proof(YfdH op s ev rec root bs pl rows n bo arr tx log builder msg fence first)as Leaf.
pose proof(YfdQ op s ev rec root bs pl rows n bo arr tx log builder msg fence first Op M Fr Gap Root Geo)as Call.
destruct(buffer_warm_sites op Op)as(_&Keeps&_);destruct(remaining_setup_checks op Op)as(Checked&Tail).
assert(Data:forall(x y:state 64 _)p r,J x ->evaluate(p,x)=(r,y) ->Yx y=Yx x ->J y).
{ intros a b p r(Pa&Ba)E Eq;destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
split;[exact(YfdE a b ev rec root bs pl rows n bo arr tx log builder msg fence first Eq Dom Byte Pa)|exact(Yee a b ev Eq Ba)]. }
refine(Yfdh(Yot op)s J J(Yhu op)(ev+n2w 240)%w Same Same(buffer_warm_leaf op)remaining_setup_call _ _ _ _ _ Checked Keeps s t err(reached_root _ _) (conj Ps Buf)Key Run).
- apply(YdF0(Yot op)s J(Yhu op)(ev+n2w 240)%w Same(buffer_warm_leaf op)remaining_setup_call).
+intros q Allow x y R(Px&B)Word E;destruct(buffer_warm_leaf_cases _ _ Allow)as[L|[Orig|Priced]].
*exact(Leaf q M Fr Root Geo L x y R(conj Px B)E).
*subst q;split;[exact(YfZd x y(Yhu op)ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M R)Fr Root Px Word E)|exact(Ydd7 x y(Yhu op)ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M R)Fr Root(proj1 Px)Word E B)].
*subst q;destruct(proj2 Px)as(Ix&Handles).
pose proof(Ydd5 op Op)as Hb;rewrite Hb in R,E.
assert(Room:w2n(ev+n2w 240)%w=w2n ev+240)by(rewrite Yo;[reflexivity|pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia]).
destruct(YfdC input ctxt s0 k sys dispatch(Yot op)s x y lower(Yhu op)(Ydd4 op)(ev+n2w 240)%w ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Active M Origins U Saved Time Floor Order Fr Root Geo Handles R(proj1 Px)Ix Word ltac:(change(w2n Yy)with scratchStart;pose proof(proj1 Fr);lia)ltac:(pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia)E)as(u&last&At&Pu&Bu&Iu&Hu&Rest&Eq).
apply(Same last y Eq);exact(YdE8(Yot op)s J Same buffer_setup_leaf remaining_setup_call(fun q C=>Leaf q M Fr Root Geo C)Call _ Tail u last At(conj(conj Pu(conj Iu Hu))(Bu B))Rest).
+intros site f args Allow Here x b ls rt rv y R Px _ Enter E;exact(Call site f args Allow Here x b ls rt rv y R Px Enter E).
- intros site f args Allow Here x b ls rt rv y R Px _ Enter E;exact(Call site f args Allow Here x b ls rt rv y R Px Enter E).
- intros q Allow x y ex R Jx Word E;destruct(buffer_warm_leaf_cases _ _ Allow)as[L|[Orig|Priced]].
+exact(Data x y _ _ Jx E(Yfdj x y q ex(path_mapped _ _ _ _ M R)L E)).
+subst q;exfalso;exact(Yj1(YdFO(Yhu op),x) (YJ _ _(proj1 M)_ _ R)ltac:(vm_compute;reflexivity)_ _ E ex eq_refl).
+subst q;exact(Price x y ex R Jx Word E).
- intros site f args Allow Here x b ls rt ex y R Jx Word Enter E.
exact(Data(set_locals ls(dec_clock x))y _ _(Same x(set_locals ls(dec_clock x))eq_refl Jx)E(Yfdi x y f args b ls rt ex(path_mapped _ _ _ _ M R)Allow Enter E)).
Qed.
End QbHb.
Module QbHc.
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
Import lemmas.
Import alignment.
Import asm.
Import SourceSemantics Parameters.
Import QN QT QJ QaM Qc7.
Import ProtectedGlobal.
Import QQ Qaj QaX QaT Qhf QbY Qab Qau Qfw Qa8 Qao Qa3 Qoa Qa6 QLu QIL QCI Q0h QDd Q0w.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QuM QAp QfP QaMc Q0w QbHa.
Lemma Yfdl {F} k sh fn args p(s t:state 64 F)err:evaluate(DecCall k sh fn args p,s)=(Some(Exception evm_tag err),t) ->clock s<>0.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _)as[[b[ls rt]]|];[|discriminate].
intros Z;rewrite Z in E;discriminate.
Qed.
Lemma Yfdm {F} f:f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" ->@YbOB F f.
Proof.
intros H vs p ls rt Look x y ex Code Bad.
assert(Quiet:evm_free YeZ p=true).
{ destruct H as[->| ->].
- assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjt,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fd in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look];vm_compute;reflexivity.
- assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fc in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look];vm_compute;reflexivity. }
exact(Yj1(p,x)Code Quiet _ _ Bad ex eq_refl).
Qed.
Lemma Yfdn {F}(s t:state 64 F)err:mapped s ->evaluate(YVj,s)=(Some(Exception evm_tag err),t) ->Yx t=Yx s.
Proof.
intros M Run;unfold YVj in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s _)as[[[w]| |]|]eqn:G in Run;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;discriminate Run].
assert(Avoid:@YEo F Q0w.delegated_warm).
{ intros a b ex Code E;exact(Yj1(Q0w.delegated_warm,a)Code eq_refl _ _ E ex eq_refl). }
pose proof(YcNL _ _ s t err(proj1 M)Avoid Run)as E.
change(evaluate(panLang.Call(Some(None,None))(strlit "charge_gas")[RField 2(Var Local(strlit "dl"))],s)=(Some(Exception evm_tag err),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|discriminate].
destruct(clock s=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:B in E;[destruct r|];try discriminate E.
{ destruct(negb _)in E;discriminate. }
injection E as -> -> <-.
exact(Yfdi s z(strlit "charge_gas") [RField 2(Var Local(strlit "dl"))]b ls rt err M eq_refl(ex_intro _ vs(conj A(conj L Tick)))B).
Qed.
End QbHc.
Module QbHd.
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
Import lemmas.
Import alignment.
Import asm.
Import SourceSemantics Parameters.
Import Qai QN QT QJ QaM Qc7.
Import QU QaS ProtectedGlobal.
Import QG QQ Qak Qaj QY Qgy QaX Qad Qac Qah QaT Qan Qhf QbY Qab Qau Qfw Qa8 Qa9 Qao Qa3 Qoa Qa6 QLu Qp6 QIL QCI Q0h QDd Q3X Qbe Q0w Qaji Qajn QbE QdS Qajr Qgo QEa Q8R Qajv.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaje QbH6 QbH8 QaS Qh1 QbH5 Qabz QbHc QbHB QfP.
Theorem Yfdo {scope:prog 64} input ctxt s0 k sys dispatch anchor origin s t err lower name rest orig ev rec root bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope dispatch ->mapped origin ->YdUF scope dispatch anchor origin ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let P:=fun u=>Ygh u ev rec root bs pl rows n bo arr tx log builder msg fence first in let Ready:=fun u=>Yd7 u bs pl rows n bo arr tx log builder msg fence first in ordered_message_handles s bs msg ->reached anchor origin(price_and_warm name rest)s ->P s ->Ready s ->Ya s name orig ->w2n Yy<=w2n orig ->w2n orig+20<=dimword 64 ->evaluate(price_and_warm name rest,s)=(Some(Exception evm_tag err),t) -> (YfdD t ev rec root bs pl rows n bo arr tx log builder msg fence first/\ (Yae s ev ->Yae t ev)) \/exists u last key,reached anchor origin rest u/\P u/\(Yae s ev ->Yae u ev) /\Ready u/\ordered_message_handles u bs msg/\Ya u(strlit "code_address")key/\Yem u bs tx key/\evaluate(rest,u)=(Some(Exception evm_tag err),last) /\Yj t=Yj last.
Proof.
intros D start main Sys Active M Origins U Saved Time Floor Order Fr Root Geo P Ready Handles At Live Ix Original High Fit Run.
assert(Mstart:mapped start).
{ split.
- exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D).
- exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D). }
pose proof(path_mapped _ _ _ _ M At)as Ms.
unfold price_and_warm in At,Run.
destruct(Yd6W _ _ _ _ _ _ _ _ _ _(proj1 Ms) (Yfdm _(or_introl eq_refl))At Run)as(vs&b&ls&rt&val&z&last&Args&L&CallAt&Call&BodyAt&Body&Exit).
set(en:=set_locals ls(dec_clock s))in*.
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjt,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fd L)as ->.
assert(RealPrice:reached scope dispatch Yjt en).
{ apply(Origins _ _(strlit "calculate_delegation_cost") [Var Local name]Yjt ls rt At(conj eq_refl eq_refl));exists vs;split;[exact Args|split;[exact L|exact(Yfdl _ _ _ _ _ _ _ _ Run)]]. }
assert(Same:forall x y:state 64 _,Yj y=Yj x ->P x ->P y).
{ intros x y E;apply(Yo0 x y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
assert(Aen:Ya en(strlit "addr")orig).
{ cbn[extra.OPT_MMAP eval]in Args;rewrite Original in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 Ms),Fd in L;destruct(_&&_)%bool in L;[injection L as<- <-|discriminate L];reflexivity. }
assert(PriceEntry:forall pc l sh v z,QJ.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]pc l sh ->evaluate(pc,set_locals l(dec_clock en))=(Some(panSem.Return v),z) ->P z/\(Yae s ev ->Yae z ev) /\ordered_message_handles z bs msg/\YaK(w2n msg+176)(globals z)).
{ intros pc l sh v y Entry E;pose proof Entry as(ws&Arg&Look&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms:code en=Yi)Fc Look)as ->.
assert(R:reached anchor origin(Yh guestFn_ext_code_of)(set_locals l(dec_clock en)))by(eapply reached_child;[exact CallAt|eapply bound_run;exact Entry]).
cbn[extra.OPT_MMAP eval]in Arg;rewrite Aen in Arg;injection Arg as<-.
unfold lookup_code in Look;rewrite(proj1 Ms:code en=Yi),Fc in Look;destruct(_&&_)%bool in Look;[injection Look as Loc _|discriminate Look].
assert(Arg0:Ya(set_locals l(dec_clock en))(strlit "addr")orig)by(subst l;reflexivity).
destruct(Yfd6 input ctxt s0 k sys dispatch(set_locals l(dec_clock en))y orig v ev rec root lower bs pl rows n bo arr tx log builder msg fence first D Sys Active ltac:(eapply reached_child;[exact RealPrice|eapply bound_run;exact Entry])U Saved Time Floor(Yi1 s(set_locals l(dec_clock en))_ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)Order Arg0(or_introl(conj High Fit))Fr Root ltac:(destruct Geo as[->|G];lia) (Same s(set_locals l(dec_clock en))eq_refl Live)Handles E)as(Py&Hy&By).
split;[exact Py|split;[exact By|split;[exact Hy|]]].
destruct Py as(_&_&_&_&a&b& (h&old&fresh&warm&H&Al&Lim&Bs&Tx&Fence&Msg&First&_) &_);exists h;split;[exact H|lia]. }
assert(Inner:forall pc l sh v z,QJ.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]pc l sh ->evaluate(pc,set_locals l(dec_clock en))=(Some(panSem.Return v),z) ->P z)by(intros;apply(proj1(PriceEntry _ _ _ _ _ H H0))).
assert(Hz:ordered_message_handles z bs msg)by(apply(Yfd7 en z bs msg val Ms Call);intros pc l sh v y Entry E;exact(proj2(proj2(PriceEntry pc l sh v y Entry E)))).
pose proof(YdFC en z ev rec root bs pl rows n bo arr tx log builder msg fence first val Ms Fr Root(Same s en eq_refl Live)Call Inner)as Pz.
pose proof(YdFJ en z ev rec root bs pl rows n bo arr tx log builder msg fence first val Ms Fr Root(Same s en eq_refl Live)Call Inner)as Placed.
destruct(Ydcw input ctxt s0 k sys en z lower orig val bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Active RealPrice)U Saved Time Floor(Yi1 s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)Order Aen High Fit Call)as(Iz&Pr).
lazymatch type of Body with evaluate(_,?st)=_=>set(mid:=st)in*end.
assert(Dl:FLOOKUP(locals mid)(strlit "dl")=Some val)by(unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold after_price in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body.
destruct(eval mid(RField 1(Var Local(strlit "dl"))))as[YbpA|]eqn:Addr in Body;[|discriminate Body].
destruct(bool_decide _)eqn:Sh in Body;[apply bool_decide_spec in Sh|discriminate Body].
lazymatch type of Body with context[evaluate(_,?st)]=>set(g:=st)in*end.
destruct(evaluate(Seq YVj rest,g))as[r out]eqn:Tail in Body;injection Body as E1 E2;subst r last.
assert(G:reached anchor origin(Seq YVj rest)g)by(eapply reached_child;[exact BodyAt|apply dec_run;assumption]).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail;destruct(evaluate(YVj,g))as[[res|]u]eqn:Gate in Tail.
{ injection Tail as -> <-;left.
pose proof(Yfdn g u err(path_mapped _ _ _ _ M G)Gate)as Mg.
destruct(evaluate_invariants _ _ _ _ Gate)as(Dg&_&Bg&_).
assert(Eout:Yj t=Yj u)by exact Exit.
assert(Data:Yx t=Yx z)by(exact(eq_trans(f_equal(@Yx _)Eout)Mg)).
split.
- exact(YfdE z t ev rec root bs pl rows n bo arr tx log builder msg fence first Data(eq_trans(f_equal(@memaddrs _ _)Eout)Dg) (eq_trans(f_equal(@be _ _)Eout)Bg) (conj Pz(conj Iz Hz))).
- intros Buf;apply(Yee z t ev Data).
apply(Ydcp en z ev val Ms Fr Call);intros pc l sh v y Entry E;destruct(PriceEntry pc l sh v y Entry E)as(Py&By&_);destruct(proj1 Py)as(h&fp&sp& (Hp&_) &_&Hi&_);split;[exact(By Buf)|exists h;exact(conj Hp Hi)]. }
right.
assert(Project:forall key fee,val=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key).
{ intros key fee R;cbn[eval]in Addr;rewrite Dl,R in Addr;injection Addr as<-;apply YaT. }
destruct(Ydd2 g u ev rec root bs pl rows n bo arr tx log builder msg fence first val(path_mapped _ _ _ _ M G)Fr Root Geo(Same z g eq_refl Pz) (Yi1 z g _ _ _ _ _ _ _ _ _ _ _ _ Iz eq_refl eq_refl eq_refl) (Ydcr z g _ _ _ Pr eq_refl eq_refl eq_refl) (YXg z g ev val eq_refl Placed)Dl Project Gate)as(Iu& (flag&key&fee&Form&Ku) &Loc).
assert(Kg:Ya g(strlit "code_address")key).
{ cbn[eval]in Addr;rewrite Dl,Form in Addr;injection Addr as<-;apply YaT. }
exists u,out,key;split;[eapply reached_child;[exact G|apply seq_right_run;exact Gate]|split].
- exact(YdFM g u ev rec root bs pl rows n bo arr tx log builder msg fence first val(path_mapped _ _ _ _ M G)Fr Root Geo(Same z g eq_refl Pz) (YXg z g ev val eq_refl Placed)Dl Project Gate).
- split.
+intros Buf;apply(YdcV g u ev rec root bs pl rows n bo arr tx log builder msg fence first val(path_mapped _ _ _ _ M G)Fr Root Geo(Same z g eq_refl Pz) (YXg z g ev val eq_refl Placed)Dl Project Gate).
apply(Ydcp en z ev val Ms Fr Call);intros pc l sh v y Entry E;destruct(PriceEntry pc l sh v y Entry E)as(Py&By&_);destruct(proj1 Py)as(h&fp&sp& (Hp&_) &_&Hi&_);split;[exact(By Buf)|exists h;exact(conj Hp Hi)].
+split;[exact Iu|split;[|split;[unfold Ya;now rewrite Loc|exact(conj Ku(conj Tail Exit))]]].
exact(YfdA g u ev rec root bs pl rows n bo arr tx log builder msg fence first val(path_mapped _ _ _ _ M G)Fr Root Geo(Same z g eq_refl Pz)Hz(YXg z g ev val eq_refl Placed)Dl Project Gate).
Qed.
End QbHd.
Module QbHe.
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
Import lemmas.
Import alignment.
Import asm.
Import SourceSemantics Parameters.
Import Qai QN QT QJ QaM Qc7.
Import QU ProtectedGlobal.
Import QG QQ QY Qgy QaX Qad Qac Qah QaT Qan Qhf QbY Qab Qau Qfw Qa8 Qa9 Qao Qa3 Qoa Qa6 QLu Qp6 QIL QCI Q0h QbE Qgo QEa Qajv.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q8r Qaje Qh1 QbH5 Qabz QbHc QbHB QfP QbHd.
Theorem Yfdp {scope:prog 64} input ctxt s0 k sys dispatch anchor origin s t err lower name rest orig ev rec root bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope dispatch ->mapped origin ->YdUF scope dispatch anchor origin ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let P:=fun u=>Ygh u ev rec root bs pl rows n bo arr tx log builder msg fence first in let Ready:=fun u=>Yd7 u bs pl rows n bo arr tx log builder msg fence first in ordered_message_handles s bs msg ->reached anchor origin(price_and_warm name(Ydd3 rest))s ->P s ->Ready s ->Ya s name orig ->w2n Yy<=w2n orig ->w2n orig+20<=dimword 64 ->evaluate(price_and_warm name(Ydd3 rest),s)=(Some(Exception evm_tag err),t) -> (YfdD t ev rec root bs pl rows n bo arr tx log builder msg fence first/\ (Yae s ev ->Yae t ev)) \/exists u last,reached anchor origin rest u/\P u/\(Yae s ev ->Yae u ev) /\Ready u/\ordered_message_handles u bs msg/\evaluate(rest,u)=(Some(Exception evm_tag err),last) /\Yj t=Yj last.
Proof.
intros D start main Sys Active M Origins U Saved Time Floor Order Fr Root Geo P Ready Handles Site Live Ix Original High Fit Run.
destruct(Yfdo input ctxt s0 k sys dispatch anchor origin s t err lower name(Ydd3 rest)orig ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Active M Origins U Saved Time Floor Order Fr Root Geo Handles Site Live Ix Original High Fit Run)as[Early|(u&last&key&Bind&Pu&Bu&Iu&Hu&Key&Mode&Body&Exit)];[left;exact Early|right].
unfold Ydd3 in Bind,Body.
destruct(Yd6W _ _ _ _ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ M Bind)) (Yfdm _(or_intror eq_refl))Bind Body)as(vs&b&ls&rt&val&z&fin&Args&L&At&Call&RestAt&Tail&E).
assert(Mstart:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ M Bind)as Mu.
assert(Real:reached scope dispatch b(set_locals ls(dec_clock u))).
{ apply(Origins _ _(strlit "ext_code_of")[Var Local(strlit "code_address")]b ls rt Bind(conj eq_refl eq_refl));exists vs;split;[exact Args|split;[exact L|exact(Yfdl _ _ _ _ _ _ _ _ Body)]]. }
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Yfd6 input ctxt s0 k sys dispatch en z key val ev rec root lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Real U Saved Time Floor(Yi1 u en _ _ _ _ _ _ _ _ _ _ _ _ Iu eq_refl eq_refl eq_refl)Order eq_refl(YB4 u en _ _ _ Mode eq_refl eq_refl eq_refl)Fr Root ltac:(destruct Geo as[->|G];lia) (Yo0 u en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Pu)Hu Call)as(Pz&Hz&Bz).
pose proof(Ydbv input ctxt s0 k sys en z lower key val bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Active Real)U Saved Time Floor(Yi1 u en _ _ _ _ _ _ _ _ _ _ _ _ Iu eq_refl eq_refl eq_refl)Order eq_refl(YB4 u en _ _ _ Mode eq_refl eq_refl eq_refl)Call)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in*end.
exists v,fin;split;[exact RestAt|split;[exact(Yo0 z v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Pz)|split;[intros Buf;exact(Bz(Bu Buf))|split;[exact(Yi1 z v _ _ _ _ _ _ _ _ _ _ _ _ Iz eq_refl eq_refl eq_refl)|split;[exact Hz|split;[exact Tail|rewrite Exit,E;reflexivity]]]]]].
Qed.
End QbHe.
Module QbHf.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QT QJ.
Open Scope N_scope.
Local Opaque evaluate.
Import Qab Qaq QIL Q0h QfP.
Section exceptional.
Context {F:Type}(root:prog 64)(start:state 64 F)(P Q:state 64 F->Prop).
Variable transfer:forall x y,Yj y=Yj x ->P x ->P y.
Variable exit_frame:forall x y,Yj y=Yj x ->Q x ->Q y.
Variables(leaf:prog 64->bool)(allow:funname->bool).
Hypothesis normal:forall p,fallthrough_check leaf allow p=true ->forall x t,reached root start p x ->P x ->evaluate(p,x)=(None,t) ->P t.
Hypothesis calls:forall site f args,allow f=true ->YN site f args ->YdE7 root start P site f args.
Hypothesis leaves:forall q,leaf q=true ->forall x t err,reached root start q x ->P x ->evaluate(q,x)=(Some(Exception evm_tag err),t) ->Q t.
Hypothesis throws:forall site f args,allow f=true ->YN site f args ->forall x b ls rt err t,reached root start site x ->P x ->QJ.entry_call x f args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(Exception evm_tag err),t) ->Q t.
Theorem Yfdq p:fallthrough_check leaf allow p=true ->forall x t err,reached root start p x ->P x ->evaluate(p,x)=(Some(Exception evm_tag err),t) ->Q t.
Proof.
induction p;cbn[fallthrough_check];lazymatch goal with|-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:H;[intros _ x t err R Px E;exact(leaves q H x t err R Px E)|]end;try discriminate.
- intros Check x t err R Px E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval x e)as[v|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:S in E;[apply bool_decide_spec in S|discriminate].
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st)in E end.
destruct(evaluate(p,en))as[r z]eqn:B in E;injection E as -> <-.
eapply(exit_frame z);[reflexivity|];eapply(IHp Check en z err);[eapply reached_child;[exact R|eapply dec_run;eassumption]|exact(transfer x en eq_refl Px)|exact B].
- intros Check x t err R Px E;apply andb_true_iff in Check as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,x))as[[r|]z]eqn:L in E.
{ injection E as -> <-;exact(IHp1 A x z err(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))Px L). }
apply(IHp2 B z t err);[exact(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ L))|apply(normal p1 A x z);[eapply reached_child;[exact R|constructor]|exact Px|exact L]|exact E].
- intros Check x t err R Px E;apply andb_true_iff in Check as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[[[cond]| |]|]eqn:V in E;try discriminate.
pose proof(branch_run e p1 p2 x cond V)as Path;destruct(negb _)in E,Path;[exact(IHp1 A x t err(reached_child _ _ _ _ _ _ R Path)Px E)|exact(IHp2 B x t err(reached_child _ _ _ _ _ _ R Path)Px E)].
- destruct o as[[dst handler]|];try discriminate;destruct dst,handler;try discriminate.
intros Check x t err R Px E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|discriminate].
destruct(clock x=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:B in E;[destruct r|];try discriminate.
{ destruct(negb _)in E;discriminate. }
injection E as -> -> <-.
eapply(exit_frame z);[reflexivity|];lazymatch type of R with reached _ _ ?site _=>eapply(throws site _ _ Check(conj eq_refl eq_refl)x b ls rt err z R Px)end;[exists vs;auto|exact B].
- intros Check x t err R Px E;apply andb_true_iff in Check as[Allow Check].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|discriminate];destruct(clock x=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:B in E;[destruct r|];try discriminate.
2:{ injection E as -> -> <-.
eapply(exit_frame z);[reflexivity|];lazymatch type of R with reached _ _ ?site _=>eapply(throws site _ _ Allow(conj eq_refl eq_refl)x b ls rt err z R Px)end;[exists vs;auto|exact B]. }
destruct(_&&_)%bool eqn:Sh in E;[apply andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T|discriminate].
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st)in E end;destruct(evaluate(p,en))as[o u]eqn:Body in E;injection E as -> <-.
lazymatch type of L with lookup_code _ ?f _=_=>lazymatch type of A with extra.OPT_MMAP _ ?args=_=>assert(Enter:QJ.entry_call x f args b ls rt)by(exists vs;auto)end end.
assert(At:reached root start p en)by(eapply reached_child;[exact R|eapply continuation_run;[exact Enter|exact B|exact S|exact T]]).
eapply(exit_frame u);[reflexivity|];apply(IHp Check en u err At);[apply(transfer z en eq_refl)|exact Body].
lazymatch type of R with reached _ _ ?site _=>eapply(calls site _ _ Allow(conj eq_refl eq_refl)x b ls rt _ z R Px)end;[exists vs;auto|exact B].
Qed.
End exceptional.
End QbHf.
Module QbHg.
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
Import lemmas.
Import alignment.
Import asm.
Import SourceSemantics Parameters.
Import Qai Qaa QN QT QJ QaM Qc7.
Import QU ProtectedGlobal.
Import QG QQ Qaj QY Qgy QaX Qad Qac Qah QaT Qan Qhf QbY Qab Qau Qfw Qa8 Qa9 Qao Qa3 Qoa Qa6 QLu Qjy Qly QIL QCI Q0h QbE QdS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q8r.
Import ProtectedGlobal Qau Qa8.
Import Qab Qaj QLu Qjy QaM QIL Qly.
Import Qa6 QCI Q0h QdS QbE Qh1 QakD Qajw QbHC QbHJ QbHB QbHZ QbHa QfP QbHb QbHe QbHf.
Theorem Yfdr {scope:prog 64} input ctxt s0 k sys dispatch op s t err lower ev rec root bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope dispatch ->reached scope dispatch(Ypv op)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx -> (op=244 \/op=250) ->YH ev ->w2n rec+104<=w2n ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let name:=Yhu op in let P:=fun u=>YfdD u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->Yae s ev ->Ya s name(ev+n2w 240)%w ->evaluate(Yot op,s)=(Some(Exception evm_tag err),t) ->P t/\Yae t ev.
Proof.
intros D start main Sys Active Parent U Saved Time Floor Order Op Fr Gap Root Geo name P Ps Buf Key Run.
assert(Mstart:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _ Mstart Sys)Active)Parent)as M.
assert(Origins:YdUF scope dispatch(Yot op)s).
{ intros q x f args b ls rt At Here Enter;eapply reached_trans;[exact Parent|exact(Y7m YgC(Ypv op)s q x f args b ls rt At Here Enter)]. }
set(J:=fun u=>P u/\Yae u ev).
assert(Same:forall x y:state 64 _,Yj y=Yj x ->J x ->J y).
{ intros x y E(Px&B);split;[apply(YfdE x y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)|exact Px]|exact(Yee x y ev(f_equal(@Yx _)E)B)]. }
pose proof(YfdH op s ev rec root bs pl rows n bo arr tx log builder msg fence first)as Leaf.
pose proof(YfdQ op s ev rec root bs pl rows n bo arr tx log builder msg fence first Op M Fr Gap Root Geo)as Call.
destruct(buffer_warm_sites op Op)as(_&Keeps&_);destruct(remaining_setup_checks op Op)as(Checked&Tail).
assert(Data:forall(x y:state 64 _)p r,J x ->evaluate(p,x)=(r,y) ->Yx y=Yx x ->J y).
{ intros a b p r(Pa&Ba)E Eq;destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
split;[exact(YfdE a b ev rec root bs pl rows n bo arr tx log builder msg fence first Eq Dom Byte Pa)|exact(Yee a b ev Eq Ba)]. }
refine(Yfdk input ctxt s0 k sys dispatch op s t err lower ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Active Parent U Saved Time Floor Order Op Fr Gap Root Geo Ps Buf Key _ Run).
intros x y ex R(Px&B)Word E;destruct(proj2 Px)as(Ix&Handles).
pose proof(Ydd5 op Op)as Hb;rewrite Hb in R,E.
assert(Room:w2n(ev+n2w 240)%w=w2n ev+240)by(rewrite Yo;[reflexivity|pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia]).
destruct(Yfdp input ctxt s0 k sys dispatch(Yot op)s x y ex lower(Yhu op)(Ydd4 op)(ev+n2w 240)%w ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Active M Origins U Saved Time Floor Order Fr Root Geo Handles R(proj1 Px)Ix Word ltac:(change(w2n Yy)with scratchStart;pose proof(proj1 Fr);lia)ltac:(pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia)E)as[(Done&Frame)|(u&last&At&Pu&Bu&Iu&Hu&Rest&Eq)];[exact(conj Done(Frame B))|].
apply(Same last y Eq).
refine(Yfdq(Yot op)s J J Same Same buffer_setup_leaf remaining_setup_call(YdE8(Yot op)s J Same buffer_setup_leaf remaining_setup_call(fun q C=>Leaf q M Fr Root Geo C)Call)Call _ _ _ Tail u last ex At(conj(conj Pu(conj Iu Hu))(Bu B))Rest).
- intros q Allow a b rv Reach Ja Eval.
exact(Data a b _ _ Ja Eval(Yfdj a b q rv(path_mapped _ _ _ _ M Reach)Allow Eval)).
- intros site f args Allow Here a body ls rt rv b Reach Ja Enter Eval.
exact(Data(set_locals ls(dec_clock a))b _ _(Same a(set_locals ls(dec_clock a))eq_refl Ja)Eval(Yfdi a b f args body ls rt rv(path_mapped _ _ _ _ M Reach)Allow Enter Eval)).
Qed.
End QbHg.
Module QqA.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QG QQ QJ QaF Qci Qar QiP QT.
Open Scope N_scope.
Import Qai QbEM.
Theorem YvQ {F}(start s:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz s ->lower<=clock s ->YZ s.
Proof.
intros M B U Pairs Site Bound.
refine(Yli YfTY start s Yz lower dispatch_external dispatch_after_init eq_refl eq_refl _ _ _ M B U Pairs eq_refl Site Bound).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End QqA.
Module QbHh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QJ Qab FrameIterationWork QaF Qa4 QaR QaH Qbq Qb6 Qny QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaqz QaJ QkL Qai QcE Qcn.
Lemma Yfds {F}(start s:state 64 F)lower ev rec:code start=Yi ->YOf start ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz s ->lower<=clock s ->Ya7 s ev rec ->exists sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n rec.
Proof.
intros C Banks U P At Cut(_&Cur&_).
destruct(YeW _ _ _ _ start s dispatch_iteration_route C At)as(iter&I&R).
destruct(Ysz start iter C I)as(head&pre&H&Path&On&Iter);subst iter.
assert(Route:forall ds p(x:state 64 F)q y,follows_route ds p x q y ->clock y<=clock x).
{ induction ds as[|d rest IH];intros p x q y Run;[destruct Run as[_ ->];lia|].
destruct Run as(b&u&_&Edge&Tail);pose proof(YBD _ _ _ _ Edge);pose proof(IH _ _ _ _ Tail);lia. }
assert(Tick:lower+1<=clock pre).
{ pose proof(Route _ _ _ _ _ R)as Time;change(clock s<=clock pre-1)in Time.
destruct(Yfe pre On)as(w&_&_&Nz);lia. }
destruct(YcDK QG.entry_call start lower(lower+1)ltac:(lia)U P)as(U1&P1).
destruct(Banks lower U1 P1 head pre H Path On Tick)as(child&ptr&tail&root&stack& ((_&Prev&_) & (base&cap&top&_&_&Top&Bound&_) &_) &_).
pose proof(f_equal(@globals 64 F) (dispatch_route_frame _ _ R):globals s=globals pre)as G.
rewrite G,Prev in Cur;injection Cur as<-.
exists top;rewrite G;exact(conj Top Bound).
Qed.
End QbHh.
Module QbHi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QJ Qab FrameIterationWork QaF Qa4 QaR QaH Qbq Qb6 Qny QaX QbF.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QY Qaf QT Qaqz QqC QahV Q1U.
Local Abbreviation system_body:= (Yh guestFn_process_unchecked_system_transaction).
Theorem Yfdt {F}(start sys x:state 64 F):code start=Yi ->reached QG.entry_call start system_body sys ->reached system_body sys Yb9 x ->exists head,reached system_body sys driver head/\driver_prefix head x.
Proof.
intros C Base At;assert(All:forall p s,reached system_body sys p s -> (p=driver_sequence ->exists head,reached system_body sys driver head/\s=Yc9 head) /\ (p=Yb9 ->exists head,reached system_body sys driver head/\driver_prefix head s)).
{ intros p s Path;induction Path as[|p s q t Here IH Edge];[split;discriminate|split;intros ->].
- pose proof(YdCr YdCt start s t p driver_sequence(proj2 internal_driver_sites)C(reached_trans _ _ _ _ _ _ Base Here)Edge eq_refl)as P;rewrite sequence_parents in P;destruct P as[<-|[]].
exists s;split;[exact Here|];inversion Edge;subst;match goal with H:eval _ _=Some ?v|- _=>change(Some(ValWord(n2w 1))=Some v)in H;injection H as<-;reflexivity end.
- pose proof(YdCr YdCs start s t p Yb9(proj1 internal_driver_sites)C(reached_trans _ _ _ _ _ _ Base Here)Edge eq_refl)as P;rewrite loop_parents in P;destruct P as[<-|[<-|[]]].
+destruct(seq_child_cases _ _ _ _ _ Edge)as[(_& ->)|(Bad&_)];[|discriminate Bad].
destruct(proj1 IH eq_refl)as(head&H& ->);exists head;split;[exact H|constructor].
+destruct(proj2 IH eq_refl)as(head&H&Seen);exists head;split;[exact H|exact(YdCu head s t Seen Edge)]. }
exact(proj2(All _ _ At)eq_refl).
Qed.
Theorem Yfdu {F}(start sys x:state 64 F):code start=Yi ->reached QG.entry_call start system_body sys ->reached system_body sys YR x ->exists head pre,reached system_body sys driver head/\driver_prefix head pre/\Yan Yar pre=true/\x=dec_clock pre.
Proof.
intros C Base At;inversion At as[|p s q u Here Edge];subst.
pose proof(YdCr YdD0 start s x p YR(proj2 iteration_parent)C(reached_trans _ _ _ _ _ _ Base Here)Edge eq_refl)as P;rewrite(proj1 iteration_parent)in P;destruct P as[<-|[]].
destruct(Yfdt start sys s C Base Here)as(head&Begin&Prefix);inversion Edge;subst.
exists head,s;split;[exact Begin|split;[exact Prefix|split;[|reflexivity]]].
unfold Yan;match goal with G:eval s Yar=Some(ValWord ?w),NZ:?w<>_,Cl:clock s<>_|- _=>rewrite G;cbn[ValWord];destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|destruct(clock s=?0)eqn:Time;[apply N.eqb_eq in Time;contradiction|reflexivity]]end.
Qed.
Theorem Yfdv {F}(start sys head a:state 64 F):code start=Yi ->reached QG.entry_call start system_body sys ->reached system_body sys driver head ->reached driver head Yz a ->exists pre,driver_prefix head pre/\Yan Yar pre=true/\Yj a=Yj(dec_clock pre).
Proof.
intros C Base Hd At.
destruct(YdXe _ _ _ _ system_body start sys a dispatch_iteration_route ltac:(vm_compute;reflexivity)C Base(reached_trans _ _ _ _ _ _ Hd At))as(iter&I&R).
destruct(Yfdu start sys iter C Base I)as(h&pre&Visit&Past&On&Eq).
assert(h=head)by(exact(YXI sys h head(YJ _ _ C _ _ Base)Visit Hd)).
subst h iter;exists pre;exact(conj Past(conj On(dispatch_route_frame _ _ R))).
Qed.
End QbHi.
Module QbHj.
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
Import lemmas.
Import alignment.
Import asm.
Import SourceSemantics Parameters.
Import Qai QN QT QJ QaM Qc7.
Import QU ProtectedGlobal.
Import QG QQ QY Qgy QaX Qac Qah QaT Qan Qhf QbY Qab Qau Qfw Qa8 QcX Qj9 Qa9 QQf QAz Qao Qbm Qa3 Qoa Qa6 Qba Qbj QLu Qjy Qfo Qp6 QIL QCI Q0h QbE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qbj ProtectedGlobal Qau Qa8.
Import Qab QLu Qjy QaM Qp6 QIL.
Import Qa6 Q0h QbE.
Import QeY.
Import QaH FrameIterationWork.
Import QaR Qa4 Qbq QqO QY QbM QbHR QLT QCI Qfo QbHT QbHK Qyl QbHY QbHg.
Lemma Yfdw input ctxt s0 k sys head(op:word 8)lower ev rec tail root en last exn bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx -> (w2n op=244 \/w2n op=250) ->YjY ev rec tail ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->reached driver head(Ypv(w2n op))en ->Ya en(Yhu(w2n op))(ev+n2w 240)%w ->Ygh en ev rec root bs pl rows n bo arr tx log builder msg fence first ->Yae en ev ->Ye0 en bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ypv(w2n op),en)=(Some(Exception(strlit "EvmErr")exn),last) ->Yex last ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Sys Hd U P Cut Floor Order Call Geo Fr Place Site Key Ready Buf Ix Body.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hd Site)))as Me.
destruct(Yfdb(w2n op)en last exn Call Me Body)as[Early|(pre&g&mid&Prefix&Data&Reach&Quiet&Throw&End)].
- destruct(Yfdr input ctxt s0 k sys head(w2n op)en last exn lower ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Hd Site U P Cut Floor Order Call(proj1 Geo)(proj1(proj2 Geo))Fr Place(conj Ready Ix)Buf Key Early)as(((_&_&S&_) &I) &_);exact(conj S I).
- destruct(YfdR input ctxt s0 k sys head(w2n op)en pre lower ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Hd Site U P Cut Floor Order Call(proj1 Geo)(proj1(proj2 Geo))Fr Place(conj Ready Ix)Buf Key Prefix)as((Pre&Ipre) &Bpre).
assert(Dom:memaddrs g=memaddrs pre)by(rewrite(YbJ _ _ _ _ Reach),(proj1(evaluate_invariants _ _ _ _ Prefix));reflexivity).
assert(Byte:be g=be pre)by(rewrite(reached_byte_order _ _ _ _ Reach),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Prefix))));reflexivity).
pose proof(Yo0 pre g ev rec root bs pl rows n bo arr tx log builder msg fence first(eq_sym Data)Dom Byte Pre)as(_&_&Stack&_).
pose proof(lookup_handles_data pre g bs pl rows n bo arr tx log builder msg fence first Ipre(eq_sym Data)Dom Byte)as Ig.
exact(YkI mid last ev rec bs pl rows n bo arr tx log builder msg fence first End(Yfdg g mid ev rec exn bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ Me Reach) (proj1 Geo)(conj Stack Ig)Throw)).
Qed.
Theorem Yfdx input ctxt s0 k sys head(op:word 8)lower ev rec tail root en last exn bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx -> (w2n op=244 \/w2n op=250) ->YjY ev rec tail ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->reached driver head(Yh(Yax(w2n op)))en ->Ygh en ev rec root bs pl rows n bo arr tx log builder msg fence first ->Yae en ev ->Ye0 en bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh(Yax(w2n op)),en)=(Some(Exception(strlit "EvmErr")exn),last) ->Yex last ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Sys Hd U P Cut Floor Order Call Geo Fr Place Site Ready Buf Ix Body.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hd Site)))as Me.
pose proof Ready as(Ars&Ar&Stack&Links&ac&sk&G).
destruct(YfdZ(w2n op)en last ev rec tail root exn bs pl rows n bo arr tx log builder msg fence first ac sk ltac:(tauto)Me Ars Ar Geo Fr Place Stack(conj Buf Ix)Links G Body)as[(S&I)|(u&z&Reach&Eval&End&Key& (Bu&Iu) &Au&Cu&Su&Lu&Gu)].
- exact(conj S I).
- apply(YkI z last ev rec bs pl rows n bo arr tx log builder msg fence first End).
exact(Yfdw input ctxt s0 k sys head op lower ev rec tail root u z exn bs pl rows n bo arr tx log builder msg fence first D Sys Hd U P Cut Floor Order Call Geo Fr Place(reached_trans _ _ _ _ _ _ Site Reach)Key(conj Au(conj Cu(conj Su(conj Lu(ex_intro _ ac(ex_intro _ sk Gu))))))Bu Iu Eval).
Qed.
End QbHj.
Module QbHk.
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
Import lemmas.
Import alignment.
Import asm.
Import SourceSemantics Parameters.
Import Qai QN QT QJ QaM Qc7.
Import ProtectedGlobal.
Import QG QQ Qaj QY Qgy QaX Qac Qah QaT Qaw Qan Qhf QbY Qab Qau Qfw Qa8 Qa9 Qao Qap Qaz Qbm Qa3 Qoa Qa6 QLu Qp6 QIL QCI Q0h QdS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal Qau Qa8.
Import Qab Qaj QLu QaM Qp6 QIL.
Import Qa6 Q0h.
Import QeY.
Import QaH Qaz Qap QSx QgH QaF FrameIterationWork QdS.
Import QaR Qa4 Qbq QbHM QbF3 QbHN QqO QY QbM QLT QCI QqA Qaw QkL QbHh QbA6 QbHj QaG.
Theorem Yfdy input ctxt s0 k sys head a b(op:word 8)lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YOf start ->let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->reached driver head Yz a ->eval a Yaq=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->(w2n op=244 \/w2n op=250) ->Ye0 a bs pl rows n bo arr tx log builder msg fence first ->Yf6G bs pl rows n bo arr tx log builder msg fence first a ->Yder b bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Banks main Sys Hd U P Cut Floor Order At Fetch Step Bound Call Ix((ev&rec&acc&store&Fr&Lo&Gap&Stack&Memory) &v&r&_&_& (V&_) &Buf).
pose proof(proj1 Stack)as Ev;unfold YF in V,Ev;rewrite Ev in V;injection V as<-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hd At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(N.le_trans _ _ _ Bound(evaluate_clock _ _ _ _ Step))as Time.
pose proof(YvQ start a lower M(Qaw.Yac _ _ _ D)U P Site Time)as Arena.
destruct(Yfds start a lower ev rec(proj1 M)Banks U P Site Time Stack)as(top&Top&Below).
assert(Ready:Ygh a ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ split;[exact Arena|split].
- destruct Arena as(hp&fp&sp& (_&Fp&Sp) &_&_&_&Ord&_).
rewrite Sp in Top;injection Top as<-;exists fp,sp;auto.
- split;[exact Stack|split;[exact(proj2(proj2 Memory))|exists acc,store;exact Memory]]. }
assert(Sep:YjY ev rec[])by(split;[exact Fr|split;[exact Gap|intros f I;inversion I]]).
destruct(YfdT input ctxt s0 k sys head(w2n op)a b lower ev rec[]ev bs pl rows n bo arr tx log builder msg fence first D Sys Hd At U P Cut Floor Order Call Sep Fr(or_introl eq_refl)Fetch Ix Ready Buf Step)as[Done|[exn[z Fail]]];[exact Done|].
pose proof(YiG Yz a a b(n2w(w2n op)) (proj1 Ma) (reached_root _ _)Fetch Step)as Ds.
destruct(YfXW Yz a(YaY a(n2w(w2n op)))z(w2n op)exn Call(proj1 Ma)eq_refl Ds Fail)as(en&last&Hen&Entry&Body&End).
pose proof(f_equal(@Yx _)Entry:Yx en=Yx a)as Data.
pose proof(Yfdx input ctxt s0 k sys head op lower ev rec[]ev en last exn bs pl rows n bo arr tx log builder msg fence first D Sys Hd U P Cut Floor Order Call Sep Fr(or_introl eq_refl) (reached_trans _ _ _ _ _ _ At Hen) (Yo0 a en ev rec ev bs pl rows n bo arr tx log builder msg fence first Data(f_equal(@memaddrs _ _)Entry)(f_equal(@be _ _)Entry)Ready) (Yee a en ev Data Buf) (YMG a en bs pl rows n bo arr tx log builder msg fence first Entry Ix)Body)as Thrown.
destruct(YaB YE Yz a)as(j&W).
destruct(Yg2 a b(n2w(w2n op))j(proj1 Ma)Fetch Step W)as(z' &cost&Price& [(val&Run' &_)|(err&h&Run' &Catch&_)]).
- rewrite Fail in Run';discriminate Run'.
- rewrite Fail in Run';injection Run' as<- <-.
refine(YfdU a z b exn bs pl rows n bo arr tx log builder msg fence first(YI _(YaY a(n2w(w2n op)))_ _ Fail Ma)_ Catch).
destruct(YkI last z ev rec bs pl rows n bo arr tx log builder msg fence first End Thrown)as(Sz&Iz).
split;[exact Iz|exists ev,rec;auto].
Qed.
End QbHk.
Module QbHl.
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
Open Scope N_scope.
Import Parameters.
Import QJ QT QN QQ Qab QaF FrameIterationWork.
Local Opaque evaluate Yi.
Import QE8 Qf6.
  Import QgR QdD QadG.
Lemma Yfdz {F}(s z t:state 64 F)exn bs pl rows n bo arr tx log builder msg fence first:mapped z ->YmQ bs pl rows n bo arr tx log builder msg fence first z ->evaluate(YwR,set_var(strlit "err")exn(set_locals(locals s)z))=(None,t) ->YmQ bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros M(ev&rec&a&b&Fr&Low&Gap&L)Catch.
set(caught:=set_var(strlit "err")exn(set_locals(locals s)z))in*.
destruct(Yie caught t exn(proj1 M)eq_refl Catch)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Yhl z entry ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl L)as((Ev&Cur&Empty&Placed) &G).
pose proof(YYh entry u ev rec err v M Empty Ev Fr Cur Gap Placed Arg Body)as St.
pose proof(YdBq entry u ev rec err v bs pl rows n bo arr tx log builder msg fence first a b M G Empty Ev Fr Cur Low Gap Arg Body)as Mem.
apply(Ypd bs pl rows n bo arr tx log builder msg fence first u t End).
exists ev,rec,a,b;exact(conj Fr(conj Low(conj Gap(conj St Mem)))).
Qed.
End QbHl.
Module QbHm.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaM Qaz QbZ QQ QSV.
Open Scope N_scope.
Import finite_map.
Import QN Qly QJ Qa5.
Local Opaque evaluate source_work Yi Yh.
Import asm.
Import QAD QjP Qax Qab QU QFI QEZ Qqp Qcx Qjy Qaj Qac Qao.
Import Qsa QGK.
Theorem Yfe0 {F} op(p:prog 64)(s t:state 64 F)ret: (op=244 \/op=250) ->fst(Ylp p)=fst(Ylp(Ypv op)) ->prefix_target YgC[]p=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ylp p))after_started) ->mapped s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists pre en mid flag,evaluate(Ydw p,s)=(None,pre) /\Yx pre=Yx en/\ reached p s(Yh guestFn_generic_call)en/\evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\ Ymv en/\(flag=ValWord(n2w 1) ->Yj t=Yj mid) /\ (forall ev rec,YH ev ->Yjo mid ev rec ->Yjo t ev rec).
Proof.
intros Kind Actual Cut M Run.
destruct(Yhd _ _ _ _ Cut _ _ _ _ _(reached_root p s)Run)as(site&last&Path&Site&_&Bind).
destruct(Ykr _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(Yzj _ _ _ _ _ _ _ _ _ _ Site Bind)as(vs&b&ls&rt&flag&mid&fin&Args&Look&R&Body&Reach&Tail).
assert(Q:Ymv(set_locals ls(dec_clock site))).
{ assert(Installed:lookup_code Yi(strlit "generic_call")vs=Some(b,(ls,rt)))by(now rewrite<-(proj1 M),<-(YlT _ _ _ _ Site)).
rewrite Actual in Args;pose proof(YdE4 op site vs b ls rt Kind Args Installed)as T;destruct T as(tr&addr&a&c&d&e&size&Tr&Ca&V&_&Z);exists tr,addr,a,c,d,e;auto 6. }
pose proof Look as Fn;rewrite(YlT _ _ _ _ Site),(proj1 M)in Fn;apply YapC in Fn;subst b.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
exists pre,(set_locals ls(dec_clock site)),mid,flag;split;[exact Exec|split;[exact Data|split;[exact R|split;[exact Body|split;[exact Q|]]]]].
assert(End:Yj t=Yj fin).
{ destruct(Ybc _ _ _ _ _ _ _ _ Bind)as(vs' &b' &ls' &rt' &val&z&u&A&L&B&T&E).
rewrite Args in A;injection A as<-;rewrite Look in L;injection L as<- <- <-;rewrite Body in B;injection B as<- <-;rewrite Tail in T;injection T as<-;rewrite Exit,E;reflexivity. }
split.
2:{ intros ev rec Fr Im.
set(post:=set_var(strlit "started")flag(set_locals(locals site)mid))in*.
pose proof(path_mapped _ _ _ _ M Reach)as Mp.
apply(YPs fin t ev rec End).
exact(Ys7 after_started post fin ev rec 1 _ started_tail_checked Mp Fr(YPs mid post ev rec eq_refl Im)Tail Logic.I). }
intros ->;assert(Same:fin=empty_locals(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals site)mid))).
{ apply(started_skip _ _ ret);[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Tail]. }
rewrite End,Same;reflexivity.
Qed.
End QbHm.
Module QbHn.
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
Import QT.
Open Scope N_scope.
Import QQ Qao Qa3 Qoa Qa6 QJ Qk5 QaM Ql3 Qbm Qba.
Import alignment.
Import Qac QY Qar Qah QG QJ.
Import SourceSemantics Parameters.
Import Qbj QdH ProtectedGlobal Qau Qa8.
Import Qab QLu Qjy Qfo QFf Qqp Qly QaM QCI Qp6 QbE QeY QbFk Qyl QFI QbHK Qai Qan Qa9 QGd QbHm QbDv QGK QHZ QdS.
Definition Yfe1 {F}(start:state 64 F)bs pl rows n bo arr tx log builder rootmsg fence first:=forall f caller s t ev rec tail a b,reached QG.entry_call start(Yh f)caller -> (f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->reached(Yh f)caller Ybl s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YZ s ->child_arena s rec ->YjY ev rec tail ->Ye0 s bs pl rows n bo arr tx log builder rootmsg fence first ->Ydh s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->evaluate(Ybl,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->Ymv s ->w2n YG<=w2n bs ->Yae s ev ->YHb t.
Theorem Yfe2 {scope:prog 64} input ctxt s0 k sys dispatch op s t ret lower ev rec tail root bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope dispatch ->reached scope dispatch(Yh(Yax op))s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx -> (op=244 \/op=250) ->YjY ev rec tail ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let P:=fun u=>Ygh u ev rec root bs pl rows n bo arr tx log builder msg fence first in Ye0 s bs pl rows n bo arr tx log builder msg fence first ->P s ->Yae s ev ->evaluate(Yh(Yax op),s)=(Some(panSem.Return ret),t) ->Yfe1 start bs pl rows n bo arr tx log builder msg fence first ->YHb t.
Proof.
intros D start main Sys Active Handler U Saved Time Floor Order Op Geo Fr SeparatedRanges ready Entries Live Buf Run Launch.
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active Handler))as Site.
pose proof Live as(Ars&Ar&Stack&Links&a&b&G).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YfZo op s t ev rec tail root ret bs pl rows n bo arr tx log builder msg fence first a b ltac:(tauto)Ms Ars Ar Geo Fr SeparatedRanges Stack(conj Buf Entries)Links G Run)as(u&last&Suffix&Body&End&Key&Bu&ArsU&ArU&StU&LinkU&GU).
assert(Cut:prefix_target YgC[] (Ypv op)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ylp(Ypv op)))after_started))by(destruct Op as[->| ->];reflexivity).
destruct(Yfe0 op _ u last ret Op eq_refl Cut(path_mapped _ _ _ _ Ms Suffix)Body)as(pre&en&mid&flag&Prefix&Data&Inner&Call&Args&Exit&SuffixTransfer).
pose proof(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Suffix Inner))as At.
assert(AtU:ready u)by(exact(conj ArsU(conj ArU(conj StU(conj LinkU(ex_intro _ a(ex_intro _ b GU))))))).
destruct Bu as(Bu&Iu).
destruct(YfdR input ctxt s0 k sys dispatch op u pre lower ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Active(reached_trans _ _ _ _ _ _ Handler Suffix)U Saved Time Floor Order Op(proj1 Geo)(proj1(proj2 Geo))Fr SeparatedRanges(conj AtU Iu)Bu Key Prefix)as((Pre&Ipre) &Bpre).
assert(En:ready en).
{ apply(Yo0 pre en ev rec root bs pl rows n bo arr tx log builder msg fence first(eq_sym Data));[rewrite(YbJ _ _ _ _ Inner),(proj1(evaluate_invariants _ _ _ _ Prefix));reflexivity|rewrite(reached_byte_order _ _ _ _ Inner),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Prefix))));reflexivity|exact Pre]. }
assert(Ien:Ye0 en bs pl rows n bo arr tx log builder msg fence first).
{ apply(lookup_handles_data pre en bs pl rows n bo arr tx log builder msg fence first Ipre(eq_sym Data));[rewrite(YbJ _ _ _ _ Inner),(proj1(evaluate_invariants _ _ _ _ Prefix));reflexivity|rewrite(reached_byte_order _ _ _ _ Inner),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Prefix))));reflexivity]. }
destruct En as(ArsE&ArE&StE&LinkE&ac&sk&GE).
pose proof(Yee pre en ev(eq_sym Data)Bpre)as Ben.
destruct(classic(flag=ValWord(n2w 1)))as[One|Zero].
2:{ destruct(YfR0 en mid ev rec flag(path_mapped _ _ _ _ M At)(proj1 Geo)(conj StE Ben)Call Zero)as(_&Lm).
exists ev,rec;split;[exact(proj1 Geo)|split;[exact(proj1(proj2 Geo))|]].
exact(YPs last t ev rec End(SuffixTransfer ev rec(proj1 Geo)Lm)). }
pose proof(eq_trans End(Exit One))as Eq;subst flag.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
apply(Ydcc mid t Eq).
exact(Launch _ s en mid ev rec tail ac sk Site Kind(reached_trans _ _ _ _ _ _ Suffix Inner) (proj1 StE)ArsE ArE Geo Ien(YdDN en bs pl rows n bo arr tx log builder msg fence first root ev ac sk GE(proj1 Geo)LinkE)Call Args Floor Ben).
Qed.
End QbHn.
Module QbHo.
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
Import lemmas.
Import alignment.
Import asm.
Import SourceSemantics Parameters.
Import Qai QN QT QJ Qaf QaM Qc7.
Import ProtectedGlobal.
Import QG Qaj QY Qgy QaX QaT Qan Qhf QbY Qab Qau Qfw Qa8 Qa9 Qao Qap Qaz Qbm Qa3 Qoa Qa6 QLu Qp6 QIL QCI Q0h QbE QdS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal Qau Qa8.
Import Qab Qaj QLu QaM Qp6 QIL.
Import Qa6 QCI Q0h QbE.
Import QeY.
Import QaH Qaz Qap Qbd QSx QgH QaF FrameIterationWork QdS.
Import QbHn QHZ.
Theorem Yfe3 input ctxt s0 k sys head op s t lower ev rec tail root bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx -> (op=244 \/op=250) ->YjY ev rec tail ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->eval s Yaq=Some(ValWord(n2w op)) ->Ye0 s bs pl rows n bo arr tx log builder msg fence first ->Ygh s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Yae s ev ->evaluate(Yz,s)=(None,t) ->Yfe1 start bs pl rows n bo arr tx log builder msg fence first ->YHb t \/ (exists exn z,evaluate(dispatcher,YaY s(n2w op))=(Some(Exception(strlit "EvmErr")exn),z)).
Proof.
intros D start main Sys Drive Site U P Time Floor Order Op Sep Fr Geo Fetch Ix Live Buf Call Launch.
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=Yi)by(exact(YJ _ _ Cs _ _(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Drive Site)))).
pose proof(YiG driver head s t(n2w op)C Site Fetch Call)as Ds.
destruct(YaB YE Yz s)as(j&W).
destruct(Yg2 s t(n2w op)j C Fetch Call W)as(z&cost&Price& [(rv&Run& -> &_)|(exn&h&Fail&_)]).
2:{ right;exists exn,z;exact Fail. }
destruct(YerF driver head(YaY s(n2w op))z op rv Op C eq_refl Ds Run)as(en&last&ret&Hen&Entry&Body&End).
pose proof(f_equal(@Yx _)Entry:Yx en=Yx s)as Data.
pose proof(Yfe2 input ctxt s0 k sys head op en last ret lower ev rec tail root bs pl rows n bo arr tx log builder msg fence first D Sys Drive Hen U P Time Floor Order Op Sep Fr Geo(YMG s en bs pl rows n bo arr tx log builder msg fence first Entry Ix) (Yo0 s en ev rec root bs pl rows n bo arr tx log builder msg fence first Data(f_equal(@memaddrs _ _)Entry)(f_equal(@be _ _)Entry)Live)(Yee s en ev Data Buf)Body Launch)as Good.
assert(Same:Yj(set_locals(locals s)z)=Yj last)by exact End.
left;exact(Ydcc last _ Same Good).
Qed.
End QbHo.
Module QbHp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qam.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 Qmk Qj4 Qbb.
Import asm.
Import lemmas.
Import Qsu QCe QuO QbDu QbDs QbDx QfP.
Local Example refund_quiet:evm_free YeZ Yqz=true.
Proof. vm_compute;reflexivity. Qed.
Import Qsa.
Lemma Yfe4 {F}(s t:state 64 F)ev rec rv:mapped s ->YH ev ->Yjo s ev rec ->evaluate(YR8,s)=(Some(Exception evm_tag rv),t) ->Yjo t ev rec.
Proof.
intros M Fr I Run;rewrite reject_refund_shape in Run.
destruct(YGY(Yvo 64 "gas")_ s t rv(proj1 M)eq_refl Run)as(u&A&Rest).
destruct(YGY(Yvo 72 "reservoir")_ u t rv(proj1(YI _ _ _ _ A M))eq_refl Rest)as(v&B&End).
destruct(YGY Yqz _ v t rv(proj1(YI _ _ _ _ B(YI _ _ _ _ A M)))refund_quiet End)as(w&Cond&Push).
pose proof(YfQx s u ev rec(YfH(strlit "ev")64)(Op Add[Ybb(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr I A)as Iu.
pose proof(YfQx u v ev rec(YfH(strlit "ev")72)(Op Add[Ybb(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Iu B)as Iv.
pose proof(YI _ _ _ _ B(YI _ _ _ _ A M))as Mv.
pose proof(YfQy v w ev rec Mv Fr Iv Cond)as Iw.
exact(Ys7 YKe w t ev rec 2 _ reject_push_effect(YI _ _ _ _ Cond Mv)Fr Iw Push eq_refl).
Qed.
End QbHp.
Module QbHq.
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
Import QT QN.
Open Scope N_scope.
Import QU QQ Qao Qa3 Qoa Qa6 Qsu QJ Qk5 Qn2 QsO QaM Qcx Qaj Qa5 QtG.
Import alignment.
Import Qn2 QJ.
Import SourceSemantics Parameters.
Import QFS.
Import MessageFields.
Local Opaque evaluate Yi.
Import QbDy QSE Qlh QAp QfP QbDz QjP Qsa QGK.
Lemma Yfe5 {F}(s t:state 64 F)ev rec err:mapped s ->YH ev ->Yjo s ev rec ->evaluate(snd YyH,s)=(Some(Exception evm_tag err),t) ->Yjo t ev rec.
Proof.
intros M Fr I Run.
destruct(YEM _ _ _ QFS.child_binding_cut _ _ _ _ _ _(reached_root _ s)Run)as[Early|(v&last&Path&Here&Bind)].
{ exact(Ytt s t ev rec(Ygp _(@Yd3e F)_ child_prefix_is_read_only s t _(proj1 M)Early)I). }
destruct(Ykr _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(w&Prefix&Data).
pose proof(Ygp _(@Yd3e F)_ child_prefix_is_read_only s w None(proj1 M)Prefix)as Keep.
pose proof(Ytt s v ev rec(eq_trans(eq_sym Data)Keep)I)as Iv.
assert(Cv:code v=Yi)by(rewrite(YlT _ _ _ _ Here);exact(proj1 M)).
unfold child_msg_site,Ybl in Bind,Here;rewrite YapW in Bind,Here.
assert(Avoid:@YbOB F(strlit "child_message")).
{ intros vs p ls rt Look x y ex Code Bad;destruct(YKJ x vs p ls rt Look)as(-> &_).
exact(Yj1(Yh guestFn_child_message,x)Code ltac:(vm_compute;reflexivity)_ _ Bad ex eq_refl). }
destruct(Yd6X true _ _ _ _(strlit "cm")One(strlit "child_message")YapV launch_tail err Cv Avoid Here Bind)as(vs&b&ls&rt&val&mid&fin&Args&Look&R&Body&Launch&Tail&End).
rewrite Cv in Look;destruct(YKJ(dec_clock v)vs b ls rt Look)as(-> &gas&bank&Typed).
destruct(YfR5(set_locals ls(dec_clock v))mid ev rec gas bank val Cv Fr(YPs v(set_locals ls(dec_clock v))ev rec eq_refl Iv)Typed Body)as([m ->] &Im).
lazymatch type of Tail with evaluate(_,?u)=_=>set(site:=u)in*end.
assert(Cm:Ya site(strlit "cm")m)by(unfold site,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Cs:code site=Yi)by(rewrite(YlT _ _ _ _ Launch);exact(proj1 M)).
pose proof(YfR7 site fin m err Cs Cm Tail)as Same.
apply(YPs fin t ev rec(eq_trans Exit End)).
exact(Ytt site fin ev rec Same(YPs mid site ev rec eq_refl Im)).
Qed.
End QbHq.
Module QbHr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qbj Qac.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 Qmk Qj4 Qbb.
Import asm.
Import lemmas.
Import Q62 Qbj Qk5 QbDu QbDx QbHp QbHq QfP Qsa QGK.
Theorem Yfe6 {F}(s t:state 64 F)ev rec err:mapped s ->YH ev ->Yjo s ev rec ->evaluate(Ybl,s)=(Some(Exception evm_tag err),t) ->Yjo t ev rec.
Proof.
intros M Fr I Run;pose proof(proj1 I)as(Ev&Cur& (empty&Empty) &Placed).
destruct(YfR4 s t ev empty err(proj1 M)Ev Empty Run)as(u&last&branch&Cases&At&Branch&End&Gl&Mem).
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:Yjo u ev rec).
{ apply(YfQw s u ev rec Fr Gl);[now rewrite(proj2 Mu),(proj2 M)|exact(Qbj.reached_byte_order _ _ _ _ At)| |exact I].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Ykh List.In]in*;tauto. }
apply(YPs last t ev rec End).
destruct Cases as[->| ->].
- exact(Yfe4 u last ev rec err Mu Fr Iu Branch).
- exact(Yfe5 u last ev rec err Mu Fr Iu Branch).
Qed.
End QbHr.
Module QbHs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Local Opaque Yi guestAst evaluate dispatcher.
Import QnC QdD Qfo Qjy QaM QQ QRk QLT QSG QCI QbFh QbE QeY QbHP Qsa QGK.
Section BufferedTracking.
Variable operand_name:mlstring.
Theorem Yfe7 {F} fuel p root(start s t:state 64 F)ev rec ret tail n(bound:bool)bs pl rows count bo arr tx log builder msg fence first a b:scan_message_operands fuel p=(tail,n) ->mapped s ->YH ev -> (Yae s ev/\Ye0 s bs pl rows count bo arr tx log builder msg fence first) ->YgF s ev rec bs pl rows count bo arr tx log builder msg fence first a b ->reached root start p s -> (bound=true ->Ya s operand_name(ev+n2w 240)%w) ->evaluate(p,s)=(Some(Exception(strlit "EvmErr")ret),t) ->Yjo t ev rec \/exists u last,reached root start tail u/\evaluate(tail,u)=(Some(Exception(strlit "EvmErr")ret),last) /\Yj t=Yj last/\ (Yae u ev/\Ye0 u bs pl rows count bo arr tx log builder msg fence first) /\YgF u ev rec bs pl rows count bo arr tx log builder msg fence first a b/\YpI s u ev/\globals u=globals s/\(scanned_to operand_name fuel p bound=true ->Ya u operand_name(ev+n2w 240)%w).
Proof.
revert p s t tail n bound;induction fuel as[|k IH];intros p s t tail n bound Scan M Fr Buf Live Site Prev Run.
Ltac YY1 Scan s t:=right;injection Scan as<- <-;exists s,t;split;[assumption|split;[assumption|split;[reflexivity|split;[assumption|split;[assumption|split;[intros addr _;reflexivity|split;[reflexivity|assumption]]]]]]].
- YY1 Scan s t.
- destruct p;try solve[YY1 Scan s t].
lazymatch type of Scan with context[scan_message_operands _(DecCall _ _ ?name _ ?q)]=>set(f:=name)in*;set(rest:=q)in*end.
cbn[scanned_to];cbn[scan_message_operands]in Scan;destruct(YsM f)as[cost|]eqn:Price;[|YY1 Scan s t].
destruct(scan_message_operands k rest)as[q consumed]eqn:Next;injection Scan as<- <-.
destruct(YfdW _ _ _ _ _ _ _ _ _ _ _ Price(proj1 M)Site Run)as[Same|(mid&last&Bind&At&Body&End)].
{ left;exact(Ytt s t ev rec Same(conj(proj1 Live)(proj1 Buf))). }
destruct(YZZ s mid _ f _ ev rec cost bs pl rows count bo arr tx log builder msg fence first a b Price M Fr Live Bind)as(New&Hi&Gl).
assert(Mid:mapped mid)by(destruct Bind as(vs&body&ls&rt&val&z&_&_&Call& ->);exact(YI _ _ _ _ Call M)).
pose proof(YdEG operand_name s mid ev bound _ f _ M(proj1(proj1 Live))Bind Prev)as NextTo.
pose proof(YfZk s mid _ f _ ev cost Price M Fr(proj1(proj1 Live))Bind(proj1 Buf))as Bmid.
pose proof(Y18 s mid _ f _ ev cost bs pl rows count bo arr tx log builder msg fence first Price M Fr(proj1(proj1 Live))Bind(proj2 Buf))as Hmid.
destruct(IH rest mid last q consumed _ Next Mid Fr(conj Bmid Hmid)New At NextTo Body)as[Early|(u&fin&Reach&Eval&Data&Bu&Group&High&Gend&To)].
{ left;exact(YPs last t ev rec End Early). }
right.
exists u,fin;split;[exact Reach|split;[exact Eval|split;[rewrite End;exact Data|split;[exact Bu|split;[exact Group|]]]]].
split;[intros addr H;rewrite(High addr H);exact(Hi addr H)|split;[exact(eq_trans Gend Gl)|exact To]].
Qed.
End BufferedTracking.
Theorem Yfe8 {F} op(s t:state 64 F)ev rec ret bs pl rows n bo arr tx log builder msg fence first a b: (op=241 \/op=242 \/op=244 \/op=250) ->mapped s ->YH ev ->(Yae s ev/\Ye0 s bs pl rows n bo arr tx log builder msg fence first) ->YgF s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->evaluate(Yh(Yax op),s)=(Some(Exception(strlit "EvmErr")ret),t) ->Yjo t ev rec \/exists u last,reached(Yh(Yax op))s(Ypv op)u/\ evaluate(Ypv op,u)=(Some(Exception(strlit "EvmErr")ret),last) /\Yj t=Yj last/\ (Yae u ev/\Ye0 u bs pl rows n bo arr tx log builder msg fence first) /\YgF u ev rec bs pl rows n bo arr tx log builder msg fence first a b/\YpI s u ev/\globals u=globals s/\Ya u(Yhu op)(ev+n2w 240)%w.
Proof.
intros Op M Fr Buf Live Run;unfold Ypv,YcMp.
destruct(scan_message_operands 8(Yh(Yax op)))as[q price]eqn:Cut;cbn.
destruct(Yfe7(Yhu op)8 _ _ s s t ev rec ret q price false bs pl rows n bo arr tx log builder msg fence first a b Cut M Fr Buf Live(reached_root _ s)ltac:(discriminate)Run)as[Early|(u&last&R&E&Frame&Bu&G&Hi&Gl&Key)];[left;exact Early|right].
exists u,last;exact(conj R(conj E(conj Frame(conj Bu(conj G(conj Hi(conj Gl(Key(call_operands_track_to op Op))))))))).
Qed.
End QbHs.
Module QbHt.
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
Import QT.
Open Scope N_scope.
Import QU QQ Qao Qa3 Qoa Qa6 QJ QaM Ql3 Qbm.
Import alignment.
Import Qar QJ.
Import SourceSemantics Parameters.
Import Qcn QGd QdH Qb0 ProtectedGlobal Qau Qa8.
Import QnC Qab QLu Qjy Qfo QCI QbFi QbE QeY QbFj QbHs Qsa.
Theorem Yfe9 {F} op(s t:state 64 F)ev rec tail root ret bs pl rows n bo arr tx log builder msg fence first a b: (op=241 \/op=242 \/op=244 \/op=250) ->mapped s ->YZ s ->child_arena s rec ->YjY ev rec tail ->YH root -> (root=ev \/w2n ev+280<=w2n root) ->Ya7 s ev rec ->(Yae s ev/\Ye0 s bs pl rows n bo arr tx log builder msg fence first) ->Ybh s ev msg ->Ydh s bs pl rows n bo arr tx log builder msg fence first root a b ->evaluate(Yh(Yax op),s)=(Some(Exception(strlit "EvmErr")ret),t) ->Yjo t ev rec \/exists u last,reached(Yh(Yax op))s(Ypv op)u/\ evaluate(Ypv op,u)=(Some(Exception(strlit "EvmErr")ret),last) /\Yj t=Yj last/\ Ya u(Yhu op)(ev+n2w 240)%w/\(Yae u ev/\Ye0 u bs pl rows n bo arr tx log builder msg fence first) /\YZ u/\child_arena u rec/\Ya7 u ev rec/\Ybh u ev msg/\ Ydh u bs pl rows n bo arr tx log builder msg fence first root a b.
Proof.
intros Op M Arenas Ar Geo Fr Place Stack Buf Links G Run.
pose proof(YdDN s bs pl rows n bo arr tx log builder msg fence first root ev a b G(proj1 Geo)Links)as Child.
destruct(Yfe8 op s t ev rec ret bs pl rows n bo arr tx log builder msg fence first a b Op M(proj1 Geo)Buf(conj Stack Child)Run)as[Done|(u&last&R&Body&Eq&Bu& (St&New) &High&Gl&Key)];[left;exact Done|right].
exists u,last;split;[exact R|split;[exact Body|split;[exact Eq|]]].
split;[exact Key|split;[exact Bu|]].
split;[destruct Arenas as(h&f&top&Ptr&Ord);exists h,f,top;split;[unfold YaI in*;now rewrite Gl|exact Ord]|].
split;[unfold child_arena in*;now rewrite Gl|split;[exact St|split;[exact(proj2(proj2 New))|]]].
destruct Place as[->|Above];[exact New|].
destruct(YdDn s u ev root High Fr Above)as(KeepA&KeepB).
assert(Share:Ybh u root msg).
{ destruct G as(_& (floor&A&B&_) &_);destruct New as(_& (hp&Pa&Pb&_) & (At&Bt));unfold Ybh;split;congruence. }
exact(YdDN u bs pl rows n bo arr tx log builder msg fence first ev root a b New Fr Share).
Qed.
End QbHt.
Module QbHu.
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
Import lemmas.
Import alignment.
Import asm.
Import SourceSemantics Parameters.
Import Qai QN QT QJ QaM Qc7.
Import QU ProtectedGlobal.
Import QG QQ QY Qgy QaX Qac Qah QaT Qan Qhf QbY Qab Qau Qfw Qa8 QcX Qj9 Qa9 QQf QAz Qao Qbm Qa3 Qoa Qa6 QLu Qjy Qfo Qp6 QIL QCI Q0h QbE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal Qau Qa8.
Import Qab QLu Qjy QaM Qp6 QIL.
Import Qa6 Q0h QbE.
Import QeY.
Import QaH FrameIterationWork.
Import QaR Qa4 Qbq QY QbM QLT QCI Qfo QbHT QbHK QbHg Qsa QGK QbHr QbHt.
Lemma YfeA input ctxt s0 k sys head(op:word 8)lower ev rec tail root en last exn bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx -> (w2n op=244 \/w2n op=250) ->YjY ev rec tail ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->reached driver head(Ypv(w2n op))en ->Ya en(Yhu(w2n op))(ev+n2w 240)%w ->Ygh en ev rec root bs pl rows n bo arr tx log builder msg fence first ->Yae en ev ->Ye0 en bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ypv(w2n op),en)=(Some(Exception(strlit "EvmErr")exn),last) ->Yjo last ev rec.
Proof.
intros D start main Sys Hd U P Cut Floor Order Call Geo Fr Place Site Key Ready Buf Ix Body.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hd Site)))as Me.
destruct(Yfdb(w2n op)en last exn Call Me Body)as[Early|(pre&g&mid&Prefix&Data&Reach&Quiet&Throw&End)].
- destruct(Yfdr input ctxt s0 k sys head(w2n op)en last exn lower ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Hd Site U P Cut Floor Order Call(proj1 Geo)(proj1(proj2 Geo))Fr Place(conj Ready Ix)Buf Key Early)as(((_&_&S&_) &I) &Bt).
exact(conj S Bt).
- destruct(YfdR input ctxt s0 k sys head(w2n op)en pre lower ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Hd Site U P Cut Floor Order Call(proj1 Geo)(proj1(proj2 Geo))Fr Place(conj Ready Ix)Buf Key Prefix)as((Pre&Ipre) &Bpre).
destruct Pre as(_&_&Stack&_).
apply(YPs mid last ev rec End).
exact(Yfe6 g mid ev rec exn(path_mapped _ _ _ _ Me Reach) (proj1 Geo) (Ytt pre g ev rec(eq_sym Data) (conj Stack Bpre))Throw).
Qed.
Theorem YfeB input ctxt s0 k sys head(op:word 8)lower ev rec tail root en last exn bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx -> (w2n op=244 \/w2n op=250) ->YjY ev rec tail ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->reached driver head(Yh(Yax(w2n op)))en ->Ygh en ev rec root bs pl rows n bo arr tx log builder msg fence first ->Yae en ev ->Ye0 en bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh(Yax(w2n op)),en)=(Some(Exception(strlit "EvmErr")exn),last) ->Yjo last ev rec.
Proof.
intros D start main Sys Hd U P Cut Floor Order Call Geo Fr Place Site Ready Buf Ix Body.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hd Site)))as Me.
pose proof Ready as(Ars&Ar&Stack&Links&ac&sk&G).
destruct(Yfe9(w2n op)en last ev rec tail root exn bs pl rows n bo arr tx log builder msg fence first ac sk ltac:(tauto)Me Ars Ar Geo Fr Place Stack(conj Buf Ix)Links G Body)as[(S&I)|(u&z&Reach&Eval&End&Key& (Bu&Iu) &Au&Cu&Su&Lu&Gu)].
- exact(conj S I).
- apply(YPs z last ev rec End).
exact(YfeA input ctxt s0 k sys head op lower ev rec tail root u z exn bs pl rows n bo arr tx log builder msg fence first D Sys Hd U P Cut Floor Order Call Geo Fr Place(reached_trans _ _ _ _ _ _ Site Reach)Key(conj Au(conj Cu(conj Su(conj Lu(ex_intro _ ac(ex_intro _ sk Gu))))))Bu Iu Eval).
Qed.
End QbHu.
Module QbHv.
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
Open Scope N_scope.
Import Parameters.
Import QJ QT QN QQ Qab QaF FrameIterationWork.
Local Opaque evaluate Yi.
Import QE8 Qf6.
  Import QHZ QGK.
Lemma YfeC {F}(s z t:state 64 F)exn:mapped z ->YHb z ->evaluate(YwR,set_var(strlit "err")exn(set_locals(locals s)z))=(None,t) ->YHb t.
Proof.
intros M(ev&rec&Fr&Gap&L)Catch.
set(caught:=set_var(strlit "err")exn(set_locals(locals s)z))in*.
destruct(Yie caught t exn(proj1 M)eq_refl Catch)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YPs z entry ev rec eq_refl L)as((Ev&Cur&Empty&Placed) &G).
pose proof(YYh entry u ev rec err v M Empty Ev Fr Cur Gap Placed Arg Body)as St.
pose proof(YdcY entry u ev rec err v M Empty Ev Cur Fr Gap Arg Body G)as Mem.
apply(Ydcc u t End).
exists ev,rec;exact(conj Fr(conj Gap(conj St Mem))).
Qed.
End QbHv.
Module QbHw.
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
Import lemmas.
Import alignment.
Import asm.
Import SourceSemantics Parameters.
Import Qai QN QT QJ QaM Qc7.
Import ProtectedGlobal.
Import QG QQ Qaj QY Qgy QaX Qac Qah QaT Qaw Qan Qhf QbY Qab Qau Qfw Qa8 Qa9 Qao Qap Qaz Qbm Qa3 Qoa Qa6 QLu Qp6 QIL QCI Q0h QdS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal Qau Qa8.
Import Qab Qaj QLu QaM Qp6 QIL.
Import Qa6 Q0h.
Import QeY.
Import QaH Qaz Qap QSx QgH QaF FrameIterationWork QdS.
Import QaR Qa4 Qbq QbF3 QY QbM QLT QCI QqA Qaw QkL QbHh QbA6 QaG QbHn QbHo QbHu QbHv QGK QHZ.
Theorem quiet_dispatch_buffer input ctxt s0 k sys head a b(op:word 8)lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YOf start ->let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->reached driver head Yz a ->eval a Yaq=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->(w2n op=244 \/w2n op=250) ->Ye0 a bs pl rows n bo arr tx log builder msg fence first ->Yf6G bs pl rows n bo arr tx log builder msg fence first a ->Yfe1 start bs pl rows n bo arr tx log builder msg fence first ->YHb b.
Proof.
intros D start Banks main Sys Hd U P Cut Floor Order At Fetch Step Bound Call Ix((ev&rec&acc&store&Fr&Lo&Gap&Stack&Memory) &v&r&_&_& (V&_) &Buf)Launch.
pose proof(proj1 Stack)as Ev;unfold YF in V,Ev;rewrite Ev in V;injection V as<-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hd At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(N.le_trans _ _ _ Bound(evaluate_clock _ _ _ _ Step))as Time.
pose proof(YvQ start a lower M(Qaw.Yac _ _ _ D)U P Site Time)as Arena.
destruct(Yfds start a lower ev rec(proj1 M)Banks U P Site Time Stack)as(top&Top&Below).
assert(Ready:Ygh a ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ split;[exact Arena|split].
- destruct Arena as(hp&fp&sp& (_&Fp&Sp) &_&_&_&Ord&_).
rewrite Sp in Top;injection Top as<-;exists fp,sp;auto.
- split;[exact Stack|split;[exact(proj2(proj2 Memory))|exists acc,store;exact Memory]]. }
assert(Sep:YjY ev rec[])by(split;[exact Fr|split;[exact Gap|intros f I;inversion I]]).
destruct(Yfe3 input ctxt s0 k sys head(w2n op)a b lower ev rec[]ev bs pl rows n bo arr tx log builder msg fence first D Sys Hd At U P Cut Floor Order Call Sep Fr(or_introl eq_refl)Fetch Ix Ready Buf Step Launch)as[Done|[exn[z Fail]]];[exact Done|].
pose proof(YiG Yz a a b(n2w(w2n op)) (proj1 Ma) (reached_root _ _)Fetch Step)as Ds.
destruct(YfXW Yz a(YaY a(n2w(w2n op)))z(w2n op)exn Call(proj1 Ma)eq_refl Ds Fail)as(en&last&Hen&Entry&Body&End).
pose proof(f_equal(@Yx _)Entry:Yx en=Yx a)as Data.
pose proof(YfeB input ctxt s0 k sys head op lower ev rec[]ev en last exn bs pl rows n bo arr tx log builder msg fence first D Sys Hd U P Cut Floor Order Call Sep Fr(or_introl eq_refl) (reached_trans _ _ _ _ _ _ At Hen) (Yo0 a en ev rec ev bs pl rows n bo arr tx log builder msg fence first Data(f_equal(@memaddrs _ _)Entry)(f_equal(@be _ _)Entry)Ready) (Yee a en ev Data Buf) (YMG a en bs pl rows n bo arr tx log builder msg fence first Entry Ix)Body)as Thrown.
destruct(YaB YE Yz a)as(j&W).
destruct(Yg2 a b(n2w(w2n op))j(proj1 Ma)Fetch Step W)as(z' &cost&Price& [(val&Run' &_)|(err&h&Run' &Catch&_)]).
- rewrite Fail in Run';discriminate Run'.
- rewrite Fail in Run';injection Run' as<- <-.
refine(YfeC a z b exn(YI _(YaY a(n2w(w2n op)))_ _ Fail Ma)_ Catch).
exists ev,rec;exact(conj Fr(conj Gap(YPs last z ev rec End Thrown))).
Qed.
End QbHw.
Module Qkl.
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
Import QT QN QU Qbd QaP Qao Qaa QZ Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs ProtectedGlobal Qad.
Import QZ Qaa QaU Qac.
Import Qkj QDC Qkt QPj QjT QaR Qa4 QRI Qa6 Qwi.
Import Qbb QbW.
Import FrameIterationWork.
Import QAt Qbz Qgz Qa3 Qub Qbq Qai QG QY Qah QQ.
Import SourceSemantics.
Import Qab QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qad Qbb QU Qao QZ Qa6 Qaa QN QT QnJ QQ.
Import Parameters SourceSemantics.
Import QQ Qab Q2f Qac QPr.
Import SourceAllocation.
Import QD7.
Import Qbz QaU.
Import QU2 Qkj.
Import ProtectedGlobal.
Import Qhz QAt.
Import Qad QlD QeL Qi7 SiteTracker Qub Qo3.
Import Ql8 Qwi QbW Qgz Qab QT QN QU QQ QZ Qao Qa3 Qoa Qa6 QaM Qac QY Qah Qaa QG QJ.
Import SourceSemantics Parameters.
Import Qa8 QwY Qjf QiS Qjz.
Import Q0J Qgk Ql8 QV5.
Import QaP Qa6.
Import QbM.
Import QD7 Q2f.
Import QmG QQa.
Import SiteTracker.
Import MessageFields QqO.
Import QaM QeL QZO.
Import QbF2 QsY.
Import QPa QPO Qoz Qtb QbL QBG Qcu QsL QU5 Qa4.
Import Qkt.
Import Qa9F Qa3 QE6 Qa3D.
Import Qky Qmk Qj4 Qbb QadP Qdu Qwi Qub Qgz QbC8.
Import QbD2 Q9c Qfs Qkj QbW Qbz QQ QG QN QT Qah QJ Qad.
Import QZ Qao Qaa Qac QY Qab QU ProtectedGlobal FrameIterationWork QaU Qbd Qau.
Import QAt.
Import ffi.
Import Qzk QU Qbd Qex QvO Qa6.
Import ProtectedGlobal.
Import Qfv Qhz QiS Qjf Qaqq QZ QG Qai QJ QT QN Qah Qao QaH QY Qab QhS Qaa QQ Qac QaU QbM Qdu Qjz QAt QbW.
Import QjT Qbq Qa4 QaR FrameIterationWork.
Import Qa3 Qgo.
Import alignment.
Import Qai Qaa QN QT QJ Qc7.
Import QU ProtectedGlobal.
Import QG QQ Qg4 QaX Qad Qac Qah QaT QZ Qan Qhf QbY Qau Qfw Qa8 Qao Qa3 Qoa.
Import Qgo.
Import Qab QLu QaM QIL.
Import Qa6 Q0h.
Import QaH Qbd FrameIterationWork.
Import QaR Qa4 Qbq QqO QY QbM QLT QCI Qyl.
Import words alignment.
Import Ast HostMemory.
Import Qan Qah QY Qbs.
Import QN QT QJ QG QQ QaT Qad Qab QU Qaa QZ Qh7 Qhx QaX Qac QbL Qbb Qg7 Qau.
Import Qa8 Qas.
Import Base.
Import panSem.
Import Qai.
Import QaM Qc7 ProtectedGlobal.
Import QY Qg4 QaX Qah QG Qhf Qan QbY Qfw.
Import QIL Qadp.
Import QU QQ Qac QJ Qab Qg7.
Import Qao.
Import Qgo QN QT QnJ Qaa QZ Qau Qa8 QaT Qad Qbs.
Import extra.
Import QaP Qaa Qh5 Qeg QmM Qai Qhl Qgv QY Qj7 Qh7 QaT QZ Qan Qac.
Import Qbs.
Import QN QT Qad QG QQ QJ QaM Qab QU QbM.
Import option.
Import ProtectedGlobal QaH.
Import Qad QN QU QQ QT QJ.
Import alist.
Import panProps.
Import Qgb QaM QvB QG.
Import Qan Qc7 QkC QU2 Qbs Qad QlD QeL Ql8 QY Qo3.
Import QAt QsY.
Import Qah QPj.
Import ProtectedGlobal.
Import FrameIterationWork Qex.
Import Qdu Qkj Qfs Qwi QN QT QU Qaa QZ Qao QQ Qa6 Qgz Qub QbW Qbb Qa3 Qard QJ Qac.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ.
Import QG QZ QfG QaH QY Qa4 QaR Qab.
Import Qac FrameIterationWork Qbd.
Import Qbq QaX Qcu Qeg Qai.
Import Q0J Qah QbCU QbCY QbCX Qgk QaU Q9c QbCP.
Import ProtectedGlobal.
Import QT QN QJ Qao Qaa QU QQ QbCe Qo7 QbCk Qi7 Qard Qem.
Import QeL SiteTracker.
Import Qrl QbDO Qo3 QAt Qbz Qbb.
Import list.
Import QbDS QV5 QbW.
Import QAt QdL Qqo.
Import QfR.
Import Q4M.
Import ProtectedGlobal.
Import QPr QnJ.
Import Qbz Qit Qac Qa8 QD7.
Import QsL FrameIterationWork.
Import QaU Qbs Qh5 Qbb Qgn QaP QU Qj4 QbL Qbd QsC Qmk Qao.
Import MessageFields Qaa.
Import QG5.
Import QZ Qab Qau QaT Qgo.
Import Qah QG Qod Qa6 Qan Qai Qyl QT QaM QbZ QQ QSV QN QJ.
Import QjI QqO QVg QsY Qky QbM Qbq Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
      Import Qyl.
  Lemma Yfq {F}(s:state 64 F)ev rec:YaC s ev rec ->exists sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\w2n sp<=w2n rec.
Proof.
intros((_&_&_&base&height&cap&fp&top&_&_&_&_&_&_&_&T&_&Low&Gap&_) & (b&c&top' &_&_&T' &Below&_) &_).
rewrite T in T';injection T' as<-.
exists top;split;[exact T|lia].
Qed.
  Theorem YfeD input ctxt s0 k h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first cm target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_op_selfbalance)h ->nested_frames root stack((ev,rec)::tail) ->w2n cm+40<=scratchStart ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->rj_inv h ev rec tail l bs tx msg fence first h ->Yex h ev rec bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->YB QG.entry_call start lower ->YA QG.entry_call start lower -> (w2n target+20<=w2n bs \/(w2n Yy<=w2n target/\w2n target+20<=dimword 64) \/forall en,reached(Yh guestFn_op_selfbalance)h(Yh guestFn_get_account)en ->Yem en bs tx target) ->evaluate(Yh guestFn_op_selfbalance,h)=(r,t) ->Yah r ->lower<=clock t ->rj_inv h ev rec tail l bs tx msg fence first t.
Proof.
intros D start Root N Lim Ptr Target Live IS Sponge U P TK Run Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
destruct(YaL _ _ _ N)as((Fr&_&_) &_).
pose proof Run as Run0.
rewrite balance_shape in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YsC,h))as[[o|]mid]eqn:Fee in Run.
{ injection Run as<- <-;apply(Yue h mid h root stack ev rec tail l bs tx msg fence first YsC 2 _ eq_refl Ms N Live Fee);destruct o;exact Good||contradiction. }
pose proof(Yue h mid h root stack ev rec tail l bs tx msg fence first YsC 2 _ eq_refl Ms N Live Fee Logic.I)as Lmid.
pose proof(YrN YsC h mid ev rec 2 None bs pl rows n bo arr tx log builder msg fence first eq_refl Ms Fr IS Fee Logic.I)as ISm.
assert(Mm:=YI _ _ _ _ Fee Ms).
pose proof(proj1(proj1(proj1(proj1 Live))))as Ev.
pose proof(proj1(proj1(proj1(proj1 Lmid))))as Em.
assert(PtrM:Yl mid ev 112=Word cm).
{ unfold Yl;rewrite(YfZG h mid ev None _ Ms Ev);[exact Ptr| |exact Fee].
intros j J Bad;assert(j<=184/\j<>112)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;rewrite !Yo in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(TM:Yl mid cm 32=Word target).
{ unfold Yl;rewrite(YfZG h mid ev None _ Ms Ev);[exact Target| |exact Fee].
intros j J Bad;assert(j<=184)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;change(w2n cm+40<=2952790016)in Lim;pose proof(proj1 Fr)as BaseFr;change(2952790016<=w2n ev)in BaseFr;rewrite !Yo in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(q:=DecCall(strlit "a")One(strlit "get_account")[YGy]balance_tail)in*.
assert(At:reached(Yh guestFn_op_selfbalance)h q mid)by(rewrite balance_shape;eapply reached_child;[exact(reached_root _ _)|exact(seq_right_run _ _ _ _ Fee)]).
unfold q in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP(eval mid)[YGy])as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
pose proof(YfZH mid ev cm target vs Mm Fr Em PtrM TM Args)as ->.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
assert(Look:lookup_code(panSem.code mid)(strlit "get_account")[ValWord target]=Some(Yh guestFn_get_account,((FEMPTY|+ (strlit "addr",ValWord target)),One)))by(rewrite(proj1 Mm);unfold lookup_code;rewrite Fn;match goal with|-context[bool_decide ?Q]=>assert(B:bool_decide Q=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity).
rewrite Look in Run;destruct(clock mid=?0)eqn:Tick;[injection Run as<- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
set(en:=set_locals(FEMPTY|+ (strlit "addr",ValWord target))(dec_clock mid)).
assert(Enter:QJ.entry_call mid(strlit "get_account")[YGy](Yh guestFn_get_account)(FEMPTY|+ (strlit "addr",ValWord target))One)by(exists[ValWord target];auto).
assert(GetAt:reached(Yh guestFn_op_selfbalance)h(Yh guestFn_get_account)en)by(eapply reached_child;[exact At|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]).
change(evaluate(Yh guestFn_get_account,set_locals(FEMPTY|+ (strlit "addr",ValWord target))(dec_clock mid)))with(evaluate(Yh guestFn_get_account,en))in Run.
destruct(evaluate(Yh guestFn_get_account,en))as[[res|]z]eqn:Body in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as<- <-;contradiction].
- destruct(_&&_)%bool in Run;[|injection Run as<- <-;contradiction].
pose proof(YkI mid en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl ISm)as ISe.
pose proof(Yj0 mid en h root stack ev rec tail l bs tx msg fence first N eq_refl Lmid)as Ien.
destruct(Yfq en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
assert(Key:Yem en bs tx target).
{ destruct TK as[Lo|[(Hi&Fit)|Gen]].
- exact(Yddc en bs pl rows n bo arr tx log builder msg fence first target(proj1(proj2 ISe))Lo).
- left;exact(conj Hi Fit).
- exact(Gen en GetAt). }
destruct(Ygr en bs tx target(proj2(proj2(proj1(proj2 ISe))))Key)as(Kp&Kb).
assert(Ka:Ya en(strlit "addr")target)by(unfold Ya,en;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Ya8 _ _ _ _ _ _ _ _ GetAt Run0 Body)as Tz.
pose proof(YPL input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(QY.reached_trans _ _ _ _ _ _ Root GetAt)U P Body ltac:(lia)N Ien(proj1(proj1(proj2 ISe)))Sponge target Kp Kb Ka Spen SpLo SpRec)as Lz.
lazymatch type of Run with context[evaluate(balance_tail,?st)]=>set(last:=st)in Run end.
destruct(evaluate(balance_tail,last))as[o fin]eqn:Tl in Run;injection Run as<- <-.
refine(Yj0 fin _ h root stack ev rec tail l bs tx msg fence first N _ _);[reflexivity|].
apply(Yue last fin h root stack ev rec tail l bs tx msg fence first balance_tail 3 o eq_refl(YI _ _ _ _ Body Mm)N(Yj0 z last h root stack ev rec tail l bs tx msg fence first N eq_refl Lz)Tl).
destruct o as[[| | | |val|tag ex|evt]|];exact Good||contradiction.
- injection Run as<- <-;change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
rewrite(proj1 Mm)in Look;exact(Yis(strlit "get_account")eq_refl _ _ _ _ Look en z ex(proj1 Mm)Body).
Qed.
    End Qkl.
Module QbHx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qad Qab QU Qat Qaa QZ Qh7 Qhx.
Import lemmas.
Import Qbk QaD.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qat QbL Qbb QgT QaK Qg7 Qau QDq.
Import Qa8 Qx7 QcN QaC QrE QZt Qas.
Import Base.
Import words alignment.
Import panSem.
Import QaC QaK Qat Qau QaT Qae Qad.
Import SourceSemantics Parameters.
Import QQ QJ QaK QN Qae Qad Qat.
Import SourceSemantics.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Import QQ Qg4 QaX Qae Qad QaT QZ QU Qaa Qhf QaD QbY Qab Qau Qfw Qa8 QaC Qat QaK Qbs.
Import Ast HostMemory.
Import QaD QT QU QQ QgT Qab QJ QaK QN Qae Qbs Qad.
Import asm.
Import QiF Qc2 Qa3 Qoa Qa6 QaZ Qbm Qcl.
Import ProtectedGlobal.
Import QLu QaM QIL Qadp Qx7.
Import QZ Qaa Qau Qae QcN QZt QaD QT QU QQ QJ Qab QN QaT Qad Qa8 Qat Qg7.
Import Qbu QaC Qbk Qao QaK QgT Qeh QrE.
Import Parameters SourceSemantics.
Import QN QT QaQ QaC QnJ Qaa QZ QaK Qau Qa8 QaT Qat Qae Qad QcN QZt QgT Qbs QYK.
Import extra.
Import QaP Qaa Qh5 Qeg QmM Qhl Qgv Qj7 Qh7 Qbk QaT QZ.
Import QYK Qbs.
Import Qat QaK QgT Qeh QrE QN QT Qad Qae QaD QQ QJ QaM Qab QU QbM.
Import option.
Import ProtectedGlobal QaH.
Import Qad QN QU QQ QT QJ.
Import alist.
Import panProps.
Import Qgb QaM QvB.
Import ProtectedGlobal.
Import Qc7 QkC QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qae Qad Qbb QU Qao Qat QZ Qa6 Qaa QN QT QnJ QaZ QQ Qab Q2f QPr.
Import SourceAllocation.
Import QaH.
Import Qbs.
Import QaC QaK QU2.
Import Qhz QlD Qi7 Qo3.
Import QDC QjT QaR QRI QVr.
Import Qma Qat Qbq.
Import QwY Qjf QiS Qjz.
Import Qos.
Import Q9c QaQ Q0J Qgk Ql8 QV5.
Import SiteTracker.
Import QgC Qae Qsf.
Import QaP.
Import MessageFields.
Import QbM QfC.
Import QD7 Q2f Qad Qbz QeC QmG QQa.
Import QaM QeL QZO.
Import QbF2 QaD.
Import QPa QPO Qoz Qtb QbL QBG Qcu QsL QU5 Qa4 Qab.
Import Qkt.
Import Qa9F QE6 Qa3D.
Import Qky QAt QsY QEK.
Import QaZ QPj.
Import ProtectedGlobal.
Import FrameIterationWork Qex.
Import Qdu QUP Qkj Qfs Qwi QN QT QU Qaa QZ Qao QQ Qbu Qa6 Qgz Qub Qbb Qa3 Qard QJ Qcl Qbm QiF Qc2.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ.
Import QZ QfG QaH Qa4 QaR Qab QaD.
Import FrameIterationWork.
Import Qbq QaX Qcu Qeg.
Import Q0J QbCU QbCY QbCX Qgk Q9c QbCP.
Import ProtectedGlobal.
Import QT QN QJ Qao Qaa QU QQ QbCe Qo7 QbCk Qi7 QaZ Qbm Qc2 Qcl QiF Qard Qbu Qem.
Import QeL SiteTracker.
Import Qrl QbDO Qo3 QUP QAt QVr Qsf QfC Qma QgC QeC Qbz QaK QaC Qbb Qat QaQ.
Import list.
Import QbDS QV5 QeC QaQ Qbz QgC QAt QVr Qsf QfC QaZ QdL Qqo.
Import Qmk.
Import QiF Qj4 QfR.
Import QG5.
Import Q4M QT QN QU QZ QQ Qa6 Qao Qaa.
Import ProtectedGlobal Qab.
Import QPr QD7.
Import ffi.
Import Qzk Qex QvO.
Import QPr QnJ.
Import Qit.
Import QD7 QsL.
Import Qbs Qh5 Qgn.
Import QaP QEK QXJ Qg7 Qbb QadP Qwi Qub Qgz QbC8.
Import QbD2 Q9c Qfs Qkj QaQ Qbz QUP QVr Qsf Qma Q8d.
Import Qfv Qhz QiS Qjf Qaqq.
Import QhS Qdu QfC QgC Qjz QAt QjT QeC Qc7.
Import ProtectedGlobal.
Import Qg4 QaX Qhf QaD QbY Qfw Qa8 QgT QiF Qc2 Qa3 Qoa QaZ Qbu Qcl QLu.
Import QIL.
Import Qbk Q0h.
Import QaH FrameIterationWork.
Import QaR Qa4 QLT QCI.
Import QU Qj4 QbL QsC Qmk Qao.
Import MessageFields Qaa.
Import QG5.
Import QaC QZ Qab QaK Qat Qau QaT Qae QcN Qeh.
Import Qbm Qa6 QT QaM QbZ QQ QSV QN QJ.
Import QsY Qky QbM Qbq Qad Qos.
Open Scope N_scope.
Import QDq QrE QYK Qkl.
Local Opaque Yi guestAst evaluate.
  Theorem YfeE {F}(en z o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first owner row r hp key value ret:nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first en ->Yam en bs pl rows n bo arr tx log builder msg fence first ->mapped en ->List.In row(owner_rows owner) ->Yl en(owner_record owner bs tx msg)(record_offset row)=Word(Yq r) ->YaS en hp r ->Yn en hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YLp(Yq r)(array_order(table_arrays_at r))(Yc5(table_arrays_at r))key hp(Yau r) ->Ya en(strlit "t")(Yq r) ->Ya en(strlit "key")key ->Ya en(strlit "value")value ->evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return ret),z) ->rj_inv o ev rec tail l bs tx msg fence first z.
Proof.
intros N(Lx& (owns&Rt&Res) &Ox)RM Men Member Field Row Hp Al Lim Sup T K V Run.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 en bs tx msg fence first O)by exact(Yrm en bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
destruct(Yf3l en z bs pl rows n bo arr tx log builder msg fence first O owner row r hp key value ret RO BsR TxR MsgR Member Field Row Hp Al Lim Sup Men T K V Run)as(stop&target&Hs&Span&_&_&_&ROz&KeepO).
pose proof(YM3 en z hp r key value ret(proj1 Row)Hp Lim Men T K V Run)as HighL.
change(w2n Yy)with scratchStart in HighL.
destruct(YpY en z hp ret Men Hp Al Lim Run)as(Gl&_).
pose proof Lx as(Sx&Px&_).
destruct(Yfq en ev rec Sx)as(sp&Sp&SpLo&SpRec).
assert(High:forall a,w2n sp<=w2n a ->memory z a=memory en a)by(intros a A;apply HighL;lia).
assert(Track:forall b len a,owns b len ->w2n msg+176<=w2n b ->YC b len a ->memory z a=memory en a)by(intros b len a Ob _ Cw;exact(KeepO b len a(or_introl Ob)Cw)).
pose proof Px as(Act&Tl&_).
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
assert(Frames:forall p r0,List.In(p,r0)((ev,rec)::tail) ->YH p/\w2n sp<=w2n r0/\YC5 en p r0).
{ intros p r0[E|I].
- injection E as<- <-;exact(conj Fe(conj SpRec(Yfi en ev rec Act))).
- destruct(Ymd _ _ _ _ _ N p r0 I)as(Hr&Fp);split;[exact Fp|split;[lia|exact(Yfi en p r0(Tl p r0 I))]]. }
assert(Hdr:forall p r0,List.In(p,r0)((ev,rec)::tail) ->forall tab,Yl en p 136=panSem.Word tab ->w2n sp<=w2n tab/\w2n tab+88<=w2n p).
{ intros p r0 I tab Tb;destruct(Frames p r0 I)as(Fp&Sr& (tab' &keys&nodes&ord&cap&size&stride&P136&D1&Order&W1&Rb&L1)).
rewrite Tb in P136;injection P136 as<-;pose proof Order as(O1&O2&O3&O4&O5);lia. }
destruct(YTf en ev rec tail Px)as(hp0&Hp0).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;apply Gl;cbn[frame_keys YxW List.map List.In]in Ik|-*;tauto. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
split.
- apply(YfYJ en z root stack ev rec tail l sp N Dom Gk);[|exact SpRec|exact High| | |exact Lx].
+intros low(h1&H1&L1);exists stop;split;[exact Hs|unfold Yn in Hp,H1;rewrite Hp in H1;injection H1 as<-;lia].
+intros a A;destruct(YzP en ev rec hp0 a(Yfi en ev rec Act)Fe Hp0 A)as[Below|[Mid|[E|E]]].
*destruct(YK6 en ev rec hp0 a(Yfi en ev rec Act)Fe Hp0 A Below)as(b&len&Rs&Cw).
destruct(Res ev rec(or_introl eq_refl)b len Rs)as(Ob&Mb);exact(Track b len a Ob Mb Cw).
*apply High;lia.
*subst a;apply High;pose proof Fe as(Lo&Ro&_);change scratchEnd with 2965299200 in Ro;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
*subst a;apply High;pose proof Fe as(Lo&Ro&_);change scratchEnd with 2965299200 in Ro;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
+intros p r0 b len I Rs a Cw;destruct(Res p r0(or_intror I)b len Rs)as(Ob&Mb);exact(Track b len a Ob Mb Cw).
- split.
+exists O;split;[exact ROz|].
intros p r0 I b len Rsz.
destruct(Frames p r0 I)as(Fp&Sr&Pp).
pose proof Fp as(Lp&Rp&_);change scratchEnd with 2965299200 in Rp.
pose proof Rsz as(tab&keys&nodes&ord&cap&T136&_).
assert(K136:memory z(p+n2w 136)%w=memory en(p+n2w 136)%w).
{ apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
destruct Pp as(tab' &k1&n1&o1&c1&z1&t1&P136x&D1&Order&W1&Rb&L1);pose proof Order as(O1&O2&O3&O4&O5);lia. }
assert(P136:Yl en p 136=panSem.Word tab)by(unfold Yl in*;rewrite<-K136;exact T136).
destruct(Hdr p r0 I tab P136)as(Ht&Hp2).
assert(Kh:forall i,List.In i[32;40;48;80] ->memory z(tab+n2w i)%w=memory en(tab+n2w i)%w).
{ intros i Ii;apply High;rewrite Yo by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia. }
pose proof(YCc en z p tab b len P136 K136 Kh Rsz)as Rse.
destruct(Res p r0 I b len Rse)as(Ob&Mb);exact(conj(or_introl Ob)Mb).
+intros a A;rewrite<-(Ox a A);apply High.
destruct A as([(off&Off& ->)|Hh] &_);[rewrite Yo by(pose proof Fe as(_&Ro&_);change scratchEnd with 2965299200 in Ro;change(dimword 64)with 18446744073709551616;lia);lia|lia].
Qed.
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
Import QT QN QU QQ QZ QiF Qc2 Qao Qa3 Qoa Qa6 QaZ QJ QaM Qbm.
Import alignment.
Import Qbu Qcl Qaa QJ.
Import SourceSemantics Parameters.
Import Qae.
Import ProtectedGlobal Qa8 QcN.
Import Qab QLu QaM QIL QaC QaT Qau Qat Qbk QaD QCb QgT Qeh Qg7.
  Import Qlk.
  Import QZt QSK.
  Theorem YfeF {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first r hp addr ret:nested_frames root stack((ev,rec)::tail) ->YH ev ->rj_inv o ev rec tail l bs tx msg fence first s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 168=Word(Yq r) ->Yl s msg 152=Word(Yq r) ->YaS s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yau r=20 ->w2n Yy<=w2n addr ->w2n addr+20<=dimword 64 ->Ya s(strlit "addr")addr ->Yb2 s bs tx ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->rj_inv o ev rec tail l bs tx msg fence first t/\Yam t bs pl rows n bo arr tx log builder msg fence first/\Yb2 t bs tx.
Proof.
intros N Fr Ix RM M Ev S168 S152 Row Hp Al Lim Bytes Hi Fit Addr Idx Run.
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
assert(Ien:rj_inv o ev rec tail l bs tx msg fence first en)by exact(Yj0 s en o root stack ev rec tail l bs tx msg fence first N eq_refl Ix).
assert(RMen:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycs s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
assert(Sup:YLp tab(array_order(table_arrays_at r))(Yc5(table_arrays_at r))addr hp(Yau r))by(right;rewrite Bytes;exact(conj Hi Fit)).
pose proof(YfeE en fin o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 152 20 24 4)r hp addr(n2w 1)rv N Ien RMen Men(or_introl eq_refl)S152(Yij s en hp r eq_refl eq_refl eq_refl Row)Hp Al Lim Sup eq_refl eq_refl eq_refl SetCall)as Ifin.
assert(FrT:Yj t=Yj fin)by(now rewrite EndFrame,Inner).
destruct(YdEo en fin bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 152 20 24 4)r hp addr(n2w 1)rv RMen(or_introl eq_refl)S152(Yij s en hp r eq_refl eq_refl eq_refl Row)Hp Al Lim Sup Men eq_refl eq_refl eq_refl SetCall)as(stop&target&_&_&_&_&_&RMfin&_).
pose proof(Ydcz en fin bs pl rows n bo arr tx log builder msg fence first(Yq r)addr(n2w 1)rv RMen(Yd1 s en _ _ eq_refl Idx)S152 Men eq_refl eq_refl eq_refl SetCall)as Ifn.
split;[exact(Yj0 fin t o root stack ev rec tail l bs tx msg fence first N FrT Ifin)|split].
- exact(Ycs fin t _ _ _ _ _ _ _ _ _ _ _ _ FrT RMfin).
- exact(Yd1 fin t _ _ FrT Ifn).
Qed.
  Theorem YfeG {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first r hp addr c ret:nested_frames root stack((ev,rec)::tail) ->YH ev ->rj_inv o ev rec tail l bs tx msg fence first s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 168=Word(Yq r) ->Yl s msg 152=Word(Yq r) ->YaS s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yau r=20 ->w2n Yy<=w2n addr ->w2n addr+20<=dimword 64 ->Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->Yb2 s bs tx ->evaluate(Yh guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->rj_inv o ev rec tail l bs tx msg fence first t/\Yam t bs pl rows n bo arr tx log builder msg fence first/\Yb2 t bs tx.
Proof.
intros N Fr Ix RM M Ev S168 S152 Row Hp Al Lim Bytes Hi Fit Addr C Idx Run.
change(evaluate(Seq(If YKz Y08 panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaE(If YKz Y08 panLang.Skip)_ s t ret eq_refl Run)as(u&Guard&End).
assert(EndFrame:Yj t=Yj u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
enough(G:rj_inv o ev rec tail l bs tx msg fence first u/\Yam u bs pl rows n bo arr tx log builder msg fence first/\Yb2 u bs tx).
{ destruct G as(G1&G2&G3);split;[exact(Yj0 u t o root stack ev rec tail l bs tx msg fence first N EndFrame G1)|split]; [exact(Ycs u t _ _ _ _ _ _ _ _ _ _ _ _ EndFrame G2)|exact(Yd1 u t _ _ EndFrame G3)]. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YKz eval]in Guard;unfold Ya in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(Ydi s u None _ _ Guard)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &WCall&Inner&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YfeF en fin o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first r hp addr rv N Fr(Yj0 s en o root stack ev rec tail l bs tx msg fence first N eq_refl Ix) (Ycs s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)M Ev S168 S152(Yij s en hp r eq_refl eq_refl eq_refl Row)Hp Al Lim Bytes Hi Fit eq_refl(Yd1 s en _ _ eq_refl Idx)WCall)as(I1&I2&I3).
split;[exact(Yj0 fin u o root stack ev rec tail l bs tx msg fence first N Inner I1)|split]; [exact(Ycs fin u _ _ _ _ _ _ _ _ _ _ _ _ Inner I2)|exact(Yd1 fin u _ _ Inner I3)].
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as<-;exact(conj Ix(conj RM Idx)).
Qed.
End QbHx.
Module Qjc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qad Qab QU Qaa QZ Qh7 Qhx.
Import lemmas.
Import Qbk.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qak Qbc Qaj Qac QbL Qbb QgT QaK Qg7 Qau.
Import Qa8 QcN Qas.
Import Base.
Import words alignment.
Import panSem.
Import QaK Qau QaT Qad.
Import SourceSemantics Parameters.
Import Qan Qah QQ Qai QJ QaK QN QG Qad.
Import SourceSemantics.
Import Qai.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Import QaY QQ QY QaX Qad Qah QaT QG QZ QU Qaa Qac Qak Qaj Qhf Qan QbY Qab Qau Qfw Qa8 QaK Qbs.
Import Ast HostMemory.
Import QT QU Qan Qah QQ Qac QgT Qab Qaj QJ QY QaK QN QG Qbs Qad Qak.
Import asm.
Import QaY Qa3 Qoa Qa6 Qak QY Qcl Qah QG.
Import ProtectedGlobal.
Import QdD Qaj QLu QaM QIL Qadp.
Import QZ Qaa Qau QcN QT QU QQ Qac QJ Qab QN QaT Qad Qa8 Qg7.
Import Qbk Qao QaK QgT Qeh Qgo.
Import Parameters SourceSemantics.
Import QN QT QnJ Qaa QZ QaK Qau Qa8 QaT Qad QcN QgT Qbs.
Import extra.
Import Qaj QaP Qaa Qh5 Qeg QmM Qai Qhl Qgv QY Qj7 Qh7 Qbk QaT QZ Qan Qac QaYE.
Import Qbs.
Import QaK QgT Qeh QN QT Qad Qak QG QQ QJ QaM Qab QU QbM.
Import option.
Import ProtectedGlobal QaH Qaj.
Import Qad QN QU QQ QT QJ.
Import alist.
Import panProps.
Import QaY Qaj.
Import Qgb QaM QvB QG Qah.
Import ProtectedGlobal.
Import QY Qan Qak Qc7 QkC QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qad Qbb QU Qao QZ Qa6 Qaa QN QT QnJ QQ Qab Q2f Qac QPr.
Import SourceAllocation.
Import QaH.
Import QeU.
Import Qbs.
Import QaK QU2.
Import Qhz QlD Qi7 Qo3.
Import Q3O.
Import QgS.
Import QqO.
Import QDC QjT QaR QRI.
Import Qbq Qai.
Import QdD QeY QwY Qjf QiS Qjz.
Import Qos.
Import Q9c Q0J Qgk Ql8 QV5.
Import SiteTracker.
Import QaP.
Import QaY MessageFields.
Import QbM.
Import QD7 Q2f Qad Qbz QmG QQa.
Import QaM QfP QeL QZO.
Import QbF2.
Import QPa QG QPO Qoz Qtb QbL Qak QBG Qcu QsL QU5 QY Qa4 Qab.
Import QaU Qkt.
Import Qbn Qa9F QE6 Qa3D Qaj.
Import Qky QAe QAt QsY.
Import Qah Qbc QoC QPj Qff QfX.
Import ProtectedGlobal.
Import QlW.
Import FrameIterationWork Qex.
Import QNz Qdu Qkj Qfs Qwi QN QT QU Qaa QZ Qao QQ Qa6 QjF Qgz Qub Qbb Qa3 Qard QJ Qac Qcl.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ Qpg.
Import QG QZ QfG QaH QY Qa4 QaR Qab Qak.
Import Qff Qac FrameIterationWork Qaj QeU.
Import Qbq QaX Qcu Qeg Qai.
Import Q0J Qah QbCU QbCY QbCX Qgk QaU Q9c QbCP.
Import Qbc ProtectedGlobal.
Import QT QN QJ Qao Qaa QU QdD QQ QbCe Qo7 QbCk Qi7 Qcl Qard Qem.
Import QeL SiteTracker.
Import Qrl QbDO Qo3 QjF QAt Qbz QaK Qbb.
Import list.
Import QbDS QV5 Qbz QAt QaY QdL Qqo.
Import Qmk.
Import Qj4 QfR.
Import QG5.
Import Q4M QT QN QU QZ QQ Qa6 Qao Qaa.
Import ProtectedGlobal Qab.
Import QPr QD7.
Import ffi.
Import Qzk Qex QvO.
Import QPr QnJ.
Import Qit.
Import QD7 QsL.
Import Qbs Qh5 Qgn.
Import QaP QXJ Qbb QadP Qwi Qub Qgz QbC8.
Import QbD2 Q9c Qfs Qkj Qbz QfX Qff QeU Qkf.
Import Qfv Qhz QiS Qjf Qaqq.
Import QhS QaU Qdu Qbn Qjz QAt QjT Qc7.
Import ProtectedGlobal.
Import Qak QaY Qaj QaX Qac Qhf QbY Qfw Qa8 Qa3 Qoa Qcl QLu.
Import QIL Qbc.
Import Q0h.
Import QaH FrameIterationWork.
Import QaR Qa4 QY QLT QCI.
Import QU Qj4 QbL QsC Qmk Qao.
Import MessageFields Qaa.
Import QG5.
Import QZ Qab QaK QcN.
Import Qah QG Qa6 Qan Qai QT QaM QbZ QQ QSV QN QJ.
Import QjI Qky QbM Qbq Qad QbA6 Qos QaT Qau QgT Qgo Qeh Qg7 QSK QbHx Qkl QsY QSG QeY QWm QdD QqO QRk QoC QkQ Qbk QcV QfP QlW Qod QjF QgS QAe Qyl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Definition Yj4:prog 64:=panLang.Call(Some(None,None))(strlit "charge_gas")[panLang.Var Local(strlit "c")].
Definition YxL:prog 64:=panLang.Call(Some(None,None))(strlit "warm_after_charge")[panLang.Var Local(strlit "addr");panLang.Var Local(strlit "c")].
Definition YBy:prog 64:=match site[nested;nested;nested;right_seq;right_seq](Yh guestFn_op_balance)with panLang.DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example op_balance_shape:Yh guestFn_op_balance=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq Yj4(panLang.Seq YxL(panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]YBy))))).
Proof. reflexivity. Qed.
  Lemma Yiz {F} root(start s t:state 64 F)key sh f es q r:reached root start(DecCall key sh f es q)s ->evaluate(DecCall key sh f es q,s)=(r,t) ->Yah r ->exists b ls rt r0 z,QJ.entry_call s f es b ls rt/\reached root start b(set_locals ls(dec_clock s)) /\ evaluate(b,set_locals ls(dec_clock s))=(r0,z) /\Yah r0/\ ((exists val,r0=Some(panSem.Return val) /\reached root start q(set_var key val(set_locals(locals s)z)) /\ exists last,evaluate(q,set_var key val(set_locals(locals s)z))=(r,last) /\Yj t=Yj last) \/ (exists tag ex,r0=Some(Exception tag ex) /\r=r0/\Yj t=Yj z)).
Proof.
intros Site E Fl;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:Tick;[injection E as<- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Entry:QJ.entry_call s f es b ls rt)by(exists vs;auto).
assert(In:reached root start b(set_locals ls(dec_clock s)))by(eapply reached_child;[exact Site|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)]).
destruct(evaluate(b,_))as[[res|]z]eqn:Call;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool eqn:Sh in E;[|injection E as<- <-;contradiction].
apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
exists b,ls,rt,(Some(panSem.Return v)),z;split;[exact Entry|split;[exact In|split;[exact Call|split;[exact Logic.I|left]]]].
exists v;split;[reflexivity|split;[eapply reached_child;[exact Site|eapply continuation_run;eassumption]|]].
destruct(evaluate(q,_))as[r1 last]eqn:Tail;injection E as<- <-;exists last;split;reflexivity.
- injection E as<- <-.
exists b,ls,rt,(Some(Exception tag ex)),z;split;[exact Entry|split;[exact In|split;[exact Call|split;[exact Fl|right]]]].
exists tag,ex;split;[reflexivity|split;reflexivity].
Qed.
Lemma YlH {F} root(start s t:state 64 F)p q r:reached root start(Seq p q)s ->evaluate(Seq p q,s)=(r,t) -> (exists o,evaluate(p,s)=(Some o,t) /\r=Some o) \/(exists u,evaluate(p,s)=(None,u) /\reached root start q u/\evaluate(q,u)=(r,t)).
Proof.
intros Site E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[o|]u]eqn:P in E.
- left;injection E as<- <-;exists o;split;[exact P|reflexivity].
- right;exists u;split;[exact P|split;[eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ P)]|exact E]].
Qed.
Lemma standalone_no_return {F}(s t:state 64 F)f es v:evaluate(panLang.Call(Some(None,None))f es,s)=(Some(panSem.Return v),t) ->False.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|];[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]z];[destruct res|];try discriminate E;repeat match type of E with context[if ?c then _ else _]=>destruct c end;try discriminate E.
Qed.
  Definition Yck {F}(o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b(x:state 64 F):=nested_frames root stack((ev,rec)::tail) /\rj_inv o ev rec tail l bs tx msg fence first x/\ YgF x ev rec bs pl rows n bo arr tx log builder msg fence first a b/\Ye0 x bs pl rows n bo arr tx log builder msg fence first.
Lemma YfeH {F}(s z:state 64 F)k v:Ya(set_var k(ValWord v)(set_locals(locals s)z))k v.
Proof. unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(k=k))as[_|Ne];[reflexivity|congruence]. Qed.
Lemma YfeI {F}(s z:state 64 F)k k' v w:k<>k' ->Ya s k' w ->Ya(set_var k v(set_locals(locals s)z))k' w.
Proof. unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(k=k'))as[E|_];[congruence|tauto]. Qed.
Lemma YfeJ {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh q r:mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->Yah r ->rj_inv o ev rec tail l bs tx msg fence first t \/exists u last,reached body start q u/\mapped u/\Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\ evaluate(q,u)=(r,last) /\Yj t=Yj last.
Proof.
intros Mst Site(N&Ix&LF&LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
destruct(Yiz body start s t key sh _[]q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
assert(Se:YcP(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z).
{ destruct Ix as(Lx&Cx&Ox).
destruct(YfGz body start root stack ev rec tail l bs tx msg fence first Mst N(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Se(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj Lx Cx)Entry Body Fl0)as(Lz&Cz).
destruct(YkU body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj(proj1 Lx)Ox)Entry Body Fl0)as(_&Oz).
exact(conj Lz(conj Cz Oz)). }
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left;exact(Yj0 z t o root stack ev rec tail l bs tx msg fence first N Ft Iz)].
set(u:=set_var key v(set_locals(locals s)z))in*.
assert(Bind:YyC s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:YsM(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(YZZ s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(Y18 s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(YTP _ _ _ _ _ Ms Bind)|split;[|exact(conj Tail Ft)]]].
exact(conj N(conj(Yj0 z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.
Lemma YfeK {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh es q r:mapped start ->reached body start(panLang.DecCall key sh(strlit "to_address_masked")es q)s ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "to_address_masked")es q,s)=(r,t) ->Yah r ->exists u last,reached body start q u/\mapped u/\Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\ Ya u key(ev+n2w 240)%w/\locals u=locals s|+ (key,ValWord(ev+n2w 240)%w) /\ evaluate(q,u)=(r,last) /\Yj t=Yj last.
Proof.
intros Mst Site(N&Ix&LF&LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
destruct(Yiz body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&A&L&_).
assert(Lg:=L);rewrite(proj1 Ms)in Lg.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Sf:evm_safe_callee 4(strlit "to_address_masked")=true)by(vm_compute;reflexivity).
exact(Yn2 4(strlit "to_address_masked")Sf vs bd ls rt Lg(set_locals ls(dec_clock s))z ex(proj1 Ms)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock s)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 LF)).
pose proof(YdEE(set_locals ls(dec_clock s))z ev v Ev Body)as ->.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxl(set_locals ls(dec_clock s))z ev _(proj1 Ms)Ev Roof Body)as(Gl&Mem).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
pose proof(Yj0 s(set_locals ls(dec_clock s))o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as(Lx&Cx&Ox).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
destruct(YfWr(set_locals ls(dec_clock s))z o root stack ev rec tail l bs tx msg fence first N Gl D B0 ltac:(intros x[X|[X|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia])Lx Cx Ox)as(Lz&Cz&Oz).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z)by exact(conj Lz(conj Cz Oz)).
set(u:=set_var key(ValWord(ev+n2w 240)%w)(set_locals(locals s)z))in*.
assert(Bind:YyC s u key(strlit "to_address_masked")es).
{ exists vs,(Yh guestFn_to_address_masked),ls,rt,(ValWord(ev+n2w 240)%w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:YsM(strlit "to_address_masked")=Some 0)by(vm_compute;reflexivity).
destruct(YZZ s u key(strlit "to_address_masked")es ev rec 0 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(Y18 s u key(strlit "to_address_masked")es ev 0 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(YTP _ _ _ _ _ Ms Bind)|split;[|split;[exact(YfeH s z key _)|split;[reflexivity|exact(conj Tail Ft)]]]]].
exact(conj N(conj(Yj0 z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.
Lemma Y7j {F}(o x y:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b y.
Proof.
intros E D B(N&Ix&LF&LH);split;[exact N|split;[exact(YV6 o x y root stack ev rec tail l bs tx msg fence first N E D B Ix)|split]].
- exact(YdBp x y ev rec bs pl rows n bo arr tx log builder msg fence first a b E D B LF).
- exact(lookup_handles_data x y bs pl rows n bo arr tx log builder msg fence first LH E D B).
Qed.
Lemma Ygq {F}(o x y:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:Yj y=Yj x ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b y.
Proof.
intros Eq;assert(G:globals y=globals x)by exact(f_equal(@globals 64 F)Eq);assert(Mm:memory y=memory x)by exact(f_equal(@memory 64 F)Eq).
apply Y7j;[unfold Yx;now rewrite G,Mm|exact(f_equal(@memaddrs 64 F)Eq)|exact(f_equal(@be 64 F)Eq)].
Qed.
Lemma YfeL {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh es q r:mapped start ->reached body start(panLang.DecCall key sh(strlit "access_gas_cost")es q)s ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "access_gas_cost")es q,s)=(r,t) ->Yah r ->rj_inv o ev rec tail l bs tx msg fence first t \/exists u last w,reached body start q u/\mapped u/\Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\ locals u=locals s|+ (key,ValWord w) /\evaluate(q,u)=(r,last) /\Yj t=Yj last.
Proof.
intros Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N&_).
destruct(Yiz body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
set(Q:=Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y Ex Dx Bx;exact(Y7j o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
assert(Ar:arithmetic_reader 5(strlit "access_gas_cost")=true)by(vm_compute;reflexivity).
pose proof(reader_invocation body start Q(strlit "access_gas_cost")Ar T Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left;exact(proj1(proj2(Ygq o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)))].
assert(W:exists w,v=ValWord w).
{ pose proof Entry as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "access_gas_cost")=Some([(strlit "addr",One)],(Yh guestFn_access_gas_cost,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
destruct(YafD _ _ v Body)as[Ev|Ev];eexists;exact Ev. }
destruct W as(w& ->).
set(u:=set_var key(ValWord w)(set_locals(locals s)z))in*.
assert(Mu:mapped u).
{ assert(Bind:YyC s u key(strlit "access_gas_cost")es)by(destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,(ValWord w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(YTP _ _ _ _ _ Ms Bind). }
exists u,last,w;split;[exact Next|split;[exact Mu|split;[exact(Ygq o z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|split;[reflexivity|exact(conj Tail Ft)]]]].
Qed.
  Lemma YfeM {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c:mapped s ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s(strlit "c")c ->evaluate(YxL,s)=(None,t) ->rj_inv o ev rec tail l bs tx msg fence first t/\Yam t bs pl rows n bo arr tx log builder msg fence first/\ Yb2 t bs tx/\locals t=locals s.
Proof.
intros M(N&Ix&LF&LH)Addr C E.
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
destruct(YfeG en z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a hp(ev+n2w 240)%w c rv N Fr(Yj0 s en o root stack ev rec tail l bs tx msg fence first N eq_refl Ix) (Ycs s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)M Act S168 S152(Yij s en hp a eq_refl eq_refl eq_refl Row)Hp Al Lim Bytes Hi Fit eq_refl eq_refl(Yd1 s en _ _ eq_refl Idx)Body)as(I1&I2&I3).
split;[exact(Yj0 z t o root stack ev rec tail l bs tx msg fence first N Ft I1)|split;[exact(Ycs z t _ _ _ _ _ _ _ _ _ _ _ _ Ft I2)|split;[exact(Yd1 z t _ _ Ft I3)|exact Loc]]].
Qed.
Lemma YWC {F}(s t:state 64 F)o:mapped s ->evaluate(YxL,s)=(Some o,t) ->Yah(Some o) ->False.
Proof.
intros M E Fl;destruct o as[| | | |v|tag ex|evt];try solve[cbn in Fl;contradiction].
- exact(standalone_no_return s t _ _ v E).
- change(tag=strlit "EvmErr")in Fl;subst tag.
assert(Q:evm_free YeZ YxL=true)by(vm_compute;reflexivity).
exact(Yj1(YxL,s)(proj1 M)Q _ _ E ex eq_refl).
Qed.
  Theorem YfeN input ctxt s0 k fb T h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq Yj4(panLang.Seq YxL(panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]T))))) ->Yeh(effect_function YcP 3)T=true ->reached QG.entry_call start fb h ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->rj_inv h ev rec tail l bs tx msg fence first t.
Proof.
intros D start Shape Ct Root Bh Sponge U P Run Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaL _ _ _ N)as((Fr&_&_) &_).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YfeJ _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[Done|(u1&l1&S1&M1&B1&R1&F1)];[exact Done|apply(Yj0 l1 t h root stack ev rec tail l bs tx msg fence first N F1)].
destruct(YfeK _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2&A2&_&R2&F2);apply(Yj0 l2 l1 h root stack ev rec tail l bs tx msg fence first N F2).
destruct(YfeL _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[Done|(u3&l3&c&S3&M3&B3&Loc3&R3&F3)];[exact Done|apply(Yj0 l3 l2 h root stack ev rec tail l bs tx msg fence first N F3)].
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
assert(Ch:Yeh(effect_function YcP 2)Yj4=true/\ keeps_local(strlit "addr")Yj4=true/\keeps_local(strlit "c")Yj4=true)by(vm_compute;repeat split;reflexivity).
destruct Ch as(Cc&Ka&Kc).
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(Yue u3 l3 h root stack ev rec tail l bs tx msg fence first Yj4 2 _ Cc M3 N I3 E Lf). }
pose proof(Yue u3 u4 h root stack ev rec tail l bs tx msg fence first Yj4 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YrN Yj4 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ytm Yj4 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeN _(Yj4,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeN _(Yj4,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlH _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YWC u4 l3 o M4 E5 Good). }
destruct(YfeM u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5&RM5&Idx5&Loc5).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yiz _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YpA(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yis(strlit "get_account")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(Yj0 last l3 h root stack ev rec tail l bs tx msg fence first N Ft).
pose proof(Yj0 u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(Yfq en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Key:Yem en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n Yy)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(Ygr en bs tx _(Yd1 u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya8 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(YPL input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(Ycs u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)Sponge _ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(Yue u6 last h root stack ev rec tail l bs tx msg fence first T 3 r Ct(path_mapped _ _ _ _ Ms Next)N(Yj0 z u6 h root stack ev rec tail l bs tx msg fence first N eq_refl Iz)Tail Lf).
Qed.
Definition hash_tail:prog 64:=match site[nested;nested;nested;right_seq;right_seq](Yh guestFn_op_extcodehash)with panLang.DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example op_extcodehash_shape:Yh guestFn_op_extcodehash=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq Yj4(panLang.Seq YxL(panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]hash_tail))))).
Proof. reflexivity. Qed.
Example account_tails_checked:Yeh(effect_function YcP 3)YBy=true/\Yeh(effect_function YcP 3)hash_tail=true.
Proof. vm_compute;split;reflexivity. Qed.
  Theorem YfeO input ctxt s0 k h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_op_extcodehash)h ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_op_extcodehash,h)=(r,t) ->Yah r ->lower<=clock t ->rj_inv h ev rec tail l bs tx msg fence first t.
Proof.
intros D start.
exact(YfeN input ctxt s0 k _ hash_tail h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_extcodehash_shape(proj2 account_tails_checked)).
Qed.
  Theorem YfeP input ctxt s0 k h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_op_balance)h ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_op_balance,h)=(r,t) ->Yah r ->lower<=clock t ->rj_inv h ev rec tail l bs tx msg fence first t.
Proof.
intros D start Root Bh Sponge U P Run Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaL _ _ _ N)as((Fr&_&_) &_).
rewrite op_balance_shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YfeJ _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[Done|(u1&l1&S1&M1&B1&R1&F1)];[exact Done|apply(Yj0 l1 t h root stack ev rec tail l bs tx msg fence first N F1)].
destruct(YfeK _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2&A2&_&R2&F2);apply(Yj0 l2 l1 h root stack ev rec tail l bs tx msg fence first N F2).
destruct(YfeL _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[Done|(u3&l3&c&S3&M3&B3&Loc3&R3&F3)];[exact Done|apply(Yj0 l3 l2 h root stack ev rec tail l bs tx msg fence first N F3)].
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
assert(Ch:Yeh(effect_function YcP 2)Yj4=true/\Yeh(effect_function YcP 3)YBy=true/\ keeps_local(strlit "addr")Yj4=true/\keeps_local(strlit "c")Yj4=true)by(vm_compute;repeat split;reflexivity).
destruct Ch as(Cc&Ct&Ka&Kc).
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(Yue u3 l3 h root stack ev rec tail l bs tx msg fence first Yj4 2 _ Cc M3 N I3 E Lf). }
pose proof(Yue u3 u4 h root stack ev rec tail l bs tx msg fence first Yj4 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YrN Yj4 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ytm Yj4 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeN _(Yj4,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeN _(Yj4,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlH _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YWC u4 l3 o M4 E5 Good). }
destruct(YfeM u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5&RM5&Idx5&Loc5).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yiz _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YpA(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yis(strlit "get_account")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(Yj0 last l3 h root stack ev rec tail l bs tx msg fence first N Ft).
pose proof(Yj0 u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(Yfq en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Key:Yem en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n Yy)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(Ygr en bs tx _(Yd1 u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya8 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(YPL input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(Ycs u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)Sponge _ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(Yue u6 last h root stack ev rec tail l bs tx msg fence first YBy 3 r Ct(path_mapped _ _ _ _ Ms Next)N(Yj0 z u6 h root stack ev rec tail l bs tx msg fence first N eq_refl Iz)Tail Lf).
Qed.
        End Qjc.
Module QN4.
Import Qaj QaG QaU Qbd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QaF Qao QQ Qcn QJ.
Open Scope N_scope.
Import Qap Qaz Qf6 QaF.
Import Ast.
Import QN QT.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qb4l Qgp Qb4W QRk QYY.
Import panLang.
Import Qak QfN QdZ Qe8 QlM QgS QHJ QlW.
Import ListNotations.
Definition YNQ(ev a:word 64):=a<>(ev+n2w 16)%w/\w2n a+8<=w2n ev+240.
Lemma Y4a {F}(s:state 64 F)ev f args cost p ls rt r z:YsM f=Some cost ->mapped s ->YH ev ->YF s ev ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yah r ->globals z=globals s/\forall a,YNQ ev a ->memory z a=memory s a.
Proof.
intros Price M Fr Ev Entry Run Flow;pose proof Entry as(vs&_&Look&_).
set(en:=set_locals ls(dec_clock s))in*.
unfold YsM in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f.
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)QHJ.YGv Look)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
+destruct(YDO en ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp&Read).
destruct(YFR en z ev sp rv Ev Read Run)as(G&_&W).
split;[exact G|intros a(Ne&_);exact(W a Ne)].
+pose proof(YQ0 en z tag ex(proj1 M)Run)as Eq.
split;[exact(f_equal snd Eq)|intros a _;rewrite(f_equal fst Eq:memory z=memory en);reflexivity].
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
destruct r as[[| | | |v|tag ex|evt]|];try contradiction Flow.
2:{ change(tag=strlit "EvmErr")in Flow;subst;exfalso;rewrite(proj1 M)in Look.
exact(Yn2 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Look en z ex(proj1 M)Run). }
assert(D:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)D Look)as ->.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
destruct(Yxl en z ev v(proj1 M)Ev ltac:(lia)Run)as(G&W).
split;[exact G|intros a(_&Lo);apply W;now left].
Qed.
Import Qb5 Qb4N Qb4M Qzq QGK QbW Ql9 QbE Qab.
Lemma YfeQ {F}(s z:state 64 F)(op:word 8)r:YsF s op ->mapped s ->evaluate(dispatcher,YaY s(w2w op))=(r,z) ->Yah r ->Yj z=Yj s.
Proof.
intros[(Pop&Zero)|(Byte&owner&message&flag&Static)]M Run Good.
- exact(YeqV(YaY s(w2w op))z(w2w op)r Pop eq_refl(proj1 M)Zero Run).
- exact(proj2(YeqN(w2n op)(YaY s(w2w op))z owner message flag r Byte eq_refl(proj1 M)Static Run Good)).
Qed.
Lemma YfeR {F}(s t:state 64 F)ev rec(op:word 8):YsF s op ->eval s Yaq=Some(ValWord(w2w op)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->evaluate(Yz,s)=(None,t) ->YdO s t ev rec.
Proof.
intros Early Fetch M Fr Gap L Call;apply(Y7U s t ev rec _ Fetch M Fr Gap);[|exact Call].
intros z r Run Good;pose proof(YfeQ s z op r Early M Run Good)as Eq.
split;[exact(YeB s z ev rec(f_equal(@Yx F)Eq)L)|].
intros a _;now rewrite(f_equal(@memory 64 F)Eq:memory z=memory s).
Qed.
Lemma YfeS {F}(s t:state 64 F)ev rec(op:word 8):YsF s op ->eval s Yaq=Some(ValWord(w2w op)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->Yae s ev ->evaluate(Yz,s)=(None,t) ->Yae t ev.
Proof.
intros Early Fetch M Fr Gap L Buf Call.
refine(proj2(YdcZ s t ev rec _ Fetch M Fr Gap(conj(proj1 L)Buf)_ Call)).
intros z r Run Good;exact(YPs s z ev rec(YfeQ s z op r Early M Run Good)(conj(proj1 L)Buf)).
Qed.
Theorem YfeT {F}(s t:state 64 F)ev rec(op:word 8): (YsF s op \/Yss s op) ->eval s Yaq=Some(ValWord(w2w op)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ya7 s ev rec ->evaluate(Yz,s)=(None,t) -> (forall key,List.In key Qb4l.rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ forall a,YNQ ev a ->Ye9 ev rec a ->memory t a=memory s a.
Proof.
intros Case Fetch M Fr Gap St Call.
set(en:=YaY s(w2w op))in*.
set(Q:=fun x:state 64 F=>YSi s x ev rec/\globals x=globals s/\ forall a,YNQ ev a ->memory x a=memory s a).
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->Q z).
{ intros z r Run Good.
destruct Case as[Early|(e&Active&Short)].
{ pose proof(YfeQ s z op r Early M Run Good)as Eq.
assert(G:globals z=globals s)by exact(f_equal(@globals 64 F)Eq).
assert(W:memory z=memory s)by exact(f_equal(@memory 64 F)Eq).
split;[apply(Ye1X s s z ev rec(f_equal(@Yx F)Eq));exact(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))|].
split;[exact G|intros a _;now rewrite W]. }
unfold YF in Active;rewrite(proj1 St)in Active;injection Active as<-.
refine(Yeqp ev rec Q(fun x H=>proj1(proj1 H))_ _ en z(w2w op)r Short eq_refl M Fr(conj(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))(conj eq_refl(fun _ _=>eq_refl)))Run Good).
- intros x y E(C&G&W);split;[exact(Ye1X s x y ev rec E C)|].
split;[exact(eq_trans(f_equal snd E)G)|intros a A;rewrite(f_equal fst E:memory y=memory x);exact(W a A)].
- intros site x f args cost Price Mx Frame Here p ls rt res y(C&G&W)Entry Body End;split.
+exact(Yeqq s site x ev rec f args cost Price Mx Frame Here p ls rt res y C Entry Body End).
+destruct(Y4a x ev f args cost p ls rt res y Price Mx Fr(proj1(proj1 C))Entry Body End)as(K&Keep).
split;[now rewrite K|intros a A;rewrite Keep by exact A;exact(W a A)]. }
destruct(YaB YE Yz s)as(kk&W).
destruct(Yg2 s t _ kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Act z _ Run Logic.I)as(_&G&Keep).
split;[intros key _;change(FLOOKUP(globals z)key=FLOOKUP(globals s)key);now rewrite G|intros a A _;exact(Keep a A)].
- destruct(Act z _ Run eq_refl)as(((Ev&Cur&Empty&_) &_) &G&Keep).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YoY entry u ev rec err v Qb4l.rollback_counter_keys ltac:(vm_compute;reflexivity)Mz Empty Ev Cur Fr Gap Arg Body)as(K&Keep2).
split.
+intros key I;rewrite(f_equal(@globals 64 _)End:globals t=globals u),(K key I).
change(FLOOKUP(globals z)key=FLOOKUP(globals s)key);now rewrite G.
+intros a A Hand;rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 a Hand);exact(Keep a A).
Qed.
End QN4.
Module QFj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qk1 QeU QfX Qa2 QTI QzJ Qvx Qao QaE Qbn QQ Qff Qcn Qaf QJ Qab Qaj Qb5R QN QLm Qae Qbs.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi guestAst.
Lemma YfeU {F} stmt(s t:state 64 F)fuel r:Yeh(effect_function YcP fuel)stmt=true ->mapped s ->evaluate(stmt,s)=(r,t) ->YaZ r ->forall key,List.In key rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros Static M Run Flow key In.
set(P:=fun x:state 64 F=>FLOOKUP(globals x)key=FLOOKUP(globals s)key).
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq _ _ H;unfold P;rewrite(f_equal snd Eq:globals y=globals x);exact H. }
refine(Yvj stmt s P Transport _(Yp0 stmt s P Transport YcP _ M fuel)M stmt Static s r t(reached_root _ _)eq_refl Run Flow).
- intros site f args Checked Here x p ls rt o z At P0(vs&_&L&_)Call End;pose proof(YJ _ _(proj1 M)_ _ At)as C;rewrite C in L.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Keys.
pose proof((proj1(forallb_forall _ _))Keys f(YCt f Checked))as K.
exact(eq_trans(YbK key 7 f K vs p ls rt L(set_locals ls(dec_clock x))z o C Call)P0).
Qed.
Lemma YxE {F}(x y:state 64 F)hp stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:YbL x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->table_heap_frame x y hp stop -> (forall key,List.In key rollback_counter_keys ->FLOOKUP(globals y)key=FLOOKUP(globals x)key) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YbL y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros(prior& (rn&State) &Fl)Frame Keys Before After.
assert(R0:Ysg x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior)by(exists rn,L;exact State).
destruct(YerR x y hp stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior R0 Frame(Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl))) (Keys _(or_intror(or_intror(or_introl eq_refl))))Before After)as(ry&Ly&N&Cap&Dir&Hist&Ry&Oy&_).
destruct State as(_&_&_&_&R&_&E&Cv).
destruct Frame as[H Pt Al Span Bs Ts Dom Byt Keep].
destruct(YeY1 x y bs pl rows n bo arr tx log builder msg fence first L hp stop R E H Pt Al Span Bs Ts Dom Byt Keep)as(_&Ey).
exists prior;split;[exists ry;exact(conj N(conj Cap(conj Dir(conj Hist(conj Ry(conj Oy(conj Ey Cv)))))))|exact Fl].
Qed.
Lemma YcX {F}(x y:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yj y=Yj x ->YbL x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->YbL y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Before After Fr Rows.
pose proof Rows as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
assert(G:globals y=globals x)by exact(f_equal(@globals 64 _)Fr).
refine(YxE x y hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rows _ _ Before After).
- constructor;[exact H|unfold Yn;rewrite G;exact H|exact A|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|exact(f_equal(@memaddrs 64 _)Fr)|exact(f_equal(@be 64 _)Fr)|].
intros a End;exact(f_equal(fun z=>memory z a)Fr).
- intros;now rewrite G.
Qed.
Lemma YfeV {F} stmt(s t:state 64 F)ev rec fuel r bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:Yeh(effect_function YcP fuel)stmt=true ->mapped s ->YH ev ->Ya7 s ev rec ->evaluate(stmt,s)=(r,t) ->YaZ r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YbL s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->YbL t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Static M Fr St Run Flow Before After Rows.
pose proof Rows as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
destruct(Yub stmt s t ev rec fuel r Static M Fr St Run Flow)as(_&K&W).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YxE s t hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rows _(YfeU stmt s t fuel r Static M Run Flow)Before After).
constructor;[exact H|unfold Yn;rewrite K by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact D|exact B|].
intros a End;apply W;exact(N.le_trans _ _ _ End Max).
Qed.
End QFj.
Module QNq.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbc QN4 QFj Qvx Qaa Qao QaG QaE QaU QQ QRk QeL QJ Qab QN Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Definition YlS {F}(s t:state 64 F):=globals t=globals s/\memaddrs t=memaddrs s/\be t=be s/\ forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Lemma YfeW {F}(s t u:state 64 F):Yj u=Yj t ->YlS s t ->YlS s u.
Proof.
intros Eq(G&D&B&W).
split;[exact(eq_trans(f_equal(@globals 64 _)Eq)G)|].
split;[exact(eq_trans(f_equal(@memaddrs 64 _)Eq)D)|].
split;[exact(eq_trans(f_equal(@be 64 _)Eq)B)|].
intros a I;exact(eq_trans(f_equal(fun x=>memory x a)Eq)(W a I)).
Qed.
Lemma YVb {F}(s:state 64 F)ev f args cost p ls rt r z:YsM f=Some cost ->mapped s ->YH ev ->YF s ev ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yah r ->YlS s z.
Proof.
intros Price M Fr Ev Entry Run Flow.
destruct(Y4a s ev f args cost p ls rt r z Price M Fr Ev Entry Run Flow)as(G&W).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(conj G(conj D(conj B _))).
destruct Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
intros a Hi;apply W;split;[|lia].
intro E;subst a;rewrite Yo in Hi by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YfeX {F}(s:state 64 F)f args p ls rt r z:arithmetic_reader 5 f=true ->mapped s ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->YlS s z.
Proof.
intros Ar M Entry Run.
destruct(YAn s z _ _ p ls rt _ Ar(proj1 M)Entry Run)as(Mz&Gz).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(conj Gz(conj D(conj B _)));intros a _;now rewrite Mz.
Qed.
Lemma YzE {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YlS s t ->YbL s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->YbL t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Before After(G&D&B&W)Rows.
pose proof Rows as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
refine(YxE s t hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rows _ _ Before After).
- constructor;[exact H|unfold Yn;rewrite G;exact H|exact A|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|exact D|exact B|].
intros a End;apply W;exact(N.le_trans _ _ _ End Max).
- intros;now rewrite G.
Qed.
End QNq.
Module QZ4.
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
Import QN4 QZ Qaa Qao Qbd QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Import alignment.
Definition meter_cells {F}(s t:state 64 F)ev:=forall i,i=32 \/i=64 \/i=192 ->Yl t ev i=Yl s ev i.
Lemma YfeY {F}(s t:state 64 F)ev:YH ev ->(forall a,YNQ ev a ->memory t a=memory s a) ->meter_cells s t ev.
Proof.
intros Fr W i I;apply W.
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall j,j<=192 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
split;[intro E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia|rewrite Off by lia;lia].
Qed.
End QZ4.
Module QXk.
Import QNq.
Import asm.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Open Scope N_scope.
Import Parameters.
Import Qaj QQ.
Import SourceSemantics.
Import Qbz QsY Qky QaU Qao QeY Qac QZ.
Local Opaque evaluate guestAst Yi.
Import Qjc QiP Qab.
Import extra.
Import QSG QRk QjF QeU Q3O QAe QoC QNz Qak QlM QHJ Qbc QeY.
Import QbE QbFh QdS QeL QlW QWm QgS QZ4 QN4.
Lemma YfeZ {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh q r:mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->Yah r ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\(meter_cells s t ev/\YlS s t) /\(Yae s ev ->Yae t ev) \/exists u last v,reached body start q u/\mapped u/\Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\ (meter_cells s u ev/\YlS s u) /\(Yae s ev ->Yae u ev) /\locals u=locals s|+ (key,v) /\evaluate(q,u)=(r,last) /\Yj t=Yj last.
Proof.
intros Mst Site(N&Ix&LF&LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
destruct(Yiz body start s t key sh _[]q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
assert(Se:YcP(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z).
{ destruct Ix as(Lx&Cx&Ox).
destruct(YfGz body start root stack ev rec tail l bs tx msg fence first Mst N(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Se(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj Lx Cx)Entry Body Fl0)as(Lz&Cz).
destruct(YkU body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj(proj1 Lx)Ox)Entry Body Fl0)as(_&Oz).
exact(conj Lz(conj Cz Oz)). }
pose proof(YVb s ev(strlit "stack_pop") []1 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)as Heap.
assert(Cells:meter_cells s z ev).
{ apply(YfeY s z ev Fr);exact(proj2(Y4a s ev(strlit "stack_pop") []1 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)). }
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left].
2:{
destruct Entry as(vs&A&Look&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)YGv Look)as Eb;subst bd.
pose proof(YQ0(set_locals ls(dec_clock s))z tag ex(proj1 Ms)Body)as Mem.
split;[|split;[split;[intros i I;unfold Yl;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z);exact(Cells i I)|exact(YfeW s z t Ft Heap)]|]].
2:{ exact(Yee s t ev(eq_trans(f_equal(@Yx _)Ft)Mem)). }
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
apply(Ygq o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft).
exact(Y7j o s z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Mem D B(conj N(conj Ix(conj LF LH)))). }
set(u:=set_var key v(set_locals(locals s)z))in*.
assert(Bind:YyC s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:YsM(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(YZZ s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(Y18 s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last,v;split;[exact Next|split;[exact(YTP _ _ _ _ _ Ms Bind)|split;[|split;[exact(conj Cells Heap)|exact(conj(YfZk s u key _[]ev 1 Price Ms Fr(proj1(proj1 LF))Bind) (conj eq_refl(conj Tail Ft)))]]]].
exact(conj N(conj(Yj0 z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.
Lemma Yfea {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh es q r:mapped start ->reached body start(panLang.DecCall key sh(strlit "access_gas_cost")es q)s ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "access_gas_cost")es q,s)=(r,t) ->Yah r ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\(meter_cells s t ev/\YlS s t) /\(Yae s ev ->Yae t ev) \/exists u last w,reached body start q u/\mapped u/\Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\ (meter_cells s u ev/\YlS s u) /\(Yae s ev ->Yae u ev) /\locals u=locals s|+ (key,ValWord w) /\evaluate(q,u)=(r,last) /\Yj t=Yj last.
Proof.
intros Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N&_).
destruct(Yiz body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
set(Q:=Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y Ex Dx Bx;exact(Y7j o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
assert(Ar:arithmetic_reader 5(strlit "access_gas_cost")=true)by(vm_compute;reflexivity).
pose proof(reader_invocation body start Q(strlit "access_gas_cost")Ar T Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
pose proof(YfeX s _ _ bd ls rt _ z Ar Ms Entry Body)as Heap.
assert(Cells:meter_cells s z ev).
{ refine(reader_invocation body start(fun u=>meter_cells s u ev)(strlit "access_gas_cost")Ar _ Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site(fun _ _=>eq_refl)Entry Body Fl0).
intros x y Eq _ _ C i I;unfold Yl;rewrite(f_equal fst Eq:memory y=memory x);exact(C i I). }
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left;split;[exact(Ygq o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)|split;[split;[intros i I;unfold Yl;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z);exact(Cells i I)|exact(YfeW s z t Ft Heap)]|]]].
2:{ destruct(YAn s z _ _ bd ls rt _ Ar(proj1 Ms)Entry Body)as(Mz&Gz).
apply(Yee s t ev);rewrite(f_equal(@Yx _)Ft:Yx t=Yx z).
unfold Yx;now rewrite Mz,Gz. }
assert(W:exists w,v=ValWord w).
{ pose proof Entry as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "access_gas_cost")=Some([(strlit "addr",One)],(Yh guestFn_access_gas_cost,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
destruct(YafD _ _ v Body)as[Ev|Ev];eexists;exact Ev. }
destruct W as(w& ->).
set(u:=set_var key(ValWord w)(set_locals(locals s)z))in*.
destruct(YAn s z _ _ bd ls rt _ Ar(proj1 Ms)Entry Body)as(Mz&Gz).
assert(Buf:Yae s ev ->Yae u ev).
{ apply(Yee s z ev);unfold Yx;now rewrite Mz,Gz. }
assert(Mu:mapped u).
{ assert(Bind:YyC s u key(strlit "access_gas_cost")es)by(destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,(ValWord w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(YTP _ _ _ _ _ Ms Bind). }
exists u,last,w;split;[exact Next|split;[exact Mu|split;[exact(Ygq o z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|split;[exact(conj Cells Heap)|exact(conj Buf(conj eq_refl(conj Tail Ft)))]]]].
Qed.
Lemma Yfeb {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh f es q r:arithmetic_reader 5 f=true ->mapped start ->reached body start(panLang.DecCall key sh f es q)s ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh f es q,s)=(r,t) ->Yah r ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\(meter_cells s t ev/\YlS s t) /\(Yae s ev ->Yae t ev) \/exists u last w,reached body start q u/\mapped u/\Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\ (meter_cells s u ev/\YlS s u) /\(Yae s ev ->Yae u ev) /\locals u=locals s|+ (key,w) /\evaluate(q,u)=(r,last) /\Yj t=Yj last.
Proof.
intros Ar Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N&_).
destruct(Yiz body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
set(Q:=Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y Ex Dx Bx;exact(Y7j o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
pose proof(reader_invocation body start Q f Ar T Mst(panLang.DecCall key sh f es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
pose proof(YfeX s _ _ bd ls rt _ z Ar Ms Entry Body)as Heap.
assert(Cells:meter_cells s z ev).
{ refine(reader_invocation body start(fun u=>meter_cells s u ev)f Ar _ Mst(panLang.DecCall key sh f es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site(fun _ _=>eq_refl)Entry Body Fl0).
intros x y Eq _ _ C i I;unfold Yl;rewrite(f_equal fst Eq:memory y=memory x);exact(C i I). }
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left;split;[exact(Ygq o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)|split;[split;[intros i I;unfold Yl;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z);exact(Cells i I)|exact(YfeW s z t Ft Heap)]|]]].
2:{ destruct(YAn s z _ _ bd ls rt _ Ar(proj1 Ms)Entry Body)as(Mz&Gz).
apply(Yee s t ev);rewrite(f_equal(@Yx _)Ft:Yx t=Yx z).
unfold Yx;now rewrite Mz,Gz. }
set(u:=set_var key v(set_locals(locals s)z))in*.
destruct(YAn s z _ _ bd ls rt _ Ar(proj1 Ms)Entry Body)as(Mz&Gz).
assert(Buf:Yae s ev ->Yae u ev).
{ apply(Yee s z ev);unfold Yx;now rewrite Mz,Gz. }
assert(Mu:mapped u).
{ assert(Bind:YyC s u key f es)by(destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(YTP _ _ _ _ _ Ms Bind). }
exists u,last,v;split;[exact Next|split;[exact Mu|split;[exact(Ygq o z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|split;[exact(conj Cells Heap)|exact(conj Buf(conj eq_refl(conj Tail Ft)))]]]].
Qed.
Lemma Yfec {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh es q r:mapped start ->reached body start(panLang.DecCall key sh(strlit "to_address_masked")es q)s ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "to_address_masked")es q,s)=(r,t) ->Yah r ->exists u last,reached body start q u/\mapped u/\Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\ (meter_cells s u ev/\YlS s u) /\(Yae s ev ->Yae u ev) /\Ya u key(ev+n2w 240)%w/\locals u=locals s|+ (key,ValWord(ev+n2w 240)%w) /\ evaluate(q,u)=(r,last) /\Yj t=Yj last.
Proof.
intros Mst Site(N&Ix&LF&LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
destruct(Yiz body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&A&L&_).
assert(Lg:=L);rewrite(proj1 Ms)in Lg.
pose proof(YVb s ev(strlit "to_address_masked")es 0 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)as Heap.
assert(Cells:meter_cells s z ev).
{ apply(YfeY s z ev Fr);exact(proj2(Y4a s ev(strlit "to_address_masked")es 0 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)). }
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Sf:evm_safe_callee 4(strlit "to_address_masked")=true)by(vm_compute;reflexivity).
exact(Yn2 4(strlit "to_address_masked")Sf vs bd ls rt Lg(set_locals ls(dec_clock s))z ex(proj1 Ms)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock s)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 LF)).
pose proof(YdEE(set_locals ls(dec_clock s))z ev v Ev Body)as ->.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxl(set_locals ls(dec_clock s))z ev _(proj1 Ms)Ev Roof Body)as(Gl&Mem).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
pose proof(Yj0 s(set_locals ls(dec_clock s))o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as(Lx&Cx&Ox).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
destruct(YfWr(set_locals ls(dec_clock s))z o root stack ev rec tail l bs tx msg fence first N Gl D B0 ltac:(intros x[X|[X|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia])Lx Cx Ox)as(Lz&Cz&Oz).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z)by exact(conj Lz(conj Cz Oz)).
set(u:=set_var key(ValWord(ev+n2w 240)%w)(set_locals(locals s)z))in*.
assert(Bind:YyC s u key(strlit "to_address_masked")es).
{ exists vs,(Yh guestFn_to_address_masked),ls,rt,(ValWord(ev+n2w 240)%w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:YsM(strlit "to_address_masked")=Some 0)by(vm_compute;reflexivity).
destruct(YZZ s u key(strlit "to_address_masked")es ev rec 0 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(Y18 s u key(strlit "to_address_masked")es ev 0 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(YTP _ _ _ _ _ Ms Bind)|split;[|split;[exact(conj Cells Heap)|split;[exact(YfZk s u key _ es ev 0 Price Ms Fr(proj1(proj1 LF))Bind)|];split;[exact(YfeH s z key _)|split;[reflexivity|exact(conj Tail Ft)]]]]]].
exact(conj N(conj(Yj0 z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.
End QXk.
Module QbHy.
Import asm.
Import QaD Qad Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Open Scope N_scope.
Import Parameters.
Import Qaj QQ QG.
Import SourceSemantics.
Import Qkl Qbz Qky Qao QdD QeY QZ Qyl.
Local Opaque evaluate guestAst Yi.
Import Qjc QiP Qci Qar Qady QbFb Qaju Qp6 Qlk Qbk Qab.
Import extra.
Definition Yfed(p:prog 64):bool:=match p with panLang.Call _ f _=>bool_decide(f=strlit "warm_after_charge")|_=>false end.
Definition YzM(ck:mlstring):prog 64:=panLang.Call(Some(None,None))(strlit "warm_after_charge")[panLang.Var Local(strlit "addr");panLang.Var Local ck].
Lemma YJF {F}(s u:state 64 F)lower ck:mapped s ->base_addr s=n2w sourceBase ->YB QG.entry_call s lower ->YA QG.entry_call s lower ->reached QG.entry_call s(YzM ck)u ->lower<=clock u ->YZ u.
Proof.
intros M Base U P Site Time.
refine(Yli Yfed s u(YzM ck)lower _ _ eq_refl eq_refl _ _ _ M Base U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros;reflexivity.
Qed.
Import QbE Qajh QdS Qajg.
Lemma Yfee {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first addr c ret:YH ev ->mapped s ->Ygh s ev rec ev bs pl rows n bo arr tx log builder msg fence first ->Ye0 s bs pl rows n bo arr tx log builder msg fence first ->w2n Yy<=w2n addr ->w2n addr+20<=dimword 64 ->Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->evaluate(Yh guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->Ygh t ev rec ev bs pl rows n bo arr tx log builder msg fence first/\ (forall w,w2n Yy<=w2n w ->memory t w=memory s w) /\(Yae s ev ->Yae t ev) /\Ye0 t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr M Setup Ix Hi Fit Addr Cw Run.
set(P:=fun x:state 64 F=>Ygh x ev rec ev bs pl rows n bo arr tx log builder msg fence first/\ (forall w,w2n Yy<=w2n w ->memory x w=memory s w) /\(Yae s ev ->Yae x ev) /\Ye0 x bs pl rows n bo arr tx log builder msg fence first).
assert(Move:forall x y,Yj y=Yj x ->P x ->P y).
{ intros x y Eq(A&High&Buf&B).
pose proof(f_equal(@Yx _)Eq)as G;pose proof(f_equal(@memaddrs 64 _)Eq)as D;pose proof(f_equal(@be 64 _)Eq)as E.
exact(conj(Yo0 x y ev rec ev bs pl rows n bo arr tx log builder msg fence first G D E A) (conj(fun w L=>eq_trans(f_equal(fun z=>memory z w)Eq)(High w L))(conj(fun b=>Yee x y ev G(Buf b))(lookup_handles_data x y bs pl rows n bo arr tx log builder msg fence first B G D E)))). }
change(evaluate(panLang.Seq(panLang.If YKz Y08 panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaE(panLang.If YKz Y08 panLang.Skip)_ s t ret eq_refl Run)as(u&Guard&End).
assert(EndFrame:Yj t=Yj u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
apply(Move u t EndFrame).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YKz eval]in Guard;unfold Ya in Cw;rewrite Cw in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(Ydi s u None _ _ Guard)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &WCall&Inner&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Move s en eq_refl(conj Setup(conj(fun _ _=>eq_refl)(conj(fun b=>b)Ix))))as(Live&_&Buf&Ready&Order).
assert(S:YdEu en ev).
{ right;right;exists addr;split;[reflexivity|].
destruct Ready as((hp&_&_&_&Hp&_) &_);exists hp;split;[exact Hp|right;auto]. }
apply(Move fin u Inner).
split;[exact(YdEv en fin ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Fr Fr M Live S WCall)|].
split;[exact(YdcS en fin ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Fr Fr M Live S WCall)|].
split;[exact(fun b=>YdcT en fin ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Fr Fr M Live S WCall(Buf b))|].
split;[exact(proj1(Ydd0 en fin ev rec ev bs pl rows n bo arr tx log builder msg fence first addr rv Fr Fr M Live Ready(or_introl(conj Hi Fit))eq_refl S WCall))|].
exact(YfZc en fin ev rec ev bs pl rows n bo arr tx log builder msg fence first addr rv Fr Fr M Live Order eq_refl S WCall).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as<-;exact(conj Setup(conj(fun _ _=>eq_refl)(conj(fun b=>b)Ix))).
Qed.
Import Qeh QkQ QgT QcN Qcl QbHx Qau.
Lemma YMp {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c ck:YZ s ->mapped s ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(YzM ck,s)=(None,t) ->locals t=locals s/\YZ t/\(forall i,i<280 ->Yl t ev i=Yl s ev i) /\(Yae s ev ->Yae t ev) /\exists aa ak,Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak t.
Proof.
intros Arena M Live Addr C E.
destruct Live as(N&Ix&LF&LH).
destruct(YaL _ _ _ N)as((Fr&_&_) &_).
assert(Setup:Ygh s ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ split;[exact Arena|split].
- destruct(Yfq s ev rec(proj1(proj1 Ix)))as(sp&Top&_&Bound).
destruct(proj1 LF)as(_&_&_&base&ht&cap&fp&top&_&_&_&_&_&_&_&T&Fp&_&Le&_).
rewrite T in Top;injection Top as<-;exists fp,top;auto.
- split;[exact(proj1 LF)|split;[exact(proj2(proj2(proj2 LF)))|exists a,b;exact(proj2 LF)]]. }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(Ydi s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YyR s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yl s ev 168=Word(Yq a))by(rewrite TA;apply Ybt).
assert(S152:Yl s msg 152=Word(Yq a))by(rewrite TA,(proj1 Links);apply Ybt).
pose proof(proj2(proj2(proj1 LH)))as Idx.
destruct(YfeG en z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a hp(ev+n2w 240)%w c rv N Fr(Yj0 s en o root stack ev rec tail l bs tx msg fence first N eq_refl Ix) (Ycs s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)M Act S168 S152(Yij s en hp a eq_refl eq_refl eq_refl Row)Hp Al Lim Bytes Hi Fit eq_refl eq_refl(Yd1 s en _ _ eq_refl Idx)Body)as(I1&I2&I3).
split;[exact Loc|].
pose proof(Yj0 z t o root stack ev rec tail l bs tx msg fence first N Ft I1)as Jt.
pose proof(Yo0 s en ev rec ev bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Setup)as Se.
destruct(Yfee en z ev rec bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w c rv Fr M Se(lookup_handles_data s en bs pl rows n bo arr tx log builder msg fence first LH eq_refl eq_refl eq_refl)Hi Fit eq_refl eq_refl Body)as(Sz&High&Buf&Hz).
split;[exact(proj1(Yo0 z t ev rec ev bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)Ft)(f_equal(@memaddrs 64 _)Ft)(f_equal(@be 64 _)Ft)Sz))|].
split.
{ intros i Small;unfold Yl;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z).
apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;lia. }
split;[intros b0;exact(Yee z t ev(f_equal(@Yx _)Ft)(Buf b0))|].
destruct Sz as(_&_&St&_&aa&ak&Lz).
exists aa,ak;split;[exact N|split;[exact Jt|split]].
- exact(Yhl z t ev rec bs pl rows n bo arr tx log builder msg fence first aa ak Ft(conj St Lz)).
- exact(lookup_handles_data z t bs pl rows n bo arr tx log builder msg fence first Hz(f_equal(@Yx _)Ft)(f_equal(@memaddrs 64 _)Ft)(f_equal(@be 64 _)Ft)).
Qed.
End QbHy.
Module QbHz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeF QaT Qae Qad Qab QaL QU Qat Qaa QZ Qh7 Qhx.
Import lemmas.
Import QaD Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qa0 Qat Qbe Qak Q6t Qbc Qaj Qac Qec QcU QbL QQu Qbb Qyo Q9V QhV Qay QgT QaK Qg7 Qau QbC Qbi.
Import Qa8 Qx7 QcN QaC Qaiq QtD Qbl Qas.
Import Base.
Import words alignment.
Import panSem.
Import QaC Qbl Qdi Qbi QaK Qat Qau QaT Qae QbC Qa0 Qad.
Import SourceSemantics Parameters.
Import QQ QJ QaK QN Qae Qad Qat.
Import SourceSemantics.
Import Qdi.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Import QQ QaX Qae Qad Qbl QaT QaL QZ QU Qax Qaa Qac Qak Qaj Qhf QaD QbY Qab Qay Qau Qfw Qa0 Qa8 QbC QaC Qat QaK Qbs.
Import Ast HostMemory.
Import QaD QT QU QQ Qac QgT Qab Qaj QJ Qbi QaK QN Qae Qbs Qad Qak.
Import asm.
Import Qa3 Qoa Qa6 QaZ QcU Qak.
Import Qbj ProtectedGlobal.
Import Qaj QLu QaM QIL Qadp Qx7.
Import Qbl QZ Qaa QaL Qax Qau Qae Qa0 QcN QaD QT QU QQ Qac QJ Qab QN QaT Qad Qa8 Qat QeF Qdi Qg7 QbC.
Import QaC QhV Qao QaK Qbi Qay QtD QgT Q3H.
Import Parameters SourceSemantics.
Import QN QT QaQ QaC Qa0 Qbl QnJ Qaa QaL QZ QaK Qau Qa8 QaT Qat Qae Qad QcN QgT Qbi Qbs.
Import extra.
Import Qaj QaP Qaa Qh5 Qeg QmM Qhl Qgv Qj7 Qh7 QaL QaT Qdi Qbl QZ Qac.
Import Qbi Qbs.
Import Qat QaK QtD QgT QN QT Qad Qae Qbe Qak QaD Qyo QQ QJ QaM Qax Qab QU QbM.
Import option.
Import ProtectedGlobal QaH Qaj.
Import Qad Qax QN QU QQ QT QJ.
Import alist.
Import panProps.
Import Qaj.
Import Qgb QaM QvB.
Import ProtectedGlobal.
Import Qak Qc7 QkC Qax QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qae Qad Qbb QU Qao Qec QaL Qat QZ Qa6 Qaa QN QT QnJ QaZ Qbe QQ Qab Q2f Qac QPr.
Import SourceAllocation.
Import QaH.
Import Qbs.
Import Qbl Qa0 QaC QaK Qbi QU2.
Import Qhz QlD Qi7 Qo3.
Import QDC QjT QaR QRI QVr.
Import Qma Qat Qbq.
Import QwY Qjf QiS Qjz.
Import Qos.
Import Q9c QaQ Q0J Qay Qgk Ql8 QV5.
Import SiteTracker.
Import QgC Qae Qsf Quz.
Import QaP.
Import MessageFields.
Import QbM QfC.
Import QD7 Q2f QaL Qad Qbz QeC QmG QQa.
Import QaM QeL QZO.
Import QbF2 QaD Qbj.
Import QPa QPO Qoz Qtb QbL Qak QBG Qcu QsL QU5 Qa4 Qab.
Import Qkt.
Import Qa9F QE6 Qa3D Qaj.
Import Qky QAt QsY QEK.
Import Qbc QaZ QPj.
Import ProtectedGlobal.
Import FrameIterationWork Qex.
Import Qax Qdu QUP Qkj Qfs Qwi QN QT QU Qaa QZ Qao QQ Qa6 Qgz Qub Qbb Qa3 Qard QJ Qac.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ Qpg.
Import QZ QfG QaH Qa4 QaR Qab QaD Qak.
Import Qac FrameIterationWork Qaj.
Import Qbq QaX Qcu Qeg Qbj.
Import Q0J QbCU QbCY QbCX Qgk Q9c QbCP.
Import Qbc ProtectedGlobal.
Import QT QN QJ Qao Qaa QU QQ QbCe Qo7 QbCk Qi7 QaZ Qard Qem.
Import QeL SiteTracker.
Import Qrl Qec QbDO Qo3 QUP QAt QVr Qsf QfC Qma QgC QeC Qbz QbC QaK QaC Qbi QhV Qay Qbb Qat Qdi QaQ.
Import list.
Import QbDS QV5 QeC QaQ Qbz QgC QAt QVr Qsf QfC QaZ QdL Qqo.
Import Qmk.
Import Qj4 QfR.
Import QG5.
Import Q4M QT QN QU QZ Qax QQ Qa6 Qao Qaa.
Import ProtectedGlobal Qab.
Import QPr QD7.
Import ffi.
Import Qzk Qex QvO.
Import QPr QnJ.
Import Qit.
Import QD7 QsL.
Import Quz Qbs Qh5 Qgn.
Import Qec.
Import QaP QEK QXJ Qbb QadP Qwi Qub Qgz QbC8.
Import QbD2 Q9c Qfs Qkj QaQ Qbz QUP QVr Qsf Qma Q8d.
Import Qfv Qhz QiS Qjf Qaqq.
Import QhS Qdu QfC QgC Qjz QAt QjT QeC Qc7.
Import ProtectedGlobal.
Import Qak Qaj QaX Qac Qhf QbY Qfw Qa8 QeF Qdi QhV Q3H Qa3 Qoa QaZ QcU Qbj QLu.
Import QIL Qbc.
Import Qbe Q0h.
Import QaH FrameIterationWork.
Import QaR Qa4 QLT QCI.
Import QU Qax Qj4 QbL QsC Qmk Qao.
Import MessageFields Qaa.
Import QG5.
Import Qbl QZ Qab Qae QbC Qa0 QcN.
Import Qa6 QT QaM QbZ QQ QSV QN QJ.
Import QsY Qky QbM Qbq Qad QbA6 Qos Qkl QaC QaT Qau Qat QaD QaL Qay Qg7 QSK Qbi Qaiq QgT QaK QtD.
Open Scope N_scope.
Import QbHx Qaiq.
Local Opaque Yi guestAst evaluate.
  Lemma Yfef {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop):let buf:=YD bs in Y7 s bs tx msg fence first owns ->owns buf 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdV s t(w2n buf)52 ->Y7 t bs tx msg fence first owns.
Proof.
intros buf(hp&old&fresh&warm&Ptr&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Key Lo End Gl Dom Byte W.
exists hp,old,fresh,warm;split;[unfold Yn;now rewrite Gl|].
split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]].
split;[rewrite Gl;exact Bs|split;[rewrite Gl;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|exact(conj Unique Bounds)].
apply(Yly s t hp hp _ _ Gr(N.le_refl _)Dom Byte).
intros r b len a R Seg[L E];destruct(proj1 Gr r R)as(Ready&Away).
specialize(Away buf 64 b len Key Seg);unfold YU in Away;apply W;lia.
Qed.
  Theorem Yfeg {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first:let buf:=YD bs in nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdV s t(w2n buf)52 ->rj_inv o ev rec tail l bs tx msg fence first t/\Yam t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros buf N(Lx& (owns&Rt&Res) &Ox)RM Lo End Gl D B W.
split;[|exact(YdZw s t bs pl rows n bo arr tx log builder msg fence first RM Lo End Gl D B W)].
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&BsFit&TxFit&Fence&MsgFit&First&_).
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 s bs tx msg fence first O)by exact(Yrm s bs tx msg fence first owns _ Rt RM).
assert(Key:O buf 64)by(right;left;apply active_key_region).
pose proof(Yfef s t bs tx msg fence first O RO Key Lo End Gl D B W)as ROt.
assert(Above:forall a,w2n msg+176<=w2n a ->memory t a=memory s a)by(intros a A;apply W;right;lia).
pose proof Lx as(Sx&Px&_).
destruct(Yfq s ev rec Sx)as(sp&Sp&SpLo&SpRec).
assert(HpLim:w2n hp<=scratchStart)by(change scratchStart with(w2n Yy);exact Lim).
assert(High:forall a,w2n sp<=w2n a ->memory t a=memory s a)by(intros a A;apply Above;lia).
assert(Track:forall b len a,owns b len ->w2n msg+176<=w2n b ->YC b len a ->memory t a=memory s a)by(intros b len a _ Mb(Cw&_);apply Above;lia).
pose proof Px as(Act&Tl&_).
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
assert(Frames:forall p r0,List.In(p,r0)((ev,rec)::tail) ->YH p/\w2n sp<=w2n r0/\YC5 s p r0).
{ intros p r0[E|I].
- injection E as<- <-;exact(conj Fe(conj SpRec(Yfi s ev rec Act))).
- destruct(Ymd _ _ _ _ _ N p r0 I)as(Hr&Fp);split;[exact Fp|split;[lia|exact(Yfi s p r0(Tl p r0 I))]]. }
assert(Hdr:forall p r0,List.In(p,r0)((ev,rec)::tail) ->forall tab,Yl s p 136=panSem.Word tab ->w2n sp<=w2n tab/\w2n tab+88<=w2n p).
{ intros p r0 I tab Tb;destruct(Frames p r0 I)as(Fp&Sr& (tab' &keys&nodes&ord&cap&size&stride&P136&D1&Order&W1&Rb&L1)).
rewrite Tb in P136;injection P136 as<-;pose proof Order as(O1&O2&O3&O4&O5);lia. }
destruct(YTf s ev rec tail Px)as(hp0&Hp0).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals t)k0=FLOOKUP(globals s)k0)by(intros k0 _;now rewrite Gl).
split.
- apply(YfYJ s t root stack ev rec tail l sp N D Gk);[|exact SpRec|exact High| | |exact Lx].
+intros low(h1&H1&L1);exists h1;split;[unfold Yn in*;now rewrite Gl|lia].
+intros a A;destruct(YzP s ev rec hp0 a(Yfi s ev rec Act)Fe Hp0 A)as[Below|[Mid|[E|E]]].
*destruct(YK6 s ev rec hp0 a(Yfi s ev rec Act)Fe Hp0 A Below)as(b&len&Rs&Cw).
destruct(Res ev rec(or_introl eq_refl)b len Rs)as(Ob&Mb);exact(Track b len a Ob Mb Cw).
*apply High;lia.
*subst a;apply High;pose proof Fe as(Lo' &Ro&_);change scratchEnd with 2965299200 in Ro;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
*subst a;apply High;pose proof Fe as(Lo' &Ro&_);change scratchEnd with 2965299200 in Ro;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
+intros p r0 b len I Rs a Cw;destruct(Res p r0(or_intror I)b len Rs)as(Ob&Mb);exact(Track b len a Ob Mb Cw).
- split.
+exists O;split;[exact ROt|].
intros p r0 I b len Rsz.
destruct(Frames p r0 I)as(Fp&Sr&Pp).
pose proof Fp as(Lp&Rp&_);change scratchEnd with 2965299200 in Rp.
pose proof Rsz as(tab&keys&nodes&ord&cap&T136&_).
assert(K136:memory t(p+n2w 136)%w=memory s(p+n2w 136)%w).
{ apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
destruct Pp as(tab' &k1&n1&o1&c1&z1&t1&P136x&D1&Order&W1&Rb&L1);pose proof Order as(O1&O2&O3&O4&O5);lia. }
assert(P136:Yl s p 136=panSem.Word tab)by(unfold Yl in*;rewrite<-K136;exact T136).
destruct(Hdr p r0 I tab P136)as(Ht&Hp2).
assert(Kh:forall i,List.In i[32;40;48;80] ->memory t(tab+n2w i)%w=memory s(tab+n2w i)%w).
{ intros i Ii;apply High;rewrite Yo by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia. }
pose proof(YCc s t p tab b len P136 K136 Kh Rsz)as Rse.
destruct(Res p r0 I b len Rse)as(Ob&Mb);exact(conj(or_introl Ob)Mb).
+intros a A;rewrite<-(Ox a A);apply High.
destruct A as([(off&Off& ->)|Hh] &_);[rewrite Yo by(pose proof Fe as(_&Ro&_);change scratchEnd with 2965299200 in Ro;change(dimword 64)with 18446744073709551616;lia);lia|lia].
Qed.
Local Opaque Yi guestAst evaluate.
  Theorem Yfeh {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first row name key item hp:nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In row tx_rows ->Yao s tx(record_offset row)(Yq item) ->Yn s hp ->YaS s hp item ->YLp(Yq item)(array_order(table_arrays_at item))(Yc5(table_arrays_at item))key hp(Yau item) ->mapped s ->Ya s(strlit name)key ->evaluate(Yec(record_offset row)name,s)=(None,t) ->rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros N Ix Tables Member Slot Ptr Row Rel M K Run.
pose proof Tables as(h&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Rest).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
destruct(Yl4 s t _ name tx(Yq item)key(proj1 M)TG Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Pe:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
assert(Field:Yl en tx(record_offset row)=Word(Yq item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
pose proof(YfeE en fin o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first transaction_fields row item hp key(n2w 1)ret N(Yj0 s en o root stack ev rec tail l bs tx msg fence first N Entry Ix)(Ycs s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)Me Member Field(YiL s en hp item Entry Row)Pe Al Limit Rel T Key V Body)as Ifin.
exact(Yj0 fin t o root stack ev rec tail l bs tx msg fence first N Exit Ifin).
Qed.
  Theorem Yfei {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first buf:nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Ygb s tx buf ->mapped s ->Ya s(strlit "k")buf ->evaluate(Yec 40 "k",s)=(None,t) ->rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros N Ix Tables(hp&item&Ptr&Slot&Row&Size&Older)M Key Run.
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
exact(Yfeh s t o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(Build_record_table 40 52 56 8)"k" buf item hp N Ix Tables Member Slot Ptr Row ltac:(left;left;rewrite Size;lia)M Key Run).
Qed.
  Theorem Yfej {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first ret:let buf:=YD bs in nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Ygb s tx buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros buf N Ix Tables Cache Lo Floor M Buf Run.
set(R:=fun u:state 64 F=>Yam u bs pl rows n bo arr tx log builder msg fence first).
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
destruct(YPZ _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(YV6 o s t root stack ev rec tail l bs tx msg fence first N Data D B Ix).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
assert(Re:R en)by exact(YTs s en _ _ _ _ _ _ _ _ _ _ _ _ Tables Before De Be).
pose proof(YV6 o s en root stack ev rec tail l bs tx msg fence first N Before De Be Ix)as Ie.
assert(Ce:Ygb en tx buf)by(apply(Yxa s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybc _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfD val(YpH _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(YRf entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(YjT entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as(Gz&Around).
assert(Rentry:R entry)by(eapply(Ycs en entry);[reflexivity|exact Re]).
destruct(Yfeg entry z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first N(Yj0 en entry o root stack ev rec tail l bs tx msg fence first N eq_refl Ie)Rentry Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as(Iz&Rz).
assert(Centry:Ygb entry tx buf)by(exact(Yxa en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(YdZx entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaE(Yec 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaT).
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdD _(Yb3 8)YI0(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
assert(Ru:R u)by(eapply(Ycs z u);[unfold u;reflexivity|exact Rz]).
assert(Cu:Ygb u tx buf)by(exact(Yxa z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
pose proof(Yfei u mid o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first buf N(Yj0 z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)Ru Cu Mu Key Write)as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
exact(YV6 o mid t root stack ev rec tail l bs tx msg fence first N All D B Imid).
Qed.
End QbHz.
Module QbI0.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qc7 QU ProtectedGlobal.
Import Parameters.
Import QQ QY Qg4 QaX QG Qae Qad Qaq.
Import SourceSemantics.
Import Qac Qah QaT QG.
Import lemmas.
Import Qaw QU Qac Qhf Qan Qcv QaD Qag QbY Qab Qay Qau Qfw Qa8.
Import alignment.
Import QeF QhE Ql1 Qg0 Qaq Qcj Qeb Qcv QcX QRm QajG QajH Qj9 Qhp QhG QajF Qa9 Qbk Qao QaK Qbi Qay Q7s Qxx QtD QgT QTC QQf Qg2 Q3Y Qeh.
Import Base.
Import QcX QT Qag Qaf QJ QN QG.
Import words alignment.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Qaw Qan Qah QY Qbs.
Import QN QT QJ QG QQ QeF QaT Qae Qad Qab QU Qh7 Qhx Qbk QaD Qag QaX QcX Qaf Qac QbL Qbb Qay QgT QaK Qg7 Qau Qbi.
Import Qa8 QtD Qg2 QTC Qas.
Import panSem.
Import Qbi Qau QaT QcX Qcj Qag Qaw Qan Qah Qeb Qg0 QQ Qai Qaf Qaq QJ Qcv QRm QN QG Qae QhE Ql1 Qhp Qad QhG Qay QaK Qbs.
Import asm.
Import Qa3 Qoa Qa6 Qaf QY Qah QG.
Import Qag ProtectedGlobal.
Import QLu QaM QIL Qaq Qa8 Qadp Qxx.
Import Qau Qae QeF QaD QcX QT QU Qg2 QQ QQf Qac QgT Qj9 QJ Qab QN QaT Q3Y Qad Qg7 Qbi QaK Qao QTC.
Import Parameters SourceSemantics.
Import QN QT QnJ QaK Qau Qa8 QaT Qae Qad QTC Qg2 Q3Y QgT Qbi Qbs.
Import extra.
Import QaP Qh5 Qeg QmM Qai Qhl Qgv QY Qj7 Qh7 Qbk QaT Qan Qac.
Import QRm Qbi Qbs QgT Qg2 Q3Y.
Import QN QT Qad Qae QaD Qag Qaf QG Qaw QQ QJ QaM Qab QU QSQ QbM.
Import option.
Import ProtectedGlobal QaH.
Import Qad QN QU QQ QT QJ.
Import alist.
Import panProps.
Import Qgb QaM QvB QG Qah Qaw.
Import Qg0.
Import Qaf ProtectedGlobal.
Import Qag Qcj Qaq QY Qan Qc7 QkC QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qae Qad Qbb QU Qao Qa6 QN QT QnJ QQ Qab Q2f Qac QPr.
Import SourceAllocation.
Import QaH.
Import Qa9.
Import Qbs.
Import QaK Qbi QU2.
Import Qhz QlD Qi7 Qo3.
Import QDC QjT QaR QRI.
Import Qbq Qai.
Import QwY Qjf QiS Qjz.
Import Q9c Q0J Qay Qgk Ql8 QV5.
Import SiteTracker.
Import Qae.
Import QaP.
Import MessageFields.
Import QbM.
Import QD7 Q2f Qad Qbz QmG QQa.
Import QaM QeL QZO.
Import QbF2 QaD.
Import Qeb Qcj QPa QG QPO Qoz Qaq Qtb QbL QBG Qcu QsL QU5 QY Qa4 Qab.
Import Qag Qkt.
Import Qa9F QE6 Qa3D.
Import QAt Qcv.
Import Qaw Qah QPj.
Import ProtectedGlobal.
Import FrameIterationWork Qex.
Import Qdu Qkj Qfs Qwi QN QT QU Qao QQ Qa6 Qgz Qub Qbb Qa3 Qard QJ Qaf Qac.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ Qpg.
Import QG QfG QaH Qaf QY Qa4 QaR Qab QaD.
Import Qac FrameIterationWork.
Import Qbq QaX Qcu Qeg Qag Qai.
Import Q0J Qah Qaw QbCU QbCY QbCX Qgk Qaq Q9c QbCP.
Import ProtectedGlobal.
Import QT QN QJ Qao QU QQ QbCe Qo7 QbCk Qi7 Qard Qem.
Import QeL SiteTracker.
Import Qrl QbDO Qo3 QAt Qbz QaK Qbi Qay Qbb.
Import list.
Import QbDS QV5 Qbz QAt QdL Qqo.
Import Qmk.
Import Qj4 QfR.
Import QG5.
Import Q4M QT QN QU QQ Qa6 Qao.
Import ProtectedGlobal Qab.
Import QPr QD7.
Import ffi.
Import Qzk Qex QvO Qa3 Qa4.
Import ProtectedGlobal.
Import QaH Qaf QG Qah Qaq QPr QnJ.
Import Qbz Qit Qac QgT Qbi Qa8 QD7.
Import QsL FrameIterationWork.
Import QJ Qag Qbs Qh5 Qbb Qgn QaP QT QN QU Qj4 QbL QsC Qmk Qao Qa6.
Import MessageFields.
Import QG5 QQ Qad Qeb QTC Qg2 Qab QaK Qau QaT Qae Qeh.
Open Scope N_scope.
Import QSQ QjI QbM.
Local Opaque Yi guestAst evaluate.
  Theorem Yfek input ctxt s0 k en last lower bs pl rows n bo arr tx log builder msg fence first buf rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yam en bs pl rows n bo arr tx log builder msg fence first ->Yb2 en bs tx ->Ygb en tx buf ->w2n bs<=w2n buf ->w2n YG<=w2n bs ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->Yam last bs pl rows n bo arr tx log builder msg fence first/\Ygb last tx buf/\Yb2 last bs tx.
Proof.
intros D start At U P G Idx Cache Bbuf Floor Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base;pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof G as(hp&old&fresh&warm&Hp&Al&Hi&BsFit&TxFit&F0&F1&F2&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
destruct(indexed_witness_nibble_order input ctxt s0 k en D At)as(owner&nib&B&Nib&Nlo);rewrite Bs in B;injection B as<-.
assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(YkG en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(Yh2 after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Range:YgH en).
{ exists hp;split;[exact Hp|unfold Yus;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Yw8 QG.entry_call start 0(proj1 M)Base(Ywo start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Align).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Gl:Y41 en last).
{ intros g In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All g In);apply andb_true_iff in All as(OK&Check);exact(Yap _ _ OK(_,en)C Check _ _ Run). }
split.
- apply(Y4M en last bs pl rows n bo arr tx log builder msg fence first hp next G Hp H Align Span);try assumption;apply Gl;unfold YxH;cbn[List.map List.In];tauto.
- split;[exact(Ydbg en last hp next bs tx buf Cache Hp H(proj1 Span)ltac:(lia)Bbuf ltac:(lia)Dom Byte Old)|exact(Ydbi en last bs pl rows n bo arr tx log builder msg fence first hp next G Idx Hp H(proj1 Span)Dom Byte Old)].
Qed.
  Theorem Yfel input ctxt s0 k st last lower bs pl rows n bo arr tx log builder msg fence first buf target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start block_lookup_tail st ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in R st ->Yb2 st bs tx ->Ygb st tx buf ->w2n bs<=w2n buf ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock last ->R last/\Ygb last tx buf/\Yb2 last bs tx.
Proof.
intros D start At0 U P R Tables Idx Cache Low Floor Addr High Fit Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At0)as Ms.
destruct(Yqn _ _ st last target rv(reached_root block_lookup_tail st)(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- split;[eapply Ycs;[exact Eq|exact Tables]|exact(conj(YjJ st last _ _ Eq Cache)(Yd1 st last _ _ Eq Idx))].
- pose proof(Ycs st en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Re.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
destruct(Yda1 en fin bs pl rows n bo arr tx log builder msg fence first target v Re(Yoa st en bs Entry(proj2 Idx))High Fit Me Key Mark)as(Rf&Bf).
pose proof(Ydbf en fin bs pl rows n bo arr tx log builder msg fence first v Re(Y47 st en tx Entry(proj1 Idx))Me Mark)as Af.
pose proof(Yda0 en fin bs pl rows n bo arr tx log builder msg fence first buf v Re(YjJ st en _ _ Entry Cache)Me Mark)as Cf.
pose proof(Ya8 _ _ _ _ _ _ _ _ AtW Run Read)as End.
destruct(Yfek input ctxt s0 k before done_ lower bs pl rows n bo arr tx log builder msg fence first buf rv D(QY.reached_trans _ _ _ _ _ _ At0 AtW)U P(Ycs fin before _ _ _ _ _ _ _ _ _ _ _ _ Next Rf)(Yd1 fin before _ _ Next(conj Af Bf))(YjJ fin before _ _ Next Cf)Low Floor Read ltac:(lia))as(Rw&Cw&Iw).
split;[eapply Ycs;[exact Exit|exact Rw]|exact(conj(YjJ done_ last _ _ Exit Cw)(Yd1 done_ last _ _ Exit Iw))].
Qed.
Import QeF QQf.
  Theorem Yfem input ctxt s0 k ex result rv target lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_get_account_optional)ex ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock result ->w2n YG<=w2n bs ->let buf:=YD bs in Yam ex bs pl rows n bo arr tx log builder msg fence first ->Ygb ex tx buf ->Yb2 ex bs tx ->Yal bs tx ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yh guestFn_get_account_optional,ex)=(Some(panSem.Return rv),result) ->Yam result bs pl rows n bo arr tx log builder msg fence first/\Ygb result tx buf/\Yb2 result bs tx.
Proof.
intros D start At U P Time Floor buf Tables C(A&B)Order Addr High Fit Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof Run as Run1;rewrite(proj1 installed_account_marks)in Run1.
destruct(YaE(Yec 8 "addr")_ ex result rv eq_refl Run1)as(after&Mark&Tail).
assert(AtA:reached QG.entry_call start(YnI(Yh guestFn_get_account_optional))after).
{ eapply reached_child;[exact At|rewrite(proj1 installed_account_marks)at 2;exact(seq_right_run _ _ _ _ Mark)]. }
assert(After:reached(Yh guestFn_get_account_optional)ex(YnI(Yh guestFn_get_account_optional))after).
{ eapply reached_child;[exact(reached_root _ _)|rewrite(proj1 installed_account_marks)at 2;exact(seq_right_run _ _ _ _ Mark)]. }
set(mark:=ex).
assert(Entry:Yj mark=Yj ex)by reflexivity.
assert(Ca:Ygb after tx buf).
{ exact(Y46 mark after bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32)"addr" target Tables C(or_introl eq_refl)eq_refl Me Addr Mark). }
assert(Ex:mapped ex)by exact Me.
assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Me).
destruct(Yda2 mark after bs pl rows n bo arr tx log builder msg fence first target(Ycs ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(Y47 ex mark tx Entry A)High Fit Mm Addr Mark)as(Ra&Aa).
pose proof(Y9j mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target(Ycs ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(Yoa ex mark _ Entry B)(or_introl eq_refl)Mm Addr Mark)as Ba.
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydi mark after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
destruct(Yze _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- split;[eapply Ycs;[exact Hit|exact Ra]|exact(conj(YjJ after result _ _ Hit Ca)(Yd1 after result _ _ Hit(conj Aa Ba)))].
- assert(M2:mapped m)by(change(mapped(Yj m));rewrite Fm;exact Ma).
pose proof(Ycs after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(Yda2 m z bs pl rows n bo arr tx log builder msg fence first target Rm(Y47 after m tx Fm Aa)High Fit M2 K2 Write)as(Rz&Az).
pose proof(Y46 m z bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(YjJ after m _ _ Fm Ca) (or_introl eq_refl)eq_refl M2 K2 Write)as Cz.
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydi m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
pose proof(Y9j m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(Yoa after m _ Fm Ba)(or_introl eq_refl)M2 K2 Write)as Bz.
pose proof(Ya8 _ _ _ _ _ _ _ _ Where Run Read)as Ck.
assert(TimeIn:lower<=clock last)by lia.
destruct(Yfel input ctxt s0 k z last lower bs pl rows n bo arr tx log builder msg fence first buf target v D(QY.reached_trans _ _ _ _ _ _ At Where)U P Rz(conj Az Bz)Cz ltac:(unfold buf;pose proof(proj1 Order);lia)Floor K3 High Fit Read TimeIn)as(Rf&Cf&Ifin).
split;[eapply Ycs;[exact Final|exact Rf]|exact(conj(YjJ last result _ _ Final Cf)(Yd1 last result _ _ Final Ifin))].
Qed.
Import Qbs Qbi Q7s QajH.
  Theorem Yfen input ctxt s0 k s t ret target lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_get_account)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock t ->w2n YG<=w2n bs ->let buf:=YD bs in Yam s bs pl rows n bo arr tx log builder msg fence first ->Ygb s tx buf ->Yb2 s bs tx ->Yal bs tx ->Ya s(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->Yam t bs pl rows n bo arr tx log builder msg fence first/\Ygb t tx buf/\Yb2 t bs tx.
Proof.
intros D start At U P Time Sponge buf Tables C Idx Order Addr High Fit Run.
set(R:=fun u:state 64 HostMemory.HostMemory=>Yam u bs pl rows n bo arr tx log builder msg fence first/\Ygb u tx buf/\Yb2 u bs tx).
change(R t).
refine(YNY input ctxt s0 k(Yh guestFn_get_account)s s t ret R D At(reached_root _ _)(conj Tables(conj C Idx))_ _ _ _ Run).
- intros u v E(Ru&Cu&Iu);split;[exact(Ycs u v _ _ _ _ _ _ _ _ _ _ _ _ E Ru)|split;[exact(YjJ u v _ _ E Cu)|exact(Yd1 u v _ _ E Iu)]].
- intros u(Ru&_&_).
pose proof Ru as(hp&old&fresh&warm&H&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
exists hp;split;[exact H|split;[exact Al|split;[lia|exact Lim]]].
- intros u v hp next(Ru&Cu&Iu)HF.
pose proof Ru as(h0&old&fresh&warm&H0&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
pose proof(table_heap_before _ _ _ _ HF)as Hb.
unfold Yn in H0,Hb;rewrite Hb in H0;injection H0 as<-.
split;[exact(YJu u v _ _ _ _ _ _ _ _ _ _ _ _ hp next Ru HF)|split].
+exact(Yda4 u v hp next tx buf Cu Hb(table_heap_after _ _ _ _ HF)(proj1(table_heap_span _ _ _ _ HF))ltac:(lia) (table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(table_older_words _ _ _ _ HF)).
+exact(Ydbi u v bs pl rows n bo arr tx log builder msg fence first hp next Ru Iu Hb(table_heap_after _ _ _ _ HF)(proj1(table_heap_span _ _ _ _ HF)) (table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(fun a _ Ha=>table_older_words _ _ _ _ HF a Ha)).
- intros en last v Reach _ AddrP(Re&Ce&Ie)OptRun.
pose proof(Ya8 _ _ _ _ _ _ _ _ Reach Run OptRun)as Ck.
exact(Yfem input ctxt s0 k en last v target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At Reach)U P ltac:(lia)Sponge Re Ce Ie Order(AddrP target Addr)High Fit OptRun).
Qed.
End QbI0.
Module QbI1.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QT Qag QaW Qa7 Qbg Qd2 Qaf QJ QN QG QnX.
Import Base Classical.
Import lemmas.
Import extra.
Import asm.
Import Parameters.
Import QN QT QaP Qh5 Qeg QJ Qaf QmM QG Qhl Qgv QY Qj7 Qab.
Import alignment.
Import Qh7.
Import QN QT QJ Qaf QaM Qag Qc7 ProtectedGlobal.
Import Qa7 QY QaX QaT QG Qdh Qbg QaW Qcg.
Open Scope N_scope.
Local Fixpoint preceding_calls(p:prog 64):list funname:=if Yea p then[]else match p with|panLang.Seq a b|panLang.If _ a b=>preceding_calls a++preceding_calls b|panLang.While _ b|panLang.Dec _ _ _ b=>preceding_calls b|panLang.DecCall _ _ f _ b|panLang.Call(Some(_,Some(_,(_,b))))f _=>f::preceding_calls b|panLang.Call _ f _=>[f] |_=>[]end.
Local Fixpoint preceding_functions fuel seen pending:=match fuel,pending with|S k,f::tail=>if existsb(fun g=>bool_decide(g=f))seen then preceding_functions k seen tail else preceding_functions k(f::seen)(preceding_calls(YcMI f)++tail) |_,_=>seen end.
Local Definition before_names:=Eval vm_compute in preceding_functions 5000[](preceding_calls QG.entry_call).
Local Definition before_name f:=existsb(fun k=>bool_decide(k=f))before_names.
Local Definition Yfeo(p:prog 64):bool:=match p with panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "get_account")|_=>false end.
Local Example ext_after_initialization:forallb(cut_entry Yea Yfeo before_name)(functions guestAst)=true/\ Yfu Yea Yfeo before_name QG.entry_call=true/\ Yfu Yea Yfeo before_name(Yh guestFn_ext_code_of)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque functions keeps_key Qag.entry_ok forallb.
Local Opaque evaluate guestAst Yi.
  Theorem YPJ input ctxt s0 k s p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_ext_code_of)s ->reached(Yh guestFn_ext_code_of)s p u ->installed_key_address u.
Proof.
intros D start Site Later;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ext_after_initialization as(Closed&Init&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Init Bad Site)as(q&st&K&Visit&From).
pose proof(Yc3 Yea _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(bs&B&P).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(YJ _ _ C _ _ Visit)as Cs.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
exists bs;split;[rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full));exact B|rewrite(proj2(Yai _ _ Keeps _ _ _ _ Cs Stable Full));exact P].
Qed.
End QbI1.
Module QVM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qad Qab QU Qaa QZ Qh7 Qhx.
Import lemmas.
Import Qbk QaD.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qak Qac QbL Qbb Qay QgT QaK Qg7 Qau.
Import Qa8 QtD Qas.
Import Base.
Import words alignment.
Import panSem.
Import QaK Qau QaT Qad.
Import SourceSemantics Parameters.
Import Qan Qah QQ Qai QJ QaK QN QG Qad.
Import SourceSemantics.
Import Qai.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Import QQ QY Qg4 QaX Qad Qah QaT QG QZ QU Qaa Qac Qak Qhf Qan QaD QbY Qab Qay Qau Qfw Qa8 QaK Qbs.
Import Ast HostMemory.
Import QaD QT QU Qan Qah QQ Qac QgT Qab QJ QY QaK QN QG Qbs Qad Qak.
Import asm.
Import QiF Qc2 Qa3 Qoa Qa6 Qbm Qak QY Qcl Qah QG.
Import ProtectedGlobal.
Import QdD QLu QaM QIL Qadp.
Import QZ Qaa Qau QaD QT QU QQ Qac QJ Qab QN QaT Qad Qa8 Qg7.
Import Qbu Qa9 Qbk Qao QaK Qay Qxx QtD QgT Qeh Qgo.
Import Parameters SourceSemantics.
Import QN QT QnJ Qaa QZ QaK Qau Qa8 QaT Qad QgT Qbs.
Import extra.
Import QaP Qaa Qh5 Qeg QmM Qai Qhl Qgv QY Qj7 Qh7 Qbk QaT QZ Qan Qac QaYE.
Import Qbs.
Import QaK Qxx QtD QgT Qeh QN QT Qad Qak QaD QG QQ QJ QaM Qab QU QbM.
Import option.
Import ProtectedGlobal QaH.
Import Qad QN QU QQ QT QJ.
Import alist.
Import panProps.
Import Qgb QaM QvB QG Qah.
Import ProtectedGlobal.
Import QY Qan Qak Qc7 QkC QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qad Qbb QU Qao QZ Qa6 Qaa QN QT QnJ QQ Qab Q2f Qac QPr.
Import SourceAllocation.
Import QaH.
Import Qa9.
Import QeU.
Import Qbs.
Import QaK QU2.
Import Qhz QlD Qi7 Qo3.
Import QqO.
Import QDC QjT QaR QRI.
Import Qbq Qai.
Import QdD QwY Qjf QiS Qjz.
Import Qos.
Import Q9c Q0J Qay Qgk Ql8 QV5.
Import SiteTracker.
Import QaP.
Import MessageFields.
Import QbM.
Import QD7 Q2f Qad Qbz QmG QQa.
Import QaM QeL QZO.
Import QbF2 QaD.
Import QPa QG QPO Qoz Qtb QbL Qak QBG Qcu QsL QU5 QY Qa4 Qab.
Import QaU Qkt.
Import Qbn Qa9F QE6 Qa3D.
Import Qky QAt QsY.
Import Qah QPj Qff QfX.
Import ProtectedGlobal.
Import FrameIterationWork Qex.
Import Qdu Qkj Qfs Qwi QN QT QU Qaa QZ Qao QQ Qbu Qa6 Qgz Qub Qbb Qa3 Qard QJ Qac Qcl Qbm QiF Qc2.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ Qpg.
Import QG QZ QfG QaH QY Qa4 QaR Qab QaD Qak.
Import Qff Qac FrameIterationWork QeU.
Import Qbq QaX Qcu Qeg Qai.
Import Q0J Qah QbCU QbCY QbCX Qgk QaU Q9c QbCP.
Import ProtectedGlobal.
Import QT QN QJ Qao Qaa QU QdD QQ QbCe Qo7 QbCk Qi7 Qbm Qc2 Qcl QiF Qard Qbu Qem.
Import QeL SiteTracker.
Import Qrl QbDO Qo3 QAt Qbz QaK Qay Qbb.
Import list.
Import QbDS QV5 Qbz QAt QdL Qqo.
Import Qmk.
Import QiF Qj4 QfR.
Import QG5.
Import Q4M QT QN QU QZ QQ Qa6 Qao Qaa.
Import ProtectedGlobal Qab.
Import QPr QD7.
Import ffi.
Import Qzk Qex QvO.
Import QPr QnJ.
Import Qit.
Import QD7 QsL.
Import Qh5 Qgn.
Import QaP QXJ Qbb QadP Qwi Qub Qgz QbC8.
Import QbD2 Q9c Qfs Qkj Qbz QfX Qff QeU.
Import Qfv Qhz QiS Qjf Qaqq.
Import QhS QaU Qdu Qbn Qjz QAt QjT Qc7.
Import ProtectedGlobal.
Import Qak Qg4 QaX Qac Qhf QbY Qfw Qa8 Qa9 Qxx QiF Qc2 Qa3 Qoa Qbu Qcl QLu.
Import QIL.
Import Q0h.
Import QaH FrameIterationWork.
Import QaR Qa4 QY QLT QCI.
Import QU Qj4 QbL QsC Qmk Qao.
Import MessageFields Qaa.
Import QG5.
Import QZ Qab.
Import Qah QG Qbm Qa6 Qan Qai QT QaM QbZ QQ QSV QN QJ.
Import Qky Qbq Qad Qos QaT Qau QCb Qay Qgo QSt Qg7 Qlk QSK Qkl QsY QdD QqO QkQ Qbk QcV Qod QgT.
Import QaK QtD Qeh QjI QbM Qbs QaD.
Import Qjc QbHz QbI0 QbI1.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Theorem Yfep input ctxt s0 k ex ef v lower o root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first ex ->Yam ex bs pl rows n bo arr tx log builder msg fence first ->Ygb ex tx(YD bs) ->Yb2 ex bs tx ->Yal bs tx ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->rj_inv o ev rec tail l bs tx msg fence first ef.
Proof.
intros D start At U P Time Sponge N Ix RM C Idx Order Addr High Fit Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yiz _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(Yj0 ex en o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as Ien.
destruct(Yfq en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
assert(Idxen:Yb2 en bs tx)by exact(Yd1 ex en _ _ eq_refl Idx).
assert(Key:Yem en bs tx target)by(left;exact(conj High Fit)).
destruct(Ygr en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya8 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycs ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(YPL input ctxt s0 k en z v1 lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(QY.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia)N Ien RMen Sponge _ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
destruct(Yfen input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(YjJ ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
pose proof(Yj0 z u1 o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)as I1.
assert(RM1:Yam u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycs z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:Ygb u1 tx(YD bs))by exact(YjJ z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Yj0 last1 ef o root stack ev rec tail l bs tx msg fence first N Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yiz _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
pose proof(Yj0 u1 en2 o root stack ev rec tail l bs tx msg fence first N eq_refl I1)as Ien2.
assert(RM2:Yam en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycs u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:Ygb en2 tx(YD bs))by exact(YjJ u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YPJ input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(Yfej en2 z2 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first v2 N Ien2 RM2 C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Iz2.
apply(Yj0 last2 last1 o root stack ev rec tail l bs tx msg fence first N Ft2).
assert(Ck:Yeh(effect_function YcP 1)(panLang.Return(panLang.Var Local(strlit "c")))=true)by(vm_compute;reflexivity).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
exact(Yue u2 last2 o root stack ev rec tail l bs tx msg fence first _ 1 _ Ck(path_mapped _ _ _ _ Mx Next2)N(Yj0 z2 u2 o root stack ev rec tail l bs tx msg fence first N eq_refl Iz2)Tail2 Logic.I).
Qed.
Import QSt Qlk.
Local Opaque Yi guestAst evaluate.
  Theorem Yfeq {F}(s t:state 64 F)ev bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first buf r addr ret:YH ev ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Ygb s tx buf ->mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 168=Word(Yq r) ->Yl s msg 152=Word(Yq r) ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Ygb t tx buf.
Proof.
intros Fr RM C M Ev S168 S152 Addr Run.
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
pose proof(YdZz en fin bs pl rows n bo arr tx log builder msg fence first buf warm_fields(Build_record_table 152 20 24 4)tab addr(n2w 1)rv(Ycs s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)(Yxa s en _ _ C eq_refl eq_refl eq_refl eq_refl)(or_introl eq_refl)eq_refl S152 M eq_refl eq_refl eq_refl SetCall)as Cf.
assert(FrT:Yj t=Yj fin)by(now rewrite EndFrame,Inner).
exact(YjJ fin t _ _ FrT Cf).
Qed.
  Theorem Yfer {F}(s t:state 64 F)ev bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first buf r addr c ret:YH ev ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Ygb s tx buf ->mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 168=Word(Yq r) ->Yl s msg 152=Word(Yq r) ->Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->evaluate(Yh guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->Ygb t tx buf.
Proof.
intros Fr RM C M Ev S168 S152 Addr Cw Run.
change(evaluate(panLang.Seq(panLang.If YKz Y08 panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaE(panLang.If YKz Y08 panLang.Skip)_ s t ret eq_refl Run)as(u&Guard&End).
assert(EndFrame:Yj t=Yj u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
apply(YjJ u t _ _ EndFrame).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YKz eval]in Guard;unfold Ya in Cw;rewrite Cw in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(Ydi s u None _ _ Guard)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &WCall&Inner&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(Yfeq en fin ev bs pl rows n bo arr tx log builder msg fence first buf r addr rv Fr(Ycs s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)(Yxa s en _ _ C eq_refl eq_refl eq_refl eq_refl)M Ev S168 S152 eq_refl WCall)as Cf.
exact(YjJ fin u _ _ Inner Cf).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as<-;exact C.
Qed.
  Lemma Yfes {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c buf:mapped s ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->Ygb s tx buf ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s(strlit "c")c ->evaluate(YxL,s)=(None,t) ->Ygb t tx buf.
Proof.
intros M(N&Ix&LF&LH)C Addr Cw E.
destruct(YaL _ _ _ N)as((Fr&_&_) &_).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YyR s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yl s ev 168=Word(Yq a))by(rewrite TA;apply Ybt).
assert(S152:Yl s msg 152=Word(Yq a))by(rewrite TA,(proj1 Links);apply Ybt).
destruct(Ydi s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,Cw;rewrite Addr,Cw in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(Yfer en z ev bs pl rows n bo arr tx log builder msg fence first buf a(ev+n2w 240)%w c rv Fr(Ycs s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)(Yxa s en _ _ C eq_refl eq_refl eq_refl eq_refl)M Act S168 S152 eq_refl eq_refl Body)as Cz.
exact(YjJ z t _ _ Ft Cz).
Qed.
  Theorem Yfet input ctxt s0 k fb chg T h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq chg(panLang.Seq YxL(panLang.DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]T))))) ->Yeh(effect_function YcP 3)T=true ->Yeh(effect_function YcP 2)chg=true ->keeps_local(strlit "addr")chg=true ->keeps_local(strlit "c")chg=true ->Yal bs tx ->reached QG.entry_call start fb h ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->rj_inv h ev rec tail l bs tx msg fence first t.
Proof.
intros D start Shape Ct Cc Ka Kc Order Root Bh Sponge U P Run Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaL _ _ _ N)as((Fr&_&_) &_).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YfeJ _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[Done|(u1&l1&S1&M1&B1&R1&F1)];[exact Done|apply(Yj0 l1 t h root stack ev rec tail l bs tx msg fence first N F1)].
destruct(YfeK _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2&A2&_&R2&F2);apply(Yj0 l2 l1 h root stack ev rec tail l bs tx msg fence first N F2).
destruct(YfeL _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[Done|(u3&l3&c&S3&M3&B3&Loc3&R3&F3)];[exact Done|apply(Yj0 l3 l2 h root stack ev rec tail l bs tx msg fence first N F3)].
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(Yue u3 l3 h root stack ev rec tail l bs tx msg fence first chg 2 _ Cc M3 N I3 E Lf). }
pose proof(Yue u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YrN chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ytm chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeN _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeN _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlH _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YWC u4 l3 o M4 E5 Good). }
destruct(YfeM u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5&RM5&Idx5&Loc5).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
pose proof(Yfes u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(YD bs)M4(conj N(conj I4(conj LF4(proj2 IS4))))(proj1(proj2(proj1(proj2 IS4))))A4 C4 E5)as Cache5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yiz _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YpA(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(Yis(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(Yj0 last l3 h root stack ev rec tail l bs tx msg fence first N Ft).
pose proof(Yj0 u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya8 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Yfep input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first _ D(QY.reached_trans _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge N Ien(Ycs u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5) (YjJ u5 en _ _ eq_refl Cache5)(Yd1 u5 en _ _ eq_refl Idx5)Order Kaddr Hi Fit Body)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(Yue u6 last h root stack ev rec tail l bs tx msg fence first T 3 r Ct(path_mapped _ _ _ _ Ms Next)N(Yj0 z u6 h root stack ev rec tail l bs tx msg fence first N eq_refl Iz)Tail Lf).
Qed.
Definition size_tail:prog 64:=match site[nested;nested;nested;right_seq;right_seq](Yh guestFn_op_extcodesize)with panLang.DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition YAt:prog 64:=match site[nested;nested;nested](Yh guestFn_op_extcodesize)with panLang.Seq p _=>p|_=>panLang.Skip end.
Example op_extcodesize_shape:Yh guestFn_op_extcodesize=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq YAt(panLang.Seq YxL(panLang.DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]size_tail))))).
Proof. reflexivity. Qed.
Example size_checks:Yeh(effect_function YcP 3)size_tail=true/\Yeh(effect_function YcP 2)YAt=true/\ keeps_local(strlit "addr")YAt=true/\keeps_local(strlit "c")YAt=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
  Theorem Yfeu input ctxt s0 k h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yal bs tx ->reached QG.entry_call start(Yh guestFn_op_extcodesize)h ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_op_extcodesize,h)=(r,t) ->Yah r ->lower<=clock t ->rj_inv h ev rec tail l bs tx msg fence first t.
Proof.
intros D start Order.
destruct size_checks as(Ct&Cc&Ka&Kc).
exact(Yfet input ctxt s0 k _ YAt size_tail h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_extcodesize_shape Ct Cc Ka Kc Order).
Qed.
    End QVM.
Module QbI2.
Import asm.
Import Qad Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Open Scope N_scope.
Import Parameters.
Import QY QG.
Import SourceSemantics.
Import Qkl Qbz Qao Qa9 Qan QaV.
Local Opaque evaluate guestAst Yi.
Import Qjc QiP Qar Qp6 Qab.
Import extra.
Import QbH5 QajQ QVM QbE.
Theorem Yfev input ctxt s0 k sys en z target v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ext_code_of)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->YZ en ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b en ->Ya en(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yh guestFn_ext_code_of,en)=(Some(panSem.Return v),z) ->YZ z/\(Yae en ev ->Yae z ev) /\exists aa ak,Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak z.
Proof.
intros D start main Sys Site U P Time Sponge Order Arena(N&J&LF&Ix&Handles)Key Hi Fit Run.
destruct(YaL _ _ _ N)as((Fr&_&_) &_).
assert(Setup:Ygh en ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ split;[exact Arena|split].
- destruct(Yfq en ev rec(proj1(proj1 J)))as(sp&Top&_&Bound).
destruct(proj1 LF)as(_&_&_&base&ht&cap&fp&top&_&_&_&_&_&_&_&T&Fp&_&Le&_).
rewrite T in Top;injection Top as<-;exists fp,top;auto.
- split;[exact(proj1 LF)|split;[exact(proj2(proj2(proj2 LF)))|exists a,b;exact(proj2 LF)]]. }
pose proof Ix as(R&Cache&Ac&Bl).
pose proof(YaP _ _ _ _ Site)as Ck;rewrite Run in Ck.
pose proof(Yfep input ctxt s0 k en z v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first target D(reached_trans _ _ _ _ _ _ Sys Site)U P(N.le_trans _ _ _ Time Ck)Sponge N J R Cache(conj Ac Bl)Order Key Hi Fit Run)as Jz.
pose proof(Ydbt input ctxt s0 k sys en z lower target v bs pl rows n bo arr tx log builder msg fence first D Sys Site U P Time Sponge R Bl Ac Cache Order Key Hi Fit Run)as Iz.
destruct(Yfd6 input ctxt s0 k sys en en z target v ev rec ev lower bs pl rows n bo arr tx log builder msg fence first D Sys Site(reached_root _ _)U P Time Sponge Ix Order Key(or_introl(conj Hi Fit))Fr Fr(N.le_refl _)Setup Handles Run)as((Az&_&St&_&aa&ak&Lz) &Hz&Buf).
split;[exact Az|split;[exact Buf|]].
exists aa,ak;exact(conj N(conj Jz(conj(conj St Lz)(conj Iz Hz)))).
Qed.
Theorem Yfew input ctxt s0 k sys en z target v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ext_code_of)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->YZ en ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b en ->Ya en(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yh guestFn_ext_code_of,en)=(Some(panSem.Return v),z) ->exists aa ak,Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak z.
Proof.
intros D start main Sys Site U P Time Sponge Order Arena B Key Hi Fit Run.
exact(proj2(proj2(Yfev input ctxt s0 k sys en z target v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Sys Site U P Time Sponge Order Arena B Key Hi Fit Run))).
Qed.
End QbI2.
Module QbI3.
Import asm.
Import Qad Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Open Scope N_scope.
Import Parameters.
Import QQ QY QG.
Import SourceSemantics.
Import QbFU QjI Qkl Qbz QsY Qky QaU Qao QdD QqO Qgo Qa9 Qan Qah Qac.
Local Opaque evaluate guestAst Yi.
Import Qjc QiP Qab.
Import extra.
Import QeU.
Import QXk QbHy QbFU Qod Qbn QcV QfX Qff Qaw Qeh QbM QjI.
Lemma Yfex {F}(o x y:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first:Yj y=Yj x -> (exists a b,Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x) ->exists a b,Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b y.
Proof.
intros Frame(a&b&B);exists a,b;exact(Ygq o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Frame B).
Qed.
Lemma YPo {F}(o x y:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b stmt fuel r:Yeh(effect_function YcP fuel)stmt=true ->mapped x ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->evaluate(stmt,x)=(r,y) ->YaZ r ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b y.
Proof.
intros Check M(N&J&LF&LH)Run Good.
destruct(YaL _ _ _ N)as((Fr&_&_) &_).
split;[exact N|split;[exact(Yue x y o root stack ev rec tail l bs tx msg fence first stmt fuel r Check M N J Run Good)|split]].
- exact(Ytm stmt x y ev rec fuel r bs pl rows n bo arr tx log builder msg fence first a b Check M Fr LF Run Good).
- exact(proj2(YrN stmt x y ev rec fuel r bs pl rows n bo arr tx log builder msg fence first Check M Fr(conj(proj1 LF)LH)Run Good)).
Qed.
Import QbI2.
Definition YxJ(ext:bool):=if ext then strlit "ext_code_of" else strlit "get_account".
Definition YCm(ext:bool):=Yh(if ext then guestFn_ext_code_of else guestFn_get_account).
Definition YSp(ext:bool):=if ext then Comb[One;One]else One.
Theorem Yfey input ctxt s0 k fb T chg(ext:bool)sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq chg(panLang.Seq YxL(panLang.DecCall(if ext then strlit "code" else strlit "a")(YSp ext)(YxJ ext)[panLang.Var Local(strlit "addr")]T))))) ->Yeh(effect_function YcP 3)T=true -> (Yeh(effect_function YcP 2)chg=true/\ keeps_local(strlit "addr")chg=true/\keeps_local(strlit "c")chg=true) ->reached QG.entry_call start main sys ->reached main sys fb h ->lower<=clock(snd(evaluate(main,sys))) ->Yal bs tx ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->exists aa ak,Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak t.
Proof.
intros D start main Shape Ct Ch Sys At Time Order Bh Sponge U P Run Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaL _ _ _ N)as((Fr&_&_) &_).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YfeZ _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[(Done&_)|(u1&l1&_&S1&M1&B1&_&_&_&R1&F1)];[exists a,b;exact Done|apply(Yfex h l1 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first F1)].
destruct(YfeK _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2&A2&_&R2&F2);apply(Yfex h l2 l1 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first F2).
destruct(Yfea _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[(Done&_)|(u3&l3&c&S3&M3&B3&_&_&Loc3&R3&F3)];[exists a,b;exact Done|apply(Yfex h l3 l2 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first F3)].
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exists a,b;exact(YPo h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b chg 2 _ Cc M3 B3 E Lf). }
pose proof(Yue u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YrN chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ytm chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeN _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeN _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlH _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YWC u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YxL u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya8 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YJF start u4 lower(strlit "c")M0(Yac _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YMp u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&_&_&aa&ak&B5).
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yiz _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(YxJ ext)=Some([(strlit "addr",One)],(YCm ext,YSp ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YpA(YxJ ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(Yis(YxJ ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(Yfex h last l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first Ft).
pose proof(Yj0 u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(Yfq en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya8 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Ygq h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
assert(Site:reached main sys(YCm ext)en).
{ eapply reached_trans;[exact At|rewrite Shape;exact In]. }
assert(Post:exists a1 b1,Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 z).
{ destruct ext.
- exact(Yfew input ctxt s0 k sys en z(ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Sys Site U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body).
- assert(Key:Yem en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(Ygr en bs tx _(Yd1 u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
destruct Ben as(_&_& (_&Len) &Hen).
destruct(YfZE input ctxt s0 k sys en z(ev+n2w 240)%w v ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak D Sys Site U P Time Sponge Order Hen Kaddr Key Fr Len Spen ltac:(pose proof(YaL _ _ _ N)as((_&Gap&_) &_);lia)Body)as(Hz&Lz).
pose proof(YPL input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1 Len)Sponge _ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
exists aa,ak;exact(conj N(conj Iz(conj(conj(proj1(proj1(proj1 Iz)))Lz)Hz))). }
destruct Post as(a1&b1&Bz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exists a1,b1;exact(YPo h u6 last root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 T 3 r Ct(path_mapped _ _ _ _ Ms Next)(Ygq h z u6 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl Bz)Tail Lf).
Qed.
End QbI3.
Module QbI4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Open Scope N_scope.
Import Parameters.
Import QQ.
Import SourceSemantics.
Import Qbz QaU Qao QZ.
Local Opaque evaluate guestAst Yi.
Import Qjc QiP Qab.
Import extra.
Import QXk QbM.
Import Qbc QbE.
Definition copy_bindings(q:prog 64):prog 64:= (panLang.DecCall(strlit "av") (Comb[One;One;One;One]) (strlit "stack_pop") [] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked") [(panLang.Var Local(strlit "av"))] (panLang.DecCall(strlit "mstart") (Comb[One;One;One;One]) (strlit "stack_pop") [] (panLang.DecCall(strlit "cstart") (Comb[One;One;One;One]) (strlit "stack_pop") [] (panLang.DecCall(strlit "size") (Comb[One;One;One;One]) (strlit "stack_pop") [] (panLang.DecCall(strlit "n")One(strlit "sat_word") [(panLang.Var Local(strlit "size"))] (panLang.DecCall(strlit "w")One(strlit "words_of") [(panLang.Var Local(strlit "n"))] (panLang.DecCall(strlit "x") (Comb[One;One]) (strlit "extend_memory_cost1") [(panLang.Var Local(strlit "mstart")); (panLang.Var Local(strlit "size"))] (panLang.DecCall(strlit "acc")One(strlit "access_gas_cost") [(panLang.Var Local(strlit "addr"))] (panLang.DecCall(strlit "cost")One(strlit "add_sat") [(Op asm.Add[(panLang.Var Local(strlit "acc")); (panLang.Const(n2w 100)); (Panop panLang.Mul[(panLang.Const(n2w 3)); (panLang.Var Local(strlit "w"))])]); (RField 0(panLang.Var Local(strlit "x")))]q)))))))))).
Import QZ4.
Lemma YB7 {F}(x y z:state 64 F)ev:meter_cells x y ev ->meter_cells y z ev ->meter_cells x z ev.
Proof. intros A B i I;exact(eq_trans(B i I)(A i I)). Qed.
Import QNq.
Lemma YOi {F}(s t u:state 64 F):YlS s t ->YlS t u ->YlS s u.
Proof.
intros(G&D&B&W)(G' &D' &B' &W').
refine(conj(eq_trans G' G)(conj(eq_trans D' D)(conj(eq_trans B' B)_))).
intros a I;exact(eq_trans(W' a I)(W a I)).
Qed.
Theorem Yfez {F}(h t:state 64 F)q r root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:mapped h ->Yae h ev ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->evaluate(copy_bindings q,h)=(r,t) ->Yah r ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\(meter_cells h t ev/\YlS h t) /\Yae t ev \/exists u last c,reached(copy_bindings q)h q u/\mapped u/\Yae u ev/\Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\(meter_cells h u ev/\YlS h u) /\ Ya u(strlit "addr")(ev+n2w 240)%w/\Ya u(strlit "acc")c/\ evaluate(q,u)=(r,last) /\Yj t=Yj last.
Proof.
intros Ms Buf0 Bh Run Good.
set(Post:=fun t:state 64 F=>Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\(meter_cells h t ev/\YlS h t) /\Yae t ev \/exists u last c,reached(copy_bindings q)h q u/\mapped u/\Yae u ev/\Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\(meter_cells h u ev/\YlS h u) /\ Ya u(strlit "addr")(ev+n2w 240)%w/\Ya u(strlit "acc")c/\ evaluate(q,u)=(r,last) /\Yj t=Yj last).
change(Post t).
assert(Back:forall x y,Yj y=Yj x ->Post x ->Post y).
{ intros x y Frame[(Fin& (K&H) &Bt)|(u&last&c&A&M&Buf&I&K&D&C&E&Eq)].
- left;split;[exact(Ygq h x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Frame Fin)|].
split;[|change(Yae(Yj y)ev);rewrite Frame;exact Bt].
split;[|exact(YfeW h x y Frame H)].
intros i Off;unfold Yl;rewrite(f_equal(@memory 64 _)Frame:memory y=memory x);exact(K i Off).
- right;exists u,last,c;exact(conj A(conj M(conj Buf(conj I(conj K(conj D(conj C(conj E(eq_trans Frame Eq))))))))). }
assert(P0:YlS h h)by(repeat split;intros;reflexivity).
assert(G0:meter_cells h h ev)by(intros i I;reflexivity).
pose proof(reached_root(copy_bindings q)h)as S0.
unfold copy_bindings in S0,Run.
destruct(YfeZ _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[(Done& (K&H) &Bt)|(u1&l1&v1&S1&M1&B1& (K1&H1) &Keep1&L1&R1&F1)];[left;exact(conj Done(conj(conj(YB7 h h _ ev G0 K)(YOi h h _ P0 H))(Bt Buf0)))|].
apply(Back _ _ F1).
pose proof(YB7 h h u1 ev G0 K1)as G1.
pose proof(YOi h h u1 P0 H1)as P1.
pose proof(Keep1 Buf0)as Buf1.
destruct(Yfec _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2& (K2&H2) &Keep2&A2&_&R2&F2).
apply(Back _ _ F2).
pose proof(YB7 h u1 u2 ev G1 K2)as G2.
pose proof(YOi h u1 u2 P1 H2)as P2.
pose proof(Keep2 Buf1)as Buf2.
destruct(YfeZ _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S2 B2 R2 Good)as[(Done& (K&H) &Bt)|(u3&l3&v3&S3&M3&B3& (K3&H3) &Keep3&L3&R3&F3)];[left;exact(conj Done(conj(conj(YB7 h u2 _ ev G2 K)(YOi h u2 _ P2 H))(Bt Buf2)))|].
apply(Back _ _ F3).
pose proof(YB7 h u2 u3 ev G2 K3)as G3.
pose proof(YOi h u2 u3 P2 H3)as P3.
pose proof(Keep3 Buf2)as Buf3.
destruct(YfeZ _ h u3 l3 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S3 B3 R3 Good)as[(Done& (K&H) &Bt)|(u4&l4&v4&S4&M4&B4& (K4&H4) &Keep4&L4&R4&F4)];[left;exact(conj Done(conj(conj(YB7 h u3 _ ev G3 K)(YOi h u3 _ P3 H))(Bt Buf3)))|].
apply(Back _ _ F4).
pose proof(YB7 h u3 u4 ev G3 K4)as G4.
pose proof(YOi h u3 u4 P3 H4)as P4.
pose proof(Keep4 Buf3)as Buf4.
destruct(YfeZ _ h u4 l4 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S4 B4 R4 Good)as[(Done& (K&H) &Bt)|(u5&l5&v5&S5&M5&B5& (K5&H5) &Keep5&L5&R5&F5)];[left;exact(conj Done(conj(conj(YB7 h u4 _ ev G4 K)(YOi h u4 _ P4 H))(Bt Buf4)))|].
apply(Back _ _ F5).
pose proof(YB7 h u4 u5 ev G4 K5)as G5.
pose proof(YOi h u4 u5 P4 H5)as P5.
pose proof(Keep5 Buf4)as Buf5.
assert(Ar6:arithmetic_reader 5(strlit "sat_word")=true)by(vm_compute;reflexivity).
destruct(Yfeb _ h u5 l5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "sat_word")_ _ r Ar6 Ms S5 B5 R5 Good)as[(Done& (K&H) &Bt)|(u6&l6&v6&S6&M6&B6& (K6&H6) &Keep6&L6&R6&F6)];[left;exact(conj Done(conj(conj(YB7 h u5 _ ev G5 K)(YOi h u5 _ P5 H))(Bt Buf5)))|].
apply(Back _ _ F6).
pose proof(YB7 h u5 u6 ev G5 K6)as G6.
pose proof(YOi h u5 u6 P5 H6)as P6.
pose proof(Keep6 Buf5)as Buf6.
assert(Ar7:arithmetic_reader 5(strlit "words_of")=true)by(vm_compute;reflexivity).
destruct(Yfeb _ h u6 l6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "words_of")_ _ r Ar7 Ms S6 B6 R6 Good)as[(Done& (K&H) &Bt)|(u7&l7&v7&S7&M7&B7& (K7&H7) &Keep7&L7&R7&F7)];[left;exact(conj Done(conj(conj(YB7 h u6 _ ev G6 K)(YOi h u6 _ P6 H))(Bt Buf6)))|].
apply(Back _ _ F7).
pose proof(YB7 h u6 u7 ev G6 K7)as G7.
pose proof(YOi h u6 u7 P6 H7)as P7.
pose proof(Keep7 Buf6)as Buf7.
assert(Ar8:arithmetic_reader 5(strlit "extend_memory_cost1")=true)by(vm_compute;reflexivity).
destruct(Yfeb _ h u7 l7 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "extend_memory_cost1")_ _ r Ar8 Ms S7 B7 R7 Good)as[(Done& (K&H) &Bt)|(u8&l8&v8&S8&M8&B8& (K8&H8) &Keep8&L8&R8&F8)];[left;exact(conj Done(conj(conj(YB7 h u7 _ ev G7 K)(YOi h u7 _ P7 H))(Bt Buf7)))|].
apply(Back _ _ F8).
pose proof(YB7 h u7 u8 ev G7 K8)as G8.
pose proof(YOi h u7 u8 P7 H8)as P8.
pose proof(Keep8 Buf7)as Buf8.
destruct(Yfea _ h u8 l8 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S8 B8 R8 Good)as[(Done& (K&H) &Bt)|(u9&l9&v9&S9&M9&B9& (K9&H9) &Keep9&L9&R9&F9)];[left;exact(conj Done(conj(conj(YB7 h u8 _ ev G8 K)(YOi h u8 _ P8 H))(Bt Buf8)))|].
apply(Back _ _ F9).
pose proof(YB7 h u8 u9 ev G8 K9)as G9.
pose proof(YOi h u8 u9 P8 H9)as P9.
pose proof(Keep9 Buf8)as Buf9.
assert(Ar10:arithmetic_reader 5(strlit "add_sat")=true)by(vm_compute;reflexivity).
destruct(Yfeb _ h u9 l9 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "add_sat")_ _ r Ar10 Ms S9 B9 R9 Good)as[(Done& (K&H) &Bt)|(u10&l10&v10&S10&M10&B10& (K10&H10) &Keep10&L10&R10&F10)];[left;exact(conj Done(conj(conj(YB7 h u9 _ ev G9 K)(YOi h u9 _ P9 H))(Bt Buf9)))|].
apply(Back _ _ F10).
pose proof(YB7 h u9 u10 ev G9 K10)as G10.
pose proof(YOi h u9 u10 P9 H10)as P10.
pose proof(Keep10 Buf9)as Buf10.
right;exists u10,l10,v9;split;[exact S10|split;[exact M10|split;[exact Buf10|split;[exact B10|split;[exact(conj G10 P10)|]]]]].
split.
- unfold Ya in*.
rewrite L10,L9,L8,L7,L6,L5,L4,L3.
repeat(rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|clear Ne]).
exact A2.
- split;[|exact(conj R10 eq_refl)].
unfold Ya;rewrite L10,L9,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|exfalso;exact(No eq_refl)].
Qed.
End QbI4.
Module QbI5.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QQ.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT Qe7.
Import Ast.
Import QdL Qa1T.
Import backend_common.
Import Qax Qvp Qoa QuY.
Local Opaque Yi evaluate.
Import QvJ QZ QaG Qao QaeN Qq6.
Local Opaque YT6.
Import QaeD Qbc Qwu Qi7 QvK QjF QvJ QdF Qow QiH Qaa.
Local Opaque Yi evaluate.
Import Qa3 QaU QbDB QbDC Qem QarV.
  Theorem Yff0 {F}(s t:state 64 F)rv ev(base:word 64)a b c d h i j k:mapped s ->YH ev ->YF s ev ->FLOOKUP(locals s)(strlit "base")=Some(ValWord base) ->FLOOKUP(locals s)(strlit "start")=Some(Yjv a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(Yjv h i j k) ->YdK s ev ->evaluate(Yh guestFn_charge_with_memory,s)=(Some(panSem.Return rv),t) ->YdK t ev.
Proof.
intros M Fr Ev Bs Sa Sz(len&Len&Al)Run.
destruct(YtQ ev Fr)as(Hi&_);change scratchEnd with 2965299200 in Hi.
unfold Yh in Run;cbn[guestFn_charge_with_memory body]in Run.
destruct(YdHt s t _ rv a b c d h i j k M Sa Sz Run)as(f&dl&mid&last&Mm&MG&Lmid&Tail&Mtl&Gtl&Bd&Ald&Cov).
pose proof(f_equal fst MG:memory mid=memory s)as Mmid;pose proof(f_equal snd MG:globals mid=globals s)as Gmid.
  destruct(Ybc _ _ _ _ _ _ _ _ Tail)as(vs&pc&ls&rt&val&z&u&Args&Look&Add&Tail2&Elast).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lmid in Args;rewrite !FLOOKUP_UPDATE in Args;cbn in Args;rewrite Bs in Args;cbn in Args;injection Args as<-.
assert(FnA:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),FnA in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Add with evaluate(_,?en)=_=>set(aen:=en)in Add end.
assert(Ha:Ya aen(strlit "a")base)by(unfold aen,Ya;cbn;reflexivity).
assert(Hb:Ya aen(strlit "b")f)by(unfold aen,Ya;cbn;reflexivity).
pose proof(evaluate_code_invariant _ _ _ _ Add)as Cz.
  lazymatch type of Tail2 with evaluate(_,?st)=_=>set(w:=st)in Tail2 end.
destruct(Yrk _ _ _ _ _ _ Tail2)as(vs2&pc2&ls2&sh2&v2&z2&Ar2&Lr2&Cr2&Tail3).
cbn[extra.OPT_MMAP eval]in Ar2;unfold w in Ar2;cbn[set_var set_locals locals]in Ar2;rewrite FLOOKUP_UPDATE in Ar2;cbn in Ar2.
assert(Vw:exists tot,val=ValWord tot).
{ destruct(decide(val=ValWord YjW))as[->|NE];[eexists;reflexivity|].
destruct(Y8w aen z base f val Ha Hb Add NE)as(sum& -> &_);eexists;reflexivity. }
destruct Vw as(tot& ->);injection Ar2 as<-.
assert(FnG:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
assert(Cw:code w=Yi)by(unfold w;cbn[set_var set_locals code];rewrite Cz;exact(proj1 Mm)).
unfold lookup_code in Lr2;rewrite Cw,FnG in Lr2;destruct(_&&_)%bool in Lr2;[injection Lr2 as<- <- <-|discriminate Lr2].
lazymatch type of Cr2 with evaluate(_,?en)=_=>set(gen:=en)in Cr2 end.
pose proof(YdD _(Yb3 5)_ add_read_only aen z _ ltac:(exact(proj1 Mm))Add)as DataA.
pose proof(f_equal fst DataA:memory z=memory aen)as Mz;pose proof(f_equal snd DataA:globals z=globals aen)as Gz.
assert(Mgen:memory gen=memory s)by(unfold gen,w;cbn[memory set_var set_locals dec_clock set_clock];rewrite Mz;exact Mmid).
assert(Ggen:globals gen=globals s)by(unfold gen,w;cbn[globals set_var set_locals dec_clock set_clock];rewrite Gz;exact Gmid).
assert(EvG:FLOOKUP(globals gen)(strlit "ev")=Some(ValWord ev))by(rewrite Ggen;exact Ev).
destruct(YI6 gen z2 ev v2 EvG Cr2)as(Gz2&Mz2).
  destruct(Yrk _ _ _ _ _ _ Tail3)as(vs3&pc3&ls3&sh3&v3&z3&Ar3&Lr3&Cr3&Tail4).
cbn[extra.OPT_MMAP eval set_locals locals]in Ar3;unfold w in Ar3;cbn[set_var set_locals locals]in Ar3;rewrite FLOOKUP_UPDATE in Ar3;cbn in Ar3.
rewrite Lmid,FLOOKUP_UPDATE in Ar3;cbn in Ar3;injection Ar3 as<-.
assert(FnE:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yh guestFn_extend_memory,One)))by(vm_compute;reflexivity).
assert(Cz2:code z2=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Cr2);exact Cw).
unfold lookup_code in Lr3;cbn[code set_locals]in Lr3;rewrite Cz2,FnE in Lr3;destruct(_&&_)%bool in Lr3;[injection Lr3 as<- <- <-|discriminate Lr3].
lazymatch type of Cr3 with evaluate(_,?en)=_=>set(een:=en)in Cr3 end.
change(evaluate(Ydc,een)=(Some(panSem.Return v3),z3))in Cr3.
assert(Ne:forall o,o=24 \/o=32 \/o=40 ->memory een(ev+n2w o)%w=memory s(ev+n2w o)%w).
{ intros o Ko;change(memory z2(ev+n2w o)%w=memory s(ev+n2w o)%w);rewrite Mz2;[rewrite<-Mgen;reflexivity| |];intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Ge:globals een=globals s)by(change(globals z2=globals s);rewrite Gz2;exact Ggen).
assert(Me:mapped een)by exact(YI _ gen z2 _ Cr2(YI _ aen z _ Add Mm)).
assert(X:Ya een(strlit "expand_by")dl)by(unfold een,Ya;cbn;reflexivity).
assert(E:YF een ev)by(unfold YF;now rewrite Ge).
destruct(YdHq _ _ _ _ Tail4)as(Mt&Gt).
assert(L:Yl een ev 32=Word len)by(unfold Yl;rewrite Ne by auto;exact Len).
rewrite<-(n2w_w2n len)in L;rewrite<-(n2w_w2n dl)in X.
pose proof(expansion_result_length een z3 ev(w2n len)(w2n dl)v3 Me Fr E L X Cr3)as Result.
exists(n2w(w2n len+w2n dl));split.
- unfold Yl;rewrite Mtl,Elast;change(memory u(ev+n2w 32)%w=Word(n2w(w2n len+w2n dl)));rewrite Mt;exact Result.
- rewrite w2n_n2w;change(dimword 64)with 18446744073709551616.
pose proof(N.div_mod(w2n len+w2n dl)18446744073709551616 ltac:(discriminate))as Mod.
pose proof(N.div_mod(w2n len)32 ltac:(discriminate))as Ld;pose proof(N.div_mod(w2n dl)32 ltac:(discriminate))as Sd.
pose proof(N.div_mod((w2n len+w2n dl)mod 18446744073709551616)32 ltac:(discriminate))as Dm.
pose proof(N.mod_lt((w2n len+w2n dl)mod 18446744073709551616)32 ltac:(discriminate))as Range;lia.
Qed.
Lemma Yff1 {F}(s t:state 64 F)ev args p ls rt r:mapped s ->YH ev ->YF s ev ->YdK s ev ->QJ.entry_call s(strlit "charge_with_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->Yah r ->YdK t ev.
Proof.
intros M Fr Ev Len Enter Run Flow.
destruct(YfL9 s args p ls rt M Enter)as(-> &base&a&b&c&d&h&i&j&k&Base&Start&Size).
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in Run end.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(Yff0 entry t rv ev base a b c d h i j k M Fr Ev Base Start Size Len Run).
- change(tag=strlit "EvmErr")in Flow;subst tag.
apply(YsK s t ev Len);rewrite(f_equal fst(YfL8 entry t ex(proj1 M)Run):memory t=memory entry);reflexivity.
Qed.
End QbI5.
Module QbI6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeU QfX QZ QT Qag QU Q3a Q23 Qf6 Qe0 QbW Qwi QaF Qaa Qao QM9 QM2 Qom QK7 QME Q0W QaU QaY Qbn QQ Qbb Qbd Qff Qaz QOI Qaj QN Qap Qkj QfN Qad.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma Yff2 {F} stmt(s t:state 64 F)ev rec fuel r:Yeh(effect_function YcP fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->evaluate(stmt,s)=(r,t) ->YaZ r ->Yl t ev 32=Yl s ev 32.
Proof.
intros Check M Fr Gap Live Run Flow.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(O:w2n(ev+n2w 32)%w=w2n ev+32)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Class:YmS ev rec(ev+n2w 32)%w).
{ split;[right;lia|intros i I E;apply(f_equal w2n)in E;rewrite O in E;cbn in I;rewrite Yo in E by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia]. }
assert(Apart:YuS s ev(ev+n2w 32)%w).
{ intros b c B C;destruct(proj2(proj2(proj2(proj1 Live))))as(base&h&cap&fp&top&B' &_&C' &_&_&_&L&_).
rewrite B in B';injection B' as<-;rewrite C in C';injection C' as<-;right;lia. }
exact(Yf8x stmt s t ev rec fuel r _ Check M Fr Gap Live Apart Class Run Flow).
Qed.
Lemma Yff3 {F}(s t:state 64 F)ev rec op:eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev -> (forall z r,evaluate(dispatcher,YaY s op)=(r,z) ->Yah r ->YaC z ev rec/\Yl z ev 32=Yl s ev 32) ->evaluate(Yz,s)=(None,t) ->Yl t ev 32=Yl s ev 32.
Proof.
intros Fetch M Fr Gap Action Call;set(en:=YaY s op)in*.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(O:w2n(ev+n2w 32)%w=w2n ev+32)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
destruct(YaB YE Yz s)as(k&W).
destruct(Yg2 s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(Action z _ Run Logic.I)).
- destruct(Action z _ Run eq_refl)as(Lz&Before);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(proj1 Lz)as(E&C&Empty&_).
destruct(QfN.exception_table_frame entry u ev rec err v Mz Empty E C Fr Gap Arg Body)as(_&Keep).
rewrite<-Before;unfold Yl;rewrite(f_equal(@memory 64 F)End:memory t=memory u).
apply Keep;split;[intros i I Eq|intro Eq];apply(f_equal w2n)in Eq;rewrite O in Eq.
+cbn in I;rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
+rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem Yff4 {F}(s t:state 64 F)ev rec hp nbytes r:mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->YaC s ev rec ->evaluate(YRP,s)=(r,t) ->Yah r ->Yl t ev 32=Yl s ev 32.
Proof.
intros M Fr Low Gap Hp Hi Arg Size Live Run Good.
assert(Buf:exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\ Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\Ya x(strlit "nbytes")nbytes/\ w2n hp+32<=w2n Yy/\evaluate(Y5L,x)=(r,last) /\Yx t=Yx last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdAz s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdB1 s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Nbytes&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\YdV x u(w2n hp)(w2n nbytes) /\evaluate(YSV,u)=(r,z) /\Yx last=Yx z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdB0 x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdB2 x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Lu:YaC u ev rec).
{ apply(YdzQ s u ev rec Fr Gap Gl);[|exact Live].
intros addr High;rewrite Outside;[now rewrite Mem|right;change(w2n Yy)with scratchStart in Fit;lia]. }
assert(Flow:YaZ r)by(destruct r;exact Good||exact Logic.I).
pose proof(Yff2 YSV u z ev rec 2 r immediate_tail_checked Mu Fr Gap Lu Tail Flow)as Keep.
unfold Yl in*;rewrite(f_equal fst(eq_trans End Last):memory t=memory z),Keep,Outside;[now rewrite Mem|right].
change(w2n Yy)with scratchStart in Fit.
destruct Fr as(Floor&Roof&_);change(w2n ev+280<=2965299200)in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Yff5 {F}(s t:state 64 F)ev rec hp nbytes r:mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->YaC s ev rec ->evaluate(Yh guestFn_op_push,s)=(r,t) ->Yah r ->Yl t ev 32=Yl s ev 32.
Proof.
intros M Fr Low Gap Hp Hi Arg Size(Stack&Bank&Packet)Run Good;rewrite(YbVh s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)YRP,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as<- <-;exact(Yff2 _ s u ev rec 1 _(push_charge_checked nbytes)M Fr Gap(conj Stack(conj Bank Packet))E Good).
- pose proof(Y1t(push_charge nbytes)s u ev rec 1 _(push_charge_checked nbytes)M Fr Stack Bank Packet E Logic.I)as Lu.
pose proof(Yff2 _ s u ev rec 1 _(push_charge_checked nbytes)M Fr Gap(conj Stack(conj Bank Packet))E Logic.I)as Before.
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(Yig s u _ _ E);exact Arg).
assert(Ptr:FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ refine(Yap _(fun f=>bool_decide(f=strlit "charge_gas"))_(push_charge nbytes,s)(proj1 M)_ _ _ E);vm_compute;reflexivity. }
exact(eq_trans(Yff4 u t ev rec hp nbytes r(YI _ _ _ _ E M)Fr Low Gap(eq_trans Ptr Hp)Hi A Size Lu Run Good)Before).
Qed.
Theorem Yff6 {F} b(s t:state 64 F)ev rec hp r:95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->YaC s ev rec ->evaluate(dispatcher,s)=(r,t) ->Yah r ->Yl t ev 32=Yl s ev 32.
Proof.
intros Range O M Fr Low Gap Hp Hi Live Run Good;pose proof(Ybto b Range)as L.
unfold routed_leaf in L;destruct(Yge _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(YlE _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:Ya en(strlit "nbytes")(n2w(b-95)))by(unfold Ya,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(Yh guestFn_op_push,en)=(result,u) /\Yah result/\Yx t=Yx u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(Ybtr b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(YbuA b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
unfold Yl;rewrite(f_equal fst End:memory t=memory u).
exact(Yff5 en u ev rec hp _ result M Fr Low Gap Hp Hi A Size Live Body G).
Qed.
End QbI6.
Module QzC.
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
Import QeU QbI5 QbI6 QfX QZ QT QfD Qf6 QbW Qwi Qem QaF Qaa Qao QbE QaU Qxf Qbn QQ QbDC Qmh QRw QGv Q9i Qbd Qff Qaz Qaq QbD Qaj QN Qap Qkj QuN Qmp QfN QbCh Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Definition Yid {F}(x:state 64 F)ev rec:=YaC x ev rec/\YdK x ev.
Lemma Yry {F}(x y:state 64 F)ev rec:Yx y=Yx x ->Yid x ev rec ->Yid y ev rec.
Proof.
intros D(W&L);split;[exact(YeB x y ev rec D W)|].
apply(YsK x y ev L);now rewrite(f_equal fst D:memory y=memory x).
Qed.
Lemma Yff7 {F} stmt(origin:state 64 F)ev rec:mapped origin ->YH ev ->w2n rec+104<=w2n ev ->forall site f args,YcP f=true ->YN site f args ->YcR stmt origin(fun z=>Yid z ev rec)site f args.
Proof.
intros M Fr Gap site f args Check Here s p ls rt o u At(Live&L)Enter Body Good.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(O:w2n(ev+n2w 32)%w=w2n ev+32)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Class:YmS ev rec(ev+n2w 32)%w).
{ split;[right;lia|intros i I E;apply(f_equal w2n)in E;rewrite O in E;cbn in I;rewrite Yo in E by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia]. }
assert(Apart:YuS s ev(ev+n2w 32)%w).
{ intros b c B C;destruct(proj2(proj2(proj2(proj1 Live))))as(base&h&cap&fp&top&B' &_&C' &_&_&_&Side&_).
rewrite B in B';injection B' as<-;rewrite C in C';injection C' as<-;right;lia. }
destruct(YDD stmt origin ev rec _(memory s(ev+n2w 32)%w)M Fr Gap Class site f args Check Here s p ls rt o u At(conj Live(conj Apart eq_refl))Enter Body Good)as(Next&_&Keep).
exact(conj Next(YsK s u ev L Keep)).
Qed.
Lemma Yff8 {F}(e y:state 64 F)ev rec o:mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yae e ev ->YZ e ->Yid e ev rec ->evaluate(Yh guestFn_op_mload,e)=(o,y) ->YaZ o ->Yid y ev rec.
Proof.
intros M Fr Gap Buf Arena Live Run Flow.
refine(YfLm e y ev _ o M Fr(proj1(proj1(proj1 Live)))Buf Arena(fun x z E=>Yry x z ev rec E)_ _ _ Live Run Flow).
- intros root site Here;exact(Yff7 root e ev rec M Fr Gap site(strlit "stack_pop")[]eq_refl Here).
- intros x args p ls rt o' u Mx(W&L)Bx Ax En Ru Fl.
split;[exact(proj1(YfLA x x u ev rec args p ls rt o' Mx Fr Gap(conj W(fun _ _=>eq_refl))Bx Ax En Ru Fl))|].
exact(Yff1 x u ev args p ls rt o' Mx Fr(proj1(proj1 W))L En Ru Fl).
- intros x o' z Mx(W&L)E Fl.
assert(Ch:Yeh(effect_function YcP 8)YfLD=true)by(vm_compute;reflexivity).
split;[exact(Y1t _ x z ev rec 8 _ Ch Mx Fr(proj1 W)(proj1(proj2 W))(proj2(proj2 W))E Fl)|].
exact(YsK x z ev L(Yff2 _ x z ev rec 8 _ Ch Mx Fr Gap W E Fl)).
Qed.
Theorem Yff9 {F}(s t:state 64 F)ev rec(op:word 64)f body: (exists cost,Yge op dispatcher=Some(cost,Some(Ykl f))) ->FLOOKUP Yi f=Some([],(body,One)) -> (forall o y,evaluate(body,set_locals FEMPTY(dec_clock(YaY s op)))=(o,y) ->YaZ o ->Yid y ev rec) ->eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yid s ev rec ->evaluate(Yz,s)=(None,t) ->Yid t ev rec.
Proof.
intros(cost&R)Fn Keep Fetch M Fr Gap Live Call.
set(en:=YaY s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->Yid z ev rec).
{ intros z r Run Good.
pose proof(Yxw _ _ Fn)as Lookup.
destruct(YlE _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
apply(YzY en z _ _ _(fun x=>Yid x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>Yry x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep o y Body);destruct o;exact Flow||contradiction. }
destruct(YaB YE Yz s)as(kk&W).
destruct(Yg2 s t op kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz&Al);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(QfN.exception_table_frame entry u ev rec err v Mz Empty Ev Cur Fr Gap Arg Body)as(_&Kept).
apply(Yry u t ev rec(f_equal(@Yx _)End));split.
+exact(Y93 entry u ev rec err v Mz Fr Gap Lz Arg Body).
+apply(YsK z u ev Al);apply Kept.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
split;[intros i I Eq|intro Eq];apply(f_equal w2n)in Eq.
*cbn in I;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
*rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem YffA {F}(s t:state 64 F)ev rec:eval s Yaq=Some(ValWord(n2w 81)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yae s ev ->YZ s ->Yid s ev rec ->evaluate(Yz,s)=(None,t) ->Yid t ev rec.
Proof.
intros Fetch M Fr Gap Buf Arena Live Call.
destruct YfLz as(Route&Fn).
apply(Yff9 s t ev rec(n2w 81)_ _ Route Fn);[|exact Fetch|exact M|exact Fr|exact Gap|exact Live|exact Call].
intros o y Body Flow;exact(Yff8(set_locals FEMPTY(dec_clock(YaY s(n2w 81))))y ev rec o M Fr Gap Buf Arena Live Body Flow).
Qed.
Lemma YffB {F}(e y:state 64 F)ev rec cur gas o:mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yae e ev ->YZ e ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->Yid e ev rec ->evaluate(YdHv,e)=(o,y) ->YaZ o ->Yid y ev rec.
Proof.
intros M Fr Gap Buf Arena L G G2 Al Roof Live Run Flow.
refine(YfMm e y ev rec e cur gas _ o M Fr Gap(proj1(proj1(proj1 Live)))L G G2 Al Roof(fun x z E=>Yry x z ev rec E)_ _ _ Live(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Buf Arena))Run Flow).
- intros root site f args Se Here;exact(Yff7 root e ev rec M Fr Gap site f args Se Here).
- intros x args p ls rt o' u Mx(W&Len)Bx Ax En Ru Fl.
split;[exact(proj1(YfLA x x u ev rec args p ls rt o' Mx Fr Gap(conj W(fun _ _=>eq_refl))Bx Ax En Ru Fl))|].
exact(Yff1 x u ev args p ls rt o' Mx Fr(proj1(proj1 W))Len En Ru Fl).
- intros x z Gl W Bx Sx Sz(_&Len).
exact(conj Sz(YsK x z ev Len(YfMq x z ev rec Fr Gap W Bx Sx 32 ltac:(lia)))).
Qed.
Theorem YffC {F}(s t:state 64 F)ev rec cur gas:eval s Yaq=Some(ValWord(n2w 83)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yae s ev ->YZ s ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->Yid s ev rec ->evaluate(Yz,s)=(None,t) ->Yid t ev rec.
Proof.
intros Fetch M Fr Gap Buf Arena L G G2 Al Roof Live Call.
apply(Yff9 s t ev rec(n2w 83)_ _(YfMg false)(YfMh false));[|exact Fetch|exact M|exact Fr|exact Gap|exact Live|exact Call].
intros o y Body Flow;exact(YffB(set_locals FEMPTY(dec_clock(YaY s(n2w 83))))y ev rec cur gas o M Fr Gap Buf Arena L G G2 Al Roof Live Body Flow).
Qed.
Lemma YffD {F}(e y:state 64 F)ev rec cur gas o:mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yae e ev ->YZ e ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->Yid e ev rec ->evaluate(wide_body,e)=(o,y) ->YaZ o ->Yid y ev rec.
Proof.
intros M Fr Gap Buf Arena L G G2 Al Roof Live Run Flow.
refine(YfN3 e y ev rec e cur gas _ o M Fr Gap(proj1(proj1(proj1 Live)))L G G2 Al Roof(fun x z E=>Yry x z ev rec E)_ _ _ Live(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Buf Arena))Run Flow).
- intros root site f args Se Here;exact(Yff7 root e ev rec M Fr Gap site f args Se Here).
- intros x args p ls rt o' u Mx(W&Len)Bx Ax En Ru Fl.
split;[exact(proj1(YfLA x x u ev rec args p ls rt o' Mx Fr Gap(conj W(fun _ _=>eq_refl))Bx Ax En Ru Fl))|].
exact(Yff1 x u ev args p ls rt o' Mx Fr(proj1(proj1 W))Len En Ru Fl).
- intros x z Gl W Bx Sx Sz(_&Len).
exact(conj Sz(YsK x z ev Len(YfMq x z ev rec Fr Gap W Bx Sx 32 ltac:(lia)))).
Qed.
Theorem YffE {F}(s t:state 64 F)ev rec cur gas:eval s Yaq=Some(ValWord(n2w 82)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yae s ev ->YZ s ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->Yid s ev rec ->evaluate(Yz,s)=(None,t) ->Yid t ev rec.
Proof.
intros Fetch M Fr Gap Buf Arena L G G2 Al Roof Live Call.
apply(Yff9 s t ev rec(n2w 82)_ _(YfMg true)(YfMh true));[|exact Fetch|exact M|exact Fr|exact Gap|exact Live|exact Call].
intros o y Body Flow;exact(YffD(set_locals FEMPTY(dec_clock(YaY s(n2w 82))))y ev rec cur gas o M Fr Gap Buf Arena L G G2 Al Roof Live Body Flow).
Qed.
End QzC.
Module QbI7.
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
Import QzC Qq0 Q1V QOA QNz QBj QT QU QfD Qhw QbW QiH Qem QaF Qaa Qao QbE QbCl Qzn QaU Qbn QQ Qbd Qff QdM QbCf QbCa QhK Qgk Qac Qaz QC7 Qaq QJ QbD Qaj QgH QY QN QG Qap QdS QHJ QuN QGa Qak Qo3 Qar.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma YffF {F}(start e y:state 64 F)(rev:bool)(ev rec:word 64)(P:state 64 F->Prop)o:panSem.code start=Yi ->reached QG.entry_call start(output_body rev)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall x z,Yx z=Yx x ->P x ->P z) -> (forall site f args,(f=strlit "stack_pop" \/f=strlit "charge_gas") ->YN site f args ->YcR(output_body rev)e P site f args) -> (forall u z amount rv,reached QG.entry_call start Ydc u ->mapped u ->P u ->YaC u ev rec ->Yae u ev ->YZ u ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Ydc,u)=(Some(panSem.Return rv),z) ->P z) -> (forall x z,YfNC x z ev ->memory z(ev+n2w 64)%w=memory x(ev+n2w 64)%w ->P x ->P z) ->P e ->YaC e ev rec ->Yae e ev ->YZ e ->evaluate(output_body rev,e)=(o,y) ->YaZ o ->P y.
Proof.
intros Cs Root M Fr Gap Same HS HE HK Pe Se Be Ae Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\YjC e x ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _(Px&Bx);exact(conj(Same x z D Px)(YDK e x z ev rec D Bx))).
assert(ObsOut:forall a,YOJ ev rec a ->forall i,List.In i YSM ->YmA(w2n ev+i)8 a).
{ intros a([(off&L& ->)|Hi] &_)i I;unfold YmA;cbn in I.
- left;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);repeat destruct I as[<-|I];try contradiction;lia.
- right;repeat destruct I as[<-|I];try contradiction;lia. }
assert(KQ:forall x z,YfNC x z ev ->memory z(ev+n2w 64)%w=memory x(ev+n2w 64)%w ->Q x ->Q z).
{ intros x z K Gas(Px& (Bk&Bf&Ba)).
split;[exact(HK x z K Gas Px)|split;[split;[exact(YfNH x z ev rec Fr Gap K(proj1 Bk))|]|split;[exact(YfNI x z ev Fr K Bf)|exact(YfNJ x z ev K Ba)]]].
intros a A;rewrite(proj2 K a(ObsOut a A));exact(proj2 Bk a A). }
refine(proj1(YBB(output_body rev)e Q T _(Yp0 _ _ Q T YfNN _ M 5)M YfIo _(output_body rev)(out_bnd_checked rev)e o y(reached_root _ _) (conj Pe(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba))Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YfNN in B;repeat rewrite orb_true_iff in B;destruct B as[[[Pop|Chg]|Trap]|Grow].
+apply bool_decide_spec in Pop;subst f.
pose proof(YfNO x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(YkU(output_body rev)e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjs x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YGv Look)as ->.
exact(Y6m(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaI;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Chg;subst f.
pose proof(YfNO x z _ args p ls rt r(or_intror eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args(or_intror eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(YkU(output_body rev)e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjs x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YHH x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaI;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YO8 Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YRh _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Yk6 _(YkF 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydc,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydc u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(YsH start u Cs Hit)as(amount&Arg&Small).
destruct(Yqp u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Hit Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[exact Sz|]|exact(conj Bz Az)]].
intros a A;rewrite(Hz a).
-- exact(proj2 Bk a A).
-- destruct A as([(off&L& ->)|Hi] &_);[rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk6 _(YkF 4)Ydc ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
- intros q Mark x r z At(Px& (Bk&Bf&Ba))Body Fl.
destruct q;try discriminate Mark.
destruct(YfIr _ Mark)as(i&Off& ->).
destruct(YfJ0 e x z rev ev i _ r M Fr(proj1(proj1(proj1 Bk)))Off At Body)as(G&W).
apply(KQ x z);[| |exact(conj Px(conj Bk(conj Bf Ba)))].
2: { apply W;unfold YmA;rewrite !Yo by(change(dimword 64)with 18446744073709551616;destruct Off as[->|[->| ->]];lia);destruct Off as[->|[->| ->]];lia. }
split;[exact G|intros a A;apply W].
assert(Ii:List.In i YSM)by(cbn;destruct Off as[->|[->| ->]];tauto).
rewrite Yo by(change(dimword 64)with 18446744073709551616;destruct Off as[->|[->| ->]];lia);exact(A i Ii).
Qed.
Lemma YffG {F}(start e y:state 64 F)(rev:bool)ev rec o:mapped start ->reached QG.entry_call start(output_body rev)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yae e ev ->YZ e ->Yid e ev rec ->evaluate(output_body rev,e)=(o,y) ->YaZ o ->Yid y ev rec.
Proof.
intros Ms Root M Fr Gap Buf Arena Live Run Flow.
refine(YffF start e y rev ev rec _ o(proj1 Ms)Root M Fr Gap(fun x z E=>Yry x z ev rec E)_ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Types Here;exact(Yff7 _ e ev rec M Fr Gap site f args ltac:(destruct Types as[->| ->];reflexivity)Here).
- intros u z amount rv Hit Mu(W&L)Su Bu Au Arg Small Body.
split;[exact(proj1(Yqp u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body))|].
exact(YfJR start u z ev rv Ms Hit Fr(proj1(proj1 W))L Body).
- intros x z K _(W&L);split;[exact(YfNH x z ev rec Fr Gap K W)|].
exact(YsK x z ev L(YfND x z ev 32 Fr K ltac:(lia) (YfNF 32 ltac:(cbn;auto 8)))).
Qed.
Lemma YffH {F}(start s t:state 64 F) (op:word 64)f body: (exists cost,Yge op dispatcher=Some(cost,Some(Ykl f))) ->FLOOKUP Yi f=Some([],(body,One)) ->reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord op) ->mapped s ->evaluate(Yz,s)=(None,t) ->reached QG.entry_call start body(set_locals FEMPTY(dec_clock(YaY s op))).
Proof.
intros(cost&R)Fn Root Fetch M Call.
set(en:=YaY s op).
pose proof(YiG _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->reached QG.entry_call start body(set_locals FEMPTY(dec_clock en))).
{ intros z r Run Good.
pose proof(YGZ _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxw _ _ Fn)as Lookup.
destruct(YlE _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en f[]body FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfKl en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start body(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
exact Inside. }
destruct(YaB YE Yz s)as(kk&W).
destruct(Yg2 s t op kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run&_)|(exn&h&Run&_)]).
- exact(Action z _ Run Logic.I).
- exact(Action z _ Run eq_refl).
Qed.
Theorem YffI {F}(start s t:state 64 F)(rev:bool)ev rec:mapped start ->reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w(YMP rev))) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yid s ev rec ->Yae s ev ->YZ s ->evaluate(Yz,s)=(None,t) ->YdK t ev.
Proof.
intros Ms Root Fetch M Fr Gap Live Buf Arena Call.
pose proof(YffH start s t _ _ _(output_nullary rev) (output_code rev)Root Fetch M Call)as Hit.
refine(proj2(Yff9 s t ev rec _ _ _(output_nullary rev)(output_code rev)_ Fetch M Fr Gap Live Call)).
intros o y Body Flow;exact(YffG start _ y rev ev rec o Ms Hit M Fr Gap Buf Arena Live Body Flow).
Qed.
End QbI7.
Module QbI8.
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
Import Qbw QeU QbI7 QNz QXE QZ QT QbW Qaa Qao QaG QbE QaU Qbn QQ QzB Qbd QbCa QhK Qac Q2k QJ QN QG Qa3 Qf3 Qar.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YffJ {F}(x z:state 64 F)ev args p ls rt o:mapped x ->YH ev ->YF x ev ->QJ.entry_call x(strlit "charge_gas")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(o,z) ->Yah o ->spendable z ev<=spendable x ev.
Proof.
intros M Fr V(vs&_&Found&_)Body Flow.
assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Found.
destruct(Yeb _ _ _ _ _ _ _ _ Fn Found)as(amount&_&A& ->).
set(en:=set_locals ls(dec_clock x))in*.
change(spendable z ev<=spendable en ev).
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(YfJt en z ev amount rv M Fr V A Body);lia.
- unfold spendable,Ybn,Yl;rewrite(f_equal fst(YbNh en z tag ex(proj1 M)Body):memory z=memory en);lia.
Qed.
Lemma YO4 {F}(x z:state 64 F)ev:Yl z ev 64=Yl x ev 64 ->Yl z ev 192=Yl x ev 192 ->spendable z ev=spendable x ev.
Proof. unfold spendable,Ybn;intros G B;now rewrite G,B. Qed.
Theorem YffK {F}(start e y:state 64 F)(rev:bool)ev rec o:mapped start ->reached QG.entry_call start(output_body rev)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yae e ev ->YZ e ->YaC e ev rec ->evaluate(output_body rev,e)=(o,y) ->YaZ o ->spendable y ev<=spendable e ev.
Proof.
intros Ms Root M Fr Gap Buf Arena Live Run Flow.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
refine(proj2(YffF start e y rev ev rec(fun x=>YaC x ev rec/\spendable x ev<=spendable e ev)o(proj1 Ms)Root M Fr Gap _ _ _ _(conj Live(N.le_refl _))Live Buf Arena Run Flow)).
- intros x z D(W&B);split;[exact(YeB x z ev rec D W)|].
unfold spendable,Ybn,Yl;rewrite(f_equal fst D:memory z=memory x);exact B.
- intros site f args Types Here x p ls rt r z At(W&B)Enter Body Good.
assert(Se:YcP f=true)by(destruct Types as[->| ->];reflexivity).
split.
+exact(proj1(YkU(output_body rev)e x ev rec site f args M Fr Gap Se Here x p ls rt r z At(conj W(fun _ _=>eq_refl))Enter Body Good)).
+destruct Types as[->| ->].
*pose proof(proj2(YfJv(output_body rev)e ev rec(spendable x ev)M Fr site(strlit "stack_pop")args eq_refl Here x p ls rt r z At(conj(proj1 W)eq_refl)Enter Body Good))as Eq.
now rewrite Eq.
*exact(N.le_trans _ _ _(YffJ x z ev args p ls rt r(path_mapped _ _ _ _ M At)Fr(proj1(proj1 W))Enter Body Good)B).
- intros u z amount rv Hit Mu(W&B)Su Bu Au Arg Small Body.
destruct(Yqp u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&_&Hz&_).
split;[exact Sz|].
assert(Kept:forall i,i=64 \/i=192 ->Yl z ev i=Yl u ev i).
{ intros i I;unfold Yl;apply Hz;[rewrite Off by(destruct I;lia);lia|..];intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Off in Eq by(destruct I;lia);lia. }
rewrite(YO4 u z ev(Kept 64(or_introl eq_refl))(Kept 192(or_intror eq_refl)));exact B.
- intros x z K Gas(W&B);split;[exact(YfNH x z ev rec Fr Gap K W)|].
assert(Bank:Yl z ev 192=Yl x ev 192).
{ apply(YfND x z ev 192 Fr K ltac:(lia));intros i I;cbn in I;intuition lia. }
rewrite(YO4 x z ev Gas Bank);exact B.
Qed.
End QbI8.
Module QLz.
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
Import QeU QzC QbI8 QZ QU QbW QiH Qaa Qao QbE QbCl QQ QzB Qbd QhK Qac Qaq QJ QbD Qaj QN QG Qa3 Qf3 Qar.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Definition Yik {F}(origin x:state 64 F)ev rec:=Yid x ev rec/\spendable x ev<=spendable origin ev.
Lemma YnH {F}(origin x y:state 64 F)ev rec:Yx y=Yx x ->Yik origin x ev rec ->Yik origin y ev rec.
Proof.
intros D(W&B);split;[exact(Yry x y ev rec D W)|].
unfold spendable,Ybn,Yl;rewrite(f_equal fst D:memory y=memory x);exact B.
Qed.
Lemma YffL {F} stmt(e:state 64 F)ev rec:mapped e ->YH ev ->w2n rec+104<=w2n ev ->forall site f args,(YAm f=true \/f=strlit "charge_gas") ->YN site f args ->YcR stmt e(fun x=>Yik e x ev rec)site f args.
Proof.
intros M Fr Gap site f args Types Here x p ls rt r z At(W&B)Enter Body Good.
assert(Se:YcP f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
split;[exact(Yff7 stmt e ev rec M Fr Gap site f args Se Here x p ls rt r z At W Enter Body Good)|].
destruct Types as[T| ->].
- pose proof(proj2(YfJv stmt e ev rec(spendable x ev)M Fr site f args T Here x p ls rt r z At(conj(proj1(proj1 W))eq_refl)Enter Body Good))as Eq;now rewrite Eq.
- exact(N.le_trans _ _ _(YffJ x z ev args p ls rt r(path_mapped _ _ _ _ M At)Fr(proj1(proj1(proj1 W)))Enter Body Good)B).
Qed.
Lemma Y12 {F}(start e:state 64 F)ev rec:mapped start ->YH ev ->w2n rec+104<=w2n ev ->forall u z amount rv,reached QG.entry_call start Ydc u ->mapped u ->Yik e u ev rec ->YaC u ev rec ->Yae u ev ->YZ u ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Ydc,u)=(Some(panSem.Return rv),z) ->Yik e z ev rec.
Proof.
intros M Fr Gap u z amount rv Hit Mu((W&L) &B)Su Bu Au Arg Small Body.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
destruct(Yqp u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&_&Hz&_).
split;[exact(conj Sz(YfJR start u z ev rv M Hit Fr(proj1(proj1 W))L Body))|].
assert(Kept:forall i,i=64 \/i=192 ->Yl z ev i=Yl u ev i).
{ intros i I;unfold Yl;apply Hz;[rewrite Off by(destruct I;lia);lia|..];intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Off in Eq by(destruct I;lia);lia. }
rewrite(YO4 u z ev(Kept 64(or_introl eq_refl))(Kept 192(or_intror eq_refl)));exact B.
Qed.
End QLz.
Module QtO.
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
Import QVg QLz QzC QbI8 QfX QZ QbW Qem Qao Qbn QQ QzB Qbd Qff QJ Qaj QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Definition Yt5 f:=YAm f||bool_decide(f=strlit "charge_gas").
Theorem YEA {F} stmt(s t:state 64 F)ev rec fuel r:Yeh(effect_function Yt5 fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yid s ev rec ->evaluate(stmt,s)=(r,t) ->YaZ r ->Yik s t ev rec.
Proof.
intros Static M Fr Gap Live Run Flow.
set(P:=fun x:state 64 F=>Yik s x ev rec).
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq _ _;exact(YnH s x y ev rec Eq). }
refine(Yvj stmt s P Transport _(Yp0 stmt s P Transport Yt5 _ M fuel)M stmt Static s r t(reached_root _ _) (conj Live(N.le_refl _))Run Flow).
intros site f args Test Here;apply(YffL stmt s ev rec M Fr Gap site f args);[|exact Here].
unfold Yt5 in Test;apply orb_true_iff in Test as[T|T];[now left|right;now apply bool_decide_spec in T].
Qed.
Lemma YqF {F}(origin x y:state 64 F)ev rec:Yik origin x ev rec ->YaC y ev rec -> (forall i,i=32 \/i=64 \/i=192 ->Yl y ev i=Yl x ev i) ->Yik origin y ev rec.
Proof.
intros((_&L) &B)W Keep;split;[exact(conj W(YsK x y ev L(Keep 32(or_introl eq_refl))))|].
rewrite(YO4 x y ev(Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));exact B.
Qed.
Lemma YHr {F}(x y z:state 64 F)ev rec:Yik x y ev rec ->Yik y z ev rec ->Yik x z ev rec.
Proof. intros(_&B)(L&C);exact(conj L(N.le_trans _ _ _ C B)). Qed.
Example selfbalance_fee_checked:Yeh(effect_function Yt5 2)YsC=true.
Proof. vm_compute;reflexivity. Qed.
Example selfbalance_tail_checked:Yeh(effect_function Yt5 3)balance_tail=true.
Proof. vm_compute;reflexivity. Qed.
End QtO.
Module QXU.
Import asm.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Open Scope N_scope.
Import Parameters.
Import Qaj QQ QY QG.
Import SourceSemantics.
Import Qbz QsY QaU Qao QdD QqO Qah Qac QZ.
Local Opaque evaluate guestAst Yi.
Import Qjc QiP Qar Qbk Qab.
Import extra.
Import QeU.
Import QbHy Qbn QcV QfX Qff Qaw QbM.
Import QbI3 QbI4 QfP Qsa QbE Qaq.
Definition Yfb:prog 64:=panLang.Call(Some(None,None))(strlit "charge_gas")[panLang.Var Local(strlit "cost")].
Definition YGD:=YzM(strlit "acc").
Definition copy_prefix(q:prog 64):=copy_bindings(panLang.Seq Yfb(panLang.Seq YGD q)).
Lemma YffM {F}(s t:state 64 F)o:mapped s ->evaluate(YGD,s)=(Some o,t) ->Yah(Some o) ->False.
Proof.
intros M E Fl;destruct o as[| | | |v|tag ex|evt];try solve[cbn in Fl;contradiction].
- exact(standalone_no_return s t _ _ v E).
- change(tag=strlit "EvmErr")in Fl;subst tag.
assert(Q:evm_free YeZ YGD=true)by(vm_compute;reflexivity).
exact(Yj1(YGD,s)(proj1 M)Q _ _ E ex eq_refl).
Qed.
Definition YA4 {F} main(h:state 64 F)ev f:Prop:=exists q s args p ls rt rv z,reached main h q s/\YN q f args/\ QJ.entry_call s f args p ls rt/\evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) /\ forall i,i=16 \/i=24 \/i=32 \/i=40 \/i=64 ->Yl z ev i=Yl s ev i.
Import QLz QtO Qem.
Theorem YffN input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(copy_prefix q)h ->Yae h ev ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(copy_prefix q,h)=(r,t) ->Yah r ->lower<=clock t ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\Yae t ev/\(YdK h ev ->Yik h t ev rec) \/YA4(copy_prefix q)h ev(strlit "warm_after_charge") /\ (exists u last aa ak,reached(copy_prefix q)h q u/\mapped u/\Yae u ev/\YZ u/\ Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\(YdK h ev ->Yik h u ev rec) /\ Ya u(strlit "addr")(ev+n2w 240)%w/\evaluate(q,u)=(r,last) /\Yj t=Yj last).
Proof.
intros D start Root Buf Bh U P Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Gh:YdK h ev ->Yik h h ev rec)by(intro Al;exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _))).
destruct(Yfez h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)as[(Done& (K&_) &Bt)|(u3&l3&c&S3&M3&Buf3&B3& (K3&_) &A3&C3&R3&F3)].
{ left;split;[exact Done|split;[exact Bt|]];intro Al;exact(YqF h h t ev rec(Gh Al) (proj1(proj1(proj1(proj2 Done))))K). }
assert(G3:YdK h ev ->Yik h u3 ev rec)by(intro Al;exact(YqF h h u3 ev rec(Gh Al) (proj1(proj1(proj1(proj2 B3))))K3)).
assert(Fee:Yeh(effect_function Yt5 2)Yfb=true)by(vm_compute;reflexivity).
assert(Ch:Yeh(effect_function YcP 2)Yfb=true/\ keeps_local(strlit "addr")Yfb=true/\keeps_local(strlit "acc")Yfb=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ left;split.
2:{ split.
{ change(Yae(Yj t)ev);rewrite F3.
exact(proj2(Ys7 Yfb u3 l3 ev rec 2 _ Cc M3 Fr(conj(proj1 LF3)Buf3)E Lf)). }
intro Al;apply(YnH h l3 t ev rec(f_equal(@Yx _)F3)).
exact(YHr h u3 l3 ev rec(G3 Al)(YEA Yfb u3 l3 ev rec 2 _ Fee M3 Fr Gap(proj1(G3 Al))E Lf)). }
apply(Ygq h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YPo h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Yfb 2 _ Cc M3 B3 E Lf). }
pose proof(Yue u3 u4 h root stack ev rec tail l bs tx msg fence first Yfb 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YrN Yfb u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ytm Yfb u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeN _(Yfb,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in*;rewrite(YeN _(Yfb,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlH _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YffM u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YGD u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya8 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YJF start u4 lower(strlit "acc")M0(Yac _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YMp u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&High5&Keep5&aa&ak&B5).
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
pose proof(proj2(Ys7 Yfb u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(Ydi u4 u5 None _ _ E5)as(p&ls&rt&rv&z&Entry&Body&Eq&_).
exists YGD,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yl;rewrite<-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[|exact(conj A5(conj R5 F3))].
intro Al;refine(YqF h u4 u5 ev rec _(proj1(proj1 I5))ltac:(intros i I;apply High5;lia)).
exact(YHr h u3 u4 ev rec(G3 Al)(YEA Yfb u3 u4 ev rec 2 None Fee M3 Fr Gap(proj1(G3 Al))E Logic.I)).
Qed.
Definition YAf:prog 64:= (panLang.Seq(panLang.If(Cmp NotEqual(panLang.Var Local(strlit "n")) (panLang.Const(n2w 0))) (panLang.DecCall(strlit "ms")One(strlit "sat_word") [(panLang.Var Local(strlit "mstart"))] (panLang.DecCall(strlit "cs")One(strlit "sat_word") [(panLang.Var Local(strlit "cstart"))] (panLang.Call(Some(None, (None))) (strlit "buffer_read") [(RField 0(panLang.Var Local(strlit "code"))); (RField 1(panLang.Var Local(strlit "code"))); (panLang.Var Local(strlit "cs")); (panLang.Var Local(strlit "n")); (Op asm.Add[(panLang.Load One(Op asm.Add[(panLang.Var Global(strlit "ev")); (panLang.Const(n2w 24))])); (panLang.Var Local(strlit "ms"))])])))panLang.Skip) (panLang.Seq(panLang.Call(Some(None, (None))) (strlit "pc_add") [(panLang.Const(n2w 1))]) (panLang.Return(panLang.Const(n2w 0))))).
Definition Ytw:prog 64:=panLang.Seq(panLang.Call(Some(None,None))(strlit "extend_memory")[RField 1(panLang.Var Local(strlit "x"))]) (panLang.DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]YAf).
Lemma YffO:Yh guestFn_op_extcodecopy=copy_prefix Ytw.
Proof. reflexivity. Qed.
End QXU.
Module QbI9.
Import asm.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ.
Open Scope N_scope.
Import Parameters.
Import QQ QG.
Import SourceSemantics.
Import Qbz Qao QdH QZ.
Local Opaque evaluate guestAst Yi.
Import Qjc QiP Qar Qab.
Import extra.
Import QAe.
Import QbM.
Import QbE QhK Qzn QiH Qe0 Qgz Qds QjZ.
Lemma Y3m {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv:let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in panSem.code start=Yi ->reached QG.entry_call start site x ->mapped x ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yae x ev ->YZ x ->QJ.entry_call x(strlit "extend_memory")args Ydc ls rt ->evaluate(Ydc,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\ Yae t ev/\YZ t.
Proof.
intros site Cs Root M(N& (Xx&Res&Ox) & (_&Links) &Handles)Bf Ba Enter Body.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
destruct(YfOr start x site root stack ev rec tail l bs tx msg fence first Cs Root M N site args(conj eq_refl eq_refl)x Ydc ls rt _ t(reached_root _ _) (conj(conj Xx Res)(conj Bf Ba))Enter Body Logic.I)as((Xt&Rt) &Bt&At).
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydc u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(YsH start u Cs Hit)as(amount&Arg&Small).
destruct(Yqp u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(K:forall k,List.In k YmU ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
split;[|exact(conj Bt At)].
split;[exact N|split;[split;[exact Xt|split;[exact Rt|]]|]].
- intros addr A;rewrite(Hz addr);[exact(Ox addr A)|..].
+destruct A as([(off&L& ->)|Hi] &_);[rewrite Yo by(change(dimword 64)with 18446744073709551616;pose proof Fe as(_&Rf&_);change scratchEnd with 2965299200 in Rf;lia);lia|pose proof(YcS x ev rec Sx);lia].
+intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- split;[split;[exact(proj1 Sz)|]|exact(YUp x t bs pl rows n bo arr tx log builder msg fence first Handles K Dom Be Low)].
apply(YzV x t bs pl rows n bo arr tx log builder msg fence first ev a b Links K Dom Be Low).
intros off Cases;unfold Yl;apply Hz;pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;try(intro Eq;apply(f_equal(@w2n 64))in Eq);rewrite !Yo in*by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbI9.
Module QbIA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qae Qad Qab Qat Qaa QZ Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qat QbL Qbb Qg7 Qau.
Import Qa8 Qas.
Import Base.
Import words alignment.
Import panSem.
Import Qat Qau QaT Qae Qad.
Import SourceSemantics Parameters.
Import QJ QN Qae Qad Qat.
Import SourceSemantics.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Import QaX Qae Qad QaT QZ Qaa Qhf QbY Qab Qau Qfw Qa8 Qat Qbs.
Import Ast HostMemory.
Import QT Qab QJ QN Qae Qbs Qad.
Import asm.
Import Qa3 Qoa Qa6 QaZ.
Import ProtectedGlobal.
Import QLu QaM QIL Qadp.
Import QZ Qaa Qau Qae QT QJ Qab QN QaT Qad Qa8 Qat Qg7.
Import Qao.
Import Parameters SourceSemantics.
Import QN QT QnJ Qaa QZ Qau Qa8 QaT Qat Qae Qad Qbs.
Import extra.
Import QaP Qaa Qh5 Qeg QmM Qhl Qgv Qj7 Qh7 QaT QZ.
Import Qbs.
Import Qat QN QT Qad Qae QJ QaM Qab QbM.
Import option.
Import ProtectedGlobal QaH.
Import Qad QN QT QJ.
Import alist.
Import panProps.
Import Qgb QaM QvB.
Import ProtectedGlobal.
Import Qc7 QkC QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qae Qad Qbb Qao Qat QZ Qa6 Qaa QN QT QnJ QaZ Qab Q2f QPr.
Import SourceAllocation.
Import QaH.
Import Qbs.
Import QU2.
Import Qhz QlD Qi7 Qo3.
Import QDC QjT QaR QRI QVr.
Import Qat Qbq.
Import QwY Qjf QiS Qjz.
Import Q9c Q0J Qgk Ql8 QV5.
Import SiteTracker.
Import QgC Qae Qsf.
Import QaP.
Import MessageFields.
Import QbM QfC.
Import QD7 Q2f Qad Qbz QmG QQa.
Import QaM QeL QZO.
Import QbF2.
Import QPa QPO Qoz Qtb QbL QBG Qcu QsL QU5 Qa4 Qab.
Import Qkt.
Import Qa9F QE6 Qa3D.
Import QAt QsY QEK.
Import QaZ QPj.
Import ProtectedGlobal.
Import FrameIterationWork Qex.
Import Qdu QUP Qkj Qfs Qwi QN QT Qaa QZ Qao Qa6 Qgz Qub Qbb Qa3 Qard QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ Qpg.
Import QZ QfG QaH Qa4 QaR Qab.
Import FrameIterationWork.
Import Qbq QaX Qcu Qeg.
Import Q0J QbCU QbCY QbCX Qgk Q9c QbCP.
Import ProtectedGlobal.
Import QT QN QJ Qao Qaa QbCe Qo7 QbCk Qi7 QaZ Qard Qem.
Import QeL SiteTracker.
Import Qrl QbDO Qo3 QUP QAt QVr Qsf QfC QgC Qbz Qbb Qat.
Import list.
Import QbDS QV5 Qbz QgC QAt QVr Qsf QfC QaZ QdL Qqo.
Import Qmk.
Import Qj4 QfR.
Import QG5.
Import Q4M QT QN QZ Qa6 Qao Qaa.
Import ProtectedGlobal Qab.
Import QPr QD7.
Import ffi.
Import Qzk Qex QvO.
Import QPr QnJ.
Import Qit.
Import QD7 QsL.
Import Qh5 Qgn.
Import QaP QEK QXJ Qbb QadP Qwi Qub Qgz QbC8.
Import QbD2 Q9c Qfs Qkj Qbz QUP QVr Qsf.
Import Qfv Qhz QiS Qjf Qaqq.
Import QhS Qdu QfC QgC Qjz QAt QjT Qc7.
Import ProtectedGlobal.
Import QaX Qhf QbY Qfw Qa8 Qa3 Qoa QaZ QLu.
Import QIL.
Import Q0h.
Import QaH FrameIterationWork.
Import QaR Qa4 QLT QCI.
Import Qj4 QbL QsC Qmk Qao.
Import MessageFields Qaa.
Import QG5.
Import QZ Qab Qae.
Import Qa6 QT QaM QbZ QSV QN QJ.
Import Qbq Qad QaT Qau Qg7.
Import QSK.
Import QbM Qbs Qat Qo7 QbCk Qgk Qo3.
Import QsY Ql8.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Theorem YffP {F}(s t o:state 64 F)root stack ev rec tail l bs tx msg fence first:nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->(forall a,w2n rec<=w2n a ->memory t a=memory s a) ->rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros N(Lx&Cx&Ox)Gl D B Low High.
pose proof Cx as(owns&Rt&Res).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Lim&BsF&TxF&Fe0&Mg&Fi&Bs&Ts&Bl&Tx&Wa&Gr&Un&Bd).
change(w2n Yy)with scratchStart in Lim.
assert(Track:forall b len a,owns b len ->YC b len a ->memory t a=memory s a).
{ intros b len a Ob(Cw1&Cw2);apply Low;destruct(Bd b len Ob)as(_&_&E);lia. }
pose proof Lx as(Sx&Px&_).
pose proof Px as(Act&Tl&_).
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
assert(Frames:forall p r0,List.In(p,r0)((ev,rec)::tail) ->YH p/\w2n rec<=w2n r0/\YC5 s p r0).
{ intros p r0[E|I].
- injection E as<- <-;exact(conj Fe(conj(N.le_refl _)(Yfi s ev rec Act))).
- destruct(Ymd _ _ _ _ _ N p r0 I)as(Hr&Fp);split;[exact Fp|split;[lia|exact(Yfi s p r0(Tl p r0 I))]]. }
assert(Hdr:forall p r0,List.In(p,r0)((ev,rec)::tail) ->forall tab,Yl s p 136=panSem.Word tab ->w2n rec<=w2n tab/\w2n tab+88<=w2n p).
{ intros p r0 I tab Tb;destruct(Frames p r0 I)as(Fp&Sr& (tab' &keys&nodes&ord&cap&size&stride&P136&D1&Order&W1&Rb&L1)).
rewrite Tb in P136;injection P136 as<-;pose proof Order as(O1&O2&O3&O4&O5);lia. }
destruct(YTf s ev rec tail Px)as(hp0&Hp0).
assert(E0:hp0=hp)by(unfold Yn in Hp,Hp0;rewrite Hp in Hp0;injection Hp0 as ->;reflexivity).
subst hp0.
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals t)k0=FLOOKUP(globals s)k0)by(intros k0 _;now rewrite Gl).
split.
- apply(YfYJ s t root stack ev rec tail l rec N D Gk);[|exact(N.le_refl _)|exact High| | |exact Lx].
+intros low(h1&H1&L1);exists h1;split;[unfold Yn in*;now rewrite Gl|lia].
+intros a A;destruct(YzP s ev rec hp a(Yfi s ev rec Act)Fe Hp A)as[Below|[Mid|[E|E]]].
*apply Low;lia.
*apply High;lia.
*subst a;apply High;pose proof Fe as(Lo' &Ro&_);change scratchEnd with 2965299200 in Ro;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
*subst a;apply High;pose proof Fe as(Lo' &Ro&_);change scratchEnd with 2965299200 in Ro;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
+intros p r0 b len I Rs a Cw;destruct(Res p r0(or_intror I)b len Rs)as(Ob&_);exact(Track b len a Ob Cw).
- split.
+apply(YfWk s t root stack ev rec tail bs tx msg fence first N Px Gl D B Low);[|exact Cx].
intros p r0 I tab Tb;destruct(Frames p r0 I)as(Fp&Sr&_);destruct(Hdr p r0 I tab Tb)as(Ht&Hp2).
pose proof Fp as(Lp&Rp&_);change scratchEnd with 2965299200 in Rp.
split;[apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia|].
intros i Ii;apply High;rewrite Yo by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
+intros a A;rewrite<-(Ox a A);apply High.
destruct A as([(off&Off& ->)|Hh] &_);[rewrite Yo by(pose proof Fe as(_&Ro&_);change scratchEnd with 2965299200 in Ro;change(dimword 64)with 18446744073709551616;lia);lia|lia].
Qed.
End QbIA.
Module Q8L.
Import asm.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ.
Open Scope N_scope.
Import Parameters.
Import Qaj QQ QG.
Import SourceSemantics.
Import Qkl Qbz QaU Qao Qac.
Local Opaque evaluate guestAst Yi.
Import Qjc QiP Qab.
Import extra.
Import Qak.
Import Qbn QfX QbM.
Import QbI3 Qsa QbE QXU QdS Qbu Ql8 QbDP QbIA Qaq QbD QjZ Qq0.
Definition copy_span {F}(x:state 64 F)ev args:=forall vs o sz,extra.OPT_MMAP(eval x)args=Some vs ->nth_error vs 4=Some(ValWord o) ->nth_error vs 3=Some(ValWord sz) ->w2n(Y8(memory x)ev 24)<=w2n o/\w2n o+w2n sz<=w2n(Y8(memory x)ev 24)+w2n(Y8(memory x)ev 32).
Import QZ4 QLz QtO.
Lemma YffQ {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt r:panSem.code x=Yi ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yae x ev ->copy_span x ev args ->QJ.entry_call x(strlit "buffer_read")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z/\Yae z ev/\meter_cells x z ev.
Proof.
intros Cy(N&J&LF&LH)Buf Span En Body Flow.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(Yk6 _(YkF 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(YfNg x z args p ls rt rv ev rec bs pl rows n bo arr tx log builder msg fence first a b Cy Fr En Span LF Buf Body)as(Lz&Bz).
destruct(YfNz x z args p ls rt rv ev Cy En Span Buf Body)as(G&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
destruct(Buf)as(fp&Fp&Base&Len&Cap).
destruct(Yfq x ev rec(proj1(proj1 J)))as(sp&Top&_&Bound).
destruct(proj1 LF)as(_&_&_&base&ht&cap&fp0&top&_&_&_&_&_&_&_&T&Fp0&_&Le&_).
rewrite T in Top;injection Top as<-;rewrite Fp0 in Fp;injection Fp as<-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
split.
2:{ split;[exact Bz|intros i I;apply High].
pose proof Fr as(_&TopBound&_);change(w2n ev+280<=2965299200)in TopBound.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact N|split;[exact(YffP x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High)|split;[exact Lz|]]].
apply(YUp x z bs pl rows n bo arr tx log builder msg fence first LH);[intros;rewrite G;reflexivity|exact D|exact B|exact Low].
Qed.
Definition copy_guard:=match YAf with panLang.Seq p _=>p|_=>panLang.Skip end.
Definition copy_pc:=match YAf with panLang.Seq _ p=>p|_=>panLang.Skip end.
Lemma YffR {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b r:mapped x ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yae x ev -> (forall site args u,reached copy_guard x site u ->YN site(strlit "buffer_read")args ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u ->Yae u ev ->copy_span u ev args) ->evaluate(YAf,x)=(r,z) ->Yah r ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z/\Yae z ev/\(Yik h x ev rec ->Yik h z ev rec).
Proof.
intros M B Buf Span Run Good.
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun u:state 64 F=>Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\Yae u ev/\(Yik h x ev rec ->Yik h u ev rec)).
assert(Move:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H(I&Fp&G);exact(conj(Y7j h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b E D H I)(conj(Yee s t ev E Fp)(fun A=>YnH h s t ev rec E(G A)))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yeh Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YN site f args ->YcR copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I&Fp&K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(YffQ u y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt o(proj1(path_mapped _ _ _ _ M At))I Fp(Span site args u At Here I Fp)Entry Body Flow)as(By&Fy&Cells).
exact(conj By(conj Fy(fun A=>YqF h u y ev rec(K A) (proj1(proj1(proj1(proj2 By))))Cells))). }
pose proof(Yvj copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(YlH _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf(fun A=>A)))E Lf)as(I&Bz&K);exact(conj I(conj Bz K)).
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf(fun A=>A)))E Logic.I)as(I&By&K).
split.
+exact(YPo h y z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_pc 3 r ltac:(vm_compute;reflexivity)(path_mapped _ _ _ _ M S)I R Lf).
+split.
{ destruct(YaL _ _ _(proj1 B))as((Fr&_&_) &_).
exact(proj2(Ys7 copy_pc y z ev rec 3 r ltac:(vm_compute;reflexivity) (path_mapped _ _ _ _ M S)Fr(conj(proj1(proj1(proj2(proj2 I))))By)R Lf)). }
intro A;destruct(YaL _ _ _(proj1 B))as((Fr&Gap&_) &_).
exact(YHr h y z ev rec(K A)(YEA copy_pc y z ev rec 3 r ltac:(vm_compute;reflexivity) (path_mapped _ _ _ _ M S)Fr Gap(proj1(K A))R Lf)).
Qed.
End Q8L.
Module QbIB.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaVL Qar3 QcC Qav QayH QaM QJ Qaf QaW Qaq Qak Qab QT QN QU QbL QU6 QavE QaO Qbp QbH.
Local Opaque evaluate Yi.
Definition Yy2:=Yh guestFn_ws_get_storage.
Definition YffS(p:prog 64):bool:=match p with|Dec tab One(panLang.Load One(Op Add[Var Global ws;Const off]))(DecCall result(Comb[One;One])f _ _)=>bool_decide(tab=strlit "t" /\ws=strlit "ws" /\off=n2w 32/\result=strlit "m" /\f=strlit "htab_get") |_=>false end.
Definition YffT f:=bool_decide(f=strlit "ws_storage_trie").
Definition YffU(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>YffT f|_=>false end.
Definition YffV:prog 64:=match Yy2 with DecCall _ _ _ _(DecCall _ _ _ _(Seq _ q))=>q|_=>Skip end.
Definition YffW:prog 64:=match Yy2 with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition YffX:prog 64:=match YffW with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition YffY:prog 64:=match YffX with Seq g _=>g|_=>Skip end.
Definition YffZ(p:prog 64):bool:=match p with Seq _ q=>YffU q|_=>false end.
Local Example storage_cache_gate_shape:YffX=Seq YffY YffV.
Proof. reflexivity. Qed.
Local Example root_reader_shape:Yy2=DecCall(strlit "root")One(strlit "ws_storage_root_of")[Var Local(strlit "addr")]YffW.
Proof. reflexivity. Qed.
Local Example incoming_witness_cache:forallb(Yrn YffS YffT)(functions guestAst)=true/\ forallb(YaF(Yip YffS(fun _=>false))(fun _=>true))(functions guestAst)=true/\ excludes_site(Yip YffS(fun _=>false))(fun _=>true)Yy2=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example storage_cache_call_sites:YeM YffU Yy2=[YffV;YffV].
Proof. vm_compute;reflexivity. Qed.
Definition Yffa f:=existsb(fun k=>bool_decide(f=k))YdzY&&negb(bool_decide(f=strlit "ws_get_storage")).
Local Example storage_cache_root_prefix:forallb(YaF YffU Yffa)(functions guestAst)=true/\ forallb(YaF YffZ Yffa)(functions guestAst)=true/\ excludes_before_gate YffZ YffU Yffa Yy2=true/\ checked_marked_prefix YffZ Yffa Yy2=true/\ excludes_site YffU Yffa YffY=true/\ QaO.framed(strlit "root")YffY=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example storage_cache_gate_sites:YeM YffZ Yy2=[YffX;YffX].
Proof. vm_compute;reflexivity. Qed.
Local Lemma Yffb {F}(s t:state 64 F):forallb(YaF YffU Yffa)(functions guestAst)=true ->code s=Yi ->reached YffV s YffV t ->t=s.
Proof.
intros Closed C At.
destruct(Ya5 _ _ _ _ At)as[(_& <-)|(body&en&Step&Rest)];[reflexivity|].
exfalso.
pose proof(YfB _ _ _ _ C Step)as Ce.
assert(Safe:excludes_site YffU Yffa body=true).
{ unfold YffV,Yy2 in Step.
cbn[Yh guestFn_ws_get_storage panLang.body]in Step.
inversion Step;subst;[|reflexivity].
eapply YeP;[exact Closed|exact C|eassumption|reflexivity]. }
pose proof(YaU _ _ Closed _ _ _ _ Ce Safe Rest)as No.
change(true=false)in No;discriminate.
Qed.
Local Transparent Yi.
Local Example root_reader_lookup:FLOOKUP Yi(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(Yciv,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Local Lemma Yffc {F} mark target(u s:state 64 F)k sh f args tail:mark(DecCall k sh f args tail)=false ->caller_path mark target u(DecCall k sh f args tail)s ->exists p ls rt rv done,entry_call s f args p ls rt/\ evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),done) /\ shape_of rv=sh/\caller_path mark target u tail(set_var k rv(set_locals(locals s)done)).
Proof.
intros Off Path;inversion Path;subst;[congruence|].
do 5 eexists;split;[eassumption|split;[eassumption|split;[first[eassumption|reflexivity]|eassumption]]].
Qed.
Local Lemma Yffd(root:word 64):lookup_code Yi(strlit "ws_storage_trie")[ValWord root]=Some(YwM,(FEMPTY|+ (strlit "root",ValWord root),One)).
Proof.
unfold lookup_code;rewrite cache_decl.
match goal with|- (if ?test then _ else _)=_=>assert(Check:test=true)by(apply Bool.andb_true_iff;split;[vm_compute;reflexivity|apply bool_decide_spec;repeat constructor]);rewrite Check;reflexivity end.
Qed.
Theorem Yffe {F}(s cache:state 64 F):code s=Yi ->reached Yy2 s YwM cache ->exists(entry done:state 64 F)root,Yj entry=Yj s/\ evaluate(Yciv,entry)=(Some(panSem.Return(ValWord root)),done) /\ Ya cache(strlit "root")root.
Proof.
intros C E;destruct incoming_witness_cache as(D&Parents&Root).
destruct(Ygi YffS(fun _=>false)YffT D Parents Yy2 s cache YwM C Root eq_refl E eq_refl)as(site&caller&Site&_& [Bad|(fn&args&ls&rt&Name&Here& (vals&Args&Lookup&_) & ->)]);[discriminate|].
assert(Mark:YffU site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];exact Name).
pose proof(Yc3 _ _ _ _ _ C Site Mark)as Member.
rewrite storage_cache_call_sites in Member.
assert(SiteEq:site=YffV)by(destruct Member as[<-|[<-|[]]];reflexivity).
subst site.
destruct storage_cache_root_prefix as(Closed&Gates&Before&Prefix&Guard&Slots).
destruct(YeDC YffZ YffU Yffa Closed Yy2 s YffV caller C Before Site Mark)as(gate&midpoint&Marked&At&GatePath).
pose proof(Yc3 _ _ _ _ _ C At Marked)as InGate.
rewrite storage_cache_gate_sites in InGate.
assert(G:gate=YffX)by(destruct InGate as[<-|[<-|[]]];reflexivity).
subst gate.
pose proof(YeMF _ _ Gates _ s _ midpoint Prefix C At Marked)as Path.
rewrite root_reader_shape in Path.
destruct(Yffc _ _ _ _ _ _ _ _ _ eq_refl Path)as(body&root_locals&rshape&val&done& (avs&_&L&_) &Run&Typed&Tail).
pose proof(Yak _ _ _ _ _ _ _ _ _ C root_reader_lookup L)as ->.
destruct(YfD val Typed)as(root& ->).
pose proof(Yyy _ _ _ _ _(strlit "root")Tail eq_refl)as Saved.
assert(Keep:Ya midpoint(strlit "root")root)by(unfold Ya;rewrite Saved;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(MidCode:code midpoint=Yi)by exact(YJ _ _ C _ _ At).
rewrite storage_cache_gate_shape in GatePath.
destruct(Ya5 _ _ _ _ GatePath)as[(Eq&_)|(q&en&Step&Rest)];[discriminate Eq|].
pose proof(YfB _ _ _ _ MidCode Step)as EnCode.
inversion Step;subst.
- pose proof(YaU _ _ Closed _ _ _ _ MidCode Guard Rest)as No.
change(true=false)in No;discriminate.
- pose proof(Yffb _ _ Closed EnCode Rest)as Same;subst en.
lazymatch goal with E:evaluate(YffY,midpoint)=(None,caller) |- _=>pose proof(Ybf(strlit "root")YffY Slots midpoint caller None E Logic.I)as Fin end.
assert(Arg:Ya caller(strlit "root")root)by(unfold Ya;now rewrite Fin).
change(strlit "ws_storage_trie"=fn/\[Var Local(strlit "root")]=args)in Here.
destruct Here as[<- <-].
cbn[extra.OPT_MMAP eval]in Args;rewrite Arg in Args;injection Args as<-.
rewrite(YJ _ _ C _ _ Site),Yffd in Lookup.
pose proof(f_equal(fun x=>match x with Some(_,(fields,_))=>FLOOKUP fields(strlit "root")|None=>None end)Lookup)as Key.
change(Some(ValWord root)=FLOOKUP ls(strlit "root"))in Key.
exists(set_locals root_locals(dec_clock s)),done,root.
exact(conj eq_refl(conj Run(eq_sym Key))).
Qed.
End QbIB.
Module QbIC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qbr QT QU QMm Qda QQ Qax QEv QN Qa1 QaA QkB.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import Ast.
Import Parameters.
Lemma Yfff {F}(s t:state 64 F)sp v:mapped s ->YmG sp(globals s) ->evaluate(Yh guestFn__decode_witness_node,s)=(Some(panSem.Return v),t) ->YmG sp(globals t).
Proof.
intros M Ptr E.
destruct(Ybc _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&mark&z&u& [= <-] &L&Call&Rest& ->).
rewrite(proj1 M)in L.
destruct(mark_result pc ls rt s z sp mark L Ptr Call)as[-> ->].
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(e&y&_&Body& ->).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(nd&endst&_&T& ->).
match type of T with evaluate(_,?entry)=_=>set(start:=entry)in*end.
destruct(YaeH _ _ _ _ _ _ _ _ _ _ _ T)as(vs&body0&ls0&sh&item&parsed&L0&Run&Tail).
assert(NoR:forall(a b:state 64 F)w,evaluate(panLang.Call(Some(None,None)) (strlit "scratch_release") [Var Local(strlit "mark")],a)<>(Some(panSem.Return w),b)).
{ intros a b w H;destruct(YbM _ _ _ _ _ H I)as(? & ? & ? & ? & ? & ? &_&_&_&Bad&_);discriminate. }
destruct(YdA _ _ _ _ _ NoR Tail)as(released&Rel&Finish).
destruct(YbM _ _ _ _ _ Rel I)as(args' &pc' &ls' &rt' &v' &done0&Args&Look&Ran&_& ->).
assert(Va:Ya(set_var(strlit "nd")item(set_locals(locals start)parsed)) (strlit "mark")sp).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change(extra.OPT_MMAP(eval(set_var(strlit "nd")item(set_locals(locals start)parsed))) [Var Local(strlit "mark")]=Some args')in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Va in Args;injection Args as<-.
cbn[set_var set_locals code]in Look;rewrite(proj1(YI _ _ _ _ Run M))in Look.
destruct(YaCt _ _ _ _ _ _ _ Look Ran)as[G Mem].
apply YM2 in Finish;subst endst.
change(FLOOKUP(globals done0)(strlit "scratch_ptr")=Some(ValWord sp));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
Definition storage_seed f:=bool_decide(f=strlit "_decode_witness_node") ||YdcD f||Ydc9 f.
Lemma Yffg {F} sp:@YsZ(YmG sp)F storage_seed.
Proof.
intros f Q;unfold storage_seed in Q;apply orb_true_iff in Q as[Q|Q];[|exact(YdcA sp f Q)].
apply orb_true_iff in Q as[Q|Q];[|exact(YdcE sp f Q)].
apply bool_decide_spec in Q;subst f;intros vs pc ls sh L s t v M S E.
assert(Fn:FLOOKUP Yi(strlit "_decode_witness_node")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_witness_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(Yfff(set_locals ls s)t sp v M S E).
Qed.
Definition Yffh:=List.map strlit["ws_get_account_optional";"ws_storage_root_of";"decode_witness_to_mpt";"ws_storage_trie";"bswap64";"u256_from_be";"ws_get_storage";"stor_lookup"].
Definition Yffi:=Eval vm_compute in fold_left YqW Yffh storage_seed.
Example storage_check:arena_check Yffi(Yh guestFn_get_storage)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yffj {F}(s t:state 64 F)sp v:mapped s ->YmG sp(globals s) ->evaluate(Yh guestFn_get_storage,s)=(Some(panSem.Return v),t) ->YmG sp(globals t).
Proof.
intros M Sp Run.
pose proof(Ypn YqW(@YsZ(YmG sp)F) (@YDr(YmG sp)(YWb sp)F)Yffh storage_seed(Yffg sp))as Env.
exact(Yps _(YWb sp)_ Env _ storage_check s t _ M Sp Run Logic.I).
Qed.
End QbIC.
Module QbID.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaC Qbc QbFM Qbl QZ QT QEr QU Qi7 FirstDirectRows Qb9a QCF Qw6 Qaa QgY QQ Qa9 Qac Qkm Qko Qaq QJ Qaj QoL QDq QsM QjN Qbi QaK QN Qat Qau QrE QyK SiteTracker Qay Qby QaT Qae Qgb QbC Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Definition Yffk {F}(s:state 64 F):=exists hp bs q,Yn s hp/\w2n hp<=w2n Yy/\ FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\ Yl s bs 72=Word(Yq q) /\table_stride q=24/\Ybi s hp q.
Lemma Yffl {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yl s tx 24=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yffk t.
Proof.
intros(hp&old&fresh&warm&H&Al&Lim&BT&TF&FM&MF&FH&Bs&Ts&Bl&Tx&W& (Items&Pairs) &ND&Bounds)Slot M T K V Run.
destruct(Ybq _ _ _ _ YaJ Bl ltac:(apply in_or_app;right;now left))as(xs&q&ys&Eq& (_&Field) &_&Str).
destruct(Ybq _ _ _ _(Build_record_table 24 52 56 32)Tx ltac:(right;right;now left))as(us&r&vs&Er& (_&Cell) &_).
change(Yl s tx 24=Word(Yq r))in Cell;rewrite Cell in Slot;injection Slot as<-.
change(Yl s bs 72=Word(Yq q))in Field.
assert(Iq:List.In q old)by(rewrite Eq;apply in_elt).
assert(Ir:List.In r fresh)by(rewrite Er;apply in_elt).
assert(Ne:Yq r<>Yq q).
{ intros E;rewrite Er,!map_app in ND;cbn[map]in ND.
rewrite<-!app_assoc in ND.
rewrite app_assoc in ND.
apply(List.NoDup_remove_2 _ _ _ ND).
rewrite E;apply in_or_app;left;apply in_or_app;left;apply in_map;exact Iq. }
assert(Q:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now left).
assert(R:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now right).
destruct(Items r R)as(Ready&Apart).
destruct(Items q Q)as((Low&Width&Wide&Rep) &_).
destruct(YpY s t hp ret M H Al Lim Run)as(Keys&stop&P&_&Grow&Cap).
exists stop,bs,q;split;[exact P|split;[exact Cap|]].
split;[rewrite(Keys _(or_introl eq_refl:List.In(strlit "bs")YxW));exact Bs|].
pose proof(Yla s t hp r key value ret Ready H Lim M T K V Run)as Keep.
split.
- assert(Own:YS bs pl rows n bo arr tx log builder fence first bs 80)by(left;left;left;auto).
destruct(Bounds _ _ Own)as(A&B&C).
unfold Yl in*;rewrite(Keep bs 80 _ A B C(proj1(YfK _ _)Apart bs 80 Own));[exact Field|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Str|split;[exact Low|split;[exact Width|split;[exact Wide|]]]].
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(Yma s t hp stop _ _ _ 3 _ Rep Grow Width Str D B _).
intros base len cell Seg C.
destruct(YcI s hp _ _ _ _ Rep Low Wide base len Seg)as(L&Len&Top).
exact(Keep base len cell L Len Top(proj1(YfK _ _)(Pairs r q R Q Ne)base len Seg)C).
Qed.
Local Example mark_shapes:sget(Qko.params(strlit "htab_set"))(strlit "key")=Some One/\ sget(Qko.params(strlit "htab_set"))(strlit "value")=Some One.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yffm {F}(s t:state 64 F):Yffk s ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Yffk t.
Proof.
intros(hp&bs&q&H&L&B&G&Str&Low&Width&Wide&Rep)Mem Gl D End.
exists hp,bs,q;unfold Yn,Yl in*;rewrite Mem,Gl.
split;[exact H|split;[exact L|split;[exact B|split;[exact G|split;[exact Str|]]]]].
split;[exact Low|split;[exact Width|split;[exact Wide|]]].
refine(Yma s t hp hp _ _ _ 3 _ Rep(N.le_refl _)Width Str D End _).
intros;now rewrite Mem.
Qed.
Lemma Yffn {F}(x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first:mapped x ->Yam x bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yf3W,x)=(None,z) ->Yffk z.
Proof.
intros M R Run.
pose proof R as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(call_none _ _ x z Run)as(b&ls&rt&v&y&En&Body& ->).
destruct(YeVm x _(strlit "ts")tx 24 _ b ls rt(proj1 M)(or_introl eq_refl)Ts En)as(tab&T&Slot).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En Qw6.YeWu)as ->.
pose proof(QyK.entry_sok _ _ _ _ _ _(proj1 M)En)as So.
destruct(So _ _(proj1 mark_shapes))as([[key]| |] &K&Sh);try discriminate Sh.
destruct(So _ _(proj2 mark_shapes))as([[value]| |] &V&Shv);try discriminate Shv.
pose proof(Yhb x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
refine(Yffm y(set_locals(locals x)y) (Yffl(set_locals ls(dec_clock x))y bs pl rows n bo arr tx log builder msg fence first tab key value v R' Slot M T K V Body)eq_refl eq_refl eq_refl eq_refl).
Qed.
Lemma Yffo {F}(x z:state 64 F)v:mapped x ->Yffk x ->evaluate(Yh guestFn_record_pre_state_read,x)=(Some(panSem.Return v),z) ->forall a,scratchStart<=w2n a ->memory z a=memory x a.
Proof.
intros M(hp&bs&q&H&L&Bs&Cell&Str&Ready)Run.
cbn[Yh guestFn_record_pre_state_read body]in Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Mark&End).
rewrite(proj1(YeWv _ _ _ _ End)).
destruct(call_none _ _ x mid Mark)as(b&ls&rt&rv&y&En&Body& ->).
destruct(YeVm x _(strlit "bs")bs 72 _ b ls rt(proj1 M)(or_introl eq_refl)Bs En)as(tab&T&Slot).
rewrite Cell in Slot;injection Slot as<-.
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En Qw6.YeWu)as ->.
pose proof(QyK.entry_sok _ _ _ _ _ _(proj1 M)En)as So.
destruct(So _ _(proj1 mark_shapes))as([[key]| |] &K&Sh);try discriminate Sh.
destruct(So _ _(proj2 mark_shapes))as([[value]| |] &V&Shv);try discriminate Shv.
destruct Ready as(Low&Width&Wide&Rep).
assert(R:Ybi(set_locals ls(dec_clock x))hp q).
{ split;[exact Low|split;[exact Width|split;[exact Wide|]]].
refine(Yma x(set_locals ls(dec_clock x))hp hp _ _ _ 3 _ Rep(N.le_refl _)Width Str eq_refl eq_refl _).
intros;reflexivity. }
exact(YM3(set_locals ls(dec_clock x))y hp q key value rv R H L M T K V Body).
Qed.
Lemma Yffp {F}(x y:state 64 F)p:code x=Yi ->Yffk x ->Ymw(arithmetic_reader 8)p=true ->evaluate(p,x)=(None,y) ->code y=Yi/\Yffk y.
Proof.
intros C Ready Check Run.
pose proof(Ygp _(Yb3 8)p Check x y None C Run)as Eq.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)|].
exact(Yffm x y Ready(f_equal fst Eq)(f_equal snd Eq)D B).
Qed.
Lemma Yffq {F}(x y:state 64 F)dst args:code x=Yi ->Yffk x ->evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "stor_lookup")args,x)=(None,y) ->code y=Yi/\Yffk y.
Proof.
intros C Ready Run.
destruct(Yqm _ _ _ _ _ Run)as(vs&pc&ls&sh&v&u&A&L&E& ->).
rewrite C in L.
pose proof(Yb3 8(strlit "stor_lookup")ltac:(vm_compute;reflexivity)vs pc ls sh L(set_locals ls(dec_clock x))u _ C E)as Eq.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C)|].
exact(Yffm x(set_var dst v(set_locals(locals x)u))Ready(f_equal fst Eq)(f_equal snd Eq)D B).
Qed.
Lemma Yffr {F}(s y:state 64 F)bs pl rows n bo arr tx log builder msg fence first p args:mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->lreach YfV s p y ->YN p(strlit "record_pre_state_read")args ->Yffk y.
Proof.
intros M R Sk Order L Here.
cbn[YfV Yh guestFn_get_storage body]in L.
apply Ygc in L;destruct L as[[E0 _]|(b&ls&rt&v&z&En&Body&_&_&L)].
{ rewrite E0 in Here;destruct Here as[Bad _];discriminate Bad. }
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En YCh)as ->.
pose proof(Yhb s(set_locals ls(dec_clock s))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as Rc.
pose proof(YHD(set_locals ls(dec_clock s))z bs pl rows n bo arr tx log builder msg fence first v(proj1 M)Sk Order Rc Body)as Rz.
set(x:=set_var(strlit "k")v(set_locals(locals s)z))in L.
pose proof(Yhb z x _ _ _ _ _ _ _ _ _ _ _ _ Rz eq_refl eq_refl eq_refl eq_refl)as Rx.
assert(Mx:mapped x)by exact(YI _ _ _ _ Body M).
apply YeE in L;destruct L as[[E0 _]|[L|(u&Mark&L)]].
{ rewrite E0 in Here;contradiction. }
{ exfalso;eapply YkV;[|exact L|exact Here];vm_compute;reflexivity. }
pose proof(Yffn x u bs pl rows n bo arr tx log builder msg fence first Mx Rx Mark)as U.
pose proof(proj1(YI _ _ _ _ Mark Mx))as Cu.
apply Ygc in L;destruct L as[[E0 _]|(b2&ls2&rt2&v2&z2&En2&Body2&_&_&L)].
{ rewrite E0 in Here;destruct Here as[Bad _];discriminate Bad. }
destruct(FirstDirectRows.reader_entry u z2(strlit "stor_lookup")_ _ _ _ _ Cu ltac:(vm_compute;reflexivity)En2 Body2)as(Me&Gl&D&B&C).
set(x2:=set_var(strlit "v")v2(set_locals(locals u)z2))in L.
pose proof(Yffm u x2 U Me Gl D B)as U2.
change(code x2=Yi)in C.
do 3(apply YeE in L;destruct L as[[E0 _]|[L|(next&Run&L)]]; [rewrite E0 in Here;contradiction|exfalso;eapply YkV;[|exact L|exact Here];vm_compute;reflexivity|match type of Run with evaluate(panLang.Call _ _ _,_)=_=>destruct(Yffq _ _ _ _ C U2 Run)as(C' &U') |evaluate(?prog,_)=_=>destruct(Yffp _ _ prog C U2 ltac:(vm_compute;reflexivity)Run)as(C' &U')end;clear C U2 Run;rename C' into C,U' into U2;clear x2;rename next into x2]).
destruct(YeVo _ _ _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity))as(-> &_).
exact U2.
Qed.
Definition Yffs {F}(s:state 64 F)(floor:N):=forall site x args b ls rt z v,lreach YfV s site x ->YN site(strlit "ws_get_storage")args ->QJ.entry_call x(strlit "ws_get_storage")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->forall a,floor<=w2n a ->memory z a=memory x a.
Theorem Yfft {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first floor:mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->scratchStart<=floor ->Yffs s floor ->storage_read_frames s floor.
Proof.
intros M R Sk Order Low World site x f args b ls rt z v L Here[->| ->]En Body.
- pose proof(Yffr s x bs pl rows n bo arr tx log builder msg fence first site args M R Sk Order L Here)as Q.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ L))as Mx.
assert(Fn:FLOOKUP Yi(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(Yh guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Fn)as ->.
intros a A;exact(Yffo(set_locals ls(dec_clock x))z v Mx(Yffm x(set_locals ls(dec_clock x))Q eq_refl eq_refl eq_refl eq_refl)Body a(N.le_trans _ _ _ Low A)).
- exact(World site x args b ls rt z v L Here En Body).
Qed.
End QbID.
Module QbIE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qbr Qbc QbIC QbID QbFM QbCC QT QaEf QaMj FirstDirectRows Qw6 Qda QgY QQ QfP Qac QdK Qko Qaq QJ Qaj Qdu QfM QEv QN SiteTracker QGO Qar.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import Ast.
Import Parameters.
Definition storage_quiet f:=Yffi f&&YeZ f.
Example storage_cursor_checks:Ye8 Yqe storage_quiet(Yh guestFn_get_storage)=true/\ Ye8 Yqe storage_quiet(Yh guestFn_ws_get_storage)=true/\ Ye8 Yqe storage_quiet(Yh guestFn_ws_storage_root_of)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yffu {F}(s t:state 64 F)root sp q:mapped s ->YmG sp(globals s) ->Ye8 Yqe storage_quiet root=true ->lreach root s q t ->YmG sp(globals t).
Proof.
intros M Ptr Test L.
refine(YdgT root s(fun x=>YmG sp(globals x))_(proj1 M)storage_quiet _ q t Test Ptr L).
- intros x y Eq H;rewrite(f_equal snd Eq:globals y=globals x);exact H.
- intros site f args Ok Here x body ls rt r z At H En Run Flow.
apply andb_true_iff in Ok as[Good Quiet].
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
destruct(YcN x z f args body ls rt r(proj1 Mx)Quiet En Run Flow)as(v& ->).
destruct En as(vs&_&Lookup&_);rewrite(proj1 Mx)in Lookup.
pose proof(Ypn YqW(@YsZ(YmG sp)F) (@YDr(YmG sp)(YWb sp)F)Yffh storage_seed(Yffg sp))as Env.
exact(Env f Good vs body ls rt Lookup(dec_clock x)z v Mx H Run).
Qed.
Definition YKv:=Yh guestFn_ws_get_storage.
Definition Yffv f:=f=strlit "ws_storage_root_of" \/f=strlit "ws_storage_trie" \/f=strlit "keccak256" \/f=strlit "trie_lookup".
Definition Yffw f:=YeZ f&& (arithmetic_reader 8 f||bool_decide(f=strlit "alloc" \/f=strlit "heap_release" \/f=strlit "rlp_decode_fully" \/Yffv f)).
Example world_checked:Ye8 Yqe Yffw YKv=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yffx {F}(s t:state 64 F)args b ls rt v:code s=Yi ->QJ.entry_call s(strlit "heap_release")args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->memory t=memory s.
Proof.
intros C En Run.
assert(Fn:FLOOKUP Yi(strlit "heap_release")=Some([(strlit "m",One)],(Yh guestFn_heap_release,One)))by(vm_compute;reflexivity).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
cbn[Yh guestFn_heap_release body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(Assign _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(eval _ _)in Run;[|discriminate Run];destruct(is_valid_value _ _ _ _)in Run;[|discriminate Run].
exact(proj1(YeWv _ _ _ _ Run)).
Qed.
Definition Yffy {F}(s:state 64 F)(floor:N):=forall site x f args b ls rt z v,lreach YKv s site x ->YN site f args ->Yffv f ->QJ.entry_call x f args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YvK x z floor.
Theorem Yffz {F}(s t:state 64 F)floor sp ret:mapped s ->YmG sp(globals s) ->w2n sp<=floor -> (forall site x args,lreach YKv s site x ->YN site(strlit "rlp_decode_fully")args ->YZ x) ->Yffy s floor ->evaluate(YKv,s)=(Some(panSem.Return ret),t) ->YvK s t floor.
Proof.
intros M Ptr Bound Arena Leaves Run.
assert(Same:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->YvK s x floor ->YvK s y floor).
{ intros x y D _ _ H a A;rewrite(f_equal fst D:memory y=memory x);exact(H a A). }
refine(YfHn YKv s(fun x=>YvK s x floor)Same Yffw _ M world_checked _ t(fun _ _=>eq_refl)Run Logic.I).
intros site f args Check Here x b ls rt r z At H En Body Flow a High.
apply andb_true_iff in Check as[Quiet Check].
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
destruct(YcN x z f args b ls rt r(proj1 Mx)Quiet En Body Flow)as(v& ->).
rewrite<-(H a High).
apply orb_true_iff in Check as[Read|Other].
- now rewrite(proj1(FirstDirectRows.reader_entry x z f args b ls rt _(proj1 Mx)Read En Body)).
- apply bool_decide_spec in Other as[->|[->|[->|Leaf]]].
+destruct En as(vs&_&Lookup&_);rewrite(proj1 Mx)in Lookup.
rewrite(YbnX vs b ls rt(dec_clock x)z v Lookup(proj1 Mx)Body);reflexivity.
+now rewrite(Yffx x z args b ls rt v(proj1 Mx)En Body).
+destruct(Arena site x args At Here)as(hp&fp&top&P&O).
pose proof(Yffu s x YKv sp site M Ptr(proj1(proj2 storage_cursor_checks))At)as K.
unfold YmG,scratch_key in K;rewrite(proj2(proj2 P))in K;injection K as<-.
destruct(YcOc x z(strlit "rlp_decode_fully")args b ls rt _ hp fp top(or_introl eq_refl)Mx P O En Body Logic.I)as(_&_&_&Keep).
exact(Keep a(N.le_trans _ _ _ Bound High)).
+exact(Leaves site x f args b ls rt z v At Here Leaf En Body a High).
Qed.
Theorem Yfg0 {F}(s:state 64 F)sp floor:mapped s ->YmG sp(globals s) ->w2n sp<=floor -> (forall x z v,reached YfV s YKv x ->YmG sp(globals x) ->evaluate(YKv,x)=(Some(panSem.Return v),z) -> (forall site y args,lreach YKv x site y ->YN site(strlit "rlp_decode_fully")args ->YZ y) /\ Yffy x floor) ->Yffs s floor.
Proof.
intros M Ptr Bound Sites site x args b ls rt z v L Here En Body.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ L))as Mx.
assert(Fn:FLOOKUP Yi(strlit "ws_get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YKv,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Fn)as ->.
pose proof(Yffu s x YfV sp site M Ptr(proj1 storage_cursor_checks)L)as K.
destruct(Sites(set_locals ls(dec_clock x))z v(reached_child _ _ _ _ _ _(Yaa _ _ _ _ L)(Qko.call_child _ _ _ _ _ _ _ Here En))K Body)as(A&W).
exact(Yffz(set_locals ls(dec_clock x))z floor sp v Mx K Bound A W Body).
Qed.
End QbIE.
Module QbIF.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qa6w Qa70 QT QU Qa1D Qa6x Qa1C Qa7I Qaa QQ Qax QaB QbB QN Qa1 QGO QaA Qar Qa10 Q9h QkB Qa7L QgE Q8u Qa0Z Qa71 Qa1J Qa18 Qa72 Qa0X Qa0Y.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import Ast.
Import Parameters.
  Inductive below_stack(hi:N)(m:word64->word_lab 64):word64->Prop:= |below_nil:below_stack hi m(n2w 0) |below_push:forall q prev,w2n q+88<=hi ->m q=Word prev ->below_stack hi m prev ->below_stack hi m q.
Lemma Yfg1 hi m q:q<>n2w 0 ->below_stack hi m q ->w2n q+88<=hi/\exists prev,m q=Word prev/\below_stack hi m prev.
Proof. intros NZ B;inversion B;subst;[contradiction|eauto]. Qed.
Lemma Yfg2 fs m m' lo top hi:witness_chain m lo scratchEnd top fs ->below_stack hi m top -> (forall a,lo<=w2n a ->m' a=m a) ->below_stack hi m' top.
Proof.
revert top lo;induction fs as[|f fs IH];intros top lo Ch B Keep.
- cbn[witness_chain]in Ch;subst;constructor.
- destruct Ch as(NZ&Low&_&_&prev&Link&Tail).
destruct(Yfg1 _ _ _ NZ B)as(End&p&L&Rest).
rewrite Link in L;injection L as<-.
apply(below_push _ _ _ prev End);[rewrite Keep by lia;exact Link|].
eapply IH;[exact Tail|exact Rest|intros;apply Keep;lia].
Qed.
Definition Yfg3 {F}(s:state 64 F)hi:= (exists sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=hi) /\ exists top,Ya s Ybx top/\below_stack hi(memory s)top.
Lemma Yfg4 {F}(s t:state 64 F)hp fp sp root fs:Ysi s hp fp sp root fs 1 ->evaluate(snd Yiy,s)=(None,t) ->exists q,FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord q) /\w2n q<=w2n sp.
Proof.
intros(M&Ptr&O&Top&Mode&Chain&Owners&_)E.
rewrite(YaHd s Mode)in E.
destruct(Yhp _ _ _ _ _ _ _ E)as(args&pc&ls&rt&val&z&u&Args&L&Run&Tail& ->).
rewrite(proj1 M)in L.
destruct(YaHb _ _ _ _(dec_clock s)z hp fp sp root fs val L M Ptr O Chain Owners Run)as(next&Rise&Post).
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in*.
assert(D:FLOOKUP(locals entry) (strlit "d")=Some val)by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct Post as[(Val&Pt&_)|[(child&Val&_&Pt&_)|(f&New&_)]].
- rewrite Val in D;rewrite(YaHe entry u _ D Tail);exists sp;exact(conj(proj2(proj2 Pt))(N.le_refl _)).
- rewrite Val in D;rewrite(YaHe entry u _ D Tail);exists sp;exact(conj(proj2(proj2 Pt))(N.le_refl _)).
- destruct New as(q&Val&NZ&Floor&Room&Pt&Ot&Fields&Ch).
rewrite Val in D.
pose proof(YaHf entry u q D Tail)as Install.
assert(T:Ya entry Ybx root)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
assert(Lim:w2n sp<=scratchEnd)by(destruct O as(_&_&_&_&B&_);exact B).
destruct(YaAH entry u(ValWord(n2w 1))q root(w2n fp) (w2n sp)scratchEnd fs f D T NZ Floor Room Lim ltac:(vm_compute;discriminate)Fields Ch Install)as(_&_&_&_&G&_).
exists q;split;[change(FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord q));rewrite G;exact(proj2(proj2 Pt))|lia].
Qed.
Lemma Yfg5 {F}(s t:state 64 F)hp fp sp root fs mode hi:Ysi s hp fp sp root fs mode ->Yfg3 s hi ->evaluate(snd Yiy,s)=(None,t) ->Yfg3 t hi/\ YvK s t hi.
Proof.
intros Config((sp0&Ptr&Bound) &r0&T0&Stack)Run.
pose proof Config as(M&P&O&Top&Md&Ch&Own&Kind).
rewrite(proj2(proj2 P))in Ptr;injection Ptr as<-.
pose proof(Yb8R s Ybx root r0 Top T0)as<-.
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(Space:w2n hp<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
destruct Kind as[(-> &Nonempty)|[(-> &child&Res&Room)| ->]].
- destruct fs as[|f fs];[contradiction|].
destruct(YaHD s t hp fp sp scratchEnd root f fs 0 M P O Top Md Cap Ch Run)as(next&m&_&Pt&_&NewTop&_&_&Other&_).
destruct Ch as(NZ&Lo&Size&_&prev&Link&Tail).
destruct(Yfg1 _ _ _ NZ Stack)as(End&p&Lk&Rest).
rewrite Link in Lk;injection Lk as<-.
assert(Offset:w2n(root+n2w 80)%w=w2n root+80)by(rewrite Yo by lia;lia).
assert(Outside:YvK s t(w2n root+88))by(intros a H;apply Other;[lia|intros ->;lia]).
split;[|intros a H;apply Outside;lia].
split;[exists sp;exact(conj(proj2(proj2 Pt))Bound)|].
exists root;split;[exact NewTop|].
apply(below_push _ _ _ prev End).
+rewrite Other;[exact Link|lia|intros E;apply(f_equal w2n)in E;lia].
+eapply Yfg2;[exact Tail|exact Rest|exact Outside].
- destruct fs as[|f fs].
+change(root=n2w 0)in Ch;subst root;rewrite(YaAA s Md Top)in Run.
destruct(YcZ _ _ _ _ Run)as(w&_& ->).
split;[|intros a H;reflexivity].
split;[exists sp;exact(conj(proj2(proj2 P))Bound)|].
exists(n2w 0);split;[|constructor].
unfold Ya,Ybx;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top.
+pose proof Ch as(NZ&Lo&Size&_&prev&Link&Tail).
destruct(Yfg1 _ _ _ NZ Stack)as(End&p&Lk&Rest).
rewrite Link in Lk;injection Lk as<-.
destruct f as[|slot].
*destruct(Yb7X s t hp fp sp scratchEnd root child fs M P O Top Res Md ltac:(lia)Cap Ch Run)as(q&L&T&Keep).
rewrite Link in L;injection L as<-.
destruct(YaG3 s t hp fp sp scratchEnd root child fs 0 M P O Top Res Md ltac:(lia)Cap Ch Run)as(_&_&_&_&Pt&_).
split;[|intros a H;apply Keep;lia].
split;[exists sp;exact(conj(proj2(proj2 Pt))Bound)|].
exists prev;split;[exact T|].
eapply Yfg2;[exact Tail|exact Rest|intros;apply Keep;lia].
*destruct(proj1 Own)as(br&Br&Fit).
destruct(YaFv s t hp fp sp scratchEnd br root child slot fs 0 M P O Top Res Md Br ltac:(lia)ltac:(lia)Cap Ch Run)as(_&_&_&_&_&Pt&_).
pose proof(Yb7N s t hp fp sp scratchEnd br root child slot fs M P O Top Res Md Br ltac:(lia)ltac:(lia)Cap Ch Run)as Keep.
pose proof(Yb7W s t hp fp sp scratchEnd br root child slot fs M P O Top Res Md Br ltac:(lia)ltac:(lia)Cap Ch Run)as L.
split;[|intros a H;apply Keep;lia].
split;[exists sp;exact(conj(proj2(proj2 Pt))Bound)|].
pose proof(Yfg2 fs _(memory t)_ _ _ Tail Rest Keep)as Old.
unfold cursor_link in L;destruct(slot<? 15).
-- destruct L as[T K];exists root;split;[exact T|].
apply(below_push _ _ _ prev End);[rewrite K;exact Link|exact Old].
-- destruct L as(q&Eq&T);rewrite Link in Eq;injection Eq as<-;exists prev;auto.
- destruct(Yfg4 s t hp fp sp root fs Config Run)as(next&PtrNext&LE).
destruct(Yb7P s t hp fp sp root fs M P O Top Md Ch Own Run)as(High&Cases).
pose proof(Yfg2 fs _(memory t)_ _ _ Ch Stack High)as Old.
split;[|intros a H;apply High;lia].
split;[exists next;split;[exact PtrNext|lia]|].
destruct Cases as[(_&T)|(q&T&_&Link&Room&_)].
+exists root;auto.
+exists q;split;[exact T|eapply below_push;[lia|exact Link|exact Old]].
Qed.
Theorem Yfg6 {F}(entry last:state 64 F)rank hi:Y27 entry rank ->Yfg3 entry hi ->witness_prefix entry last ->YvK entry last hi.
Proof.
intros Ranked Start Trace.
assert(Inv:(exists n,Y27 last n) /\ Yfg3 last hi/\ YvK entry last hi).
{ induction Trace as[|s t v Path IH Guard Go Clock Run].
- split;[exists rank;exact Ranked|split;[exact Start|intros a H;reflexivity]].
- destruct IH as([n[(-> &Stop)|(h&fp&sp&root&fs&mode&C& ->)]] &Safe&Mem).
+change(eval s(Cmp NotEqual(Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v))in Guard.
cbn[eval]in Guard;rewrite Stop in Guard;injection Guard as<-;contradiction.
+destruct(YaHy(dec_clock s)t h fp sp root fs mode C Run)as(k&_&Next).
destruct(Yfg5(dec_clock s)t h fp sp root fs mode hi C Safe Run)as(End&Keep).
split;[exists k;exact Next|split;[exact End|]].
intros a Fit;rewrite(Keep a Fit);exact(Mem a Fit). }
exact(proj2(proj2 Inv)).
Qed.
Theorem witness_decoder_high {F} (s:state 64 F)hp fp sp a:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->w2n sp<=w2n a ->Yb8a s(Yh guestFn__decode_witness_node_body)a(memory s a).
Proof.
intros M P O Fit;apply Yb8b.
change(drop_declarations(Yh guestFn__decode_witness_node_body))with(Seq witness_scan(panLang.Return(Var Local(strlit "result")))).
unfold Yb8a.
cbn[Yh guestFn__decode_witness_node_body body after_declarations].
intros top[= <-]result[= <-]curp Pval curn Nval mode[= <-]slot[= <-]go[= <-].
match goal with|- forall _ _,evaluate(_,?st)=_ ->_=>set(entry:=st)end.
assert(Rank:Y27 entry(YoQ(w2n sp-w2n fp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold Ysi;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry Ybx(n2w 0) /\ Ya entry YeS(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }
intros v t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Start:witness_prefix entry entry)by constructor.
destruct(evaluate(witness_scan,entry))as[[res|]u]eqn:L.
- injection E as Eq _;subst res;destruct(Yb8Z _ entry entry Rank Start _ _ L I)as[Bad _];discriminate Bad.
- destruct(Yb8Z _ entry entry Rank Start _ _ L I)as[_ Path].
assert(Safe:Yfg3 entry(w2n sp)).
{ split;[exists sp;exact(conj(proj2(proj2 P))(N.le_refl _))|].
exists(n2w 0);split;[unfold entry,Ya,Ybx;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|constructor]. }
pose proof(Yfg6 entry u _ _ Rank Safe Path a Fit)as Kept.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:? end;try discriminate E;injection E as _<-;exact Kept.
Qed.
Lemma Yfg7 {F} (s:state 64 F)hp fp sp a:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->w2n sp<=w2n a ->Yb8a s(Yh guestFn__decode_witness_node_mpt)a(memory s a).
Proof.
intros M P O Fit v t E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(e&u&_&R& ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(nd&z&_&T& ->).
destruct(YaeH _ _ _ _ _ _ _ _ _ _ _ T)as(vs&pc&ls&rt&rv&mid&L&Run&Tail).
assert(D:FLOOKUP Yi(strlit "_decode_witness_node_body")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_witness_node_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;cbn[set_var set_locals code]in L;rewrite(proj1 M),D in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
apply YM2 in Tail;subst z.
match type of Run with evaluate(_,?entry)=_=>exact(witness_decoder_high entry hp fp sp a M P O Fit _ _ Run)end.
Qed.
Lemma Yfg8 {F} (s t:state 64 F)hp fp sp v a:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->evaluate(Yh guestFn__decode_witness_node,s)=(Some(panSem.Return v),t) ->w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros M Ptr Ord E Fit.
destruct(Ybc _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&mark&z&u& [= <-] &L&Call&Rest& ->).
rewrite(proj1 M)in L.
destruct(mark_result pc ls rt s z sp mark L(proj2(proj2 Ptr))Call)as[-> ->].
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(e&y&_&Body& ->).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(nd&endst&_&T& ->).
match type of T with evaluate(_,?entry)=_=>set(start:=entry)in*end.
destruct(YaeH _ _ _ _ _ _ _ _ _ _ _ T)as(vs&body0&ls0&sh&item&parsed&L0&Run&Tail).
assert(D:FLOOKUP Yi(strlit "_decode_witness_node_mpt")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],(Yh guestFn__decode_witness_node_mpt,One)))by(vm_compute;reflexivity).
assert(C:code start=Yi)by exact(proj1 M).
unfold lookup_code in L0;rewrite C,D in L0;destruct(_&&_)%bool;[injection L0 as<- <- <-|discriminate L0].
match type of Run with evaluate(_,?entry)=_=>pose proof(Yfg7 entry hp fp sp a M Ptr Ord Fit _ _ Run)as Kept end.
assert(NoR:forall(a b:state 64 F)w,evaluate(panLang.Call(Some(None,None)) (strlit "scratch_release") [Var Local(strlit "mark")],a)<>(Some(panSem.Return w),b)).
{ intros sa b w H;destruct(YbM _ _ _ _ _ H I)as(? & ? & ? & ? & ? & ? &_&_&_&Bad&_);discriminate. }
destruct(YdA _ _ _ _ _ NoR Tail)as(released&Rel&Finish).
destruct(YbM _ _ _ _ _ Rel I)as(args' &pc' &ls' &rt' &v' &done0&Args&Look&Ran&_& ->).
assert(Va:Ya(set_var(strlit "nd")item(set_locals(locals start)parsed)) (strlit "mark")sp).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change(extra.OPT_MMAP(eval(set_var(strlit "nd")item(set_locals(locals start)parsed))) [Var Local(strlit "mark")]=Some args')in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Va in Args;injection Args as<-.
cbn[set_var set_locals code]in Look;rewrite(proj1(YI _ _ _ _ Run M))in Look.
destruct(YaCt _ _ _ _ _ _ _ Look Ran)as[G Mem].
apply YM2 in Finish;subst endst.
change(memory done0 a=memory s a);rewrite Mem;exact Kept.
Qed.
End QbIF.
Module QbIG.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QbIF QT QU Qa1D Qa7N Qa7I Qaa QaI Qh4 QaO QQ Qax QaB QaZ QaNL QbB QtJ QN Qa1 QaA Qar Qa10 Q9h QkB Qa7L QgE QcG Qad Qa7E Qa0y Qa7O QaNJ Qa1J QrZ Qa18 QhT Qa72 Qa0X Qa0Y.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import Ast.
Import Parameters.
Definition Yfg9 {F} (s:state 64 F) :=Ya s go_key(n2w 0) /\ Ya s YeS(n2w 0) /\ exists c,Ya s(strlit "result")c/\ w2n c+32<=scratchStart.
Lemma YfgA {F} (s t:state 64 F)hp fp sp root fs mode:Ysi s hp fp sp root fs mode ->Ya s go_key(n2w 1) ->evaluate(snd Yiy,s)=(None,t) ->Ya t go_key(n2w 1) \/Yfg9 t.
Proof.
intros C Go Run;pose proof C as(_&_&Ord&Top&Md&Ch&_&Cases).
destruct Cases as[(-> &Nonempty)|[(-> &child&Res&Room)| ->]].
- left;rewrite(YaH8 s Md)in Run;unfold Ya;rewrite(Ybf go_key YaH7 eq_refl s t None Run I);exact Go.
- destruct fs as[|f fs].
+change(root=n2w 0)in Ch;subst root;rewrite(YaAA s Md Top)in Run.
destruct(YcZ _ _ _ _ Run)as(w& [= <-] & ->);right.
unfold Yfg9,Ya,YeS,go_key in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[exact Md|exists child;split;[exact Res|destruct Ord as(_&Bound&_);lia]]].
+left;rewrite(YaFs s root Md Top(proj1 Ch))in Run;unfold Ya;rewrite(Ybf go_key YaFq eq_refl s t None Run I);exact Go.
- left;rewrite(YaHd s Md)in Run;unfold Ya;rewrite(Ybf go_key YaHc eq_refl s t None Run I);exact Go.
Qed.
Theorem YfgB {F} rank(s t:state 64 F)hp a:Y27 s rank ->heap_mark s hp ->Ya s go_key(n2w 1) ->scratchStart<=w2n a ->evaluate(witness_scan,s)=(None,t) ->exists child next,Ya t(strlit "result")child/\ a<>(child+n2w 24)%w/\ heap_mark t next/\ w2n hp<=w2n next.
Proof.
revert s t hp;induction rank as[rank IH]using(well_founded_induction N.lt_wf_0).
intros s t hp Ranked Ptr Go Fit E.
destruct Ranked as[(-> &Stop)|(h&fp&sp&root&fs&mode&C& ->)].
- pose proof(Yb8R s _ _ _ Go Stop)as Eq;discriminate.
- assert(H:heap_mark s h)by exact(proj1(proj1(proj2 C)));unfold heap_mark in Ptr,H;rewrite Ptr in H;injection H as<-.
unfold witness_scan in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
change(eval s(fst Yiy))with(eval s(Cmp NotEqual(Var Local go_key)(panLang.Const(n2w 0))))in E.
cbn[eval]in E;rewrite Go in E;cbn[word_cmp ValWord]in E.
destruct(clock s=?0)eqn:NoClock;[discriminate E|].
destruct(evaluate(snd Yiy,dec_clock s))as[[res|]u]eqn:B.
+pose proof(YaUR _ _ _ B)as Ok;destruct res;try contradiction;discriminate E.
+destruct(Yb85(dec_clock s)u hp fp sp root fs mode C B)as([next[U Rise]] &_).
destruct(YfgA(dec_clock s)u hp fp sp root fs mode C Go B)as[On|(Off&Md&child&Res&Room)].
*destruct(YaHy(dec_clock s)u hp fp sp root fs mode C B)as(k&Lt&R).
destruct(IH k Lt u t next R U On Fit E)as(child&final&Result&Other&End&More).
exists child,final;repeat split;assumption||lia.
*change(evaluate(witness_scan,u)=(None,t))in E;rewrite(YaAB u Off)in E;injection E as<-.
exists child,next;repeat split;[exact Res|intros Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(assert(scratchStart<=dimword 64)by(vm_compute;discriminate);lia);lia|exact U|exact Rise].
Qed.
Theorem YfgC {F} (s:state 64 F)hp fp sp a:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->scratchStart<=w2n a ->Yb8g s(Yh guestFn__decode_witness_node_body)hp a.
Proof.
intros M P O Fit;apply Yb8h.
change(drop_declarations(Yh guestFn__decode_witness_node_body))with(Seq witness_scan(panLang.Return(Var Local(strlit "result")))).
unfold Yb8g.
cbn[Yh guestFn__decode_witness_node_body body after_declarations].
intros top[= <-]result[= <-]curp Pval curn Nval mode[= <-]slot[= <-]go[= <-].
match goal with|- forall _ _,evaluate(_,?st)=_ ->_=>set(entry:=st)end.
assert(Rank:Y27 entry(YoQ(w2n sp-w2n fp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold Ysi;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry Ybx(n2w 0) /\ Ya entry YeS(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }
intros v t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Start:witness_prefix entry entry)by constructor.
destruct(evaluate(witness_scan,entry))as[[res|]u]eqn:L.
- injection E as Eq _;subst res;destruct(Yb8Z _ entry entry Rank Start _ _ L I)as[Bad _];discriminate Bad.
- destruct(Yb8Z _ entry entry Rank Start _ _ L I)as[_ Path].
assert(Go:Ya entry go_key(n2w 1))by(unfold entry,go_key,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YfgB _ entry u hp a Rank(proj1 P)Go Fit L)as(child&next&Res&Other&Ptr&Rise).
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Res in E;destruct(_<=?_)in E;[injection E as<- <-|discriminate].
exists child,next;repeat split;assumption||reflexivity.
Qed.
Lemma YfgD {F} (s:state 64 F)hp fp sp a:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->scratchStart<=w2n a ->Yb8g s(Yh guestFn__decode_witness_node_mpt)hp a.
Proof.
intros M P O Fit v t E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(e&u&_&R& ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(nd&z&_&T& ->).
destruct(YaeH _ _ _ _ _ _ _ _ _ _ _ T)as(vs&pc&ls&rt&rv&mid&L&Run&Tail).
assert(D:FLOOKUP Yi(strlit "_decode_witness_node_body")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_witness_node_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;cbn[set_var set_locals code]in L;rewrite(proj1 M),D in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
match type of Run with evaluate(_,?entry)=_=>destruct(YfgC entry hp fp sp a M P O Fit _ _ Run)as(child&next&Val&Other&Ptr&Rise)end.
subst rv;lazymatch type of Tail with evaluate(_,?st)=_=>destruct(Y8W st _(strlit "nd")child _ ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Tail)as(-> & ->)end.
exists child,next;repeat split;assumption||reflexivity.
Qed.
Lemma YfgE {F} (s t:state 64 F)hp fp sp v a:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->evaluate(Yh guestFn__decode_witness_node,s)=(Some(panSem.Return v),t) ->scratchStart<=w2n a ->exists child next,v=ValWord child/\ a<>(child+n2w 24)%w/\ heap_mark t next/\ w2n hp<=w2n next.
Proof.
intros M Ptr Ord E Fit.
destruct(Ybc _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&mark&z&u& [= <-] &L&Call&Rest& ->).
rewrite(proj1 M)in L.
destruct(mark_result pc ls rt s z sp mark L(proj2(proj2 Ptr))Call)as[-> ->].
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(e&y&_&Body& ->).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(nd&endst&_&T& ->).
match type of T with evaluate(_,?entry)=_=>set(start:=entry)in*end.
destruct(YaeH _ _ _ _ _ _ _ _ _ _ _ T)as(vs&body0&ls0&sh&item&parsed&L0&Run&Tail).
assert(D:FLOOKUP Yi(strlit "_decode_witness_node_mpt")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],(Yh guestFn__decode_witness_node_mpt,One)))by(vm_compute;reflexivity).
assert(C:code start=Yi)by exact(proj1 M).
unfold lookup_code in L0;rewrite C,D in L0;destruct(_&&_)%bool;[injection L0 as<- <- <-|discriminate L0].
match type of Run with evaluate(_,?entry)=_=>destruct(YfgD entry hp fp sp a M Ptr Ord Fit _ _ Run)as(child&next&Val&Other&Hp&Rise)end.
assert(NoR:forall(a b:state 64 F)w,evaluate(panLang.Call(Some(None,None)) (strlit "scratch_release") [Var Local(strlit "mark")],a)<>(Some(panSem.Return w),b)).
{ intros sa b w H;destruct(YbM _ _ _ _ _ H I)as(? & ? & ? & ? & ? & ? &_&_&_&Bad&_);discriminate. }
destruct(YdA _ _ _ _ _ NoR Tail)as(released&Rel&Finish).
destruct(YbM _ _ _ _ _ Rel I)as(args' &pc' &ls' &rt' &v' &done0&Args&Look&Ran&_& ->).
assert(Va:Ya(set_var(strlit "nd")item(set_locals(locals start)parsed)) (strlit "mark")sp).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change(extra.OPT_MMAP(eval(set_var(strlit "nd")item(set_locals(locals start)parsed))) [Var Local(strlit "mark")]=Some args')in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Va in Args;injection Args as<-.
cbn[set_var set_locals code]in Look;rewrite(proj1(YI _ _ _ _ Run M))in Look.
destruct(YaCt _ _ _ _ _ _ _ Look Ran)as[G Mem].
subst item;lazymatch type of Finish with evaluate(_,?st)=_=>destruct(Y8W st _(strlit "nd")child _ ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Finish)as(-> & ->)end.
exists child,next;repeat split;try assumption;try reflexivity.
change(heap_mark done0 next);unfold heap_mark;rewrite G,FLOOKUP_UPDATE;exact Hp.
Qed.
Lemma YfgF {F} (s t:state 64 F)hp fp sp root a:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ya s(strlit "nd")root ->scratchStart<=w2n a ->a<>(root+n2w 24)%w ->evaluate(YcR0,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M P O Nd Below Away E.
destruct(Yhp _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&u& [= <-] &L&Run&Body& ->).
rewrite(proj1 M)in L.
destruct(YAC(n2w 32)pc ls rt(dec_clock s)z hp fp sp v(proj1 M)P O L Run)as(-> &Room&Pt&Ot&Mem).
destruct(Ya2 _ _ _ _ Body)as(mid&Copy&Store).
set(start:=set_var(strlit "h") (ValWord hp) (set_locals(locals s)z))in*.
assert(H:Ya start(strlit "h")hp)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(R:Ya start(strlit "nd")root)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(C:code start=Yi)by exact(proj1(YI _ _ _ _ Run M)).
change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room.
destruct(copy_call_range start mid(Var Local(strlit "h")) (Var Local(strlit "root_hash")) (panLang.Const(n2w 32))hp 32 C H eq_refl ltac:(vm_compute;reflexivity)ltac:(pose proof(w2n_lt(Yab hp(n2w 32)));lia)Copy)as(Loc&Preserve).
assert(R':Ya mid(strlit "nd")root)by(unfold Ya;rewrite Loc;exact R).
assert(H':Ya mid(strlit "h")hp)by(unfold Ya;rewrite Loc;exact H).
destruct(YbQ mid u _(Var Local(strlit "h"))_ _(Ybg _ _ _ _ R')H' Store)as(_&_&Other).
change(memory u a=memory s a);rewrite Other by exact Away;rewrite Preserve by(right;destruct Ot as(_&Bound&_);lia).
change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
Lemma YfgG {F} (s t:state 64 F)hp fp sp root a v:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ya s(strlit "nd")root ->scratchStart<=w2n a ->a<>(root+n2w 24)%w ->evaluate(Seq YcR4(panLang.Return(Var Local(strlit "nd"))),s)=(Some(panSem.Return v),t) ->memory t a=memory s a.
Proof.
intros M P O Nd Fit Away E.
assert(Fall:forall(u z:state 64 F)w,evaluate(YcR4,u)<>(Some(panSem.Return w),z)).
{ intros u z w R;exact(YiD YcR4 eq_refl _ _ _ R). }
destruct(YdA _ _ _ _ _ Fall E)as(mid&Prefix&Ret).
apply YM2 in Ret;subst t;change(memory mid a=memory s a).
unfold YcR4 in Prefix;rewrite evaluate_eqn in Prefix;cbn[evaluate_body]in Prefix.
destruct(eval s _)as[[[w]| | ]|];try discriminate Prefix;destruct(negb _).
- exact(YfgF s mid hp fp sp root a M P O Nd Fit Away Prefix).
- rewrite evaluate_eqn in Prefix;injection Prefix as<-;reflexivity.
Qed.
Theorem YfgH {F} (s t:state 64 F)hp fp sp v a:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->evaluate(Yh guestFn_decode_witness_to_mpt,s)=(Some(panSem.Return v),t) ->w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros M P O E Fit.
assert(HighAddr:scratchStart<=w2n a)by(destruct O as(_&_&B&C&_);lia).
destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&empty&z&u&Args&L&Run&Rest& ->).
rewrite(proj1 M)in L.
assert(Pre:QtJ.framed s(set_locals ls(dec_clock s))hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;intros;reflexivity]]]).
pose proof(YaFi _ _ _ _ L s _ z hp fp sp empty Pre Run)as Post.
destruct(Y6C _(panLang.Return(panLang.Const(n2w 0)))_ _ _ _ eq_refl Rest)as[Early|DB].
- rewrite evaluate_eqn in Early;cbn[evaluate_body eval]in Early;destruct(_<=?_)in Early;try discriminate Early;injection Early as _<-.
exact(proj2(proj2(proj2(proj2 Post)))a Fit).
- destruct(Ybc _ _ _ _ _ _ _ _ DB)as(vs1&pc1&ls1&rt1&r&looked&u1&A1&L1&R1&Next& ->).
cbn[set_var set_locals code]in L1;rewrite(proj1(proj1 Post))in L1.
lazymatch type of R1 with evaluate(_,?entry)=_=>pose proof(YaFk _ _ _ _ L1 s entry looked hp fp sp r Post R1)as PostDB end.
destruct PostDB as(M1&O1&P1&Below&High).
lazymatch type of Next with evaluate(_,?entry)=_=>pose proof(after_mpt_guard _ _ _ entry _ _(proj1 M1)Next)as Decode end.
destruct(Ybc _ _ _ _ _ _ _ _ Decode)as(vs2&pc2&ls2&rt2&nd&parsed&u2&A2&L2&R2&Cache& ->).
assert(D:FLOOKUP Yi(strlit "_decode_witness_node")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_witness_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L2;cbn[set_var set_locals code]in L2;rewrite(proj1 M1),D in L2;destruct(_&&_)%bool;[injection L2 as<- <- <-|discriminate L2].
lazymatch type of R2 with evaluate(_,?entry)=_=>set(node_entry:=entry)in R2 end.
pose proof(Yfg8 node_entry parsed hp fp sp nd a M1 P1 O1 R2 Fit)as Keep.
destruct(YfgE node_entry parsed hp fp sp nd a M1 P1 O1 R2 HighAddr)as(root&next& -> &Other&H&Rise).
destruct(YaeJ node_entry parsed hp fp sp _ M1 P1 O1 R2)as(h&Pt&Ot).
unfold heap_mark in H;rewrite(proj1 Pt)in H;injection H as<-.
match type of Cache with evaluate(_,?st)=_=>set(start:=st)in*end.
assert(Nd:Ya start(strlit "nd")root)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YfgG start u2 h fp sp root a v(YI _ _ _ _ R2 M1)Pt Ot Nd ltac:(lia)Other Cache)as End.
change(memory u2 a=memory s a);rewrite End;change(memory parsed a=memory s a);rewrite Keep;exact(High a Fit).
Qed.
End QbIG.
Module QbIH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbFE QayF Qct QDq QcA QbIG Qau Qaj FirstDirectRows QQ Qar QJe QanY QqD QaD Qi7 QGO QN QT Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Theorem YfgI {F}(e t:state 64 F)hp fp sp ws item v:mapped e ->YaI e hp fp sp ->YbA hp fp sp ->sourceBase<=w2n ws ->Yb0 e hp ws item ->evaluate(Yh guestFn_ws_storage_trie,e)=(Some(panSem.Return v),t) ->YvK e t(w2n sp).
Proof.
intros M P O Ws Cache Run a High.
destruct trie_tables as(Tdec&Tset&Rget).
unfold guestFn_ws_storage_trie in Run;cbn[Yh]in Run.
destruct(YdM0 _ _ _ _ e t _ Run ltac:(discriminate))as(val&u&Ev&_&Run1&Et).
rewrite(ws_slot_eval e hp ws item Cache)in Ev;injection Ev as<-.
set(e1:=set_var(strlit "t")(ValWord(Yq item))e)in*.
destruct(Ydr2 _ _ _ _ _ e1 u v Run1)as(b1&ls1&rt1&mv&mid&last&En1&G1&Edge1&Tail1&Eu).
destruct(reader_entry e1 mid(strlit "htab_get")_ _ _ _ _(proj1 M)Rget En1 G1)as(Mm1&Gm1&Dm1&Bm1&Cm1).
lazymatch type of Tail1 with evaluate(_,?st0)=_=>set(n1:=st0)in*end.
assert(Mn1:Yx n1=Yx e)by(unfold n1,Yx;cbn;rewrite Mm1,Gm1;reflexivity).
assert(Dn1:memaddrs n1=memaddrs e)by exact Dm1.
assert(Bn1:be n1=be e)by exact Bm1.
assert(Cn1:code n1=Yi)by exact Cm1.
rewrite evaluate_eqn in Tail1;cbn[evaluate_body]in Tail1;rewrite fix_clock_evaluate in Tail1.
destruct(evaluate(If _ _ _,n1))as[[r1|]u1]eqn:B1.
- injection Tail1 as -> <-.
lazymatch type of B1 with evaluate(?q,_)=_=>pose proof(Ygp(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl n1 u1 _ Cn1 B1)as Du end.
subst t u;change(memory u1 a=memory e a).
rewrite(f_equal fst Du:memory u1=memory n1);rewrite(f_equal fst Mn1:memory n1=memory e);reflexivity.
- assert(Eu1:u1=n1).
{ revert B1;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval n1(Cmp _ _ _))as[x|];[destruct x;try match goal with w:word_lab _ _|-_=>destruct w end|];try(intros B;injection B as E0 _;discriminate E0).
match goal with|-match ?w with Word _=>_ end=_ ->_=>destruct w end.
match goal with|-context[if negb ?b then _ else _]=>destruct(negb b)end;rewrite evaluate_eqn;cbn[evaluate_body];[|intros B;injection B as<-;reflexivity].
repeat match goal with|-context[match ?c with _=>_ end]=>destruct c end;intros B;try discriminate B. }
subst u1.
destruct(Ydr2 _ _ _ _ _ n1 last v Tail1)as(b2&ls2&rt2&nv&mid2&last2&En2&G2&Edge2&Tail2&Elast).
destruct(Ydv n1(strlit "decode_witness_to_mpt")_ b2 ls2 rt2 _ _ _ 1%nat(strlit "root_hash")(Var Local(strlit "root"))Cn1 En2 Tdec eq_refl eq_refl)as(o2&Eb2&_&_);subst b2.
set(e2:=set_locals ls2(dec_clock n1))in*.
assert(Me2:mapped e2)by(split;[exact Cn1|change(memaddrs n1=ordinaryDomain);rewrite Dn1;exact(proj2 M)]).
assert(Ge2:globals e2=globals e)by exact(f_equal snd Mn1).
assert(P2:YaI e2 hp fp sp)by(unfold YaI in*;rewrite Ge2;exact P).
assert(Cache2:Yb0 e2 hp ws item)by exact(cache_transfer e e2 hp ws item Mn1 Dn1 Bn1 Cache).
destruct(YeM9 e2 mid2 hp fp sp ws item nv Me2 P2 O Ws Cache2 G2)as(stop&Pstop&Span&CacheM).
pose proof(YI _ e2 _ _ G2 Me2)as Mm2.
lazymatch type of Tail2 with evaluate(_,?st0)=_=>set(n2:=st0)in*end.
assert(Cn2:code n2=Yi)by exact(proj1 Mm2).
pose proof(fun Hf=>YaE _ _ n2 last2 v Hf Tail2)as RS;destruct(RS eq_refl)as(u3&Dc&Rt).
destruct(call_none _ _ n2 u3 Dc)as(b3&ls3&rt3&v3&z3&En3&Run3&Eu3).
destruct(Ydv n2(strlit "htab_set")_ b3 ls3 rt3 _ _ _ 0%nat(strlit "t")(Var Local(strlit "t"))Cn2 En3 Tset eq_refl eq_refl)as(ot&Eb3&Eot&Hot);subst b3.
destruct(Ydv n2(strlit "htab_set")_ _ ls3 rt3 _ _ _ 1%nat(strlit "key")(Var Local(strlit "root"))Cn2 En3 Tset eq_refl eq_refl)as(ok&_&Eok&Hok).
destruct(Ydv n2(strlit "htab_set")_ _ ls3 rt3 _ _ _ 2%nat(strlit "value")(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 1)])Cn2 En3 Tset eq_refl eq_refl)as(ov&_&_&Hov).
assert(Lt:FLOOKUP(locals n2)(strlit "t")=Some(ValWord(Yq item))).
{ unfold n2,n1,e1;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn;reflexivity. }
cbn[eval lookup_kvar]in Eot;rewrite Lt in Eot;injection Eot as<-.
set(e3:=set_locals ls3(dec_clock n2))in*.
assert(Me3:mapped e3)by exact Mm2.
destruct(cache_transfer mid2 e3 stop ws item eq_refl eq_refl eq_refl CacheM)as(_&_&_&_&Ready).
assert(Bound:w2n Yy<=w2n a)by(change(scratchStart<=w2n a);destruct O as(_&_&Fp&Sp&_);lia).
pose proof(YM3 e3 z3 stop item ok ov v3(YaQ e3 stop item Ready)Pstop(proj2 Span)Me3 Hot Hok Hov Run3 a Bound)as Keep.
lazymatch type of Rt with evaluate(?q,_)=_=>pose proof(Ygp(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl u3 last2 _ ltac:(subst u3;exact(proj1(YI _ e3 _ _ Run3 Me3)))Rt)as Dr end.
subst t u last u3.
change(memory last2 a=memory e a);rewrite(f_equal fst Dr:memory last2=memory(set_locals(locals n2)z3)).
change(memory z3 a=memory e a);rewrite Keep.
change(memory mid2 a=memory e a);rewrite(YfgH e2 mid2 hp fp sp nv a Me2 P2 O G2 High).
exact(f_equal(fun m=>m a)(f_equal fst Mn1:memory n1=memory e)).
Qed.
End QbIH.
Module QbII.
Import Base Classical.
Import extra.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import asm.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qax Qad QaP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaDY QbL Qao QaA Qbb.
Import Parameters.
Import QaDZ QaDa.
Definition outside_header(frame:heap_assertion)(base:word 64)(size:N):=forall a,cells frame a ->w2n a<w2n base \/w2n base+size<=w2n a.
Definition YfgJ {F} (header:mlstring)size names p:=forall(s t:state 64 F)base hp ret frame,code s=Yi ->Ya s header base ->YzK names s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n base+size<=w2n hp ->w2n hp<=w2n Yy ->evaluate(p,s)=(Some(panSem.Return ret),t) ->outside_header frame base size ->holds frame(memory s) ->holds frame(memory t).
Lemma YfgK {F} header size names key e p:key<>header ->@YfgJ F header size(key::names)p -> @YfgJ F header size names(Dec key One e p).
Proof.
intros Diff Next s t base hp ret frame C Pointer Scalars Hp Floor Limit Run Below Saved.
destruct(YbjE _ _ _ _ _ _ Run)as(w&u&Tail&Mem);rewrite Mem.
apply(Next(set_var key(ValWord w)s)u base hp ret frame C(YbjD _ _ _ _ _ Diff Pointer) (YbjC _ _ _ _ Scalars)Hp Floor Limit Tail Below Saved).
Qed.
Lemma YfgL {F} header size names key args p:key<>header ->@YfgJ F header size(key::names)p -> @YfgJ F header size names(DecCall key One(strlit "alloc")args p).
Proof.
intros Diff Next s t base hp ret frame C Pointer Scalars Hp Floor Limit Run Below Saved.
destruct(Ybj7 _ _ _ _ s t ret C Run)as(fresh&bytes&alloc&u&H&Fit&High&M&Ca&G&Arg&Tail& ->).
rewrite Hp in H;injection H as Eq;subst fresh;specialize(Fit Limit).
set(v:=set_locals(locals s)alloc)in*;set(entry:=set_var key(ValWord hp)v)in*.
change(holds frame(memory u)).
apply(Next entry u base(Yab hp bytes)ret frame Ca(YbjD _ _ _ _ _ Diff Pointer) (YbjC _ _ _ _ Scalars));try assumption.
- change(FLOOKUP(globals alloc)(strlit "heap_ptr")=Some(ValWord(Yab hp bytes)));rewrite G,FLOOKUP_UPDATE;reflexivity.
- lia.
- unfold entry,v;change(holds frame(memory alloc));now rewrite M.
Qed.
Lemma YfgM {F} header size names off e p:w2n off+8<=size ->scalar_field names e=true ->@YfgJ F header size names p -> @YfgJ F header size names(Seq(Store(Op Add[Var Local header;Const off])e)p).
Proof.
intros Offset Scalar Next s t base hp ret frame C Ptr Names Heap Floor Hi Run Below Hold.
destruct(YaAK _ _ _ Scalar Names)as(v&V).
assert(A:eval s(Op Add[Var Local header;Const off])=Some(ValWord(base+off)%w))by exact(Ybg s header base off Ptr).
destruct(YdA _ _ _ _ _(Ynh(Store(Op Add[Var Local header;Const off])e)eq_refl)Run)as(u&Store&Tail).
rewrite evaluate_eqn in Store;cbn[evaluate_body]in Store;rewrite A,V in Store.
cbn[ValWord flatten mem_stores]in Store;unfold mem_store in Store.
destruct(classical_dec _)in Store;[injection Store as<-|discriminate Store].
set(u:=set_memory(combin.UPDATE(base+off)%w v(memory s))s)in*.
refine(Next u t base hp ret frame C Ptr Names Heap Floor Hi Tail Below _).
eapply holds_local;[|exact Hold].
intros a T;unfold u;cbn[memory set_memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[Alias|];[|reflexivity].
exfalso;specialize(Below a T);subst a.
unfold word_add in Below;rewrite w2n_n2w,N.mod_small in Below;[lia|pose proof(w2n_lt Yy);lia].
Qed.
Lemma YfgN {F} header size names e:@YfgJ F header size names(panLang.Return e).
Proof.
intros s t base hp ret frame C Ptr Fields Heap Floor Hi Run Below Hold.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e);[destruct(_<=?_)|];try discriminate Run.
injection Run as _<-;exact Hold.
Qed.
Lemma YfgO {F} header size names key g(constant:word 64)p:key<>header ->@YfgJ F header size names p -> @YfgJ F header size names(Seq(If g(Assign Local key(Const constant))panLang.Skip)p).
Proof.
intros Diff Next s t base hp ret frame C Ptr Names Heap Floor Hi Run Below Hold.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| | ]|];try discriminate Run.
destruct(negb _)in Run.
- rewrite(evaluate_eqn(Assign _ _ _))in Run;cbn[evaluate_body eval]in Run.
destruct(is_valid_value _ _ _ _)in Run;[|discriminate].
assert(Scalars:YzK names(set_var key(ValWord constant)s)).
{ intros k In;apply(YbjC names key s constant Names k);right;exact In. }
exact(Next(set_var key(ValWord constant)s)t base hp ret frame C(YbjD _ _ _ _ _ Diff Ptr)Scalars Heap Floor Hi Run Below Hold).
- rewrite(evaluate_eqn panLang.Skip)in Run;exact(Next s t base hp ret frame C Ptr Names Heap Floor Hi Run Below Hold).
Qed.
Lemma YfgP {F} header names bytes tail(s t:state 64 F)hp ret frame: @YfgJ F header(w2n bytes)names tail ->code s=Yi ->YzK names s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->evaluate(DecCall header One(strlit "alloc")[Const bytes]tail,s)=(Some(panSem.Return ret),t) ->outside_header frame hp(w2n bytes) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros Frame C Names Hp Limit Run Below Safe.
destruct(Ybj7 _ _ _ _ s t ret C Run)as(base&size&mid&fin&H&Fits&Hi&Mem&Code&G&Args&Tail& ->).
rewrite Hp in H;injection H as Eq;subst base.
change(Some[ValWord bytes]=Some[ValWord size])in Args;injection Args as Eq;subst size.
set(v:=set_locals(locals s)mid)in*;set(entry:=set_var header(ValWord hp)v)in*.
change(holds frame(memory fin)).
apply(Frame entry fin hp(Yab hp bytes)ret frame Code);try assumption.
- unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(header=header));congruence.
- intros k In;apply(YbjC names header v hp Names k);right;exact In.
- unfold entry,v;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(Fits Limit).
- unfold entry,v;change(holds frame(memory mid));now rewrite Mem.
Qed.
Lemma YfgQ {F}: @YfgJ F(strlit "t") (w2n YbjL)[strlit "key_len";strlit "cap"]YbjM.
Proof.
cbv[YbjM Yh guestFn_htab_new body].
repeat first[solve[apply YfgN]|apply YfgO;[discriminate|]|apply YfgK;[discriminate|]|apply YfgL;[discriminate|]|apply YfgM;[vm_compute;discriminate||reflexivity|vm_compute;reflexivity|]].
Qed.
Theorem YfgR {F} (s t:state 64 F)hp key_len cap ret frame:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "key_len")key_len ->Ya s(strlit "cap")cap ->evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->outside_header frame hp(w2n YbjL) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Heap Limit Key Cap Run Below Safe;rewrite new_table_entry in Run.
apply(YfgP(strlit "t") [strlit "key_len";strlit "cap"]YbjL YbjM s t hp ret frame YfgQ C);try assumption.
intros k[<-|[<-|[]]];[exists(panSem.Word key_len);exact Key|exists(panSem.Word cap);exact Cap].
Qed.
End QbII.
Module QbIJ.
Import Qas.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDs Qau Qa8 Qae Qa0 Qdi QaT Qbl QQ QJ Qab QU QT QN QpS.
Open Scope N_scope.
Import QjQ QdB QFO.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAq Qawd Qawf QVW QVa Qce Qab.
Import Parameters SourceSemantics.
Import QaP Qawi.
Import Qfu Qc8 Qu1 Qhr Qgl QoR QaA QlD.
Import list.
Import extra.
Local Opaque evaluate Yi.
Definition YfgS(e:exp 64):prog 64:=Call(Some(None,None))(strlit "htab_set") [Var Local(strlit "written");e;Const(n2w 1)].
Theorem YfgT {F}(s t:state 64 F)tab stop e:mapped s ->Ya s(strlit "written")tab ->YyG s tab stop 20 24 ->evaluate(YfgS e,s)=(None,t) ->globals t=globals s/\ locals t=locals s/\Yn t stop/\ YH3 t stop tab 20 24(Ywl YBh tab 24) /\ forall a,w2n a+8<=w2n tab \/w2n stop<=w2n a ->memory t a=memory s a.
Proof.
intros M W(Hp&Al&Size&New)Run.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&p&ls&rt&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "written");e;Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite W in Args;destruct(eval s e)as[val|]eqn:Read in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool eqn:B in Look;[|discriminate Look].
injection Look as P L R;subst p ls rt.
apply Bool.andb_true_iff in B as[_ Sh];apply bool_decide_spec in Sh.
inversion Sh as[|a b rest vals E S];subst;inversion S as[|a b rest vals Shape Tail];subst.
destruct(QbL.YfD val(eq_sym Shape))as(k& ->).
match type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(T:Ya en(strlit "t")tab/\Ya en(strlit "key")k/\Ya en(strlit "value")(n2w 1)).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct T as(T&K&V).
destruct(YbmK en u tab stop 20 24 YBh k(n2w 1)rv New ltac:(intros b len H;contradiction)Hp(proj2 Size)M T K V Body)as(Ptr&Ready&_).
destruct New as(ks&ns&ord&half&Lay&Head&Empty&Min&Ak&An&Ao&End&Sep).
assert(Ix:w2n(n2w 1:word 64)<=2*half)by(change(1<=2*half);lia).
assert(Pos:w2n(n2w 0:word 64)<2*half)by(change(0<2*half);lia).
pose proof(proj1(YbXD en u tab _ 20 24 ks ns ord _ _(Word(n2w 1))rv M T V Empty Head Ix Pos Lay Body))as G.
split;[exact G|split;[reflexivity|split;[exact Ptr|split;[exact Ready|]]]].
intros addr Outside;apply(Ybcs en u tab _ 20 24 ks ns ord _ _(Word(n2w 1))rv M T V Empty Head Ix Pos Lay Body).
unfold Y4d;lia.
Qed.
End QbIJ.
Module QbIK.
Import Qas.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDs Qau Qa8 Qae Qa0 Qdi QaT Qbl QQ QG QJ Qab QU QT QN Qag QpS.
Open Scope N_scope.
Import QjQ QdB QFO.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAq Qawd Qawf QVW QVa Qbi QaEf Qce QawY Qag Qab.
Import Parameters SourceSemantics.
Import QaP QbII Qawi Qfr Qr7 Qg8.
Theorem YfgU {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns hp rv:let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbI u msg in mapped s ->scan s ->owns fence(w2n first-w2n fence) ->Yn s hp ->sourceBase<=w2n hp ->Ya s(strlit "key_len")(n2w 20) ->Ya s(strlit "cap")(n2w 8) ->evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return rv),t) ->rv=ValWord hp/\(exists stop,YyG t hp stop 20 24) /\ scan t/\ forall a,w2n a+8<=w2n hp \/w2n hp+88<=w2n a ->memory t a=memory s a.
Proof.
intros scan M Gr Own H Low K C Run.
pose proof(proj1(proj1 Gr))as(h&os&fs&warm&Ptr&A&Hi&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(Y4J s t hp 20 24 4 rv M H Low Hi A ltac:(vm_compute;reflexivity)K C Run)as(Id&top&New).
pose proof New as(End&Al&Size&_).
pose proof(Ybnd s t hp rv M H Hi Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[exact Id|split;[now exists top|split;[|intros a[Before|After];[exact(Keep a Before)|]]]].
2:{ exact(YfgR s t hp _ _ rv(Yja a(memory s a)) (proj1 M)H Hi K C Run(fun x Eq=>or_intror(eq_ind_r(fun y=>w2n hp+88<=w2n y)After Eq))eq_refl). }
refine(Yen6 s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns hp top 48 ltac:(lia)ltac:(lia)ltac:(lia)M(proj1 Gr)(proj2 Gr)Own H End Al ltac:(lia)_ D B _).
- intros key InK;pose proof((proj1(forallb_forall _ _))YeGH key InK)as E.
apply Bool.andb_true_iff in E as[Closed Checked];exact(Yap key _ Closed(_,s)(proj1 M)Checked _ _ Run).
- intros a Fit _;exact(Keep a Fit).
Qed.
Import list.
Import extra.
Definition YfgV:list(exp 64):=[Const(n2w 20);Const(n2w 8)].
Local Opaque evaluate Yi.
Lemma YfgW {F}(s:state 64 F)p ls rt:code s=Yi ->QJ.entry_call s(strlit "htab_new")YfgV p ls rt ->p=Yh guestFn_htab_new/\Ya(set_locals ls(dec_clock s))(strlit "key_len")(n2w 20) /\ Ya(set_locals ls(dec_clock s))(strlit "cap")(n2w 8).
Proof.
intros C(vs&Args&Look&_).
cbn[YfgV extra.OPT_MMAP eval]in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite C in Look. rewrite Fn in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as P L R. subst p ls rt.
split;[reflexivity|split];unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem YfgX {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns p ls rt rv:let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbI u msg in mapped s ->scan(set_locals ls(dec_clock s)) ->owns fence(w2n first-w2n fence) ->QJ.entry_call s(strlit "htab_new")YfgV p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),t) ->exists hp stop,Yn s hp/\rv=ValWord hp/\YyG t hp stop 20 24/\scan t/\ forall a,w2n a+8<=w2n hp \/w2n hp+88<=w2n a ->memory t a=memory s a.
Proof.
intros scan M Gr Own Enter Run.
destruct(YfgW s p ls rt(proj1 M)Enter)as(-> &K&C).
pose proof(proj1(proj1 Gr))as(hp&os&fs&warm&Ptr&_).
destruct(YeFr _ bs tx msg fence first owns(proj1(proj1 Gr)))as(h&row&d&ac&sc&H&_&_&_& (Base&Width&Wide&Rep) &_).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(YcI _ hp _ _ _ _ Rep Base Wide(Yq row)88(or_introl(conj eq_refl eq_refl)))as(_&_&Fit).
match type of Run with evaluate(_,?en)=_=>destruct(YfgU en t bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns hp rv M Gr Own Ptr ltac:(lia)K C Run)as(Id& (stop&New) &Scan&Keep)end.
exists hp,stop;exact(conj Ptr(conj Id(conj New(conj Scan Keep)))).
Qed.
End QbIK.
Module QbIL.
Import Qas.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDs Qau Qa8 Qae Qa0 Qdi QaT Qbl QQ QG QJ Qab QU QT QN Qag QpS.
Open Scope N_scope.
Import QjQ QdB Qb2 QFO.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAq Qawd Qawf QVW QVa Qce Qag Qab.
Import Parameters SourceSemantics.
Import QaP Qawi Qfr Qr7 Qg8.
Import QbIK QlW Qlh.
Local Opaque evaluate Yi.
Local Example constructor_safe:evm_safe_callee 4(strlit "htab_new")=true.
Proof. vm_compute;reflexivity. Qed.
Definition YfgY {F}(s t:state 64 F):=forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Theorem YfgZ {F} root(start s t:state 64 F)key q raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbI u msg in let binding:=DecCall key One(strlit "htab_new")YfgV q in mapped s ->scan s ->owns fence(w2n first-w2n fence) ->reached root start binding s ->evaluate(binding,s)=(YdN raised ret,t) ->exists hp stop next last,Yn s hp/\Ya next key hp/\YyG next hp stop 20 24/\scan next/\ reached root start q next/\evaluate(q,next)=(YdN raised ret,last) /\Yj t=Yj last/\ YfgY s next/\(forall k,k<>key ->FLOOKUP(locals next)k=FLOOKUP(locals s)k) /\ forall a,w2n a+8<=w2n hp \/w2n hp+88<=w2n a ->memory next a=memory s a.
Proof.
intros scan binding M Seed Own At Run.
destruct(Yd6X raised root start s t key One _ _ q ret(proj1 M) (Yn2 4 _ constructor_safe)At Run)as(vs&p&ls&rt&val&mid&last&Args&Look&Call&E&Next&Tail&Frame).
assert(Tick:clock s<>0).
{ intro Z;unfold binding in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look,Z in Run;destruct raised;discriminate. }
assert(Ent:QJ.entry_call s(strlit "htab_new")YfgV p ls rt)by(exists vs;auto).
set(en:=set_locals ls(dec_clock s))in*.
assert(Same:forall(x y:state 64 F),mapped x ->memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->scan x ->scan y).
{ intros x y Mx Mem G D B;exact(Yzi x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns Mx Mem G D B Own). }
destruct(YfgX s mid bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns p ls rt val M(Same s en M eq_refl eq_refl eq_refl eq_refl Seed)Own Ent E)as(hp&stop&H& -> &New&Gr&Keep).
set(next:=set_var key(ValWord hp)(set_locals(locals s)mid))in*.
exists hp,stop,next,last;split;[exact H|split].
- unfold next,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- split;[exact New|split;[exact(Same mid next(YI _ en _ _ E M)eq_refl eq_refl eq_refl eq_refl Gr)|]].
split;[exact Next|split;[exact Tail|split;[exact Frame|split]]].
+destruct(YfgW s p ls rt(proj1 M)Ent)as(-> &_).
intros k I;pose proof((proj1(forallb_forall _ _))YeGH k I)as Q.
apply Bool.andb_true_iff in Q as[A B];exact(Yap k _ A(_,en)(proj1 M)B _ _ E).
+split;[|exact Keep].
intros k Ne;unfold next;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End QbIL.
Module QOE.
Import Qas.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDs Qau Qa8 Qat Qae Qa0 Qdi QaT Qbl QQ QJ Qab QU Qad QT QN QpS.
Open Scope N_scope.
Import QjQ QdB QFO.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAq Qawd Qawf QVW QVa Qce Qab.
Import Parameters SourceSemantics.
Import QaP Qawi.
Import Qc8 Qu1 Qhr Qgl QoR QaA QlD.
Import list.
Import extra.
Import QbIJ QbIL Qcw Qd4 Q80 Qb8n QhE Qcc QfA QbA.
Local Opaque evaluate Yi.
Definition Ync:word 64:=n2w 88.
Definition Yfga {F}(s:state 64 F)tab:=YQb s Ync tab 20 24.
Lemma Yfgb {F}(s:state 64 F)tab stop:Yn s stop ->aligned 3 stop ->w2n stop<=w2n Yy ->sourceBase<=w2n tab ->YH3 s stop tab 20 24(Ywl YBh tab 24) ->Yfga s tab.
Proof.
intros Hp Al Hi Base(ks&ns&ord&half&pos&next&_&Ready&Range&Count&Min&Ak&An&Ao&End).
apply(Yeic s stop Ync tab 20 24);try assumption.
exists ks,ns,ord,half,pos,next;split;[|exact(conj Ready(conj Range(conj Count(conj Min(conj Ak(conj An(conj Ao End)))))))].
intros b len(-> & ->);pose proof Ready as(((Ranges&KeyStart&KeyEnd&_) &_) &_).
destruct Ranges as(NodeStart&NodeEnd&OrderEnd).
unfold YoM,YU;change(w2n Ync)with 88;change sourceBase with 2701131776 in Base;lia.
Qed.
Theorem Yfgc {F}(s t:state 64 F)tab ptr e:mapped s ->Ya s(strlit "written")tab ->eval s e=Some(ValWord ptr) ->sourceBase<=w2n ptr ->w2n ptr+27<=w2n tab ->Yfga s tab ->evaluate(YfgS e,s)=(None,t) ->Yfga t tab/\ YfgY s t/\ locals t=locals s/\ (exists hp top,Yn s hp/\Yn t top/\w2n hp<=w2n top) /\ forall a,w2n a+8<=w2n tab \/w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros M W Key Lower Upper State Run.
assert(Fit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt tab);lia).
assert(Cover:forall a,YcM ptr 20 a ->YC Ync(w2n tab-w2n Ync)a).
{ intros a(j&J& ->);unfold YC;rewrite(YoB ptr 20 j Fit J);change(w2n Ync)with 88;change sourceBase with 2701131776 in Lower;pose proof(N.div_mod(w2n ptr+j)8 ltac:(discriminate));pose proof(N.mod_lt(w2n ptr+j)8 ltac:(discriminate));lia. }
destruct(Yeid s t(strlit "written")e Ync tab ptr 20 24 3 M Run W Key ltac:(lia) (Ybbn _(or_introl eq_refl))eq_refl ltac:(lia) (N.le_refl 88)ltac:(change(w2n Ync)with 88;change sourceBase with 2701131776 in Lower;lia)Fit Cover State)as(St&Low&Grow&Loc&Dom&Byte&Code&Names).
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&p&ls&rt&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "written");e;Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite W,Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as P L R;subst p ls rt.
match type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(T:Ya en(strlit "t")tab/\Ya en(strlit "key")ptr/\Ya en(strlit "value")(n2w 1)).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct T as(T&K&V).
split;[exact St|split].
- intros k InK;destruct InK as[<-|[<-|[<-|[<-|[]]]]];try(apply Names;unfold Yhh;cbn[List.In];tauto).
apply(YcyJ en u rv(proj1 M)Body);unfold YxH;cbn[List.map List.In];tauto.
- split;[exact Loc|split;[exact Grow|]].
intros a[Below|High].
+destruct(N.le_gt_cases 88(w2n a))as[InRange|Out].
*apply Low;unfold YC;change(w2n Ync)with 88;lia.
*assert(Bad:~memaddrs en a).
{ change(~memaddrs s a);rewrite(proj2 M);intros Inside;pose proof(proj1(YCD a Inside))as FalseRange;change sourceBase with 2701131776 in FalseRange;lia. }
exact(Yf1A en u _ _ a(proj1 M)Bad(YaxN _ _ _ _ Fn)Body).
+destruct State as(hp&ar&H&Al&Lim&Ct&Sep).
destruct Ct as(Min&Ak&An&Ao&End& [(Lay&Head&Empty)|(pos&next&Ready&Range&Count)]).
*apply(Ybcs en u tab(n2w 1)20 24(array_keys ar) (array_nodes ar) (array_order ar) (n2w 0) (Yc5 ar) (Word(n2w 1))rv M T V Empty Head ltac:(change(1<=2*array_half ar);lia)ltac:(change(0<2*array_half ar);lia)Lay Body);unfold Y4d;lia.
*pose proof Ready as(((Ranges&_) &_) &_);destruct Ranges as(Lo&Mid&Hi).
exact(YcPs en u tab hp _ _ _ pos 20 24 _ next(Word(n2w 1))ptr rv Ready(proj1 Range)(proj2 Range)ltac:(lia)ltac:(change(2<=2*array_half ar);lia)H ltac:(lia)Lim M T V K(Ybbn _(or_introl eq_refl))Body a High).
Qed.
End QOE.
Module QHr.
Import Qas.
Import Base Classical.
Import words alignment.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import SourceSemantics Parameters.
Import QlD QOE Qce Qau QbO QdQ Qa8 Qd4 Qae Qad.
Open Scope N_scope.
Definition auth_row tab a:=Build_table_instance tab 20 3 a.
Definition YiY {F}(s:state 64 F)written second:=exists hp a b,Yn s hp/\aligned 3 hp/\w2n hp<=w2n Yy/\ Yd6 s hp(YtM Ync written) [auth_row written a;auth_row second b].
Theorem Yfgd {F}(s:state 64 F)written second stop:sourceBase<=w2n written ->w2n written+88<=w2n second ->YBQ s Ync written 20 24 second ->YyG s second stop 20 24 ->YiY s written second.
Proof.
intros Base Order(hp&a&H&Al&Max&First&Apart&End)New.
pose proof(created_state s Ync second stop 20 24 New ltac:(change(w2n Ync)with 88;change sourceBase with 2701131776 in Base;lia))as(hp2&b&H2&_&_&Second&_).
unfold Yn in H,H2;rewrite H in H2;injection H2 as<-.
set(x:=auth_row written a);set(y:=auth_row second b);exists hp,a,b;split;[exact H|split;[exact Al|split;[exact Max|]]].
change(Yd6 s hp(YtM Ync written)[x;y]).
assert(Wid:Ylj 20)by exact(Ybbn _(or_introl eq_refl)).
assert(Wide:8<=24)by lia.
assert(B2:sourceBase<=w2n second)by lia.
assert(X:YaD s hp x)by exact(conj Base(conj Wid(conj Wide First))).
assert(Y:YaD s hp y)by exact(conj B2(conj Wid(conj Wide Second))).
assert(Ax:Yav(YtM Ync written)x).
{ apply(proj2(YfK _ _));intros d k(-> & ->);exact Apart. }
assert(Lo:w2n Ync<=w2n written)by(change(w2n Ync)with 88;change sourceBase with 2701131776 in Base;lia).
assert(Ay:Yav(YtM Ync written)y).
{ intros d k c len(-> & ->)Seg;left;pose proof(proj1(Ydo s hp y c len Y Seg))as Low;change(w2n second<=w2n c)in Low;lia. }
assert(XY:Yav(YV x)y).
{ intros d k c len Sd Sc;left;pose proof(End d k Sd);pose proof(proj1(Ydo s hp y c len Y Sc))as Low;change(w2n second<=w2n c)in Low;lia. }
split.
- intros z[<-|[<-|[]]];auto.
- intros z v[<-|[<-|[]]][<-|[<-|[]]]Ne;try contradiction;auto using YCO.
Qed.
Theorem Yvt {F}(s t:state 64 F)written second hp top:YiY s written second ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n written<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->w2n written<=w2n second ->YiY t written second.
Proof.
intros(h&a&b&H&A&Cap&Gr)Hp Top Al Sz Dom Byte Mem Order.
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
exists top,a,b;split;[exact Top|split;[exact Al|split;[lia|]]].
apply(Yyc s t hp top _ _ Gr(proj1 Sz)Dom Byte).
intros row d k cell Row Seg(Lo&Hi);pose proof(proj1(proj1 Gr row Row))as Ready.
destruct(Ydo s hp row d k Ready Seg)as(Low&End).
apply Mem;[|lia];destruct Row as[<-|[<-|[]]];cbn[auth_row Yq]in Low;lia.
Qed.
Lemma Yvh {F}(s:state 64 F)written second hp:YiY s written second ->Yn s hp ->w2n written+88<=w2n hp.
Proof.
intros(h&a&b&H&A&Cap&Gr)Hp;unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
exact(proj2(Ydo s hp(auth_row written a)written 88(proj1(proj1 Gr _(or_introl eq_refl)))(or_introl(conj eq_refl eq_refl)))).
Qed.
End QHr.
Module QbIM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qa8 QlD Qad Qae QJ Qi7 Q6N Qav QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qab QN QJ.
Import lemmas.
Import QaT.
Import QbI Qcj QkC QaJ Qch Qaq Qni Qfe Qfj QaS Qav SiteTracker QJ.
Definition YwJ:=Yh guestFn_ws_get_account_optional.
Example witness_frontier_checks:check_marks[]YwJ=true/\ Yg5 YwJ=true/\ excludes_site YmI YmR YwJ=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yfge {F}(s t:state 64 F)hp out:code s=Yi ->base_addr s=n2w sourceBase ->Yn s hp ->sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n Yy ->evaluate(YwJ,s)=(out,t) ->Yb2b out ->exists top,Yn t top/\ aligned 3 top/\ w2n hp<=w2n top<=w2n Yy.
Proof.
intros C Base H Low A Cap Run Resume.
destruct witness_frontier_checks as(Marks&Pure&No).
assert(Init:YgH s).
{ exists hp;split;[exact H|split;[exact Low|split;[exact Cap|exact A]]]. }
assert(Rel:YV5 YwJ s 0).
{ apply(Yb2o YwJ s C Marks);intros lower Old key sh tail st Visit Bound.
exact(YbLX YwJ s lower C Base Old Init Pure _ st Visit eq_refl Bound). }
destruct(Yw8 YwJ s 0 C Base Rel(YwJ,s) (reached_root _ _)Pure _ t Run Resume(N.le_0_l _)Init)as(top&Top&_&_&Al).
assert(Floor:YaK(w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(YNX _ _ _ _ _ C Marks Pure No Floor Run Resume)as(h&Ptr&Size).
rewrite Top in Ptr;injection Ptr as<-;exists top;auto.
Qed.
End QbIM.
Module QbIN.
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
Import list.
Import QaC QOl Qas QDY Qjm Qb0 QZ QT QEr Qa2 QxH Qec FirstDirectRows QCF QKo QQE Qw6 QDD QJl QE9 Qaa Qao Qow QnJ QgY QIR QQ Qa9 Qg7 Qax QaB Qkm Qaq Qbu QjN Qb9W Qbi QaK QN Qat QB7 Qau QrE SiteTracker Qay Qby QH0 QaT Qfk QcN QaA Qad QCO.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
  Import Q0s Qjo.
Section Sload.
Context {F:Type}(h:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first ev kb:word 64).
Definition sinv(x:state 64 F):=mapped x/\Yam x bs pl rows n bo arr tx log builder msg fence first/\ (FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals x)sk_key=Some(ValWord(YD bs))) /\Ybh x ev msg.
Hypotheses(M:mapped h)(Rh:Yam h bs pl rows n bo arr tx log builder msg fence first) (Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev))(Fr:YH ev)(Links:Ybh h ev msg) (Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))(K88:88<=w2n kb)(KB:w2n kb+128<=w2n bs) (Sk:FLOOKUP(globals h)sk_key=Some(ValWord(YD bs)))(Order:Yal bs tx).
Definition link_cell(a:word 64):=a=(ev+n2w 168)%w \/a=(ev+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w.
Lemma links_keep(x y:state 64 F):Ybh x ev msg ->(forall a,link_cell a ->memory y a=memory x a) ->Ybh y ev msg.
Proof.
intros(L1&L2)K;unfold Ybh,Y8 in*.
rewrite(K(ev+n2w 168)%w ltac:(left;reflexivity)),(K(ev+n2w 176)%w ltac:(right;left;reflexivity)), (K(msg+n2w 152)%w ltac:(right;right;left;reflexivity)),(K(msg+n2w 160)%w ltac:(right;right;right;reflexivity));split;assumption.
Qed.
  Lemma link_bounds a:link_cell a ->w2n tx<=w2n a/\(w2n a=w2n ev+168 \/w2n a=w2n ev+176 \/w2n a+8<=w2n ev).
Proof.
pose proof Rh as(hp&_&_&_&Py&_&Hy&BsTx&TxF&FM&MF&FH&_).
pose proof(YtQ ev Fr)as(EvHi&EvLo);change scratchEnd with 2965299200 in EvHi;change scratchStart with 2952790016 in EvLo.
rewrite YGb in Hy.
intros[->|[->|[->| ->]]];rewrite Yo by(first[change(dimword 64)with 18446744073709551616;lia|pose proof(w2n_lt first);lia]);lia.
Qed.
Lemma rfq_of(x:state 64 F):Yam x bs pl rows n bo arr tx log builder msg fence first ->rfq x bs pl rows n bo arr tx log builder msg fence first(YCM ev kb).
Proof. intros Rx;exact(YRU x _ _ _ _ _ _ _ _ _ _ _ _ ev kb(YRT x _ _ _ _ _ _ _ _ _ _ _ _ _ Rx(YRS x _ _ _ _ _ _ _ _ _ _ _ _ _ K88 KB))). Qed.
  Lemma sinv_step(x t:state 64 F)(W:word 64->Prop):sinv x ->code t=Yi ->globals t=globals x ->memaddrs t=memaddrs x ->be t=be x -> (forall a,~W a ->memory t a=memory x a) ->(forall a,YCM ev kb a ->~W a) ->(forall a,link_cell a ->~W a) ->sinv t.
Proof.
intros(Mx&Rx&Gx&Lx)C G D B Keep Sl Ll.
split;[split;[exact C|rewrite D;exact(proj2 Mx)]|].
split;[exact(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _(YeVc x t _ _ _ _ _ _ _ _ _ _ _ _ _(rfq_of x Rx)G D B(fun a Sa=>Keep a(Sl a Sa))))|].
split;[rewrite G;exact Gx|exact(links_keep x t Lx(fun a La=>Keep a(Ll a La)))].
Qed.
Lemma ev_off a k:k<=184 ->(YCM ev kb a \/link_cell a) ->k<>168 ->k<>176 ->a<>(ev+n2w k)%w.
Proof.
intros K[S|Lc]N1 N2 Q;subst a.
- destruct S as(S&_);pose proof(YtQ ev Fr)as(EvHi&EvLo);change scratchStart with 2952790016 in S,EvLo;change scratchEnd with 2965299200 in EvHi.
rewrite Yo in S by(change(dimword 64)with 18446744073709551616;lia);lia.
- pose proof(YtQ ev Fr)as(EvHi&EvLo);change scratchEnd with 2965299200 in EvHi.
destruct(link_bounds _ Lc)as(_&B);rewrite Yo in B by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
  Definition cold(x:state 64 F):=exists fl a b,Yfs x fl ev a b/\w2n fl<=w2n Yy/\ Yav(fun c l=>c=kb/\l=32)a/\Yav(fun c l=>c=kb/\l=32)b.
Lemma ev_high k:k<=184 ->w2n Yy<=w2n(ev+n2w k)%w.
Proof.
intros K;pose proof(YtQ ev Fr)as(EvHi&EvLo);change scratchStart with 2952790016 in EvLo;change scratchEnd with 2965299200 in EvHi.
rewrite YGb,Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma cold_step(x t:state 64 F)(W:word 64->Prop):cold x ->memaddrs t=memaddrs x ->be t=be x ->(forall a,~W a ->memory t a=memory x a) -> (forall a,link_cell a ->~W a) ->(forall a,W a ->w2n Yy<=w2n a \/~(w2n a+8<=w2n kb \/w2n kb+32<=w2n a)) ->cold t.
Proof.
intros(fl&a&b& (Pa&Pb&Wa&Wb&Ra&Rb&Ap&Ca&Cb) &Fl&Ka&Kb2)D B Keep Lw Ww.
assert(L168:Y8(memory t)ev 168=Y8(memory x)ev 168)by(unfold Y8;f_equal;apply Keep;apply Lw;left;reflexivity).
assert(L176:Y8(memory t)ev 176=Y8(memory x)ev 176)by(unfold Y8;f_equal;apply Keep;apply Lw;right;left;reflexivity).
assert(Tr:forall r,YaS x fl r ->Yav(fun c l=>c=kb/\l=32)r ->YaS t fl r).
{ intros r Row Sep;pose proof Row as((Base&Width&Wide&Contents) &_).
apply(YeU x t fl r Row D B);intros base len cell Seg Cn;apply Keep;intros Wc.
pose proof(Sep kb 32 base len(conj eq_refl eq_refl)Seg)as Sa.
pose proof(YcI x fl _ _ _ _ Contents Base Wide base len Seg)as(_&_&End).
unfold YC,YU in*;destruct(Ww cell Wc)as[H|H];lia. }
exists fl,a,b;split;[split;[rewrite L168;exact Pa|split;[rewrite L176;exact Pb|split;[exact Wa|split;[exact Wb|split;[exact(Tr a Ra Ka)|split;[exact(Tr b Rb Kb2)|exact(conj Ap(conj Ca Cb))]]]]]]|].
split;[exact Fl|split;[exact Ka|exact Kb2]].
Qed.
  Local Definition saved(x:state 64 F)ws item:=YbS x ws item kb bs pl rows n bo arr tx log builder msg fence first.
Local Definition reads(x:state 64 F)ws item:=YfYp ws item x bs pl rows n bo arr tx log builder msg fence first.
Local Definition forwards(x y:state 64 F):=forall ws item,saved x ws item ->reads y ws item.
Theorem wsk_sinv(x z:state 64 F):sinv x ->cold x ->evaluate(panLang.Call(Some(None,None))(strlit "warm_storage_key")[Var Local(strlit "target");Var Local(strlit "key")],x)=(None,z) ->sinv z/\forwards x z.
Proof.
intros(Mx&Rx&Gx&Lx)(fl&a&b&Car&_&_&_)E.
pose proof(proj1 Mx)as C.
pose proof Car as(_&Pb0&_&Wb0&_).
destruct(YbM _ _ x z None E Logic.I)as(vs&p&ls&rt&v&u&_&Lk&Run&_& ->).
unfold lookup_code in Lk;rewrite C,Yw2 in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
set(c:=set_locals(FEMPTY|++list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs))(dec_clock x))in*.
cbn[Yh guestFn_warm_storage_key body]in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs1&b1&ls1&rt1&v1&z1&u1&_&L1&Run1&Tail& ->).
assert(Cc:code c=Yi)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=Yi)by exact C;rewrite Cst,YCh in L1 end;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY|++list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YD bs)))by exact(proj2 Gx).
assert(Fit:w2n(YD bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YFK c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(YjT c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
assert(C1:code z1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(Yhb x c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHD c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(YdBf c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(Yi2 x c1 fl ev a b eq_refl Car)Lx Fr Order D1 B1 U1)as(Car1&Lz1).
set(x1:=set_var(strlit "k")(ValWord(YD bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m&Em&Er).
destruct(YbM _ _ x1 m None Em Logic.I)as(vs2&p2&ls2&rt2&v2&u2&A2&Lk2&Run2&_& ->).
assert(Cx1:code x1=Yi)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact(proj1 Gx)).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(YD bs)))by(unfold x1;lk;reflexivity).
destruct(YeWw x1 ev(YD bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab& -> &Slot&T&K&V).
set(e:=set_locals ls2(dec_clock x1))in*.
pose proof Car1 as(_&Pb1&_).
assert(Tb:Yq b=tab)by(rewrite Pb1;unfold Y8;change(memory z1)with(memory x1);unfold Yl in Slot;rewrite Slot;reflexivity).
assert(Field:Yl e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(Yq b)).
{ unfold Yl in*;cbn[owner_record record_offset];rewrite Tb;exact(Y9e x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:Yam e bs pl rows n bo arr tx log builder msg fence first)by exact(Yhb z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp&old&fresh&warm&Layout).
pose proof Layout as(Hp&Al&Lim&_&_&_&_&_&_&_&_&_&Wm&Gr&_&Bounds).
destruct(YV8 e hp fl ev msg old fresh warm a b _ Wm Gr(Yi2 z1 e fl ev a b eq_refl Car1)Lz1)as(Warm&_&Tb2).
assert(Member:List.In b((old++fresh)++warm))by(rewrite Warm;apply in_or_app;right;cbn;auto).
pose proof(Yf3U e bs pl rows n bo arr tx log builder msg fence first hp old fresh warm b Layout Member ltac:(rewrite Wb0;lia))as Key.
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 Mx)]).
rewrite<-Tb in T.
pose proof(YeX6 e u2 bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 160 52 56 4)b hp(YD bs)(n2w 1)v2 Re warm160 Field Tb2 Hp Al Lim Key Me T K V Run2)as Ru2.
assert(Keep:forall c len,YS bs pl rows n bo arr tx log builder fence first c len ->forall w,YC c len w ->memory u2 w=memory e w).
{ intros base0 len Own w Cell.
apply(YIf e u2 hp b _ _ v2 w(proj1 Tb2)Hp Lim Me T K V Run2).
destruct(Bounds _ _ Own)as(Lo&Size&End).
exists base0,len;split;[exact Lo|split;[exact Size|split;[exact End|split;[|exact Cell]]]].
exact(proj1(YfK _ b)(proj2(proj1 Gr b Member))_ _ Own). }
pose proof(YeWs e u2 hp b _ _ v2 Tb2 Hp Lim Me T K V Run2)as High.
destruct(YpY e u2 hp v2 Me Hp Al Lim Run2)as(Keys&_).
pose proof(YbN sk_key _(YbK sk_key 8)_ sk_setter_check e u2 _(proj1 Me)Run2)as Gsk.
destruct(evaluate_invariants _ _ _ _ Run2)as(D2&_&B2&_).
assert(C2:code u2=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run2)Cx1).
destruct(YeWv _ _ _ _ Er)as(Mu&Gu&Du&Bu&Cu).
cbn[set_locals memory globals memaddrs be code]in Mu,Gu,Du,Bu,Cu.
pose proof Re as(hq&oq&fq&wq&Hq&_&LimH&_&_&FM&MF&FH&_).
pose proof(YtQ ev Fr)as(EvHi&EvLo).
unfold YcU;cbn[set_locals].
match goal with|- sinv ?zz/\_=>assert(Mz:memory zz=memory u1)by reflexivity;assert(Gz:globals zz=globals u1)by reflexivity;assert(Dz:memaddrs zz=memaddrs u1)by reflexivity;assert(Bz:be zz=be u1)by reflexivity;assert(Cz:code zz=code u1)by reflexivity;set(zv:=zz)in*end.
split.
2:{ intros ws item Input.
pose proof(YfZ2 x e ws item kb bs pl rows n bo arr tx log builder msg fence first Input K88 KB Order G1 D1 B1(fun addr _ _=>U1 addr))as Start.
destruct Start as(Cache&Away&_&ht&os&fs&ws' &Lay&Apart).
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&Rows&Group&_).
destruct(YV8 e ht fl ev msg os fs ws' a b _ Rows Group(Yi2 z1 e fl ev a b eq_refl Car1)Lz1)as(Ews&_).
assert(Bin:List.In b ws')by(rewrite Ews;cbn;auto).
pose proof(YfZ0 e u2 ws item bs pl rows n bo arr tx log builder msg fence first ht os fs ws' b _ _ v2 Lay Cache(fun r I=>Apart r(in_or_app _ _ _(or_introl I)))Bin(Apart b(in_or_app _ _ _(or_intror Bin)))Me T K V Run2 Ru2)as Post.
exact(YfYy u2 zv ws item bs pl rows n bo arr tx log builder msg fence first Post Away Order(eq_trans Gz Gu)(eq_trans Dz Du)(eq_trans Bz Bu)(fun addr _=>f_equal(fun mem=>mem addr)(eq_trans Mz Mu))). }
split;[split;[rewrite Cz,Cu;exact C2|rewrite Dz,Du,D2;change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 Mx)]|].
split;[exact(Yhb u2 zv _ _ _ _ _ _ _ _ _ _ _ _ Ru2(eq_trans Mz Mu)(eq_trans Gz Gu)(eq_trans Dz Du)(eq_trans Bz Bu))|].
split.
- rewrite Gz,Gu;split.
+rewrite(Keys(strlit "ev")ltac:(cbn;tauto));exact Ev1.
+rewrite Gsk;change(FLOOKUP(globals z1)sk_key=Some(ValWord(YD bs)));rewrite G1;exact(proj2 Gx).
- apply(links_keep e zv Lz1);intros a0 La;rewrite Mz,Mu.
destruct La as[-> |[-> |[-> | ->]]].
+apply High;exact(ev_high 168 ltac:(lia)).
+apply High;exact(ev_high 176 ltac:(lia)).
+apply(Keep fence(w2n first-w2n fence)ltac:(right;split;reflexivity));unfold YC;rewrite YGb in LimH;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
+apply(Keep fence(w2n first-w2n fence)ltac:(right;split;reflexivity));unfold YC;rewrite YGb in LimH;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Hypothesis Cold:cold h.
Ltac snc E0 Hc Hg:=rewrite E0 in Hc;cbn[YN]in Hc;first[(destruct Hc as[Q _];destruct Hg as[Hg|Hg];rewrite Hg in Q;vm_compute in Q;discriminate Q)|destruct Hc].
  Theorem Yfgf(y:state 64 F)(q:prog 64)g args:lreach(Yh guestFn_op_sload)h q y ->YN q g args ->g=strlit "warm_storage_key" \/g=strlit "get_storage" ->sinv y/\(g=strlit "get_storage" ->forwards h y) /\(g=strlit "warm_storage_key" ->cold y).
Proof.
intros L Hc Hg.
pose proof(proj1 M)as C.
assert(S0:sinv h)by(split;[exact M|split;[exact Rh|split;[exact(conj Ev Sk)|exact Links]]]).
pose proof Rh as(hp0&_&_&_&Py&_&Hy&BsTx&TxF&FM&MF&FH&_).
assert(Kfit:w2n kb+32<=dimword 64)by(pose proof(w2n_lt tx);lia).
cbn[Yh guestFn_op_sload body]in L.
apply Ygc in L;destruct L as[[E0 _]|(b1&ls1&rt1&v1&z1&En1&Run1&_&_&L)];[snc E0 Hc Hg|].
destruct(YeVf h b1 ls1 rt1 v1 z1 ev C Ev En1 Run1)as(G1&D1&B1&C1&M1).
set(x1:=set_var(strlit "kv")v1(set_locals(locals h)z1))in L.
assert(S1:sinv x1).
{ refine(sinv_step h x1(fun a=>a=(ev+n2w 16)%w)S0(eq_trans C1 C)G1 D1 B1 _ _ _).
- intros a Na;exact(M1 a Na).
- intros a Sa Q;exact(ev_off a 16 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q).
- intros a La Q;exact(ev_off a 16 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q). }
assert(Q1:cold x1).
{ refine(cold_step h x1(fun a=>a=(ev+n2w 16)%w)Cold D1 B1(fun a Na=>M1 a Na)_ _).
- intros a La Q;exact(ev_off a 16 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q).
- intros a ->;left;exact(ev_high 16 ltac:(lia)). }
apply YmH in L;destruct L as[[E0 _]|(v2&Ev2&_&L)];[snc E0 Hc Hg|].
cbn[eval]in Ev2;change(FLOOKUP(globals z1)(strlit "evm_key_buf")=Some v2)in Ev2;rewrite G1,Kb in Ev2;injection Ev2 as<-.
set(x2:=set_var(strlit "key")(ValWord kb)x1)in L.
assert(Q2:cold x2)by(destruct Q1 as(fl&a&b&Car&Rest);exists fl,a,b;exact(conj(Yi2 x1 x2 fl ev a b eq_refl Car)Rest)).
assert(S2:sinv x2)by(destruct S1 as(Ma&Ra&Ga&La);split;[exact Ma|split;[exact(Yhb x1 x2 _ _ _ _ _ _ _ _ _ _ _ _ Ra eq_refl eq_refl eq_refl eq_refl)|split;[exact Ga|exact La]]]).
apply YeE in L;destruct L as[[E0 _]|[L|(x3&E3&L)]];[snc E0 Hc Hg|destruct(call_leaf _ _ _ _ _ L)as(E0&_);snc E0 Hc Hg|].
destruct(YeVh x2 x3 _ _ kb ltac:(exact(proj1(proj1 S2)))ltac:(unfold x2;lk;reflexivity)Kfit E3)as(G3&D3&B3&C3&L3&M3).
assert(S3:sinv x3).
{ refine(sinv_step x2 x3(fun a=>~(w2n a+8<=w2n kb \/w2n kb+32<=w2n a))S2 ltac:(rewrite C3;exact(proj1(proj1 S2)))G3 D3 B3 _ _ _).
- intros a Na;apply M3;destruct(classic(w2n a+8<=w2n kb \/w2n kb+32<=w2n a))as[O|O];[exact O|contradiction].
- intros a(_&Sa)Q;exact(Q Sa).
- intros a La Q;apply Q;right;destruct(link_bounds _ La)as(T&_);lia. }
assert(Q3:cold x3).
{ refine(cold_step x2 x3(fun a=>~(w2n a+8<=w2n kb \/w2n kb+32<=w2n a))Q2 D3 B3 _ _ _).
- intros a Na;apply M3;destruct(classic(w2n a+8<=w2n kb \/w2n kb+32<=w2n a))as[O|O];[exact O|contradiction].
- intros a La Q;apply Q;right;destruct(link_bounds _ La)as(T&_);lia.
- intros a Wa;right;exact Wa. }
apply YmH in L;destruct L as[[E0 _]|(v4&_&_&L)];[snc E0 Hc Hg|].
set(x4:=set_var(strlit "target")v4 x3)in L.
assert(Q4:cold x4)by(destruct Q3 as(fl&a&b&Car&Rest);exists fl,a,b;exact(conj(Yi2 x3 x4 fl ev a b eq_refl Car)Rest)).
assert(S4:sinv x4)by(destruct S3 as(Ma&Ra&Ga&La);split;[exact Ma|split;[exact(Yhb x3 x4 _ _ _ _ _ _ _ _ _ _ _ _ Ra eq_refl eq_refl eq_refl eq_refl)|split;[exact Ga|exact La]]]).
apply Ygc in L;destruct L as[[E0 _]|(b5&ls5&rt5&v5&z5&En5&Run5&_&_&L)];[snc E0 Hc Hg|].
assert(C4:code x4=Yi)by exact(proj1(proj1 S4)).
pose proof(QgY.lookup_body x4 _ _ _ _ _ _ _ _ C4 En5 YJ2)as ->.
assert(Sk4:FLOOKUP(globals(set_locals ls5(dec_clock x4)))sk_key=Some(ValWord(YD bs))).
{ change(FLOOKUP(globals x4)sk_key=Some(ValWord(YD bs)));destruct S4 as(_&_&Ga&_);exact(proj2 Ga). }
destruct(YLP(set_locals ls5(dec_clock x4))z5 v5(YD bs)C4 Sk4 ltac:(destruct Order;pose proof(w2n_lt tx);lia)Run5)as(G5&D5&B5&C5&M5&R5f).
set(x5:=set_var(strlit "warm")v5(set_locals(locals x4)z5))in L.
assert(P5:forall ws item,saved h ws item ->saved x5 ws item).
{ intros ws item Start.
pose proof(YfZ2 h x2 ws item kb bs pl rows n bo arr tx log builder msg fence first Start K88 KB Order G1 D1 B1 ltac:(intros a Low _ _;apply M1;intros ->;pose proof(ev_high 16 ltac:(lia));lia))as P2.
pose proof(YfZ2 x2 x4 ws item kb bs pl rows n bo arr tx log builder msg fence first P2 K88 KB Order G3 D3 B3(fun a _ Outside _=>M3 a Outside))as P4.
exact(YfZ2 x4 x5 ws item kb bs pl rows n bo arr tx log builder msg fence first P4 K88 KB Order G5 D5 B5(fun a _ _=>M5 a)). }
assert(S5:sinv x5).
{ destruct S4 as(Ma&Ra&Ga&La).
split;[split;[exact C5|change(memaddrs z5=ordinaryDomain);rewrite D5;exact(proj2 Ma)]|].
split;[exact(Yhb z5 x5 _ _ _ _ _ _ _ _ _ _ _ _(R5f bs pl rows n bo arr tx log builder msg fence first eq_refl Order(Yhb x4(set_locals ls5(dec_clock x4))_ _ _ _ _ _ _ _ _ _ _ _ Ra eq_refl eq_refl eq_refl eq_refl))eq_refl eq_refl eq_refl eq_refl)|].
split;[change(FLOOKUP(globals z5)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals z5)sk_key=Some(ValWord(YD bs)));rewrite G5;exact Ga|].
apply(links_keep x4 x5 La);intros a Lc;change(memory z5 a=memory x4 a);apply M5;right.
destruct(link_bounds _ Lc)as(T&_);destruct Order;lia. }
assert(Q5:cold x5).
{ destruct S4 as(Ma&Ra&Ga&La);destruct Q4 as(fl&a&b&Car&Fl&Ka&Kb2).
destruct(YdBf(set_locals ls5(dec_clock x4))z5 bs pl rows n bo arr tx log builder msg fence first ev fl a b(Yhb x4(set_locals ls5(dec_clock x4))_ _ _ _ _ _ _ _ _ _ _ _ Ra eq_refl eq_refl eq_refl eq_refl) (Yi2 x4(set_locals ls5(dec_clock x4))fl ev a b eq_refl Car)La Fr Order D5 B5 M5)as(Car5&_).
exists fl,a,b;split;[exact(Yi2 z5 x5 fl ev a b eq_refl Car5)|].
split;[exact Fl|split;[exact Ka|exact Kb2]]. }
apply YeE in L;destruct L as[[E0 _]|[L|(x6&E6&L)]];[snc E0 Hc Hg| |].
{ apply YE4 in L;destruct L as[[E0 _]|(w&_&L)];[snc E0 Hc Hg|];destruct(negb _).
- destruct(call_leaf _ _ _ _ _ L)as(E0&_);snc E0 Hc Hg.
- apply YeE in L;destruct L as[[E0 _]|[L|(x7&E7&L)]];[snc E0 Hc Hg|destruct(call_leaf _ _ _ _ _ L)as(E0&_);snc E0 Hc Hg|].
destruct(YeVd x5 x7 _ ev ltac:(exact(proj1(proj1 S5)))ltac:(destruct S5 as(_&_&Ga&_);exact(proj1 Ga))E7)as(G7&D7&B7&C7&_&M7).
destruct(call_leaf _ _ _ _ _ L)as(Leaf& ->).
split.
2:{ split;[rewrite Leaf in Hc;destruct Hc as[<- _];discriminate|].
intros _.
refine(cold_step x5 x7(fun a=>a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w)Q5 D7 B7 _ _ _).
- intros a Na;apply M7;intro Q;apply Na;auto.
- intros a La[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)].
- intros a[-> | ->];left;[exact(ev_high 64 ltac:(lia))|exact(ev_high 184 ltac:(lia))]. }
refine(sinv_step x5 x7(fun a=>a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w)S5 ltac:(rewrite C7;exact(proj1(proj1 S5)))G7 D7 B7 _ _ _).
+intros a Na;apply M7;intro Q;apply Na;auto.
+intros a Sa[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)].
+intros a La[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)]. }
assert(S6:sinv x6/\forwards h x6).
{ destruct(if_none _ _ _ _ _ E6)as[E|E].
- destruct(YeVd x5 x6 _ ev ltac:(exact(proj1(proj1 S5)))ltac:(destruct S5 as(_&_&Ga&_);exact(proj1 Ga))E)as(G6&D6&B6&C6&_&M6).
split.
2:{ intros ws item Start.
apply(YfZ1 x6 ws item kb bs pl rows n bo arr tx log builder msg fence first).
refine(YfZ2 x5 x6 ws item kb bs pl rows n bo arr tx log builder msg fence first(P5 ws item Start)K88 KB Order G6 D6 B6 _).
intros a Low _ _;apply M6;pose proof(ev_high 64 ltac:(lia));pose proof(ev_high 184 ltac:(lia));intros ->;lia. }
refine(sinv_step x5 x6(fun a=>a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w)S5 ltac:(rewrite C6;exact(proj1(proj1 S5)))G6 D6 B6 _ _ _).
+intros a Na;apply M6;intro Q;apply Na;auto.
+intros a Sa[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)].
+intros a La[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)].
- destruct(seq_none _ _ _ _ E)as(m&Em&Ew).
destruct(YeVd x5 m _ ev ltac:(exact(proj1(proj1 S5)))ltac:(destruct S5 as(_&_&Ga&_);exact(proj1 Ga))Em)as(Gm&Dm&Bm&Cm&_&Mm).
assert(Qm:cold m).
{ refine(cold_step x5 m(fun a=>a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w)Q5 Dm Bm _ _ _).
- intros a Na;apply Mm;intro Q;apply Na;auto.
- intros a La[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)].
- intros a[-> | ->];left;[exact(ev_high 64 ltac:(lia))|exact(ev_high 184 ltac:(lia))]. }
assert(Sm:sinv m).
{
refine(sinv_step x5 m(fun a=>a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w)S5 ltac:(rewrite Cm;exact(proj1(proj1 S5)))Gm Dm Bm _ _ _).
+intros a Na;apply Mm;intro Q;apply Na;auto.
+intros a Sa[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)].
+intros a La[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)]. }
destruct(wsk_sinv m x6 Sm Qm Ew)as(S&Forward).
split;[exact S|].
intros ws item Start;apply(Forward ws item).
refine(YfZ2 x5 m ws item kb bs pl rows n bo arr tx log builder msg fence first(P5 ws item Start)K88 KB Order Gm Dm Bm _).
intros a Low _ _;apply Mm;pose proof(ev_high 64 ltac:(lia));pose proof(ev_high 184 ltac:(lia));intros ->;lia. }
apply Ygc in L;destruct L as[[E0 ->]|(b8&ls8&rt8&v8&z8&_&_&_&_&L)];[split;[exact(proj1 S6)|split;[intros _;exact(proj2 S6)|rewrite E0 in Hc;destruct Hc as[<- _];discriminate]]|].
exfalso;destruct Hg as[->| ->];refine(YkV _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity.
Qed.
Theorem Yfgg(y:state 64 F)(q:prog 64)g args:lreach(Yh guestFn_op_sload)h q y ->YN q g args ->g=strlit "warm_storage_key" \/g=strlit "get_storage" ->sinv y/\(g=strlit "get_storage" ->forwards h y).
Proof.
intros L H G;destruct(Yfgf y q g args L H G)as(S&C&_);exact(conj S C).
Qed.
Theorem sload_calls(y:state 64 F)(q:prog 64)g args:lreach(Yh guestFn_op_sload)h q y ->YN q g args ->g=strlit "warm_storage_key" \/g=strlit "get_storage" ->sinv y.
Proof. intros L H G;exact(proj1(Yfgg y q g args L H G)). Qed.
End Sload.
End QbIN.
Module QbIO.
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
Import QN Qao Qos.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QDY QaC Qau.
Import QT Qw6 QDD FirstDirectRows QdH Qay Qa9 Qby Qat QbG QQ SiteTracker Qaq.
Import ListNotations.
Import QbIN.
Lemma YVF {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b:Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->88<=w2n kb ->w2n kb+128<=w2n bs ->QbIN.cold ev kb s.
Proof.
intros((hp&old&fresh&warm&Ptr&_&Limit&_&_&_&_&_&_&_&_&_&W&Group&_) & (bound&R) &L)Lo Hi.
destruct(YV8 s hp bound ev msg old fresh warm a b _ W Group R L)as(-> &Ta&Tb).
assert(Clear:forall r,List.In r[a;b] ->Yav(fun c l=>c=kb/\l=32)r).
{ intros r In base len c width[-> ->]Seg.
assert(Own:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88)).
{ left;left;unfold YbC;right;right;right;right;right;split;reflexivity. }
pose proof(proj2(proj1 Group r(in_or_app _ _ _(or_intror In)))_ _ _ _ Own Seg)as Apart.
unfold YU in*;change(w2n(n2w 88:word 64))with 88 in Apart;lia. }
exists hp,a,b;split.
- destruct R as(Pa&Pb&Wa&Wb&_&_&Rest);exact(conj Pa(conj Pb(conj Wa(conj Wb(conj Ta(conj Tb Rest)))))).
- split;[exact Limit|split;[exact(Clear a(or_introl eq_refl))|exact(Clear b(or_intror(or_introl eq_refl)))]].
Qed.
Theorem Yfgh {F}(h y:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b q g args:mapped h ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->FLOOKUP(globals h)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->lreach(Yh guestFn_op_sload)h q y ->YN q g args ->g=strlit "warm_storage_key" \/g=strlit "get_storage" ->sinv bs pl rows n bo arr tx log builder msg fence first ev y.
Proof.
intros M R Ev Fr Kb Lo Hi Sk Order.
pose proof(YVF h bs pl rows n bo arr tx log builder msg fence first ev kb a b R Lo Hi)as Ready.
exact(sload_calls h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 R)Ev Fr(proj2(proj2 R))Kb Lo Hi Sk Order Ready y q g args).
Qed.
End QbIO.
Module QbIP.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qv8 SiteTracker Qaq QdK QfP QaU Qko QJ QT QaT QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import Qw6.
Import ListNotations.
Import list.
Import QEK Qe0 QhN Qa2 Qaa Qao QLz QtO QzC QrD QDD Qq1 Qo7 QU Qbb QZ.
Local Example transient_globals:forallb(fun k=>call_global_check k(enabled(YGC k))(Yh guestFn_set_transient_storage))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yfgi {F}(x z:state 64 F)args b ls rt r:code x=Yi ->QJ.entry_call x(strlit "set_transient_storage")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(r,z) ->forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k.
Proof.
intros C En Run k In.
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En YeVj)as ->.
exact(YbN k _(@YnJ F k)_(proj1(forallb_forall _ _)transient_globals k In) (set_locals ls(dec_clock x))z r C Run).
Qed.
Lemma Yfgj {F}(e x z:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->Yik e x ev rec -> (forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) -> (forall a,scratchStart<=w2n a ->memory z a=memory x a) ->Yik e z ev rec.
Proof.
intros Fr Gap Meter Keys Words.
pose proof(proj1(proj1 Meter))as Live.
pose proof(YcS x ev rec Live)as Low.
apply(YqF e x z ev rec Meter).
- exact(YKQ x z ev rec Fr Gap Keys(fun a H=>Words a(N.le_trans _ _ _ Low H))Live).
- intros i I;unfold Yl;apply Words.
destruct Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
destruct I as[->|[->| ->]];rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Yxk {F} fn(e x z:state 64 F)q args p ls rt r kb:List.In fn YGM ->code e=Yi ->FLOOKUP(globals e)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->lreach(Yh fn)e q x ->YN q(strlit "u256_to_be32")args ->QJ.entry_call x(strlit "u256_to_be32")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->globals z=globals x/\YdV x z(w2n kb)32.
Proof.
intros In C Kb Fit R Here En Run Flow.
assert(Cu:code x=Yi)by exact(Ydb _ _ _ _ C R).
assert(Du:FLOOKUP Yi(strlit "u256_to_be32")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(Yh guestFn_u256_to_be32,One)))by(vm_compute;reflexivity).
pose proof En as(vs&A&L&_);unfold lookup_code in L;rewrite Cu,Du in L.
destruct(_&&_)%bool eqn:Acc in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Acc as(_&Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst;inversion Tail2;subst.
destruct v2 as[[o]|fs|nm fs];cbn in Sh2;try discriminate Sh2.
pose proof(YdNj fn e x q args kb In C Kb R Here v1 o A)as ->.
assert(Ce:code(set_locals(FEMPTY|++ZIP(MAP fst[(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],[v1;ValWord kb]))(dec_clock x))=Yi)by exact Cu.
assert(Quiet:YeZ(strlit "u256_to_be32")=true)by(vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _ Cu Quiet En Run Flow)as(rv& ->).
- lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Out:Ya entry YQS kb)by(unfold entry,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdNg entry z kb rv Ce Out ltac:(change(dimword 64)with 18446744073709551616;unfold scratchStart in Fit;lia)Run)as(Gl&W).
exact(conj Gl W).
Qed.
End QbIP.
Module QbIQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qv8 SiteTracker Qay Qby Qa9 Qko QJ QT QQ QaK QaT QN QaE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import Qw6.
Import ListNotations.
Import QbFK Qec Qad QnJ QgY Qbc Qae Qbw Qax QaD Qxv Qey QCO.
Import lemmas.
Lemma Yfgk {F}(e s t:state 64 F)g yes no ret:lreach YBq e(Seq(If g yes panLang.Skip)no)s ->evaluate(Seq(If g yes panLang.Skip)no,s)=(Some(panSem.Return ret),t) -> (lreach YBq e yes s/\ evaluate(yes,s)=(Some(panSem.Return ret),t)) \/ (lreach YBq e no s/\ evaluate(no,s)=(Some(panSem.Return ret),t)) \/ (exists u,evaluate(yes,s)=(None,u)).
Proof.
intros L Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(If g yes panLang.Skip,s))as[[r|]u]eqn:I in Run.
- injection Run as -> ->;left.
rewrite evaluate_eqn in I;cbn[evaluate_body]in I.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate.
pose proof(lrs _ _ _ _ _ _(lrs _ _ _ _ _ _ L(l_seql _ _ _))(l_branch g yes panLang.Skip s w G))as Ly.
destruct(negb _)in I,Ly;[auto|rewrite evaluate_eqn in I;discriminate].
- right;pose proof(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ I))as Ln.
rewrite evaluate_eqn in I;cbn[evaluate_body]in I.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate.
destruct(negb _)in I;[right;now exists u|rewrite evaluate_eqn in I;injection I as<-;auto].
Qed.
Theorem Yfgl {F}(e t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:mapped e ->Yam e bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->FLOOKUP(globals e)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->sok(params(strlit "set_transient_storage"))e ->evaluate(YBq,e)=(Some(panSem.Return ret),t) ->forall a,scratchStart<=w2n a ->memory t a=memory e a.
Proof.
intros M R Before After J Cap Sk Order So Run a High.
pose proof(YfYg e bs pl rows n bo arr tx log builder msg fence first M R Before After J Cap Sk Order So)as Tail.
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv&Lv&Sv).
destruct(shape4 vv Sv)as(w1&w2&w3&w4& ->).
pose proof R as(h&_&_&_&Hp&_&Hi&_&TxF&FM&MF&FH&_).
assert(Fit:w2n(YD bs)+52<=scratchStart)by(destruct Order;change scratchStart with 2952790016;rewrite YGb in Hi;lia).
cbn[YBq Yh guestFn_set_transient_storage body]in Run.
destruct(Yxv YBq e e t _ _ _ _ _ ret(lr0 _ _)Run)as(b1&ls1&rt1&v1&z1&t1&En1&Run1&L1&Post1& ->).
pose proof(QgY.lookup_body e _ _ _ _ _ _ _ _ C En1 YeVZ)as ->.
destruct(YjT(set_locals ls1(dec_clock e))z1(YD bs)v1 C Sk ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1&W1).
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in*.
destruct(Yxv _ _ _ _ _ _ _ _ _ _ L1 Post1)as(b2&ls2&rt2&v2&z2&t2&En2&Run2&L2&Post2& ->).
pose proof(Ydb _ _ _ _ C L1)as C1.
destruct En2 as(vs2&_&D2&_);rewrite C1 in D2.
pose proof(Yb3 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in*.
change(memory t2 a=memory e a).
assert(Same:memory x2 a=memory e a).
{ change(memory z2 a=memory e a);rewrite W2;exact(W1 a(or_intror(N.le_trans _ _ _ Fit High))). }
rewrite<-Same.
destruct(Yfgk _ _ _ _ _ _ _ L2 Post2)as[(Ly&Ey)|[(Ln&En)|(u&Bad)]].
- exact(Tail x2 t2 _ _ ret(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))(or_intror eq_refl)Ey a High).
- pose proof(Ydb _ _ _ _ C Ln)as C2.
destruct(Yxv _ _ _ _ _ _ _ _ _ _ Ln En)as(b4&ls4&rt4&v4&z4&t4& (vs4&A4&D4&_) &Run4&L4&Post4& ->).
rewrite C2 in D4.
destruct(Yeb _ _ _ _ _ _ _ _ YeA D4)as(size& -> &N4& ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as<-.
destruct(YdX(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0&Pp&Room&Lim& -> &Mem&_).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yn e p0)in Pp;unfold Yn in Hp,Pp;rewrite Hp in Pp;injection Pp as<-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in*.
destruct(YaE(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5&E5&Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
change(memory t4 a=memory x2 a).
rewrite(Tail _ _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))(or_introl eq_refl)Rest a High).
destruct(YeTF _ _ _ _ E5)as(_&_&_&Writes).
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite YoU in D.
injection D as<-;injection E as<-;apply YZ5.
change(w2n h+8*4<=w2n a);rewrite YGb in Lim;change scratchStart with 2952790016 in High;lia.
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End QbIQ.
Module QbIR.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qv8 SiteTracker Qaq QdK QfP QaU Qay Qby Qa9 Qko QJ QT QQ QaT QN QaE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbIQ QDD Qao QgY QyK.
Theorem Yfgm {F}(h y t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt r:mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YCM ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->FLOOKUP(globals h)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->lreach(Yh guestFn_op_tstore)h p y ->YN p(strlit "set_transient_storage")args ->QJ.entry_call y(strlit "set_transient_storage")args b ls rt ->evaluate(b,set_locals ls(dec_clock y))=(r,t) ->Yah r ->forall a,scratchStart<=w2n a ->memory t a=memory y a.
Proof.
intros M Rh Ev Fr Kb Fit Before After J Cap Sk Order L Here En Run Flow.
destruct(YeVi h y bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt M Rh Ev Fr Kb Fit L Here En)as(Rq&Mc&Gc).
pose proof(Ydb _ _ _ _(proj1 M)L)as C.
assert(Quiet:YeZ(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _ C Quiet En Run Flow)as(ret& ->).
pose proof(QyK.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En YeVj)as ->.
exact(Yfgl _ t bs pl rows n bo arr tx log builder msg fence first ret Mc(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rq)Before After ltac:(rewrite Gc;exact J)ltac:(rewrite Gc;exact Cap)ltac:(rewrite Gc;exact Sk)Order So Run).
Qed.
End QbIR.
Module QbIS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qv8 SiteTracker QaU Qay Qby Qa9 Qko QJ QT QQ QaT QN QaE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QDD Qao.
Import QbIP QbIR QLz QtO QzC Qdu QfM QbCC Qbc QzB QrD.
Import QNz Ql9 Qgz Qe0 QeU Qaa QEK.
Lemma Yfgn {F}(h x z:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->YdO h x ev rec/\Yik h x ev rec -> (forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) -> (forall a,scratchStart<=w2n a ->memory z a=memory x a) ->YdO h z ev rec/\Yik h z ev rec.
Proof.
intros Fr Gap((Live&Obs) &Meter)Keys Words.
pose proof(Yfgj h x z ev rec Fr Gap Meter Keys Words)as End.
split;[split;[exact(proj1(proj1 End))|]|exact End].
intros a A;rewrite Words;[exact(Obs a A)|].
pose proof(YcS x ev rec Live)as Floor.
destruct A as[[(off&Small& ->)|Hi]_];[rewrite Yo by(pose proof(w2n_lt ev);lia)|];lia.
Qed.
Definition YMj f:=Yt5 f||arithmetic_reader 8 f||bool_decide(f=strlit "u256_to_be32") ||bool_decide(f=strlit "set_transient_storage").
Example tstore_checked:Ye8 Yqe YMj(Yh guestFn_op_tstore)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yfgo {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb r:mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YCM ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->FLOOKUP(globals h)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->Yid h ev rec ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yah r ->YdO h t ev rec/\Yik h t ev rec.
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Live Run Good.
refine(YfHn(Yh guestFn_op_tstore)h(fun x=>YdO h x ev rec/\Yik h x ev rec) (fun x y H _ _ W=>conj(Ysj h x y ev rec H(proj1 W))(YnH h x y ev rec H(proj2 W)))YMj _ M tstore_checked r t(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Live(N.le_refl _)))Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YMj in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:YAm f=true \/f=strlit "charge_gas").
{ unfold Yt5 in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcP f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Yug;intros x b ls rt o z At(Bank&Meter)En Body Flow.
exact(conj(YkU _ h h ev rec site f args M Fr Gap Stack Here x b ls rt o z At Bank En Body Flow) (YffL _ h ev rec M Fr Gap site f args Types Here x b ls rt o z At Meter En Body Flow)).
- intros x b ls rt o z At W(vs&A&L&_)Body Flow.
pose proof(Ydb _ _ _ _(proj1 M)At)as C;rewrite C in L.
pose proof(Yb3 8 f Ch vs b ls rt L(set_locals ls(dec_clock x))z o C Body)as D.
exact(conj(Ysj h x z ev rec D(proj1 W))(YnH h x z ev rec D(proj2 W))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
destruct(Yxk guestFn_op_tstore h x z site args b ls rt o kb ltac:(unfold YGM;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
apply(Yfgn h x z ev rec Fr Gap W);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
apply(Yfgn h x z ev rec Fr Gap W).
+exact(Yfgi x z args b ls rt o(Ydb _ _ _ _(proj1 M)At)En Body).
+assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
exact(Yfgm h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow).
Qed.
End QbIS.
Module QbIT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import QeU Qbc QtO QLz QzC QbIC QbIO QbFL QbID QbFM QbIP QbIS QNz QbCC QZ QT Qag Qa2 Ql9 Qe0 FirstDirectRows Qb9a Qw6 Qaa Qao QEK QgY QaU QrD QdH QQ Qa9 QzB QfP QhN QdK Qaq QJ Qdu QfM QN SiteTracker Qay Qby Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import list.
Import ListNotations.
Local Example warm_globals:forallb(fun k=>call_global_check k(enabled(YGC k))(Yh guestFn_warm_storage_key))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yfgp {F}(h x z:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->YdO h x ev rec/\Yik h x ev rec -> (forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) -> (forall a,w2n rec<=w2n a ->memory z a=memory x a) ->YdO h z ev rec/\Yik h z ev rec.
Proof.
intros Fr Gap((Live&Obs) &Meter)Keys Words.
pose proof(YKQ x z ev rec Fr Gap Keys Words Live)as End.
split.
- split;[exact End|].
intros a A;rewrite Words;[exact(Obs a A)|].
destruct A as[[(off&Small& ->)|Hi]_];[rewrite Yo by(pose proof(w2n_lt ev);lia)|];lia.
- apply(YqF h x z ev rec Meter End).
intros i I;unfold Yl;apply Words.
destruct Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
destruct I as[->|[->| ->]];rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Definition YO1 f:=Yt5 f||arithmetic_reader 8 f||bool_decide(f=strlit "u256_to_be32") ||bool_decide(f=strlit "is_warm_storage_key" \/f=strlit "warm_storage_key" \/f=strlit "get_storage").
Example sload_checked:Ye8 Yqe YO1(Yh guestFn_op_sload)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example read_globals:List.forallb(fun k=>bool_decide(k=strlit "scratch_ptr") || (List.forallb(Qag.entry_ok k Yf3X)(functions guestAst) &&Qag.keeps_key k Yf3X YfV))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yfgq {F}(x z:state 64 F)r:code x=Yi ->evaluate(YfV,x)=(r,z) ->FLOOKUP(globals z)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr") ->forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k.
Proof.
intros C Run Scratch k In.
pose proof(proj1(List.forallb_forall _ _)read_globals k In)as G.
apply orb_true_iff in G as[G|G].
- apply bool_decide_spec in G;now subst k.
- apply andb_true_iff in G as[A B].
exact(Qag.Yap k Yf3X A(YfV,x)C B r z Run).
Qed.
Local Lemma storage_lookup_body:FLOOKUP Yi(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YfV,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition YQ4 {F}(h:state 64 F)(rec:word 64)bs pl rows n bo arr tx log builder msg fence first ev:=forall site x args b ls rt z v,lreach(Yh guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->sinv bs pl rows n bo arr tx log builder msg fence first ev x ->YdO h x ev rec ->Yffs(set_locals ls(dec_clock x))(w2n rec).
Theorem Yfgr {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r:mapped h ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs -> (forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yal bs tx ->YQ4 h rec bs pl rows n bo arr tx log builder msg fence first ev ->Yid h ev rec ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yah r ->YdO h t ev rec/\Yik h t ev rec/\ (forall q x,lreach(Yh guestFn_op_sload)h q x ->YdO h x ev rec).
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Live Run Good.
pose proof(All _ _(reached_root _ _))as Sk.
pose proof(proj1 Rh)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
change(w2n Yy)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fits:w2n(YD bs)+52<=scratchStart)by(destruct Order;lia).
set(P:=fun x=>YdO h x ev rec/\Yik h x ev rec).
assert(Move:forall x y,Qaj.Yx y=Qaj.Yx x ->P x ->P y).
{ intros x y H W;exact(conj(Ysj h x y ev rec H(proj1 W))(YnH h x y ev rec H(proj2 W))). }
assert(Init:P h)by(exact(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Live(N.le_refl _)))).
assert(Calls:forall site f args,YO1 f=true ->YN site f args ->YhW(Yh guestFn_op_sload)h P site f args).
2:{ assert(End:P t).
{ refine(YfHn(Yh guestFn_op_sload)h P(fun x y H _ _=>Move x y H)YO1 Calls M sload_checked r t Init Run _).
destruct r;exact Good||contradiction. }
split;[exact(proj1 End)|split;[exact(proj2 End)|]].
intros q x L;exact(proj1(YdgT _ h P Move(proj1 M)YO1 Calls q x sload_checked Init L)). }
intros site f args Ch Here.
unfold YO1 in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:YAm f=true \/f=strlit "charge_gas").
{ unfold Yt5 in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcP f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Yug;intros x b ls rt o z At(Bank&Meter)En Body Flow.
exact(conj(YkU _ h h ev rec site f args M Fr Gap Stack Here x b ls rt o z At Bank En Body Flow) (YffL _ h ev rec M Fr Gap site f args Types Here x b ls rt o z At Meter En Body Flow)).
- intros x b ls rt o z At W(vs&A&L&_)Body Flow.
pose proof(Ydb _ _ _ _(proj1 M)At)as C;rewrite C in L.
pose proof(Yb3 8 f Ch vs b ls rt L(set_locals ls(dec_clock x))z o C Body)as D.
exact(conj(Ysj h x z ev rec D(proj1 W))(YnH h x z ev rec D(proj2 W))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
destruct(Yxk guestFn_op_sload h x z site args b ls rt o kb ltac:(unfold YGM;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
apply(Yfgn h x z ev rec Fr Gap W);[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At W En Body Flow.
pose proof(Ydb _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeZ f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
destruct Ch as[->|Writers].
+pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En YJ2)as ->.
pose proof(All _ _(Yaa _ _ _ _ At))as K.
destruct(YLP(set_locals ls(dec_clock x))z v(YD bs)C K ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia)Body)as(G&_&_&_&Words&_).
apply(Yfgn h x z ev rec Fr Gap W);[intros k _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits A))).
+destruct(Yfgh h x bs pl rows n bo arr tx log builder msg fence first ev kb a b0 site f args M Rh Ev Fr Kb Lo Hi Sk Order At Here Writers)as(Mx&R& (E&K) &Links).
pose proof(Yhb x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
destruct Writers as[->| ->].
*pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En Yw2)as ->.
apply(Yfgn h x z ev rec Fr Gap W).
-- intros k In;exact(YbN k _(@YnJ F k)_(proj1(forallb_forall _ _)warm_globals k In) (set_locals ls(dec_clock x))z _ C Body).
-- exact(YfYj(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v Mx R' E Fr Links K Order Body).
*pose proof(Frames site x args b ls rt z v At Here En Body(conj Mx(conj R(conj(conj E K)Links)))(proj1 W))as H.
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En storage_lookup_body)as ->.
destruct(proj1(proj2(proj1(proj1 W))))as(base&cap&top&_&_&Ptr&_).
assert(Scratch:FLOOKUP(globals z)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr")).
{ rewrite Ptr;exact(Yffj(set_locals ls(dec_clock x))z top v Mx Ptr Body). }
apply(Yfgp h x z ev rec Fr Gap W).
-- exact(Yfgq(set_locals ls(dec_clock x))z _ C Body Scratch).
-- exact(YfYn(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first(w2n rec)v Mx R' K Order(YcS x ev rec(proj1(proj1 W))) (Yfft(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first(w2n rec)Mx R' K Order(YcS x ev rec(proj1(proj1 W)))H)Body).
Qed.
Theorem Yfgs {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r:mapped h ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs -> (forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yal bs tx ->YQ4 h rec bs pl rows n bo arr tx log builder msg fence first ev ->Yid h ev rec ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yah r ->YdO h t ev rec/\Yik h t ev rec.
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Live Run Good.
destruct(Yfgr h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r M Rh Ev Fr Gap Kb Lo Hi All Order Frames Live Run Good)as(Bank&Meter&_).
exact(conj Bank Meter).
Qed.
End QbIT.
Module QbIU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI Qcs.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import QbD Qaq Qac.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import QfP SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qrw Qc7 QG QLn QKY QLc Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko Qrw SiteTracker Qj0.
Import Qae Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN QQ SiteTracker QJ Qaq QU Qit Qad Qbb QbL QjN Qkm QeL QCO Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas.
Open Scope N_scope.
Import Qbb QCO.
Import Qw6 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu SiteTracker Qac.
Import Qab.
Import QQ0 QQE QR8 QKh QPq.
Import QQJ QR2 QSg QSz QPR QRJ QSL QMn QSe QQ1 Qit QSf QSM QSo QaP QTq QSP QSI QSC QaT QTx QDO QOm Qu3 QTH QTI QjN QCF QRz QWB Qazs Qazr QAJ QSD QP6 Qau Qv8 QQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaP Qao Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal Qae.
Import QbD Qaq Qac.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 QfP Qad SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qcs.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qazq QbD QQ Qcs Qbs ProtectedGlobal Qv8.
Import FirstDirectRows QcF QRU QIv.
Import QAJ QSD Qazr Qb0k Qb9R Qb9S Qb0j Qdu Qo3 QaAF Qad QfP.
Import combin.
Local Opaque Yi guestAst evaluate.
  Definition mq {F}(Fp:word 64->Prop)(m0:word 64->word_lab 64)(h0:word 64)(x:state 64 F):Prop:= (forall a,Fp a->memory x a=m0 a) /\exists h,Yn x h/\aligned 3 h/\w2n h0<=w2n h<=w2n Yy.
  Definition Yfgt(p:prog 64):bool:=match p with|Assign Global k _=>negb(bool_decide(k=strlit "heap_ptr")) |panLang.Store _ _=>true|StoreByte _ _=>true|panLang.Return _=>true|Raise _ _=>true|_=>false end.
  Lemma standalone_no_return {F}(x z:state 64 F)g a v:evaluate(panLang.Call(Some(None,None))g a,x)<>(Some(panSem.Return v),z).
Proof. intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;try discriminate E. Qed.
Section MF.
Context {F:Type}(Fp:word 64->Prop)(m0:word 64->word_lab 64)(h0:word 64)(root:prog 64)(start:state 64 F).
Let Q:=mq(F:=F)Fp m0 h0.
Hypothesis Ms:mapped start.
  Hypothesis SP:forall de dv x dst v,reached root start(panLang.Store de dv)x ->Q x ->eval x de=Some(ValWord dst) ->eval x dv=Some v ->forall y,Fp y ->misses_words y dst(flatten v).
Hypothesis BP:forall de dv x dst,reached root start(StoreByte de dv)x ->Q x ->eval x de=Some(ValWord dst) ->forall y,Fp y ->byte_align dst<>y.
Theorem Yfgu site args:YcR root start Q site(strlit "alloc")args.
Proof.
intros s p ls rt r t At Live En Run Fin.
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct create_facts as(Qa&_&Dal).
destruct r as[[| | | |v|tag exn|evt]|];cbn in Fin;try contradiction.
- pose proof En as(vs&Args&Lk&_).
unfold lookup_code in Lk;rewrite(proj1 M),Dal in Lk;match type of Lk with context[if ?c then _ else _]=>destruct c eqn:Lc end;[injection Lk as<- <- _|discriminate Lk].
apply andb_true_iff in Lc as(_&Lr);apply bool_decide_spec in Lr.
inversion Lr as[|x y l1 l2 Sh Rest];subst;inversion Rest;subst.
destruct y as[[w]| |];cbn in Sh;try discriminate Sh.
set(e:=set_locals(FEMPTY|++ZIP(MAP fst[(strlit "n",One)],[ValWord w]))(dec_clock s))in Run.
assert(Hn:Ya e(strlit "n")w)by(unfold e,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdX e t w v(proj1 M)Hn Run)as(hp&Hp&Room&Upper&_&Mt&Gt).
destruct Live as(K&h&H&A&B).
assert(Ee:FLOOKUP(globals e)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr"))by reflexivity.
rewrite Ee in Hp;change(Yn s hp)in Hp;pose proof(Ydf s h hp H Hp)as ->.
split;[intros a Fa;rewrite Mt;exact(K a Fa)|exists(Yab h w);split;[|split;[unfold Yab;apply aligned_align|pose proof(Room(proj2 B));split;[lia|exact Upper]]]].
unfold Yn;rewrite Gt,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)].
- subst tag;exfalso.
exact(Yj1(p,set_locals ls(dec_clock s))(proj1 M)(Ysy s _ args _ ls rt(proj1 M)En Qa)_ _ Run exn eq_refl).
Qed.
Theorem Yfgv site args:YcR root start Q site(strlit "trap_with")args.
Proof.
intros s p ls rt r t At Live En Run Fin.
pose proof(path_mapped _ _ _ _ Ms At)as M.
pose proof(YEW s _ args p ls rt(proj1 M)En)as Eb.
assert(Bd:YoE(strlit "trap_with")=Yh guestFn_trap_with)by(vm_compute;reflexivity).
rewrite Bd in Eb;subst p.
destruct r as[[| | | |v|tag exn|evt]|];cbn in Fin;try contradiction.
- exfalso;exact(YRh _ _ _ Run).
- subst tag;exfalso;exact(YbV7(set_locals ls(dec_clock s))t exn(proj1 M)Run).
Qed.
Hypothesis RelP:forall site a x p ls rt,reached root start site x ->YN site(strlit "heap_release")a ->Q x ->QJ.entry_call x(strlit "heap_release")a p ls rt ->forall w,Ya(set_locals ls(dec_clock x))(strlit "m")w ->aligned 3 w/\w2n h0<=w2n w<=w2n Yy.
      End MF.
End QbIU.
Module QbIV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI Qcs.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import QfX QbD Qaq.
Import Qaj Qbc Quw PlacedSites.
Import Qa6 RunInvCont.
Import QfP SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 Qwb CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qrw Qc7 QG QLn QKY QLc Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko Qrw SiteTracker Qj0.
Import Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN QQ SiteTracker QJ Qaq Qit Qbb QbL Qbc Qaj QjN Qkm QeL QCO Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb Qbc QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas.
Open Scope N_scope.
Import Qbb QCO.
Import Qw6 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu SiteTracker.
Import Qab.
Import QQ0 QQE QR8 QKh QPq.
Import QQJ QR2 QSg QSz QPR QRJ QSL QMn QSe QQ1 Qit QSf QSM Qaj QSo QaP QTq QSP QSI QSC QaT QTx QDO QOm Qu3 QTH QTI QjN QCF QRz QWB Qazs Qazr QAJ QSD QP6 Qau Qv8 QQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaP Qao Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QfX QbD Qaq.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw Qwb CoreSites2 QfP SiteTracker Qbc Qi7 Qaj QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qcs.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qazq Qbc QfX QbD QQ Qcs Qbs ProtectedGlobal Qv8.
Import FirstDirectRows QcF QRU QIv.
Import QAJ QSD Qazr Qb0k Qb9R Qb9S Qb0j Qwb Qdu Qo3 QfP QbIU Qi7.
Import combin.
Local Opaque Yi guestAst evaluate.
Definition leaf_shape:prog 64:=DecCall(strlit "mark")One(strlit "heap_mark")[] (DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)] (Seq(panLang.Call(Some(None,None))(strlit "keccak256")[Var Local(strlit "addr");Const(n2w 20);Var Local(strlit "h")]) (DecCall(strlit "r")(Comb[One;One;One])(strlit "trie_lookup")[panLang.Load One(Op asm.Add[Var Global(strlit "ws");Const(n2w 24)]);Var Local(strlit "h")] (Seq(panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])(panLang.Return(Var Local(strlit "r"))))))).
Definition wsB0:=gallow["alloc";"trap_with"].
Example leaf_facts:YoE(strlit "ws_account_leaf")=leaf_shape/\YoE(strlit "heap_mark")=panLang.Return(Var Global(strlit "heap_ptr")) /\ YoE(strlit "heap_release")=Yh guestFn_heap_release/\ FLOOKUP Yi(strlit "heap_release")=Some([(strlit "m",One)],(Yh guestFn_heap_release,One)) /\ YeZ(strlit "ws_account_leaf")=true/\ YF1(effect_function2 Yfgt wsB0 6)(strlit "keccak256")=true/\YF1(effect_function2 Yfgt wsB0 6)(strlit "trie_lookup")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque arithmetic_reader arithmetic_read_only Ye8 YoE effect_function2.
  Lemma mark_run {F}(x z:state 64 F)b ls rt v:code x=Yi ->QJ.entry_call x(strlit "heap_mark")[]b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->FLOOKUP(globals x)(strlit "heap_ptr")=Some v/\Yx z=Yx x.
Proof.
intros C En Run;destruct leaf_facts as(_&Bm&_).
pose proof(YEW x _ _ b ls rt C En)as Eb;rewrite Bm in Eb;subst b.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval lookup_kvar]in Run.
destruct(FLOOKUP(globals _)_)as[g|]eqn:G in Run;[|discriminate Run].
destruct(_<=?_)in Run;[injection Run as -> <-|discriminate Run].
split;[exact G|reflexivity].
Qed.
Section Leaf.
Context {F:Type}(Fp:word 64->Prop)(m0:word 64->word_lab 64)(h0:word 64)(root:prog 64)(start:state 64 F).
Let Q:=mq(F:=F)Fp m0 h0.
Hypothesis Ms:mapped start.
Hypothesis SP:forall de dv x dst v,reached root start(panLang.Store de dv)x ->Q x ->eval x de=Some(ValWord dst) ->eval x dv=Some v ->forall y,Fp y ->misses_words y dst(flatten v).
Hypothesis BP:forall de dv x dst,reached root start(StoreByte de dv)x ->Q x ->eval x de=Some(ValWord dst) ->forall y,Fp y ->byte_align dst<>y.
Lemma W0 site f args:wsB0 f=true ->YN site f args ->YcR root start Q site f args.
Proof.
intros Bf Hc;unfold wsB0,gallow in Bf;simpl in Bf.
repeat(apply orb_true_iff in Bf as[Bf|Bf];[apply bool_decide_spec in Bf;subst f|]);try discriminate Bf.
- exact(Yfgu Fp m0 h0 root start Ms site args).
- exact(Yfgv Fp m0 h0 root start Ms site args).
Qed.
  End Leaf.
End QbIV.
Module QbIW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI Qcs.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import Qbc Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH Qat QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 Qdz QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qae Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ Qit QaE Qbb QbL Qbc QjN Qkm QeL QCO Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb Qbc QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas QaE.
Open Scope N_scope.
Import Qbb QCO.
Import Qw6 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu SiteTracker.
Import Qab.
Import QQ0 QQE QR8 QKh QPq.
Import QQJ QR2 QSg QSz QPR QRJ QSL QMn QSe QQ1 Qit QSf QSM QSo QaP QTq QSP QSI QSC QaT QTx QDO QOm Qu3 QTH QTI QjN QCF QRz QWB Qazs Qazr QAJ QSD QP6 Qau Qat Qbi Qj1 Qv8 QaE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaP Qao Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs ProtectedGlobal Qae.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qbc Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qcs.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qazq Qbc Qcs QaE Qbs ProtectedGlobal Qv8.
Import FirstDirectRows QcF QRU QIv.
Import QAJ QSD Qazr Qb0k Qb9R Qb9S Qb0j Qdu Qo3 QbIU QfA Qj1.
Local Opaque Yi guestAst evaluate.
  Lemma Yfgw {F}(s:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first hp a:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YsU s bs pl rows n bo arr tx floor log kbuf address builder msg fence first ->Yn s hp ->Yea6 s bs pl rows n bo arr tx log builder msg fence first kbuf a ->w2n a+8<=w2n hp.
Proof.
intros Before After Live H Fp.
pose proof Live as(rn&prior&L&N&Cap&D&Tg&R&O&E&Cv).
pose proof R as(hq&old&fresh&warm&Lay).
pose proof Lay as(Hq&Al&Lim&BsTx&TxF&FM&MF&FH&_).
pose proof(Ydf s hp hq H Hq)as Eq;subst hq.
destruct Fp as[C|[C|[C|[C|(r&b&len&Lr&Sg&C)]]]];[unfold YC in C;lia..|].
unfold YC in C.
destruct Lr as[(hp' &o' &f' &w' &L' &Lay' &Ie&I)|[(hp' &off&H' &Io&Gc&Tr)|(hp' &outer&rws&Dir&Ir)]].
- pose proof Lay' as(H'' &_);pose proof(Ydf s hp hp' H H'')as Eq;subst hp'.
destruct(Ie hp o' f' w' Lay')as(Gr' &_).
destruct(proj1(proj1 Gr' r I))as(Bq&Wq&Wide&Rep).
destruct(YcI s hp _ _ _ _ Rep Bq Wide b len Sg)as(_&_&B3);lia.
- pose proof(Ydf s hp hp' H H')as Eq;subst hp'.
pose proof(Yjm s hp r b len Tr Sg);lia.
- pose proof Dir as(_&_&_&_&H0&_&_&_&Sd&_).
pose proof(Ydf s hp hp' H H0)as Eq;subst hp'.
destruct Sd as(TrO&_&Rows&_).
destruct Ir as[->|I];[pose proof(Yjm s hp outer b len TrO Sg);lia|].
pose proof(Yjm s hp r b len(proj1(Rows r I))Sg);lia.
Qed.
  Lemma stores_above ws:forall(dst:word 64)m m' y,mem_stores dst ws ordinaryDomain m=Some m' ->w2n y+8<=w2n dst ->misses_words y dst ws.
Proof.
induction ws as[|w ws IH];intros dst m m' y E Ab;cbn[mem_stores misses_words]in*;[exact Logic.I|].
unfold mem_store in E;destruct(classical_dec _)as[Dd|];[|discriminate E].
destruct(YCD dst Dd)as(Lo&Hi);change heapEnd with 33806089704 in Hi.
split;[intro Eq;subst y;lia|].
apply(IH _ _ _ y E).
assert(W:w2n(dst+byte.bytes_in_word)%w=w2n dst+8).
{ change(byte.bytes_in_word:word 64)with(n2w 8:word 64).
rewrite<-(n2w_w2n dst)at 1;rewrite word_add_n2w,w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia. }
rewrite W;lia.
Qed.
Lemma Yfgx {F}(x z:state 64 F)de dv:evaluate(panLang.Store de dv,x)=(None,z) ->memaddrs x=ordinaryDomain ->locals z=locals x/\globals z=globals x/\memaddrs z=memaddrs x/\be z=be x/\ forall y,(forall dst,eval x de=Some(ValWord dst) ->w2n y+8<=w2n dst) ->memory z y=memory x y.
Proof.
intros E Dm;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x de)as[vv|]eqn:De;[|discriminate E];destruct vv as[wl| |];try discriminate E;destruct wl as[dst].
destruct(eval x dv)as[v|]eqn:Dv;[|discriminate E].
destruct(mem_stores _ _ _ _)as[m|]eqn:Ms;[|discriminate E];injection E as<-.
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
intros y Ab;cbn[set_memory memory].
rewrite Dm in Ms;exact(YDA y dst _ _ _ _(stores_above _ dst _ _ y Ms(Ab dst eq_refl))Ms).
Qed.
Local Opaque arithmetic_reader arithmetic_read_only Ye8 YoE.
  End QbIW.
Module QbIX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qbc Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 Qwb CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ Qit QaE Qbb QbL Qbc QjN Qkm QeL QCO Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb Qbc QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas QaE.
Open Scope N_scope.
Import Qbb QCO.
Import Qw6 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu SiteTracker.
Import Qab.
Import QQ0 QQE QR8 QKh QPq.
Import QQJ QR2 QSg QSz QPR QRJ QSL QMn QSe QQ1 Qit QSf QSM QSo QaP QTq QSP QSI QSC QaT QTx QDO QOm Qu3 QTH QTI QjN QCF QRz QWB Qazs Qazr QAJ QSD QP6 Qau Qv8 QaE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaP Qao Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw Qwb CoreSites2 SiteTracker Qbc Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qazq Qbc QaE Qbs ProtectedGlobal Qv8.
Import FirstDirectRows QcF QRU QIv.
Import QAJ QSD Qazr Qb0k Qb9R Qb9S Qb0j Qwb Qdu Qo3 QbIU QbIV.
Local Opaque Yi guestAst evaluate.
Local Opaque arithmetic_reader arithmetic_read_only Ye8 YoE effect_function2.
Section Ws.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YsU x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
  End Ws.
Section Upgrade.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YsU x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
    End Upgrade.
End QbIX.
Module QbIY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qad.
Import Qbc Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP Qwm.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 QaD Qc7 QG QLn QKY QLc Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG QqD.
Import QDL RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ Qit QaE Qad Qbb QbL Qbc QjN Qkm QeL QCO Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb Qbc QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas QaE.
Open Scope N_scope.
Import Qbb QCO.
Import Qw6 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu SiteTracker.
Import Qab.
Import QDN QaD QQ0 QQE QR8 QKh QPq.
Import QQJ QR2 QSg QSz QPR QRJ QSL QMn QSe QQ1 Qit QSf QSM QSo QaP QTq QSP QSI QSC QaT QTx QDO QOm Qu3 QTH QTI QjN QCF QRz QWB Qazs Qazr QAJ QSD QP6 Qau Qv8 QaE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaP Qao Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP Qwm PlacedSites Qr0 HandlerFam3 Quw CoreSites2 Qad SiteTracker Qbc Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 QaD.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qazq Qbc QaE Qbs ProtectedGlobal Qv8.
Import FirstDirectRows QcF QRU QIv.
Import QAJ QSD Qazr Qb0k Qb9R Qb9S Qb0j Qdu Qo3 Qad QbIU QaD Qi7.
Import combin.
Import QbIV QbIW Qbb QqD Q9P.
Local Opaque Yi guestAst evaluate.
Definition Yfgy:list(exp 64):=[Var Local(strlit "key_hash32");Const(n2w 32);Var Global(strlit "mpt_nib_scratch")].
Definition Yfgz:prog 64:=TailCall(strlit "trie_walk")[Var Local(strlit "root");Var Global(strlit "mpt_nib_scratch");Const(n2w 64)].
Example lookup_facts:YoE(strlit "trie_lookup")=Seq(panLang.Call(Some(None,None))(strlit "key_to_nibbles")Yfgy)Yfgz/\ FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_key_to_nibbles,One)) /\ arithmetic_reader 8(strlit "trie_walk")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque arithmetic_reader arithmetic_read_only Ye8 YoE.
  Lemma Yfh0 {F}(s t:state 64 F)ret dst:code s=Yi ->FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord dst) ->w2n dst+64<=w2n Yy ->evaluate(Seq(panLang.Call(Some(None,None))(strlit "key_to_nibbles")Yfgy)Yfgz,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\forall a,w2n dst+64<=w2n a ->memory t a=memory s a.
Proof.
intros C G Lim Run;destruct lookup_facts as(_&Dk&Rw).
pose proof(fun Hf=>YaE _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u&Fill&Walk).
destruct(call_none _ _ _ _ Fill)as(body&ls&rt&value&mid&Enter&Body& ->).
destruct(Ydv s(strlit "key_to_nibbles")Yfgy body ls rt _ _ _ 2%nat(strlit "out")(Var Global(strlit "mpt_nib_scratch"))C Enter Dk eq_refl eq_refl)as(d& -> &Addr&Dst).
cbn[eval]in Addr;rewrite G in Addr;injection Addr as<-.
destruct(Ydv s(strlit "key_to_nibbles")Yfgy _ ls rt _ _ _ 1%nat(strlit "n")(Const(n2w 32))C Enter Dk eq_refl eq_refl)as(nn&_& [= <-] &Len).
assert(Room:w2n dst+64<=dimword 64)by(pose proof(w2n_lt Yy);lia).
destruct(YaGO _ mid dst(n2w 32)value Dst Len ltac:(vm_compute;reflexivity)ltac:(change(w2n dst+64<=dimword 64);exact Room)Body)as(Globals&Outside).
assert(Cu:code(set_locals(locals s)mid)=Yi).
{ pose proof(evaluate_code_invariant _ _ _ _ Body)as Cm;cbn[set_locals code]in Cm|-*;exact(eq_trans Cm C). }
unfold Yfgz in Walk;rewrite evaluate_eqn in Walk;cbn[evaluate_body]in Walk.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Walk;[|discriminate Walk].
destruct(lookup_code _ _ _)as[[b[ls2 rt2]]|]eqn:Lk in Walk;[|discriminate Walk].
destruct(clock _=?0)eqn:Tick in Walk;[discriminate Walk|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Walk.
assert(En2:QJ.entry_call(set_locals(locals s)mid)(strlit "trie_walk")[Var Local(strlit "root");Var Global(strlit "mpt_nib_scratch");Const(n2w 64)]b ls2 rt2)by(exists vs;auto).
destruct(evaluate(b,set_locals ls2(dec_clock(set_locals(locals s)mid))))as[[r|]z]eqn:E in Walk;[destruct r|];try discriminate Walk.
destruct(negb _)in Walk;[discriminate Walk|].
injection Walk as _<-.
destruct(reader_entry _ z _ _ b ls2 rt2 _ Cu Rw En2 E)as(Mz&Gz&_).
cbn[empty_locals set_locals memory globals]in Mz,Gz|-*.
split;[rewrite Gz;exact Globals|].
intros a Ab;rewrite Mz;apply Outside;right;change(w2n dst+64<=w2n a);lia.
Qed.
Local Transparent YoE.
Local Opaque YoE.
  Import QbIX QHP.
Definition no_account:prog 64:=If(Cmp Equal(RField 0(Var Local(strlit "leaf")))(Const(n2w 0)))(panLang.Return(Const(n2w 1)))panLang.Skip.
Local Transparent YoE.
Local Opaque YoE.
Section WsDirect.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YsU x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
  End WsDirect.
End QbIY.
Module QbIZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QbIT QbFM QbIE QT Qe0 QSn QbIY QgY QlU QQ Qko Qaf Qaq QJ QEv QY QN SiteTracker QG QGO Qar Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import Ast.
Import Parameters.
Import SourceSemantics.
Lemma Yfh1 input ctxt s0 k sys s t bs args b ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys YKv s ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->forall site x,lreach YKv s site x ->QJ.entry_call x(strlit "trie_lookup")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->YvK x t scratchStart.
Proof.
intros D start main M Sys Path G Limit site x L En Run.
pose proof(reached_trans _ _ _ _ _ _ Path(Yaa _ _ _ _ L))as Site.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Sys Site))as C.
destruct(YcvV input ctxt s0 k sys site x D Sys Site)as(bs' &nib&B&N&Bound).
destruct(YIi input ctxt s0 k sys D Sys)as(base&Bg&All).
rewrite G in Bg;injection Bg as<-.
destruct(All _ _ Site)as(Bx&_);rewrite B in Bx;injection Bx as<-.
assert(Fn:FLOOKUP Yi(strlit "trie_lookup")=Some([(strlit "root",One);(strlit "key_hash32",One)],(Yh guestFn_trie_lookup,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(Yfh0(set_locals ls(dec_clock x))t v nib C N ltac:(lia)Run)as(_&Keep).
intros a A;change scratchStart with(w2n Yy)in A;exact(Keep a ltac:(lia)).
Qed.
Definition Yfh2 {F}(x:state 64 F) (floor:N):= (forall site y args,lreach YKv x site y ->YN site(strlit "rlp_decode_fully")args ->YZ y) /\ forall site y f args b ls rt z v,lreach YKv x site y ->YN site f args -> (f=strlit "ws_storage_root_of" \/f=strlit "ws_storage_trie" \/f=strlit "keccak256") ->QJ.entry_call y f args b ls rt ->evaluate(b,set_locals ls(dec_clock y))=(Some(panSem.Return v),z) ->YvK y z floor.
Definition Yfh3 {F}(h:state 64 F)(rec:word 64):=forall x z v sp,reached(Yh guestFn_op_sload)h YKv x ->YmG sp(globals x) ->w2n sp<=w2n rec ->evaluate(YKv,x)=(Some(panSem.Return v),z) ->Yfh2 x(w2n rec).
Theorem Yfh4 input ctxt s0 k sys h rec bs pl rows n bo arr tx log builder msg fence first ev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->Yfh3 h rec ->YQ4 h rec bs pl rows n bo arr tx log builder msg fence first ev.
Proof.
intros D start main M Sys Path G Limit Sites p s args b ls rt t v L Here En Run(Ms&_)Bank.
destruct(proj1(proj2(proj1 Bank)))as(base&cap&top&_&_&Ptr&Bound&_).
assert(Fn:FLOOKUP Yi(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YfV,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 Ms)En Fn)as ->.
pose proof(reached_child _ _ _ _ _ _(Yaa _ _ _ _ L)(Qko.call_child _ _ _ _ _ _ _ Here En))as Enter.
refine(Yfg0(set_locals ls(dec_clock s))top(w2n rec)Ms Ptr Bound _).
intros x z val Route Sp End.
pose proof(reached_trans _ _ _ _ _ _ Enter Route)as Visit.
destruct(Sites x z val top Visit Sp Bound End)as(Arena&Rest).
split;[exact Arena|].
intros q y f inputs body local sh u rv At Call Leaf Entry Body.
destruct Leaf as[Root|[Trie|[Hash| ->]]].
- exact(Rest q y f inputs body local sh u rv At Call(or_introl Root)Entry Body).
- exact(Rest q y f inputs body local sh u rv At Call(or_intror(or_introl Trie))Entry Body).
- exact(Rest q y f inputs body local sh u rv At Call(or_intror(or_intror Hash))Entry Body).
- intros a A;exact(Yfh1 input ctxt s0 k sys x u bs inputs body local sh rv D M Sys(reached_trans _ _ _ _ _ _ Path Visit)G Limit q y At Entry Body a(N.le_trans _ _ _(YcS s ev rec(proj1 Bank))A)).
Qed.
End QbIZ.
Module QbIa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QiP QbIE QbIZ QT Qav QCF QQ Qai Qci QfT Qaq QJ QaV QEv QY QN SiteTracker QG QGO.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import Ast.
Import Parameters.
Import SourceSemantics.
Definition YdP3:=YZU(strlit "rlp_decode_fully").
Example rlp_excluded:forallb(YaF YdP3 YmW)(functions guestAst)=true/\ forallb(YaF YdP3 YjX)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition Yfh5 {F}(x:state 64 F)(floor:N):=forall site y f args b ls rt z v,lreach YKv x site y ->YN site f args -> (f=strlit "ws_storage_root_of" \/f=strlit "ws_storage_trie" \/f=strlit "keccak256") ->QJ.entry_call y f args b ls rt ->evaluate(b,set_locals ls(dec_clock y))=(Some(panSem.Return v),z) ->YvK y z floor.
Theorem Yfh6 {F}(start h:state 64 F)rec lower:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_op_sload)h ->lower<=clock(snd(evaluate(Yh guestFn_op_sload,h))) ->YB QG.entry_call start lower ->YA QG.entry_call start lower -> (forall x z v sp,reached(Yh guestFn_op_sload)h YKv x ->YmG sp(globals x) ->w2n sp<=w2n rec ->evaluate(YKv,x)=(Some(panSem.Return v),z) ->lower<=clock z ->Yfh5 x(w2n rec)) ->Yfh3 h rec.
Proof.
intros M Base H Time U P Writers x z v sp At Ptr Low Run.
pose proof(YaP _ _ _ _ At)as T;rewrite Run in T;cbn[snd]in T.
split;[|exact(Writers x z v sp At Ptr Low Run ltac:(lia))].
intros site y args L Here.
pose proof(Yaa _ _ _ _ L)as LocalSite.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ H At)LocalSite)as Root.
pose proof(YaP _ _ _ _ LocalSite)as End;rewrite Run in End;cbn[snd]in End.
destruct(evaluate(site,y))as[o u]eqn:E;cbn[snd]in End.
pose proof(evaluate_clock _ _ _ _ E)as Tick.
assert(Check:YdP3 site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
refine(Yli YdP3 start y site lower(proj1 rlp_excluded)(proj2 rlp_excluded)eq_refl eq_refl _ _ _ M Base U P Check Root ltac:(lia)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End QbIa.
Module QbIb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbIa QbIE QT QbEt QbA QCg QrB QbEb Qaf Qaq QJ QY QN SiteTracker QRt QG QGO Qcs.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Local Opaque guestAst.
Theorem Yfh7 input ctxt s0 k en p s args b ls rt t v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YKv en ->lreach YKv en p s ->YN p(strlit "keccak256")args ->QJ.entry_call s(strlit "keccak256")args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->YvK s t scratchStart.
Proof.
intros D start Origin Lex Here Enter Run addr High.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code en=Yi)by exact(YJ _ _ C0 _ _ Origin).
pose proof(reached_trans _ _ _ _ _ _ Origin(Yaa _ _ _ _ Lex))as At.
pose proof(Ydb _ _ _ _ C Lex)as Cs.
pose proof Enter as(vs&Av&_).
destruct(QbEb.entry3 s _ _ _ _ _ args vs b ls rt Cs k_decls Av Enter)as(src&nw&out& -> & -> &_).
assert(W:Yft(Yh guestFn_keccak256)(set_locals ls(dec_clock s))addr).
{ refine(YfVv input ctxt s0 k p s args _ ls rt addr D At Enter _ nw out Av eq_refl eq_refl _ _ High).
- exact(Ydh5 YKv en s p args 32 eq_refl ltac:(vm_compute;reflexivity)Lex Here _ nw Av eq_refl).
- refine(YdO1(strlit "keccak256")2 YKv en C _ p s args eq_refl Lex Here _ out Av eq_refl).
intros y sh xs tl u Alloc.
destruct(Ydb3 input ctxt s0 k y sh xs tl u D(reached_trans _ _ _ _ _ _ Origin(Yaa _ _ _ _ Alloc)))as(hp&Ptr&Lo&Hi&Al).
exists hp;auto. }
exact(YhE _(set_locals ls(dec_clock s))addr Cs W(Yh guestFn_keccak256,set_locals ls(dec_clock s))(reached_root _ _)ltac:(vm_compute;reflexivity)_ t Run).
Qed.
Definition Yfh8 {F}(x:state 64 F)(floor:N):=forall site y f args b ls rt z v,lreach YKv x site y ->YN site f args -> (f=strlit "ws_storage_root_of" \/f=strlit "ws_storage_trie") ->QJ.entry_call y f args b ls rt ->evaluate(b,set_locals ls(dec_clock y))=(Some(panSem.Return v),z) ->YvK y z floor.
Theorem Yfh9 input ctxt s0 k x floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YKv x ->scratchStart<=floor ->Yfh8 x floor ->Yfh5 x floor.
Proof.
intros D start At Low Reads site y f args b ls rt z v L Here[R|[T| ->]]En Run.
- exact(Reads site y f args b ls rt z v L Here(or_introl R)En Run).
- exact(Reads site y f args b ls rt z v L Here(or_intror T)En Run).
- intros a A;exact(Yfh7 input ctxt s0 k x site y args b ls rt z v D At L Here En Run a(N.le_trans _ _ _ Low A)).
Qed.
End QbIb.
Module QbIc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf Ql7 QYC QcQ Qdg Qav QkC QiP.
Open Scope N_scope.
Import QYX Q0j QcX QaEv QfG Qaj.
Example witness_outside_arena_writers:forallb(YaF YU4 YmW)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Y5v {F}(en st:state 64 F)cap:code en=Yi ->Yeq cap(globals en) ->reached Ya1 en after_block_read st ->Yeq cap(globals st).
Proof.
intros Code Init To.
assert(Prior:Ybqd en cap 0).
{ intros u sh tail At _;exact(Ybqk en u cap _ Code Init At eq_refl). }
assert(Walk:forall p s,reached Ya1 en p s -> (Yq8 p/\Yeq cap(globals s)) \/excludes_site YU4 YmW p=true).
{ intros p s Path;induction Path.
- left;exact(conj depth_locally_safe Init).
- pose proof(YJ _ _ Code _ _ Path)as C.
destruct IHPath as[(Safe&Range)|Closed].
+destruct(YbLt _ _ _ _ H C Safe)as[Child|Writer].
*left;split;[exact Child|exact(Ybqi en cap 0 Code Prior _ _ _ _ Path Safe Range H(N.le_0_l _))].
*right;destruct Writer as(f&args&ls&sh&In&_&Enter&_).
exact(YeP YU4 YmW witness_outside_arena_writers _ _ _ _ _ _ C Enter(YbLv f In)).
+right;exact(YAN YU4 YmW witness_outside_arena_writers _ _ _ _ C H Closed). }
destruct(Walk _ _ To)as[(_&Good)|Bad];[exact Good|].
pose proof(YaU _ _ witness_outside_arena_writers _ st _ st(YJ _ _ Code _ _ To)Bad(reached_root _ _))as E.
change(true=false)in E;discriminate.
Qed.
Theorem YfhA {F}(start after depth st:state 64 F)frame:code start=Yi ->reached QG.entry_call start Ya1 depth ->Yx depth=Yx after ->opened_child_layout after frame ->reached Ya1 depth after_block_read st ->exists sp,FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n frame+168.
Proof.
intros C At Eq(_&_&r&Cr&Gap)To.
destruct(YGj start depth C At)as(_&rec&Name&Order).
rewrite(f_equal snd Eq:globals depth=globals after),Cr in Name;injection Name as<-.
destruct(Y5v depth st _(YJ _ _ C _ _ At)Order To)as(fp&sp&Fp&Sp&Range).
exists sp;split;[exact Sp|lia].
Qed.
End QbIc.
Module QbId.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf QcC Qav QDl Qad QU Qc7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdr Qea.
Import alignment.
Import extra.
Import Qaq QaY QCX QeZ Qgc Qcr Qan QhS QaP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QGn Qagh.
Local Abbreviation query:=(Yh guestFn_ws_get_account_optional).
Import QE2 Qagt Qagi.
Theorem YfhB {F}(s caller:state 64 F)low:code s=Yi ->Ykg(Ylf low)s ->reached query s YLz caller ->exists dst,Ya caller(strlit "h")dst/\low<=w2n dst/\w2n dst+32<=w2n Yy.
Proof.
apply(YdUG query s caller low YLz QDl.hash_tail(strlit "h")32 hash_site Ybpl Ybpm);first[exact(proj1 hash_sources)|exact(proj2 hash_sources)|exact(proj1 hash_alloc_sources)|vm_compute;reflexivity|reflexivity|vm_compute;discriminate].
Qed.
Lemma witness_hash_site {F}(en s:state 64 F)p args:code en=Yi ->reached query en p s ->YN p(strlit "keccak256")args ->hash_site p=true.
Proof.
intros C At Here;pose proof(YaU _ _(proj1 only_lookup_hash)query en p s C ltac:(vm_compute;reflexivity)At)as Good.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];lazymatch type of Good with Ybpn ?p=false=>change(negb(hash_site p)=false)in Good end;exact(proj1(Bool.negb_false_iff _)Good).
Qed.
Theorem YfhC {F}(en u t:state 64 F)(low:N)ret:code en=Yi ->Ykg(Ylf low)en -> (forall v,reached query en YLz v ->Yb6 v Yc1 Yc0 YG) ->reached query en hash_body u ->evaluate(hash_body,u)=(Some(panSem.Return ret),t) ->forall a,w2n YG<=w2n a ->w2n a+8<=low ->memory t a=memory u a.
Proof.
intros C Initial Layout At Run.
destruct sponge_entry_checks as(Decl&Parents&Mark).
destruct(Ygi YdIo(fun _=>false)YdIp Decl Parents query en u hash_body C eq_refl eq_refl At Mark)as(site&caller&Visit&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(witness_hash_site en caller site args C Visit Here)as Mat.
apply YdUK in Mat;subst site;cbn[YN]in Here;destruct Here as[_<-].
destruct(YfhB en caller _ C Initial Visit)as(dst&Out&Low&End).
destruct(Layout _ Visit)as(St&Pad&As_&Ap&Rs&Rp).
destruct Enter as(vs&A&L&Tick).
change(extra.OPT_MMAP(eval caller)Ybpj=Some vs)in A;cbn[Ybpj extra.OPT_MMAP eval]in A;unfold Ya in Out;rewrite Out in A.
destruct(FLOOKUP(locals caller)(strlit "addr"))as[val|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YJ _ _ C _ _ Visit),Fn in L;destruct(_&&_)%bool in L;[injection L as<- _|discriminate L].
intros a Floor Pos.
lazymatch type of Run with evaluate(_,?entry)=_=>apply(YbnG entry t Yc1 Yc0 dst 20 ret(YJ _ _ C _ _ Visit)St Pad eq_refl eq_refl ltac:(change(20<18446744073709551616);lia)As_ Ap ltac:(pose proof(w2n_lt YG);lia)ltac:(pose proof(w2n_lt YG);lia)ltac:(pose proof(w2n_lt Yy);lia)Run(Yja a(memory entry a)))end.
- unfold Yy8,YiA,YnO;cbn[Yja cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
End QbId.
Module QbIe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaP Qao.
Import QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Quw PlacedSites.
Import QvZ Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb Qax SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qa1 Qc7 QG QLn QKY QLc Qhx Qbe Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QaL QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU QaB QaZ Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import Qcf QwZ Qe7 QOj Qh5 QmM Qhl QdN Qj7 Qh7 Qe2 Qh3 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 Qko Qj0 QdN Qwo QpB QqH QnJ.
Import QU9 QaJT Qe2 QaL QZ QU Qgm Qa8 Qae Qxv QeL QjN Qkm QzA QOO SiteTracker Qau.
Import QCO QS5 Q2j Qxa Qa35 Qax Qa1 Qh3 Qs2 QrZ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YfhD {F}(s t:state 64 F)tab keys nodes order pos size stride cap free next heap ret:YeTx s tab keys nodes order pos size stride cap free next heap ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->exists idx keys' nodes' order' cap',ret=ValWord idx/\YzU t tab idx size stride keys' nodes' order' pos cap' /\cap<=cap' /\ ((keys',nodes',order',cap')=(keys,nodes,order,cap) \/(w2n heap<=w2n keys' /\w2n heap<=w2n nodes' /\w2n heap<=w2n order')).
Proof.
intros(C&T&Lay&Head&Hp&Lo&Hi&Cap&Fit&Large&Sz&Nx&Gr&Pool)Run.
pose proof Lay as((NL&NR&OR) &KL&KR&PB&SW&S0&S8&S32&S40&S24&S48).
pose proof(w2n_lt tab)as Ht.
assert(Tf:w2n tab+88<=dimword 64)by(pose proof(w2n_lt Yy);lia).
destruct(classic(free=n2w 0))as[F0|Fz].
- subst free;destruct(N.le_gt_cases(w2n next)cap)as[Le|Gt].
+assert(Hd:forall off w,(off,w)=(72,n2w 0) \/(off,w)=(64,next) \/(off,w)=(80,n2w cap) ->memaddrs s(tab+n2w off)%w/\Yl s tab off=panSem.Word w).
{ intros off w Cs;apply Head;tauto. }
assert(Bn:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Le).
destruct(YaZ9 s t tab next(n2w cap)ret T Hd Bn Run)as(-> &_&Fr).
exists next,keys,nodes,order,cap;split;[reflexivity|split;[|split;[lia|left;reflexivity]]].
apply(YeTw s t _ _ _ _ _ _ _ _ _(YeTv s _ _ _ _ _ _ _ _ next Lay Le Sz)).
*exact(proj1(evaluate_invariants _ _ _ _ Run)).
*intros off Off;apply Fr;apply off_ne;[lia|lia|lia|exact Tf].
+destruct(Gr Gt)as(Ub&Pb).
destruct(YacJ s t tab heap next cap stride ret C T Head Hp Lo Hi Cap Fit Large Run)as(-> &_).
assert(Sl:Yacf s tab size pos).
{ split;[exact S0|split;[exact S24|]];intros f[->|[->| ->]];[exact(proj1 S32)|exact(proj1 S40)|exact(proj1 S48)]. }
destruct(Yach s t tab heap next size stride pos cap(ValWord next)C T Head Hp Lo Hi Cap Fit Large Sl(conj Gt Ub)Pb SW Sz Run)as(nodes' &order' &L').
exists next,heap,nodes',order',(2*cap);split;[reflexivity|split;[exact L'|split;[lia|right]]].
pose proof L' as((NL' &NR' &OR') &_&_&KL' &KR' &_);lia.
- destruct(Pool Fz)as(frontier&live&rest&Pl&Sep&Fr0&Acc).
destruct(YcTx s t tab nodes frontier live free rest cap ret Pl Sep Fr0 S40 Acc C T Run)as(-> &_&_&_&_&Fr).
pose proof Pl as(_&_&All&_);inversion All as[|? ? [In0 _]_];subst.
exists free,keys,nodes,order,cap;split;[reflexivity|split;[|split;[lia|left;reflexivity]]].
apply(YeTw s t _ _ _ _ _ _ _ _ _(YeTv s _ _ _ _ _ _ _ _ free Lay ltac:(lia)Sz)).
+exact(proj1(evaluate_invariants _ _ _ _ Run)).
+intros off Off;apply Fr;apply off_ne;[lia|lia|lia|exact Tf].
Qed.
Lemma YfhE {F}(e:state 64 F)tab keys nodes order pos size stride cap free next heap vs bd ls rt:YeTx e tab keys nodes order pos size stride cap free next heap ->extra.OPT_MMAP(eval e)[Var Local(strlit "t")]=Some vs ->lookup_code(code e)(strlit "htab_new_node")vs=Some(bd,(ls,rt)) ->bd=Yh guestFn_htab_new_node/\YeTx(set_locals ls(dec_clock e))tab keys nodes order pos size stride cap free next heap.
Proof.
intros(C&T&Lay&Head&Hp&Lo&Hi&Cap&Fit&Large&Sz&Nx&Gr&Pool)Args Lk.
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in T;rewrite T in Args;cbn in Args;injection Args as<-.
unfold lookup_code in Lk;rewrite C,YeU4 in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
split;[reflexivity|].
split;[exact C|split;[unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|]].
split;[exact Lay|split;[exact Head|split;[exact Hp|]]].
split;[exact Lo|split;[exact Hi|split;[exact Cap|split;[exact Fit|split;[exact Large|split;[exact Sz|split;[exact Nx|split;[exact Gr|]]]]]]]].
intros Fz;destruct(Pool Fz)as(fr&live&rest& (H72&Nd&All&Links) &Sep&Fr&Acc).
exists fr,live,rest;split;[|exact(conj Sep(conj Fr Acc))].
split;[exact H72|split;[exact Nd|split;[exact All|]]].
exact(YcTw e(set_locals(FEMPTY|++ [(strlit "t",ValWord tab)])(dec_clock e))nodes _ Links(fun _ _=>eq_refl)).
Qed.
Lemma YfhF {F}(s t:state 64 F)de dv q v:evaluate(Seq(panLang.Store de dv)q,s)=(Some(panSem.Return v),t) ->exists u,evaluate(panLang.Store de dv,s)=(None,u) /\evaluate(q,u)=(Some(panSem.Return v),t).
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(panLang.Store de dv,s))as[[r|]u]eqn:Es;[|exists u;split;[reflexivity|exact E]].
exfalso;injection E as ->_;rewrite evaluate_eqn in Es;cbn[evaluate_body]in Es.
destruct(eval s de)as[[[w]| |]|];try discriminate Es;destruct(eval s dv);try discriminate Es;destruct(mem_stores _ _ _ _);discriminate Es.
Qed.
Lemma ret_var {F}(s t:state 64 F)k v:evaluate(panLang.Return(Var Local k),s)=(Some(panSem.Return v),t) ->FLOOKUP(locals s)k=Some v/\memory t=memory s.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(FLOOKUP(locals s)k)as[v0|];[|discriminate E];destruct(_<=?_);[|discriminate E].
injection E as<- <-;split;reflexivity.
Qed.
Lemma YfhG {F}(s:state 64 F)nk ik nodes i c:FLOOKUP(locals s)nk=Some(ValWord nodes) ->FLOOKUP(locals s)ik=Some(ValWord i) ->eval s(Op asm.Add[Var Local nk;Panop Mul[Var Local ik;panLang.Const(n2w 32)];panLang.Const c])=Some(ValWord(Yb1 nodes i c)).
Proof. intros Hn Hi;cbn[eval extra.OPT_MMAP];rewrite Hn,Hi;cbn;unfold Yb1;rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma YfhH {F}(s u:state 64 F)nk ik dv tab nodes order cap i c(y:word 64):evaluate(panLang.Store(Op asm.Add[Var Local nk;Panop Mul[Var Local ik;panLang.Const(n2w 32)];panLang.Const(n2w c)])dv,s)=(None,u) ->FLOOKUP(locals s)nk=Some(ValWord nodes) ->FLOOKUP(locals s)ik=Some(ValWord i) ->(exists x,eval s dv=Some(ValWord x)) ->YmX tab nodes order cap ->w2n i<=cap ->c<32 ->y=(tab+n2w 40)%w ->memory u y=memory s y/\locals u=locals s.
Proof.
intros E Hn Hi V Ar I C ->;split;[|exact(proj1(YeUt _ _ _ _ E))].
apply(YeUu s u _ _ _ E);[|exact V].
exists(Yb1 nodes i(n2w c));split;[exact(YfhG s nk ik nodes i _ Hn Hi)|exact(YeV0 tab nodes order cap 40 i c Ar ltac:(lia)I C)].
Qed.
Theorem YfhI {F}(c z:state 64 F)tab keys nodes order pos size stride cap free next heap bw v:YeTx c tab keys nodes order pos size stride cap free next heap ->FLOOKUP(locals c)(strlit "bit")=Some(ValWord bw) ->evaluate(Yh guestFn_htab_new_internal,c)=(Some(panSem.Return v),z) ->exists idx nodes' cap',v=ValWord idx/\w2n idx<=cap' /\cap<=cap' /\memory z(tab+n2w 40)%w=Word nodes' /\ w2n nodes'+(cap'+1)*32<=w2n Yy/\((nodes',cap')=(nodes,cap) \/w2n heap<=w2n nodes').
Proof.
intros Rd Bt E;pose proof Rd as(C&T&_);unfold Ya in T.
cbn[Yh guestFn_htab_new_internal body]in E.
destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&bd&ls&rt&val&z1&u&A&Lk&Run&Tail& ->).
destruct(YfhE c _ _ _ _ _ _ _ _ _ _ _ vs bd ls rt Rd A Lk)as(-> &Rd').
destruct(YfhD _ z1 _ _ _ _ _ _ _ _ _ _ _ _ Rd' Run)as(idx&keys' &nodes' &order' &cap' & -> &Lay' &Le&Arr).
pose proof Lay' as(Ar' &Ix&_&_&_&_&_&_&_&S40&_&_).
set(s1:=set_var(strlit "n")(ValWord idx)(set_locals(locals c)z1))in Tail.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(vn&u2&Evn&Run2&Zu).
assert(Ts1:FLOOKUP(locals s1)(strlit "t")=Some(ValWord tab))by(unfold s1;lk;exact T).
pose proof(tab_ld s1 tab _ vn Ts1 Evn)as Vn;change(memory s1)with(memory z1)in Vn;unfold Yao,Yl in S40;rewrite(proj2 S40)in Vn;subst vn.
set(s2:=set_var(strlit "nodes")(Val(Word nodes'))s1)in Run2.
assert(Ln:FLOOKUP(locals s2)(strlit "nodes")=Some(ValWord nodes'))by(unfold s2;lk;reflexivity).
assert(Li:FLOOKUP(locals s2)(strlit "n")=Some(ValWord idx))by(unfold s2,s1;lk;reflexivity).
assert(Lb:FLOOKUP(locals s2)(strlit "bit")=Some(ValWord bw))by(unfold s2,s1;lk;exact Bt).
pose proof Ar' as(_&NR&OrderFit).
destruct(YfhF _ _ _ _ _ _ Run2)as(s3&E3&Run3).
destruct(YfhH _ _ _ _ _ _ _ _ _ _ _ _ E3 Ln Li ltac:(eexists;reflexivity)Ar' Ix ltac:(lia)eq_refl)as(M3&L3).
destruct(YfhF _ _ _ _ _ _ Run3)as(s4&E4&Run4).
rewrite<-L3 in Ln,Li,Lb.
destruct(YfhH _ _ _ _ _ _ _ _ _ _ _ _ E4 Ln Li ltac:(eexists;reflexivity)Ar' Ix ltac:(lia)eq_refl)as(M4&L4).
destruct(YfhF _ _ _ _ _ _ Run4)as(s5&E5&Run5).
rewrite<-L4 in Ln,Li,Lb.
destruct(YfhH _ _ _ _ _ _ _ _ _ _ _ _ E5 Ln Li ltac:(eexists;reflexivity)Ar' Ix ltac:(lia)eq_refl)as(M5&L5).
destruct(YfhF _ _ _ _ _ _ Run5)as(s6&E6&Run6).
rewrite<-L5 in Ln,Li,Lb.
destruct(YfhH _ _ _ _ _ _ _ _ _ _ _ _ E6 Ln Li ltac:(exists bw;cbn[eval];exact Lb)Ar' Ix ltac:(lia)eq_refl)as(M6&L6).
rewrite<-L6 in Ln,Li,Lb.
destruct(ret_var _ _ _ _ Run6)as(Rv&Mu);rewrite Li in Rv;injection Rv as<-.
exists idx,nodes',cap';split;[reflexivity|split;[exact Ix|split;[exact Le|split]]].
- unfold YcU;cbn[set_locals memory];rewrite Zu;cbn[set_locals memory];rewrite Mu,M6,M5,M4,M3;exact(proj2 S40).
- split;[lia|].
destruct Arr as[Eq|(_&Hn&_)];[left;injection Eq as _ ->_ ->;reflexivity|right;exact Hn].
Qed.
Lemma guardA {F}(s t:state 64 F)k A:evaluate(If(Cmp asm.Equal(Var Local k)(panLang.Const(n2w 0)))A panLang.Skip,s)=(None,t) ->ends_path A=true ->t=s/\forall w,FLOOKUP(locals s)k=Some(ValWord w) ->w<>n2w 0.
Proof.
intros E Ep;split;[exact(YeUf s t _ A Ep E)|].
intros w Lw Z;subst w;rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E;rewrite Lw in E;cbn in E.
exact(Y5A A Ep s t E).
Qed.
Lemma YfhJ:FLOOKUP Yi(strlit "htab_first_diff")=Some([(strlit "a",One);(strlit "b",One);(strlit "key_len",One)],(Yh guestFn_htab_first_diff,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YfhK {F}(y:state 64 F)k ex m b ls rt:code y=Yi ->QJ.entry_call y(strlit "htab_first_diff")[Var Local k;ex;Var Local m]b ls rt ->b=Yh guestFn_htab_first_diff/\FLOOKUP(locals(set_locals ls(dec_clock y)))(strlit "key_len")=FLOOKUP(locals y)m.
Proof.
intros C(vs&Args&Lk&_);unfold lookup_code in Lk;rewrite C,YfhJ in Lk.
cbn[extra.OPT_MMAP]in Args.
destruct(eval y(Var Local k))as[v0|];[|discriminate Args];destruct(eval y ex)as[v1|];[|discriminate Args];destruct(eval y(Var Local m))as[v2|]eqn:E2;[|discriminate Args];cbn in Args;injection Args as<-.
destruct(_&&_)%bool in Lk;[injection Lk as<- <- _|discriminate Lk].
split;[reflexivity|cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite !FLOOKUP_FUPDATE_LIST;cbn[eval]in E2;rewrite E2;reflexivity].
Qed.
Lemma YfhL:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YfhM {F}(y:state 64 F)b ls rt:code y=Yi ->QJ.entry_call y(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]b ls rt ->b=Yh guestFn_htab_new_internal/\FLOOKUP(locals(set_locals ls(dec_clock y)))(strlit "bit")=FLOOKUP(locals y)(strlit "d") /\ FLOOKUP(locals(set_locals ls(dec_clock y)))(strlit "t")=FLOOKUP(locals y)(strlit "t").
Proof.
intros C(vs&Args&Lk&_);unfold lookup_code in Lk;rewrite C,YfhL in Lk.
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals y)(strlit "t"))as[v0|];[|discriminate Args];destruct(FLOOKUP(locals y)(strlit "d"))as[v1|];[|discriminate Args];cbn in Args;injection Args as<-.
destruct(_&&_)%bool in Lk;[injection Lk as<- <- _|discriminate Lk].
split;[reflexivity|cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity].
Qed.
Lemma assign_eval {F}(s t:state 64 F)k ex:evaluate(Assign Local k ex,s)=(None,t) ->exists v,eval s ex=Some v/\t=set_var k v s.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s ex)as[v|];[|discriminate E];destruct(is_valid_value _ _ _ _);[|discriminate E].
injection E as<-;exists v;split;reflexivity.
Qed.
Definition not_store(q:prog 64):bool:=match q with panLang.Store _ _=>false|_=>true end.
Lemma YfhN {F} t(s:state 64 F)de dv y:forallb not_store(subs t)=true ->lreach t s(panLang.Store de dv)y ->False.
Proof. intros A L;pose proof(proj1(forallb_forall _ _)A _(lreach_sub _ _ _ _ L))as K;discriminate K. Qed.
Lemma YfhO {F}(s:state 64 F)jk nodes0 nodes' j c cap0 cap'(a dst hp:word 64):FLOOKUP(locals s)(strlit "nodes")=Some(ValWord nodes') ->FLOOKUP(locals s)jk=Some(ValWord j) ->w2n j<=cap' ->eval s(Op asm.Add[Var Local(strlit "nodes");Panop Mul[Var Local jk;panLang.Const(n2w 32)];panLang.Const(n2w c)])=Some(ValWord dst) ->c<=24 ->w2n nodes'+(cap'+1)*32<=w2n Yy ->(w2n a+8<=w2n hp \/w2n Yy<=w2n a) -> ((nodes',cap')=(nodes0,cap0) /\(w2n a+8<=w2n nodes0 \/w2n nodes0+(cap0+1)*32<=w2n a) \/w2n hp<=w2n nodes') ->a<>dst.
Proof.
intros Hn Hj J D C Fit Ah Cs;rewrite(YeUo s _ _ nodes' j _ dst Hn Hj D).
assert(Cw:w2n(n2w c:word 64)<=24)by(rewrite w2n_n2w,N.mod_small;[exact C|change(dimword 64)with 18446744073709551616;lia]).
pose proof(w2n_lt Yy)as Limit;destruct Ah as[Ah|Above].
2:{ intro Eq;apply(f_equal w2n)in Eq;rewrite Ysb with(cap:=cap')in Eq by lia;lia. }
destruct(YeU6 a nodes0 nodes' j(n2w c)cap0 cap'(w2n hp)ltac:(lia)J Cw Ah Cs)as[Lo|Hi];intro Q;subst a;lia.
Qed.
Lemma YfhP {F}(s:state 64 F)tab ns i dst:FLOOKUP(locals s)(strlit "t")=Some(ValWord tab) ->FLOOKUP(locals s)(strlit "leaf")=Some(ValWord i) ->memaddrs s(tab+n2w 40)%w ->memory s(tab+n2w 40)%w=Word ns ->eval s(Op asm.Add[panLang.Load One(Op asm.Add[Var Local(strlit "t");panLang.Const(n2w 40)]);Panop Mul[Var Local(strlit "leaf");panLang.Const(n2w 32)];panLang.Const(n2w 8)])=Some(ValWord dst) ->dst=Yb1 ns i(n2w 8).
Proof.
intros Lt Li Dm Mm E;cbn[eval extra.OPT_MMAP]in E;rewrite Lt,Li in E;cbn in E.
rewrite(proj1 WORD_ADD_0)in E;unfold mem_load,mem_load_f in E;cbn in E.
destruct(classical_dec _)as[_|N];[|contradiction].
rewrite Mm in E;cbn in E;injection E as<-;unfold Yb1;rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma YfhQ {F}(s t:state 64 F)nodes bits live tag:memory t=memory s ->memaddrs t=memaddrs s ->YqH s nodes bits live tag ->YqH t nodes bits live tag.
Proof. intros M D;unfold YqH,Ylz,YfQ;rewrite M,D;exact id. Qed.
Lemma YfhR {F}(s t:state 64 F)k:evaluate(YsI,s)=(None,t) ->walk_preserves k YsI=true ->FLOOKUP(locals t)k=FLOOKUP(locals s)k/\Yj t=Yj s.
Proof.
intros E W;destruct(Y60 k YsI W s t None E)as(Obs&_);specialize(Obs I).
unfold Yacm in Obs;split;[exact(f_equal snd Obs)|exact(f_equal fst Obs)].
Qed.
Ltac nfin L Ln Lj J D Fit Ah Cs:=destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->);exact(YfhO _ _ _ _ _ _ _ _ _ _ _ Ln Lj J D ltac:(lia)Fit Ah Cs).
Theorem set_sites {F}(e x:state 64 F)hp r(a:word 64)de dv dst:YGs e hp r ->sok(params(strlit "htab_set"))e ->(w2n a+8<=w2n hp \/w2n Yy<=w2n a) ->YeUj a(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(Yc5(table_arrays_at r)) ->lreach(Yh guestFn_htab_set)e(panLang.Store de dv)x ->hdr_de de=false ->eval x de=Some(ValWord dst) ->a<>dst.
Proof.
intros Sr So Ah Ap L Hd D.
pose proof Sr as(M&T&Hpe&_&_&Kw&_&Ct);unfold Ya in T.
destruct(YeUZ e hp r Sr)as(pos&next&live0&slots&Rd&Pool&Bal&Nx&C2&Sbb&Al&S8).
destruct(So(strlit "value")One ltac:(vm_compute;reflexivity))as(vv&Lv&Sv);destruct(YeTA _ Sv)as(value& ->).
assert(Ce:code e=Yi)by exact(proj1 M).
set(tab:=Yq r)in*;set(ar:=table_arrays_at r)in*.
unfold YYY in Ct;cbv zeta in Ct.
destruct Ct as(_&_&_&_&_&cur&next1&live&slots1&_&_&_&_&_&_&Cases).
set(ns:=array_nodes ar)in*;set(ord:=array_order ar)in*;set(cap:=Yc5 ar)in*.
set(size:=Yau r)in*.
cbn[Yh guestFn_htab_set body]in L.
apply YmH in L;destruct L as[[E0 _]|(v1&Ev1&_&L)];[discriminate E0|].
apply YmH in L;destruct L as[[E0 _]|(v2&_&_&L)];[discriminate E0|].
set(e2:=set_var(strlit "stride")v2(set_var(strlit "klen")v1 e))in L.
apply Ygc in L;destruct L as[[E0 _]|(bd1&ls1&rt1&val1&z1&En1&Run1&_&_&L)];[discriminate E0|].
destruct(YeUV e2(strlit "htab_find_leaf")_ _ _ _ _ _ ltac:(vm_compute;reflexivity)Ce En1 Run1)as(M1&G1&D1&C1).
destruct(YeUs e2 _ _ _ _ Ce En1)as(-> &Tl).
set(c1:=set_locals ls1(dec_clock e2))in*.
assert(Tc1:Ya c1(strlit "t")tab)by(unfold Ya;rewrite Tl;unfold e2;lk;exact T).
set(x1:=set_var(strlit "leaf")val1(set_locals(locals e2)z1))in L.
apply YmH in L;destruct L as[[E0 _]|(v3&_&_&L)];[discriminate E0|].
set(x2:=set_var(strlit "keys")v3 x1)in L.
apply YeE in L;destruct L as[[E0 _]|[L|(x3&E3&L)]];[discriminate E0| |].
{ apply YE4 in L;destruct L as[[E0 _]|(w&_&L)];[discriminate E0|];destruct(negb(bool_decide(w=n2w 0)));[|nostore L].
apply Ygc in L;destruct L as[[E0 _]|(bdx&lsx&rtx&vx&zx&_&_&_&_&L)];[discriminate E0|].
apply YeE in L;destruct L as[[E0 _]|[L|(x9&_&L)]];[discriminate E0|hdr_bad L Hd|nostore L]. }
destruct(guardA _ _ _ _ E3 ltac:(vm_compute;reflexivity))as(-> &NZ).
destruct Cases as[(_&Rk&_)|(Pos&root&tag&RI)].
{ pose proof(YcB9 c1 z1 tab val1 Tc1 Rk Run1)as V1.
exfalso;refine(NZ(n2w 0)_ eq_refl);unfold x2,x1;lk;rewrite V1;reflexivity. }
destruct RI as(IR&_&_);destruct IR as(Ar&Cc&S0&S24&S40&S48&S56&Tree&Index).
pose proof Tree as(O&Vr&B&Lf).
destruct(YbXq c1 z1 tab _ ns root live tag val1 Tc1 S0 S40 S56 O Vr Run1)as(i& -> &Li&Zi).
assert(Ni:i<>n2w 0)by(apply NZ;unfold x2,x1;lk;reflexivity).
destruct Zi as[Zi|Tg];[contradiction|].
assert(Ib:w2n i<=cap)by exact(B i Li).
assert(Lt2:FLOOKUP(locals x2)(strlit "t")=Some(ValWord tab))by(unfold x2,x1,e2;lk;exact T).
assert(Li2:FLOOKUP(locals x2)(strlit "leaf")=Some(ValWord i))by(unfold x2,x1;lk;reflexivity).
apply Ygc in L;destruct L as[[E0 _]|(bd4&ls4&rt4&val4&z4&En4&Run4&_&_&L)];[discriminate E0|].
assert(C2x:code x2=Yi)by exact(eq_trans C1 Ce).
destruct(YeUV x2(strlit "memeq")_ _ _ _ _ _ ltac:(vm_compute;reflexivity)C2x En4 Run4)as(M4&G4&D4&C4).
set(x4:=set_var(strlit "eq")val4(set_locals(locals x2)z4))in L.
assert(Mx4:memory x4=memory e)by exact(eq_trans M4 M1).
assert(Dx4:memaddrs x4=memaddrs e)by exact(eq_trans D4 D1).
assert(Lt4:FLOOKUP(locals x4)(strlit "t")=Some(ValWord tab))by(unfold x4;lk;exact Lt2).
assert(Li4:FLOOKUP(locals x4)(strlit "leaf")=Some(ValWord i))by(unfold x4;lk;exact Li2).
apply YeE in L;destruct L as[[E0 _]|[L|(x5&E5&L)]];[discriminate E0| |].
{ apply YE4 in L;destruct L as[[E0 _]|(w&_&L)];[discriminate E0|];destruct(negb(bool_decide(w=n2w 0)));[|nostore L].
apply YeE in L;destruct L as[[E0 _]|[L|(x9&_&L)]];[discriminate E0| |nostore L].
destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->).
unfold Yao,Yl in S40.
assert(Dm:memaddrs x4(tab+n2w 40)%w)by(rewrite Dx4;exact(proj1 S40)).
assert(Mm:memory x4(tab+n2w 40)%w=Word ns)by(rewrite Mx4;exact(proj2 S40)).
rewrite(YfhP x4 tab ns i dst Lt4 Li4 Dm Mm D).
apply(YeUx tab ns ord cap a _ Ar Ap);left;exists i,8;split;[exact Ib|split;[lia|reflexivity]]. }
assert(X5:x5=x4).
{ refine(YeUf x4 x5 _(Seq(panLang.Store(Op asm.Add[panLang.Load One(Op asm.Add[Var Local(strlit "t");panLang.Const(n2w 40)]);Panop Mul[Var Local(strlit "leaf");panLang.Const(n2w 32)];panLang.Const(n2w 8)])(Var Local(strlit "value")))(panLang.Return(panLang.Const(n2w 0))))eq_refl E5). }
subst x5.
assert(V1:v1=ValWord(n2w size)).
{ pose proof(tab_ld e tab _ v1 T Ev1)as V;unfold Yao,Yl in S0;rewrite(proj2 S0)in V;exact V. }
subst v1.
assert(Sz:size<=60)by(destruct Kw as[[H|[H|[H|H]]]|H];rewrite H;lia).
apply Ygc in L;destruct L as[[E0 _]|(bd6&ls6&rt6&val6&z6&En6&Run6&_&_&L)];[discriminate E0|].
assert(C4x:code x4=Yi)by exact(eq_trans C4 C2x).
destruct(YeUV x4(strlit "htab_first_diff")_ _ _ _ _ _ ltac:(vm_compute;reflexivity)C4x En6 Run6)as(M6&G6&D6&C6).
destruct(YfhK x4 _ _ _ _ _ _ C4x En6)as(-> &Kl).
assert(Kl4:FLOOKUP(locals x4)(strlit "klen")=Some(ValWord(n2w size)))by(unfold x4,x2,x1,e2;lk;reflexivity).
destruct(YabU _ z6 size val6(eq_trans Kl Kl4)ltac:(change(dimword 64)with 18446744073709551616;lia)Run6)as(dw& -> &Dw).
set(x6:=set_var(strlit "d")(ValWord dw)(set_locals(locals x4)z6))in L.
assert(Mx6:memory x6=memory e)by exact(eq_trans M6 Mx4).
assert(Dx6:memaddrs x6=memaddrs e)by exact(eq_trans D6 Dx4).
assert(Lt6:FLOOKUP(locals x6)(strlit "t")=Some(ValWord tab))by(unfold x6;lk;exact Lt4).
apply YmH in L;destruct L as[[E0 _]|(v7&Ev7&_&L)];[discriminate E0|].
pose proof(tab_ld x6 tab _ v7 Lt6 Ev7)as V7;rewrite Mx6 in V7;unfold Yao,Yl in S40;rewrite(proj2 S40)in V7;subst v7.
apply YmH in L;destruct L as[[E0 _]|(v8&Ev8&_&L)];[discriminate E0|].
cbn in Ev8;injection Ev8 as<-.
apply YmH in L;destruct L as[[E0 _]|(v9&Ev9&_&L)];[discriminate E0|].
assert(Lt8:FLOOKUP(locals(set_var(strlit "p")(Val(Word(n2w 0)))(set_var(strlit "nodes")(Val(Word ns))x6)))(strlit "t")=Some(ValWord tab))by(lk;exact Lt6).
pose proof(tab_ld _ tab _ v9 Lt8 Ev9)as V9;change(memory(set_var(strlit "p")(Val(Word(n2w 0)))(set_var(strlit "nodes")(Val(Word ns))x6)))with(memory x6)in V9.
rewrite Mx6 in V9;unfold Yao,Yl in S56;rewrite(proj2 S56)in V9;subst v9.
set(xl:=set_var(strlit "n")(Val(Word root))(set_var(strlit "p")(Val(Word(n2w 0)))(set_var(strlit "nodes")(Val(Word ns))x6)))in L.
apply YeE in L;destruct L as[[E0 _]|[L|(xw&Ew&L)]];[discriminate E0| |].
{ exfalso;refine(YfhN _ _ _ _ _ _ L);vm_compute;reflexivity. }
assert(Ew':evaluate(YsI,xl)=(None,xw))by(rewrite<-Ew;f_equal;f_equal;vm_compute;reflexivity).
assert(Mxl:memory xl=memory e)by exact Mx6.
assert(Dxl:memaddrs xl=memaddrs e)by exact Dx6.
pose proof(YfhQ e xl ns _ live tag Mxl Dxl O)as Oxl.
assert(Bits:w2n dw<=w2n(n2w size*n2w 8:word 64)).
{ rewrite word_mul_n2w,w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia]. }
assert(Lnl:Ya xl(strlit "nodes")ns)by(unfold Ya,xl;lk;reflexivity).
assert(Ldl:Ya xl(strlit "d")dw)by(unfold Ya,xl,x6;lk;reflexivity).
assert(W0:YbYs xl live).
{ exists root,(n2w 0);unfold Ya,xl;lk;split;[reflexivity|split;[exact Vr|split;[reflexivity|left;reflexivity]]]. }
destruct(YbYt xl xw ns _ live tag dw Oxl Lnl Ldl Bits W0 Ew')as(nw&pw&Lnw&Lvn&Lpw&Lvp).
destruct(YfhR xl xw(strlit "t")Ew' ltac:(vm_compute;reflexivity))as(Ktw&Fr).
assert(Mw:memory xw=memory e)by(rewrite<-Mxl;exact(f_equal(@memory 64 F)Fr)).
assert(Dw':memaddrs xw=memaddrs e)by(rewrite<-Dxl;exact(f_equal(@memaddrs 64 F)Fr)).
assert(Cxw:code xw=Yi)by exact(eq_trans(f_equal(@code 64 F)Fr)(eq_trans C6 C4x)).
assert(Gw:FLOOKUP(globals xw)(strlit "heap_ptr")=FLOOKUP(globals e)(strlit "heap_ptr")).
{ assert(Gq:globals xw=globals xl)by exact(f_equal(@globals 64 F)Fr);rewrite Gq;change(FLOOKUP(globals z6)(strlit "heap_ptr")=FLOOKUP(globals e)(strlit "heap_ptr"));rewrite G6.
change(FLOOKUP(globals z4)(strlit "heap_ptr")=FLOOKUP(globals e)(strlit "heap_ptr"));rewrite G4;exact G1. }
assert(Ttw:FLOOKUP(locals xw)(strlit "t")=Some(ValWord tab))by(rewrite Ktw;unfold xl,x6;lk;exact Lt4).
assert(Vxw:FLOOKUP(locals xw)(strlit "value")=Some(Val value)).
{ rewrite(proj1(YfhR xl xw(strlit "value")Ew' ltac:(vm_compute;reflexivity)));unfold xl,x6,x4,x2,x1,e2;lk;exact Lv. }
assert(Dxw:FLOOKUP(locals xw)(strlit "d")=Some(ValWord dw)).
{ rewrite(proj1(YfhR xl xw(strlit "d")Ew' ltac:(vm_compute;reflexivity)));unfold xl,x6;lk;reflexivity. }
apply Ygc in L;destruct L as[[E0 _]|(bdl&lsl&rtl&vall&zl&Enl&Runl&_&_&L)];[discriminate E0|].
destruct(YeUi xw bdl lsl rtl Cxw Enl)as(-> &Vl&Tlx).
set(cl:=set_locals lsl(dec_clock xw))in*.
assert(Tcl:Ya cl(strlit "t")tab)by(unfold Ya;rewrite Tlx;exact Ttw).
pose proof(YeUW e cl _ _ _ _ _ _ _ _ _ _ _ Rd(eq_trans Cxw(eq_sym Ce))Mw Dw' Gw Tcl)as Rdcl.
assert(Mcl:mapped cl)by(split;[exact Cxw|change(memaddrs xw=ordinaryDomain);rewrite Dw';exact(proj2 M)]).
assert(Vcl:FLOOKUP(locals cl)(strlit "value")=Some(Val value))by(rewrite Vl;exact Vxw).
pose proof(YeUb e cl _ _ _ _ _ Pool Mw Dw')as Poolcl.
set(xnl:=set_var(strlit "nl")vall(set_locals(locals xw)zl))in L.
apply Ygc in L;destruct L as[[E0 _]|(bdn&lsn&rtn&valn&zn&Enn&Runn&_&_&L)];[discriminate E0|].
assert(Cz:code zl=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Runl);exact Cxw).
destruct(YfhM xnl bdn lsn rtn Cz Enn)as(-> &Bit&Tn).
set(c3:=set_locals lsn(dec_clock xnl))in*.
assert(Tc3:Ya c3(strlit "t")tab)by(unfold Ya;rewrite Tn;unfold xnl;lk;exact Ttw).
destruct(YeUc cl zl r hp pos next live0 slots value vall Rdcl Mcl Vcl Poolcl Bal Nx C2 Sbb Al S8 Runl c3 Cz eq_refl eq_refl eq_refl Tc3)as((nlw& -> &Nlb) &pos' &free' &next' &Rd3).
assert(Bit':FLOOKUP(locals c3)(strlit "bit")=Some(ValWord dw))by(rewrite Bit;unfold xnl;lk;exact Dxw).
destruct(YfhI c3 zn tab _ _ _ _ _ _ _ _ _ hp dw valn Rd3 Bit' Runn)as(idx&nodes' &cap' & -> &Ixb&Le&M40&Fit' &Cs0).
change(Yc5(table_arrays_at r))with cap in Le,Nlb,Cs0.
set(xni:=set_var(strlit "ni")(ValWord idx)(set_locals(locals xnl)zn))in L.
apply YeE in L;destruct L as[[E0 _]|[L|(xa&Ea&L)]];[discriminate E0|nostore L|].
destruct(assign_eval _ _ _ _ Ea)as(va&Eva& ->).
assert(Ltni:FLOOKUP(locals xni)(strlit "t")=Some(ValWord tab))by(unfold xni,xnl;lk;exact Ttw).
pose proof(tab_ld xni tab _ va Ltni Eva)as Va;change(memory xni)with(memory zn)in Va;rewrite M40 in Va;subst va.
set(xa:=set_var(strlit "nodes")(Val(Word nodes'))xni)in L.
assert(Ln:FLOOKUP(locals xa)(strlit "nodes")=Some(ValWord nodes'))by(unfold xa;lk;reflexivity).
assert(Lni:FLOOKUP(locals xa)(strlit "ni")=Some(ValWord idx))by(unfold xa,xni;lk;reflexivity).
assert(Lnlf:FLOOKUP(locals xa)(strlit "nl")=Some(ValWord nlw))by(unfold xa,xni,xnl;lk;reflexivity).
assert(Lnn:FLOOKUP(locals xa)(strlit "n")=Some(ValWord nw))by(unfold xa,xni,xnl;lk;exact Lnw).
assert(Lpp:FLOOKUP(locals xa)(strlit "p")=Some(ValWord pw))by(unfold xa,xni,xnl;lk;exact Lpw).
assert(Jn:w2n nw<=cap')by(pose proof(B nw Lvn);lia).
assert(Jp:w2n pw<=cap')by(destruct Lvp as[->|Lv'];[rewrite w2n_n2w;cbn;lia|pose proof(B pw Lv');lia]).
assert(Jl:w2n nlw<=cap')by lia.
assert(Cs:(nodes',cap')=(ns,cap) /\(w2n a+8<=w2n ns \/w2n ns+(cap+1)*32<=w2n a) \/w2n hp<=w2n nodes').
{ destruct Cs0 as[Eq|H];[left;split;[exact Eq|exact(proj1 Ap)]|right;exact H]. }
clear -L Hd D Ln Lni Lnlf Lnn Lpp Ixb Jn Jp Jl Fit' Ah Cs.
apply YeE in L;destruct L as[[E0 _]|[L|(y1&E1&L)]];[discriminate E0|nfin L Ln Lni Ixb D Fit' Ah Cs|].
destruct(YeUt _ _ _ _ E1)as(Q&_&_);rewrite<-Q in Ln,Lni,Lnlf,Lnn,Lpp;clear Q.
apply YeE in L;destruct L as[[E0 _]|[L|(y2&E2&L)]];[discriminate E0|nfin L Ln Lnlf Jl D Fit' Ah Cs|].
destruct(YeUt _ _ _ _ E2)as(Q&_&_);rewrite<-Q in Ln,Lni,Lnlf,Lnn,Lpp;clear Q.
apply YeE in L;destruct L as[[E0 _]|[L|(y3&E3&L)]];[discriminate E0|nfin L Ln Lnn Jn D Fit' Ah Cs|].
destruct(YeUt _ _ _ _ E3)as(Q&_&_);rewrite<-Q in Ln,Lni,Lnlf,Lnn,Lpp;clear Q.
apply YeE in L;destruct L as[[E0 _]|[L|(y4&E4&L)]];[discriminate E0| |].
{ apply YE4 in L;destruct L as[[E0 _]|(w&_&L)];[discriminate E0|];destruct(negb(bool_decide(w=n2w 0))); (apply YeE in L;destruct L as[[E0 _]|[L|(y5&E5&L)]];[discriminate E0|nfin L Ln Lni Ixb D Fit' Ah Cs|];destruct(YeUt _ _ _ _ E5)as(Q&_&_);rewrite<-Q in Ln,Lni;nfin L Ln Lni Ixb D Fit' Ah Cs). }
rewrite<-(kl _ _(strlit "nodes")_ E4 ltac:(vm_compute;reflexivity))in Ln.
rewrite<-(kl _ _(strlit "ni")_ E4 ltac:(vm_compute;reflexivity))in Lni.
rewrite<-(kl _ _(strlit "p")_ E4 ltac:(vm_compute;reflexivity))in Lpp.
apply YeE in L;destruct L as[[E0 _]|[L|(y6&E6&L)]];[discriminate E0| |nostore L].
apply YE4 in L;destruct L as[[E0 _]|(w&_&L)];[discriminate E0|];destruct(negb(bool_decide(w=n2w 0)));[hdr_bad L Hd|].
apply YE4 in L;destruct L as[[E0 _]|(w' &_&L)];[discriminate E0|];destruct(negb(bool_decide(w'=n2w 0)));nfin L Ln Lpp Jp D Fit' Ah Cs.
Qed.
  Example set_shape:shkp(fun d=>negb(hdr_de d))(params(strlit "htab_set"))(Yh guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YfhS:FLOOKUP Yi(strlit "htab_set")=Some(params(strlit "htab_set"),(Yh guestFn_htab_set,One)).
Proof. vm_compute;reflexivity. Qed.
End QbIe.
Module QbIf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QRt QkC QlJ QfT Qaw Qah Qav QG QQ QT QJ QbIK Qce Qa8 Qgm Qau QlD QnJ QbIe QqD QU Qac Qd4.
Open Scope N_scope.
Local Opaque evaluate.
Definition YfhT(p:prog 64):=match p with|DecCall _ _ f _ _=>bool_decide(f=strlit "htab_new")|_=>false end.
Example constructor_heap_checks:forallb(YaF YfhT QkC.writer_family)(functions guestAst)=true/\ forallb(YaF YfhT YjX)(functions guestAst)=true/\ excludes_site YfhT YjX YgB=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YfhU input ctxt s0 k name q s body ls rt rv fin:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(DecCall name One(strlit "htab_new")YfgV q)s ->QJ.entry_call s(strlit "htab_new")YfgV body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return rv),fin) ->exists tab stop,rv=ValWord tab/\sourceBase<=w2n tab/\YyG fin tab stop 20 24.
Proof.
intros D start At Enter Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct constructor_heap_checks as(W&I&B).
destruct(Ydb2 start s YfhT(DecCall name One(strlit "htab_new")YfgV q)M(Yac _ _ _ D)W I eq_refl eq_refl B eq_refl At)as(tab&Ptr&Base&High&Align).
destruct(YfgW _ _ _ _(proj1 Ms)Enter)as(-> &K&Cap).
destruct(Y4J(set_locals ls(dec_clock s))fin tab 20 24 4 rv Ms Ptr Base High Align ltac:(vm_compute;reflexivity)K Cap Run)as(Id&stop&New).
exists tab,stop;auto.
Qed.
Lemma YfhV {F}(s:state 64 F)name key value tab lo b ls rt:mapped s ->sourceBase<=w2n tab ->Ya s name tab ->YQb s lo tab 20 24 ->QJ.entry_call s(strlit "htab_set")[Var Local name;key;value]b ls rt ->exists hp r,YGs(set_locals ls(dec_clock s))hp r.
Proof.
intros M Base Tab New Enter.
destruct(Ydv s _ _ b ls rt _ _ _ 0%nat(strlit "t")(Var Local name) (proj1 M)Enter YfhS eq_refl eq_refl)as(t&_&Arg&T).
change(FLOOKUP(locals s)name=Some(ValWord t))in Arg;rewrite Tab in Arg;injection Arg as<-.
destruct New as(hp&a&Ptr&_&Lim&Contents&_).
exists hp,({|Yq:=tab;Yau:=20;table_lanes:=3;table_arrays_at:=a|}).
split;[exact M|split;[exact T|split;[exact Ptr|split;[exact Lim|]]]].
split;[exact Base|split;[left;left;reflexivity|split;[change(8<=24);lia|]]].
apply(YKU(set_locals ls(dec_clock s))hp tab 20 24 a).
exact(Yf8 s _ hp hp tab 20 24 3 a Contents(N.le_refl _) (Ybbn _(or_introl eq_refl))eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
Qed.
Lemma YfhW {F}(s:state 64 F)name key value tab stop b ls rt:mapped s ->sourceBase<=w2n tab ->Ya s name tab ->YyG s tab stop 20 24 ->QJ.entry_call s(strlit "htab_set")[Var Local name;key;value]b ls rt ->exists hp r,YGs(set_locals ls(dec_clock s))hp r.
Proof.
intros M Base Tab New Enter.
apply(YfhV s name key value tab(n2w 0)b ls rt M Base Tab);[|exact Enter].
apply(created_state s(n2w 0)tab stop 20 24 New).
change(24<=w2n tab);change(2701131776<=w2n tab)in Base;lia.
Qed.
End QbIf.
Module Q2v.
Import Qas.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDs Qau Qa8 Qae Qa0 Qdi QaT Qbl QZ QQ QJ Qab QU QT QN QpS.
Open Scope N_scope.
Import QjQ QdB QFO.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAq Qawd Qawf QVW QVa Qce Qab.
Import Parameters SourceSemantics.
Import QaP Qawi Qfr Qr7 Qg8.
Import QbIK Qlh Qba Qbj QbIL QxB QbL QlA.
Import asm.
Import panLang.
Local Opaque evaluate Yi.
Definition YfhX:prog 64:=match YcA with Dec _ _ _(Dec _ _ _(Dec _ _ _(DecCall _ _ _ _ q)))=>q|_=>Skip end.
Definition Y9z:exp 64:=panLang.Load One(Op Add[Var Global(strlit "ev");Const(n2w 112)]).
Definition YfhY off:exp 64:=panLang.Load One(Op Add[Var Local(strlit "msg");Const(n2w off)]).
Example written_prefix_shape:YcA=Dec(strlit "msg")One Y9z(Dec(strlit "te")One(YfhY 8) (Dec(strlit "benv")One(YfhY 0)(DecCall(strlit "written")One(strlit "htab_new")YfgV YfhX))).
Proof. reflexivity. Qed.
Local Opaque YfhX.
Lemma YfhZ {F} root(start s t:state 64 F)key e q raised ret:reached root start(Dec key One e q)s ->evaluate(Dec key One e q,s)=(YdN raised ret,t) ->exists w u,eval s e=Some(ValWord w) /\reached root start q(set_var key(ValWord w)s) /\ evaluate(q,set_var key(ValWord w)s)=(YdN raised ret,u) /\Yj t=Yj u.
Proof.
intros At E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[x|]eqn:X in E;[|destruct raised;discriminate].
destruct(bool_decide _)eqn:Sh in E;[apply bool_decide_spec in Sh|destruct raised;discriminate].
destruct(YfD x(eq_sym Sh))as(w& ->).
destruct(evaluate(q,_))as[a u]eqn:B in E;injection E as -> <-.
exists w,u;split;[exact X|split;[eapply reached_child;[exact At|apply dec_run;assumption]|auto]].
Qed.
Theorem Yfha {F} root(start s t:state 64 F)raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbI u msg in mapped s ->scan s ->owns fence(w2n first-w2n fence) ->eval s Y9z=Some(ValWord msg) ->reached root start YcA s ->evaluate(YcA,s)=(YdN raised ret,t) ->exists hp stop next last te ben,Yn s hp/\Ya next(strlit "written")hp/\ YyG next hp stop 20 24/\scan next/\reached root start YfhX next/\ evaluate(YfhX,next)=(YdN raised ret,last) /\Yj t=Yj last/\ YfgY s next/\memaddrs next=memaddrs s/\be next=be s/\Yl s msg 8=Word te/\Yl s msg 0=Word ben/\ Ya next(strlit "msg")msg/\Ya next(strlit "te")te/\Ya next(strlit "benv")ben/\ forall a,w2n a+8<=w2n hp \/w2n hp+88<=w2n a ->memory next a=memory s a.
Proof.
intros scan M Gr Own Msg At Run;rewrite written_prefix_shape in At,Run.
destruct(YfhZ _ _ _ _ _ _ _ _ _ At Run)as(m&u&V&At1&R1&F1).
rewrite Msg in V;injection V as<-.
destruct(YfhZ _ _ _ _ _ _ _ _ _ At1 R1)as(te&v&ReadTe&At2&R2&F2).
destruct(YfhZ _ _ _ _ _ _ _ _ _ At2 R2)as(ben&w&ReadBen&At3&R3&F3).
destruct(YJV _ _ _ _ ReadTe)as(m&Local&Te).
unfold Ya in Local;cbn[set_var set_locals locals]in Local;rewrite FLOOKUP_UPDATE in Local;injection Local as<-.
destruct(YJV _ _ _ _ ReadBen)as(m&Local&Ben).
unfold Ya in Local;cbn[set_var set_locals locals]in Local;rewrite !FLOOKUP_UPDATE in Local;injection Local as<-.
match type of R3 with evaluate(_,?x)=_=>set(caller:=x)in*end.
assert(Gc:scan caller)by(exact(Yzi s caller _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns M eq_refl eq_refl eq_refl eq_refl Own Gr)).
destruct(YfgZ root start caller w _ YfhX raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns M Gc Own At3 R3)as(hp&stop&next&last&Ptr&Written&New&G&Vis&End&F4&Names&Loc&Keep).
exists hp,stop,next,last,te,ben;split;[exact Ptr|split;[exact Written|split;[exact New|split;[exact G|split;[exact Vis|split;[exact End|]]]]]].
split;[now rewrite F1,F2,F3,F4|split;[exact Names|]].
pose proof(YbJ _ _ _ _ Vis)as Dom;pose proof(YbJ _ _ _ _ At)as D0.
pose proof(reached_byte_order _ _ _ _ Vis)as Byte;pose proof(reached_byte_order _ _ _ _ At)as B0.
split;[congruence|split;[congruence|split;[exact Te|split;[exact Ben|]]]].
repeat split;try exact Keep;unfold Ya;rewrite Loc by discriminate;unfold caller;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Q2v.
Module QbIg.
Import Qas.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDs Qau Qa8 Qae Qa0 Qdi QaT Qbl QZ QQ QJ Qab QU Qad QT QN QpS.
Open Scope N_scope.
Import QjQ QdB QFO.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAq Qawd Qawf QVW QVa Qce Qab.
Import Parameters SourceSemantics.
Import QaP Qawi Qfr Qr7 Qg8.
Import QbIK QAp QlW Qlh QbIL QxB QbL.
Import asm.
Import panLang.
Import Qa5 Q2v QbIJ Qao Qhr Qgl QaD.
Local Opaque evaluate Yi.
Definition sender_read:exp 64:=panLang.Load One(Op Add[Var Local(strlit "te");Const(n2w 0)]).
Definition Yfhb:prog 64:=match YfhX with Seq _ q=>q|_=>Skip end.
Example written_first_site:YfhX=Seq(YfgS sender_read)Yfhb.
Proof. reflexivity. Qed.
Local Opaque Yfhb.
Local Example setter_safe:evm_safe_callee 12(strlit "htab_set")=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yfhc {F}(s t:state 64 F)e q raised ret:code s=Yi ->evaluate(Seq(YfgS e)q,s)=(YdN raised ret,t) ->exists u,evaluate(YfgS e,s)=(None,u) /\evaluate(q,u)=(YdN raised ret,t).
Proof.
intros C E;destruct raised;[|exact(YaE(YfgS e)q s t ret eq_refl E)].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(YfgS e,s))as[[r|]u]eqn:B;[|exists u;auto].
injection E as ->_;exfalso;exact(YbOD _ _ _(Yn2 12 _ setter_safe)s u ret C B).
Qed.
Theorem Yfhd {F} root(start s t:state 64 F)raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbI u msg in mapped s ->scan s ->owns fence(w2n first-w2n fence) ->eval s Y9z=Some(ValWord msg) ->reached root start YcA s ->evaluate(YcA,s)=(YdN raised ret,t) ->exists tab stop next last te ben,Yn s tab/\Yn next stop/\aligned 3 stop/\w2n tab+88<=w2n stop<=w2n Yy/\ Ya next(strlit "written")tab/\YH3 next stop tab 20 24(Ywl YBh tab 24) /\scan next/\ reached root start Yfhb next/\evaluate(Yfhb,next)=(YdN raised ret,last) /\Yj t=Yj last/\ YfgY s next/\Yl s msg 8=Word te/\Yl s msg 0=Word ben/\ Ya next(strlit "msg")msg/\Ya next(strlit "te")te/\Ya next(strlit "benv")ben/\ forall a,w2n a+8<=w2n tab \/w2n stop<=w2n a ->memory next a=memory s a.
Proof.
intros scan M Gr Own Rd Root Run.
destruct(Yfha root start s t raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns M Gr Own Rd Root Run)as(tab&stop&gate&last&te&ben&H&Written&New&G&Vis&Tail&Frame&Names&D&B&Tv&Bv&Lm&Lt&Lb&Keep).
assert(Mg:mapped gate).
{ split;[|rewrite D;exact(proj2 M)].
pose proof(YlT _ _ _ _ Vis)as V;pose proof(YlT _ _ _ _ Root)as R;pose proof(proj1 M);congruence. }
rewrite written_first_site in Vis,Tail.
destruct(Yfhc _ _ _ _ _ _(proj1 Mg)Tail)as(next&Insert&End).
destruct(YfgT _ _ _ _ _ Mg Written New Insert)as(Gl&Loc&Ptr&Ready&Kept).
pose proof New as(Hp&Al&Size&_).
destruct(evaluate_invariants _ _ _ _ Insert)as(D1&_&B1&_).
assert(Old:forall a,w2n a+8<=w2n tab \/w2n stop<=w2n a ->memory next a=memory s a).
{ intros a Out;rewrite Kept by exact Out;apply Keep;lia. }
assert(Scan:scan next).
{ refine(Yen6 s next _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns tab stop 48 ltac:(lia)ltac:(lia)ltac:(lia)M(proj1 Gr)(proj2 Gr)Own H Ptr Al ltac:(lia)_(eq_trans D1 D) (eq_trans B1 B)_).
- intros k InK;rewrite Gl;exact(Names k InK).
- intros;apply Old;tauto. }
exists tab,stop,next,last,te,ben;split;[exact H|split;[exact Ptr|split;[exact Al|split;[exact Size|]]]].
assert(Vn:reached root start Yfhb next)by(eapply reached_child;[exact Vis|apply seq_right_run;exact Insert]).
assert(NamesEnd:YfgY s next)by(intros key I;rewrite Gl;exact(Names key I)).
unfold Ya in*;rewrite Loc;exact(conj Written(conj Ready(conj Scan(conj Vn(conj End(conj Frame(conj NamesEnd(conj Tv(conj Bv(conj Lm(conj Lt(conj Lb Old)))))))))))).
Qed.
End QbIg.
