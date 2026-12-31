From Candidate Require Import ProofBatch0000 ProofBatch0007 ProofBatch0002 ProofBatch0006 ProofBatch0054 ProofBatch0047 ProofBatch0057 ProofBatch0013 ProofBatch0003 ProofBatch0028 ProofBatch0021 ProofBatch0012 ProofBatch0039 ProofBatch0056 ProofBatch0011 ProofBatch0024 ProofBatch0022 ProofBatch0070 ProofBatch0078 ProofBatch0055 ProofBatch0018 ProofBatch0023 ProofBatch0118 ProofBatch0076 ProofBatch0074 ProofBatch0067 ProofBatch0025 ProofBatch0045 ProofBatch0035 ProofBatch0046 ProofBatch0077 ProofBatch0053 ProofBatch0010 ProofBatch0034 ProofBatch0026 ProofBatch0029 ProofBatch0036 ProofBatch0001 ProofBatch0066 ProofBatch0040 ProofBatch0091 ProofBatch0092 ProofBatch0080 ProofBatch0065 ProofBatch0075 ProofBatch0004 ProofBatch0083 ProofBatch0085 ProofBatch0087 ProofBatch0063 ProofBatch0104 ProofBatch0081 ProofBatch0082 ProofBatch0088 ProofBatch0014 ProofBatch0059 ProofBatch0044 ProofBatch0049 ProofBatch0038 ProofBatch0032 ProofBatch0005 ProofBatch0111 ProofBatch0068 ProofBatch0060 ProofBatch0020 ProofBatch0052 ProofBatch0061 ProofBatch0106 ProofBatch0069 ProofBatch0051 ProofBatch0050 ProofBatch0073 ProofBatch0041 ProofBatch0037 ProofBatch0042 ProofBatch0043 ProofBatch0117 ProofBatch0072 ProofBatch0095 ProofBatch0064 ProofBatch0058 ProofBatch0090 ProofBatch0084 ProofBatch0089 ProofBatch0062 ProofBatch0008 ProofBatch0009 ProofBatch0017 ProofBatch0019 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0071 ProofBatch0079 ProofBatch0086 ProofBatch0116 ProofBatch0101 ProofBatch0102 ProofBatch0093 ProofBatch0113 ProofBatch0098 ProofBatch0099 ProofBatch0096 ProofBatch0094 ProofBatch0097 ProofBatch0105.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require Parameters SourceSemantics SubmissionModel NatE Challenge Observations SourceAllocation.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list rich_list.
From Stdlib Require List Relations ZArith Ascii Lia.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
From Galette.cakeml.compiler.backend Require wordLang.
Module QcHR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ QU Qao QZ QaG Qadb Qam QaM QaH QaP QaD QJ Qf2.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qadd Qae Qac.
Import Qavt Qavv Qps QFg Qdj Qade Qadc ProtectedGlobal QcF Qai QG Qab Qbs.
Lemma Yhow {F}(s t:state 64 F)child msg bank err rv a:mapped s ->YH child ->YE s child ->Ya s(strlit "msg")msg ->Ya s(strlit "prep_reservoir")bank ->Ya s(strlit "perr")err ->w2n a<scratchStart ->(a=(msg+n2w 48)%w ->memory s a=Word bank) ->evaluate(Yyr,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M Fr Ev Msg Bank Err Low Same Run.
change(evaluate(Seq(Store(increment(strlit "msg")(n2w 48))(Var Local(strlit "prep_reservoir"))) (Seq(Store(YfK(strlit "ev")200)(Const(n2w 0)))(Seq YdCE(Seq YdCF YdCI))),s)= (Some(panSem.Return rv),t))in Run.
lazymatch type of Run with evaluate(Seq ?a ?b,?st)=_=>destruct(YaE a b st t rv eq_refl Run)as(u&First&Next)end.
lazymatch type of Next with evaluate(Seq ?a ?b,?st)=_=>destruct(YaE a b st t rv eq_refl Next)as(y&Second&Rest)end.
lazymatch type of Rest with evaluate(Seq ?a ?b,?st)=_=>destruct(YaE a b st t rv eq_refl Rest)as(z&Refill&End)end.
lazymatch type of End with evaluate(Seq ?a ?b,?st)=_=>destruct(YaE a b st t rv eq_refl End)as(last&Halt&Restore)end.
destruct(Ybl _ _ _ _ First)as(Lu&Gu),(Ybl _ _ _ _ Second)as(Ly&Gy).
assert(Eu:YE u child)by(unfold YE;rewrite Gu;exact Ev).
assert(Ey:YE y child)by(unfold YE;rewrite Gy;exact Eu).
destruct(YbS _ _ _ _ _ _(Ybh s _ msg(n2w 48)Msg) (Bank:eval s(Var Local(strlit "prep_reservoir"))=Some(ValWord bank))First)as(_&Written&Wu).
destruct(YbS _ _ _ _ _ _(YdJ u _ child 200 Eu) (eq_refl:eval u(Const(n2w 0))=Some(ValWord(n2w 0)))Second)as(_&_&Wy).
pose proof(YI _ _ _ _ First M)as Mu;pose proof(YI _ _ _ _ Second Mu)as My.
destruct(YeEM y z child a My Fr Ey Low Refill)as(Lz&Ez&Wz).
assert(Er:Ya z(strlit "perr")err)by(unfold Ya;rewrite Lz,Ly,Lu;exact Err).
pose proof(YeEN z last child err a(YI _ _ _ _ Refill My)Fr Ez Er Low Halt)as H.
rewrite(YbkG YdCI last a(proj1(YI _ _ _ _ Halt(YI _ _ _ _ Refill My))) (fun _=>false)(fun _ _=>false)(fun _=>false)ltac:(intros f vs b ls rt Bad;discriminate Bad)ltac:(intros p Bad;discriminate Bad)ltac:(intros x e Bad;discriminate Bad)YdCI eq_refl _ _ _(reached_root _ _)Restore Logic.I).
rewrite H,Wz,Wy by(apply(heap_away_child child a Fr Low);lia).
destruct(classic(a=(msg+n2w 48)%w))as[->|Diff];[rewrite Written;now rewrite Same|apply Wu;exact Diff].
Qed.
Theorem Yhox {F}(start h t:state 64 F)lower child msg bank rv:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start YkN h ->lower<=clock h ->YH child ->YE h child ->Ya h(strlit "msg")msg ->YBb h ->Ya h(strlit "prep_reservoir")bank ->Yj h msg 48=Word bank ->evaluate(YkN,h)=(Some(panSem.Return rv),t) -> (forall k,List.In k Yy1 ->FLOOKUP(globals t)k=FLOOKUP(globals h)k) /\ forall a,w2n a<scratchStart ->memory t a=memory h a.
Proof.
intros M B U P At Time Fr Ev Msg Snap Bank Cell Run.
split;[exact(proj1(YeER start h t lower child msg rv Yy1 registered_handler_keys_checked M B U P At Time Fr Ev Msg Snap Run))|].
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(YdCC h t _ Run)as(err&Err).
destruct(YdCB h t _ Run)as(Site&End);rewrite(proj2 cleanup_order)in End.
destruct(YaE journal_call Yyr h t _ eq_refl End)as(u&Call&Rest).
destruct(YdCL h u(proj1 Mh)Snap Call)as(Frame&Names).
pose proof(f_equal(@memory _ _)Frame:memory u=memory h)as Mem.
intros a Low;rewrite<-Mem;apply(Yhow u t child msg bank err rv a(YI _ _ _ _ Call Mh)Fr).
- change(YE(Yl u)child);now rewrite Frame.
- unfold Ya;now rewrite Names.
- unfold Ya;now rewrite Names.
- unfold Ya;now rewrite Names.
- exact Low.
- intros ->;now rewrite Mem.
- exact Rest.
Qed.
Theorem Yhoy {F}(start h t:state 64 F)lower child msg bank rv bs pl rows n bo arr tx log buf ws dir floor fence first owns packet bytes:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start YkN h ->lower<=clock h ->YH child ->YE h child ->Ya h(strlit "msg")msg ->YBb h ->Ya h(strlit "prep_reservoir")bank ->Yj h msg 48=Word bank ->evaluate(YkN,h)=(Some(panSem.Return rv),t) ->owns packet bytes ->w2n msg+176<=w2n packet ->YbB h bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->YbB t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\ forall a,w2n a+8<=w2n packet ->memory t a=memory h a.
Proof.
intros M B U P At Time Fr Ev Msg Snap Bank Cell Run O Room Reg.
destruct(Yhox start h t lower child msg bank rv M B U P At Time Fr Ev Msg Snap Bank Cell Run)as(Keys&Words).
pose proof(proj1 Reg)as(hp&os&fs&ws0&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(Fits _ _ O)as Bound.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Heap:table_heap_frame h t hp hp).
{ constructor;[exact Ptr|unfold Yn;rewrite Keys by(now left);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros a End;apply Words;change(w2n hp<=scratchStart)in Max;lia. }
split;[apply(Yhp h t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp(path_mapped _ _ _ _ M At)Reg O Room Heap);apply Keys;cbn;tauto|].
intros a End;apply Words;change(w2n hp<=scratchStart)in Max;lia.
Qed.
End QcHR.
Module QcHS.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import QJ QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qhl QU ProtectedGlobal Qbc.
Import Qli QbJ QDc Qbt Qc2 Qhk QNP QZ QaK Qab QKA QkV.
Local Example create_arm_exits:never_normal create_arm=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yhoz {F} raised root(start en t:state 64 F)child msg ret:reached root start YaL en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yao en child 112 msg ->Yj en msg 24=Word(n2w 0) ->evaluate(YaL,en)=(YdK raised ret,t) ->exists s last,reached root start create_arm s/\Ya s(strlit "msg")msg/\ Yl s=Yl en/\Yl t=Yl last/\ evaluate(create_arm,s)=(YdK raised ret,last).
Proof.
intros At Ev(Dom&Link)Zero Run.
rewrite dispatch_reads_message in At,Run.
destruct(Yd69 raised _ _ _ _ _ _ _ Run)as(v&last&Read&Tail&Exit).
rewrite(Ye1 en child 112 msg Ev Dom Link)in Read;injection Read as<-.
set(s:=set_var(strlit "msg")(ValWord msg)en)in*.
assert(M:Ya s(strlit "msg")msg)by(unfold s;apply YaT).
assert(R:reached root start YbR9 s).
{ eapply reached_child;[exact At|apply dec_run;[exact(Ye1 en child 112 msg Ev Dom Link)|reflexivity]]. }
rewrite recipient_prefix in Tail,R.
assert(One:forall w,eval s YMO=Some(ValWord w) ->w=n2w 1).
{ intros w G;change(eval s(Cmp Equal Y1D(panLang.Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval s Y1D)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(YJJ s _ 24 v V)as(m&Ptr&T);unfold Ya in Ptr,M;rewrite M in Ptr;injection Ptr as<-.
change(Yj en msg 24=Word v)in T;rewrite Zero in T;injection T as<-.
change(Some(ValWord(n2w 1))=Some(ValWord w))in G;now injection G. }
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval s YMO)as[[[w]| |]|]eqn:G;try(destruct raised;discriminate Tail).
specialize(One w eq_refl);subst w.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Tail.
exists s,last;split.
- eapply reached_child;[eapply reached_child;[exact R|apply seq_left_run]|].
exact(branch_run YMO create_arm panLang.Skip s(n2w 1)G).
- split;[exact M|split;[reflexivity|split;[subst t;reflexivity|]]].
destruct(evaluate(create_arm,s))as[[res|]z]eqn:E.
+now inversion Tail.
+exact(False_rect _(Ydx3 _ create_arm_exits _ _ E)).
Qed.
Import Qoo Qbw.
Import extra.
Definition Y2M:=match create_arm with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Local Example read_binding:create_arm=DecCall(strlit "pre")One(strlit "get_pre_state_account")[Yd2C]Y2M.
Proof. reflexivity. Qed.
Local Example pre_lookup:FLOOKUP Yi(strlit "get_pre_state_account")=Some([(strlit "addr",One)],(Yh guestFn_get_pre_state_account,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque create_arm Y2M Yh.
Theorem Yhp0 {F} raised root(start s t:state 64 F)msg key ret:reached root start create_arm s ->code s=Yi ->Ya s(strlit "msg")msg ->Yj s msg 32=Word key ->evaluate(create_arm,s)=(YdK raised ret,t) ->exists en fin v post last,reached root start(Yh guestFn_get_pre_state_account)en/\ Ya en(strlit "addr")key/\Yl en=Yl s/\ evaluate(Yh guestFn_get_pre_state_account,en)=(Some(panSem.Return v),fin) /\ reached root start Y2M post/\Yl post=Yl fin/\ evaluate(Y2M,post)=(YdK raised ret,last) /\Yl t=Yl last.
Proof.
rewrite read_binding;intros At C M K Run.
destruct(Yd68 raised _ _ _ _ _ _ _ _ _ _ C(Yin(strlit "get_pre_state_account")eq_refl)At Run)as(vs&b&ls&rt&v&fin&last&Args&Lookup&In&Read&Post&Tail&Exit).
rewrite C in Lookup;destruct(Yd8 _ _ _ _ _ _ _ _ pre_lookup Lookup)as(w& -> &Addr& ->).
change(match eval s Yd2C with Some a=>Some[a]|None=>None end=Some[ValWord w])in Args.
destruct(eval s Yd2C)as[a|]eqn:E;[injection Args as ->|discriminate].
destruct(YJJ s _ 32 w E)as(m&L&Cell).
unfold Ya in M,L;rewrite M in L;injection L as<-;rewrite K in Cell;injection Cell as<-.
do 5 eexists;split;[exact In|split;[exact Addr|split;[reflexivity|split;[exact Read|split;[exact Post|split;[reflexivity|split;[exact Tail|exact Exit]]]]]]].
Qed.
End QcHS.
Module QcHT.
Import QZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaG Qao Qad Qbs Qae QJ QQ QN QT QFK Qvy.
Import QbRB Qaj Qbf Qac Qbm ProtectedGlobal QhF Qa2 QcK.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_create_finish).
Import QU Qdu.
Import extra.
Local Opaque evaluate Yi.
Import QcHS QkV Qoo QbRE.
Section Caught.
Context {F:Type}(P:state 64 F->Prop)(child:word 64).
Hypothesis Fr:YH child.
Hypothesis Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,Yn x hp/\aligned 3 hp/\w2n hp<=w2n Yy.
Hypothesis Transfer:forall x y hp,mapped x ->table_heap_frame x y hp hp ->FLOOKUP(globals y)(strlit "bal_accounts")=FLOOKUP(globals x)(strlit "bal_accounts") ->FLOOKUP(globals y)(strlit "bal_idx_accts")=FLOOKUP(globals x)(strlit "bal_idx_accts") ->(forall a,Yg6I child a ->memory y a=memory x a) ->P x ->P y.
Let live(x:state 64 F):=P x/\YE x child.
Definition Yhp1:=match Y2M with DecCall _ _ _ _ tail=>tail|_=>panLang.Skip end.
Local Example emptiness_binding:Y2M=DecCall(strlit "e")One(strlit "acct_is_empty")[Var Local(strlit "pre")]Yhp1.
Proof. reflexivity. Qed.
Local Example fee_tail_checked:Ye9(arithmetic_read_only(arithmetic_reader 5))YpT Yhp1=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yhp2 raised(s t:state 64 F)ret:mapped s ->live s ->evaluate(Y2M,s)=(YdK raised ret,t) ->P t.
Proof.
rewrite emptiness_binding;intros M(Ps&Ev)E.
destruct(Yd68 raised _ _ _ _ _ _ _ _ _ _(proj1 M) (Yin(strlit "acct_is_empty")eq_refl) (reached_root _ _)E)as(vs&b&ls&rt&v&fin&last&Args&Lookup&In&Read&Post&Tail&Exit).
rewrite(proj1 M)in Lookup.
pose proof(Yb2 5(strlit "acct_is_empty")eq_refl _ _ _ _ Lookup(set_locals ls(dec_clock s))_ _(proj1 M)Read)as Same.
destruct(evaluate_invariants _ _ _ _ Read)as(D&_&Bt&_).
assert(Flow:YaZ(YdK raised ret))by(destruct raised;[reflexivity|exact I]).
lazymatch type of Tail with evaluate(_,?post)=_=>set(u:=post)in*end.
assert(U:mapped u)by exact(YI _ _ _ _ Read M).
assert(L:live u).
{ split;[apply(Move s u M Same D Bt Ps)|unfold YE;rewrite(f_equal snd Same:globals u=globals s);exact Ev]. }
destruct(Yg6J P child Fr Move Heap Transfer _ fee_tail_checked u _ last U L Tail Flow)as(Pl&_).
assert(Ml:mapped last)by exact(YI _ _ _ _ Tail U).
apply(Move last t Ml);[exact(f_equal(@Yx F)Exit)|exact(f_equal(@memaddrs 64 F)Exit)|exact(f_equal(@be 64 F)Exit)|exact Pl].
Qed.
Import QaK Qab Qhk QZ.
Local Example pre_read_active:call_global_check(strlit "ev")(enabled(YGl(strlit "ev")))(Yh guestFn_get_pre_state_account)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yhp3 raised(s t:state 64 F)msg key ret:mapped s ->YE s child ->Yao s child 112 msg ->Yj s msg 24=Word(n2w 0) ->Yj s msg 32=Word key ->evaluate(YaL,s)=(YdK raised ret,t) ->P s -> (forall en fin v,reached YaL s(Yh guestFn_get_pre_state_account)en ->Ya en(strlit "addr")key ->evaluate(Yh guestFn_get_pre_state_account,en)=(Some(panSem.Return v),fin) ->P en ->P fin) ->P t.
Proof.
intros M Ev Link Zero Key Run Ps Read.
assert(Frame:forall u v:state 64 F,mapped u ->Yl v=Yl u ->P u ->P v).
{ intros u v Mu E;exact(Move u v Mu(f_equal(@Yx F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)). }
destruct(Yhoz raised _ _ s t child msg ret(reached_root _ _)Ev Link Zero Run)as(arm&end1&To&Name&Fa&Fend&Body).
pose proof(path_mapped _ _ _ _ M To)as Ma.
assert(Ka:Yj arm msg 32=Word key)by(exact(eq_trans(f_equal(fun x=>Yj x msg 32)Fa)Key)).
destruct(Yhp0 raised _ _ arm end1 msg key ret To(proj1 Ma)Name Ka Body)as(en&fin&v&post&last&At&Addr&EnFrame&Ex&Post&Pf&Tail&Last).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(YI _ _ _ _ Ex Me)as Mf.
pose proof(path_mapped _ _ _ _ M Post)as Mp;pose proof(YI _ _ _ _ Tail Mp)as Ml.
assert(Active:YE post child).
{ unfold YE in*.
etransitivity;[exact(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))Pf)|].
etransitivity;[exact(YbP _ _(@YnB F _)_ pre_read_active en fin _(proj1 Me)Ex)|].
exact(eq_trans(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))(eq_trans EnFrame Fa))Ev). }
assert(Ppost:P post)by(exact(Frame fin post Mf Pf(Read en fin v At Addr Ex(Frame s en M(eq_trans EnFrame Fa)Ps)))).
exact(Frame last t Ml(eq_trans Fend Last)(Yhp2 raised post last ret Mp(conj Ppost Active)Tail)).
Qed.
End Caught.
End QcHT.
Module QcHU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaG QbRE QcGq QbRB QZ QcGn QcF QjV Qai QBb QQ QG Qae QJ Qaj Qab Qac QY QaW QcK Qbs QT QN Qao Qad.
Open Scope N_scope.
Import QaW QBb Q7y QjA QcF QT QG QQ QJ Qac Qae Qar Qat QaC QbS.
Open Scope N_scope.
Import SourceSemantics.
Import Qai Qd2 Qan QY Qad.
Import panProps.
Import Qah.
Import finite_map.
Import string.
Import mlstring.
Import QdZ Qbs.
Import panLang.
Import Qdu Qaj QaK.
Import Q7y.
Local Abbreviation pre_getter:=(Yh guestFn_get_pre_state_account).
Import QcH6 QcP Qaa QcGu QcHT QaK QkV QxD Qdj QcHJ Q5v QbC Qjt Qjd QbRE QkA Qa6.
Local Opaque evaluate Yi guestAst Yh.
Theorem Yhp4 input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word 64->Prop)en mid val key raised fr te cursor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let reg:=fun s=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower Ya0 en msg packet ->reached QG.entry_call start Ya0 en ->evaluate(Ya0,en)=(YdK raised val,mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (forall a,watch a ->exists b len,owns b len/\YA b len a) ->YH fr ->scratchStart<=w2n cursor<w2n fr ->Yhu en fr cursor ->Yek(w2n cursor)(globals en) ->YE en fr ->Yao en fr 112 msg ->Yj en msg 8=Word te ->Yj en te 152=Word(n2w 0) ->Yj en msg 24=Word(n2w 0) ->Yj en msg 32=Word key ->Yca 20 owns key ->reg en ->commit_rows en tx fence ->reg mid/\(forall a,watch a ->memory mid a=memory en a) /\Yj mid fr 112=Word msg/\commit_rows mid tx fence/\Yhu mid fr cursor/\forall a,YetJ fr a ->memory mid a=memory en a.
Proof.
intros D start reg U Pa Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Record Span Logs Order Ev Link Env NoAuth Zero Key Query Init Rows.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
pose proof(Sub _ _(or_intror(conj eq_refl eq_refl)))as Owned.
set(high:=fun a:word 64=>a=(fr+n2w 112)%w \/(w2n cursor<w2n a/\Ydxi fr a) \/YetJ fr a).
assert(Fit:w2n fr+280<=dimword 64).
{ destruct Record as(_&Top&_);change(w2n fr+280<=2965299200)in Top;change(dimword 64)with 18446744073709551616;lia. }
assert(HighRange:forall a,high a ->w2n cursor<=w2n a).
{ intros a[->|[[A _]|(i&In& ->)]];[rewrite Yo by lia;lia|lia|].
assert(i<=232)by(destruct In as[<-|[<-|[<-|[]]]];lia);rewrite Yo by lia;lia. }
assert(Apart:forall a,high a ->Yg6I fr a).
{ intros a[->|[[_ Loc]|(j&J& ->)]];[exact(YZM fr Record)| |].
2:{ intros i I E;destruct J as[<-|[<-|[<-|[]]]],I as[<-|[<-|[<-|[<-|[]]]]];apply(f_equal w2n)in E;rewrite !Yo in E by lia;lia. }
intros i I E;subst a;destruct Loc as[L|E].
- destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo in L by lia;lia.
- apply(f_equal w2n)in E;destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yo in E by lia;lia. }
set(P:=fun s=>reg s/\(forall a,watch a ->memory s a=memory en a) /\(forall a,high a ->memory s a=memory en a) /\commit_rows s tx fence).
assert(Before:forall a,watch a ->w2n a+8<=w2n packet)by(exact(fun a W=>proj2(Range a W))).
assert(Same:forall s t,Yl t=Yl s ->P s ->P t).
{ intros s t E(R&W&L&Rows0);split;[exact(Ygs s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
split;[intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A))|split;[intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(L a A))|change(commit_rows(Yl t)tx fence);now rewrite E]]. }
assert(Heap:forall s,P s ->exists h,Yn s h/\alignment.aligned 3 h/\w2n h<=w2n Yy).
{ intros s((G&_) &_);destruct G as(h&old&fresh&warm&Ptr&Al&Max&_);exists h;auto. }
assert(Transfer:forall s t h,mapped s ->table_heap_frame s t h h ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->(forall a,Yg6I fr a ->memory t a=memory s a) ->P s ->P t).
{ intros s t h Ms Fr A I Cell(R&W&L&Rows0);split;[exact(Yhp s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr A I)|].
split;[|split;[intros a Ha;exact(eq_trans(Cell a(Apart a Ha))(L a Ha))|]].
2:{ refine(YP8 s t bs tx msg fence first owns h h(proj1 R)_ Fr Rows0).
apply Sub;left;left;left;unfold Ybz;right;right;right;right;right;auto. }
pose proof(proj1 R)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(table_heap_before _ _ _ _ Fr)as Eq;pose proof(eq_trans(eq_sym Ptr)Eq)as Ident;injection Ident as<-.
intros a K;rewrite(table_older_words _ _ _ _ Fr);[exact(W a K)|pose proof(Before a K);pose proof(Fits packet(w2n stop-w2n packet)Owned);lia]. }
assert(Move:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E Dom B Ps;destruct(Heap _ Ps)as(h&Ptr&Al&Max).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
apply(Transfer s t h Ms);[constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact B|intros a _;now rewrite Mem]|now rewrite Gl|now rewrite Gl|intros a _;now rewrite Mem|exact Ps]. }
destruct(YRl raised en mid fr msg te val(proj1 M)Ev(proj1 Link)(proj2 Link)Env NoAuth Run)as(site&last&v&To&Frame&Body&Exit).
pose proof(path_mapped _ _ _ _ M To)as Ms;pose proof(YI _ _ _ _ Body Ms)as Ml.
enough(Pmid:P mid).
{ destruct Pmid as(R&W&H&C);split;[exact R|split;[exact W|split;[|split;[exact C|split]]]].
- exact(eq_trans(H _(or_introl eq_refl))(proj2 Link)).
- apply(Ydxj en mid fr cursor Record Logs);intros a A Loc;exact(H a(or_intror(or_introl(conj A Loc)))).
- intros a A;exact(H a(or_intror(or_intror A))). }
apply(Same last mid Exit).
refine(Yhp3 P fr Record Move Heap Transfer raised site last msg key v Ms(eq_trans(f_equal(fun z=>FLOOKUP(globals z)(strlit "ev"))Frame)Ev)_(eq_trans(f_equal(fun z=>Yj z msg 24)Frame)Zero)(eq_trans(f_equal(fun z=>Yj z msg 32)Frame)Key)Body(Same en site Frame(conj Init(conj(fun _ _=>eq_refl)(conj(fun _ _=>eq_refl)Rows))))_).
- destruct Link as(Dom&L);split;[rewrite(proj2 Ms);now rewrite<-(proj2 M)|exact(eq_trans(f_equal(fun z=>Yj z fr 112)Frame)L)].
- intros x fin v0 Earlier Addr Read(Rx&W&Cellx&RowsX).
pose proof(reached_trans _ _ _ _ _ _ To Earlier)as Nested.
assert(O:wrapper_packet_origin start lower pre_getter x msg packet).
{ destruct Origin as(o&ls&ret&V&E&Ex&C&N&Hp&Earlier0);exists o,ls,ret.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier0 Nested))))))). }
pose proof(YaP _ _ _ _ Nested)as T;rewrite Run,Read in T;cbn[snd]in T.
pose proof(registered_account_read_updates pre_getter(or_intror eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch x fin v0 key D U Pa Nib Sponge Bl Arr Floor O(reached_trans _ _ _ _ _ _ Root Nested)Read ltac:(lia)Room Range Sub Covered Addr Query)as Updates.
destruct(regular_account_read pre_getter input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch x fin v0(or_intror(or_intror eq_refl))ProofBatch0118.QcGu.pre_getter_checked D U Pa Nib Sponge Bl O(reached_trans _ _ _ _ _ _ Root Nested)Read ltac:(lia)Room Before Sub(ex_intro _ key(conj Addr Query))Updates Rx RowsX)as(RowsF&Rf&Keep).
split;[exact Rf|split;[exact(fun a A=>eq_trans(Keep a A)(W a A))|split;[|exact RowsF]]].
intros a A;transitivity(memory x a);[|exact(Cellx a A)].
pose proof(HighRange a A)as High.
exact(creation_pre_read_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en x fin v0 key a(w2n cursor)D U Pa Nib Sponge Bl Arr Floor O Root Nested Order High ltac:(lia)Read ltac:(lia)Room Sub Addr Query Rx).
Qed.
End QcHU.
Module QcHV.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ Qaf QaI QG Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QU QhK QfQ QbJ Qdc QaN.
Import SourceSemantics Parameters.
Import Qfx QNp Qfp Qjd Qao QbK QG QQ Qac Qah QbN Qaa QCX.
Import extra.
Theorem Yhp5 input ctxt s0 k after child rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaA after ->opened_child_layout after child ->FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) ->Yhu after child(rec+n2w 103)%w.
Proof.
intros D start At(Record&Active&other&Current&Gap)Cur.
rewrite Cur in Current;injection Current as<-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YkQ _ _ _ _ _(proj2(proj2 preparation_origins)) (proj1 M)At eq_refl)as(x&Open&Call).
pose proof(YJ _ _(proj1 M)_ _ Open)as Cx.
change(child_run root_open x YPI after)in Call.
unfold root_open in Call;inversion Call;subst.
- exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Cx Ybpx L)as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _,Run:evaluate(_,?en)=(Some(panSem.Return _),?z) |- _=>set(entry:=en)in*;rename E into Enter;rename Run into Body end.
pose proof Enter as(vs&Args&Lookup&_).
pose proof(Yak _ _ _ _ _ _ _ _ _ Cx Ybpx Lookup)as ->.
assert(Visit:reached QG.entry_call start YfJ entry)by(eapply reached_child;[exact Open|unfold root_open;eapply bound_run;exact Enter]).
destruct(YeQ input ctxt s0 k _ _ entry(strlit "ev")D Visit ltac:(cbn;auto))as(parent&Parent).
pose proof(YeQ input ctxt s0 k _ _ entry(strlit "cur_cont")D Visit ltac:(cbn;auto))as Cont.
cbn[extra.OPT_MMAP eval loc]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[msg|]eqn:Arg in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Lookup;rewrite Cx,Ybpx in Lookup.
destruct(_&&_)%bool eqn:Sh in Lookup;[injection Lookup as L _|discriminate Lookup].
apply andb_true_iff in Sh as(_&S);apply bool_decide_spec in S;inversion S as[|a a' b b' Shape Rest];subst.
destruct(YfC msg(eq_sym Shape))as[m ->].
assert(Kind:Ya entry(strlit "kind")(n2w 0))by(reflexivity).
assert(Msg:Ya entry(strlit "msg")m)by(reflexivity).
destruct(YcNL entry _ parent(n2w 0)m _(path_mapped _ _ _ _ M Visit)Parent Cont Kind Msg Body)as(c&r&Ret&Ac&Cr&Bound&Cells&Fresh&Order).
cbn[set_var set_locals globals]in Active,Cur;rewrite Active in Ac;injection Ac as<-;rewrite Cur in Cr;injection Cr as<-.
apply Ydxg;[exact Fresh|].
intros l data H B;pose proof(Order l data H B);rewrite Yo by(pose proof(w2n_lt child);lia);lia.
Qed.
End QcHV.
Module QcHW.
Import QaA Qap Qb6N QcH5 QcH9 Qa3 QgC QbCw Qvm QcHA QkA QaEu QcP Qdw QaE QjK QbFr QcHP QcHR.
Import QaW Qaw QhF ProtectedGlobal Qa2.
Import QTW Qwi Qcc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ Qab QY QQ Qfp Qek Qfx QaI QjA QaC QbS Qat Qae QZ Qac Qaa Qbs QfD Qai QbV Qah QT QN QU QaT Qau QlZ QcF.
Open Scope N_scope.
Import panLang.
Import QbKS QOH QcGr QjQ QaN QcW QdR QaG Qlf QdZ QcK Qar Qdj QFg QcHU Qd2 Qan Qat Qbn.
Local Opaque evaluate Yi guestAst.
Import Q5v QcHJ QbC QcHV Qjt Qjd QND Qbo7 QRV Qef Q2c QbB9 Qb6J.
Section Child.
Context {F:Type}(entry start:state 64 F)(lower:N) (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64) (owns:word 64->N->Prop)(watch:word 64->Prop).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation reg s:=(YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition Yhp6:=forall s ls rt fr mid,caller_path(YoR(strlit "process_message"))Yfn s creation_body entry ->reached creation_body entry Yfn s ->QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Ycl ls rt ->let call:=set_locals ls(dec_clock s)in Ya call(strlit "msg")msg ->evaluate(Ycl,call)=(Some(panSem.Return(ValWord fr)),mid) ->lower<=clock mid ->reg call ->(forall a,watch a ->memory call a=memory entry a) ->forall after last hp,table_heap_frame call after hp hp ->wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord fr)),last) ->lower<=clock last -> (exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")fr ->Ya after(strlit "msg")msg ->opened_child_layout after fr ->YmR after fr ->Yj after fr 112=panSem.Word msg ->Ydq after fr msg ->reg after ->commit_rows after tx fence ->Yj after msg 24=Word(n2w 0) ->(exists key,Yj after msg 32=Word key/\Yca 20 owns key) ->(forall a,watch a ->memory after a=memory entry a) -> (forall p u r z,Y51 after p u fr r ->reached YaA after p u ->evaluate(p,u)=(r,z) ->lower<=clock z ->p<>Ya0 ->Yj u msg 104=Word(n2w 0) ->p=driver ->~YAT u ->~YBy u ->Yf6m u fr ->Yj u fr 16=Word(n2w 0) ->Ynu owns u ->Yhoc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch u lower).
End Child.
Import QcH2 QcHE.
Theorem Yhp7 input ctxt s0 k lower entry bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->wrapper_packet_origin start lower creation_body entry msg packet ->reached QG.entry_call start creation_body entry ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop -> (forall a,watch a ->w2n a+8<=w2n packet) ->(forall a,watch a ->exists b len,owns b len/\YA b len a) ->Yh6 start pl ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor -> (forall a,watch a ->w2n pl<=w2n a) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->watch(msg+n2w 24)%w ->watch(msg+n2w 32)%w ->Yj entry msg 24=Word(n2w 0) -> (exists key,Yj entry msg 32=Word key/\Yca 20 owns key) ->watch(msg+n2w 16)%w ->(exists sender,Yj entry msg 16=Word sender/\Yca 20 owns sender) ->watch(msg+n2w 48)%w ->Yhn8 entry msg fence ->(forall a,YSs msg fence a ->watch a) -> (forall a,watch a ->~(w2n log<=w2n a<w2n log+YP)) ->YbV bs tx log bo arr floor ->YbC entry log -> (forall s,caller_path(YoR(strlit "process_message"))Yfn s creation_body entry ->lower<=clock s ->commit_rows s tx fence) ->Yho2 entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch ->Yhp6 entry start lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch ->Yhni entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch.
Proof.
intros D start U P Origin Root Owned Room Span Before Cover Digit Nib Sponge Bl Arr Floor Low Includes W24 W32 Zero(key&K&Query)W16(sender&SCell&SQ)W48 Env0 WatchEnv Away Geo Journal Rows Replay Sites s ls rt fr mid Path At Enter call Name Ev Time R Cells.
pose proof(YbI creation_body entry Yfn s _ _ Ycl ls rt At ltac:(split;reflexivity)Enter)as Inside.
assert(OriginCall:wrapper_packet_origin start lower Ycl call msg packet).
{ destruct Origin as(site&ls0&ret&V&E&Ex&C&N&Hp&Earlier);exists site,ls0,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Inside))))))). }
set(wide:=Yai owns packet stop).
assert(Down:forall b len,wide b len ->owns b len)by(intros b len[B|[-> ->]];assumption).
assert(Lift:forall x:state 64 HostMemory.HostMemory,YbB x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) <->YbB x bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet)).
{ intros x;split;intros(G&Cat);split;try exact Cat.
- exact(YdZ x bs tx msg fence first owns wide Down G).
- exact(YdZ x bs tx msg fence first wide owns(fun b len O=>or_introl O)G). }
assert(Below:forall h,Yn call h ->forall a,watch a ->w2n a+8<=w2n h).
{ intros h H a W;pose proof(proj1 R)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-;pose proof(Fits _ _ Owned);pose proof(Before a W);lia. }
enough(Broad:YbB mid bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\forall a,watch a ->memory mid a=memory call a)by(exact(conj(proj2(Lift mid)(proj1 Broad))(proj2 Broad))).
refine(Yfmp input ctxt s0 k lower bo arr pl rows n bs ws D U P call mid fr msg tx log buf dir floor fence first packet stop owns watch OriginCall(reached_trans _ _ _ _ _ _ Root Inside)Ev Time Name Room Span Below(proj1(Lift call)R)_).
intros after last h OpenPath Frame Names Oa Ra Run Cut Cur Child Msg Layout Cap Link Handle _ _ Init.
assert(Wa:forall a,watch a ->memory after a=memory entry a).
{ intros a A;rewrite(table_older_words _ _ _ _ Frame);[exact(Cells a A)|exact(Below h(table_heap_before _ _ _ _ Frame)a A)]. }
assert(AtCall:commit_rows call tx fence).
{ change(commit_rows s tx fence);apply(Rows s Path).
pose proof(evaluate_clock _ _ _ _ Ev);change(clock mid<=clock s-1)in H;lia. }
assert(AfterRows:commit_rows after tx fence).
{ refine(YP8 call after bs tx msg fence first owns h h(proj1 R)_ Frame AtCall).
apply Includes;left;left;left;unfold Ybz;right;right;right;right;right;auto. }
pose proof(Sites s ls rt fr mid Path At Enter Name Ev Time R Cells after last h Frame Oa Ra Run Cut Cur Child Msg Layout Cap Link Handle(proj2(Lift after)Init)AfterRows ltac:(unfold Yj;rewrite(Wa _ W24);exact Zero)ltac:(exists key;split;[unfold Yj;rewrite(Wa _ W32);exact K|exact Query])Wa)as Writers.
pose proof Cur as(rootRec&RootCur&RootLow&_).
pose proof Layout as(RootRecord&_&sameRec&RootKey&RootGap).
rewrite RootCur in RootKey;injection RootKey as<-.
set(cursor:=(rootRec+n2w 103)%w).
assert(Address:w2n cursor=w2n rootRec+103)by(unfold cursor;rewrite Yo by(pose proof(w2n_lt fr);lia);reflexivity).
set(Seed:=fun st:state 64 HostMemory.HostMemory=>commit_rows st tx fence/\FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rootRec) /\Yhu st fr cursor/\Yg1 st fr/\Yj st fr 16=Word(n2w 0)).
assert(InitialStack:Yg1 after fr/\Yj after fr 16=Word(n2w 0)).
{ destruct(Ycn _ _ _ U P)as(U1&P1).
destruct(Ydez input ctxt s0 k lower after D U1 P1(reached_trans _ _ _ _ _ _ Ra(Yrf after))ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))as(other&rec0&_&_&_&Named0&_&_&Stack0).
unfold YE in Named0;rewrite(proj1(proj2 Layout))in Named0;injection Named0 as<-;split;[exact Stack0|].
exact(YhoL input ctxt s0 k after fr D(reached_trans _ _ _ _ _ _ Ra(Yrf after)) (proj1(proj2 Layout))). }
assert(InitialSeed:Seed after)by(exact(conj AfterRows(conj RootCur(conj(Yhp5 input ctxt s0 k after fr rootRec D Ra Layout RootCur)InitialStack)))).
refine(Yfmx True Seed input ctxt s0 k lower bo arr pl rows n bs ws D U P after last fr msg tx log buf dir floor fence first packet stop owns watch Oa Ra Run Cut Cur Child Msg Layout Cap Link Handle Room Span Init InitialSeed _ _ _ _ _ _ _).
- intros x y E Rx;change(Seed(Yl y));now rewrite E.
- intros x y hp Reg Frame0(Gl&Cells0) (Qx&NameX&LogsX&StackX&HeightX);split.
+refine(YP8 x y bs tx msg fence first owns hp hp(proj1(proj2(Lift x)Reg))_ Frame0 Qx).
apply Includes;left;left;left;unfold Ybz;right;right;right;right;right;auto.
+split;[now rewrite Gl|split;[|split;[exact(Yf96 x y fr rootRec RootRecord RootGap StackX Gl(Cells0 rootRec NameX))|]]].
2:{ rewrite<-HeightX;apply(Cells0 rootRec NameX).
pose proof(proj2(YetK fr rootRec _ RootRecord RootGap(ex_intro _ 16(conj(or_intror(or_introl eq_refl))eq_refl))))as Above.
intro Same;rewrite Same,Yo in Above by(pose proof(w2n_lt fr);lia);lia. }
apply(Yuq x y fr cursor RootRecord LogsX).
intros a Later;apply(Cells0 rootRec NameX);intro Equal;subst a;rewrite Yo in Later by(pose proof(w2n_lt fr);lia);lia.
- intros st(_&_&_&S)_;exact S.
- intros st ptr(_&NamedRec&Fresh&_)_ H;rewrite NamedRec in H;injection H as<-.
replace(w2n rootRec+104)with(w2n cursor+1)by lia;exact(YfBa st fr cursor ltac:(lia)Fresh).
- intros a A;destruct(Cover a A)as(b&len&O&Fit);exists b,len;exact(conj(or_introl O)Fit).
- intros p u r z Kind To Ex Tmath AtWords StartLink StartRows Placed G.
destruct(classic(p=Ya0))as[->|Remaining].
+destruct(Yhn5 entry after msg fence(proj1 Env0) (fun a W=>Wa a(WatchEnv a W)))as(_&_&Env&Empty).
destruct Kind as[(_&Eq&raised&v& ->)|([Bad|(Bad&_)] &_)];try discriminate Bad.
pose proof(f_equal fst Eq:memory u=memory after)as Mem;pose proof(f_equal snd Eq:globals u=globals after)as Gl.
assert(Ru:reached QG.entry_call start Ya0 u)by(exact(reached_trans _ _ _ _ _ _ Ra To)).
assert(Ou:wrapper_packet_origin start lower Ya0 u msg packet).
{ destruct Oa as(site&ls0&ret0&V&E&Ex0&C&N&Hp&Earlier);exists site,ls0,ret0.
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier To))))))). }
pose proof(path_mapped _ _ _ _(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D):mapped start)Ru)as Mu.
destruct Layout as(Record&Active&rec&NameRec&GapRec).
destruct(YF6 start u(evaluate_decls_functions _ guestAst s0 D)Ru)as(_&current&NameCur&fp&sp&Fp&Sp&Bound).
rewrite Gl,NameRec in NameCur;injection NameCur as<-.
rewrite RootCur in NameRec;injection NameRec as<-.
destruct(StartRows(or_introl eq_refl))as(RowsU&NameU&FreshU&StackU&HeightU).
assert(NameZ:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rootRec)).
{ rewrite(YbP _ _(@YnB _ _)_(proj2 depth_frame_keys)u z _(proj1 Mu)Ex);exact NameU. }
assert(Order:Yek(w2n cursor)(globals u))by(exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]).
enough(B:YbB z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\(forall a,watch a ->memory z a=memory u a) /\Yj z fr 112=Word msg/\commit_rows z tx fence/\Yhu z fr cursor/\forall a,YetJ fr a ->memory z a=memory u a).
{ destruct B as(Rz&W&L&Qz&LogsZ&Fields).
pose proof(Yf97 u z fr raised v(proj1 Mu)StackU Ex Fields)as StackZ.
refine(conj(conj(proj1(Lift z)Rz)W)(conj(fun _ _=>L)(conj(fun _=>conj Qz(conj NameZ(conj LogsZ(conj StackZ(eq_trans(Fields _(ex_intro _ 16(conj(or_intror(or_introl eq_refl))eq_refl)))HeightU)))))_)));intros _ Bad;discriminate Bad. }
refine(Yhp4 input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch u z v key raised fr fence cursor D U P Nib Sponge Bl Arr Floor Ou Ru Ex Tmath Room(fun a W=>conj(Low a W)(Before a W))Includes Cover Record ltac:(lia)FreshU Order _ _ _ _ _ _ Query(proj2(Lift u)G)RowsU).
*unfold YE;now rewrite Gl.
*split;[exact(Ycm u fr 112 Mu Record ltac:(lia)eq_refl)|unfold Yj in*;now rewrite Mem].
*unfold Yj in*;now rewrite Mem.
*unfold Yj in*;now rewrite Mem.
*unfold Yj;rewrite Mem,(Wa _ W24);exact Zero.
*unfold Yj;rewrite Mem,(Wa _ W32);exact K.
+assert(Code:Yj u msg 104=Word(n2w 0)).
{ unfold Yj;pose proof(WatchEnv _(or_intror(or_intror eq_refl)))as Seen.
rewrite(AtWords _ Seen),(Wa _ Seen);exact(proj2 Env0). }
pose proof(Writers p u r z Kind To Ex Tmath Remaining Code)as SitesAt.
destruct(bool_decide(p=driver))eqn:IsDriver.
*apply bool_decide_spec in IsDriver;subst p.
destruct Kind as[(Wrong&_)|(_&v& ->)];[contradiction|].
pose proof(path_mapped _ _ _ _(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D):mapped start) (reached_trans _ _ _ _ _ _ Ra To))as Mu.
assert(Restore:YhoS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch driver u lower).
{ intros q args x body ls0 rt0 out fin Hit.
exact(Yho3 entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch(path_mapped _ _ _ _(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D):mapped start)Root)Includes Room Cover Replay q args x body ls0 rt0 out fin(reached_trans _ _ _ _ _ _ Inside(reached_trans _ _ _ _ _ _ OpenPath(reached_trans _ _ _ _ _ _ To Hit)))). }
destruct(Placed I eq_refl)as(StackHead&LogsHead&Height&ActiveHead&HeadLink).
assert(TargetOwned:Ynu owns u).
{ intros ev0 A;unfold YE in A,ActiveHead;rewrite ActiveHead in A;injection A as<-.
exists msg,key;split;[|split;[exact HeadLink|split;[|exact Query]]].
- pose proof(proj1(proj2(Lift u)G))as(hp0&os&fs&warm&Ptr0&Al0&Max0&BL&TL&MF&Fst&Limit&BG&TG&Block&Tx&Warm&Gr&ND&Bounds).
destruct(Bounds _ _ Owned)as(_&_&Top);change(w2n hp0<=scratchStart)in Max0;lia.
- unfold Yj;rewrite(AtWords _ W32),(Wa _ W32);exact K. }
assert(Effect:YbB z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\forall a,watch a ->memory z a=memory u a).
{ destruct(classic(YAT u))as[Stopped|ActiveRoot].
- exact(Yev4 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ owns watch u z v Mu Owned Room Stopped Ex(proj2(Lift u)G)).
- destruct(classic(YBy u))as[Matched|Different].
+destruct(YaD YF driver u)as(cost&Work).
exact(proj2(YhoA u z v cost bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ owns watch Mu Matched Owned Room Before Ex Work(proj2(Lift u)G))).
+exact(Yhod bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch start u z v lower(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D):mapped start) (reached_trans _ _ _ _ _ _ Ra To)Mu Owned Room Before Ex Tmath(fun en fin rv=>YfJK input ctxt s0 k en fin pl rv D Digit) (Includes _ _(or_introl(YkT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)))Bl Floor Arr Low(fun en fin val target ev0 rec0 origin Hit=>YhoK input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch YaA after D U P Nib Sponge Bl Arr Floor Oa Ra Room(fun x X=>conj(Low x X)(Before x X))Includes Cover en fin val target ev0 rec0 origin(reached_trans _ _ _ _ _ _ To Hit))TargetOwned ltac:(intros ev0 A;unfold YE in A,ActiveHead;rewrite ActiveHead in A;injection A as<-;unfold Ybk;rewrite Height;reflexivity)StackHead Restore(SitesAt eq_refl ActiveRoot Different LogsHead Height TargetOwned) (proj2(Lift u)G)). }
destruct Effect as(Gr&W).
split;[exact(conj(proj1(Lift z)Gr)W)|split;[intros _ SiteEq;discriminate SiteEq|split;[intros SiteEq;discriminate SiteEq|intros _ SiteEq;discriminate SiteEq]]].
*destruct Kind as[(Wrong&_)|([Wrong|(-> &NQ&Active&Fr&Empty&rec&Cur0&Low0&Gap)] &v& ->)].
-- contradiction.
-- subst p;rewrite(proj2(bool_decide_spec _)eq_refl)in IsDriver;discriminate.
-- pose proof(path_mapped _ _ _ _(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D):mapped start) (reached_trans _ _ _ _ _ _ Ra To))as Mu.
assert(Ou:wrapper_packet_origin start lower(Yh guestFn_frame_start)u msg packet).
{ destruct Oa as(site&ls0&rt0&V&E&Ex0&C&N&Hp&Earlier);exists site,ls0,rt0.
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier To))))))). }
assert(J:forall x,reached(Yh guestFn_frame_start)u(Yh guestFn_move_ether)x ->YbC x log).
{ intros x Visit;refine(Ymv creation_body entry _ x log(proj1(path_mapped _ _ _ _(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D):mapped start)Root))ltac:(split;reflexivity)_ Journal).
exact(reached_trans _ _ _ _ _ _ Inside(reached_trans _ _ _ _ _ _ OpenPath(reached_trans _ _ _ _ _ _ To Visit))). }
assert(Target:Yj u msg 32=Word key)by(unfold Yj;rewrite(AtWords _ W32),(Wa _ W32);exact K).
assert(SenderU:QOj.YNx u bs tx msg fence first).
{ exists sender,owns;split;[unfold Yj;rewrite(AtWords _ W16),(Wa _ W16);exact SCell|exact(conj SQ(proj1(proj2(Lift u)G)))]. }
destruct(StartRows(or_intror eq_refl))as(ReadyU&CurU&LogsU&_).
assert(StartLogs:exists ptr,FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord ptr) /\scratchStart<=w2n(ptr+n2w 103)%w/\w2n ptr+104<=w2n fr/\Yhu u fr(ptr+n2w 103)%w).
{ exists rootRec;split;[exact CurU|split;[change(scratchStart<=w2n cursor);lia|exact(conj RootGap LogsU)]]. }
pose proof(Yhou input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch u fr D U P Nib Sponge Bl Arr Floor Ou(reached_trans _ _ _ _ _ _ Ra To)Room(fun a W=>conj(Low a W)(Before a W))Includes Cover(ex_intro _ key(conj Target Query))Active Fr(StartLink I eq_refl)Away Geo J StartLogs ReadyU SenderU)as Actions.
set(seen:=fun a=>watch a \/YfZR fr a).
assert(ActionsFields:YfZU bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns seen u lower).
{ intros en V Fm T0 R0 q f args x b ls0 sh o t Pick H Hq E Run0 Flow Time0 Rx.
destruct(Actions en V Fm T0 R0 q f args x b ls0 sh o t Pick H Hq E Run0 Flow Time0 Rx)as((Rt&Keep) &Logs).
split;[|exact Logs];split;[exact Rt|intros a[Aw|Field];apply Keep;[exact(or_introl Aw)|right;exact(proj2(YfZS fr rec a Fr Gap Field))]]. }
assert(SeedStart:Y2l u fr(w2n rec+104)).
{ rewrite Cur0 in CurU;injection CurU as Erec;subst rec.
replace(w2n rootRec+104)with(w2n cursor+1)by lia;exact(YfBa u fr cursor ltac:(lia)LogsU). }
destruct(YfZV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns seen True u z fr rec v lower Mu Owned Room ltac:(intros a[Old|Field];[exact(or_introl(Before a Old))|exact(or_intror Field)])Active Fr Empty Cur0 Low0 Gap(or_intror(conj(or_introl(WatchEnv _(or_intror(or_intror eq_refl))))(conj Code(conj(StartLink I eq_refl)ActionsFields))))Ex Tmath(proj2(Lift u)G) (fun _=>SeedStart))as(Gr&W&Vec).
split;[exact(conj(proj1(Lift z)Gr)(fun a A=>W a(or_introl A)))|split;[intros _ SiteEq;discriminate SiteEq|split;[intros SiteEq;discriminate SiteEq|intros _ _;split;[intros a Field;exact(W a(or_intror Field))|intros ptr Found;rewrite Cur0 in Found;injection Found as<-;exact(Vec I)]]]].
- intros depth finish v handler done Dp E Rv Reach Same L Snap(bank&Bank&SavedCell)Kept Ex G.
assert(Md:mapped depth)by(exact(path_mapped _ _ _ _(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D):mapped start)(reached_trans _ _ _ _ _ _ Ra Dp))).
destruct(Yhn5 entry after msg fence(proj1 Env0) (fun a W=>Wa a(WatchEnv a W)))as(MsgCap&_&Env&Empty).
pose proof(f_equal fst E:memory depth=memory after)as Mem.
pose proof(f_equal snd E:globals depth=globals after)as Gl.
pose proof(proj1 Layout)as Rec.
assert(Fields:Yd4 fr)by(apply Ylw;rewrite<-(proj2 Md);apply(Ycm depth fr _ Md Rec);[lia|reflexivity|lia|reflexivity]).
assert(Match:YBb handler).
{ apply Snap;rewrite<-Gl;refine(Yd7g depth finish fr msg fence _ Md _ Rec Fields _ MsgCap _ _ Rv _); [rewrite Gl;exact(proj1(proj2 Layout))|unfold Yj;now rewrite Mem|unfold Yj;now rewrite Mem|unfold Yj;now rewrite Mem|reflexivity]. }
assert(Active:YE handler fr).
{ unfold YE;rewrite(f_equal(@globals _ _)Same:globals handler=globals finish).
rewrite(YbP _ _(@YnB _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)Rv),Gl.
exact(proj1(proj2 Layout)). }
assert(Hmsg:Ya handler(strlit "msg")msg)by(unfold Ya;now rewrite L).
pose proof(proj2(Lift handler)G)as LocalReg.
assert(Cell:Yj handler msg 48=Word bank).
{ unfold Yj in*;rewrite(Kept _ W48);exact SavedCell. }
destruct(Ycn _ _ _ U P)as(U1&P1).
destruct(Yhoy start handler done lower fr msg bank(ValWord fr)bs pl rows n bo arr tx log buf ws dir floor fence first owns packet(w2n stop-w2n packet) (conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)) (Yab _ _ _ D)U1 P1(reached_trans _ _ _ _ _ _ Ra Reach)ltac:(pose proof(YaP _ _ _ _ Reach)as Tdone;rewrite Run,Ex in Tdone;cbn[snd]in Tdone;pose proof(evaluate_clock _ _ _ _ Ex);lia)Rec Active Hmsg Match Bank Cell Ex Owned Room LocalReg)as(Final&Words).
split;[exact(proj1(Lift done)Final)|intros a W;exact(Words a(Before a W))].
Qed.
End QcHW.
Module QcHX.
Import Base.
Import words.
Import panSem.
Import QZ QdZ QaQ.
Import QOj Q70 QjQ.
Lemma Yhp8 {F}(s:state 64 F)bs tx msg fence first(owns extra:word 64->N->Prop)key:let current:=fun b len=>owns b len \/extra b len in YZ s bs tx msg fence first current ->Yca 20 current key ->YNx s bs tx msg fence first ->exists(both:word 64->N->Prop)sender,let wide:=fun b len=>owns b len \/both b len in YZ s bs tx msg fence first wide/\Yca 20 wide key/\ Yj s msg 16=Word sender/\Yca 20 wide sender.
Proof.
intros current Tables(Fit&Cover) (sender&region&Cell& (SFit&SCover) &SGroup).
exists(fun b len=>extra b len \/region b len),sender;cbv zeta.
split.
- refine(YdZ s bs tx msg fence first _ _ _(Yrg s bs tx msg fence first current region Tables SGroup)).
unfold current;tauto.
- split;[split;[exact Fit|]|split;[exact Cell|split;[exact SFit|]]].
+intros a W;destruct(Cover a W)as(b&len&R&C);exists b,len;unfold current in R;tauto.
+intros a W;destruct(SCover a W)as(b&len&R&C);exists b,len;tauto.
Qed.
End QcHX.
Module QC2.
Import QRW QgC QTW QaQ QdZ QcGu QcH2 QcGw Qab Qdw QNh QaE QcGq QcGt QcGp QcH3 Q5v Qb4F QbRB Qaj.
Import panLang.
Import QcH4 QcHW QPz Qaa QZ.
Import string.
Import mlstring.
Import QU QcGs.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QcGr QaW QBb QbK Qaw Qb4E Q7y QSP QjA QcF QT QG QQ QJ Qaf Qac Qar Qat QaC QbS.
Open Scope N_scope.
Section Updates.
Context {F:Type}(start:state 64 F)(lower:N) (bo arr pl rows n bs ws:word 64).
Definition Yhp9 msg tx log buf dir floor fence first base(watch:word 64->Prop):=forall en mid val packet stop,let child:=Yh guestFn_process_create_message in let owns:=Yai base packet stop in let registered:=fun s=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in wrapper_packet_origin start lower child en msg packet ->reached QG.entry_call start child en ->evaluate(child,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->(forall a,watch a ->w2n a+8<=w2n packet) ->Ya en(strlit "msg")msg ->Yj en msg 24=Word(n2w 0) ->Yhn8 en msg fence ->YhnF en bs tx msg fence first owns ->registered en ->forall key(extra:word 64->N->Prop),let protected:=fun b len=>owns b len \/extra b len in Yj en msg 32=Word key ->YZ en bs tx msg fence first protected ->Yca 20 protected key ->let seen:=fun a=>watch a \/a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YSs msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w in Yho4 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen(Yhp6 en start lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen).
End Updates.
Import SourceSemantics.
Import Qb3r Qb3q Qai Qd2 Qan QaQ Qg5 Qhu QY QU.
Import panProps.
Import QER Qb3p Qah QjQ QOj QT9 QcHX.
Definition YDj {F}(s:state 64 F)bs tx log msg fence first owns:=YhnF s bs tx msg fence first owns/\YbC s log/\Yhn8 s msg fence/\Yj s msg 24=Word(n2w 0) /\Yx9 s msg/\YNx s bs tx msg fence first.
Lemma YhpA {F}(s t:state 64 F)bs tx log msg fence first owns:Yl t=Yl s ->YDj s bs tx log msg fence first owns ->YDj t bs tx log msg fence first owns.
Proof.
intros E(Rows&J&Env&Z&Loc&Sender);split;[exact(YhnG s t bs tx msg fence first owns E Rows)|].
split;[change(YbC(Yl t)log);now rewrite E|].
split;[apply(Yhn9 s t msg fence Env);intros;now rewrite(f_equal(@memory 64 F)E:memory t=memory s)|].
split;[unfold Yj in*;now rewrite(f_equal(@memory 64 F)E:memory t=memory s)|split;[|exact(Yhn4 s t bs tx msg fence first E Sender)]].
apply(YI0 s t msg);[unfold Yj;now rewrite(f_equal(@memory 64 F)E:memory t=memory s)|exact Loc].
Qed.
Import QHe Qay.
Theorem YhpB input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yh6 start pl ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->(forall a,watch a ->w2n pl<=w2n a) -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) -> (forall a,watch a ->exists b len,base b len/\YA b len a) ->YbV bs tx log bo arr floor ->(forall a,watch a ->~(w2n log<=w2n a<w2n log+YP)) ->w2n(YD bs)+52<=w2n arr+128 -> (forall a,watch a ->w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) ->Yhp9 start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch ->YepX start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch(fun en packet stop=>Y20 en bs tx msg fence first(Yai base packet stop) /\YvW en tx fence/\YbC en log/\Yhn8 en msg fence/\Yj en msg 24=Word(n2w 0) /\Yx9 en msg/\YNx en bs tx msg fence first) (fun st packet stop=>YDj st bs tx log msg fence first(Yai base packet stop)).
Proof.
intros D start U P Digit Nib Sponge Bl Arr Floor Low Included Covered Bounds Away KeyEnd Scratch Sources en mid child val packet stop owns registered[[-> ((KeyRegion&Target) &InitialStorage&InitialNames&Env&Zero&Loc&SenderSeed)]|(-> &Named&Seed&Names&Env&Zero&Loc&SenderSeed)]Origin Root Run Time Room Fit Before Init.
- assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct KeyRegion as(key&previous&Addr&Gr0&Q0).
destruct(Yhp8 en bs tx msg fence first owns previous key Gr0 Q0 SenderSeed)as(extra&sender&Gr&Operand&SenderCell&SenderQuery).
set(wide:=fun b len=>owns b len \/extra b len).
set(seen:=fun a=>watch a \/a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YSs msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w).
pose proof Gr as(h0&os0&fs0&ws0&Ptr0&_&_&Bt&Tf&Fm&Mf&_).
assert(BoundTarget:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite Yo by(pose proof(w2n_lt packet);lia);reflexivity).
assert(BoundRecipient:w2n(msg+n2w 24)%w=w2n msg+24)by(rewrite Yo by(pose proof(w2n_lt packet);lia);reflexivity).
assert(FieldSpan:forall a,a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YSs msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w ->w2n fence<=w2n a/\w2n a+8<=w2n msg+176).
{ intros a[->|[->|[Field|[->| ->]]]];[lia|lia|exact(Yhn7 en msg fence a(proj1 Env)Field)|rewrite Yo by(pose proof(w2n_lt packet);lia);lia|rewrite Yo by(pose proof(w2n_lt packet);lia);lia]. }
assert(BeforeSeen:forall a,seen a ->w2n a+8<=w2n packet)by(intros a[W|Fields];[exact(Before a W)|pose proof(FieldSpan a Fields);lia]).
assert(LowSeen:forall a,seen a ->w2n pl<=w2n a)by(intros a[W|Fields];[exact(Low a W)|pose proof(FieldSpan a Fields);lia]).
assert(Broad:YvW mid tx fence/\YbB mid bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\ forall a,seen a ->memory mid a=memory en a).
{ refine(deployable_storage_return input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen en mid val D U P Nib Sponge Bl Origin Root Run Time Room BeforeSeen _(ex_intro _ key(conj Addr Operand))_(conj Gr(proj2 Init))InitialStorage).
{ intros b len[B|B];left;[left;now apply Included|now right]. }
split.
{ apply(Yeox en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen(path_mapped _ _ _ _ M Root)).
- intros b len[B|B];left;[left;now apply Included|now right].
- intros a[W|Fields].
+destruct(Covered a W)as(b&len&R&C);exists b,len;split;[left;now left|exact C].
+exists fence,(w2n first-w2n fence);split;[left;left;apply Included;right;auto|pose proof(FieldSpan a Fields);unfold YA;lia].
- exact(ex_intro _ key(conj Addr Operand)). }
intros body x z v Kind At Ev Cut Reg.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower _ en msg packet body x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(YJ _ _(proj1 M)_ _ To)as C.
split.
+exact(account_witness_mode false body input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v wide Kind ltac:(left;left;apply Included;left;left;right;right;right;right;right;auto)D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
+destruct(proj1 Reg)as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
intros a W;pose proof(LowSeen a W);pose proof(BeforeSeen a W);pose proof(Fits packet(w2n stop-w2n packet)(or_introl(or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
*apply(YkD x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
*apply(YEA x z a v C);[|exact Ev].
apply(YEQ input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
}
destruct Broad as(AfterStorage& (Final&Cat) &Keep);split.
{ intros _;split.
2:{ split;[|split;[apply(Yhn9 en mid msg fence Env);intros a W;exact(Keep a(or_intror(or_intror(or_intror(or_introl W)))))|split;[unfold Yj;rewrite(Keep _(or_intror(or_intror(or_introl eq_refl))));exact Zero|split;[exact(YI0 en mid msg(Keep _(or_intror(or_introl eq_refl)))Loc)|];exists sender,wide;split;[unfold Yj;rewrite(Keep _(or_intror(or_intror(or_intror(or_intror(or_intror eq_refl))))));exact SenderCell|exact(conj SenderQuery Final)]]]]. exact(Yepa(Yh guestFn_account_deployable)en mid _ log(proj1(path_mapped _ _ _ _ M Root))ltac:(split;reflexivity)Run InitialNames). }
split;[exact AfterStorage|exists key,extra;split;[|exact(conj Final Operand)]].
unfold Yj;rewrite(Keep _(or_intror(or_introl eq_refl)));exact(Target key Addr). }
split;[split;[|exact Cat]|intros a W;exact(Keep a(or_introl W))].
exact(YdZ mid bs tx msg fence first wide owns(fun b len R=>or_introl R)Final).
- destruct(proj2 Seed)as(target&previous&TargetCell&Gr0&Q0).
destruct(Yhp8 en bs tx msg fence first owns previous target Gr0 Q0 SenderSeed)as(YLA&sender&TargetTables&TargetQuery&SenderCell&SenderQuery).
set(protected:=fun b len=>owns b len \/YLA b len).
set(seen:=fun a=>watch a \/a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YSs msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w).
pose proof(Sources en mid val packet stop Origin Root Run Time Room Fit Before Named Zero Env Seed Init target YLA TargetCell TargetTables TargetQuery)as Published.
assert(Protect:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->protected b len).
{ intros b len[B|I];left;[left;now apply Included|now right]. }
pose proof TargetTables as(h0&os0&fs0&ws0&Ptr0&_&_&Bt&Tf&Fm&Mf&_).
assert(BoundTarget:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite Yo by(pose proof(w2n_lt packet);lia);reflexivity).
assert(BoundRecipient:w2n(msg+n2w 24)%w=w2n msg+24)by(rewrite Yo by(pose proof(w2n_lt packet);lia);reflexivity).
assert(FieldSpan:forall a,a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YSs msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w ->w2n fence<=w2n a/\w2n a+8<=w2n msg+176).
{ intros a[->|[->|[Field|[->| ->]]]];[lia|lia|exact(Yhn7 en msg fence a(proj1 Env)Field)|rewrite Yo by(pose proof(w2n_lt packet);lia);lia|rewrite Yo by(pose proof(w2n_lt packet);lia);lia]. }
assert(BeforeSeen:forall a,seen a ->w2n a+8<=w2n packet)by(intros a[W|Fields];[exact(Before a W)|pose proof(FieldSpan a Fields);lia]).
assert(LowSeen:forall a,seen a ->w2n pl<=w2n a)by(intros a[W|Fields];[exact(Low a W)|pose proof(FieldSpan a Fields);lia]).
assert(AwaySeen:forall a,seen a ->~(w2n log<=w2n a<w2n log+YP)).
{ intros a[W|Fields];[exact(Away a W)|pose proof(FieldSpan a Fields)as FieldRange;destruct Bounds as(_&H&BoArr&ArrTx&_);lia]. }
assert(Saved:forall a,seen a ->exists b len,protected b len/\YA b len a).
{ intros a[A|Fields].
- destruct(Covered a A)as(b&len&R&C);exists b,len;exact(conj(or_introl(or_introl R))C).
- exists fence,(w2n first-w2n fence);split;[apply Protect;left;right;auto|pose proof(FieldSpan a Fields);unfold YA;lia]. }
assert(BroadKey:YhnA en bs tx msg fence first protected).
{ exists target,(fun _ _=>False);split;[exact TargetCell|split].
- apply(YdZ en bs tx msg fence first protected _);[intros b len[O|[]];exact O|exact TargetTables].
- destruct TargetQuery as(FitK&Words);split;[exact FitK|].
intros a W;destruct(Words a W)as(b&len&O&C);exists b,len;exact(conj(or_introl O)C). }
split;[intro Wrong;discriminate Wrong|].
enough(Broad:YbB mid bs pl rows n bo arr tx log buf ws dir floor msg fence first protected packet(w2n stop-w2n packet) /\forall a,seen a ->memory mid a=memory en a).
{ destruct Broad as((Gr&Cat) &W);split;[split;[|exact Cat]|intros a K;exact(W a(or_introl K))].
exact(YdZ mid bs tx msg fence first protected owns(fun b len O=>or_introl O)Gr). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Nonce:Yhnf en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen(fun st=>commit_rows st tx fence)).
{ intros nonce fin v key extra wide NAt NEv NEnd Key Query Nr Cold;split.
2:{ intros u z value Visit Arg R C Ev.
pose proof(reached_trans _ _ _ _ _ _ NAt Visit)as Path.
destruct(Ymv(Yh guestFn_process_create_message)en _ u log(proj1(path_mapped _ _ _ _ M Root))ltac:(split;reflexivity)Path Names)as(J&Cap).
destruct Bounds as(Lo&End&Hi&Tx&Lim).
pose proof(proj1 R)as(h&os&fs&warmRows&Ptr&_).
assert(Ready:commit_rows u tx fence).
{ split;[exact(proj1 C)|exists h;exact(conj Ptr(YPX u bs tx msg fence first wide fence h(proj1 R)Ptr(proj2 C)))]. }
refine(Yfq9 u z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen key value(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Path))(Arg key Key)Query _ Room _ AwaySeen Lo ltac:(lia)ltac:(lia)ltac:(lia)J Cap R Ready Ev).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b&len&Rb&FitB);exists b,len;exact(conj(or_introl Rb)FitB). }
intros getter z value GAt Arg R ColdG Ev.
pose proof(reached_trans _ _ _ _ _ _ NAt GAt)as Path.
pose proof(YaP _ _ _ _ GAt)as T;rewrite NEv,Ev in T;cbn[snd]in T.
refine(nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen getter z value key D U P Nib Sponge Bl Arr Floor _(reached_trans _ _ _ _ _ _ Root Path)Ev ltac:(lia)Room(fun a W=>conj(LowSeen a W)(BeforeSeen a W))_ _(Arg key Key)Query R ColdG).
- destruct Origin as(site&ls&ret&V&E&Ex&C&N&Hp&Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Path))))))).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b&len&Rb&C);exists b,len;exact(conj(or_introl Rb)C). }
set(reg:=fun st:state 64 HostMemory.HostMemory=>YbB st bs pl rows n bo arr tx log buf ws dir floor msg fence first protected packet(w2n stop-w2n packet)).
assert(Mark:forall s t,mapped s ->Yx s=Yx en ->memaddrs s=memaddrs en ->be s=be en -> (forall key,Yj en msg 32=Word key ->Ya s(strlit "target")key) ->evaluate(Yuo(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->reg s ->Yhnd t bs tx msg fence first protected/\reg t/\forall a,seen a ->memory t a=memory s a).
{ intros s t Ms Data Dom Byte Target Eval R.
destruct(Yho9 en s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected Protect Ms R BroadKey Data Dom Byte Target Eval)as(Cold&NamedKey&KeptKey&Rt&Keep).
split;[exact(conj NamedKey(conj KeptKey(Cold(proj1 Seed))))|].
split;[exact Rt|intros a W;destruct(Saved a W)as(b&len&O&C);exact(Keep b len a O C)]. }
assert(Hashed:Yhnr en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen).
{ refine(Yho6 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen(path_mapped _ _ _ _ M Root)_ Names Bounds Room BeforeSeen _ AwaySeen _(fun u V=>wrapper_path_key input ctxt s0 k lower _ en msg packet _ u D Origin V)KeyEnd _(or_intror(or_introl eq_refl)) (ex_intro _ target(conj TargetCell TargetQuery))_).
- exact Protect.
- exact Saved.
- intros extra x out key v Cover Visit Arg Query R Ev Cut.
refine(Yhnp input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop extra seen x out v key D U P Nib Sponge Bl Arr Floor _(reached_trans _ _ _ _ _ _ Root Visit)Ev Cut Room(fun a W=>conj(LowSeen a W)(BeforeSeen a W))_ _ Arg Query R).
+destruct Origin as(site&ls&ret&V&E&Ex&C&N&Hp&Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Visit))))))).
+intros b len B;apply Cover,Protect;exact B.
+intros a W;destruct(Saved a W)as(b&len&Rb&C);exists b,len;exact(conj(Cover _ _ Rb)C).
- intros a[W|Fields];[exact(Scratch a W)|right;pose proof(FieldSpan a Fields)as FieldRange;destruct Bounds as(_&_&_&TxEnd&_);lia].
- destruct Published as((Opened&Replay) &Deposit);split;[split;[|exact Replay]|exact Deposit].
exact(Yhp7 input ctxt s0 k lower en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen D U P Origin Root(Protect _ _(or_intror(conj eq_refl eq_refl)))Room Fit BeforeSeen Saved Digit Nib Sponge Bl Arr Floor LowSeen Protect(or_intror(or_intror(or_introl eq_refl))) (or_intror(or_introl eq_refl))Zero(ex_intro _ target(conj TargetCell TargetQuery)) (or_intror(or_intror(or_intror(or_intror(or_intror eq_refl))))) (ex_intro _ sender(conj SenderCell SenderQuery)) (or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))Env(fun a W=>or_intror(or_intror(or_intror(or_introl W))))AwaySeen Bounds Names(fun s Path Cut=>Yho7 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen s(fun st=>commit_rows st tx fence) (path_mapped _ _ _ _ M Root)Named(proj1(proj1 Seed))Path Cut(Protect _ _(or_intror(conj eq_refl eq_refl)))Room BeforeSeen ltac:(intros x y E Q;change(commit_rows(Yl y)tx fence);now rewrite E)ltac:(intros x y Ms Data Dom Byte Bound Eval Rx;destruct(Mark x y Ms Data Dom Byte Bound Eval Rx)as(K&Ry&_);exact(conj K Ry))Nonce(conj TargetTables(proj2 Init)))Replay Opened). }
assert(Calls:Yhnm en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen).
{ refine(Yhns en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen start M(Yab _ _ _ D)Root _(Protect _ _(or_intror(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)ltac:(lia)_ Hashed).
- left;left;apply Included;left;left;right;right;right;right;right;auto.
- intros a W;pose proof(LowSeen a W);pose proof(BeforeSeen a W);lia. }
refine(Yhnn en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen mid val(path_mapped _ _ _ _ M Root)Run Time(Protect _ _(or_intror(conj eq_refl eq_refl)))Room BeforeSeen _ _ Named(proj1(proj1 Seed))Mark(Yho8 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen(fun st=>commit_rows st tx fence)Nonce)Calls(conj TargetTables(proj2 Init))).
+exact(QbK.YeQ input ctxt s0 k QG.entry_call _ en _ D Root(or_introl eq_refl)).
+intros s t fr Visit Exec;pose proof(YaP _ _ _ _ Visit)as T;change(clock(snd(evaluate(Yh guestFn_process_create_message,en)))<=clock(snd(evaluate(QaI.Ycl,s))))in T;rewrite Run,Exec in T;cbn[snd]in T.
refine(QBb.YcSV start s t _ fr lower M(Qaw.Yab _ _ _ D)_ _(or_introl eq_refl) (reached_trans _ _ _ _ _ _ Root Visit)Exec ltac:(lia)).
*intros a x f args b ls sh Ok At Here Enter Cut Arena;exact(U a x f args b ls sh Ok At Here Enter ltac:(lia)Arena).
*intros tag x scratch frame At Cut S A;exact(P tag x scratch frame At ltac:(lia)S A).
Qed.
End QC2.
Module QcHY.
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
Import QN QT QU QQ QaP QhS Qeg Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qaf Qms Qai QG Qhi Qgq Qaec Qof.
Import alignment.
Import Qa4 QgU QaN Qdu Qd4 Qdn Qhi Qbt Qak Qgs Qgv Qd1 QdF Qa6 QNQ Qgq QaX QbE QC3.
Example settled_output_route:unique_route[binding_tail](YaeT "used_before_refund")YcO Yd0.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YhpC {F}(start s:state 64 F)lower bo:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Yd0 s ->lower<=clock s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->exists out,Ya s(strlit "out")out/\w2n bo+88<=w2n out/\w2n out+96<=dimword 64/\Yj9(Ylb(w2n out+96))s.
Proof.
intros M B Prior Saved Site Time Name.
destruct(YeO _ _ _ _ _ _ settled_output_route(proj1 M)Site)as(c&At&q&u& [= <-] &Edge&_& <-).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YlU _ _ _ _ _ _ _ _ c u settled_output_route C Edge)as(pc&ls&rt&val&z&Entry&Returned& ->).
pose proof Entry as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "process_message_call")=Some([(strlit "msg",One)],(Ybe,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
set(en:=set_locals ls(dec_clock c))in*.
assert(W:reached QG.entry_call start Ybe en)by(eapply reached_child;[exact At|eapply bound_run;exact Entry]).
destruct(YyV en z val C Returned)as(out& -> &Heap&Room).
destruct(YdJc start en z lower out M B Prior Saved W Time Returned)as(b&Hb&Gap&Fit).
change(FLOOKUP(globals z)(strlit "bo")=Some(ValWord bo))in Name;rewrite Name in Hb;injection Hb as<-.
pose proof(YbiP _ _ _ Returned)as Earlier.
destruct(YdIL start en(lower+1)M B Prior Saved W ltac:(change(lower<=clock z)in Time;lia))as(b&h&_&Hp&_&Top).
rewrite Heap in Hp;injection Hp as<-.
exists out;split;[apply YaT|split;[exact Gap|split;[exact Fit|exact(YbiR en z out C Heap Top Returned)]]].
Qed.
End QcHY.
Module QcHZ.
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
Import QN QT QQ QaP Qaa QhS Qeg Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qaf Qms Qhi Qgq Qaec Qof.
Import alignment.
Import Qav QgU QaN Qdu Qac Qkg Qd4 Qdn Qhi QWg QT3 Qbg QaV Qbo QbB QbE QSK.
Theorem YhpD {F}(s u:state 64 F) (out:word 64):mapped s ->Yj9(Ylb(w2n out+96))s ->reached Yb3 s YdJQ u ->exists dst,eval u(YdJP(strlit "stable_lp"))=Some(ValWord dst) /\w2n out+96<=w2n dst.
Proof.
intros M Floor At.
destruct stable_element_paths as(Closed&Root&Bad&Shapes&Ex).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Root Bad At)as(p&x&Read&Seen&Path).
pose proof(Yc3 _ _ _ _ _(proj1 M)Seen Read)as Member.
pose proof(in_map YdT4 _ _ Member)as Shape;rewrite Shapes in Shape.
assert(Eq:YdT4 p=YdT5)by(destruct Shape as[<-|[<-|[]]];reflexivity).
destruct(YdT6 _ Eq)as(rest& -> &Off).
destruct(Ya4 _ _ _ _ Path)as[(E&_)|(q&y&E&Next)];[discriminate E|];inversion E;subst.
match goal with V:eval x YdJN=Some ?val|- _=>destruct(YdJO s x out _ val M Floor Seen V)as(data& -> &Older&Hi)end.
destruct(Ya4 _ _ _ _ Next)as[(E0&_)|(q&z&E0&R0)];[discriminate E0|];inversion E0;subst.
{ pose proof(YaS _ _ Ex YdT3(set_var(strlit "stable_lp")(ValWord data)x)_ _ ltac:(exact(YJ _ _(proj1 M)_ _ Seen))eq_refl R0)as X;discriminate X. }
match goal with Zero:evaluate(YdT3,_)=(None,?z) |- _=>destruct(YcZ _ _ _ _ Zero)as(v& [= <-] & ->)end.
destruct(Ya4 _ _ _ _ R0)as[(E1&_)|(q&w&E1&R1)];[discriminate E1|];inversion E1;subst.
- lazymatch type of R1 with reached YdJT ?st _ _=>assert(Init:YdJU st data)end.
{ exists 0;split;[apply Yat;[discriminate|apply YaT]|split;[apply YaT|pose proof(w2n_lt data);lia]]. }
lazymatch type of Init with YdJU ?st _=>destruct(YdJZ st _ data _(path_mapped _ _ _ _ M Seen)Init R1)as(i&D&I&Fit)end.
exists(data+n2w(i*8))%w;split;[exact(YdJV u _ data i D I)|rewrite Yo by lia;lia].
- exfalso;lazymatch type of R1 with reached ?tail ?st _ _=>pose proof(YaS _ _ Ex tail st YdJQ u ltac:(eapply YfB;[|exact E1];exact(YJ _ _(proj1 M)_ _ Seen))Off R1)as X;discriminate X end.
Qed.
End QcHZ.
Module QcHa.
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
Import QN QT QU QQ QaP Qaa QhS Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qaf Qdl Qms Qhi Qgq Qaec Qof.
Import alignment.
Import QgU QaN QbD Qdu Qaq Qac Qkg Qyg Qdl Qd4 Qdn Qhi Qaed Qak Qgv Qa6 QNQ QDq QcHZ QT3 QST Qb2E.
Lemma YhpE {F}(s:state 64 F) (out:word 64)frame p args: (forall a,cells frame a ->w2n a+8<=w2n out) ->mapped s ->Yj9(Ylb(w2n out+96))s ->YN p(strlit "lst_new")args ->YcQ Yb3 s(fun st=>holds frame(memory st))p(strlit "lst_new")args.
Proof.
intros Low M Floor Here.
intros u b ls rt r v At Live Enter E Done.
assert(Fn:FLOOKUP Yi(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new,One)))by(vm_compute;reflexivity).
pose proof(YJ _ _(proj1 M)_ _ At)as Cu;pose proof Enter as(vs&A&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
set(en:=set_locals ls(dec_clock u))in*.
assert(Re:reached Yb3 s(Yh guestFn_lst_new)en).
{ eapply reached_child;[exact At|];destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[eapply called_run;exact Enter|eapply bound_run;exact Enter]. }
destruct(YpF _ _ _ _ _ _ factory_excludes_heap_primitives(proj1 M)receipt_heap_track Floor Re eq_refl)as(hp&Heap&Old&Limit).
apply(holds_local frame(memory en)(memory v));[|exact Live].
intros a Owned;exact(YdJ9 en v hp r a(path_mapped _ _ _ _ M Re)Heap Limit ltac:(pose proof(Low a Owned);lia)E).
Qed.
Theorem YhpF {F}(s:state 64 F) (out:word 64)frame:mapped s ->Yj9(Ylb(w2n out+96))s -> (forall a,cells frame a ->w2n a+8<=w2n out) ->YdJd s frame -> (forall p,List.In p(invariant_sites YLS Yb3) ->YdJ4 p=true ->YdJb p=false ->Yea Yb3 s(fun st=>holds frame(memory st))p) /\ (forall p f args,List.In p(invariant_sites YLS Yb3) ->YdJ5 f=true ->YN p f args ->YcQ Yb3 s(fun st=>holds frame(memory st))p f args).
Proof.
intros M Floor Older(Writes&Calls);split.
- intros p In Store Counter;destruct(classical_dec(p=YdJC))as[->|Other].
+intros u r v At Live Run Flow;destruct(YdJJ s u out M Floor At)as(hp&Ptr&Bound&Cap).
apply(holds_local frame(memory u));[|exact Live]. intros a Own;pose proof(Older a Own)as Earlier.
refine(proj2(proj2(YejE u v _ _ _ a r(path_mapped _ _ _ _ M At) (Ybh _ _ _(n2w 8)Ptr)_ Run))).
rewrite Yo by(change(w2n hp<=2952790016)in Cap;change(dimword 64)with 18446744073709551616;lia);lia.
+destruct(classical_dec(p=YdJQ))as[->|NotCopy];[|exact(Writes p In Store Other NotCopy Counter)].
intros u r v At Live Run Flow;destruct(YhpD s u out M Floor At)as(dst&Addr&Bound).
apply(holds_local frame(memory u));[|exact Live]. intros a Own;pose proof(Older a Own)as Earlier.
exact(proj2(proj2(YejE u v _ _ dst a r(path_mapped _ _ _ _ M At)Addr ltac:(lia)Run))).
- intros p f args In Writer Here;destruct(classical_dec(f=strlit "lst_new"))as[->|Other];[exact(YhpE s out frame p args Older M Floor Here)|exact(Calls p f args In Writer Other Here)].
Qed.
End QcHa.
Module Q0n.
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
Import QN QT QU QaP QhS Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qms Qhi Qgq QZ Qaec Qof.
Import alignment.
Import QgU QaN Qdu Qhi QbJ Qagc QDy Q5u Qam QZ Qc8.
Local Opaque Ybb.
Lemma YhpG {F} high(s:state 64 F)j dst:Ya s(strlit "index")(n2w j) ->eval s(YRM high)=Some(ValWord dst) ->exists bo arr,FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\Yj s bo 32=panSem.Word arr/\ dst=(arr+n2w(16*j+(if high then 8 else 0)))%w.
Proof.
intros Id V;destruct high;cbn[YRM List.app eval extra.OPT_MMAP]in V;rewrite Id in V;destruct(eval s(Ybb(strlit "bo")32))as[[[a]|xs|nm xs]|]eqn:A;try discriminate V.
all:destruct(Yaui _ _ _ A)as(bo&Bo&Cell);exists bo,a;split;[exact Bo|split;[exact Cell|]].
- change(Some(ValWord(a+((n2w j*n2w 16)+(n2w 8+n2w 0)))%w)=Some(ValWord dst))in V.
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w in V;injection V as<-;replace(16*j)with(j*16)by lia;reflexivity.
- change(Some(ValWord(a+((n2w j*n2w 16)+n2w 0))%w)=Some(ValWord dst))in V.
rewrite(proj1 WORD_ADD_0),word_mul_n2w in V;injection V as<-;replace(16*j+0)with(j*16)by lia;reflexivity.
Qed.
End Q0n.
Module QcHb.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import words.
Import Qc4 Qbt Qgs Qa4 QiY.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import Qag Qkg.
Local Opaque guestAst Yi Ybe Yd0.
Example receipt_keeps_block_name:keeps_key(strlit "bo")YnT Yb3=true.
Proof. vm_compute;reflexivity. Qed.
End QcHb.
Module QcHc.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ QaV.
Import words.
Import Qc4 Qbt QaV Qgs Qa4 QiY QU.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QZ Qag Q0n QTs QDy Qkg.
Local Opaque guestAst Yi Ybe Yd0.
Import QcHb Q8Q QDB QAs Qgs Qaa.
Local Opaque guestAst Yi Ybe Yd0.
  Example field_store_sites:YeI YdUk Yb3= [panLang.Store(YRM false)(YW1 false);panLang.Store(YRM true)(YW1 true);panLang.Store(YRM false)(YW1 false);panLang.Store(YRM true)(YW1 true)].
Proof. vm_compute;reflexivity. Qed.
Lemma YhpH {F}(s w:state 64 F)a e:code s=Yi ->reached Yb3 s(panLang.Store a e)w ->YdUk(panLang.Store a e)=true ->exists high,a=YRM high/\e=YW1 high.
Proof.
intros C At Mark;pose proof(Yc3 YdUk Yb3 s w _ C At Mark)as I.
rewrite field_store_sites in I;destruct I as[E|[E|[E|[E|[]]]]];injection E as<- <-; [exists false|exists true|exists false|exists true];auto.
Qed.
  Lemma YhpI {F}(caller:state 64 F)(bo arr out:word 64)(j n:N):code caller=Yi ->FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo) ->Ya caller(strlit "index")(n2w j) ->j<n ->w2n bo+88<=w2n arr ->w2n arr+16*n+16<=w2n out ->YdV2 caller bo arr.
Proof.
intros C Bo Id Count Above Room a e w dst At Mark Fw D.
destruct(YhpH caller w a e C At Mark)as(high& -> & ->).
assert(Iw:Ya w(strlit "index")(n2w j))by(unfold Ya;rewrite(Yegw high caller w C At);exact Id).
destruct(YhpG high w j dst Iw D)as(b&p&B&Cell& ->).
rewrite(proj2(Yaj _ _(proj1 block_output_name_checked)_ _ _ _ C receipt_keeps_block_name At)),Bo in B.
injection B as<-;unfold Yj in Cell;unfold field_word in Fw;rewrite Fw in Cell;injection Cell as<-.
intro E;apply(f_equal w2n)in E;pose proof(w2n_lt out)as Top.
destruct high;rewrite !Yo in E by lia;lia.
Qed.
  End QcHc.
Module QcHd.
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
Import QN QT QaP QhS Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qms Qhi Qgq Qaec Qof.
Import alignment.
Import QgU QaN QbD Qdu Qkg Qhi Qgv Qa6 QNQ QDq QT3 QST QSK QWg QDy QTs QSe Qagc.
Definition YhpJ {F}(s:state 64 F)frame:=forall high u dst,reached Yb3 s(Store(YRM high)(YW1 high))u ->eval u(YRM high)=Some(ValWord dst) ->forall a,cells frame a ->a<>dst.
Theorem YhpK {F}(s:state 64 F)frame:code s=Yi ->YhpJ s frame ->YdTR s frame ->forall p,List.In p(invariant_sites YLS Yb3) ->YdJ4 p=true ->p<>YdJC ->p<>YdJQ ->YdJb p=false ->Yea Yb3 s(fun st=>holds frame(memory st))p.
Proof.
intros C Fields Slots p In Store Length Element Counter.
assert(L:YdJD p=false)by(destruct(YdJD p)eqn:Test;[apply YdJM in Test;contradiction|reflexivity]).
assert(El:YdT2 p=false).
{ destruct(YdT2 p)eqn:Test;[|reflexivity].
assert(J:List.In p(filter YdT2(invariant_sites YLS Yb3)))by(apply filter_In;auto).
rewrite(proj2 remaining_stores_checked)in J;destruct J as[<-|[]];contradiction. }
assert(J:List.In p(filter YdTF(invariant_sites YLS Yb3))).
{ apply filter_In;split;[exact In|unfold YdTF;now rewrite Store,Counter,L,El]. }
rewrite(proj1 remaining_stores_checked)in J;apply in_map_iff in J as([a e] & <- &Member).
intros u r v At Live Run Flow;cbn[fst snd]in*.
apply(holds_local frame(memory u)(memory v));[|exact Live];intros addr Own.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval u a)as[[[dst]| |]|]eqn:A;try solve[injection Run as _<-;reflexivity].
destruct(eval u e)as[value|]eqn:V;[|injection Run as _<-;reflexivity].
destruct(YdTG s u a e value C At Member V)as[w ->].
cbn[ValWord flatten mem_stores]in Run;unfold mem_store in Run.
destruct(classical_dec(pred_set.IN dst(memaddrs u)));injection Run as _<-;[|reflexivity].
cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM.
destruct(decide _)as[Eq|Ne];[|reflexivity].
assert(Ne:addr<>dst).
{ destruct Member as[H|[H|[H|[H|[]]]]];injection H as<- <-.
- exact(Fields false _ _ At A addr Own).
- exact(Fields true _ _ At A addr Own).
- exact(YdTV false s u frame dst C Slots At A addr Own).
- exact(YdTV true s u frame dst C Slots At A addr Own). }
congruence.
Qed.
End QcHd.
Module QcHe.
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
Import QN QT QQ QaP QhS Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qaf Qms Qhi Qgq Qaec Qof.
Import alignment.
Import QgU QaN Qaq Qkg Qak Qac QNQ Qbb Qaf.
Import Qc4 Qdn ProtectedGlobal Qd4.
Import QEB QVt Qan QaP Qagc Qagy QbD Qdu QDq Qgv.
  Import QAs Qagz QcHd QSe.
Lemma YhpL {F}(s:state 64 F) (out:word 64)frame p args:mapped s ->Yj9(Ylb(w2n out+96))s ->YdTu s out ->YdV5 frame(w2n YG)(w2n out) ->YN p(strlit "encode_receipt")args ->YcQ Yb3 s(fun st=>holds frame(memory st))p(strlit "encode_receipt")args.
Proof.
intros M Floor Sponge Window Here u b ls rt r v At Live Enter E Done.
assert(Fn:FLOOKUP Yi(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(Yh guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(YJ _ _(proj1 M)_ _ At)as Cu;pose proof Enter as(vs&A&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
assert(Re:reached Yb3 s(Yh guestFn_encode_receipt)(set_locals ls(dec_clock u))).
{ eapply reached_child;[exact At|];destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[eapply called_run;exact Enter|eapply bound_run;exact Enter]. }
destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- destruct(YdUx s out M Floor _ Re)as(hp&H&Low&Hi).
pose proof(YdUw s M _ Re(proj2 Sponge))as Actual.
apply(holds_local frame(memory(set_locals ls(dec_clock u))));[|exact Live].
intros a Owned;destruct(Window a Owned)as(Bottom&Top).
exact(YdUd _ v hp _ _ _ rv(path_mapped _ _ _ _ M Re)H Hi Actual E a Bottom ltac:(lia)).
- change(tag=strlit "EvmErr")in Done;subst tag.
exfalso;exact(YdUp u args ls rt err v Cu Enter E).
Qed.
Theorem YhpM {F}(s:state 64 F) (out:word 64)frame:mapped s ->Yj9(Ylb(w2n out+96))s ->YdTu s out ->YdV5 frame(w2n YG)(w2n out) ->YhpJ s frame ->YdTR s frame -> (forall p f args,List.In p(invariant_sites YLS Yb3) ->(f=strlit "create_ether" \/f=strlit "clear_account_preserving_balance") ->YN p f args ->YcQ Yb3 s(fun st=>holds frame(memory st))p f args) ->YdJd s frame.
Proof.
intros M Floor Sponge Window Fields Slots Mutators;split;[exact(YhpK s frame(proj1 M)Fields Slots)|].
intros p f args In Writer Other Here;unfold YdJ5,receipt_writers in Writer.
apply existsb_exists in Writer as(k&K&Eq);apply bool_decide_spec in Eq;subst f.
change(List.In k[strlit "create_ether";strlit "lst_new";strlit "encode_receipt";strlit "lst_push";strlit "clear_account_preserving_balance"])in K.
destruct K as[<-|[<-|[<-|[<-|[<-|[]]]]]].
- exact(Mutators _ _ _ In(or_introl eq_refl)Here).
- contradiction.
- exact(YhpL s out frame p args M Floor Sponge Window Here).
- exact(YdTU s frame p args(proj1 M)Slots In Here).
- exact(Mutators _ _ _ In(or_intror eq_refl)Here).
Qed.
End QcHe.
Module QcHf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaP QJ Qkg QDq QbD Qaq Qab QcHd.
Open Scope N_scope.
Local Opaque evaluate.
Definition YhpN {F}(s:state 64 F)frame:=YhpJ s frame/\ forall p f args,List.In p(invariant_sites YLS Yb3) -> (f=strlit "create_ether" \/f=strlit "clear_account_preserving_balance") ->YN p f args ->YcQ Yb3 s(fun st=>holds frame(memory st))p f args.
End QcHf.
Module QFP.
Import QaP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdr QqC QJ Qae Qab QT Qad.
Open Scope N_scope.
Import Qcb.
Import QiG.
Import Qa7 Qau QaT Q1R.
Import QA1 Qf4 ProtectedGlobal.
Local Abbreviation body:=(Yh guestFn_lst_push).
Definition YhpO {F}(s:state 64 F)(hp:word 64)bs pl rows n bo arr cell(read:word 64->Prop):Prop:= (forall a,read a ->w2n a+8<=w2n hp) /\ read(bo+n2w 64)%w/\ forall(t:state 64 F)top,Yn t top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s ->(forall a,read a ->memory t a=memory s a) -> (forall k,List.In k Yha ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->YbR t bo arr pl rows n bs cell.
Definition YhpP {F}(s:state 64 F)l bs pl rows n bo arr cells:=exists hp data count cap,Yn s hp/\w2n hp<=w2n Yy/\16*cap<dimword 64/\count<=cap/\ Ye4 s l data count cap/\forall c,cells c ->exists read,YhpO s hp bs pl rows n bo arr c read/\ (forall off,List.In off[0;8;16] ->~read(l+n2w off)%w) /\ (count<cap ->~read(data+n2w count*n2w 8)%w).
End QFP.
Module Q1O.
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
Import QeN QJ SiteTracker QG QQ QN QT Qad Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qam QZ QbX Qc4 Qgv QaN Qab QWS.
Import QSe Qvs.
Import QRZ QaK QcX QaB Qsy QaZ QbB QQc QLz.
Import QFP Qcb QZX ProtectedGlobal Qa2 QaM QaP.
Example raw_row_catalog_globals:forallb(fun k=>call_global_check k(preserves_key k 5)Ywr)Yha=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhpQ {F}(s t:state 64 F)hp top bs pl rows n bo arr cell read:YhpO s hp bs pl rows n bo arr cell read ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->(forall a,read a ->memory t a=memory s a) -> (forall k,List.In k Yha ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->YhpO t top bs pl rows n bo arr cell read.
Proof.
intros(Below&Count&Frame)Grow D B W K;split;[intros a R;specialize(Below a R);lia|split;[exact Count|]].
intros u stop H Range Du Bu Wu Ku;apply(Frame u stop H ltac:(lia)(eq_trans Du D)(eq_trans Bu B)).
- intros a R;exact(eq_trans(Wu a R)(W a R)).
- intros k In;exact(eq_trans(Ku k In)(K k In)).
Qed.
Definition YhpR {F}(s:state 64 F)bo arr pl rows n bs cell l(read:footprint):=FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\Yao s bo 40 l/\ read(bo+n2w 40)%w/\YDa s l read/\ exists hp,Yn s hp/\YhpO s hp bs pl rows n bo arr cell read.
Lemma YhpS {F}(s t:state 64 F)bo l read hp:mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->Yao s bo 40 l ->YDa s l read ->Yn s hp ->evaluate(Ywr,s)=(None,t) ->exists top,Yn t top/\w2n hp<=w2n top.
Proof.
intros M Bo(Dom&Ptr) (old&data&count&cap&H&Words&Pos&Size&Head& (End&Limit) &_)Hp Run.
unfold Yn in H;rewrite Hp in H;injection H as<-.
destruct(Yhl _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&rv&z&u&Args&Look&Call&Tail& ->).
assert(Enter:QJ.entry_call s(strlit "lst_push")(Y13 false)pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|exact(YHV _ _ _ _ _ _ _ Run)]]. }
destruct(Ya1 _ _ _ _ Tail)as(mid&Store&Step).
destruct(YdTS false s pc ls rt(proj1 M)Enter)as(actual&Operand& -> &Eq).
pose proof(YMI s _ _ _(YdJ s _ _ _ Bo)Dom Ptr)as Read.
change(eval s(Ybb(strlit "bo")(YSM false))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
rewrite Eq in Call;destruct Words as(Base&Len&K).
assert(Fit:16*cap<dimword 64)by(change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct(Ye8W(YMv s l)z l hp count cap 8 rv M Hp Limit ltac:(lia)Size ltac:(lia)eq_refl eq_refl Len K Call)as(Frontier&Gain).
destruct(YcZ _ _ _ _ Step)as(value&_& ->).
set(stop:=if count<?cap then hp else Yac hp(n2w(8*cap*2)))in*.
exists stop;split;[unfold Yn;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord stop));rewrite(proj2(Ybl _ _ _ _ Store));exact Frontier|lia].
Qed.
Theorem YhpT {F}(s t:state 64 F)bo arr pl rows n bs cell l read:mapped s ->YhpR s bo arr pl rows n bs cell l read ->evaluate(Ywr,s)=(None,t) ->YhpR t bo arr pl rows n bs cell l read.
Proof.
intros M(Bo&Slot&R&Live&hp&H&Reads)Run.
destruct(YhpS s t bo l read hp M Bo Slot Live H Run)as(top&T&Grow).
destruct(YfCy s t bo l read M Bo Slot Live Run)as(New&Keep).
assert(Keys:forall k,List.In k Yha ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof raw_row_catalog_globals as All;rewrite forallb_forall in All.
exact(YbP k _(YbL k 5)Ywr(All k In)s t _(proj1 M)Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[rewrite Keys by(unfold Yha;cbn;tauto);exact Bo|split].
- destruct Slot as(Dom&V);split;[now rewrite D|unfold Yj;rewrite Keep by exact R;exact V].
- split;[exact R|split;[exact New|exists top;split;[exact T|exact(YhpQ s t hp top bs pl rows n bo arr cell read Reads Grow D B Keep Keys)]]].
Qed.
End Q1O.
Module QDJ.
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
Import QeN QJ SiteTracker QQ QN QT Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QZ QbX Qc4 QaS Qgv QaN Qab QWS.
Import QaK QAc QaZ QQc QLz.
Import QZX ProtectedGlobal QaP.
Import Q1O Q1v Q1Y.
Definition YhpU {F}(s:state 64 F)bo arr pl rows n bs c raw stable read:=YhpR s bo arr pl rows n bs c raw read/\Yao s bo 72 stable/\ YDa s raw(YfD0 bo stable) /\YDa s stable read.
Lemma YhpV {F}(s t:state 64 F)bo arr pl rows n bs c raw stable read:mapped s ->YhpU s bo arr pl rows n bs c raw stable read ->evaluate(Ywr,s)=(None,t) ->YhpU t bo arr pl rows n bs c raw stable read.
Proof.
intros M(Raw&Slot&Peer&Stable)Run.
pose proof(YhpT s t bo arr pl rows n bs c raw read M Raw Run)as New.
destruct Raw as(Bo&RawSlot&_&Vec&hp&H&_).
destruct(YhpS s t bo raw read hp M Bo RawSlot Vec H Run)as(top&Top&Grow).
destruct(YfCy s t bo raw _ M Bo RawSlot Peer Run)as(Next&Keep).
assert(Credit:YaK(w2n hp)(globals t)).
{ destruct Next as(last&data&count&cap&L&_&_&_&_& (_&Limit) &_).
unfold Yn in L,Top;rewrite Top in L;injection L as<-;exists top;auto. }
split;[exact New|split;[split|split]].
- rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 Slot).
- unfold Yj;rewrite Keep by(right;left;reflexivity);exact(proj2 Slot).
- exact Next.
- apply(YfD3 s t stable read hp Stable H Credit).
intros off In;apply Keep;right;right;exists off;auto.
Qed.
Theorem YhpW {F}(s t:state 64 F)bo arr pl rows n bs c raw stable read:mapped s ->YhpU s bo arr pl rows n bs c raw stable read ->evaluate(Ytt,s)=(None,t) ->YhpU t bo arr pl rows n bs c raw stable read.
Proof.
intros M Live Run.
set(I:=fun u:state 64 F=>mapped u/\YhpU u bo arr pl rows n bs c raw stable read).
enough(Final:I t)by exact(proj2 Final).
refine(Ybn3 I _ Ywr eq_refl _ _ s t(conj M Live)Run).
- intros u Inv;exact Inv.
- intros u z(Mu&Pair)E;exact(conj(YI _ _ _ _ E Mu)(YhpV u z _ _ _ _ _ _ _ _ _ _ Mu Pair E)).
Qed.
End QDJ.
Module QYP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT Qdz QbX QqP Qma Qvt QCW QeS.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yg4:=(Yh guestFn_process_general_purpose_requests).
Import ProtectedGlobal QwK QiG.
Import extra.
Import QDq Qagc.
Import Qb26 QVt.
Import Q1b Qkg Qdu.
Local Abbreviation encoder:=(Yh guestFn_encode_receipt).
Import QYT Qagc Qb27 QSe Qb28 Qb29 QA1.
Import Qdu.
Definition YhpX stable tail:=DecCall(YJe stable)One(strlit "lst_push")(Y13 stable)(Seq(YdTK stable)tail).
Definition YhpY stable:=match filter YdTQ(invariant_sites YLS(Yehq stable))with|[DecCall _ _ _ _(Seq _ q)]=>q|_=>Skip end.
Definition YhpZ:=List.firstn 2 QYT.residual_stores.
End QYP.
Module QcHg.
Import QFP Qam.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QQ Qdz QbX QqP Qma Qvt QCW QeS.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yg4:=(Yh guestFn_process_general_purpose_requests).
Import ProtectedGlobal QwK QiG.
Import extra.
Import QQ Qaq QG Qagc.
Import Qb26 QVt Qcm Qan.
Import Q0k Q1b Qkg QbD Qdu.
Local Abbreviation encoder:=(Yh guestFn_encode_receipt).
Import QYT Qagc Q0k Qb27 QSe Qb28 Qb29 Qam QA1 QYP Qw9 Q36 QQ Qdu QbD.
Section Walk.
Context {F:Type}(stable:bool)(caller x:state 64 F)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation root:=(Yehq stable).
Local Abbreviation inv:=(Ylp bo arr pl rows n bs cells).
Hypothesis Mc:mapped caller.
Hypothesis Cells:exists c,cells c.
Hypothesis Piece:if stable then reached Yb3 caller stable_push x else x=caller.
Hypothesis Pl:w2n YG<=w2n pl.
Hypothesis Order:w2n pl+64<=w2n bo.
Hypothesis Scratch:Yb5 x Yc2 Yc1 YG.
Hypothesis Fields:forall q,List.In q YhpZ ->Yea root x inv q.
Hypothesis Accounts:forall p f args, (f=strlit "create_ether" \/f=strlit "clear_account_preserving_balance") ->YN p f args ->forall s pc ls rt rv z,reached root x p s ->inv s ->QJ.entry_call s f args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) ->inv z.
Hypothesis Geo:forall s l,reached root x(YhpX stable(YhpY stable))s ->inv s ->eval s(Ybb(strlit "bo")(YSM stable))=Some(ValWord l) ->YhpP s l bs pl rows n bo arr cells.
End Walk.
End QcHg.
Module QcHh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT Qdz QbX QqP Qma Qvt QCW QeS.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yg4:=(Yh guestFn_process_general_purpose_requests).
Import ProtectedGlobal QwK QiG.
Import extra.
Import Qb26 QVt Qw9 Q1b QHG QYT Qb27 QcHg QYP Qb29 QcGR Qagc.
Section Settlement.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop)(first:state 64 F).
Local Abbreviation inv:=(Ylp bo arr pl rows n bs cells).
End Settlement.
End QcHh.
Module QWx.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaN QbE Qav QN QT QWH Qbo.
Local Opaque evaluate Yi guestAst.
Section Enclosing.
Variables owner mark:prog 64->bool.
Variable allowed:funname->bool.
Fixpoint enclosing_on_spine(p:prog 64):option(prog 64):=if owner p then Some p else if mark p then None else match p with|Dec _ _ _ b=>enclosing_on_spine b|Seq a b=>if excludes_site mark allowed a then enclosing_on_spine b else None|DecCall _ _ f _ b=>if allowed f then enclosing_on_spine b else None|_=>None end.
Hypothesis closed:forallb(YaG mark allowed)(functions guestAst)=true.
Theorem Y5d {F} p outer:enclosing_on_spine p=Some outer ->forall(s u:state 64 F)q,code s=Yi ->reached p s q u ->mark q=true ->exists v,caller_path owner outer v p s/\reached outer v q u.
Proof.
revert outer;induction p;intros outer Check st last goal Code Path Hit;cbn[enclosing_on_spine]in Check;destruct(owner _)eqn:Own in Check;try solve[injection Check as<-;exists st;split;[now apply at_mark|exact Path]];destruct(mark _)eqn:Miss in Check;try discriminate Check;destruct(Ya4 _ _ _ _ Path)as[(<- & <-)|(body&t&Edge&Within)];try solve[rewrite Miss in Hit;discriminate];pose proof(YfB _ _ _ _ Code Edge)as Ct.
- inversion Edge;subst;destruct(IHp outer Check _ _ _ Ct Within Hit)as(v&Before&Inside).
exists v;split;[eapply after_dec;[exact Own|eassumption|reflexivity|exact Before]|exact Inside].
- destruct(excludes_site mark allowed p1)eqn:Safe in Check;[|discriminate Check].
inversion Edge;subst.
+pose proof(YaS mark allowed closed _ _ _ _ Ct Safe Within);congruence.
+destruct(IHp2 outer Check _ _ _ Ct Within Hit)as(v&Before&Inside).
exists v;split;[eapply after_seq;[exact Own|eassumption|exact Before]|exact Inside].
- destruct(allowed _)eqn:Safe in Check;[|discriminate Check].
inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeL mark allowed closed _ _ _ _ _ _ Code E Safe)as Bad end.
pose proof(YaS mark allowed closed _ _ _ _ Ct Bad Within);congruence.
+destruct(IHp outer Check _ _ _ Ct Within Hit)as(v&Before&Inside).
exists v;split;[eapply after_bind;[exact Own|eassumption|eassumption|reflexivity|reflexivity|exact Before]|exact Inside].
Qed.
End Enclosing.
End QWx.
Module Q13.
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
Import QeN QJ SiteTracker QQ QN QT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qbo QbX Qc4 Qgv QaN Qab QWS.
Import QSK.
Import QQc QdM Qav QbE Q0m Q1O QaP.
Local Lemma at_raw_binding {F}(s u:state 64 F)q:code s=Yi ->reached Ywr s q u ->YRJ q=true ->u=s.
Proof.
intros C At Mark;destruct(Ya4 _ _ _ _ At)as[(_&Eq)|(child&v&E&Next)];[congruence|].
exfalso;enough(Off:excludes_site YRJ outside_transaction child=true).
{ pose proof(YaS _ _(proj1 raw_push_closed)child v q u(YfB _ _ _ _ C E)Off Next);congruence. }
unfold Ywr in E;inversion E;subst;[eapply YeL;[exact(proj1 raw_push_closed)|exact C|eassumption|reflexivity]|reflexivity].
Qed.
Theorem Yhpa {F}(s u:state 64 F)q bo arr pl rows n bs c l read:mapped s ->YhpR s bo arr pl rows n bs c l read ->reached Ytt s q u ->YRJ q=true ->YhpR u bo arr pl rows n bs c l read.
Proof.
intros M Live At Mark;remember(clock s)as fuel;revert s M Live At Heqfuel.
induction fuel as[n0 IH]using(well_founded_induction N.lt_wf_0);intros s M Live At ->.
destruct(Ya4 _ _ _ _ At)as[(Eq&_)|(child&v&E&Next)];[subst q;discriminate Mark|].
unfold Ytt in E;inversion E;subst.
- rewrite(at_raw_binding(dec_clock s)u q(proj1 M)Next Mark);exact Live.
- match goal with H:?r=None \/?r=Some panSem.Continue|- _=>destruct H as[->| ->]end.
+match goal with Run:evaluate(Ywr,dec_clock s)=(None,?z) |- _=>pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock z<=clock s-1)in Drop;exact(IH(clock z)ltac:(lia)z(YI _ _ _ _ Run M) (YhpT(dec_clock s)z bo arr pl rows n bs c l read M Live Run)Next eq_refl)end.
+exfalso;match goal with H:evaluate(Ywr,_)=(Some panSem.Continue,_) |- _=>exact(YfQ Ywr eq_refl _ _ _ H)end.
Qed.
Local Opaque YfD4.
End Q13.
Module QOs.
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
Import QeN QJ SiteTracker QN QT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QbX Qc4 Qgv QaN Qab QWS.
Import QSK.
Import Q0m QaP QYT QWx.
Definition YtH(p:prog 64):=match p with Seq(While _ row)_=>YRJ row|_=>false end.
Definition Yhpb:=enclosing_on_spine YtH YRJ outside_transaction(Yehq false).
Definition Yhpc:=match Yhpb with Some(Seq _ tail)=>tail|_=>Skip end.
End QOs.
Module Q0D.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaN QN QT QWH.
Local Opaque evaluate Yi guestAst.
Section Replace.
Variable mark:prog 64->bool.
Variable replacement:prog 64.
Definition Yhpd(build:prog 64->prog 64)(rest:option(prog 64)):=match rest with Some q=>if mark(build q)then None else Some(build q)|None=>None end.
Fixpoint replace_spine(p:prog 64):option(prog 64):=if mark p then Some replacement else match p with|Dec k sh e b=>Yhpd(Dec k sh e)(replace_spine b) |Seq a b=>Yhpd(Seq a)(replace_spine b) |DecCall k sh f args b=>Yhpd(DecCall k sh f args)(replace_spine b) |_=>None end.
Theorem Yhpe {F} target(u s:state 64 F)p:caller_path mark target u p s ->mark replacement=true ->forall new,replace_spine p=Some new ->caller_path mark replacement u new s.
Proof.
intros Path Hit;induction Path;intros new Check;cbn[replace_spine]in Check;try rewrite H in Check.
- destruct target;cbn[replace_spine]in Check;rewrite H in Check;injection Check as<-;apply at_mark;exact Hit.
- destruct(replace_spine b)as[next|]eqn:R;cbn[Yhpd]in Check;[|discriminate Check].
destruct(mark(Dec k sh e next))eqn:Off in Check;[discriminate Check|injection Check as<-].
eapply after_dec;[exact Off|eassumption|assumption|apply IHPath;reflexivity].
- destruct(replace_spine b)as[next|]eqn:R;cbn[Yhpd]in Check;[|discriminate Check].
destruct(mark(Seq a next))eqn:Off in Check;[discriminate Check|injection Check as<-].
eapply after_seq;[exact Off|eassumption|apply IHPath;reflexivity].
- destruct(replace_spine q)as[next|]eqn:R;cbn[Yhpd]in Check;[|discriminate Check].
destruct(mark(DecCall k sh f args next))eqn:Off in Check;[discriminate Check|injection Check as<-].
eapply after_bind;[exact Off|eassumption|eassumption|assumption|assumption|apply IHPath;reflexivity].
Qed.
End Replace.
End Q0D.
Module QYv.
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
Import QeN QJ SiteTracker QN QT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qbo QbX Qc4 Qgv QaN Qab QWS.
Import QSe QSK.
Import QQc Qav QbE Q0m QaP QYP QYT QWx.
Import QOs QYu Q0D Q0k Qkg Qbp ProtectedGlobal Qa2 Qcb.
Definition Yhpf:=enclosing_on_spine YtH Yrn outside_transaction Yb3.
Definition YBj:=match Yhpf with Some(Seq _ tail)=>tail|_=>Skip end.
Example stable_loop_routes:Yhpf=Some(Seq Ytt YBj) /\ replace_spine YtH(Seq Ytt Yhpc)Yb3=Some(Yehq false) /\ enclosing_on_spine Yrn Yrn outside_transaction YBj=Some stable_push/\ replace_spine Yrn stable_site YBj=Some YfD4/\ excludes_site Yrn outside_transaction Ytt=true/\ excludes_site Yrn outside_transaction(Seq(YdTK true)(YhpY true))=true/\ stable_push=YhpX true(YhpY true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example stable_copy_keys:forallb(fun k=>globals_check k(preserves_key k 5)(before_mark Yrn YBj))Yha=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yhpg {F}(s t:state 64 F)q:code s=Yi ->reached stable_push s q t ->Yrn q=true ->t=s.
Proof.
intros C At Mark;destruct(Ya4 _ _ _ _ At)as[(_&Eq)|(child&v&E&Next)];[congruence|].
destruct stable_loop_routes as(_&_&_&_&_&Safe&Shape).
exfalso;enough(Off:excludes_site Yrn outside_transaction child=true).
{ pose proof(YaS _ _(proj1 ProofBatch0082.QYu.exclude_stable_push)child v q t(YfB _ _ _ _ C E)Off Next);congruence. }
rewrite Shape in E;unfold YhpX in E;inversion E;subst; [eapply YeL;[exact(proj1 ProofBatch0082.QYu.exclude_stable_push)|exact C|eassumption|reflexivity]|exact Safe].
Qed.
End QYv.
Module QcHi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT Qdz QbX QqP Qma Qvt QCW QeS.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yg4:=(Yh guestFn_process_general_purpose_requests).
Import ProtectedGlobal QwK QiG.
Import extra.
Import Qb26 QVt Qw9 Q1b QHG QYT Qb27 QcHg QYP Qb29 QcGR Qagc QYu QcHh QaN.
Section Sites.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64)(first:state 64 F).
Local Abbreviation cells:=(fun c:word 64=>c=ws).
End Sites.
End QcHi.
Module QcHj.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgj QgK QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac QgU QbX Qb2 Q8N Q7m Qdz QdT Qab Qcf.
Definition YCC {F}(sys:state 64 F):=forall target,Ya sys(strlit "target")target ->forall launch,reached(Yh guestFn_process_unchecked_system_transaction)sys Yce launch ->memory launch target=memory sys target ->YSG launch target.
Definition Yhph {F}(start sys:state 64 F):=forall b first target,reached QG.entry_call start YaO b ->reached YaO b(Yh guestFn_process_unchecked_system_transaction)first ->Yl first=Yl b ->Y2N Yk3 b Yoh first sys ->Ya sys(strlit "target")target ->memory sys target=memory first target.
Theorem Yhpi input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock sys ->Yhph start sys ->YCC sys.
Proof.
intros D start Sys U P T Prior target Name launch R E.
destruct(Y0u input ctxt s0 k sys lower target D Sys Name T U P)as(b&B&From&Miss).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YctW Yk3 Yoh b sys(path_mapped _ _ _ _ M B)From)as(first&First&Frame&Cases).
apply(Miss Yce launch(reached_trans _ _ _ _ _ _ Sys R));rewrite E.
destruct Cases as[<-|Later];[|rewrite(Prior b first target B First Frame Later Name)].
all:exact(f_equal(fun st:state 64 _=>memory st target)Frame).
Qed.
End QcHj.
Module QcHk.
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
Import QN QT QaP QaH QhS Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qms Qhi Qgq Qaec Qof.
Import alignment.
Import QgU QaN Qdu Qhi Qam Qgv Qdb Qa6.
Lemma Yhpj {F}(s t:state 64 F)bo off n name r:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->off<dimword 64 ->n<dimword 64 ->off<>n ->evaluate(accumulate n name,s)=(r,t) ->memory t(bo+n2w off)%w=memory s(bo+n2w off)%w.
Proof.
intros Bo Fit Bound Apart W;unfold accumulate in W.
set(e:=Op asm.Add[Ybb(strlit "bo")n;Var Local name]:exp 64)in*.
pose proof(YdJ s(strlit "bo")bo n Bo)as A.
destruct(eval s e)as[v|]eqn:V.
2:{ rewrite evaluate_eqn in W;cbn[evaluate_body]in W;rewrite A,V in W;injection W as _<-;reflexivity. }
destruct(Yx1 s _ _ _ V)as[w ->].
destruct r as[res|].
- rewrite evaluate_eqn in W;cbn[evaluate_body]in W;rewrite A,V in W;cbn[ValWord]in W.
destruct(mem_stores _ _ _ _)in W;[discriminate W|injection W as _<-;reflexivity].
- destruct(YbS _ _ _ _ _ _ A V W)as(_&_&Keep);apply Keep.
intro Eq;apply Apart;exact(proj1(Ydy bo off n Fit Bound)Eq).
Qed.
End QcHk.
Module QcHl.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT Qdz QbX QqP Qma Qcb Qvt QCW Qae Qad QeS.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yg4:=(Yh guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=YbR.
Local Abbreviation heap_bound s:=(forall hp,Yn s hp ->w2n hp<=w2n Yy).
Import Qab QiG Qat QaN QHG Qw9 Qlj Qb3Y QcGS QaP.
Section Pointer.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation layout s:=(Ylp bo arr pl rows n bs cells s/\Ypz s bs bo arr).
End Pointer.
End QcHl.
Module Q14.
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
Import QeN QJ SiteTracker QQ QN QT Qad Qae Qaa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qam QZ Qaa QbX Qac Qc4 Qgv QaN Qab QWS.
Import QSe Qf4 QSK Qvs.
Import QcX QaZ QQc Qav Q0m QLz QaP QWx Qku.
Import QOs QYu Q0D QDJ Q0k Qkg ProtectedGlobal Qa2 Qbt Qcb.
Import QYv QQI.
Lemma Yhpk {F}(s u:state 64 F)bo arr pl rows n bs c raw stable read ptr:mapped s ->YhpU s bo arr pl rows n bs c raw stable read ->caller_path Yrn stable_push u YBj s ->eval u(Ybb(strlit "bo")(YSM true))=Some(ValWord ptr) ->YDa u ptr read.
Proof.
intros M((Bo&_&_&_&hp&H&Foot) &Slot&Peer&Stable)Path Operand.
destruct stable_loop_routes as(_&_&_&Replace&_).
pose proof(Yhpe Yrn stable_site _ _ _ _ Path eq_refl _ Replace)as Full.
pose proof(cut_path_reaches _ _ _ _ _ Full)as At.
pose proof Stable as(old&data&count&cap&Ho&Words&Pos&Size&Head& (End&Limit) &Sep).
unfold Yn in Ho;rewrite H in Ho;injection Ho as<-.
destruct(YfDH s u stable_site hp M H Limit At eq_refl)as(Credit&Keep).
assert(Keys:forall k,List.In k Yha ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k In;pose proof stable_copy_keys as K;rewrite forallb_forall in K.
exact(YbCt k _(YbL k 5)_ _ _ _ _ Path(proj1 M)(K k In)). }
assert(D:memaddrs u=memaddrs s)by(rewrite(proj2(path_mapped _ _ _ _ M At));exact(eq_sym(proj2 M))).
destruct Credit as(top&T&Gain&TopLimit).
pose proof Peer as(h&pdata&pn&pc&Hpeer&_&_&_&_&_&Psep).
unfold Yn in Hpeer;rewrite H in Hpeer;injection Hpeer as<-.
assert(CU:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo))by(rewrite Keys by(unfold Yha;cbn;tauto);exact Bo).
assert(SU:Yj u bo 72=Word stable).
{ unfold Yj;rewrite Keep by(apply(proj1(Psep _(or_intror(or_introl eq_refl)))));exact(proj2 Slot). }
pose proof(YMI u _ _ _(YdJ u _ _ _ CU)ltac:(rewrite D;exact(proj1 Slot))SU)as E.
change(eval u(Ybb(strlit "bo")(YSM true))=Some(ValWord stable))in E;rewrite E in Operand;injection Operand as<-.
exists top,data,count,cap;split;[exact T|split].
- destruct Words as(W&X&Y);unfold Ye4,Yj;split;[|split];rewrite Keep;try assumption;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Pos|split;[exact Size|split;[exact Head|split;[lia|]]]].
intros x R;destruct(Sep x R)as(Old&Hdr&Buf);split;[exact(N.le_trans _ _ _ Old Gain)|exact(conj Hdr Buf)].
Qed.
Lemma Yhpl {F}(s:state 64 F)l P:mapped s ->YDa s l P ->YcMs s l P.
Proof.
intros M(hp&data&n&cap&Heap&Words&Pos&Size&Header& (End&Limit) &Sep).
assert(Fit:16*cap<dimword 64)by(change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct Words as(B&Len&K).
apply(YdU3 s l data hp n cap P M Heap Limit Fit Size B Len K).
- intros Spare a A[Eq|Eq];destruct(Sep a A)as(_&Head&Buffer);apply(f_equal w2n)in Eq.
+rewrite Yo in Eq by(pose proof(w2n_lt hp);lia);lia.
+rewrite word_mul_n2w,Yo in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros Full Span a A[(off&In&Eq)|(Over&_)];destruct(Sep a A)as(Old&Head&_);[|lia].
destruct In as[<-|[<-|[<-|[]]]];apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Example raw_loop_receipt_path:enclosing_on_spine YtH YRJ outside_transaction Yb3=Some(Seq Ytt YBj) /\ excludes_site YRJ outside_transaction YBj=true.
Proof. vm_compute;split;reflexivity. Qed.
End Q14.
Module QcHm.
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
Import QeN QJ SiteTracker QN QT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QbX Qc4 Qgv QaN Qab QWS.
Import QaP.
Import QYu ProtectedGlobal.
Import Qagc QVt.
Section Receipt.
Context {F:Type}(s:state 64 F)(bo arr pl rows n bs c out:word 64).
Local Abbreviation word:=(bo+n2w 24)%w.
Local Abbreviation frame:=(Yi6 word(memory s word)).
End Receipt.
End QcHm.
Module QcHn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT Qdz QbX QqP Qma Qcb Qvt QCW Qae Qad QeS.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yg4:=(Yh guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=YbR.
Local Abbreviation heap_bound s:=(forall hp,Yn s hp ->w2n hp<=w2n Yy).
Import Qab QiG Qat QaN QHG Qw9 Qlj Qb3Y QcGS QaP QcHl QcHm.
Section Pointer.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation layout s:=(Ylp bo arr pl rows n bs cells s/\Ypz s bs bo arr).
End Pointer.
End QcHn.
Module QcHo.
Import Base.
Import words.
Import panLang.
Import panSem.
Import QcHm QcHi QaN QaP.
Open Scope N_scope.
Section SharedLoop.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64)(first:state 64 F).
Local Abbreviation cells:=(fun c:word 64=>c=ws).
End SharedLoop.
End QcHo.
Module QQ4.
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
Import QjA QaC Qdi Qvc QtL Qbt QdF Qgs QtZ Qp8 QaV Qbg QG QJ QQ Qaw Qah Qai QU Qab QZ QiG Qat Qa4 Qew QN QT Qaf Qg2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yhpm {F}(site:state 64 F)bo arr pl rows n bs ws msg ptr tx log buf dir floor fence first:=Ya site(strlit "m")msg/\Yj site msg 24=Word ptr/\(ptr=n2w 0 \/sourceBase<=w2n ptr) /\ FLOOKUP(globals site)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals site)Ybt=Some(ValWord buf) /\ w2n buf+64<=w2n tx/\w2n arr+128<=floor/\ YaV site bs tx msg fence first(fun b len=>YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/ (b=bo/\len=Ydk bo arr)) /\ Ygy site bs pl rows n bo arr tx log buf ws dir floor(w2n fence).
Theorem Yhpn input ctxt s0 k lower bo arr pl rows n bs ws site ls ret val msg ptr tx log buf dir floor fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YcO site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One ->let s:=set_locals ls(dec_clock site)in evaluate(Ybe,s)=(Some(panSem.Return val),ret) ->lower<=clock ret ->Ylp bo arr pl rows n bs(fun c=>c=ws)site ->Yhpm site bo arr pl rows n bs ws msg ptr tx log buf dir floor fence first ->Yemq bo arr pl rows n bs ws s msg ptr tx log buf dir floor fence first.
Proof.
intros D start U P At Enter s Run Cut Inv(Named&Target&Low&Journal&Buffer&Top&Floor&Tables&Cat).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Here:reached QG.entry_call start Ybe s)by(eapply reached_child;[exact At|eapply bound_run;exact Enter]).
destruct(block_output_dominates_messages)as(Closed&Root&Bad&Only&_).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Root Bad Here)as(q&out&Mark&Out&Path).
pose proof(Yc3 _ _ _ _ _(proj1 M)Out Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
pose proof Tables as(hp&old&fresh&warm&Hp&_&_&_&_&_&MsgEnd&FirstEnd&Bs&_).
destruct(YoU input ctxt s0 k out _ s D Out Path)as(owner&Owner&Key).
change(FLOOKUP(globals site)(strlit "bs")=Some(ValWord owner))in Owner;rewrite Bs in Owner;injection Owner as<-.
pose proof(Yv0 input ctxt s0 k out _ s bs _ D Out Path Bs Key)as Base.
pose proof(proj2 Inv ws eq_refl)as(_&_&Ix&hp0&d&parts&records&zones&keybuf&fl&_&_&_&_&_&KeyEnd&_).
destruct Ix as(hi&journal&kb&items&row&_&_&Buf0&Align&Order&_).
change(FLOOKUP(globals site)Ybt=Some(ValWord kb))in Buf0;rewrite Buffer in Buf0;injection Buf0 as<-.
destruct(YbiO start s lower M(Yab _ _ _ D)U P Here ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))as(h&fp&sp&A&O).
assert(Eq:h=hp)by(pose proof(proj1 A)as H;pose proof(eq_trans(eq_sym H)Hp)as E;now injection E).
subst h.
assert(SName:Ya s(strlit "msg")msg).
{ destruct Enter as(vs&Args&Look&_);cbn[extra.OPT_MMAP eval]in Args;rewrite Named in Args;injection Args as<-.
rewrite(YJ _ _(proj1 M)_ _ At)in Look.
assert(Fn:FLOOKUP Yi(strlit "process_message_call")=Some([(strlit "msg",One)],(Ybe,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite Fn in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
pose proof(f_equal(fun v=>option_map(fun data=>fst(snd data))v)Look)as Ls.
cbn[option_map fst snd]in Ls.
change(FLOOKUP ls(strlit "msg")=Some(ValWord msg)).
injection Ls as Ls;rewrite<-Ls.
reflexivity. }
split;[exact SName|split].
- exists hp,fp,sp;exact(conj A(conj O(ltac:(lia):w2n msg+176<=w2n hp))).
- split;[exact Target|split;[exact Low|split]].
+constructor;try assumption;[split;lia].
+split;[exact Key|split;[exact Journal|split]].
*exact Tables.
*exact(YBg site s bs pl rows n bo arr tx log buf ws dir floor(w2n fence)eq_refl Cat).
Qed.
End QQ4.
Module QSH.
Import Qbs Qw9.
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
Import QjA Qdi QtL Qp8 QJ Qab QiG Qat QN QT Qg2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcGS.
Import Qau Qar.
Lemma Yhpo {F}(s:state 64 F)bs tx msg fence first regular lo base arr:w2n lo<=w2n base ->w2n base<=w2n arr ->YaV s bs tx msg fence first(YM1 regular lo arr) ->YaV s bs tx msg fence first(YM1 regular base arr).
Proof.
intros Low Hi(hp&old&fresh&warm&Ptr&A&Cap&Bs&Tx&Fence&Msg&End&B&T&Bl&Tr&W&Group&ND&Bounds).
exists hp,old,fresh,warm;split;[exact Ptr|split;[exact A|split;[exact Cap|split;[exact Bs|split;[exact Tx|split;[exact Fence|split;[exact Msg|split;[exact End|]]]]]]]].
split;[exact B|split;[exact T|split;[exact Bl|split;[exact Tr|split;[exact W|split;[|split;[exact ND|]]]]]]].
- split;[|exact(proj2 Group)];intros item I;destruct(proj1 Group item I)as(R&Apart);split;[exact R|].
intros b len d size[Reg|(-> & ->)]Seg;[exact(Apart b len d size(or_introl Reg)Seg)|].
pose proof(Apart lo(Ydk lo arr)d size(or_intror(conj eq_refl eq_refl))Seg).
unfold YU,Ydk in*;lia.
- intros b len[Reg|(-> & ->)];[exact(Bounds b len(or_introl Reg))|].
pose proof(Bounds lo(Ydk lo arr)(or_intror(conj eq_refl eq_refl))).
unfold Ydk in*;lia.
Qed.
Definition Yhpp {F}(s:state 64 F)(a:word 64):=exists env,FLOOKUP(globals s)(strlit "be")=Some(ValWord env) /\a=(env+n2w 32)%w.
Import Qlf Qyl QQg QSP.
End QSH.
Module QcHp.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QH9 QI9 Qdr QeW Qan Qah Qai QQ QG QN QJ Qaf QY Qae QaT Qau Qay Qat Qab QU QaP.
Import panLang.
Import Qaw QT QaJ QTL.
Import QaN Qol ProtectedGlobal Qak QD1.
Import Qku Q8x Q8y QHG QiG Qpl Q0d Q5N Q69 QcG4 QcG3 QoT Qlj Qc0 QQK QbX Q8z QVl Qgs Qag QeB Qa8 QjB QcFq QbV QcG5.
Import words.
Import QoT Qb6R Qpb Qol QY Qai Qak QbX QiG Qlj QjB Qc0 QaX Qw9 QaJ QavO QeW Qau QaT Qay QU Qab QN QT QJ Qaf QQ QG Qae Qavb QaP QI9 Qa7 Qat.
Import panSem.
Import Qau Qae Qa7 Qhl QQ QaT Qah Qai.
Import QN QT QJ Qaf QaN Qag Qc4 QU ProtectedGlobal.
Import Parameters.
Import Qa8 Qak QQ QY QaX QG Qae.
Import SourceSemantics.
Import Qah QaT QG Qaw QU Qak QgU Qan QaJ Qag QbX Qab Qfq Qau Qay.
Import alignment.
Import QH9 QcG6 QUc QcGc Qb6R Qlj Qpb Q69.
Import extra.
Import Qb2q Qb30 SiteTracker QbJ.
Import Qb31 Qb32 Qb35 Qgs QcF3 Q8z QVl Qag QeB Qa8 QcEv QbXZ Qp8 QU Qaw Qah QaJ QbX Qab QiG QaN QeW Qat QG QN QT QJ Qaf QQ QY Qae.
Import QHG Qak Qol Qc0 Qai QcG6 QbV QcGd QcGN QcFF QcFE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation mark:=(Yfu "sender").
Local Abbreviation price:= (Yfu "price").
  Theorem Yhpq input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let guard:=Ygp first bo arr pl rows n bs ws in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall init,reached QG.entry_call start(Seq Yen YfA)init ->guard init) -> (forall u v r,reached QG.entry_call start Yag u ->evaluate(Yag,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdM iter ->YzC iter) ->reached QG.entry_call start Yag en ->Ya en(strlit "tx")decoded ->evaluate(Qc0.fresh_tx_call,en)=(None,m) ->caller_path price Yf1 p(Ydm false)m ->lower<=clock p ->mapped first ->Yn0 start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bs<=w2n arr ->Yky en bs bo ->88<=w2n(YD bs) ->w2n(YD bs)+24<=w2n bo ->w2n bo<=w2n arr ->exists key ts log buf dir floor,let regions:=Ynn(fun b len=>Yhla bs pl rows n bo arr ts log buf decoded b len \/YevN bs bo b len)key in Ya p(strlit "sender")key/\w2n bs+80<=w2n key/\query_owned regions key/\ w2n arr+128<=floor/\w2n arr+128<=w2n buf/\w2n buf+64<=w2n ts/\ YcH bs pl rows n bo arr ts log buf regions p/\withdrawal_scan_catalog p bs pl rows n bo arr ts log buf ws dir floor/\ FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) /\FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) /\ query_owned(Ynn(YpB bs pl rows n bo arr ts log buf)key)key/\ YcH bs pl rows n bo arr ts log buf(Ynn(YpB bs pl rows n bo arr ts log buf)key)p/\ Yn en ts/\(forall a,w2n bs<=w2n a ->(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->w2n a+8<=w2n ts ->memory p a=memory en a) /\ exists storage,w2n ts+72<=w2n storage/\Yif ts storage p.
Proof.
intros D start guard U P Seed Body Input At Name Fresh Path Time Mf Output Low Sponge Bo Arr EnvRows KeyLo KeyBo BoArr.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as B.
assert(Tm:lower<=clock m)by(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
assert(Te:lower<=clock en)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(Ycn _ _ _ U P)as(Up&Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(Yhmb _ _ Fresh);lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached QG.entry_call start YdM iter ->YzC iter)by(intros iter T R;exact(Input iter ltac:(lia)R)).
destruct(YevM start first(lower+1)bo arr pl rows n bs ws en M B Up Spair Seed Body At Earlier)as(_&Inv&Word&Rows).
set(cells:=fun c:word 64=>c=ws).
destruct(YUe start lower bo arr pl rows n bs cells en m M B U P At Fresh Tm ltac:(exists ws;reflexivity)ltac:(intros c ->;exact Low)Inv)as(Im&Tabs).
assert(Seen:reached Yag en(Ydm false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Mid.
assert(Site:reached QG.entry_call start Qc0.fresh_tx_call en)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(Yei2 start en m lower bs pl rows n bo arr ws M B U P Te Site Fresh(proj2 Inv ws eq_refl)Rows)as(Old&Gap).
destruct(Y1g start en m false lower bo arr pl rows n bs ws M B U P At Fresh Tm(proj2 Inv ws eq_refl)Low)as(ts&log&buf&dir&floor&J&_&_&Fl&Buf&Al&Size&G&Cat&_).
pose proof(YhlU start first(lower+1)bo arr pl rows n bs ws M B Up Spair Seed Body en m decoded ts log buf Ip At Earlier Name Fresh G)as Region.
destruct(ordinary_admission_route_layout input ctxt s0 k m p lower D U P Mid Time Path)as(alloc&key&Head&Heap&Sender&Lift).
destruct(ordinary_sender_allocation_layout start first m alloc lower bs pl rows n bo arr cells ts log buf ws dir floor M B U P Mid Head ltac:(pose proof Tm;lia)Mf Output Im Fl Buf Size G Cat Bo(eq_trans Old Word)Gap)as(Ga&Ca&Words&La).
destruct(Lift bs pl rows n bo arr ts log buf ws dir floor _ Sponge ltac:(lia) (La _(Yhmo m bs pl rows n bo arr ts log buf _(YhlX m bs pl rows n bo arr ts log buf _(YhlZ m bs pl rows n bo arr ts log buf decoded Region)ltac:(pose proof(proj1 Im)as(_&_&_&_&_&_&_&Span&_);lia) (Gap ts log buf G)) (Yhmp start en m lower bs pl rows n bo arr ws M B U P Te Site Fresh(proj2 Inv ws eq_refl)EnvRows ltac:(lia)BoArr ts log buf G)KeyLo KeyBo))Ca)as(Fit&Q&L&C&RecoverWords).
destruct(ordinary_admission_storage input ctxt s0 k first en m p lower bs pl rows n bo arr cells ts log buf ws dir floor D U P Mid Time Path Mf Output Im Fl Buf Size G Cat Sponge Bo(eq_trans Old Word)Gap Site Fresh)as(other&storage&Sender2&_&Qsmall&Lsmall&_&Sl&Rt&Order).
unfold Ya in Sender,Sender2;rewrite Sender in Sender2;injection Sender2 as<-.
pose proof(cut_path_reaches _ _ _ _ _ Path)as R;pose proof(reached_trans _ _ _ _ _ _ Seen R)as FromPre.
pose proof(YJ _ _(proj1 M)_ _ At)as Code.
destruct(Yhkz start first(lower+1)bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)as(obj&recip&Dlo& (Obj&_) &_).
unfold Ya in Name,Obj;rewrite Name in Obj;injection Obj as<-.
destruct(Ytq start en m lower M B Site U P Te Fresh)as(top&Htop&Tsm&_&_&_&FreshWords).
pose proof G as(h&_&_&H&_&_&_&Th&_&Gt&_);rewrite Tsm in Gt;injection Gt as ->.
pose proof Ga as(ah&_&_&Ha&_&_&_&AF&_).
unfold Yn in Heap,Ha;rewrite Heap in Ha;injection Ha as<-.
destruct Inv as((oh&sk&block&ref&_&_&_&_& (Ob&_) &_) &_).
exists key,ts,log,buf,dir,floor;do 8(split;[assumption|]).
split;[rewrite(proj2(Yaj _ _(proj1 block_output_name_checked)_ _ _ _ Code(eq_refl:keeps_key(strlit "bo")YnT Yag=true)FromPre));exact Ob|].
split;[rewrite(proj2(Yaj _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ Code(eq_refl:keeps_key(strlit "journal")Ydu Yag=true)FromPre));exact J|].
split;[exact Qsmall|split;[exact Lsmall|split;[exact Htop|split]]].
- intros a Lo Side Hi;rewrite(RecoverWords a Lo ltac:(lia)),(Words h a H Side ltac:(lia)).
apply FreshWords;unfold sourceBase;change(2701132496<=w2n bs)in Sponge;lia.
- exists storage;exact(conj Order(conj Sl Rt)).
Qed.
End QcHp.
Module QcHq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QoT QcGb QcGe QUc Qpl QTL QcG6 QcFq Qb6R Qc0 QcEj QJ QG QN QT QbV QQ QY Qah Qaw QIY QRv QaN Qku Qgs Qay QhH Qar Qp8 Qad Qae Qol Qak Qai Qan QbX QcGa QaJ QQK Qbg Qb7 QaV QcFA Qau.
Import List.
Import words alignment.
Import lemmas.
Import Qdr Qan Qah Qaw QTL.
Import QRv QaN ProtectedGlobal QD1.
Import Qku QHG Qpl QcG4 QQK Qgs QcFq QbV QoT Qb6R Qol QY Qai Qak QbX QiG Qc0 QaX Qw9 QaJ QavO Qau QaT Qay Qab QN QT QJ QQ QG Qae Qar Qavb QaP Qa7 Qad Qat.
Import panSem.
Import Qau Qae Qa7 Qar Qhl QQ QaT Qah Qad Qai.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import Qbg Qak QQ QY QaV QaX QG Qae Qad.
Import SourceSemantics.
Import Qah QaT QG Qaw QaV Qbg Qak QgU Qan QaJ QbX Qb7 Qab Qfq Qau Qay Qar Qad.
Import alignment.
Import QcG6 QUc Qb6R.
Import extra.
Import SiteTracker QbJ Qb7.
Import QIY Qgs Qbg QaV QcEj QRv Qp8 Qaw Qah QaJ QbX Qad Qab QiG QaN Qat QG QN QT QJ QQ QY Qae.
Import QHG Qak Qol Qc0 Qai QcG6 QbV QRF QcGN QcHp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Example price_before_environment:first_before(Yfu "price")YeU(Ydm false)=Some Yf1.
Proof. vm_compute;reflexivity. Qed.
  Theorem Yhpr input ctxt s0 k first en m e lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let guard:=Ygp first bo arr pl rows n bs ws in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall init,reached QG.entry_call start(Seq Yen YfA)init ->guard init) -> (forall x z r,reached QG.entry_call start Yag x ->evaluate(Yag,x)=(Some(panSem.Return r),z) ->lower+1<=clock z ->guard x ->guard z) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdM iter ->YzC iter) ->reached QG.entry_call start Yag en ->evaluate(Qc0.fresh_tx_call,en)=(None,m) ->caller_path YeU Yee e(Ydm false)m ->lower<=clock e ->mapped first ->Yn0 start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->88<=w2n bs ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+52<=w2n bo ->w2n bo<=w2n arr ->Yky en bs bo ->Yky e bs bo/\Yhjo e bs arr/\ exists be he,let a:=(be+n2w 32)%w in memory e a=memory en a/\ w2n YG<=w2n a/\w2n a+8<=w2n he/\Yn e he/\w2n he<=w2n Yy/\ forall q t,reached Yag en q t ->FLOOKUP(globals t)(strlit "be")=Some(ValWord be) /\ FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\Yhms t bs bo.
Proof.
intros D start guard U P Init Prior Input At Fresh Path Time Mf Seed Low Sponge BaseBs KeyLo KeyHi Arr Rows.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as B.
assert(Te:lower<=clock en)by(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(Ycn _ _ _ U P)as(Up&Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(Yhmb _ _ Fresh);pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached QG.entry_call start YdM iter ->YzC iter)by(intros iter T R;exact(Input iter ltac:(lia)R)).
destruct(Yhkz start first(lower+1)bo arr pl rows n bs ws M B Up Spair Init Prior en At Earlier Ip)as(decoded&recipient&Dec& (Named&Rc&Rng&RF&hp&fp&sp&Ap&_&Room) &Al&KR).
destruct(YwO(Yfu "price")YeU _ _ _ _ _ Path price_before_environment)as(p&Head&Tail).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct(Yhpq input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded D U P Init Prior Input At Named Fresh Head ltac:(lia)Mf Seed Low Sponge ltac:(lia)ltac:(lia)Rows ltac:(lia)ltac:(lia)Arr)as(key&ts&log&buf&dir&floor&Sender&Fit&Q&Fl&Buf&Size&L&C&BoP&J&Qs&Ls&Hts&PriceWords&storage&Above&Empty).
assert(ToM:reached Yag en(Ydm false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ ToM(cut_path_reaches _ _ _ _ _ Head))as ToP.
pose proof(reached_trans _ _ _ _ _ _ ToP(cut_path_reaches _ _ _ _ _ Tail))as ToE.
pose proof(reached_trans _ _ _ _ _ _ At ToP)as Rp.
destruct ProofBatch0117.QcEj.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&Site).
pose proof(Yc3 Yig _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
destruct(Yhmm input ctxt s0 k lower en D U P At Te)as(be&actual&ben&Word0&BenLo&BenHi&BeEnd&Loc).
set(a:=(be+n2w 32)%w)in*.
destruct(Loc _ _ ToP)as(BeP&Bo0&Lbs&Lsk&Lj).
rewrite BoP in Bo0;injection Bo0 as<-.
pose proof(proj1 L)as(h&old&fresh&Ptr&Align&Cap&BsTop&TxTop&BsName&TsName&_).
destruct(YoU input ctxt s0 k out Yf1 p D Ro Site)as(owner&Owner&Sk).
rewrite BsName in Owner;injection Owner as<-.
pose proof(Lbs bs BsName)as BsA;pose proof(Lsk _ Sk)as KeyA;pose proof(Lj _ J)as LogA.
set(reg:=Ynn(fun b len=>Yhla bs pl rows n bo arr ts log buf decoded b len \/YevN bs bo b len)key).
assert(High:forall b len,reg b len ->w2n bs<=w2n b).
{ intros b len[[[[[_ H]|[->_]]|[->_]]|[->_]]|[->_]];lia. }
assert(Own:w2n bs<=w2n(YD bs) ->reg(YD bs)64).
{ intro H;left;left;left;left;split;[apply QhH.active_key_region|exact H]. }
destruct(Yhmq input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf ws dir floor key storage reg D U P Ro Site Tail ltac:(lia)BoP J Sponge ltac:(lia)Arr ltac:(lia)Fl ltac:(lia)Low Size Fit Sender High Own Q L Qs Ls C Above Empty)as(Le&Frame).
assert(Covers:reg(YD bs)(w2n bo-w2n(YD bs)))by(left;right;split;reflexivity).
assert(Inside:YA(YD bs)(w2n bo-w2n(YD bs))a)by(unfold YA;lia).
pose proof(Frame _ _ a Covers Inside ltac:(lia) (or_intror LogA)ltac:(lia))as Ke.
assert(BeforeOutput:w2n a<w2n bo+88)by lia.
pose proof(PriceWords a ltac:(lia) (or_introl BeforeOutput)ltac:(lia))as Kp.
pose proof(proj1 Le)as(he&_&_&He&_&HeCap&_&TsEnd&_).
split.
- intros h0 xs Bind Ready r In b0 len c size Owned Seg.
exact(Yhmr e bs pl rows n bo arr ts log buf reg Le h0 xs Bind Ready r In b0 len c size(or_introl(or_intror Owned))Seg).
- split.
{ refine(Yhjp e bs pl rows n bo arr ts log buf reg Le Covers _ ltac:(lia)Arr).
left;left;right;split;reflexivity. }
exists be,he;fold a.
repeat first[split;[assumption|]|split;[lia|]|split;[exact(eq_trans Ke Kp)|]].
intros q t R;destruct(Loc q t R)as(X&Y&_&_&Journal).
split;[exact X|split;[exact Y|]];intros env Name;rewrite X in Name;injection Name as<-.
exact(conj BeEnd(conj KeyA Journal)).
Qed.
End QcHq.
Module QcHr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcb QG QdT Qb2 Qa4 Qai5 QQ Qah QJ QN QT Qac QU Qaw Qai Qan Qab QaN.
Import lemmas.
Import extra.
Import asm.
Import panLang.
Import Parameters SourceSemantics.
Import QoC QbX QaX QG QQ QN QT QJ QaJ Qai Qac Qa4.
Import alignment.
Import QdT QRO.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Import Parameters.
Import Qaz Qak QQ Qdk Qgj QaX QG Qa4.
Import SourceSemantics.
Import Qah QaT QG Qaw QU Qan Qac Qak QaX Qb2.
Import words alignment.
Import Qdr Qan QaT Qau QaP.
Import ProtectedGlobal QD1.
Import Qku.
Import SiteTracker QbJ.
Import Qp8 Qw9 Qb2 Qlf Qb3Y QcGS Qc4 QoC QVQ QaR QaX Q5u QG QJ QN QT QU QQ Qac Qaw Qah Qai QaJ QbX Qcb Qab QiG Qat QHG Qa4 QaN Qak.
Import QoC QJX QSE QdT Q2O.
Open Scope N_scope.
  Theorem Yhps input ctxt s0 k(sc:state 64 HostMemory.HostMemory)lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YcO sc ->lower<=clock sc ->exists b sys bo arr pl rows n bs cell,reached QG.entry_call start YaO b/\lower<=clock b/\ reached YaO b(Yh guestFn_process_unchecked_system_transaction)sys/\lower<=clock sys/\ globals sys=globals b/\memory sys=memory b/\ FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) /\Ya b(strlit "pl")pl/\ w2n YG<=w2n cell/\w2n cell+8<=w2n bs/\YbR b bo arr pl rows n bs cell.
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as B.
destruct(Yh7c start sc M Site)as(en&mid&Ren&Fresh&Path).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Te.
destruct(YIB start en M Ren)as(init&head&ordinal&ls0&val&last&Seen&ToEn&_).
pose proof(Yay _ _ _ _ ToEn)as Ti.
destruct(Yhn0 input ctxt s0 k init lower(n2w 0)0 D M B U P Seen ltac:(lia)ltac:(lia))as(b&bret&h&hret&Rb&_&Beacon&_&_&Ch&Hist&Ci&_).
pose proof(evaluate_clock _ _ _ _ Hist)as Th.
destruct beacon_call_shape as(S&A).
pose proof Beacon as Run;rewrite A in Run.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid0&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(Yh guestFn_process_unchecked_system_transaction,One)))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as Eq;subst pc.
assert(Rsys:reached YaO b(Yh guestFn_process_unchecked_system_transaction)(set_locals ls(dec_clock b))).
{ assert(CallAt:reached YaO b YjN b)by(rewrite S;eapply reached_child;[apply reached_root|apply seq_left_run]).
eapply reached_child;[exact CallAt|];rewrite A;apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(Ykw _ _ _ _ Run)]]. }
pose proof(evaluate_clock _ _ _ _ Body)as Tb.
assert(Cb:clock(set_locals(locals b)mid0)=clock mid0)by reflexivity.
pose proof(Yay _ _ _ _ Rsys)as Tsb.
destruct(Yhmx input ctxt s0 k b _ lower D Rb Rsys ltac:(lia)U P)as(bo&arr&pl&rows&n&bs&cell&Ws&Pl&Sp&Lo&Cat).
exists b,(set_locals ls(dec_clock b)),bo,arr,pl,rows,n,bs,cell;split;[exact Rb|split;[lia|split;[exact Rsys|split;[lia|split;[reflexivity|split;[reflexivity|]]]]]].
exact(conj Ws(conj Pl(conj Sp(conj Lo Cat)))).
Qed.
End QcHr.
Module Q2n.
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
Import alignment.
Import Base.
Import finite_map alist.
Import words alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Parameters SourceSemantics.
Import alist.
Import option.
Import panSem.
Import panProps.
Import list.
Import QaD Q9q Qgs Qag Qby Qaw QHw QFd QbXR Qan Qah QaJ Qa8 QaE QbXw QQ Qac Qai QJ QqQ QY QG Qbx Qae Qak QN QoC QHv QbX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition Yhpt {F}(start:state 64 F)lower:=forall b initial be,reached QG.entry_call start Ylm b ->reached QG.entry_call start(Seq Yen YfA)initial ->lower<=clock initial ->FLOOKUP(globals b)(strlit "be")=Some(ValWord be) ->memory initial(be+n2w 32)%w=memory b(be+n2w 32)%w.
Theorem Yhpu input ctxt s0 k lower en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yag en ->lower<=clock en ->exists be bo key,(Yevl start lower ->Yhpt start lower ->memory en(be+n2w 32)%w=Word key) /\w2n YG<=w2n key/\w2n key+27<=w2n bo/\ w2n(be+n2w 32)%w+8<=w2n bo/\forall q t,reached Yag en q t ->FLOOKUP(globals t)(strlit "be")=Some(ValWord be) /\FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\ (forall bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->w2n bs+72<=w2n(be+n2w 32)%w) /\ (forall sk,FLOOKUP(globals t)sk_key=Some(ValWord sk) ->w2n sk+64<=w2n(be+n2w 32)%w) /\ (forall log,FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n(be+n2w 32)%w).
Proof.
intros D start U Pv En Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as Base.
destruct(YIB start en M En)as(initial&head&ordinal&ls&rv&last&Init&ToEn&_).
pose proof(Yay _ _ _ _ ToEn)as Te.
destruct(YgOa input ctxt s0 k initial lower D M Base U Pv Init ltac:(lia))as(b&Rb&Route&Loop).
pose proof(YdG _ _ _ _ _ Route)as ToInit;pose proof(Yay _ _ _ _ ToInit)as Ti.
destruct(YXN start b lower M Base U Pv Rb ltac:(lia))as(before&Rbefore&ToB&BeB&Entry).
pose proof(Yay _ _ _ _ ToB)as Tb.
destruct(YX5 input ctxt s0 k lower D U Pv before Rbefore ltac:(lia))as(be&hp&Be&Hp&Room&Digit&Loc).
pose proof(proj1 Loc)as Sponge.
destruct location_keys_checked as(CSk&CJ&CBs&CNib&CWs).
assert(KeepAt:forall key allowed q t,forallb(Qag.entry_ok key allowed)(functions guestAst)=true ->keeps_key key allowed YoY=true ->reached Ylm b q t ->FLOOKUP(globals t)key=FLOOKUP(globals before)key).
{ intros key allowed q t Cl K R;exact(proj2(Yaj _ _ Cl _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))K(reached_trans _ _ _ _ _ _ ToB R))). }
pose proof(path_mapped _ _ _ _ M Rbefore)as Mb;pose proof(path_mapped _ _ _ _ M Rb)as Mfs.
assert(KeepBe:forall q t,reached Ylm b q t ->FLOOKUP(globals t)(strlit "be")=Some(ValWord be)).
{ intros q t R;rewrite(proj2(Yaj _ _ environment_name_checked _ _ _ _(proj1 Mfs) (eq_refl:keeps_key(strlit "be")YnT Ylm=true)R)),BeB;exact Be. }
destruct(Entry(be+n2w 32)%w hp Hp Room)as(Mfirst&BoB).
assert(KeepBo:forall q t,reached Ylm b q t ->FLOOKUP(globals t)(strlit "bo")=Some(ValWord hp)).
{ intros q t R;rewrite(proj2(Yaj _ _(proj1 block_output_name_checked)_ _ _ _(proj1 Mfs) (eq_refl:keeps_key(strlit "bo")YnT Ylm=true)R));exact BoB. }
assert(ToEnF:reached Ylm b Yag en)by exact(reached_trans _ _ _ _ _ _ ToInit ToEn).
destruct(YgNP input ctxt s0 k before lower D U Pv ltac:(lia)Rbefore)as(st&raw&env&hdr&_&_&_&_&EnvName&RawKey&Floor&KeyEnd&cap&Top&Limit&_).
rewrite Be in EnvName;injection EnvName as<-. unfold Yn in Hp;rewrite Hp in Top;injection Top as<-.
exists be,hp,(raw+n2w 32)%w;split.
{ intros Ret KW.
destruct(Yevo input ctxt s0 k en lower D M Base U Pv Ret En Cut)as(earlier&Init2&_&_&Words).
assert(earlier=initial)by(exact(Yeva start earlier initial M Init2 Init));subst earlier.
  assert(Kloop:memory initial(be+n2w 32)%w=memory b(be+n2w 32)%w)by exact(KW b initial be Rb Init ltac:(lia)(KeepBe _ _(reached_root _ _))).
assert(Kentry:memory en(be+n2w 32)%w=memory initial(be+n2w 32)%w).
{ apply(Words hp be(KeepBo _ _ ToInit)(KeepBe _ _ ToInit)Room). }
now rewrite Kentry,Kloop,Mfirst. }
split;[exact Floor|split;[lia|split;[exact Room|]]].
intros q t Rt;pose proof(reached_trans _ _ _ _ _ _ ToEnF Rt)as R.
split;[exact(KeepBe _ _ R)|split;[exact(KeepBo _ _ R)|]].
destruct Loc as(_&_&_&Skey&Jr&Bslot).
split;[intros bs N|split;[intros sk N|intros log N]].
- rewrite(KeepAt _ _ _ _ CBs(eq_refl:keeps_key(strlit "bs")Ydu YoY=true)R)in N;exact(Bslot bs N).
- rewrite(KeepAt _ _ _ _ CSk(eq_refl:keeps_key sk_key Ydu YoY=true)R)in N;exact(Skey sk N).
- rewrite(KeepAt _ _ _ _ CJ(eq_refl:keeps_key(strlit "journal")Ydu YoY=true)R)in N;exact(Jr log N).
Qed.
Theorem Yhpv input ctxt s0 k lower en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yevl start lower ->Yhpt start lower ->reached QG.entry_call start Yag en ->lower<=clock en ->exists be bo key,memory en(be+n2w 32)%w=Word key/\w2n YG<=w2n key/\w2n key+27<=w2n bo/\ w2n(be+n2w 32)%w+8<=w2n bo/\forall q t,reached Yag en q t ->FLOOKUP(globals t)(strlit "be")=Some(ValWord be) /\FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\ (forall bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->w2n bs+72<=w2n(be+n2w 32)%w) /\ (forall sk,FLOOKUP(globals t)sk_key=Some(ValWord sk) ->w2n sk+64<=w2n(be+n2w 32)%w) /\ (forall log,FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n(be+n2w 32)%w).
Proof.
intros D start U P Ret KW At Cut.
destruct(Yhpu input ctxt s0 k lower en D U P At Cut)as(be&bo&key&W&H).
exists be,bo,key;exact(conj(W Ret KW)H).
Qed.
End Q2n.
Module QcHs.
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
Import Qaw QaI Qa5 FrameIterationWork.
Import QaR Qbr Qkh Qdu QaJ.
Import Qoj SiteTracker QbO QY QwG.
Import Qxp QUQ QPW QhK Qak QT Qao Qai Qob QJ Qab QN QG Qjd Qjt QQ Qah Qng QjS.
Import Base.
Import SourceSemantics.
Import QT Qan Qah QQ QbO Qai QJ QY QN QG Qay Qak Qao QjS QcK QcQ.
Import Parameters.
Import extra.
Import Q1p QZE QcK Qxe QFK Qa6 Qaw.
Import QbE7 QbB3 QbB0 QAA Qo0 QbB2 Qai Qab QbO.
Import Qjd SiteTracker.
Import Qjt QjS QQ Qdu QG QJ QN QT QY QUQ Qao Q9b QnL QbQi QPW.
Import list.
Import Qgp QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import Qfx.
Import QbO.
Import QT QN QaP Qao QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad QY.
Import Qak Qa6 QDw QtQ Qwf Qa3 QbF QPa Qgi Qkh Qbr QG Qaw QaR Qah Qj5 Qa5 Qer QaJ QAD Q5S Qai.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qkh Qg1 Qmo.
Import Q1p Qfx QZE QcK QG QQ QT QN QJ Qaw Qah QY Qab QFK Qxe Qai.
Import Q8S FrameIterationWork Qer Qgi QaI Qao.
Import Relations.
Import Qbr Qai QaJ Qa5 FrameIterationWork Qer Qa3 QY QaR QaI.
Import panSem.
Import QbF Qao Qa3 Qab.
Import lemmas.
Import QT QN QQ QdP.
Import asm.
Import Qp5 Qa6 QlW.
Import QjF QfC.
Import alignment.
Import Qr6 QEN Qsu Qcw.
Import QP5.
Import FrameIterationWork.
Import Qzs.
Import Qai QT QN QQ Qao Qa3 QnV Qa6 Qak QY Qah QG QJ Qae.
Import ProtectedGlobal Qau Qa7.
Import Qab QK1 QaN QIs QCE.
Import Qbr.
Import finite_map alist.
Import QN QT QJ QO2 QG QPC Qof Qsu QbJ Qao Qak QBm QQ Qcw Qr6 Qj5 QUU QEN.
Import QY Qa5 FrameIterationWork.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qmo QG QuM Qjf QbX Qe7 QSX Qak.
Import Qa5 FrameIterationWork Qvv QyQ QaR QfC.
Import Qa3 Qgi.
Import ProtectedGlobal.
Import QY QaJ Qke QiY Qad QN QQ QT QJ.
Import alist.
Import panProps.
Import Qf1 Qva.
Import QBE Qsu Qy8 Qa5 QBf QBF QCt.
Import QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QuP QbY.
Import Qet QRx.
Import QUR Qgi QbF QAk.
Import BBJump.
Import BBSwap.
Import BBPc.
Import QgA QV5.
Import BBCopy.
Import Qdu QpX QRT QyY Qb5f Q9O Q9u Qb5g Qb5h QCz.
Import Qcw Qkc QcF Q2i QcK QtQ.
Import QQ3.
Import QPR QTG QE7 Qr6 Qzs Qj6 Qke QT QN QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad QY.
Import Qak.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl Qan Qah QaJ Qeg Qai Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import Qaw QJ9 QLd Qc0 Qfq Qat Qay QKk QcQ QEz Qdr QDu QFV QjH QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import Qgp QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QuK QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae Qeg.
Import Classical.
Import Qkz.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qat Qha.
Import Qiq QSz QaT QjZ QRp QRT Qbs.
Import QbY QuP.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 QqW Qws QoA Qo0 CoreSites3 Qro Qj6 Qgp.
Import QIe LinDom LinRel.
Import QEg QbR1.
Import QRs.
Import Qeg.
Import Q73 QbRb.
Import Qada.
Import Qom QaMh QCy QAm.
Import Qan Qdu QcK Qaqp QwG.
Import QPR SiteTracker QE7 QeN Qr6 Qzs.
Import Qau Qke QiV QTG Qai QY Qbr Qof QaX QaJ Qgq QGW.
Import Q4O.
Import QyQ.
Import FrameIterationWork Qer.
Import Qvv.
Import ProtectedGlobal.
Import QaI QG Qah QD2 QaP.
Import QDw Qwf Qa5 Qgi QtQ Q8C QbJ Qak Qcw Qa3 Qj5 QbF Qaw QdP QlW.
Import QaR QfC Qqm QJ.
Import Qae Qad Qbb Qao Qa6 QN QT Qnr QQ Qab Q2b QPh.
Import SourceAllocation.
Import QUR.
Import QhC Qlf QiQ Qom.
Import QeN Q1B.
Import QlW QjF.
Import QaP Qa6.
Import QBm MessageFields.
Import Qxp Qjt Qjd QjS.
Import QD2 Q2b QkI QRx Qwf.
Import QAk QbF Qng QPW.
Import QtQ Qbr QbO.
Import QfJ Qgi Qa5 Q8R QZ6 QgA QmF QV5.
Import SiteTracker.
Import Qj5.
Import FrameIterationWork.
Import Qa9F Qa3 Qao QEN Qa3D.
Import QbF4 QbY QSX.
Import Qh8 Qhl QbJ Qbb Qha.
Import Qat.
Import QcQ Qai.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Import QQ QY QaX Qae Qad Qah QaT QG Qaw Qak QgU Qan QaJ QbX Qab Qay Qau Qfq Qa7 Qbs.
Import Ast HostMemory.
Import QIs Qadt.
Import Qha.
Import QcQ QjH QAn.
Import Qay QQb.
Import Qnr Qau Qa7.
Import QaP QhS Qeg Qms Qai Qhi Qgq Qj0 Qh8 QaT.
Import QG QaN Qab QbO.
Import QaI QaJ Qae Qan Qak Qc4 Qke QUR Qbs Qad Qlf QeN QmF QY Qom.
Import QAk.
Import Qaw Qah QPa.
Import ProtectedGlobal.
Import FrameIterationWork Qer.
Import Qdu QkI QfJ Qwf QN QT Qao QQ Qa6 Qgi QtQ Qbb Qa3 Qarf QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qg1 Qmo.
Import QZ6.
Import QbCW QbCa QbCZ QgA QbCR QbCg QoA QbCm Qarf Qet QeN QbDQ Qom.
Import QbDU QV5.
Import Qnr QlW.
Import Qiq.
Import QD2 Qr6.
Import QhS.
Import QXi.
Import QadT Qwf Qgi QbCA.
Import QbD4 QfJ QkI QbF.
Import Qjd Qjt Qaqt.
Import QjS QAk Qkh.
Import QgU Qfq QjH.
Import QnV QK1.
Import QUg QtQ.
Import Qgq QiY.
Import Qy8 QaCo QhC.
Import QacZ QIs.
Import ReachReturning Q0g.
Import QO7.
Import Qgv QyQ.
Import ReachKey.
Import Qke QDC QaMp.
Import Qzs.
Import QbS7 QCE.
Import QbS8 Qbr QaR.
Import QbC7 QbC6 Qcw.
Import Q8R QbCJ.
Import BBCall QbC9.
Import QbX.
Import QbY.
Import QtL.
Import Qh8.
Import Qha.
Import QQb Qof QUp Qhi Qeg Qj0.
Import FrameIterationWork.
Import QTO Qf1.
Import QqB Qer Qvv Qa5.
Import Qo4 QAn.
Import Qc0.
Import QKQ QN1.
Import QhK Qb11 QcCm.
Import Qacy.
Import QaMx QZE QBb.
Import Qyl QOH QQg Qaw QcF QbKS QjA Qfx Qbs QaI Qfp Qah Qai QbV QcQ Qay QSD QWs.
Import Qdu QcK.
Import QaT.
Import Qxe QbO.
Import QaX Qa3 Qa6 QIc.
Import Qhl ProtectedGlobal.
Import QbJ QFK QbLX.
Import QpX SiteTracker.
Import Qbb Qat QSM Q6q QiQ QvH Qao Qku QA1 Qb14 Qb17 Qb16 Qb1L Q7X Qan Qc4 QaJ QaN Qol Qak QiG Qlf.
Import Qdr Qau Qa7 Qae QJ Qad QY Qab QQ QG QN QT QaP.
Import QkZ.
Import pan_commonProps.
Import Qay Qat Qfq Qiq QkZ.
Import QZA.
Import QjA QcK Qb0l Qb3g QaN.
Import ProtectedGlobal.
Import Qbb QqB QaP Qhi.
Import Qars.
Import QatT Qdr QBq.
Import QaT.
Import QSM Qxe Qnr Q7X Qaw Qlf Qau Qa7 QbJB Qab QFK QaX QIm Qb1e QoA Qb1h Qb1a Qeg.
Import QN QT QJ QY Qad SiteTracker Qak Qae.
Import QE7 QiQ QeN QEg QQ Qkz Qao QHq Qgp Qc4 QG Qan Qah Qdu QpX QbJp QDB.
Import QbK7 QbJw QbJy QbEa QbEs QiQ Q6q.
Import QSM Qxe Qaw Qay Qc4 Qat.
Import QqW QeN SiteTracker.
Import QpX QZA QaT Qau Qa7 Qlf Q7X QaN QfC QaMp QQ Qdu QjA Qah QWs Qab Qb0l Qak QcQ Qhl QJ QaP QN QT.
Import ProtectedGlobal.
Import Qao QaJ QG Qke QcK QY Qad Qae.
Import HostMemory.
Import QbCs Qa5 Qgv QfC QqB.
Import QeN.
Import QiQ.
Import QmF Qom.
Import QjA QSM Qlf Qao.
Import Qdr QaT Qau Qay Qat Qab Qa7 Qp8 Qb2u.
Import Qbb.
Import ProtectedGlobal.
Import Q6q.
Import SiteTracker Qxe.
Import Qke QiY Qfx.
Import Qdu QaCl QhK QbJ Qc4 QaI QaJ QT Qan QgU QaN QcQ QaMp Qaw Qah QaP QQ QWs Qai Qaqz Qgq QJ QY QN Qae QG Qak Qad.
Import Qao Q7y Qat QaT.
Import Qhl.
Import QcQ Qdu Qab QQ QG Qbs Qae QcF QN QT ProtectedGlobal QcK.
Import Qad QrT QDC QDB QJ QY Qak QiQ Qlf.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import QbIW Qak.
Import Qhl Q6q QcDN Qxe.
Import SiteTracker.
Import ProtectedGlobal.
Import QqB Qbb QaP Qau Qa7 Qlf QG QT QN QJ QY QQ Qao Qbs Qab Qad Qae.
Import Parameters.
Import Qgq QcF QHn Qbs Qat QcDN QQ QT QN QJ QG QY Qab QaN QaX Qom QqB Qae.
Import Qiq QbJ.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 Qad SiteTracker QiQ Qak QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import Qdu.
Import list rich_list.
Import Qj6 QbJ QDC.
Import Q6q Qxe Qan QG Qaw Qe3 QiY Qai Qc4 QT QaN QQ Qab QJ QY Qae Qak Qad QN Qbs.
Import FunctionalExtensionality PropExtensionality.
Import QjA QBb Qfp QaI Qao Qfx Qbb QSM.
Import QcF.
Import Qbs.
Import Qdr QaT Qau Qay QcQ QaP.
Import ProtectedGlobal QD1.
Import Qku Qpl.
Import SiteTracker QbJ.
Import QRv Qb2l QcF7 Qw9.
Import QcFB.
Import Qp8 Qaw Qab.
Import QRL Qat Qan Qae Qah QIY Qlf Qb3K Qad QiG QT QN QJ QbX QQ Qai Qc4 QY QG QVQ QaR QaJ QaX Q5u QHG Qol Qc0 QaN Qak.
Import QVQ QaR Qw9 QiG QcGC Qro Qlf QcG4.
Import Qb3K QcGP QcGR QcGQ.
Import QcFB QcGO QcGN.
Import QRO QaX QSE.
Import Qb29 QaT Qab Qbs QaP QQg Qyl QSD QcHh QjA QSP Qb3Y QcGS Q5S QawV QcGJ QoT QcGM QFd QUc Qpl QbXs QcFq Qc0 QJ QG QN QT QbV QQ QY Qah Qaw QIY QRv QaN Qku Qay Qp8 Q4s QuK Qad Qae Qol Qak Qai Qan QbX QbXr QcGa QaJ QQK QbXx Qau.
Import List.
Import QoT QiG Qc0 Qw9 QavO Qat Qab Qavb QcQ QjH QaP Qa7 Qhl QaT Qau Qay QUc Qol QRv Qku QaN QaX QN QT QWH QbXs Q4s QIY QbXr QQK QiY Qad QcGJ QcGC QRL Qlf QawV Qro QcGO QcGM QcGN.
Import Qaw QFd Qan Qah QaJ QQ Qai QJ QY QG Qae Qak QbX QcHq Q2n.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Opaque guestAst Yi.
  Theorem Yhpw input ctxt s0 k first en m e u lower bs pl rows n bo arr ws array:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let guard:=Ygp first bo arr pl rows n bs ws in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yevl start(lower+1) ->Yhpt start(lower+1) -> (forall init,reached QG.entry_call start(Seq Yen YfA)init ->guard init) -> (forall x z r,reached QG.entry_call start Yag x ->evaluate(Yag,x)=(Some(panSem.Return r),z) ->lower+1<=clock z ->guard x ->guard z) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdM iter ->YzC iter) ->reached QG.entry_call start Yag en ->evaluate(Qc0.fresh_tx_call,en)=(None,m) ->caller_path YeU Yee e(Ydm false)m ->caller_path YEd Yn8 u Yee e ->lower<=clock u ->Yn u array ->mapped first ->Yn0 start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->88<=w2n bs ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+52<=w2n bo ->w2n bo<=w2n arr ->Yky en bs bo ->YhmY u array.
Proof.
intros D start guard U P Ret KW Init Prior Input At Fresh Path Au Time Hp Mf Seed Low Sponge BaseBs KeyLo KeyHi Arr Rows.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(ToM:reached Yag en(Ydm false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ ToM(cut_path_reaches _ _ _ _ _ Path))as ToE.
pose proof(reached_trans _ _ _ _ _ _ ToE(cut_path_reaches _ _ _ _ _ Au))as ToU.
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Au))as Tu.
destruct(Yhpr input ctxt s0 k first en m e lower bs pl rows n bo arr ws D U P Init Prior Input At Fresh Path ltac:(lia)Mf Seed Low Sponge BaseBs KeyLo KeyHi Arr Rows)as(_&_&be&he&Ke&_&Before&He&HeCap&Loc).
destruct(Ycn _ _ _ U P)as(Up&Spair).
destruct(Yhpv input ctxt s0 k(lower+1)en D Up Spair Ret KW At ltac:(pose proof(Yhmb _ _ Fresh);pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia))as(env&output0&ben&Word0&BenLo&BenHi&_&Names).
destruct(Names _ _ ToU)as(En&Out&_);destruct(Loc _ _ ToU)as(En0&Out0&_).
rewrite En0 in En;injection En as<-;rewrite Out0 in Out;injection Out as<-.
set(a:=(be+n2w 32)%w)in*.
pose proof(YgOU start e u a he M(reached_trans _ _ _ _ _ _ At ToE)Au He Before HeCap)as Ku.
destruct(YdIV _ _ start u lower address_allocation_after_record M(Yab _ _ _ D)U P(reached_trans _ _ _ _ _ _ At ToU)Time)as(output&top&BoU&Htop&_&Limit).
destruct(Loc _ _ ToU)as(BeU&Output&_);rewrite Output in BoU;injection BoU as<-.
unfold Yn in Hp;rewrite Hp in Htop;injection Htop as<-.
exists be,ben;split;[exact BeU|split;[change(memory u a=Word ben);rewrite Ku,Ke;exact Word0|split;[exact BenLo|lia]]].
Qed.
Theorem Yhpx input ctxt s0 k(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let guard:=Ygp first bo arr pl rows n bs ws in let inv:=Ylp bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yevl start(lower+1) ->Yhpt start(lower+1) -> (forall init,reached QG.entry_call start(Seq Yen YfA)init ->guard init) -> (forall u v r,reached QG.entry_call start Yag u ->evaluate(Yag,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdM iter ->YzC iter) ->mapped first ->Yn0 start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->88<=w2n bs ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YD bs)+64<=w2n arr+128 -> (forall pre,reached QG.entry_call start Yag pre ->lower+1<=clock pre ->inv pre ->Yky pre bs bo) ->forall pre mid e a mv,reached QG.entry_call start Yag pre ->inv pre ->evaluate(Qc0.fresh_tx_call,pre)=(None,mid) ->caller_path YeU Yee e(Ydm false)mid ->lower<=clock e ->caller_path Yl4 Ykh a Yee e ->caller_path Yl4 Ykh a(Ydm false)mid ->lower<=clock a ->Yn a mv ->w2n mv<=w2n Yy ->warming_anchor_inputs a/\YU7 e.
Proof.
intros D start guard inv U P RetAt KW Init Body Input Mf Seed Low Sponge Bs88 BeforeKey KeyBound BsBo BoArr Code EnvRows pre mid e a mv At Ipre Fresh Path TimeE Msg MsgMid TimeA Ha Limit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tf.
destruct(Yhmd input ctxt s0 k first pre mid e lower bs pl rows n bo arr ws D U P Init Body Input At Fresh Path TimeE Mf Seed Low Sponge BsBo BoArr Code)as(Gap&RowsE&Kept&RecipientSeed&tx&ts&Name&Ne&H&Ts&Keep&Keys&Band).
split;[|exact RecipientSeed].
assert(Mid:reached QG.entry_call start(Ydm false)mid)by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(EnvRows pre At ltac:(pose proof(Yhmb _ _ Fresh);lia)Ipre)as GapPre.
refine(Yhma input ctxt s0 k pre e a lower tx ts mv D U P Input At ltac:(lia)Name H(reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ Path))Ne Keys Band Keep Msg TimeA Ha Limit _).
intros u array Ou Hp.
destruct(YwO _ _ _ _ _ _ _ Msg(proj1 lr_checks))as(other&Early&Tail).
pose proof(Y0N _ _ other u _ _ Early Ou)as ->.
exact(Yhpw input ctxt s0 k first pre mid e u lower bs pl rows n bo arr ws array D U P RetAt KW Init Body Input At Fresh Path Ou ltac:(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail));lia)Hp Mf Seed Low Sponge Bs88 BeforeKey KeyBound BoArr GapPre).
Qed.
End QcHs.
Module QcHt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QkU QT Qaa QaoL Q0b QcJ QgN QQ Qai Qc0 QJ Qbi QN QG QaT Qd9 QjB Qae Qa0 Qfj Qcu Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Local Abbreviation getcode:=(Yh guestFn_get_code).
Theorem Yhpy {F}(start s t:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc0.fresh_tx_call s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->evaluate(Qc0.fresh_tx_call,s)=(None,t) -> (forall bs h,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Yn s h ->sourceBase<=w2n bs/\w2n bs+80<=w2n h/\YcM s bs) ->Yaw t.
Proof.
intros M B At U P Time Run Prior bs tx BG TG.
destruct(Ytq start s t lower M B At U P Time Run)as(base&H&Ts&G&Dom&Byte&Mem).
rewrite TG in Ts;injection Ts as<-;rewrite G in BG.
destruct(Prior bs tx BG H)as(Low&Above&h&r&Hr& (D&Cell) &R&W).
unfold Yn in Hr;rewrite H in Hr;injection Hr as<-.
destruct(YPm start s t M B At Run)as(owner&stop&_&Floor&Tx&Ptr&A&Cap&Rows).
rewrite TG in Tx;injection Tx as<-.
destruct(YeVr start s t M B At Run)as(owner&Tx&Fl).
rewrite TG in Tx;injection Tx as<-.
split;[exact Fl|split].
- intros spec I.
destruct(YdsW t tx(Yac tx(n2w 72))stop stop tx_rows spec ltac:(lia) (N.le_refl _) (tx_row_compatible _ I)I Rows)as(q&Sq&Tq&_).
exists stop,q;exact(conj Ptr(conj(proj2 Sq)Tq)).
- exists stop,r;split;[exact Ptr|split;[split;[now rewrite Dom|]|split;[|exact W]]].
+unfold sourceBase in Low;unfold Yj in*;rewrite Mem;[exact Cell| |];rewrite Yo by(pose proof(w2n_lt tx);lia);lia.
+apply(Yrr t tx stop r ltac:(lia));apply(YeM s t tx r R Dom Byte).
intros b len x Seg[L End];pose proof(proj1 R)as(Base&Width&Str&Contents).
destruct(YcF s tx _ _ _ _ Contents Base Str b len Seg)as(Lb&_&Roof).
apply Mem;lia.
Qed.
End QcHt.
Module QcHu.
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
Import Qck QSG Qat Qku QZ Qcb QIY Qpl Qan QcHt QaJ QgN QaN QQ Qai Qol Qc0 QJ QXx QN QG Qae Qak QiG Qcu.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Import alignment.
Definition Y6P(start pre m e first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws(cells:word 64->Prop):Prop:=reached QG.entry_call start Yag pre/\ evaluate(Qc0.fresh_tx_call,pre)=(None,m) /\ caller_path YeU Yee e(Ydm false)m/\lower<=clock e/\ mapped first/\YbR first bo arr pl rows n bs ws/\Yehw start first bs pl rows n bo arr/\ Yn0 start first bo arr/\w2n YG<=w2n pl/\ (exists c,cells c) /\(forall c,cells c ->w2n c+8<=w2n bs) /\ Ylp bo arr pl rows n bs cells pre/\ Yj m bo 24=Yj first bo 24/\ (forall tx log buf,Ya2 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YHD m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
Theorem Yhpz start pre m e first lower bs pl rows n bo arr ws cells:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Y6P start pre m e first lower bs pl rows n bo arr ws cells ->YcM pre bs ->Yaw m.
Proof.
intros M B U P(At&Fresh&Path&Time&_&_&_&_&Sponge& (c&C) &_& (_&Cats) &_)Link.
assert(Fsite:reached QG.entry_call start Qc0.fresh_tx_call pre)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Cut:lower<=clock pre)by(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
apply(Yhpy start pre m lower M B Fsite U P Cut Fresh).
intros block h Bg H.
destruct(Cats c C)as((Bg0&_&Pl&_) &_& (hp&log&buf&items&r&Ptr&_&_&_&_&_&_&_&_&Bounds&_) &_).
rewrite Bg0 in Bg;injection Bg as<-.
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
assert(Base:sourceBase<=w2n YG)by(vm_compute;discriminate).
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl)))as(_&_&End).
split;[lia|exact(conj End Link)].
Qed.
End QcHu.
Module QF6.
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
Import QawV QUL QZ QU QIY Qlf QaN Qol Qdi Qa4 QaQ QN QRv Ql9 QcFB.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Import alignment.
Local Example sender_after_environment:spine_slot Yl4(strlit "sender")Yee=true/\ spine_slot YnH(strlit "sender")Ykh=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yhq0 {F}(m e site:state 64 F):caller_path YeU Yee e(Ydm false)m ->caller_path YnH YcO site(Ydm false)m ->FLOOKUP(locals site)(strlit "sender")=FLOOKUP(locals e)(strlit "sender").
Proof.
intros ToE Path.
destruct(YwO Yl4 YnH _ _ _ _ _ Path(proj1 ordinary_message_cuts))as(a&ToA&After).
destruct(YwO YeU Yl4 _ _ _ _ _ ToA(proj2 ordinary_message_cuts))as(e0&Env&Tail).
pose proof(Y0N _ _ _ _ _ _ Env ToE)as ->.
exact(eq_trans(Yym _ _ _ _ _ _ After(proj2 sender_after_environment)) (Yym _ _ _ _ _ _ Tail(proj1 sender_after_environment))).
Qed.
Definition Y2o {F}(site:state 64 F):=exists bs tx msg fence first key,FLOOKUP(globals site)(strlit "bs")=Some(ValWord bs) /\ FLOOKUP(globals site)(strlit "ts")=Some(ValWord tx) /\ Ya site(strlit "m")msg/\Ya site(strlit "sender")key/\ Yj site msg 16=Word key/\Yh9 site bs tx msg fence first key.
Lemma Yhq1 {F}(site:state 64 F)bs tx msg fence first key owns:YaV site bs tx msg fence first owns ->owns key 24 ->aligned 3 key ->Ya site(strlit "m")msg ->Ya site(strlit "sender")key ->Yj site msg 16=Word key ->Y2o site.
Proof.
intros Tables Region Align M Name Cell.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&B&T&_).
exists bs,tx,msg,fence,first,key.
refine(conj B(conj T(conj M(conj Name(conj Cell(conj Align _)))))).
exists owns;exact(conj(YAe site bs tx msg fence first owns Tables)Region).
Qed.
End QF6.
Module QcHv.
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
Import QAM Qb2 Qku QUL QcF8 QZ QU Qb2W Qcb Qpb Qaw QIY Qpl Qlf Qan Qaa Qah QaJ QAy QaN QQ QcFF QcFX QRL Qlj QHG QcFa Qai Qol Qaf Qc0 QJ QXx Qa4 QY QN Qb36 Qb2v QG Qae Qak QiG QcFY QhX Qb3K QcFD QcFB QcFA QHf QcF9 Qad.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Import alignment.
Import Qcu QcHu.
Definition Yhq2 {F}(sc:state 64 F):Prop:=forall msg key,Ya sc(strlit "m")msg ->Yj sc msg 16=Word key ->aligned 3 key.
Import QF6.
Definition Yhq3(start site:state 64 HostMemory.HostMemory)lower:=Yhq2 site/\ exists e,reached QG.entry_call start Yee e/\ reached Yee e YcO site/\lower<=clock e/\ (Yaw e ->Yaw site) /\ Y2o site/\ exists pre m first bs pl rows n bo arr ws cells,Y6P start pre m e first lower bs pl rows n bo arr ws cells.
Theorem Yhq4 input ctxt s0 k b first lower bs pl rows n bo arr ws cells:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let inv:=Ylp bo arr pl rows n bs cells(F:=HostMemory.HostMemory)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaO b ->lower<=clock b ->Ya b(strlit "pl")pl ->mapped first ->YbR first bo arr pl rows n bs ws ->Yehw start first bs pl rows n bo arr ->Yn0 start first bo arr ->(exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) -> (forall pre mid e a mv,reached QG.entry_call start Yag pre ->inv pre ->evaluate(Qc0.fresh_tx_call,pre)=(None,mid) ->caller_path YeU Yee e(Ydm false)mid ->lower<=clock e ->caller_path Yl4 Ykh a Yee e ->caller_path Yl4 Ykh a(Ydm false)mid ->lower<=clock a ->Yn a mv ->w2n mv<=w2n Yy ->warming_anchor_inputs a/\YU7 e) ->forall pre m site,reached QG.entry_call start Yag pre ->inv pre ->Yj pre bo 24=Yj first bo 24/\Ypz pre bs bo arr ->evaluate(Qc0.fresh_tx_call,pre)=(None,m) ->caller_path YnH YcO site(Ydm false)m ->lower<=clock site ->inv m ->YeXz bo arr pl rows n bs cells m -> (forall msg,Ya site(strlit "m")msg ->YbW site msg 152/\YbW site msg 160) /\ inv site/\ ((forall e,caller_path YeU Yee e(Ydm false)m ->lower<=clock e ->Ypz e bs bo arr) ->Ypz site bs bo arr) /\exists e,caller_path YeU Yee e(Ydm false)m/\ lower<=clock e/\Yelw e site/\Yj site bo 24=Yj e bo 24/\ (forall h x,Yn e h ->w2n YG<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x) /\ (forall prop,YuI e bs prop ->YuI site bs prop) /\ (forall protected,88<=w2n protected ->w2n protected<=w2n arr -> (Yhjr e bs pl rows n bo arr protected/\YU7 e/\Yg38 e bs) ->Yhjt e lower ->forall c,cells c ->Yhq3 start site lower).
Proof.
intros D start inv U P Beacon Cut Name Mf Catalog Receipt Seed Cells Low Warm.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YzT input ctxt s0 k b lower pl D U P Beacon Cut Name)as Digits.
destruct(YnR input ctxt s0 k b lower D U P Cut Beacon)as(other&hdr&block&count&_&Nib&Sponge&Pl&_).
unfold Ya in Name,Pl;rewrite Name in Pl;injection Pl as<-.
intros pre m site At Initial ReceiptPre Fresh Path TimeS Im Tables.
assert(Mid:reached QG.entry_call start(Ydm false)m)by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof Receipt as(pub&rcs&receipt_count&_&_&_&Order&Before&RcEnd&_).
destruct ReceiptPre as(PtrPre&SepPre).
pose proof Cells as(c&C);pose proof Initial as(_&Cats).
assert(Fsite:reached QG.entry_call start Qc0.fresh_tx_call pre)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(Yei2 start pre m lower bs pl rows n bo arr c M(Yab _ _ _ D)U P ltac:(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia)Fsite Fresh(Cats c C)SepPre)as(Keep&Gap).
pose proof(eq_trans Keep PtrPre)as Ptr.
set(slot:=(bo+n2w 24)%w).
assert(Slot:w2n slot=w2n bo+24).
{ unfold slot;apply Yo;pose proof(proj1 Initial)as(hp&buf&bs0&tab&_&_&_&Bound&_);pose proof(w2n_lt arr);lia. }
set(watch:=fun(e:state 64 HostMemory.HostMemory)(x:word 64)=>w2n YG<=w2n x/\forall h,Yn e h ->w2n x+8<=w2n h).
assert(Hits:forall e a u mv,caller_path YeU Yee e(Ydm false)m ->lower<=clock e ->caller_path Yl4 Ykh a Yee e ->Yn a mv -> (forall h,Yn e h ->w2n h<=w2n mv) ->reached Ykh a YQa u ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") -> (forall x,88<=w2n x ->w2n x+8<=w2n mv ->memory u x=memory a x) ->exists key,Ya u(strlit "sender")key/\forall protect,Yejl u key protect).
{ intros e a u mv EnvPath CutE ToA Ha Bound R Send MemKeep.
destruct(YhkS input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh EnvPath CutE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap c C)as(out&p&q&tx&log&buf&dir&floor&key&_&_&_&Tail&Align&_&Sq&_&_&_&Present&Layout&SB&Lower).
assert(Se:Ya e(strlit "sender")key)by(unfold Ya;rewrite(Yym _ _ _ _ _ _ Tail(proj1 environment_sender_slots));exact Sq).
destruct(YelH start e a u bs pl rows n bo arr tx log buf key mv _ M(Yab _ _ _ D) (reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ EnvPath))ToA R Bound Send MemKeep Layout(or_intror(conj eq_refl eq_refl))Align SB ltac:(lia)Se Present)as(Named&Hit).
exists key;split;[exact Named|intro protect;exact(Yel2 u tx key _ Hit)]. }
enough(R:(forall msg,Ya site(strlit "m")msg ->YbW site msg 152/\YbW site msg 160) /\inv site/\((forall e,caller_path YeU Yee e(Ydm false)m ->lower<=clock e ->Ypz e bs bo arr) ->Ypz site bs bo arr) /\ exists e,caller_path YeU Yee e(Ydm false)m/\lower<=clock e/\ inv e/\Yelw e site/\Yelv e site/\forall x,watch e x ->memory site x=memory e x).
{ destruct R as(Lk&I&Rows&e&ToE&TimeE&Ie&Data&AtMessage&Preserved);split;[exact Lk|];split;[exact I|split;[exact Rows|exists e;split;[exact ToE|split;[exact TimeE|split;[exact Data|split]]]]].
- apply(Preserved slot);split;[pose proof Catalog as((_&_&PlEnd&_) &_);lia|].
intros h H;pose proof(proj2 Ie c C)as(_&_& (eh&log&buf&items&r&He&_&_&_&BL&BH&_) &_).
unfold Yn in H,He;rewrite H in He;injection He as<-.
pose proof(proj1 Ie)as(h0&kb&bs0&tab0&_&_&_&Bound&_);lia.
- assert(Older:forall h x,Yn e h ->w2n YG<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x).
{ intros h x H Floor Room;apply Preserved;split;[exact Floor|].
intros h' H';pose proof(eq_trans(eq_sym H)H')as E;injection E as<-;exact Room. }
split;[exact Older|split].
{ intros prop R0;refine(Yhjn e site bs pl rows n bo arr c prop(proj2 Ie c C)_ Data Older R0).
pose proof Catalog as((_&_&EndPl&_) &_);lia. }
intros protected LoProtected HiProtected(GapE&RecipientSeed&InBlock)Count d Dd.
destruct(ordinary_transaction_environment_named_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh ToE TimeE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap d Dd)as(tx&log&buf&dir&floor&key&storage&J&B&_&BufLo&EndB&Floor&_&SenderQuery&StorageLo&L&Scan&Empty&SenderE&_).
pose proof(cut_path_reaches _ _ _ _ _ Path)as ToSite.
pose proof(cut_path_reaches _ _ _ _ _ ToE)as Env.
assert(LocalSite:reached Yag pre YcO site)by(eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|exact ToSite]).
pose proof(YJ _ _(proj1 M)_ _ At)as PreCode.
pose proof Data as((fence&h&Fence&Limit) &_);pose proof(proj1 L)as Group.
assert(SB:w2n YG<=w2n bs)by(pose proof Catalog as((_&_&PlEnd&_) &_);lia).
destruct(AtMessage fence Fence RecipientSeed)as(msg&YhkU&Named&WarmTables&Value&Origin).
pose proof Data as(_&_&Dom&Byte&Globals).
destruct(Yhjx e site bs pl rows n bo arr tx log buf msg fence YhkU _ key L Fence SenderE SenderQuery Dom Byte ltac:(apply Globals;cbn[List.In Yha];tauto)ltac:(apply Globals;left;reflexivity)ltac:(intros x Lo Hi;apply(Older fence x Fence);lia)WarmTables Origin)as(SenderCell&Query&Owned).
destruct(YhkS input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh ToE TimeE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap d Dd)as(out&p&q&tx0&log0&buf0&dir0&floor0&key0&_&_&_&Tail&Align&_&Sq&_).
assert(Se:Ya e(strlit "sender")key0)by(unfold Ya;rewrite(Yym _ _ _ _ _ _ Tail(proj1 environment_sender_slots));exact Sq).
assert(Aligned:aligned 3 key).
{ unfold Ya in SenderE,Se;rewrite SenderE in Se;now injection Se as<-. }
assert(Reserve:Y2o site).
{ refine(Yhq1 site bs tx msg fence YhkU key _ Owned _ Aligned Named _ SenderCell).
- right;right;auto.
- unfold Ya;rewrite(Yhq0 m e site ToE Path);exact SenderE. }
split;[|exists e;split;[exact(reached_trans _ _ _ _ _ _ Mid Env)|split;[exact(proj1(proj2 Data))|split;[exact TimeE|]]]].
2:{ split.
2:{ split;[exact Reserve|];exists pre,m,first,bs,pl,rows,n,bo,arr,ws,cells.
exact(conj At(conj Fresh(conj ToE(conj TimeE(conj Mf(conj Catalog(conj Receipt(conj Seed(conj Sponge(conj Cells(conj Low(conj Initial(conj Ptr Gap))))))))))))). }
apply(Yely e site bs pl rows n bo arr tx log _ Group Data).
intros hh x H LowX;apply(Older hh x H);lia. }
intros m0 k0 Nm Cell.
unfold Ya in Nm,Named.
rewrite Named in Nm;injection Nm as<-.
rewrite SenderCell in Cell;now injection Cell as<-. }
assert(InvE:forall e,caller_path YeU Yee e(Ydm false)m ->lower<=clock e ->inv e).
{ intros e EnvPath CutE;exact(YhkR input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh EnvPath CutE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap Digits Nib). }
enough(R:(forall msg,Ya site(strlit "m")msg ->YbW site msg 152/\YbW site msg 160) /\inv site/\ ((forall e,caller_path YeU Yee e(Ydm false)m ->lower<=clock e ->Ypz e bs bo arr) ->Ypz site bs bo arr) /\ exists e,caller_path YeU Yee e(Ydm false)m/\ lower<=clock e/\ Yelw e site/\Yelv e site/\forall x,watch e x ->memory site x=memory e x).
{ destruct R as(Lk&I&Rows&e&E&T&KeepE);exact(conj Lk(conj I(conj Rows(ex_intro _ e(conj E(conj T(conj(InvE e E T)KeepE))))))). }
refine(ordinary_environment_warming_frame_links start m site lower bo arr pl rows n bs cells watch(fun e h _ _ _ H x W=>conj(proj1 W)(proj2 W h H))M(Yab _ _ _ D)U P Mid ltac:(pose proof TimeS;lia)Path Cells Sponge ltac:(lia)_ _ _).
- intros e EnvPath CutE.
pose proof(InvE e EnvPath CutE)as Ie.
split;[exact Ie|].
pose proof(proj2 Ie c C)as Cat;pose proof Cat as((_&_&PlBs&_) &_).
intros row tab Member RowSlot;pose proof(Yhjm e bs pl rows n bo arr c Cat row tab Member RowSlot);lia.
- intros e a mv EnvPath CutE EtoA ToA Ta Ha Limit OrderA.
destruct(Warm pre m e a mv At Initial Fresh EnvPath CutE EtoA ToA Ta Ha Limit)as((CountA&RowsA) &Recipient).
split;[exact CountA|];intros sn s1 tab R Edge Tab.
split;[exact(RowsA sn s1 tab R Edge Tab)|].
exact(Yelu start e a sn s1 mv tab M(Yab _ _ _ D) (reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ EnvPath))EtoA Ha Limit OrderA Recipient R Edge Tab).
- intros e a u mv EnvPath CutE ToA _ Ha Bound R Send MemKeep.
destruct(Hits e a u mv EnvPath CutE ToA Ha Bound R Send MemKeep)as(key&Named&Pair).
exists key;split;[exact Named|split;[apply Pair|intros;apply Pair]].
Qed.
End QcHv.
Module QcHw.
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
Import words.
Import asm.
Import alignment.
Import Qb2 QbX Qku QU Qcb Qaw QIY Qpl Qlf Qan QcGh QcHv Qah QaJ Q2O QQK QcGY QaN QQ QcFF QoT Qai Qol Qc0 QJ QXx Qa4 QN QG Qay Qae Qak QiG Qb3K QcFB QcFA QHf Qad.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Theorem Yhq5 input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let inv:=Ylp bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaO b ->lower<=clock b ->Ya b(strlit "pl")pl ->mapped first ->YbR first bo arr pl rows n bs ws ->Yehw start first bs pl rows n bo arr ->Yn0 start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr -> (forall init,reached QG.entry_call start(Seq Yen YfA)init ->Ygp first bo arr pl rows n bs ws init) -> (forall u v rv,reached QG.entry_call start Yag u ->evaluate(Yag,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->Ygp first bo arr pl rows n bs ws u ->Ygp first bo arr pl rows n bs ws v) -> (forall pre mid e a mv,reached QG.entry_call start Yag pre ->inv pre ->evaluate(Qc0.fresh_tx_call,pre)=(None,mid) ->caller_path YeU Yee e(Ydm false)mid ->lower<=clock e ->caller_path Yl4 Ykh a Yee e ->caller_path Yl4 Ykh a(Ydm false)mid ->lower<=clock a ->Yn a mv ->w2n mv<=w2n Yy ->warming_anchor_inputs a/\YU7 e) -> (forall pre mid e,reached QG.entry_call start Yag pre ->inv pre ->evaluate(Qc0.fresh_tx_call,pre)=(None,mid) ->caller_path YeU Yee e(Ydm false)mid ->lower<=clock e ->Yhjr e bs pl rows n bo arr bo/\YU7 e/\Yg38 e bs/\Yhjt e lower) ->forall sc,reached QG.entry_call start YcO sc ->lower<=clock sc ->Yhq3 start sc lower.
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Init Body Warm EnvS sc Site TimeS.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as B.
destruct(Yh7c start sc M Site)as(en&mid&Ren&Fresh&Path).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tsm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tme.
destruct(YevM start first lower bo arr pl rows n bs ws en M B U P Init Body Ren ltac:(lia))as(Men&Ien&Word&Rows).
destruct(YUe start lower bo arr pl rows n bs(fun c=>c=ws)en mid M B U P Ren Fresh ltac:(lia) (ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Ien)as(Im&Tables).
destruct(Yhq4 input ctxt s0 k b first lower bs pl rows n bo arr ws(fun c=>c=ws)D U P Beacon TimeB Name Mf Catalog Receipt Seed(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Warm en mid sc Ren Ien(conj Word Rows)Fresh Path TimeS Im Tables)as(Lk&_&_&e&PathE&TimeE&_&_&_&_&Cat).
destruct(EnvS en mid e Ren Ien Fresh PathE TimeE)as(Prot&RS&IR&Cnt).
exact(Cat bo BoLo BoArr(conj Prot(conj RS IR))Cnt ws eq_refl).
Qed.
Theorem Yhq6 input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let inv:=Ylp bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaO b ->lower<=clock b ->Ya b(strlit "pl")pl ->mapped first ->YbR first bo arr pl rows n bs ws ->Yehw start first bs pl rows n bo arr ->Yn0 start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n(YD bs)+64<=w2n arr+128 -> (forall init,reached QG.entry_call start(Seq Yen YfA)init ->Ygp first bo arr pl rows n bs ws init) -> (forall u v rv,reached QG.entry_call start Yag u ->evaluate(Yag,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->Ygp first bo arr pl rows n bs ws u ->Ygp first bo arr pl rows n bs ws v) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdM iter ->YzC iter/\iteration_descriptor_ceiling iter) -> (forall pre mid e a mv,reached QG.entry_call start Yag pre ->inv pre ->evaluate(Qc0.fresh_tx_call,pre)=(None,mid) ->caller_path YeU Yee e(Ydm false)mid ->lower<=clock e ->caller_path Yl4 Ykh a Yee e ->caller_path Yl4 Ykh a(Ydm false)mid ->lower<=clock a ->Yn a mv ->w2n mv<=w2n Yy ->warming_anchor_inputs a/\YU7 e) ->forall sc,reached QG.entry_call start YcO sc ->lower<=clock sc ->Yhq3 start sc lower.
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Sponge BsBo Code Init Body Spans Warm.
apply(Yhq5 input ctxt s0 k b first lower bs pl rows n bo arr ws D U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Init Body Warm).
intros pre mid e Rpre _ Fresh Path Time.
exact(Yhmw input ctxt s0 k first lower bs pl rows n bo arr ws D U P Init(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia)Gu)Spans Mf Seed Low Sponge BsBo BoArr Code pre mid e Rpre Fresh Path Time).
Qed.
End QcHw.
Module QcHx.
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
Import QN QT QJ QQ QG Qac QY QoC QqQ QbX QaX QaN QeA QcY.
Import alignment.
Import SourceSemantics.
Import QwN Qk4 QdT Qb2 Quo QoT Qlj Qpb QiG QP9 QjB QCW Qcb Qb15 QbXu QaJ Qai Qab QY Qaf.
Import SourceSemantics Parameters.
Import QoT Qpb Qcb Qau QJ Qaf QQ Qac QY Qai QbX QiG QdT Qb2 Qlj QN QT QwN QqQ Quo QP9 QjB QCW QeA QaX Qk4 Qw9 QG QaJ Qab QaN.
Import Parameters SourceSemantics.
Import QwN QbXu QeA QoC QqQ QbX QaX QaJ QcY QhS Qeg Qms Qaec Qof QgU Qdu Qhi QbJ Qagc QT QN QJ Qaf QhK QG QY QQ Qbb QaP Qai Qgq QaN Qac QaMp.
Import ProtectedGlobal Qc4.
Import words alignment.
Import QT QN QJ QG QhK QY QQ QaP Qc4 QgU QaN Qdu Qac Qbb Qaf.
Import alist.
Import option.
Import QT QaP QQ Qac QJ Qab QN QY Qc4 QbXu QUc QbXw QdT Qdz QeO QRO Qaf QcY QSE.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Lemma open_declaration {F} mark target(u s:state 64 F)k sh e q:mark(Dec k sh e q)=false ->caller_path mark target u(Dec k sh e q)s ->exists v,eval s e=Some v/\sh=shape_of v/\caller_path mark target u q(set_var k v s).
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.
  Lemma Yhq7 {F} root(start fin:state 64 F)target p s(P:state 64 F->Prop): (forall a b,Yl b=Yl a ->P a ->P b) -> (forall a u v,Yhmy a=true ->reached root start a u ->evaluate(a,u)=(None,v) ->clock fin<=clock v ->P u ->P v) ->caller_path Ylu target fin p s ->history_tail_check p=true ->code s=Yi ->reached root start p s ->clock fin<=clock s/\(P s ->P fin).
Proof.
intros Same Effect Way;induction Way;intros Check Code Root.
- split;auto using N.le_refl.
- cbn[history_tail_check]in Check;rewrite H in Check.
destruct(IHWay Check Code(reached_child _ _ _ _ _ _ Root(dec_run _ _ _ _ _ _ H0 H1)))as(Time&Keep).
split;[exact Time|intro Init;apply Keep;exact(Same s(set_var k v s)eq_refl Init)].
- cbn[history_tail_check]in Check;rewrite H in Check;apply andb_true_iff in Check as(Left&Tail).
destruct(IHWay Tail(eq_trans(evaluate_code_invariant _ _ _ _ H0)Code) (reached_child _ _ _ _ _ _ Root(seq_right_run _ _ _ _ H0)))as(Time&Keep).
split;[eapply N.le_trans;[exact Time|exact(evaluate_clock _ _ _ _ H0)]|intro Init;apply Keep].
apply orb_true_iff in Left as[Read|Allowed].
+eapply Same;[exact(YDy(fun x:state 64 F=>x)no_reads ltac:(intros f Bad;discriminate Bad)_ Read _ _ _ Code H0)|exact Init].
+eapply Effect;[exact Allowed|eapply reached_child;[exact Root|apply seq_left_run]|exact H0|exact Time|exact Init].
- cbn[history_tail_check]in Check;rewrite H in Check;discriminate Check.
Qed.
  Theorem Yhq8 input ctxt s0 k b(first initial:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws(x:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let J:=fun s=>Ygp first bo arr pl rows n bs ws s/\Yky s bs bo/\memory s x=memory first x in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->88<=w2n bo ->w2n bs<=w2n bo ->w2n x+8<=w2n bo ->w2n bs+72<=w2n x ->reached QG.entry_call start YaO b ->Yl first=Yl b ->J first -> (forall bret,evaluate(YjN,b)=(None,bret) ->lower<=clock bret ->J b ->J bret) -> (forall h hret,reached Ylm b Yjo h ->evaluate(YgE,h)=(None,hret) ->lower<=clock hret ->J h ->J hret) ->reached QG.entry_call start(Seq Yen YfA)initial ->lower<=clock initial ->J initial.
Proof.
intros D start J M B U P Low Before XBo XBs R Fm Initial BeaconJ HistJ Site Time.
assert(Same:forall u v,Yl v=Yl u ->J u ->J v).
{ intros u v E(G&Gap&W);split;[exact(YevL first bo arr pl rows n bs ws u v E G)|split].
- change(Yky(Yl v)bs bo);rewrite E;exact Gap.
- change(memory(Yl v)x=memory first x);rewrite E;exact W. }
destruct(YK9 start initial M Site)as(b0&At&Path).
assert(E0:b0=b)by(exact(Yfl start b0 b(proj1 M)At R));subst b0.
pose proof(proj1(path_mapped _ _ _ _ M At))as CodeD.
pose proof(Yts _ _ _ _ _ b initial systems_loop_route(proj1 system_effects_checked)CodeD Path)as Way.
change(caller_path Ylu(Seq Yen YfA)initial(Seq YjN Yoh)b)in Way.
destruct(Ywy Ylu _ initial b YjN Yoh eq_refl Way)as(bret&Beacon&NextB).
pose proof(proj1 history_prefix_shape)as Shape;rewrite Shape in NextB.
destruct(open_declaration Ylu _ initial bret(strlit "lasth")One YctU(Seq YCd Yjo)eq_refl NextB)as(val&Arg&Valid&More).
destruct(Ywy Ylu _ initial _ YCd Yjo eq_refl More)as(h&Hash&History).
change(caller_path Ylu(Seq Yen YfA)initial(Seq YgE YhP)h)in History.
destruct(Ywy Ylu _ initial h YgE YhP eq_refl History)as(hret&Run&Tail).
assert(Rb:reached Ylm b Yoh bret)by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Beacon)]).
assert(Rh:reached Ylm b Yjo h).
{ rewrite Shape in Rb;eapply reached_child;[eapply reached_child;[exact Rb|apply dec_run;eassumption]|apply seq_right_run;exact Hash]. }
assert(Rt:reached Ylm b YhP hret)by(eapply reached_child;[exact Rh|apply seq_right_run;exact Run]).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Ti.
pose proof(evaluate_clock _ _ _ _ Run)as Th.
pose proof(evaluate_clock _ _ _ _ Hash)as Thash.
assert(Cset:clock(set_var(strlit "lasth")val bret)=clock bret)by reflexivity.
assert(SF:Yl h=Yl(set_var(strlit "lasth")val bret)).
{ exact(YDy(fun x0:state 64 HostMemory.HostMemory=>x0)no_reads ltac:(intros f Bad;discriminate Bad)_(proj2(proj2 history_prefix_shape)) (set_var(strlit "lasth")val bret)h None(eq_trans(evaluate_code_invariant _ _ _ _ Beacon)CodeD)Hash). }
pose proof(Same first b(eq_sym Fm)Initial)as Jb.
pose proof(BeaconJ bret Beacon ltac:(lia)Jb)as Jbret.
pose proof(Same _ h SF(Same bret(set_var(strlit "lasth")val bret)eq_refl Jbret))as Jh.
pose proof(HistJ h hret Rh Run ltac:(lia)Jh)as Jhret.
refine(proj2(Yhq7 _ b initial _ _ _ J Same _ Tail history_tail_checked(YJ _ _ CodeD _ _ Rt)Rt)Jhret).
intros p u v Mark Reach Run0 Time0 Old.
apply andb_true_iff in Mark as[Class No];apply negb_true_iff in No.
pose proof(reached_trans _ _ _ _ _ _ At Reach)as Visit;pose proof(evaluate_clock _ _ _ _ Run0)as Step.
rename Run0 into Run1.
destruct(YevV p Class)as[->|[->|Bad]];[| |congruence].
- destruct Old as((Mu& [Out Cat] &Word&Rows) &Gap&W).
destruct(Ytq start u v lower M B Visit U P ltac:(lia)Run1)as(hf&H&_&_&Dom&Byte&Older).
destruct(Yei4 u v bs pl rows n bo arr ws hf(Cat ws eq_refl)H Dom Byte Older Rows)as(Eq&Next).
assert(BoU:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo)).
{ destruct Out as(h0&key&owner&tab&_&_&_&_& (N&_) &_);exact N. }
split;[split;[exact(YI _ _ _ _ Run1 Mu)|split;[split|exact(conj(eq_trans Eq Word)Next)]]|split].
+exact(Ycxj start u v lower bo arr(n2w 0)M B Visit U P ltac:(lia)Run1 Low Out).
+intros c C;exact(Ye9z start u v lower bo arr pl rows n bs c M B U P ltac:(lia)Visit Run1(Cat c C)).
+exact(proj2(Yei3 u v bs pl rows n bo arr ws hf _(Cat ws eq_refl)H Dom Byte Older Gap)).
+rewrite(YgOY start u v lower bo x M B U P Visit ltac:(lia)BoU XBo Run1);exact W.
- destruct Old as((Mu& [Out Cat] &Word&Rows) &Gap&W).
pose proof(Cat ws eq_refl)as C;pose proof(proj1(proj1 C))as Bs.
assert(Bo:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo)).
{ destruct Out as(h0&key&owner&tab&_&_&_&_& (N&_) &_);exact N. }
split;[split;[exact(YI _ _ _ _ Run1 Mu)|split;[split|split]]|split].
+apply(YedN u v bo arr(n2w 0));[|exact Mu|exact Run1|exact Out].
intros q Bq;rewrite Bs in Bq;injection Bq as<-;exact Before.
+intros c Wc;exact(YeXx u v bo arr pl rows n bs c Mu Run1(Cat c Wc)).
+exact(eq_trans(YgOX input ctxt s0 k u v lower bo 24 D M B U P Visit ltac:(lia)Bo ltac:(lia)Run1)Word).
+exact(YevZ u v bo arr pl rows n bs ws Mu Run1 C Rows).
+exact(YevY u v bo arr pl rows n bs ws _ Mu Run1 C Gap).
+rewrite(YgOZ input ctxt s0 k u v lower x D M B U P Visit ltac:(lia)ltac:(intros bs' Hb;rewrite Bs in Hb;injection Hb as<-;exact XBs)Run1);exact W.
Qed.
End QcHx.
Module QLg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import QaX Qab Qdz.
Open Scope N_scope.
Local Opaque guestAst Yi.
Example history_call_is_system:exists args,YgE=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args.
Proof. eexists;reflexivity. Qed.
  End QLg.
Module QcHy.
Import Qay.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qe2 Qbk Qca QeE QaT QaK Qc5.
Local Opaque guestAst Yi.
Import lemmas.
Import Qdp QgU QbX Qab Qay Qau Qfq QeV Qa0 Qa7 Qar.
Import alignment.
Import Qez Qde QbJ Qo4 QjD QcQ QjH QbJS Qhl.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation record_read:=(Yh guestFn_record_pre_state_read).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QrW QaL Qoq Qqa.
Import Qc31.
  Definition Yhq9 {F}(en:state 64 F)bo owner tab(gb:word 64)(gn:N):=exists bs hp r,FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) /\Yao en bs 72(Yq r) /\ Yn en hp/\w2n hp<=w2n Yy/\Ybj en hp r/\Qau.table_stride r=24/\24<=gn/\ forall base bytes,(base=bo/\bytes=72) \/ (base=owner/\bytes=72) \/ (base=tab/\bytes=88) \/ (base=gb/\bytes=gn) ->88<=w2n base/\w2n base+bytes<=w2n hp/\let ar:=table_arrays_at r in YoF base bytes(Yq r)(array_keys ar)(array_nodes ar)(array_order ar)(Yc9 ar)(Qau.table_stride r).
Theorem YhqA {F}(en:state 64 F)bo owner tab gb gn:Yhq9 en bo owner tab gb gn ->YhPf en bo owner tab.
Proof.
intros(bs&hp&r&Bs&Slot&H&Cap&Ready&Stride&_&Outside).
exists bs,hp,r;repeat(split;[eassumption|]);intros base bytes In;apply Outside;intuition.
Qed.
Theorem YhqB {F}(en fin:state 64 F)bo owner tab gb gn val(a:word 64):mapped en ->Yhq9 en bo owner tab gb gn ->YA gb gn a ->evaluate(record_read,en)=(Some(panSem.Return val),fin) ->memory fin a=memory en a.
Proof.
intros M(bs&hp&r&Bs&Slot&H&Cap&Ready&Stride&Wide24&Outside)Cell Mark.
destruct(YpK en fin bs(Yq r)val(proj1 M)Bs Slot Mark)as(u&z&rv&key&Entry&Exit&Addr&T&K&V&Call).
destruct(Outside gb gn ltac:(intuition))as(Lo&Hi&Apart).
change(memory(Yl fin)a=memory en a);rewrite Exit;change(memory z a=memory en a).
assert(Ru:Ybj u hp r).
{ destruct Ready as(Low&Width&Wide&Content);split;[exact Low|split;[exact Width|split;[exact Wide|]]].
apply(Yl6 en u hp hp(Yq r) (Yav r) (Qau.table_stride r)3(table_arrays_at r)Content(N.le_refl _)Width Stride).
- exact(f_equal(@memaddrs 64 _)Entry).
- exact(f_equal(@be 64 _)Entry).
- intros b0 n0 cell Seg At;change(memory(Yl u)cell=memory en cell);now rewrite Entry. }
assert(Hu:Yn u hp)by(change(Yn(Yl u)hp);now rewrite Entry).
assert(Mu:mapped u)by(change(mapped(Yl u));now rewrite Entry).
rewrite(Yk7 u z hp r key(n2w 1)rv Ru Hu Cap Mu T K V Call gb gn a Lo Wide24 Hi Apart Cell).
change(memory(Yl u)a=memory en a);now rewrite Entry.
Qed.
End QcHy.
Module QcHz.
Import Qay Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qgj QgK QaX Qae.
Import SourceSemantics.
Import Qe2 Qbk Qca QeE QaT QaK Qaa Qfl Qc5.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qaa Qdp QgU QbX Qab Qay Qau Qfq QeV Qa0 Qa7 Qar.
Import alignment.
Import Qez Qde QbJ Qo4 QjD Qr3 Qsa QcQ QjB Qaa QjH QbJS Qhl.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation record_read:=(Yh guestFn_record_pre_state_read).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import Qc32.
Import QaL Qoq Qc31 Qbi Qjj QcHy Qc33.
  Definition YhqC {F}(sys:state 64 F)lower bo(gb:word 64)(gn:N):=forall st last rv target owner tab stop,reached body sys block_lookup_tail st ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock last ->Ya st(strlit "addr")target ->Yto st owner tab stop ->w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->YaK(w2n stop)(globals st) ->Yn sys owner ->block_prefix_frame sys st owner ->forall en,reached block_lookup_tail st record_read en ->Yl en=Yl st ->Ya en(strlit "addr")target ->Yhq9 en bo owner tab gb gn.
Lemma YhqD {F}(sys:state 64 F)lower bo gb gn:YhqC sys lower bo gb gn ->YhPk sys lower bo.
Proof.
intros Own st last rv target owner tab stop At Run Cut Addr Row Old Gap Credit H Prefix en Visit Frame Key.
right;right;exact(YhqA _ _ _ _ _ _(Own st last rv target owner tab stop At Run Cut Addr Row Old Gap Credit H Prefix en Visit Frame Key)).
Qed.
  Definition YhqE {F}(s:state 64 F)cap bo(gb:word 64)(gn:N):=exists bs r,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\Yao s bs 72(Yq r) /\ 88<=w2n bs/\w2n bs+80<=w2n cap/\88<=w2n bo/\ Ybj s cap r/\Qau.table_stride r=24/\ (let ar:=table_arrays_at r in YoF bo 72(Yq r)(array_keys ar)(array_nodes ar)(array_order ar)(Yc9 ar)(Qau.table_stride r)) /\ 88<=w2n gb/\24<=gn/\w2n gb+gn<=w2n bo/\ let ar:=table_arrays_at r in YoF gb gn(Yq r)(array_keys ar)(array_nodes ar)(array_order ar)(Yc9 ar)(Qau.table_stride r).
Theorem YhqF {F}(s en:state 64 F)bo owner tab(stop:word 64)gb gn:YhqE s owner bo gb gn ->block_prefix_frame s en owner ->w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->w2n tab+88<=w2n stop ->YaK(w2n stop)(globals en) ->Yhq9 en bo owner tab gb gn.
Proof.
intros(bs&r&Bs&Slot&BL&BH&BoL& (Low&Width&Wide&Content) &Stride&Outside&GLo&GW&GHi&GOut) (G&Dom&Byte&Cells)Old Gap Tab(hp&H&Bound&Cap).
pose proof(YcF s owner(Yq r) (Yav r) (Qau.table_stride r) (table_arrays_at r)Content Low Wide)as Bounds.
assert(R:Ybj en hp r).
{ split;[exact Low|split;[exact Width|split;[exact Wide|]]].
apply(Yl6 s en owner hp(Yq r) (Yav r) (Qau.table_stride r)3(table_arrays_at r)Content ltac:(lia)Width Stride Dom Byte).
intros b n a Seg[L Hi];destruct(Bounds b n Seg)as(Lb&_&End);apply Cells;lia. }
assert(Loaded:Yao en bs 72(Yq r)).
{ destruct Slot as(D&Val);split;[now rewrite Dom|unfold Yj;rewrite Cells;[exact Val|rewrite Yo by(pose proof(w2n_lt owner);lia);lia|rewrite Yo by(pose proof(w2n_lt owner);lia);lia]]. }
exists bs,hp,r;split;[now rewrite G|split;[exact Loaded|split;[exact H|split;[exact Cap|split;[exact R|split;[exact Stride|split;[exact GW|]]]]]]].
intros base bytes Region;destruct Region as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];repeat first[exact Outside|exact GOut|split;[lia|]].
all:unfold YoF;repeat split;right;apply N.le_trans with(w2n owner);try lia.
all:apply Bounds;unfold YIS,Yth;auto 8.
Qed.
Lemma YhqG {F}(sys:state 64 F)lower bo gb gn: (forall owner,Yn sys owner ->YhqE sys owner bo gb gn) ->YhqC sys lower bo gb gn.
Proof.
intros Entry st last rv target owner tab stop At Run Cut Addr Row Old Gap Credit H Prefix en Visit Frame Key.
apply(YhqF sys en bo owner tab stop gb gn(Entry owner H));try assumption.
- change(block_prefix_frame sys(Yl en)owner);now rewrite Frame.
- exact(proj1(proj2(proj2 Row))).
- change(YaK(w2n stop)(globals(Yl en)));now rewrite Frame.
Qed.
End QcHz.
Module QcI0.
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
Import QJ QT QN Qab.
Import Qak.
Import Qaz.
Import QJ Qab QN QT.
Import Qak Qab.
Import QT QJ Qab QN.
Import Base.
Import SourceSemantics.
Import QT QJ QN Qak.
Import Parameters.
Import extra.
Import Qab.
Import QJ Qab QN QT.
Import Qab.
Import QJ QN QT.
Import QJ QN QT.
Import list.
Import QJ QN QT.
Import QT QN QJ Qab Qaz Qak.
Import QT QN.
Import QT QN QJ Qab.
Import Qak.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qg1 Qmo QT QN QJ.
Import QT QN QJ Qab.
Import Relations.
Import panSem.
Import Qab.
Import lemmas.
Import QT QN.
Import asm.
Import alignment.
Import QJ Qaz.
Import Qab.
Import QT QN.
Import Qaz QJ.
Import Qak.
Import QJ.
Import Qab.
Import finite_map alist.
Import QN QT QJ.
Import Qak.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qmo QT QJ.
Import QbX QN.
Import Qak.
Import QJ.
Import QN QT QJ Qaz.
Import QN.
Import QT.
Import QJ.
Import Qaz.
Import alist.
Import panProps.
Import QT QN Qaz.
Import QN QT QJ.
Import QT Qaz QN.
Import Qab.
Import QJ.
Import QJ QN QT.
Import QN QT Qab QJ.
Import QN QT QJ Qab.
Import QJ.
Import QT QN QJ Qab.
Import Qak.
Import QN QT QJ.
Import QN QT QJ Qab Qaz.
Import QT QN.
Import QJ Qab.
Import Qak.
Import Qaz.
Import Qdk.
Import QbX.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import QN QJ.
Import Qaz.
Import QN.
Import Qaz Qab.
Import Qab.
Import QT QN Qaz Qak.
Import Qak.
Import QJ QT QN.
Import QJ QN QT Qab.
Import Qaz Qab QJ QN QT.
Import QT QN QJ.
Import QJ.
Import Qab QJ QN QT Qak.
Import QN QT QJ.
Import Qaz.
Import Qab.
Import QJ Qab QN QT.
Import QT QN.
Import Qab.
Import QN QT Qab.
Import QJ.
Import QJ.
Import Qab.
Import Qaz Qak.
Import Qak.
Import QT QN Qab.
Import QJ.
Import Qaz.
Import Qaz QN QT.
Import Qab.
Import SourceAllocation.
Import Qaz.
Import Qab.
Import Qak QJ QT QN Qab.
Import Qaz.
Import Qab.
Import Qab.
Import QT QN QJ.
Import Qaz.
Import QN QT QJ.
Import Qab.
Import Qab.
Import QT.
Import QN QJ.
Import QN QT QJ Qab.
Import Qak.
Import QJ QN.
Import QT QJ QN.
Import QN QT QJ.
Import Qaz Qak.
Import Qdk.
Import Qak.
Import Qaz.
Import QbX.
Import Qab.
Import Ast HostMemory.
Import QT Qab QJ QN Qak.
Import QT Qab QN.
Import QT QJ Qab QN.
Import QN QT.
Import QN QT.
Import QJ.
Import Qab.
Import QN QT Qak.
Import QJ Qab.
Import QJ Qab.
Import QN QT.
Import QT QN.
Import QN QJ.
Import Qak.
Import QN QT.
Import QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import QT QN QJ Qg1 Qmo.
Import QT QN QJ.
Import QN QT.
Import Qaz.
Import QT Qab QJ QN.
Import QN QT.
Import QJ.
Import QT QN.
Import Qaz QN QT.
Import Qab.
Import QN QT QJ.
Import Qab Qak.
Import QN QT.
Import QJ.
Import Qaz Qak.
Import Qdk.
Import QbX.
Import Qab.
Import Qab.
Import QN.
Import QJ.
Import QJ QN.
Import QN QT.
Import QN QJ.
Import QN QT QJ.
Import Qab.
Import QJ.
Import QN QT QJ.
Import QN QJ.
Import QT.
Import Qaz Qak.
Import QJ.
Import Qab.
Import QN.
Import Qab QN QT QJ Qak.
Import QJ QN.
Import QN QT QJ.
Import QT QN Qaz Qab QJ.
Import QN QT QJ.
Import Qaz Qak.
Import Qdk.
Import QbX.
Import QN QT QJ.
Import QN QJ.
Import QN QT QJ.
Import Qab.
Import QN QT QJ.
Import QN QT QJ Qak.
Import QJ QN QT.
Import Qab QJ QN QT Qak.
Import QJ QN QT Qak.
Import QJ.
Import QN QJ.
Import Qab QJ QN QT Qaz.
Import Qab.
Import Qaz.
Import QN QT.
Import Qab QJ QN QT.
Import Qak.
Import QJ.
Import QN QT Qak.
Import QJ Qab QT QN.
Import Qab.
Import QJ QT QN Qaz Qdk.
Import Qak.
Import QJ QN QT.
Import QN QT Qab QJ.
Import QT QJ QN Qak QiG Qaz.
Import Qaz Qab.
Import QN QT QJ.
Import QJ Qab QN QT.
Import pan_commonProps.
Import QN QT QJ.
Import Qak QJ.
Import Qak.
Import QJ.
Import Qab.
Import QN QT Qak QJ.
Import Qaz.
Import QJ Qab.
Import QJ QN QT.
Import Qaz.
Import Qab.
Import QJ QN QT Qaz Qak.
Import QN QT QJ Qak.
Import QJ QN QT.
Import Qab QN QJ.
Import QJ.
Import QN QT QJ.
Import QN QT QJ.
Import QJ.
Import Qak.
Import QT QN Qab.
Import QT QJ.
Import QN QT QJ Qak Qab.
Import QJ QN QT.
Import Qab Qak.
Import QJ QN.
Import QN.
Import QT.
Import HostMemory.
Import QT QN.
Import Qaz.
Import QN.
Import Qak.
Import Qaz.
Import Qaz Qak.
Import QN QJ Qab.
Import QT.
Import QT QN QJ.
Import Qak.
Import Qaz.
Import QT QN QJ.
Import Qak.
Import QT QN QJ.
Import QJ.
Import QN QJ.
Import Qak.
Import QJ QN QT.
Import QJ QN Qak.
Import QJ QN QT Qak.
Import QN QJ QT.
Import Qab QJ QN QT Qak.
Import QJ Qak.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Qak.
Import QJ.
Import Qaz QJ.
Import Qab.
Import QT QN QJ Qaz.
Import Qab.
Import Parameters.
Import QJ.
Import Qab.
Import Qab.
Import QJ Qab QN.
Import QT QN.
Import QJ Qab Qaz.
Import Qdk Qak.
Import Qdk.
Import Qak.
Import list rich_list.
Import QJ QN QT.
Import QT.
Import Qak.
Import QT QN QJ.
Import QT Qab QJ Qak Qaz QN.
Import FunctionalExtensionality PropExtensionality.
Import QT QN QJ.
Import Qab.
Import QN QT.
Import QN QT.
Import Qaz QJ.
Import Qak QJ Qaz Qdk.
Import QJ QT QN.
Import QT QJ QN Qdk Qak Qaz.
Import Qab.
Import QN QJ Qab.
Import QT.
Import Qak.
Import QiG Qpl.
Import QXx.
Import QiG.
Import QJ QN QT Qak QbX.
Import Qab.
Import QiG.
Import Qak QN QT QJ.
Import QJ QN QT.
Import QiG.
Import QT QN QJ QbX Qak.
Import Qak.
Import QN QT QJ Qak Qaz.
Import QbX.
Import Qab.
Import QiG.
Import QbX Qaz.
Import QbX.
Import Qak Qaz Qdk.
Import QbX.
Import QXx.
Import QJ QN QT Qab.
Import QbX QN QT QJ.
Import QXx.
Import Qab.
Import QXx Qpl QH3 QtM.
Import QH3 QtM.
Import QH3.
Import Qpl QJ QN QT Qak QbX.
Import List.
Import QJ Qak QbX Qab QiG.
Import QH3 QN QT.
Import Qdk Qaz.
Import Qab QN QT QJ.
Import QT QJ.
Import QJ Qak QN QT.
Import QbX.
Import QJ Qak.
Import QbX.
Import QN QT QJ QbX.
Import QiG Qab Qaz Qdk.
Import Qak.
Import QT QN QJ.
Import Qak.
Import QT QJ Qab QN Qak.
Import Qak.
Import QbX.
Import Qaz.
Import QbX.
Import QbX.
Import QN QT QJ.
Import Qaz.
Import QN QT QJ Qak Qaz.
Import QbX QT QN.
Import QT QN.
Import QJ Qak Qaz.
Import Qak.
Import QJ QT QN.
Import QcHx.
Import Qaz.
Import Qak Qdk Qab.
Import Qab QN QT QJ.
Import Qaz.
Import QJ.
Import Qaz.
Import Qaz QTp.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Lemma Y1J {F}(u v:state 64 F)args:panSem.code u=Yi ->evaluate(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args,u)=(None,v) ->exists ls rv z,evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return rv),z) /\ v=set_locals(locals u)z/\ reached(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)u body(set_locals ls(dec_clock u)) /\ YxO args u(set_locals ls(dec_clock u)).
Proof.
intros Code Run.
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(body,One)))by(vm_compute;reflexivity).
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->).
pose proof(Yak _ _ _ _ _ _ _ _ _ Code Fn Look)as Eq;subst pc.
exists ls,rv,mid;split;[exact Body|split;[reflexivity|split]].
- eapply reached_child;[apply reached_root|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(Ykw _ _ _ _ Run)]].
- exists vs,body,ls,rt;split;[exact Args|split;[exact Look|reflexivity]].
Qed.
      End QcI0.
Module QcI1.
Import Qay QaW Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qag Qc4 QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgj QgK QaX QG.
Import SourceSemantics.
Import Qac Qah Qe2 Qbk Qca QeE QaT Qaa QG Qfl Qc5.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ QU Qaa Qdp Qac QgU Qan Qcr Qag QbX Qab Qay Qau Qfq QeV Qa0 Qa7 Qar.
Import alignment.
Import Qez Qde QbJ Qo4 QjD Qr3 Qsa QyB QcQ Qgs Qaa Qc2x Qc2w QjH Qg5 Qhu QbJS Qhl.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation record_read:=(Yh guestFn_record_pre_state_read).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QPP.
Import Qoq Qjj QcHy Qc33.
Import QcHz Qc32 Qc2x Qhu Qg5 Qc30 QcR QaYS Qc31.
  Theorem YhqH input ctxt s0 k sys result fin lower bo off target ret owner tab stop(x:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return ret),fin) ->FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->off+8<=72 ->w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->YaK(w2n stop)(globals result) ->Yto result owner tab stop ->Yd5j sys result fin target ret -> (forall q u buf,reached body sys q u ->FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n x) ->w2n x+8<=w2n bo ->exists ready last,reached body sys YlY ready/\evaluate(YlY,ready)=(Some(panSem.Return ret),last) /\ Yl fin=Yl last/\clock fin=clock last/\memory ready(bo+n2w off)%w=memory result(bo+n2w off)%w/\memory ready x=memory result x.
Proof.
intros D start Sys U P Time Run Name Small Old Gap(hp&H&Bound&Cap)Row(lookup&codefin&cv&At&Code&Key&Done&Keep)XBuf XBo.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ guestAst _ s0 D)]).
pose proof(YJ _ _(proj1 M)_ _ Sys)as C.
assert(G:FLOOKUP(globals lookup)(strlit "bo")=Some(ValWord bo))by(rewrite(proj2(Yaj _ _(proj1 block_output_name_checked)_ _ _ _ C(eq_refl:keeps_key(strlit "bo")YnT body=true)At));exact Name).
pose proof(YaP _ _ _ _ At)as End;rewrite Run,Code in End;cbn[snd]in End.
destruct(YhPb _ start sys lookup lower bo(proj2(proj2 lookup_workspace_sites))M(Yab _ _ _ D)U P Sys At ltac:(pose proof(evaluate_clock _ _ _ _ Code);lia)G)as(_&Front&buf&nib&Klo&Nlo&Live).
destruct(Keep hp H Cap)as(next&New&Sizes&Ts&Dom&_&Cells).
pose proof(proj1(proj2(proj2 Row)))as Fit.
assert(Look:Yto lookup owner tab stop).
{ apply(YcaS result lookup owner tab stop Row Ts Dom);unfold Yj.
- apply Cells;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros n Sm;apply Cells;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
set(a:=(bo+n2w off)%w);assert(Pos:w2n a=w2n bo+off)by(unfold a;apply Yo;pose proof(w2n_lt hp);lia).
pose proof(YhPe lookup codefin next owner tab stop buf cv a(path_mapped _ _ _ _(path_mapped _ _ _ _ M Sys)At)New(proj2 Sizes)Look ltac:(lia)Gap ltac:(lia) (proj1(Live _ _(reached_root _ _)))ltac:(lia)ltac:(lia)ltac:(lia)Code)as W.
pose proof(XBuf _ _ _ At(proj1(Live _ _(reached_root _ _))))as XB.
pose proof(YhPe lookup codefin next owner tab stop buf cv x(path_mapped _ _ _ _(path_mapped _ _ _ _ M Sys)At)New(proj2 Sizes)Look ltac:(lia)Gap ltac:(lia) (proj1(Live _ _(reached_root _ _)))ltac:(lia)ltac:(lia)ltac:(lia)Code)as WX.
destruct Done as(ready&finish&Visit&Eq&Tail&Frame&Clock);exists ready,finish;split;[exact Visit|split;[exact Tail|split;[exact Frame|split;[exact Clock|split]]]].
- change(memory(Yl ready)a=memory result a);rewrite Eq;change(memory codefin a=memory result a);rewrite W;apply Cells;lia.
- change(memory(Yl ready)x=memory result x);rewrite Eq;change(memory codefin x=memory result x);rewrite WX;apply Cells;lia.
Qed.
Theorem YhqI input ctxt s0 k sys st last lower bo target owner tab stop rv gb gn(x:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start body sys ->reached body sys block_lookup_tail st ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(body,sys))) ->FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->YaK(w2n stop)(globals st) ->Yto st owner tab stop ->Ya st(strlit "addr")target ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) -> (forall en,reached block_lookup_tail st record_read en ->Yl en=Yl st ->Ya en(strlit "addr")target ->Yhq9 en bo owner tab gb gn) ->YA gb gn x ->w2n x+8<=w2n bo ->w2n YG<=w2n x -> (forall q u nib,reached body sys q u ->FLOOKUP(globals u)YaF=Some(ValWord nib) ->w2n nib+64<=w2n x) ->memory last x=memory st x.
Proof.
intros D start Sys At U P Time Name Old Gap Credit Row Addr Run Own XGap XBo XSp XNib.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Sys)At)as Ms.
destruct(Yqj _ st st last target rv(reached_root _ _) (proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&val&MarkAt&Entry&Key&Mark&Next&_&ReadAt&Read&Exit)].
- change(memory(Yl last)x=memory st x);now rewrite Eq.
- pose proof(path_mapped _ _ _ _ Ms MarkAt)as Me.
pose proof(proj1(proj2(proj2 Row)))as Fit.
pose proof(YhqB en fin bo owner tab gb gn val x Me(Own en MarkAt Entry Key)XGap Mark)as W.
assert(Ce:YaK(w2n stop)(globals en))by(change(YaK(w2n stop)(globals(Yl en)));now rewrite Entry).
pose proof(Ycu5(w2n stop)_(proj2 mark_heap_checks)en fin _ Me Ce Mark Logic.I)as Cf.
assert(Cb:YaK(w2n stop)(globals before))by(change(YaK(w2n stop)(globals(Yl before)));now rewrite Next).
destruct Cb as(hp&H&Bound&Cap).
pose proof(QY.reached_trans _ _ _ _ _ _ At ReadAt)as Here.
pose proof(YaP _ _ _ _ Here)as End;rewrite Read in End;cbn[snd]in End.
assert(G:FLOOKUP(globals before)(strlit "bo")=Some(ValWord bo))by(rewrite(proj2(Yaj _ _(proj1 block_output_name_checked)_ _ _ _(proj1(path_mapped _ _ _ _ M Sys)) (eq_refl:keeps_key(strlit "bo")YnT body=true)Here));exact Name).
destruct(YhPb after_block_read start sys before lower bo(proj1(proj2 lookup_workspace_sites))M(Yab _ _ _ D)U P Sys Here ltac:(pose proof(evaluate_clock _ _ _ _ Read);lia)G)as(_&Front&buf&nib&Klo&Nlo&Live).
pose proof(XNib _ _ _ Here(proj1(proj2(Live _ _(reached_root _ _)))))as XN.
pose proof(initialized_witness_word input ctxt s0 k before done_ hp nib x lower rv D(QY.reached_trans _ _ _ _ _ _ Sys Here)H Cap ltac:(lia) (proj1(proj2(Live _ _(reached_root _ _))))ltac:(lia)ltac:(lia)U P Read ltac:(lia))as Witness.
change(memory(Yl last)x=memory st x);rewrite Exit;change(memory done_ x=memory st x).
rewrite(YkD before done_ x rv(YJ _ _(proj1 Ms)_ _ ReadAt)Witness Read).
change(memory(Yl before)x=memory st x);rewrite Next;change(memory fin x=memory st x);rewrite W.
change(memory(Yl en)x=memory st x);now rewrite Entry.
Qed.
Theorem YhqJ input ctxt s0 k sys fin lower bo off ret gb gn(x:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return ret),fin) ->FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->off+8<=72 ->YhqC sys lower bo gb gn ->YA gb gn x ->88<=w2n x ->w2n x+8<=w2n bo ->w2n YG<=w2n x -> (forall q u nib,reached body sys q u ->FLOOKUP(globals u)YaF=Some(ValWord nib) ->w2n nib+64<=w2n x) -> (forall q u buf,reached body sys q u ->FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n x) ->exists ready last,reached body sys YlY ready/\evaluate(YlY,ready)=(Some(panSem.Return ret),last) /\ Yl fin=Yl last/\clock fin=clock last/\memory ready(bo+n2w off)%w=memory sys(bo+n2w off)%w/\memory ready x=memory sys x.
Proof.
intros D start Sys U P Time Run Name Small OwnG XGap X88 XBo XSp XNib XBuf.
pose proof(YhqD sys lower bo gb gn OwnG)as Own.
destruct(YhPZ input ctxt s0 k sys fin lower bo off ret D Sys U P Time Run Name Small)as(st&last&rv&target&At&Read&Cut&Addr&Fresh& (owner&tab&stop&Row&Old&Gap&Credit&Base&Prefix) &result&Exit&Carry).
destruct(YhPj input ctxt s0 k sys st last lower bo off target owner tab stop rv D Sys At U P ltac:(rewrite Run;exact Time)Name Small Old Gap Credit Row Addr Read(Own st last rv target owner tab stop At Read Cut Addr Row Old Gap Credit Base Prefix))as(Rlast&Word).
pose proof(YhqI input ctxt s0 k sys st last lower bo target owner tab stop rv gb gn x D Sys At U P ltac:(rewrite Run;exact Time)Name Old Gap Credit Row Addr Read(OwnG st last rv target owner tab stop At Read Cut Addr Row Old Gap Credit Base Prefix)XGap XBo XSp XNib)as WordX.
assert(PreX:memory st x=memory sys x)by(apply(proj2(proj2(proj2 Prefix)));lia).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ guestAst _ s0 D)]).
pose proof(YhV block_lookup_tail st last(w2n stop)rv(YJ _ _(YJ _ _(proj1 M)_ _ Sys)_ _ At)eq_refl eq_refl eq_refl Credit Read)as Limit.
assert(R:Yto result owner tab stop)by(change(Yto(Yl result)owner tab stop);now rewrite Exit).
assert(Cr:YaK(w2n stop)(globals result))by(change(YaK(w2n stop)(globals(Yl result)));now rewrite Exit).
destruct(YhqH input ctxt s0 k sys result fin lower bo off target ret owner tab stop x D Sys U P Time Run Name Small Old Gap Cr R Carry XBuf XBo)as(ready&finish&Visit&Tail&Frame&Clock&End&EndX).
exists ready,finish;split;[exact Visit|split;[exact Tail|split;[exact Frame|split;[exact Clock|split]]]].
- rewrite End;change(memory(Yl result)(bo+n2w off)%w=memory sys(bo+n2w off)%w);rewrite Exit;exact(eq_trans Word Fresh).
- rewrite EndX;change(memory(Yl result)x=memory sys x);rewrite Exit;exact(eq_trans WordX PreX).
Qed.
End QcI1.
Module QcI2.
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
Import Qag QJ QT QN QaI QY Qab.
Import QJ Qab QN QT QY.
Import Qag.
Import Qab.
Import QT QJ Qab QN.
Import Base.
Import SourceSemantics.
Import QT Qan QJ QY QN Qay Qbx.
Import Parameters.
Import extra.
Import Qab.
Import QY Qag.
Import Qag QJ QY Qab QN QT.
Import Qab.
Import QJ QY QN QT.
Import QJ QN QT QY Qag.
Import list.
Import Qag QJ QN QT QY.
Import QT QN QaI QJ QY Qab QaD.
Import QaL.
Import QT QN.
Import QT QN QaI QJ Qab.
Import Qag Qae QY.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qg1 Qmo QT QN QJ.
Import QY.
Import QT QN QJ QY Qab QaI Qag.
Import QaI.
Import Relations.
Import QY QaI.
Import panSem.
Import Qab.
Import lemmas.
Import QT QN.
Import asm.
Import alignment.
Import QJ.
Import Qab.
Import QY.
Import Qag.
Import Qag.
Import QT QN.
Import QJ.
Import QY QJ.
Import Qae.
Import Qag Qau.
Import Qab.
Import finite_map alist.
Import QN QT QJ.
Import QY.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qmo QT QJ.
Import QbX QN.
Import QJ.
Import QN QT QJ.
Import QY.
Import QN.
Import QT.
Import QJ.
Import alist.
Import panProps.
Import Qan.
Import QY Qag.
Import QT QN.
Import QN QT QJ.
Import QaI.
Import QT QN.
Import Qab.
Import QJ QY.
Import Qae.
Import QJ QN QT Qag QY.
Import QN QT Qab QY QJ.
Import QY.
Import QN QT QJ Qag Qae Qab.
Import Qag QJ.
Import QY.
Import QT QN QaI QJ Qab.
Import Qag QaD.
Import QY.
Import Qag.
Import Qae.
Import Qae QN QT QJ QY.
Import Qae QN QT QJ QY Qab Qag.
Import QT QN.
Import QaI QJ Qab.
Import Qag Qae QY.
Import QaD.
Import Qan.
Import Qa8.
Import QcR.
Import QaL.
Import QbC Qay.
Import Qbx.
Import QbA.
Import Qbk Qau.
Import QbX.
Import QcD QgY.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import Qa8.
Import Qj3.
Import ZArith.
Import Qae.
Import Classical.
Import QN QJ QaL.
Import Qbk.
Import Qbx Qan.
Import Qbk Qbx.
Import QN Qbx.
Import Qau Qab.
Import Qab.
Import Qau QbC QaL.
Import Qag QaL.
Import Qa8 Qag QaD.
Import QbA.
Import QbA.
Import Qae.
Import Qag.
Import QT QN Qag.
Import QaD Qag.
Import QJ QT QN QY Qag.
Import Qag.
Import Qae.
Import QJ QN QT Qab Qag QY QaI.
Import Qab QJ QN QT.
Import QT QN QY QJ.
Import Qan QJ.
Import Qag Qab QJ QN QT QY.
Import Qae QN QT QJ QY.
Import Qau.
Import Qab.
Import QaI.
Import Qae.
Import QJ QY Qab QN QT QaI Qag.
Import QT QN.
Import Qab.
Import QN QT Qab.
Import QJ.
Import QJ.
Import Qab.
Import QaI.
Import Qag.
Import Qae.
Import QT QN Qab.
Import QJ.
Import Qae QN QT.
Import Qab.
Import SourceAllocation.
Import Qae.
Import Qbk QaL.
Import QY.
Import Qab.
Import QaD.
Import QJ QT QN Qab QY.
Import Qag.
Import Qab.
Import Qab.
Import Qae.
Import QT QN QJ.
Import QN QT QJ Qag QY.
Import Qae.
Import Qae.
Import QaD.
Import QY.
Import Qay.
Import Qab.
Import Qab.
Import Qag.
Import QaD.
Import QT.
Import QN QJ.
Import QN QT QJ Qae Qab.
Import QaD.
Import Qag.
Import Qay.
Import QbC.
Import QaL.
Import Qau QbA.
Import Qbk.
Import Qbk QbC QaL Qau Qae QbA.
Import Qag Qan QcR QJ QaL QN Qae.
Import QT Qag Qa8 QcR QJ Qj3 QN.
Import Qbk.
Import QbC Qay.
Import QN QT QJ Qag Qbx.
Import Qa8.
Import QY Qae.
Import Qbk.
Import Qan.
Import Qan.
Import Qan.
Import QaD.
Import Qag.
Import QbX.
Import QcD Qab.
Import Qay.
Import Qau QgY.
Import QbA.
Import QaL.
Import Ast HostMemory.
Import QaD QT Qan Qab QJ QY QaL QN Qae.
Import Qau.
Import Qbk QbA QaL.
Import Qbk.
Import Qbk QT Qab QaL QN Qau Qae QbA.
Import QaD QT QJ Qab QaL QN.
Import QbC.
Import QbA.
Import QbA.
Import QaL.
Import QcR.
Import QaL Qay.
Import QN QT Qbk QaL Qau Qae.
Import QN QT Qae.
Import QJ.
Import QY Qae.
Import Qab.
Import QaD Qag.
Import Qbk.
Import Qa8 Qan.
Import Qj3 QcR.
Import QaL.
Import QN QT Qae.
Import QaD.
Import Qag.
Import QJ Qab.
Import QJ Qab.
Import QN QT.
Import QaI.
Import QT QN.
Import QN QJ.
Import Qag.
Import QY Qae.
Import Qan.
Import QY.
Import Qag.
Import QN QT.
Import QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import QT QN QJ Qg1 Qmo.
Import QT QN QJ.
Import QbA QaL Qay.
Import Qae.
Import QN QT.
Import Qae QaL Qau.
Import QT QcD QbC Qab QJ QaL QN Qae.
Import Qbk QbA.
Import QaL.
Import Qae.
Import Qae.
Import QN QT.
Import QJ.
Import Qag.
Import Qae.
Import QT QN.
Import Qae QN QT.
Import Qab.
Import Qau QaL.
Import Qag.
Import QN QT QJ Qae.
Import QY Qab Qag Qau.
Import QY.
Import QbC QcD QgY.
Import QN QT.
Import QJ Qag.
Import Qbx Qa8.
Import QY.
Import Qae.
Import Qbk.
Import Qan.
Import QaD.
Import QbX.
Import QcD.
Import Qab Qay Qau.
Import QgY.
Import QbC QbA.
Import QcR.
Import QaL.
Import QaI.
Import QY.
Import Qbk Qab QaL Qau Qae QbA.
Import Qan.
Import Qau.
Import QaD.
Import Qay.
Import QaL Qag.
Import QN.
Import QJ.
Import QJ QN.
Import QY.
Import QN QT.
Import QN QJ.
Import QN QT QJ.
Import Qab.
Import QaL.
Import QaL.
Import QJ.
Import QN QT QJ.
Import QN QJ QY Qae.
Import QT.
Import QJ.
Import Qab.
Import QN.
Import QbC.
Import QaL Qae.
Import Qab QN QT QJ QaI.
Import QaI QJ QN.
Import QaI QN QT QJ.
Import Qan.
Import Qag.
Import Qae.
Import QaI QT QN Qab QJ QaD.
Import QaI Qay.
Import QN QT QJ Qag Qbx.
Import Qa8.
Import QY Qae.
Import Qbk.
Import Qan.
Import QbX.
Import QbC.
Import QbC.
Import Qau Qae.
Import QaL.
Import QbC.
Import QbC.
Import QcR.
Import Qau QbA.
Import QaI.
Import QN QT QJ QaI.
Import QN QJ QaI.
Import QY.
Import QN QT QJ Qag.
Import QY Qae.
Import Qbk.
Import Qan.
Import Qab.
Import Qau.
Import QbC.
Import QbC.
Import QbC.
Import QN QT QJ Qag.
Import Qa8.
Import Qan.
Import QN QT QJ QaI.
Import QaI Qag QJ QN QT Qae.
Import QY.
Import Qau QaL.
Import QY.
Import QaL.
Import Qab QY Qag QJ QN QT.
Import Qae QfD.
Import Qag QJ QN QT.
Import QY.
Import QaI QJ.
Import QY.
Import Qbx.
Import QaD QY.
Import Qae.
Import Qag QN QY QJ.
Import QaL Qau Qae Qab QJ QN QT.
Import Qab.
Import QN QT Qag.
Import QaL QfD Qae QY Qab QJ QN QT QaI Qag.
Import Qan Qay.
Import QJ QY.
Import QN QT.
Import Qau Qae QbC QbA Qbk QJ QY Qab QT QN Qag.
Import QaL.
Import QfD.
Import Qag Qab.
Import QaD.
Import Qag.
Import QJ QT QN.
Import QY Qag.
Import Qag.
Import Qag.
Import Qau.
Import Qae.
Import Qau QaD Qae QJ QN QT.
Import QN QT Qae Qab QJ Qau QaD.
Import QaL.
Import Qau Qae.
Import QbA.
Import QT Qag Qan QJ QY QN Qau Qae QiG.
Import QaL Qau Qab.
Import QaL.
Import Qau Qag QN QT QJ Qae QY.
Import QaL.
Import Qau QaL Qae QJ QY Qab QN QT.
Import pan_commonProps.
Import Qay QcD Qan.
Import Qau QbC QoQ Qae.
Import QaL.
Import QbA QY QN QT QJ.
Import Qbk QbA.
Import QaL QbA Qae Qau.
Import QbC.
Import Qbk.
Import Qag QJ Qau.
Import Qbk.
Import Qau.
Import QaL.
Import QaL.
Import QY Qag.
Import Qag.
Import QfD Qae.
Import QJ.
Import Qag Qab.
Import QN QT QaD Qae QY QJ.
Import Qae.
Import QaD.
Import QJ Qab.
Import QY Qag.
Import Qag.
Import Qbk Qau QaL Qae QbA.
Import Qan.
Import Qau.
Import Qau.
Import Qae QY QJ QN QT.
Import Qau.
Import Qab.
Import Qag.
Import Qan.
Import QJ QN QT.
Import QY.
Import QN QT QJ QY Qae.
Import Qan.
Import Qau QaD Qae QJ QN QT.
Import QaL Qab QN QJ.
Import QbA.
Import QY QJ.
Import QN QT QJ.
Import QN QT Qag Qa8 QJ QY Qbx Qae.
Import Qay Qau.
Import QaD.
Import QJ.
Import QT QN Qab.
Import QY Qae.
Import QaL Qau QbC.
Import Qau Qae.
Import QT QJ.
Import QN QT QJ QY Qab Qae Qag.
Import QaD.
Import QJ QfD Qae QN QT.
Import Qab Qag.
Import QJ QN Qag.
Import QN.
Import QT.
Import QY Qae.
Import HostMemory.
Import Qae.
Import QT QN.
Import QaD.
Import QN.
Import Qan.
Import QY.
Import QaL.
Import Qau.
Import QfD.
Import QbA.
Import QaL Qau.
Import QcR Qan QN QJ QY Qae QbA QbC Qbk Qau Qay Qab.
Import QT.
Import QT QN QJ Qa8 QcR Qae QY.
Import Qj3 Qag.
Import Qan.
Import QT QN QJ QY Qae.
Import Qan.
Import Qag.
Import QcR Qj3.
Import QcR.
Import QcR.
Import QaI Qae.
Import Qag QY.
Import QT QN QJ QY Qae.
Import QJ.
Import QN QJ QY.
Import Qag.
Import Qbk.
Import Qbx QaI Qa8 QcR.
Import Qag.
Import QcR Qag QJ QN QT QY Qae Qan.
Import QcR.
Import Qag QcR QJ QY QN Qae.
Import Qbk QJ QY QN QT Qae.
Import QN QJ QT.
Import Qab QY QJ Qae QN QT Qag.
Import QJ QY Qag.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Qae QJ QY.
Import Qae QJ.
Import Qau.
Import Qab.
Import QT QN QJ QY.
Import Qab Qae.
Import Parameters.
Import QJ.
Import Qab.
Import QaL.
Import QbA Qab.
Import Qag.
Import QJ Qab QN Qae.
Import QT QN.
Import QJ QY Qab.
Import QaD.
Import Qae.
Import Qag QaD.
Import list rich_list.
Import QJ QN QT.
Import Qan.
Import QT.
Import QY.
Import QT QN QJ Qan QY.
Import QaD QT Qab QJ QY Qae QN.
Import FunctionalExtensionality PropExtensionality.
Import QT QN QJ QaI.
Import Qab.
Import Qay.
Import QgY.
Import QN QT QY.
Import QN QT QaD.
Import Qae.
Import QaD QJ.
Import QJ.
Import Qay.
Import QcD QgY QbC.
Import Qa8 Qag QJ QT QN QY Qay Qbx QaL.
Import Qbk Qay.
Import QT Qag Qa8 QJ QY QN Qbx Qae.
Import QaL.
Import QbA Qau Qae Qab.
Import QcR Qan QN QJ QY Qae QbA QbC Qbk Qau Qay Qab.
Import QT.
Import QiG Qpl.
Import QaD.
Import QXx.
Import Qag Qa8 QiG.
Import QJ QN QT QY QbX Qae.
Import Qab.
Import QiG QaD.
Import QN QT QJ QY Qae QaD.
Import Qan Qae QJ QY QN QT.
Import QiG QcD.
Import QT QN QJ QbX QY.
Import Qag.
Import Qae QN QT QJ.
Import QbX.
Import QY Qab.
Import QiG.
Import QoT.
Import QoT QbX.
Import QoT QbX.
Import Qag Qa8.
Import QaD.
Import QoT QbX.
Import QXx.
Import QUc.
Import QcD Qa8 Qag QJ QN QT Qab QY Qan Qay.
Import Qag QbX QN QT QJ QY.
Import QaD.
Import QXx.
Import Qau Qbk Qab.
Import QcD QXx Qpl QH3 QtM.
Import QH3 QtM.
Import Qay.
Import QUc QH3 QoT.
Import QoT QUc Qpl QJ QN QT QY Qay Qae Qan QbX.
Import Qau.
Import List.
Import QoT Qau Qae QJ QY QbX Qab QiG.
Import QH3 Qay QN QT.
Import Qau QbA QbC Qbk Qay Qab QN QT QJ Qae.
Import QaD.
Import QbC QbA Qau QaL Qbk Qae QgY QcD QT QJ.
Import QbC Qau Qay QaL.
Import QaL.
Import QUc.
Import QJ QY Qan QN QT Qae.
Import QbX.
Import Qag.
Import Qa8 Qag QY.
Import QUc.
Import QaD Qag QHw Qan Qa8 QJ QY Qbx Qae.
Import QbX.
Import QN QT QJ QY QbX.
Import QoT QiG Qab QY Qae QaD.
Import Qbx.
Import QT QN QJ Qan Qae QY.
Import Qag.
Import Qa8 Qbx Qag.
Import QaD QT QJ Qab QN Qae.
Import Qa8 QY Qag.
Import QUc.
Import Qae QbX.
Import Qag.
Import QbX.
Import QaD.
Import QbX.
Import QN QT QJ Qa8.
Import Qae.
Import Qag.
Import QY QaD.
Import QN QT QJ.
Import QaD QbX QY Qan QT QN.
Import QaD.
Import QT QN Qae QaD.
Import QJ Qag.
Import Qj3.
Import QcR.
Import Qa8 QY QJ QT QN.
Import Qan Qae.
Import Qag Qbx QcR Qj3 Qa8.
Import QHw.
Import QcHx.
Import QbC QcD QaL.
Import QaL.
Import QaL.
Import QaL.
Import Qab.
Import QaI QaD Qab QY QN QT QJ.
Import QfD.
Import QUc Qau.
Import QJ.
Import QoT.
Import QcHz.
Import QcR.
Import QoQ.
Import QbC.
Import QcI0 QcI1 QcHz.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Lemma YhqK(first:state 64 HostMemory.HostMemory)bo arr pl rows n bs ws(s:state 64 HostMemory.HostMemory):Ygp first bo arr pl rows n bs ws s ->Yky s bs bo ->88<=w2n(YD bs) ->w2n(YD bs)+24<=w2n bo ->forall owner,Yn s owner ->YhqE s owner bo(YD bs)(w2n bo-w2n(YD bs)).
Proof.
intros(Ms& [O C] &Ptr&RowsR)Env K88 KBo owner H.
destruct(C ws eq_refl)as((BsG&_) &_&Ix&_).
destruct Ix as(h&log&buf&items&r&Hh&_&_&_&_&_&Bl&Gr&ND&Bounds&_).
unfold Yn in H,Hh;rewrite H in Hh;injection Hh as<-.
pose proof(Env owner items Bl(fun q In=>proj1(proj1 Gr q In)))as Apart.
destruct(Ybo s bs _ _ YaJ Bl ltac:(apply List.in_or_app;right;left;reflexivity))as(pre&r0&post& -> &Slot&Width&Stride).
assert(In0:List.In r0(pre++r0::post))by(apply List.in_or_app;right;left;reflexivity).
destruct(proj1(Y6n _ _ _ _ Gr)r0 In0)as(Ready&Sep).
assert(OwnBs:YEf bs pl rows n log bo arr buf bs 80)by(unfold YEf,Ybz;tauto).
assert(OwnBo:YEf bs pl rows n log bo arr buf bo 72)by(unfold YEf,Ybz,journal_output_regions,YLV;tauto).
destruct(Bounds _ _ OwnBs)as(Lo&_&Hi);destruct(Bounds _ _ OwnBo)as(BLo&_&_).
exists bs,r0;split;[exact BsG|split;[exact Slot|split;[exact Lo|split;[exact Hi|split;[exact BLo|split;[exact Ready|split;[exact Stride|split]]]]]]].
- exact(proj1(YfH _ _)Sep bo 72 OwnBo).
- split;[exact K88|split;[lia|split;[lia|]]].
exact(proj1(YfH _ r0)(Apart r0 In0)_ _(conj eq_refl eq_refl)).
Qed.
  Lemma YhqL(before sys:state 64 HostMemory.HostMemory)(x:word 64):panSem.code before=Yi ->reached YoY before body sys ->YgOg before x ->w2n YG<=w2n x/\ (forall q u nib,reached body sys q u ->FLOOKUP(globals u)YaF=Some(ValWord nib) ->w2n nib+64<=w2n x) /\ (forall q u buf,reached body sys q u ->FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n x).
Proof.
intros CodeB Rs(Sp&_&Nib&Sk&_).
pose proof location_keys_checked as(CSk&CJ&CBs&CNib&CWs).
split;[exact Sp|split].
- intros q u nib Ru Hn;pose proof(reached_trans _ _ _ _ _ _ Rs Ru)as Rq.
rewrite(proj2(Yaj _ _ CNib _ _ _ _ CodeB(eq_refl:keeps_key YaF Ytk YoY=true)Rq))in Hn.
exact(Nib nib Hn).
- intros q u buf Ru Hb;pose proof(reached_trans _ _ _ _ _ _ Rs Ru)as Rq.
change(FLOOKUP(globals u)sk_key=Some(ValWord buf))in Hb.
rewrite(proj2(Yaj _ _ CSk _ _ _ _ CodeB(eq_refl:keeps_key sk_key Ydu YoY=true)Rq))in Hb.
pose proof(Sk buf Hb);lia.
Qed.
      End QcI2.
Module QcI3.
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
Import extra.
Import asm.
Import SourceSemantics Parameters.
Import Qai Qaa QN QT QJ Qaf Qag QU QG QQ Qah QZ Qb2 Qab Qay Qgs QjD QoT QwK QaI QfD QaG QUc Quu Qc3e Qc3B.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QKZ.
Theorem YhqM input ctxt s0 k b sys fin rv(first:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws(x:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaO b ->Ya b(strlit "pl")pl ->reached QG.entry_call start body sys ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->88<=w2n bo ->w2n(YD bs)<=w2n bo ->w2n bo<=w2n arr+128 ->w2n x+8<=w2n bo ->w2n ws+8<=w2n bs ->Ygp first bo arr pl rows n bs ws sys ->Yky sys bs bo ->memory sys x=memory first x ->w2n(YD bs)+52<=w2n x -> (forall s t child,reached body sys prepared s ->YE s child ->evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->forall a,Ygt pl bo a ->memory t a=memory s a) ->YNt sys fin rv bs pl rows n bo arr ws ->YOu start sys lower(bo+n2w 24)%w ->YOu start sys lower x -> (exists ready last,reached body sys YlY ready/\evaluate(YlY,ready)=(Some(panSem.Return rv),last) /\ Yl fin=Yl last/\clock fin=clock last/\ memory ready(bo+n2w 24)%w=memory sys(bo+n2w 24)%w/\memory ready x=memory sys x) ->Ygp first bo arr pl rows n bs ws fin/\Yky fin bs bo/\memory fin x=memory first x.
Proof.
intros D start Pr Sv Rb Pl Sys Run Tfin BoLo KeyBo BoTop XBo WsBs G Gap W XKey Keep Inc CB24 CBx(ready&last&R&Tail&Frame&Clock&Prefix&PreX).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof G as(Ms& [O C] &Ptr&Rows).
destruct(YhUQ input ctxt s0 k b sys fin rv lower bs pl rows n bo arr ws D Rb Pl Sys Run Tfin Pr Sv WsBs Keep Inc(C ws eq_refl))as(Cz&Count&RowsF0&IKeep).
pose proof(YhRB start sys lower _(YJ _ _(proj1 M)_ _ Sys)CB24(fun u v Ru Ev=>proj1(IKeep u v Ru Ev)24 ltac:(lia)))as L24.
pose proof(YhRB start sys lower _(YJ _ _(proj1 M)_ _ Sys)CBx(fun u v Ru Ev=>proj2(IKeep u v Ru Ev)x XKey XBo))as Lx.
assert(Bo:FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo)).
{ destruct O as(h0&key0&owner0&tab0&_&_&_&_& (N&_) &_);exact N. }
assert(BoArr88:w2n bo+88<=w2n arr)by(destruct O as(h1&buf1&bs1&tab1&_&_&_&BA&_);exact BA).
pose proof(YJ _ _(proj1 M)_ _ Sys)as Code.
assert(Name:FLOOKUP(globals ready)(strlit "bo")=Some(ValWord bo))by(rewrite(proj2(Yaj _ _(proj1 block_output_name_checked)_ _ _ _ Code(eq_refl:keeps_key(strlit "bo")YnT body=true)R));exact Bo).
assert(Tl:lower<=clock last)by lia.
pose proof(YhPs input ctxt s0 k sys ready last lower bo(bo+n2w 24)%w rv D Pr Sv Sys R Tail Tl Name ltac:(rewrite Yo by(pose proof(w2n_lt arr);change(dimword 64)with 18446744073709551616 in*;lia);lia)L24)as K24.
pose proof(YhPs input ctxt s0 k sys ready last lower bo x rv D Pr Sv Sys R Tail Tl Name ltac:(lia)Lx)as Kx.
assert(F24:memory fin(bo+n2w 24)%w=memory sys(bo+n2w 24)%w).
{ change(memory(Yl fin)(bo+n2w 24)%w=memory sys(bo+n2w 24)%w);rewrite Frame;change(memory last(bo+n2w 24)%w=memory sys(bo+n2w 24)%w).
rewrite K24;exact Prefix. }
assert(Fx:memory fin x=memory sys x).
{ change(memory(Yl fin)x=memory sys x);rewrite Frame;change(memory last x=memory sys x).
rewrite Kx;exact PreX. }
destruct(Yevu sys fin bs bo arr KeyBo BoTop(fun _=>RowsF0)Gap Rows)as(GapF&RowsF).
split;[|split;[exact GapF|rewrite Fx;exact W]].
split;[exact(YI _ _ _ _ Run Ms)|split;[split|split]].
- exact(YO7 fin bo arr pl rows n bs ws _ Cz(eq_trans Count(YedO sys bo arr _ O))).
- intros c ->;exact Cz.
- unfold Yj;rewrite F24;exact Ptr.
- exact RowsF.
Qed.
End QcI3.
Module QcI4.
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
Import QT Qag QU Qcb Qan QaJ QQ Qac QJ QY QN Qar Qak QiG.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QG Qai Qag QJ Qaf QT QN Qah Qaw QQ QaI QaG QY Qab Qak Qac QaJ QU Qan Qay Qbx QaD Qg1 Qmo Qb2 QbX QdT Qa8 Qce Qar Qdz QeO Qcb QfD Q1C QiG Qpl QXx Q2O QoT QQK QHv QcGY QUc Qk4 QqQ QRO QcGj QwK QH3 QtM QFd QcHr Q2n QcHs Q9q QHw QcHx QLg QTp QcHz QcI0 QcI1 QcI2 Qc3e.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QKZ QcI3.
Definition YhqN(start:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws(x:word 64)(sys fin:state 64 HostMemory.HostMemory)(rv:panSem.v 64):Prop:= (forall s t child,reached body sys prepared s ->YE s child ->evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->forall a,Ygt pl bo a ->memory t a=memory s a) /\ YNt sys fin rv bs pl rows n bo arr ws/\ YOu start sys lower(bo+n2w 24)%w/\ YOu start sys lower x.
Definition YhqO(start:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws(x:word 64)(first u:state 64 HostMemory.HostMemory)args:Prop:=forall ls rv z,let sys:=set_locals ls(dec_clock u)in YxO args u sys ->reached QG.entry_call start body sys ->Ygp first bo arr pl rows n bs ws sys ->Yky sys bs bo ->memory sys x=memory first x ->evaluate(body,sys)=(Some(panSem.Return rv),z) ->lower<=clock z ->YhqN start lower bo arr pl rows n bs ws x sys z rv.
  Theorem Y4x input ctxt s0 k b(u v first:state 64 HostMemory.HostMemory)args lower bo arr pl rows n bs ws(x:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaO b ->Ya b(strlit "pl")pl ->88<=w2n bo ->w2n(YD bs)<=w2n bo ->w2n bo<=w2n arr+128 ->w2n x+8<=w2n bo ->w2n ws+8<=w2n bs ->reached QG.entry_call start(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)u ->panSem.code u=Yi ->evaluate(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args,u)=(None,v) ->lower<=clock v ->YhqO start lower bo arr pl rows n bs ws x first u args ->forall before:state 64 HostMemory.HostMemory,panSem.code before=Yi ->reached YoY before(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)u ->YgOg before x ->88<=w2n(YD bs) ->w2n(YD bs)+24<=w2n bo ->w2n(YD bs)+52<=w2n x ->Ygp first bo arr pl rows n bs ws u/\Yky u bs bo/\memory u x=memory first x ->Ygp first bo arr pl rows n bs ws v/\Yky v bs bo/\memory v x=memory first x.
Proof.
intros D start U P Rb Pl BoLo KeyBo BoTop XBo WsBs Ru Code Run Tv CW before CodeB RuB Loc K88 KBo KX(G&Gap&Wx).
destruct(Y1J u v args Code Run)as(ls&rv&z&Body& -> &Rs&Ent).
assert(Tz:lower<=clock z)by exact Tv.
assert(E1:Yl(set_locals ls(dec_clock u))=Yl u)by reflexivity.
pose proof(YevL first bo arr pl rows n bs ws u _ E1 G)as Gs.
assert(Gaps:Yky(set_locals ls(dec_clock u))bs bo)by(change(Yky(Yl(set_locals ls(dec_clock u)))bs bo);rewrite E1;exact Gap).
assert(Ws:memory(set_locals ls(dec_clock u))x=memory first x)by(change(memory(Yl(set_locals ls(dec_clock u)))x=memory first x);rewrite E1;exact Wx).
destruct(CW ls rv z Ent(reached_trans _ _ _ _ _ _ Ru Rs)Gs Gaps Ws Body Tz)as(Keep&Inc&CB24&CBx).
destruct(YhqL before _ x CodeB(reached_trans _ _ _ _ _ _ RuB Rs)Loc)as(XSp&XNib&XBuf).
assert(Bo:FLOOKUP(globals(set_locals ls(dec_clock u)))(strlit "bo")=Some(ValWord bo)).
{ pose proof Gs as(_& [O _] &_);destruct O as(h0&key0&owner0&tab0&_&_&_&_& (N&_) &_);exact N. }
pose proof(YhqG _ lower bo _ _(YhqK first bo arr pl rows n bs ws _ Gs Gaps K88 ltac:(lia)))as Own.
assert(XGap:YA(YD bs)(w2n bo-w2n(YD bs))x)by(unfold YA;lia).
pose proof(YhqJ input ctxt s0 k _ z lower bo 24 rv _ _ x D(reached_trans _ _ _ _ _ _ Ru Rs)U P Tz Body Bo ltac:(lia)Own XGap ltac:(lia)XBo XSp XNib XBuf)as Dec.
destruct(YhqM input ctxt s0 k b(set_locals ls(dec_clock u))z rv first lower bo arr pl rows n bs ws x D U P Rb Pl(reached_trans _ _ _ _ _ _ Ru Rs)Body Tz BoLo KeyBo BoTop XBo WsBs Gs Gaps Ws KX Keep Inc CB24 CBx Dec)as(Gz&Gapz&Wz).
assert(E2:Yl(set_locals(locals u)z)=Yl z)by reflexivity.
split;[exact(YevL first bo arr pl rows n bs ws z _ E2 Gz)|split].
- change(Yky(Yl(set_locals(locals u)z))bs bo);rewrite E2;exact Gapz.
- change(memory(Yl(set_locals(locals u)z))x=memory first x);rewrite E2;exact Wz.
Qed.
  Definition YhqP(eligible:word 64->Prop)(start:state 64 HostMemory.HostMemory)(lower:N):=forall b bo arr pl rows n bs ws,reached QG.entry_call start YaO b ->lower<=clock b ->Ya b(strlit "pl")pl ->YbR b bo arr pl rows n bs ws ->w2n ws+8<=w2n bs ->eligible ws ->let guard:=Ygp b bo arr pl rows n bs ws in let inv:=Ylp bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in(forall be,FLOOKUP(globals b)(strlit "be")=Some(ValWord be) ->YhqO start lower bo arr pl rows n bs ws(be+n2w 32)%w b b Yk3/\ forall h hargs,reached Ylm b Yjo h ->YgE=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")hargs ->YhqO start lower bo arr pl rows n bs ws(be+n2w 32)%w b h hargs) /\ (forall u v rv,reached QG.entry_call start Yag u ->evaluate(Yag,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->guard u ->Yky u bs bo ->(guard v/\Yky v bs bo) /\ forall be,FLOOKUP(globals u)(strlit "be")=Some(ValWord be) ->memory v(be+n2w 32)%w=memory u(be+n2w 32)%w) /\ (forall iter,lower<=clock iter ->reached QG.entry_call start YdM iter ->YzC iter/\iteration_descriptor_ceiling iter).
Theorem YhqQ input ctxt s0 k lower(eligible:word 64->Prop): (forall cell,w2n YG<=w2n cell ->eligible cell) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YhqP eligible start(lower+1) ->YhjT start(lower+1).
Proof.
intros Eligible D start U P Res sc Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as B.
destruct(Yhps input ctxt s0 k sc(lower+1)D U P Site Time)as(b&sys&bo&arr&pl&rows&n&bs&ws&Rb&Tb&Rsys&Tsys&Gsys&Msys&Ws&Pl&Sw&Low&Cat).
pose proof(reached_trans _ _ _ _ _ _ Rb Rsys)as Root.
pose proof(Yehx input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Receipt.
pose proof(Yei0 input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Seed.
destruct(Y9d input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as(BsBase&Tables&KeyBo).
pose proof(Yhn3 input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Vectors.
destruct Vectors as(rcs0&count0&logs&logdata&stable&data& (_&_&_&Fields) &_).
destruct(Fields 64(n2w 0)ltac:(right;right;right;right;right;left;reflexivity))as(_&_&Zero).
pose proof(YevP input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Rows.
pose proof Receipt as(pub&rcs&count&_&_&_&BsBo&BoR&RA&_).
pose proof Cat as(_&_&_&hp&dir&parts&records&zones&keybuf&floor&_&_&_&_&_&KeyEnd&_).
assert(BoLo:88<=w2n bo)by(change sourceBase with 2701131776 in BsBase;lia).
assert(BoArr:w2n bo<=w2n arr)by lia.
assert(Sponge:w2n YG<=w2n bs)by lia.
assert(Gb:Ygp b bo arr pl rows n bs ws b).
{ split;[exact(path_mapped _ _ _ _ M Rb)|split;[split|split]].
- exact(YO7 b bo arr pl rows n bs ws _ Cat Zero).
- intros c ->;exact Cat.
- reflexivity.
- exact Rows. }
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low(Eligible ws Sw))as(SysJ&BodyGap&Spans).
destruct(Yh7c start sc M Site)as(en&mid&Ren&Fresh&Path).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Te.
destruct(YXN start b(lower+1)M B U P Rb Tb)as(before&Rbefore&ToB&BeB&Entry).
pose proof(Yay _ _ _ _ ToB)as Tbb.
destruct(YX5 input ctxt s0 k(lower+1)D U P before Rbefore ltac:(lia))as(be&hpE&Be&Hp&Room&Digit&Loc).
assert(BeAtB:FLOOKUP(globals b)(strlit "be")=Some(ValWord be))by(rewrite BeB;exact Be).
destruct(Entry(be+n2w 32)%w hpE Hp Room)as(Mfirst&BoB).
assert(Ehp:hpE=bo).
{ pose proof(proj1(proj1(proj2 Gb)))as(h0&key0&owner0&tab0&_&_&_&_& (N&_) &_).
rewrite BoB in N;injection N as E;exact E. }
subst hpE.
pose proof location_keys_checked as(CSk&CJ&CBs&CNib&CWs).
pose proof(proj2(Yaj _ _ CBs _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key(strlit "bs")Ydu YoY=true)ToB))as KBs.
pose proof Cat as((BsG0&_) &_).
assert(XBs:w2n bs+72<=w2n(be+n2w 32)%w).
{ apply(proj2(proj2(proj2(proj2(proj2 Loc)))));rewrite<-KBs;exact BsG0. }
assert(Bs88:88<=w2n bs)by(change sourceBase with 2701131776 in BsBase;lia).
pose proof(proj1(proj2 Tables))as BeforeKey.
assert(KeyBound:w2n(YD bs)+52<=w2n bo).
{ destruct(YmX input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) & (index&h&key&log&owner&tab&_&Key&_&_&_&KeyEnd2&LogEnd&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-;rewrite Sk in Key;injection Key as<-;lia. }
assert(KeyX:w2n(YD bs)+52<=w2n(be+n2w 32)%w).
{ destruct(YmX input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-.
rewrite(proj2(Yaj _ _ CSk _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key sk_key Ydu YoY=true)ToB))in Sk.
pose proof(proj1(proj2(proj2(proj2 Loc)))_ Sk);lia. }
assert(K88:88<=w2n(YD bs))by lia.
assert(KBo24:w2n(YD bs)+24<=w2n bo)by lia.
destruct beacon_call_shape as(Sb&Ab).
destruct history_call_is_system as(hargs&Ah).
assert(BeaconJ:forall bret,evaluate(YjN,b)=(None,bret) ->lower+1<=clock bret -> (Ygp b bo arr pl rows n bs ws b/\Yky b bs bo/\memory b(be+n2w 32)%w=memory b(be+n2w 32)%w) ->Ygp b bo arr pl rows n bs ws bret/\Yky bret bs bo/\memory bret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros bret Run0 T0 J0.
assert(CallAt:reached YaO b YjN b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run0,CallAt.
exact(Y4x input ctxt s0 k b b bret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low(reached_trans _ _ _ _ _ _ Rb CallAt)(YJ _ _(proj1 M)_ _ Rb)Run0 T0(proj1(SysJ be BeAtB))before(YJ _ _(proj1 M)_ _ Rbefore)(reached_trans _ _ _ _ _ _ ToB CallAt)Loc K88 KBo24 KeyX J0). }
assert(HistJ:forall h hret,reached Ylm b Yjo h ->evaluate(YgE,h)=(None,hret) ->lower+1<=clock hret -> (Ygp b bo arr pl rows n bs ws h/\Yky h bs bo/\memory h(be+n2w 32)%w=memory b(be+n2w 32)%w) ->Ygp b bo arr pl rows n bs ws hret/\Yky hret bs bo/\memory hret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros h hret Rh Run0 T0 J0.
assert(CallAt:reached Yjo h YgE h).
{ change(reached(Seq YgE YhP)h YgE h);eapply reached_child;[apply reached_root|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rb Rh)CallAt)as Rs.
rewrite Ah in Run0,Rs.
exact(Y4x input ctxt s0 k b h hret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low Rs(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Rb Rh))Run0 T0(proj2(SysJ be BeAtB)h hargs Rh Ah)before(YJ _ _(proj1 M)_ _ Rbefore)ltac:(rewrite<-Ah;exact(reached_trans _ _ _ _ _ _ ToB(reached_trans _ _ _ _ _ _ Rh CallAt)))Loc K88 KBo24 KeyX J0). }
assert(JointAt:forall init,reached QG.entry_call start(Seq Yen YfA)init ->lower+1<=clock init ->Ygp b bo arr pl rows n bs ws init/\Yky init bs bo/\memory init(be+n2w 32)%w=memory b(be+n2w 32)%w)by(intros init R Ti;exact(Yhq8 input ctxt s0 k b b init(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D M B U P BoLo ltac:(lia)Room XBs Rb eq_refl(conj Gb(conj(Yeve b bs bo BsBase Tables)eq_refl))BeaconJ HistJ R Ti)).
assert(Init:forall init,reached QG.entry_call start(Seq Yen YfA)init ->Ygp b bo arr pl rows n bs ws init)by(intros init R;exact(proj1(JointAt init R(Yevb start en init(lower+1)M Ren ltac:(lia)R)))).
assert(InitC:forall init,reached QG.entry_call start(Seq Yen YfA)init ->Ygp b bo arr pl rows n bs ws init/\Yky init bs bo)by(intros init R;pose proof(JointAt init R(Yevb start en init(lower+1)M Ren ltac:(lia)R))as(G0&H0&_);exact(conj G0 H0)).
assert(KW:Yhpt start(lower+1+1)).
{ intros b' init be' Rb' R Ti Beb.
pose proof(Yfl start b' b(proj1 M)Rb' Rb)as ->.
rewrite BeAtB in Beb;injection Beb as<-.
exact(proj2(proj2(JointAt init R ltac:(lia)))). }
assert(StateAt:forall x,reached QG.entry_call start Yag x ->lower+1<=clock x ->Ygp b bo arr pl rows n bs ws x/\Yky x bs bo).
{ intros x Rx Tx.
exact(Yevd start b x(lower+1)bo arr pl rows n bs ws M B U P InitC(fun u v rv Ru Ev Tv C=>proj1(BodyGap u v rv Ru Ev Tv(proj1 C)(proj2 C)))Rx Tx). }
assert(Body:forall u v rv,reached QG.entry_call start Yag u ->evaluate(Yag,u)=(Some(panSem.Return rv),v) ->lower+1<=clock v ->Ygp b bo arr pl rows n bs ws u ->Ygp b bo arr pl rows n bs ws v).
{ intros u v rv Ru Ev Tv _;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu&Hu);exact(proj1(proj1(BodyGap u v rv Ru Ev Tv Gu Hu))). }
assert(RetAt:Yevl start(lower+1+1)).
{ intros u v rv be2 Ru Ev Tv Hbe;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu&Hu);exact(proj2(BodyGap u v rv Ru Ev ltac:(lia)Gu Hu)be2 Hbe). }
assert(EnvRows:forall pre,reached QG.entry_call start Yag pre ->lower+1+1<=clock pre ->Ylp bo arr pl rows n bs(fun c=>c=ws)pre ->Yky pre bs bo)by(intros pre Rp Tp _;exact(proj2(StateAt pre Rp ltac:(lia)))).
pose proof(Yhpx input ctxt s0 k b(lower+1)bs pl rows n bo arr ws D U P RetAt KW Init(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia)Gu)(fun iter T0 R0=>proj1(Spans iter T0 R0))(path_mapped _ _ _ _ M Rb)Seed Low Sponge Bs88 BeforeKey KeyBound BsBo BoArr KeyEnd EnvRows)as Warm.
destruct(guarded_invocation_site_closed input ctxt s0 k b b(lower+1)bs pl rows n bo arr ws D U P Rb Tb Pl(path_mapped _ _ _ _ M Rb)Cat Receipt Seed Low BoLo BoArr Sponge BsBo KeyEnd Init Body Spans Warm sc Site Time)as(Wc&JB&Lk).
split;[|exact Lk].
exists bo,arr,pl,rows,n,bs,ws,bo;split;[exact Wc|split;[lia|exact JB]].
Qed.
End QcI4.
Module QkH.
Import Qc3f.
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
Import QT QU Qcb Qan QJ QN Qak QiG.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QG Qai QJ QT QN QaI Qab Qak QU Qan Qg1 Qmo Qb2 QbX QdT Qdz QeO Qcb QfD Q1C QiG Qpl QXx QoT QQK QcGY QUc QqQ QH3 QtM QcHx QcHz QcI0 QcI1 QcI2 Qc3e.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QKZ QcI3 QcI4 QcCl.
Definition Yg8(start:state 64 HostMemory.HostMemory)(lower:N):=forall b bo arr pl rows n bs ws,reached QG.entry_call start YaO b ->lower<=clock b ->Ya b(strlit "pl")pl ->YbR b bo arr pl rows n bs ws ->w2n ws+8<=w2n bs ->w2n YG<=w2n ws ->let guard:=Ygp b bo arr pl rows n bs ws in let inv:=Ylp bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in(forall be,FLOOKUP(globals b)(strlit "be")=Some(ValWord be) ->forall h hargs,reached Ylm b Yjo h ->YgE=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")hargs ->YhqO start lower bo arr pl rows n bs ws(be+n2w 32)%w b h hargs) /\ (forall u v rv,reached QG.entry_call start Yag u ->evaluate(Yag,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->guard u ->Yky u bs bo ->(guard v/\Yky v bs bo) /\ forall be,FLOOKUP(globals u)(strlit "be")=Some(ValWord be) ->memory v(be+n2w 32)%w=memory u(be+n2w 32)%w) /\ (forall iter,lower<=clock iter ->reached QG.entry_call start YdM iter ->YzC iter/\iteration_descriptor_ceiling iter).
Import QbY0 QcCY.
Theorem YhqR input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Yg8 start(lower+1) ->YhjT start(lower+1).
Proof.
intros D start U P Res.
refine(YhqQ input ctxt s0 k lower(fun ws=>w2n YG<=w2n ws) (fun _ H=>H)D U P _).
intros b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw.
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(SysJ&Rest).
split;[|exact Rest].
intros be E;split;[|exact(SysJ be E)].
intros ls rv z sys Entry Root Guard Rows Word Run Cut.
pose proof(YhRD input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E)as Room.
pose proof(YgOh Yk3 sys input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)as Band.
exact(Yhg2 input ctxt s0 k b sys z(lower+1)bs pl rows n bo arr ws(be+n2w 32)%w rv D Rb Pl Entry Root U P Cut Run Cat Sw Low Band Room(fun j=>Yhfi Yk3 sys j input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)).
Qed.
End QkH.
Module QcI5.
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
Import QaD QbY0 QcCl QcCY Qc3f QdT QcHs Qb2 Q9q QbX QT Qag Qdz Qaw Q2n QHw QFd QH3 Qpl QtM Qan QHv QcHv QcHw Qah QaJ QwK QeO Qa8 Qce Q2O QcHx QQ QLg QoT Qac Qai Qaf QJ QqQ QXx Qa4 QY QN QG Qay Qbx QcHr QcI4 QkH QUc Qak QRO QiG Qk4.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Definition YhqS(start:state 64 HostMemory.HostMemory)lower:=forall sc,reached QG.entry_call start YcO sc ->lower<=clock sc ->Yhq3 start sc lower.
Theorem YhqT input ctxt s0 k lower(eligible:word 64->Prop): (forall cell,w2n YG<=w2n cell ->eligible cell) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YhqP eligible start(lower+1) ->YhqS start(lower+1).
Proof.
intros Eligible D start U P Res sc Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as B.
destruct(Yhps input ctxt s0 k sc(lower+1)D U P Site Time)as(b&sys&bo&arr&pl&rows&n&bs&ws&Rb&Tb&Rsys&Tsys&Gsys&Msys&Ws&Pl&Sw&Low&Cat).
pose proof(reached_trans _ _ _ _ _ _ Rb Rsys)as Root.
pose proof(Yehx input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Receipt.
pose proof(Yei0 input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Seed.
destruct(Y9d input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as(BsBase&Tables&KeyBo).
pose proof(Yhn3 input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Vectors.
destruct Vectors as(rcs0&count0&logs&logdata&stable&data& (_&_&_&Fields) &_).
destruct(Fields 64(n2w 0)ltac:(right;right;right;right;right;left;reflexivity))as(_&_&Zero).
pose proof(YevP input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Rows.
pose proof Receipt as(pub&rcs&count&_&_&_&BsBo&BoR&RA&_).
pose proof Cat as(_&_&_&hp&dir&parts&records&zones&keybuf&floor&_&_&_&_&_&KeyEnd&_).
assert(BoLo:88<=w2n bo)by(change sourceBase with 2701131776 in BsBase;lia).
assert(BoArr:w2n bo<=w2n arr)by lia.
assert(Sponge:w2n YG<=w2n bs)by lia.
assert(Gb:Ygp b bo arr pl rows n bs ws b).
{ split;[exact(path_mapped _ _ _ _ M Rb)|split;[split|split]].
- exact(YO7 b bo arr pl rows n bs ws _ Cat Zero).
- intros c ->;exact Cat.
- reflexivity.
- exact Rows. }
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low(Eligible ws Sw))as(SysJ&BodyGap&Spans).
destruct(Yh7c start sc M Site)as(en&mid&Ren&Fresh&Path).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Te.
destruct(YXN start b(lower+1)M B U P Rb Tb)as(before&Rbefore&ToB&BeB&Entry).
pose proof(Yay _ _ _ _ ToB)as Tbb.
destruct(YX5 input ctxt s0 k(lower+1)D U P before Rbefore ltac:(lia))as(be&hpE&Be&Hp&Room&Digit&Loc).
assert(BeAtB:FLOOKUP(globals b)(strlit "be")=Some(ValWord be))by(rewrite BeB;exact Be).
destruct(Entry(be+n2w 32)%w hpE Hp Room)as(Mfirst&BoB).
assert(Ehp:hpE=bo).
{ pose proof(proj1(proj1(proj2 Gb)))as(h0&key0&owner0&tab0&_&_&_&_& (N&_) &_).
rewrite BoB in N;injection N as E;exact E. }
subst hpE.
pose proof location_keys_checked as(CSk&CJ&CBs&CNib&CWs).
pose proof(proj2(Yaj _ _ CBs _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key(strlit "bs")Ydu YoY=true)ToB))as KBs.
pose proof Cat as((BsG0&_) &_).
assert(XBs:w2n bs+72<=w2n(be+n2w 32)%w).
{ apply(proj2(proj2(proj2(proj2(proj2 Loc)))));rewrite<-KBs;exact BsG0. }
assert(Bs88:88<=w2n bs)by(change sourceBase with 2701131776 in BsBase;lia).
pose proof(proj1(proj2 Tables))as BeforeKey.
assert(KeyBound:w2n(YD bs)+52<=w2n bo).
{ destruct(YmX input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) & (index&h&key&log&owner&tab&_&Key&_&_&_&KeyEnd2&LogEnd&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-;rewrite Sk in Key;injection Key as<-;lia. }
assert(KeyX:w2n(YD bs)+52<=w2n(be+n2w 32)%w).
{ destruct(YmX input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-.
rewrite(proj2(Yaj _ _ CSk _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key sk_key Ydu YoY=true)ToB))in Sk.
pose proof(proj1(proj2(proj2(proj2 Loc)))_ Sk);lia. }
assert(K88:88<=w2n(YD bs))by lia.
assert(KBo24:w2n(YD bs)+24<=w2n bo)by lia.
destruct beacon_call_shape as(Sb&Ab).
destruct history_call_is_system as(hargs&Ah).
assert(BeaconJ:forall bret,evaluate(YjN,b)=(None,bret) ->lower+1<=clock bret -> (Ygp b bo arr pl rows n bs ws b/\Yky b bs bo/\memory b(be+n2w 32)%w=memory b(be+n2w 32)%w) ->Ygp b bo arr pl rows n bs ws bret/\Yky bret bs bo/\memory bret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros bret Run0 T0 J0.
assert(CallAt:reached YaO b YjN b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run0,CallAt.
exact(Y4x input ctxt s0 k b b bret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low(reached_trans _ _ _ _ _ _ Rb CallAt)(YJ _ _(proj1 M)_ _ Rb)Run0 T0(proj1(SysJ be BeAtB))before(YJ _ _(proj1 M)_ _ Rbefore)(reached_trans _ _ _ _ _ _ ToB CallAt)Loc K88 KBo24 KeyX J0). }
assert(HistJ:forall h hret,reached Ylm b Yjo h ->evaluate(YgE,h)=(None,hret) ->lower+1<=clock hret -> (Ygp b bo arr pl rows n bs ws h/\Yky h bs bo/\memory h(be+n2w 32)%w=memory b(be+n2w 32)%w) ->Ygp b bo arr pl rows n bs ws hret/\Yky hret bs bo/\memory hret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros h hret Rh Run0 T0 J0.
assert(CallAt:reached Yjo h YgE h).
{ change(reached(Seq YgE YhP)h YgE h);eapply reached_child;[apply reached_root|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rb Rh)CallAt)as Rs.
rewrite Ah in Run0,Rs.
exact(Y4x input ctxt s0 k b h hret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low Rs(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Rb Rh))Run0 T0(proj2(SysJ be BeAtB)h hargs Rh Ah)before(YJ _ _(proj1 M)_ _ Rbefore)ltac:(rewrite<-Ah;exact(reached_trans _ _ _ _ _ _ ToB(reached_trans _ _ _ _ _ _ Rh CallAt)))Loc K88 KBo24 KeyX J0). }
assert(JointAt:forall init,reached QG.entry_call start(Seq Yen YfA)init ->lower+1<=clock init ->Ygp b bo arr pl rows n bs ws init/\Yky init bs bo/\memory init(be+n2w 32)%w=memory b(be+n2w 32)%w)by(intros init R Ti;exact(Yhq8 input ctxt s0 k b b init(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D M B U P BoLo ltac:(lia)Room XBs Rb eq_refl(conj Gb(conj(Yeve b bs bo BsBase Tables)eq_refl))BeaconJ HistJ R Ti)).
assert(Init:forall init,reached QG.entry_call start(Seq Yen YfA)init ->Ygp b bo arr pl rows n bs ws init)by(intros init R;exact(proj1(JointAt init R(Yevb start en init(lower+1)M Ren ltac:(lia)R)))).
assert(InitC:forall init,reached QG.entry_call start(Seq Yen YfA)init ->Ygp b bo arr pl rows n bs ws init/\Yky init bs bo)by(intros init R;pose proof(JointAt init R(Yevb start en init(lower+1)M Ren ltac:(lia)R))as(G0&H0&_);exact(conj G0 H0)).
assert(KW:Yhpt start(lower+1+1)).
{ intros b' init be' Rb' R Ti Beb.
pose proof(Yfl start b' b(proj1 M)Rb' Rb)as ->.
rewrite BeAtB in Beb;injection Beb as<-.
exact(proj2(proj2(JointAt init R ltac:(lia)))). }
assert(StateAt:forall x,reached QG.entry_call start Yag x ->lower+1<=clock x ->Ygp b bo arr pl rows n bs ws x/\Yky x bs bo).
{ intros x Rx Tx.
exact(Yevd start b x(lower+1)bo arr pl rows n bs ws M B U P InitC(fun u v rv Ru Ev Tv C=>proj1(BodyGap u v rv Ru Ev Tv(proj1 C)(proj2 C)))Rx Tx). }
assert(Body:forall u v rv,reached QG.entry_call start Yag u ->evaluate(Yag,u)=(Some(panSem.Return rv),v) ->lower+1<=clock v ->Ygp b bo arr pl rows n bs ws u ->Ygp b bo arr pl rows n bs ws v).
{ intros u v rv Ru Ev Tv _;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu&Hu);exact(proj1(proj1(BodyGap u v rv Ru Ev Tv Gu Hu))). }
assert(RetAt:Yevl start(lower+1+1)).
{ intros u v rv be2 Ru Ev Tv Hbe;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu&Hu);exact(proj2(BodyGap u v rv Ru Ev ltac:(lia)Gu Hu)be2 Hbe). }
assert(EnvRows:forall pre,reached QG.entry_call start Yag pre ->lower+1+1<=clock pre ->Ylp bo arr pl rows n bs(fun c=>c=ws)pre ->Yky pre bs bo)by(intros pre Rp Tp _;exact(proj2(StateAt pre Rp ltac:(lia)))).
pose proof(Yhpx input ctxt s0 k b(lower+1)bs pl rows n bo arr ws D U P RetAt KW Init(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia)Gu)(fun iter T0 R0=>proj1(Spans iter T0 R0))(path_mapped _ _ _ _ M Rb)Seed Low Sponge Bs88 BeforeKey KeyBound BsBo BoArr KeyEnd EnvRows)as Warm.
exact(Yhq6 input ctxt s0 k b b(lower+1)bs pl rows n bo arr ws D U P Rb Tb Pl(path_mapped _ _ _ _ M Rb)Cat Receipt Seed Low BoLo BoArr Sponge BsBo KeyEnd Init Body Spans Warm sc Site Time).
Qed.
Theorem YhqU input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Yg8 start(lower+1) ->YhqS start(lower+1).
Proof.
intros D start U P Res.
refine(YhqT input ctxt s0 k lower(fun ws=>w2n YG<=w2n ws) (fun _ H=>H)D U P _).
intros b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw.
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(SysJ&Rest).
split;[|exact Rest].
intros be E;split;[|exact(SysJ be E)].
intros ls rv z sys Entry Root Guard Rows Word Run Cut.
pose proof(YhRD input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E)as Room.
pose proof(YgOh Yk3 sys input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)as Band.
exact(Yhg2 input ctxt s0 k b sys z(lower+1)bs pl rows n bo arr ws(be+n2w 32)%w rv D Rb Pl Entry Root U P Cut Run Cat Sw Low Band Room(fun j=>Yhfi Yk3 sys j input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)).
Qed.
End QcI5.
Module QcI6.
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
Import QZ QT QfX QEH Qaa QbL Qao QaMV QaG QdI QadK QdN QQ QdD Qcp QJ QaW Qab Qaj Quq QN QzL.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.
Import Parameters.
Theorem YhqV {F}(s t:state 64 F)ev rec ret bs pl rows n bo arr tx log builder msg fence first a b:let Live:=fun u=>YgH u ev rec bs pl rows n bo arr tx log builder msg fence first a b in mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Live s -> (forall en z r,reached(Yh guestFn_frame_start)s prologue en ->Yl en=Yl s ->evaluate(prologue,en)=(r,z) ->Yb65 r ->clock t<=clock z ->Live z) ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Live t.
Proof.
intros Live M Fr Low Gap Init Pro Run.
destruct(YcLT _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Visit&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run in Time.
destruct(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
assert(Pre:exists u,Live u/\Yx before=Yx u/\memaddrs t=memaddrs u/\be t=be u).
{ destruct Path as[(v&Body&Eq)|(v&handler&Body&Err&Eq&Hcode&Catch)];rewrite Body in Time;destruct(evaluate_invariants _ _ _ _ Body)as(Dz&_&Bz&_).
- exists z;refine(conj(Pro en z _ Visit Entry Body Logic.I Time)(conj Eq _)).
rewrite Dt,Bt,Dz,Bz;split;[symmetry;exact(f_equal(@memaddrs _ _)Entry)|symmetry;exact(f_equal(@be _ _)Entry)].
- destruct(Yh5 handler before v Hcode Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact Eq.
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YI _ _ _ _ Body Men)).
pose proof(Yhw z st _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hst(Pro en z _ Visit Entry Body eq_refl Time))as((V&R&B&P) &L).
exists u;split.
+exact(conj(YX6 st u ev rec err rv Mst B V Fr R Gap P Loc Hand) (YdBR st u ev rec err rv _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mst L B V Fr R Low Gap Loc Hand)).
+split;[exact(f_equal(@Yx F)Res)|].
destruct(evaluate_invariants _ _ _ _ Hand)as(Du&_&Bu&_).
assert(Ds:memaddrs st=memaddrs z)by exact(f_equal(@memaddrs _ _)Hst).
assert(Bs:be st=be z)by exact(f_equal(@be _ _)Hst).
rewrite Dt,Bt,Du,Bu,Ds,Bs,Dz,Bz.
split;[symmetry;exact(f_equal(@memaddrs _ _)Entry)|symmetry;exact(f_equal(@be _ _)Entry)]. }
destruct Pre as(u& (Stack&L) &Data&Dom&Byte).
pose proof(YiC u before ev rec Data Stack)as(V&R&B&base&sp&cap&fp&top&Ptr&Sp&Cap&Rest).
destruct(YK6 _ _ _ _ R Tail)as(Gl&Keep).
assert(W:forall i,i<=232 ->Yj last ev i=Yj before ev i).
{ intros i Small;unfold Yj;destruct Keep as[Eq|(_&Safe)];[now rewrite Eq|apply Safe].
intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Fit&_);change(w2n ev+280<=2965299200)in Fit.
rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- apply(YiC last t ev rec End).
split;[unfold YE in*;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in*;now rewrite Gl|]]].
exists base,sp,cap,fp,top;rewrite !W by lia;rewrite Gl;auto 8.
- injection End as Mt Gt;injection Data as Mu Gu.
apply(YzE u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L);try assumption.
+intros;now rewrite Gt,Gl,Gu.
+intros addr H;rewrite Mt,<-Mu;destruct Keep as[Eq|(_&Safe)];[now rewrite Eq|apply Safe].
intro Eq;subst addr;destruct Fr as(_&Fit&_);change(w2n ev+280<=2965299200)in Fit.
rewrite Yo in H by(change(dimword 64)with 18446744073709551616;lia);lia.
+intros i I;unfold Yj;rewrite Mt,<-Mu;apply W;lia.
Qed.
End QcI6.
Module QcI7.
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
Import QG QJ QT QN QQ Qao QaI Qab Qa5 FrameIterationWork.
Import Qaj Qac Qfp QaX Qat QdN QdD Quq.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qau Qaq QaU QbBV QbBw QT2.
Section Step.
Context {F:Type} (p:state 64 F) (lower:N) (ev rec bs pl rows n bo arr tx log:word 64) (builder:builder_region)(msg fence first:word 64) (a b:table_instance).
Local Abbreviation Live:=(fun u:state 64 F=>YgH u ev rec bs pl rows n bo arr tx log builder msg fence first a b).
Definition YhqW f:=forall site args x body ls rt r y,YN site f args ->reached prologue p site x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,y) ->Yah r ->lower<=clock y ->Live x ->Live y.
Theorem YhqX z outcome:mapped p ->Live p ->evaluate(prologue,p)=(outcome,z) ->Yb65 outcome ->lower<=clock z ->YhqW(strlit "move_ether") ->YhqW(strlit "emit_transfer_log") ->YhqW(strlit "run_precompile") ->Live z.
Proof.
intros M Init Run Exit Time Move Emit Pre.
set(Inv:=fun u:state 64 F=>exists w,Live w/\Yx u=Yx w/\memaddrs w=memaddrs p/\be w=be p).
assert(Get:forall u,memaddrs u=memaddrs p ->be u=be p ->Inv u ->Live u).
{ intros u Dom Byte(w&L&E&D&B).
exact(YdBQ w u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E(eq_trans Dom(eq_sym D))(eq_trans Byte(eq_sym B))L). }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(Get z D B).
apply(YfDr p z Inv lower outcome(proj1 M)Run Exit Time).
- intros u t E(w&L&A&Rest);exists w;exact(conj L(conj(eq_trans E A)Rest)).
- exists p;auto.
- intros site f args x body ls rt r y Wr Here At En Call Good Low Old.
assert(Dx:memaddrs x=memaddrs p)by exact(eq_trans(proj2(path_mapped _ _ _ _ M At))(eq_sym(proj2 M))).
pose proof(reached_byte_order _ _ _ _ At)as Bx.
destruct(evaluate_invariants _ _ _ _ Call)as(Dy&_&By&_).
exists y;refine(conj _(conj eq_refl(conj(eq_trans Dy Dx)(eq_trans By Bx)))).
pose proof(Get x Dx Bx Old)as L.
destruct(Y5F f Wr)as[->|[->| ->]].
+exact(Move site args x body ls rt r y Here At En Call Good Low L).
+exact(Pre site args x body ls rt r y Here At En Call Good Low L).
+exact(Emit site args x body ls rt r y Here At En Call Good Low L).
Qed.
End Step.
End QcI7.
Module QcI8.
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
Import QJ QT QN Qao QaI Qab Qa5 FrameIterationWork.
Import Qfp QaX Qat.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
End QcI8.
Module QcI9.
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
Import QJ QT QN Qao QaI Qab Qa5 FrameIterationWork.
Import Qfp QaX Qat.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
End QcI9.
Module QcIA.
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
Import QDI QbWi QZ QT QQ QJ QN Qac Qat Qbes Qao Qab QG QaG QFp QbXE Qjd Qa2 Qbs Qaa QdN Qcp Qbi QpD QbYH QbL Qef.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhqY input ctxt s0 k(x y:S)child floor rv rec bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->YH child ->scratchStart<=w2n floor ->Yhu x child floor ->YgH x child rec bs pl rows n bo arr tx log builder msg fence first a b ->evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->YgH y child rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros D start M Reach Fr Lo Fresh((Ev&Cur& (w&Empty) &base&sp&cap&fp&top0&Base&Sp&Cap&Size&Bound&Low&High&Top&Fp&Rest) &R& (oldhp&Access) &Link)Run.
pose proof R as(hp&old&fresh&warm&Ptr&Al&Lim&_).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(YgMP x y _ hp rv(or_introl eq_refl)Mx Ptr Al Lim Run)as(top&Stop&Align&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(proj1 Fr)as Bottom.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(child+n2w i)%w=w2n child+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Keep:forall addr,w2n addr+8<=w2n hp \/w2n child<=w2n addr ->memory y addr=memory x addr).
{ intros addr Zone.
refine(YgPN input ctxt s0 k x y child hp rv addr D M Reach Fr Ev Ptr Lim ltac:(lia)_ Run).
destruct Fresh as(l&data&L&Fit&Hi&Slot&Data&Count&Capacity).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Capacity))_)).
change(w2n hp<=scratchStart)in Lim.
specialize(Off 88 ltac:(lia)).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(Range:w2n data<=w2n q<w2n child).
{ destruct V as[(i&I& ->)|Band];[rewrite Yo by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia. }
assert(Fields:forall i,i<=232 ->Yj y child i=Yj x child i).
{ intros i H;unfold Yj;apply Keep;rewrite Off by lia;lia. }
split.
- unfold YE in Ev;unfold Ya6,YE,empty_word,Yg1.
split;[|split;[|split;[exists w|exists base,sp,cap,fp,top0;rewrite !Fields by lia;refine(conj Base(conj Sp(conj Cap(conj Size(conj Bound(conj Low(conj High(conj _(conj _ Rest)))))))))]]].
all:lazymatch goal with|- FLOOKUP _ ?key=_=>rewrite(YbP _ _(YbL key 10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run);assumption end.
- destruct(YdBC x y _ _ _ _ _ _ _ _ _ _ _ _ child oldhp a b hp R Ptr Access Link Dom Byte(fun addr Bound0 _=>Keep addr(or_introl Bound0)) (fun i I=>Fields i ltac:(lia)))as(A&L).
split;[|split;[exists hp;exact A|exact L]].
refine(YXc x y _ _ _ _ _ _ _ _ _ _ _ _ hp top R Ptr Stop Align Span _ _ Dom Byte(fun addr H=>Keep addr(or_introl H))).
+exact(YbP _ _(YbL(strlit "bs")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
+exact(YbP _ _(YbL(strlit "ts")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
Qed.
End QcIA.
Module QcIB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qbq QT Qdd QQ QFz QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import Ast.
Import Parameters.
Import QbIE QJ.
Import ListNotations.
Import QdX Qag Qcd.
Definition YhqZ:=List.map strlit["ws_get_account_optional";"get_pre_state_account_optional";"get_account_optional";"get_account";"u256_lt";"acct_copy";"u256_sub";"jset";"set_account";"u256_is_zero";"acct_is_empty";"htab_item";"htab_del";"jdel";"destroy_storage";"destroy_account";"modify_state_commit";"u256_add"].
Definition Yhqa:=Eval vm_compute in fold_left YqS YhqZ storage_seed.
Lemma YgRh:arena_check Yhqa(Yh guestFn_move_ether)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yhqb {F}(s t:state 64 F)sp v:mapped s ->Ymz sp(globals s) ->evaluate(Yh guestFn_move_ether,s)=(Some(panSem.Return v),t) ->Ymz sp(globals t).
Proof.
intros M Sp Run.
pose proof(Ypf YqS(@Yta(Ymz sp)F) (@YDk(Ymz sp)(YVU sp)F)YhqZ storage_seed(YffB sp))as Env.
exact(Yql _(YVU sp)_ Env _ YgRh s t _ M Sp Run Logic.I).
Qed.
Definition Yhqc:=List.map strlit["ev";"cur_cont";"frame_mem_ptr";"evm_empty"].
Definition move_names:=Eval vm_compute in Ydx(call_closure 5000[](QdX.callees(Yh guestFn_move_ether))).
Lemma Yhqd:forallb(fun key=>forallb(entry_ok key move_names)(functions guestAst) &&keeps_key key move_names(Yh guestFn_move_ether))Yhqc=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yhqe {F}(s t:state 64 F)r:code s=Yi ->evaluate(Yh guestFn_move_ether,s)=(r,t) ->forall key,List.In key Yhqc ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
pose proof(proj1(forallb_forall _ _)Yhqd key K)as H;apply andb_true_iff in H as(A&B).
exact(Yap key move_names A(Yh guestFn_move_ether,s)C B r t Run).
Qed.
End QcIB.
Module QcIC.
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
Import QZ QT QQ QJ QN Qac Qat Qao QaU QdD Qab Qaq QG QaG QFp Qjd Qbs Qaa Qbeu QjS Qjt QcK QdH Qch Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcIB Qcp Qef QbL.
Theorem Yhqf {F}(en x t:state 64 F)ev rec site args body ls rt r:mapped en ->YH ev ->w2n rec+104<=w2n ev -> (forall cell,w2n rec<=w2n cell ->Yxs en cell) ->reached prologue en site x ->YN site(strlit "move_ether")args ->QJ.entry_call x(strlit "move_ether")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,t) ->Yah r ->Ya6 x ev rec ->Ya6 t ev rec.
Proof.
intros M Fr Gap Cells At Here Enter Run Flow(Ev&R& (w&E) &base&sp&cap&fp&top&Base&Sp&Cap&Size&Bound&Low&High&Top&Fp&Rest).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcN x t(strlit "move_ether")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Run Flow)as(rv& ->).
assert(Fn:body=Yh guestFn_move_ether)by(rewrite(Qch.entry_body x _ _ _ _ _(proj1 Mx)Enter);reflexivity).
subst body.
pose proof(Yhqe(set_locals ls(dec_clock x))t _(proj1 Mx)Run)as Keep.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Fields:forall i,i<=232 ->Yj t ev i=Yj x ev i).
{ intros i H;unfold Yj;refine(Cells _ _ site x args _ ls rt At Here Enter _ t Run Flow).
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YE in Ev;unfold Ya6,YE,empty_word,Yg1.
split;[|split;[|split;[exists w|exists base,sp,cap,fp,top;rewrite !Fields by lia;refine(conj Base(conj Sp(conj Cap(conj Size(conj Bound(conj Low(conj High(conj _(conj _ Rest)))))))))]]].
4:exact(Yhqb(set_locals ls(dec_clock x))t top rv Mx Top Run).
all:rewrite Keep by(cbn;tauto);assumption.
Qed.
End QcIC.
Module QcID.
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
Import QDI QbWi QZ QT QQ QJ QN Qac Qat Qbes Qao QdD Qab Qaq QG QFp Qjd Qbs Qaa Qbeu QjS Qjt QcK QdH Qch QcIA QdN QcI7 Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcIC QaL Qi5 Qb1 Qbv Qar Qfj.
Section Move.
Context {F:Type} (en:state 64 F) (lower:N) (ev rec bs pl rows n bo arr tx log:word 64) (builder:builder_region)(msg fence first:word 64) (a b:table_instance).
Definition Yhqg:=forall site args x ls rt rv y,YN site(strlit "move_ether")args ->reached prologue en site x ->QJ.entry_call x(strlit "move_ether")args(Yh guestFn_move_ether)ls rt ->evaluate(Yh guestFn_move_ether,set_locals ls(dec_clock x))=(Some(panSem.Return rv),y) ->lower<=clock y ->YgH x ev rec bs pl rows n bo arr tx log builder msg fence first a b ->Yam y bs pl rows n bo arr tx log builder msg fence first/\ (forall i,i=152 \/i=160 ->Yj y msg i=Yj x msg i) /\ forall base len addr,(YV a base len \/YV b base len) ->YA base len addr ->memory y addr=memory x addr.
Theorem Yhqh:mapped en ->YH ev ->w2n rec+104<=w2n ev -> (forall cell,w2n rec<=w2n cell ->Yxs en cell) ->Yhqg ->YhqW en lower ev rec bs pl rows n bo arr tx log builder msg fence first a b(strlit "move_ether").
Proof.
intros M Fr Gap Cells Regions site args x body ls rt r y Here At Enter Run Flow Time Live.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcN x y(strlit "move_ether")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Run Flow)as(rv& ->).
assert(Fn:body=Yh guestFn_move_ether)by(rewrite(Qch.entry_body x _ _ _ _ _(proj1 Mx)Enter);reflexivity).
subst body.
destruct(Regions site args x ls rt rv y Here At Enter Run Time Live)as(Tables&Handles&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct Live as(Stack&_& (floor&Pa&Pb&Wa&Wb&Ra&Rb&Apart) &Links).
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(C:forall i,i=168 \/i=176 ->Y8(memory y)ev i=Y8(memory x)ev i).
{ intros i H;unfold Y8;f_equal;refine(Cells _ _ site x args _ ls rt At Here Enter _ y Run Flow).
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(H:forall i,i=152 \/i=160 ->Y8(memory y)msg i=Y8(memory x)msg i).
{ intros i I;unfold Y8;f_equal;exact(Handles i I). }
split;[exact(Yhqf en x y ev rec site args _ ls rt _ M Fr Gap Cells At Here Enter Run Flow Stack)|].
refine(conj Tables(conj _ _)).
- exists floor;unfold Yfp;rewrite !C by auto.
refine(conj Pa(conj Pb(conj Wa(conj Wb(conj _(conj _ Apart)))))).
+exact(YeM x y floor a Ra Dom Byte(fun p n c S=>Keep p n c(or_introl S))).
+exact(YeM x y floor b Rb Dom Byte(fun p n c S=>Keep p n c(or_intror S))).
- unfold Ybi;rewrite !C,!H by auto;exact Links.
Qed.
End Move.
End QcID.
Module QcIE.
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
Import QJ QT QN Qao QaI Qab Qa5 FrameIterationWork.
Import Qfp QaX Qat.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
End QcIE.
Module QcIF.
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
Import QJ QT QN Qao QaI Qab Qa5 FrameIterationWork.
Import Qfp QaX Qat.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
End QcIF.
Module QcIG.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC QaL QN Qar Qau Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import QaT Qbkq Qi5 Qcv Qbv Qao QZ.
Import List.
Import ListNotations.
Lemma Yhqi {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b:let owns:=YS bs pl rows n bo arr tx log builder fence first in Yam s bs pl rows n bo arr tx log builder msg fence first ->Yfp s floor child a b ->Y8(memory s)child 168=Y8(memory s)msg 152 ->Y8(memory s)child 176=Y8(memory s)msg 160 -> (forall hp,Yn s hp ->YgsA s t bs tx msg hp owns) ->forall base len addr,(YV a base len \/YV b base len) ->YA base len addr ->memory t addr=memory s addr.
Proof.
intros owns(hp&old&fresh&warm&H&Al&Limit&Bsf&Txf&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)C Ac St.
intros Cells.
pose proof(proj2(Cells hp H)old fresh warm Block Tx Warm Group)as Keep.
inversion Warm as[|? ? ? ? Ba Tail];subst;inversion Tail as[|? ? ? ? Bb End];subst;inversion End;subst.
destruct Ba as((_&Sa) &_),Bb as((_&Sb) &_).
cbn[record_offset]in Sa,Sb.
destruct C as(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb);rewrite Ac in Pa;rewrite St in Pb.
unfold Y8 in Pa,Pb;unfold Yj in Sa,Sb;rewrite Sa in Pa;rewrite Sb in Pb;cbn[theWord]in Pa,Pb.
lazymatch type of Pa with Yq a=Yq ?x=>set(account:=x)in*end.
lazymatch type of Pb with Yq b=Yq ?x=>set(storage:=x)in*end.
assert(Ia:List.In account((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(Ib:List.In storage((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
pose proof(proj1(proj1 Group account Ia))as Aready;pose proof(proj1(proj1 Group storage Ib))as Bready.
assert(Aeq:a=account)by(exact(Ya8 s floor hp a account(proj1 Ra)Aready Pa)).
assert(Beq:b=storage)by(exact(Ya8 s floor hp b storage(proj1 Rb)Bready Pb)).
rewrite Aeq,Beq;intros base len addr[Seg|Seg]Word.
- exact(Keep account base len addr Ia Seg Word).
- exact(Keep storage base len addr Ib Seg Word).
Qed.
End QcIG.
Module QcIH.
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
Import alignment.
Import QiY QlT QT QAr QvB Qch Qaw Qav Qvn Qah QaJ QaU QS7 QQ Qai Qcj QfT QU5 Qaf Qaq QJ QN QG Qlq Qae Qas Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Definition Yhqj(p:prog 64):=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "run_precompile") |_=>false end.
Example pre_watch_checks:forallb(YaG Yhqj YmP)(functions guestAst)=true/\ forallb(YaG Yhqj YjP)(functions guestAst)=true/\ excludes_site Yhqj YjP Ygu=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Lemma Yhqk:Yq2(Yh guestFn_run_precompile).
Proof. unfold Yq2,YbL7;intros k I;cbn[YJy map List.In]in I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma Yhql:complete_pairs(Yh guestFn_run_precompile)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yhqm input ctxt s0 k lower site x args body ls rt r y hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start site x ->YN site(strlit "run_precompile")args ->QJ.entry_call x(strlit "run_precompile")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,y) ->Yah r ->lower<=clock y ->Yn x hp ->w2n hp<=w2n Yy ->exists top,Yn y top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy.
Proof.
intros D start U P At Here Entry Run Flow Time Ptr Lim.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YZV x y _ args body ls rt r(w2n hp)C(or_intror(or_introl eq_refl))Entry(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(top&Stop&Span).
assert(Fn:body=Yh guestFn_run_precompile)by(rewrite(Qch.entry_body x _ _ _ _ _ C Entry);reflexivity).
subst body.
assert(Edge:child_run site x(Yh guestFn_run_precompile)(set_locals ls(dec_clock x))).
{
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];[eapply called_run|eapply bound_run];exact Entry. }
destruct pre_watch_checks as(C1&C2&C3).
assert(Ar:Y7 x).
{ refine(Yld Yhqj start x site lower C1 C2 eq_refl eq_refl C3 _ _ M(Yab _ _ _ D)U P _ At _).
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity.
- exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(evaluate_clock _ _ _ _ Run)(YBs _ _ _ _ Edge))). }
destruct(Yg9H input ctxt s0 k lower _ y _ r D U P(reached_child _ _ _ _ _ _ At Edge)Yhqk Yhql Run Flow Time ltac:(destruct Ar as(h&f&sp&T);exists h,f,sp;exact T))as(h&fp&sp& (Hh&_) &_&_&_&_&_&Ah&_).
rewrite Stop in Hh;injection Hh as<-;exists top;auto.
Qed.
End QcIH.
Module QcII.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QZ Qag Qch Qaa QbL Qao QaG QUQ QaU Qmx Qef Qgk Qcp Qaq QJ QN QG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import Ast.
Import Parameters.
Import ListNotations.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Definition pre_keys:=List.map strlit["ev";"cur_cont";"frame_mem_ptr";"evm_empty";"scratch_ptr";"bs";"ts"].
Definition Yhqn:=List.map strlit["add_sat";
"alloc";
"be_top_bit";
"bit_length64";
"blake2_g";
"blake2b_f";
"bls_fp_add";
"bls_fp_add_raw";
"bls_fp_decode64";
"bls_fp_encode64";
"bls_fp_eq";
"bls_fp_from_be48";
"bls_fp_from_mont";
"bls_fp_half_can";
"bls_fp_inv";
"bls_fp_inv_raw";
"bls_fp_is_high";
"bls_fp_is_zero";
"bls_fp_lt_raw";
"bls_fp_mul";
"bls_fp_neg";
"bls_fp_pow";
"bls_fp_sgn0";
"bls_fp_shr1";
"bls_fp_sqr";
"bls_fp_sub";
"bls_fp_sub_raw";
"bls_fp_to_be48";
"bls_fp_to_mont";
"bls_g1_add_exec";
"bls_g1_msm_discount";
"bls_g1_msm_exec";
"bls_g2_add_exec";
"bls_g2_msm_discount";
"bls_g2_msm_exec";
"bls_map_fp2_to_g2_exec";
"bls_map_fp_to_g1_exec";
"bls_pairing_exec";
"bn254_g1_add";
"bn254_g1_mul";
"bn254_g1_to_bytes";
"bn254_init";
"bn254_miller_raw";
"bn254_pairing_check";
"bn254_parse_g1";
"bn254_parse_g2";
"bn_divmnu";
"bn_from_be";
"bn_mod";
"bn_mul";
"bn_to_be";
"bswap64";
"buffer_read";
"ceil32";
"charge_gas";
"digits_divmod";
"digits_len";
"digits_to_u256";
"div64by32";
"divmnu";
"ec_add_affine";
"ec_double";
"ec_is_infinity";
"ec_mul2";
"ec_set_affine";
"ec_set_infinity";
"ec_to_affine";
"ecp_add";
"ecp_double";
"ecp_is_inf";
"ecp_linefunc";
"ecp_mul";
"ecp_set_inf";
"fe_add";
"fe_eq";
"fe_is_zero";
"fe_mul";
"fe_mul_small";
"fe_neg";
"fe_set_one";
"fe_set_zero";
"fe_sqr";
"fe_sub";
"fn_inv";
"fn_mul";
"fp12_conj";
"fp12_copy";
"fp12_exp_x";
"fp12_final_exp";
"fp12_frob";
"fp12_inv";
"fp12_is_one";
"fp12_mul";
"fp12_pow_absx";
"fp12_set_one";
"fp2_add";
"fp2_conj";
"fp2_copy";
"fp2_eq";
"fp2_inv";
"fp2_is_zero";
"fp2_mul";
"fp2_mul_xi";
"fp2_neg";
"fp2_pow";
"fp2_scale";
"fp2_set_one";
"fp2_set_zero";
"fp2_sgn0";
"fp2_sqr";
"fp2_sub";
"fp6_add";
"fp6_copy";
"fp6_inv";
"fp6_mul";
"fp6_mul_v";
"fp6_neg";
"fp6_set_one";
"fp6_set_zero";
"fp6_sub";
"fp_add";
"fp_inv";
"fp_mul";
"fp_neg";
"fp_pow";
"fp_reduce";
"fp_sqr";
"fp_sqrt";
"fp_sub";
"fq12_cast";
"fq12_frob";
"fq12_inv";
"fq12_mul";
"fq12_pow_words";
"fq12_reduce";
"fq12_sqr";
"fq12_twist";
"fq2_mul";
"fq_add";
"fq_from_mont";
"fq_inv";
"fq_mul";
"fq_mul_small";
"fq_neg";
"fq_poly_deg";
"fq_poly_submul";
"fq_sub";
"fq_to_mont";
"g1_add";
"g1_copy";
"g1_decode";
"g1_double";
"g1_encode";
"g1_is_inf";
"g1_mul";
"g1_normalize";
"g1_on_curve";
"g1_set_inf";
"g1_subgroup_check";
"g2_add";
"g2_copy";
"g2_decode";
"g2_double";
"g2_encode";
"g2_is_inf";
"g2_mul";
"g2_neg";
"g2_normalize";
"g2_on_curve";
"g2_set_inf";
"g2_subgroup_check";
"heap_mark";
"heap_release";
"is_zero_bytes";
"iso_horner_fp";
"iso_horner_fp2";
"iso_map_g1";
"iso_map_g2";
"keccak256";
"keccak_absorb_block";
"keccak_f1600";
"kzg_decompress_g1";
"kzg_load_g1";
"kzg_neg_scalar";
"kzg_point_evaluation_exec";
"kzg_verify";
"map_fp2_to_g2";
"map_fp_to_g1";
"max";
"memcpy";
"memeq";
"memzero";
"min";
"mod_half";
"mod_sub";
"modexp";
"modexp_gas";
"modinv_bin";
"mul64x64";
"nlz32";
"p256_ec_add_affine";
"p256_ec_double";
"p256_ec_mul2";
"p256_fp_add";
"p256_fp_mul";
"p256_fp_reduce";
"p256_fp_sqr";
"p256_fp_sub";
"p256_on_curve";
"p256_set_affine";
"p256_set_infinity";
"p256_verify";
"pair_accumulate";
"pair_addition_step";
"pair_doubling_step";
"pair_ell";
"pair_miller_loop";
"pre_alt_bn128_add";
"pre_alt_bn128_mul";
"pre_alt_bn128_pairing_check";
"pre_blake2f";
"pre_bls_g1_add";
"pre_bls_g1_msm";
"pre_bls_g2_add";
"pre_bls_g2_msm";
"pre_bls_map_fp2_to_g2";
"pre_bls_map_fp_to_g1";
"pre_bls_pairing";
"pre_ecrecover";
"pre_identity";
"pre_kzg_point_evaluation";
"pre_modexp";
"pre_p256verify";
"pre_ripemd160";
"pre_sha256";
"ripemd160";
"ripemd160_block";
"rmd_f";
"rmd_k";
"rmd_kp";
"run_precompile";
"sat_word";
"secp256k1_address_of_point";
"secp256k1_decompress_r";
"secp256k1_ecrecover";
"secp256k1_recover";
"sha256";
"sha256_block";
"sha256_finish";
"sha256_state_init";
"st_be32";
"st_be64";
"st_le32";
"st_le64";
"swu_g1";
"swu_g2";
"swu_sqrt_division_fp";
"swu_sqrt_division_fp2";
"trap_with";
"u256_add";
"u256_add_carry";
"u256_bit";
"u256_bit_length";
"u256_divmod";
"u256_eq";
"u256_fits_word";
"u256_from_be";
"u256_is_zero";
"u256_limb";
"u256_lt";
"u256_mod";
"u256_mul_full";
"u256_mulmod";
"u256_sub";
"u256_to_be32";
"u256_to_digits";
"udivmod";
"words_of"].
Import Ascii.
Fixpoint pre_eq(x y:list ascii):bool:=match x,y with|[],[]=>true|h::xs,k::ys=>if Ascii.eqb h k then pre_eq xs ys else false|_,_=>false end.
Definition pre_names(f:mlstring):=existsb(fun g=>pre_eq(explode f)(explode g))Yhqn.
Lemma Yhqo:forallb(fun key=>forallb(entry_ok key pre_names)(functions guestAst) &&keeps_key key pre_names(YhM))pre_keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yhqp {F}(s t:state 64 F)r:code s=Yi ->evaluate(YhM,s)=(r,t) ->forall key,List.In key pre_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
pose proof(proj1(forallb_forall _ _)Yhqo key K)as H;apply andb_true_iff in H as(A&B).
exact(Yap key pre_names A(YhM,s)C B r t Run).
Qed.
Local Opaque guestAst Yi evaluate.
Theorem Yhqq input ctxt s0 k site x child rec args b ls rt outcome y:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->code x=Yi ->reached QG.entry_call(set_clock k s0)site x ->YN site(strlit "run_precompile")args ->QJ.entry_call x(strlit "run_precompile")args b ls rt ->Ya6 x child rec ->YH child ->evaluate(b,set_locals ls(dec_clock x))=(outcome,y) ->Yah outcome ->Ya6 y child rec.
Proof.
intros D Code At Call Entry(Active&Cur& (w&E) &base&sp&cap&fp&top&Base&Sp&Cap&Size&Bound&Low&High&Top&Fp&Rest)Fr Run Flow.
assert(Body:b=YhM).
{ rewrite(Qch.entry_body x _ _ _ _ _ Code Entry);reflexivity. }
subst b.
pose proof(Yhqp(set_locals ls(dec_clock x))y outcome Code Run)as Keep.
assert(Fields:forall off,off=8 \/off=16 \/off=232 ->Yj y child off=Yj x child off).
{ intros off Off.
assert(Above:scratchStart<=w2n(child+n2w off)%w).
{ destruct Fr as(Bottom&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(YfFe input ctxt s0 k site x args ls rt child(child+n2w off)%w outcome y D At Call Entry Active Fr Above(or_intror(ex_intro _ off(conj(or_intror Off)eq_refl))) (Y3M _ Above)Run Flow). }
unfold YE in Active;unfold Ya6,YE,empty_word,Yg1.
split;[|split;[|split;[exists w|exists base,sp,cap,fp,top;rewrite !Fields by lia;refine(conj Base(conj Sp(conj Cap(conj Size(conj Bound(conj Low(conj High(conj _(conj _ Rest)))))))))]]].
all:rewrite Keep by(cbn;tauto);assumption.
Qed.
End QcII.
Module QcIJ.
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
Import QaC Qat Qi5 Qb1 Qch Qaa Qao Qah QaU QcI7 QdN QQ Qai Qgk QdD Qaf Qaq QJ Qbv QY QcIG Qbkq QN Qar Qau QG QcIH QbOd QcII Qae Qfj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Pre.
Context(en:state 64 HostMemory.HostMemory) (lower:N) (ev rec bs pl rows n bo arr tx log:word 64) (builder:builder_region)(msg fence first:word 64) (a b:table_instance).
Definition Yhqr:=forall site args x ls rt r y hp,YN site(strlit "run_precompile")args ->reached prologue en site x ->QJ.entry_call x(strlit "run_precompile")args YhM ls rt ->evaluate(YhM,set_locals ls(dec_clock x))=(r,y) ->Yah r ->lower<=clock y ->YgH x ev rec bs pl rows n bo arr tx log builder msg fence first a b ->Yn x hp ->YgsA x y bs tx msg hp(YS bs pl rows n bo arr tx log builder fence first).
Theorem Yhqs input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start prologue en ->YH ev ->Yhqr ->YhqW en lower ev rec bs pl rows n bo arr tx log builder msg fence first a b(strlit "run_precompile").
Proof.
intros D start U P Reach Fr Cells site args x body ls rt r y Here At Enter Run Flow Time Live.
pose proof(reached_trans _ _ _ _ _ _ Reach At)as Rx.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YJ _ _(proj1 M)_ _ Rx)as Cx.
assert(Fn:body=YhM)by(rewrite(Qch.entry_body x _ _ _ _ _ Cx Enter);reflexivity).
subst body.
pose proof Live as(Stack&Tables& (floor&Pa&Pb&Wa&Wb&Ra&Rb&Apart) &Links).
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Lim&_).
pose proof(Cells site args x ls rt r y hp Here At Enter Run Flow Time Live Ptr)as Frame.
pose proof(Yhqi x y bs pl rows n bo arr tx log builder msg fence first ev floor a b Tables(conj Pa(conj Pb(conj Wa(conj Wb(conj Ra(conj Rb Apart)))))) (proj1 Links)(proj2 Links) (fun h H=>Cells site args x ls rt r y h Here At Enter Run Flow Time Live H))as Keep.
destruct(Yhqm input ctxt s0 k lower site x args _ ls rt r y hp D U P Rx Here Enter Run Flow Time Ptr Lim)as(top&Stop&Align&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Yhqp(set_locals ls(dec_clock x))y r Cx Run)as Keys.
assert(C:forall i,i=168 \/i=176 ->Y8(memory y)ev i=Y8(memory x)ev i).
{ intros i H;unfold Y8;f_equal;exact(Yfz6 input ctxt s0 k site x ev args _ ls rt r y i D Rx Here Enter(proj1 Stack)Fr H Run Flow). }
assert(H:forall i,i=152 \/i=160 ->Y8(memory y)msg i=Y8(memory x)msg i).
{ intros i I;unfold Y8;f_equal;apply(proj1 Frame);right;right;unfold YA.
destruct Tables as(h&_&_&_&_&_&_&_&_&_&Top&First&_).
pose proof(w2n_lt h);rewrite Yo by lia;lia. }
split;[exact(Yhqq input ctxt s0 k site x ev rec args _ ls rt r y D Cx Rx Here Enter Stack Fr Run Flow)|].
refine(conj(YgsB x y _ _ _ _ _ _ _ _ _ _ _ _ hp top Tables Ptr Stop Align Span(Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Dom Byte Frame)(conj _ _)).
- exists floor;unfold Yfp;rewrite !C by auto.
refine(conj Pa(conj Pb(conj Wa(conj Wb(conj _(conj _ Apart)))))).
+exact(YeM x y floor a Ra Dom Byte(fun p n c S=>Keep p n c(or_introl S))).
+exact(YeM x y floor b Rb Dom Byte(fun p n c S=>Keep p n c(or_intror S))).
- unfold Ybi;rewrite !C,!H by auto;exact Links.
Qed.
End Pre.
End QcIJ.
Module QcIK.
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
Import List.
Import ListNotations.
Import Qat Qao QaX QaI QJ Qab Qfp QN QcIJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
End QcIK.
Module QcIL.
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
Import Qat Qao QdD QJ QN Qau QG Qae QcIJ Qvm Qbey QcK Qbi.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Pre.
Context(en:state 64 HostMemory.HostMemory) (lower:N) (ev rec bs pl rows n bo arr tx log:word 64) (builder:builder_region)(msg fence first:word 64) (a b:table_instance).
Theorem Yhqt input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)prologue en ->YH ev ->Yhqr en lower ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros D Root Fr site args x ls rt r y hp Here At Enter Run Flow Time(Stack&Tables&_)Ptr.
pose proof(YbI _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
destruct Tables as(h&old&fresh&warm&H&Al&Lim&BT&TF&FM&Top&FH&Bs&_).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
assert(Keep:forall addr,w2n bs<=w2n addr ->w2n addr+8<=w2n hp ->memory y addr=memory x addr).
{ intros addr Above Below.
exact(Ygf8 input ctxt s0 k en(set_locals ls(dec_clock x))ev bs hp addr r y D Root Visit(proj1 Stack)Fr Bs Ptr Lim Above Below Run Flow). }
split.
- intros addr[[L E]|[[L E]|[L E]]];apply Keep;lia.
- intros old' fresh' warm' _ _ _ Group row base len addr I Seg[Low End].
destruct(proj1 Group row I)as(Ready&Apart).
pose proof(YkT bs pl rows n bo arr tx log builder fence first)as Prefix.
pose proof(Yeqk x hp row bs base len Ready Seg(Apart _ _ base len Prefix Seg)).
destruct Ready as(Base&Width&Wide&Rep).
destruct(YcF x hp _ _ _ _ Rep Base Wide base len Seg)as(_&_&Upper).
apply Keep;lia.
Qed.
End Pre.
End QcIL.
Module QcIM.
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
Import List.
Import ListNotations.
Import Qat Qao QaX QaI QJ Qab Qfp QN QcIJ QcIL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
End QcIM.
Module QcIN.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qab Qae.
Open Scope N_scope.
Import QaQ Qae.
Lemma Yhqu {F}(x:state 64 F)bs tx msg fence first owns fence' first' hp:YZ x bs tx msg fence first owns ->Yn x hp ->w2n tx+72<=w2n fence' ->w2n fence'<=w2n msg ->w2n msg+176<=w2n first' ->w2n first'+88<=w2n hp ->YZ x bs tx msg fence' first' owns.
Proof.
intros(h&os&fs&ws&H&Al&Max&BsTx&_&_&_&_&Rest)Ptr A B C D.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
exists hp,os,fs,ws;exact(conj Ptr(conj Al(conj Max(conj BsTx(conj A(conj B(conj C(conj D Rest)))))))).
Qed.
End QcIN.
Module QcIO.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QT QU Q9P QQ QbO Qac Qaq QJ QN QG Q2A.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).
Import Q94 QZ Qao Qbn QaG QdD QjS QcK.
Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.
Import Qab QS8 Q5F.
Local Lemma loaded_transfer_domains {F}(en caller:state 64 F)site args body ls rt ev msg:mapped en ->YE en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->reached prologue en site caller ->YN site(strlit "move_ether")args ->QJ.entry_call caller(strlit "move_ether")args body ls rt ->memaddrs en(msg+n2w 16)%w/\memaddrs en(msg+n2w 32)%w.
Proof.
intros M E Fr Cell At Here(vs&Args&_).
pose proof(YdaS en caller site args msg(proj1 M)At Here(YYD en ev msg E(Ycm en ev 112 M Fr ltac:(lia)eq_refl)Cell))as Msg.
rewrite(YdaN en caller site args(proj1 M)At Here)in Args.
change(extra.OPT_MMAP(eval caller)[panLang.Load One(increment(strlit "msg")(n2w 16));panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 16))))as[from|]eqn:A;[|discriminate].
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 32))))as[to|]eqn:B;[|discriminate].
rewrite(proj2 M),<-(proj2(path_mapped _ _ _ _ M At));split; [exact(YdoN caller _ _ from(Ybh _ _ _ _ Msg)A) |exact(YdoN caller _ _ to(Ybh _ _ _ _ Msg)B)].
Qed.
Import QbZQ.
End QcIO.
Module QJJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ QT QU Qav Qam Qbo QdX QjS QdD Qaq QJ QbG QN.
Import extra.
Import Q9Q Qact QFc Qjz.
Open Scope N_scope.
Local Definition move_site(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "move_ether")|_=>false end.
Local Definition dispatch_callees:=Eval vm_compute in call_closure 5000[](QdX.callees Yk5).
Local Definition dispatch_name f:=existsb(fun k=>bool_decide(k=f))dispatch_callees.
Local Example no_move_away_from_transfer_branch:forallb(YaG move_site dispatch_name)(functions guestAst)=true/\ excludes_site move_site dispatch_name Yk5=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example prologue_shape:prologue=Seq panLang.Skip(Dec(strlit "msg")One(Ybb(strlit "ev")112)(Seq Yvw Yk5)).
Proof. reflexivity. Qed.
Local Definition transfer_guard:exp 64:=Cmp asm.NotEqual(panLang.Load One(QU.increment(strlit "msg")(n2w 136)))(Const(n2w 0)).
Local Definition guarded_transfer:=match Yvw with If _ p _=>p|_=>panLang.Skip end.
Local Example prologue_prefix_shape:Yvw=If transfer_guard guarded_transfer panLang.Skip.
Proof. reflexivity. Qed.
Local Opaque evaluate Yi.
Local Lemma zero_test_entry {F}(s:state 64 F)body ls rt:code s=Yi ->QJ.entry_call(set_var(strlit "v")YKk s)(strlit "u256_is_zero")[Var Local(strlit "v")]body ls rt ->body=Yh guestFn_u256_is_zero/\FLOOKUP ls(strlit "a")=Some YKk.
Proof.
intros C(vs&Args&Lookup&_).
assert(A:extra.OPT_MMAP(eval(set_var(strlit "v")YKk s))[Var Local(strlit "v")]=Some[YKk]).
{ cbn[extra.OPT_MMAP eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "v"=strlit "v"));[reflexivity|contradiction]. }
rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "u256_is_zero")=Some([(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_is_zero,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn[code set_var set_locals]in Lookup;rewrite C,Fn in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- _;split;reflexivity|discriminate Lookup].
Qed.
Local Lemma Yhqv {F}(s caller:state 64 F)site:code s=Yi ->eval s Yd84=Some YKk ->reached guarded_transfer s site caller ->move_site site=true ->False.
Proof.
intros C V Path Move.
destruct no_move_away_from_transfer_branch as(Closed&_).
destruct(Ya4 _ _ _ _ Path)as[(<- & <-)|(body&mid&Step&Rest)];[discriminate Move|].
change(guarded_transfer)with(Dec(strlit "v")(Comb[One;One;One;One])Yd84(match guarded_transfer with Dec _ _ _ q=>q|_=>Skip end))in Step.
inversion Step;subst.
match goal with Eq:eval s Yd84=Some _|-_=>rewrite V in Eq;injection Eq as<- end.
destruct(Ya4 _ _ _ _ Rest)as[(<- & <-)|(p&u&Edge&Within)];[discriminate Move|].
cbv beta iota delta[guarded_transfer Yvw prologue guestFn_frame_prologue Yh body]in Edge.
inversion Edge;subst.
- match goal with En:QJ.entry_call _ _ _ _ _ _|-_=>destruct(zero_test_entry s _ _ _ C En)as(-> &_)end.
pose proof(YaS move_site dispatch_name Closed(Yh guestFn_u256_is_zero) (set_locals ls(dec_clock(set_var(strlit "v")YKk s)))site caller C eq_refl Within)as Bad;congruence.
- match goal with En:QJ.entry_call _ _ _ _ _ _|-_=>destruct(zero_test_entry s _ _ _ C En)as(-> &Arg)end.
match goal with E:evaluate(Yh guestFn_u256_is_zero,?st)=_|-_=>rewrite(Yd85 st Arg)in E;injection E as<- <- end.
destruct(Ya4 _ _ _ _ Within)as[(<- & <-)|(p' &u' &Branch&Last)];[discriminate Move|].
inversion Branch;subst.
match goal with E:eval _ _=Some(ValWord ?w)|-_=>cbn[eval set_var set_locals locals]in E;rewrite FLOOKUP_UPDATE in E;destruct(decide(strlit "z"=strlit "z"))in E;[injection E as<-|contradiction]end.
lazymatch type of Last with reached _ ?st _ _=>change(reached panLang.Skip st site caller)in Last;pose proof(YaS move_site dispatch_name Closed panLang.Skip st site caller C eq_refl Last)as Bad;congruence end.
Qed.
Theorem Yhqw {F}(en caller:state 64 F)site args ev msg:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yj en ev 112=Word msg ->memaddrs en(msg+n2w 136)%w ->YiO en msg ->reached prologue en site caller ->YN site(strlit "move_ether")args ->False.
Proof.
intros Code Ev Domain Message DomainFlag Quiet Visit Call.
destruct Quiet as(flag&Field& [->|Value]).
{ exact(Yftg en caller site args ev msg Code Ev Domain Message DomainFlag Field Visit Call). }
assert(Move:move_site site=true).
{ destruct site;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];reflexivity. }
destruct no_move_away_from_transfer_branch as(Closed&Dispatch).
rewrite prologue_shape in Visit.
destruct(Ya4 _ _ _ _ Visit)as[(<- & <-)|(body&mid&Step&Rest)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Step)as[(-> & ->)|(-> &First)].
{ pose proof(YaS move_site dispatch_name Closed panLang.Skip en site caller Code eq_refl Rest)as No.
congruence. }
rewrite evaluate_eqn in First;injection First as<-.
destruct(Ya4 _ _ _ _ Rest)as[(<- & <-)|(body&entry&Step' &Rest')];[discriminate Move|].
pose proof(YYD en ev msg Ev Domain Message)as LoadValue.
inversion Step';subst.
match goal with Eq:eval en(Ybb _ _)=Some _|-_=>rewrite LoadValue in Eq;injection Eq as<- end.
set(s:=YD1 en msg)in*.
destruct(Ya4 _ _ _ _ Rest')as[(<- & <-)|(body&at_body&Edge&Within)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> &Before)].
- rewrite prologue_prefix_shape in Within.
destruct(Ya4 _ _ _ _ Within)as[(<- & <-)|(body&selected&Branch&After)];[discriminate Move|].
inversion Branch;subst.
assert(V:eval s Yd84=Some YKk).
{ unfold Yd84;cbn[eval];rewrite(Ybh s(strlit "msg")msg(n2w 56)eq_refl);exact Value. }
match type of After with reached(if ?test then _ else _)_ _ _=>destruct test in After end.
+exact(Yhqv s caller site Code V After Move).
+pose proof(YaS move_site dispatch_name Closed panLang.Skip s site caller Code eq_refl After)as No;congruence.
- pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Before)Code)as Dcode.
pose proof(YaS move_site dispatch_name Closed Yk5 at_body site caller Dcode Dispatch Within)as No.
congruence.
Qed.
End QJJ.
Module QcIP.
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
Import List.
Import ListNotations.
Import Qat Qao QaX QaI QJ Qab Qfp QN QcIJ QcIL QT Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
End QcIP.
Module QcIQ.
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
Import List.
Import ListNotations.
Import Qat Qao QaX QaI QJ Qab Qfp QN QcIJ QcIL QT Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
End QcIQ.
Module QcIR.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN Qar Qau.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import QaT Qao.
Import List.
Import ListNotations.
Import Qbs.
Import Qbkr QDO QdI.
Lemma Yhqx {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev a b:Ydg s bs pl rows n bo arr tx log builder msg fence first ev a b ->YJo s t msg ->forall base len addr,(YV a base len \/YV b base len) ->YA base len addr ->memory t addr=memory s addr.
Proof.
intros((hp&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&_&_&Rows&Group&_) & (floor&Access) &Links)(_&_&_&Keep).
destruct(YVR s hp floor ev msg old fresh warm a b _ Rows Group Access Links)as(-> &_).
destruct(Keep hp Ptr)as(stop&_&_&W).
specialize(W[a;b]Rows(fun r I=>proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))).
intros base len addr[Seg|Seg]Word.
- exact(W a(or_introl eq_refl)base len addr Seg Word).
- exact(W b(or_intror(or_introl eq_refl))base len addr Seg Word).
Qed.
End QcIR.
Module QcIS.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QbZG QT QcK QbMg QbO QfH QbMi QJ QN Q2A.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).
Local Example get_declaration:FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeV get=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import Qbs.
End QcIS.
Module QcIT.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QT QU Q9P QQ QbO Qac Qaq QJ QN QG Q2A.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).
Import Q94 QZ Qao Qbn QaG QdD QjS QcK.
Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.
Import Qab QS8 Q5F.
Local Lemma loaded_transfer_domains {F}(en caller:state 64 F)site args body ls rt ev msg:mapped en ->YE en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->reached prologue en site caller ->YN site(strlit "move_ether")args ->QJ.entry_call caller(strlit "move_ether")args body ls rt ->memaddrs en(msg+n2w 16)%w/\memaddrs en(msg+n2w 32)%w.
Proof.
intros M E Fr Cell At Here(vs&Args&_).
pose proof(YdaS en caller site args msg(proj1 M)At Here(YYD en ev msg E(Ycm en ev 112 M Fr ltac:(lia)eq_refl)Cell))as Msg.
rewrite(YdaN en caller site args(proj1 M)At Here)in Args.
change(extra.OPT_MMAP(eval caller)[panLang.Load One(increment(strlit "msg")(n2w 16));panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 16))))as[from|]eqn:A;[|discriminate].
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 32))))as[to|]eqn:B;[|discriminate].
rewrite(proj2 M),<-(proj2(path_mapped _ _ _ _ M At));split; [exact(YdoN caller _ _ from(Ybh _ _ _ _ Msg)A) |exact(YdoN caller _ _ to(Ybh _ _ _ _ Msg)B)].
Qed.
Import QbZQ.
Import QcIS QlV.
End QcIT.
Module QcIU.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QCN QsM Qce Qxn Qa8 Qbg QaV Qdh Qag QG Qaf QJ QQ QT Qay Qbx QaE QeB Qaw Qah QdD Qdm Qni QZ Qgf Qa9.
Open Scope N_scope.
Local Opaque evaluate.
Import QdE Qan.
Import Ql9.
Definition Yhqy {F}(en:state 64 F)msg:=exists bs pl rows n bo arr tx log builder fence first sender recipient,Ybw en bs pl rows n bo arr tx log builder msg fence first/\ w2n YG<=w2n bs/\Yj en msg 16=panSem.Word sender/\ Yj en msg 32=panSem.Word recipient/\ (YcL bs sender \/Yh9 en bs tx msg fence first sender) /\(YcL bs recipient \/Yh9 en bs tx msg fence first recipient) /\ Yal bs tx/\FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) /\ w2n bs+80<=w2n log/\w2n log+YP<=w2n tx/\ FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)).
Definition Yhqz {F}(en:state 64 F)msg:=exists bs pl rows n bo arr tx log builder fence first sender recipient,Ybw en bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\ Yj en msg 16=panSem.Word sender/\Yj en msg 32=panSem.Word recipient/\ (YcL bs sender \/Yh9 en bs tx msg fence first sender) /\(YcL bs recipient \/Yh9 en bs tx msg fence first recipient).
Theorem Yhr0 input ctxt s0 k en msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start prologue en ->Yhqz en msg ->Yhqy en msg.
Proof.
intros D start At(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&sender&recipient&Live&Journal&From&To&Sender&Recipient).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0087.QsM.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Good prologue_requires_initialization At)as(q&st&Q&Init&Path).
pose proof(Yc3 Yd7 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YJ _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Msg&Bound&B&T&_).
destruct(YBH input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yaj _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YGr input ctxt s0 k st D Init)as(buf&G&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(Yz5 start st M(Yab _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YD block))by(apply YlJ;lia).
exists block,pl,rows,n,bo,arr,tx,j,builder,fence,first,sender,recipient.
split;[exact Live|split;[exact Sponge|split;[exact From|split;[exact To|split;[exact Sender|split;[exact Recipient|]]]]]].
split;[split;lia|split;[rewrite(proj2(Yaj _ _ Keeps _ _ _ _ C Stable Path));exact Key|]].
split;[lia|split;[exact BeforeTx|split]].
- rewrite(proj2(Yaj _ _ JK _ _ _ _ C JStable Path));exact J.
- rewrite(proj2(Yaj _ _ CK _ _ _ _ C CapStable Path));exact Cap.
Qed.
End QcIU.
Module QcIV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaC QhH Qbf QZ QT QbMM QbMP Qb0c Qav Qd8 QajC QQ Qa9 QdX QfH Qac QdH QE4 Qaf Qaq QacZ QJ Qeq Qaj QaL QN Qar Qbkr Qbku Qbkt Qbks Qay Qbx QaT Qae QdS Qak QkR Qa0 QEJ.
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
Theorem Yhr1 {F}(en caller:state 64 F)site f args bs pl rows n bo arr tx log builder msg fence first:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb1 en bs tx ->Yb6 en tx ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) -> (forall spec,List.In spec tx_rows ->Ygq en tx spec) ->reached clear_storage en site caller ->YN site f args ->storage_clear_summarized_call f=true ->YJo en caller msg.
Proof.
intros R Map Ready Reads Floor Order Key Linked At Call Marker.
set(P:=fun s=>YJo en s msg).
assert(Same:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte Cov;exact(YPO en s t msg Cov(YgsC s t msg(f_equal fst Data)(f_equal snd Data)Dom Byte)). }
assert(Seed:P en)by exact(YgsF en en msg eq_refl).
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
pose proof Tables as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&_&_&_&Ts&_).
destruct(Y2X en z tx(proj1 Map)Entered Ts)as(tab&key&_&Field&T&K&V).
refine(YPO en z t msg(Same s z eq_refl eq_refl eq_refl Live)_).
refine(YgsE z t bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)storage_mark_row tab key(n2w 1)ret Tables _(or_introl(conj MemberMark Field)) (path_mapped _ _ _ _ Map Entered)T K V Run).
right;auto.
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
exact(YPO en z t msg(Same s z eq_refl eq_refl eq_refl Live) (YgsI z t bs pl rows n bo arr tx log builder msg fence first hp hp(YD bs)64 Tables Ptr Stop(N.le_refl _)Buffer(proj2 Order)Domain Byte Writes)).
Qed.
End QcIV.
Module QcIW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC QZ QT QU Qaa QQ QpU Qmk QoL QaL QN Qar Qau Qg0 Qbkr QaT Qae QbA Qa0.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import lemmas.
Local Opaque evaluate Yi.
Theorem Yhr2 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec dst ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In spec tx_rows ->Yj s tx(record_offset spec)=Word dst ->mapped s ->Ya s(strlit "t")dst ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->YJo s t msg.
Proof.
intros(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Member Slot M T Run.
destruct(Ybo s tx _ _ spec Tx Member)as(pre&target&post&Fresh& ((_&Dptr) &_)).
rewrite Slot in Dptr;injection Dptr as Addr;subst dst.
set(front:=old++pre);set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold front,tail;rewrite Fresh;repeat rewrite<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
assert(U:List.In target(front++target::tail))by apply in_elt.
pose proof(Ywu s t target hp ret(proj1(proj1 Gr target U))(proj1 M)T Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
refine(conj Domain(conj Byte(conj _ _))).
{ intros i Off;apply Keep;intros(c&k&Hit& [Lo Hi]).
assert(Owner:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;auto).
pose proof(proj2(proj1 Gr target U)_ _ c k Owner Hit)as Sep.
unfold YU in Sep;rewrite Yo in Lo,Hi by(pose proof(w2n_lt hp);lia);lia. }
intros h H;unfold Yn in H;rewrite Ptr in H;injection H as<-.
assert(Stop:Yn t hp)by(unfold Yn;rewrite(delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;auto)(proj1 M)Run);exact Ptr).
exists hp;split;[exact Stop|split;[apply N.le_refl|]].
intros ws Binding Live r InR b len a Seg Cell.
assert(Inside:forall q,List.In q warm ->List.In q(front++tail)).
{ intros q I;unfold tail;repeat rewrite in_app_iff;tauto. }
assert(Placed:forall q,List.In q warm ->List.In q(front++target::tail)).
{ intros q I;exact(proj2(middle_members front tail target q)(or_intror(Inside q I))). }
assert(Same:ws=warm)by(exact(YhR s hp hp msg _ _ _ Binding Warm Live(fun q I=>proj1(proj1 Gr q(Placed q I))))).
subst ws;pose proof(Placed r InR)as R.
assert(Ne:Yq target<>Yq r).
{ intro E;rewrite map_app in ND;cbn[map]in ND;apply(List.NoDup_remove_2(map Yq front)(map Yq tail)(Yq target)ND);rewrite<-map_app,E;apply in_map;exact(Inside r InR). }
apply Keep;intros(c&k&Hit& [Lo Hi]).
pose proof(proj2 Gr target r U R Ne b len c k Seg Hit)as Sep.
unfold YU in Sep;unfold YA in Cell;lia.
Qed.
End QcIW.
Module QcIX.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QZ QT QT4 QaE Qiq QQ QQJ Qac QbC QJ Qeq Qb0T QaL Qbkr QcIW Qbku Qbkt QaT QdS QkR Qa0.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.
Theorem Yhr3 {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R s ->Yb1 s bs tx ->Yb6 s tx -> (forall spec,List.In spec tx_rows ->Ygq s tx spec) ->FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->Yj s tx 32=Yj en tx 32 ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->reached clear_storage en journal_del s ->evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->YJo s t msg.
Proof.
intros R Map Layout Indexes Floor Links Ts Outer Before After Log Cap Visit Run.
destruct(YZf en s tx(proj1 Map)Visit Ts)as(tab&key&_&Field&Table&Operand).
destruct(YeaU clear_storage en s t bs pl rows n bo arr tx log builder msg fence first tab key ret Map Layout Before After Log Cap Table Operand Visit Run)as[Early|(z&last&value&Seen&Eval&Exit&Tables&T&K&Fields&Keep&hp&stop&Ptr&Stop&Align&Span&Bs&Tx&Domain&Byte&Writes)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(YgsC s t msg(f_equal fst Early)(f_equal snd Early)Domain Byte).
- assert(Frame:Yyc s z hp log).
{ intros a Low Away;exact(Writes a(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;unfold Ybz;right;right;right;left;right;split;reflexivity. }
destruct(YVw s z bs pl rows n bo arr tx log builder msg fence first hp stop log YP Layout Ptr Stop(proj1 Span)Own After Domain Byte(fun a Low Outside=>Frame a Low ltac:(lia)))as(Old&RowFrame).
assert(Slot:Yj z tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Field).
assert(Member:List.In storage_outer_row tx_rows)by(right;right;right;left;reflexivity).
refine(YPO s z t msg _(YPO z last t msg _(YgsF last t msg Exit))).
+exact(YgsI s z bs pl rows n bo arr tx log builder msg fence first hp stop log YP Layout Ptr Stop(proj1 Span)Own After Domain Byte(fun a Low Outside=>Frame a Low ltac:(lia))).
+exact(Yhr2 z last bs pl rows n bo arr tx log builder msg fence first storage_outer_row tab value Tables Member Slot(path_mapped _ _ _ _ Map Seen)T Eval).
Qed.
End QcIX.
Module QcIY.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbYE QbZI QZ QT QbMP QaE QQ Qa9 QE4 Qeq Qab Qaj QaL Qay QbMU Qbx QaT QdS QkR Qa0 QEJ QbZJ.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Import Qbkr Qbkt QcIV QcIX.
Theorem Yhr4 {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb1 en bs tx ->Yb6 en tx -> (forall spec,List.In spec tx_rows ->Ygq en tx spec) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->YJo en t msg.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Run.
set(P:=fun st=>R st/\Yb1 st bs tx/\Yb6 st tx/\ (forall spec,List.In spec tx_rows ->Ygq st tx spec)).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked);split.
- exact(Yzr u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YFt u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(Yh7 u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*intros spec Member;exact(YCm u v tx spec Data Dom Byte(Linked spec Member)). }
destruct(Yfsb en t ret(proj1 Map)Run)as[Early|(caller&z&last&value&At&Seen&Entry&Eval&Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(YgsC en t msg(f_equal fst Early)(f_equal snd Early)Domain Byte).
- destruct(YVj en caller(YJq)(strlit "jdel")Y8J bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))as(Tables&Indexes&Ordered&Linked&Whole&Scratch&Message).
destruct(Same caller z(f_equal(@Yx F)Entry)(f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry)(conj Tables(conj Indexes(conj Ordered Linked))))as(TablesZ&IndexesZ&OrderedZ&LinkedZ).
assert(Outer:Yj z tx 32=Yj en tx 32).
{ change(Yj(Yl z)tx 32=Yj en tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof Ready as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Ts&_).
pose proof(Ynz en z clear_storage journal_del(or_intror(or_introl eq_refl))(proj1 Map)Seen)as Binding.
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))by(rewrite Binding;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbN)))by(rewrite Binding;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
refine(YPO en caller t msg _(YPO caller z t msg(YgsF caller z msg Entry) (YPO z last t msg _(YgsF last t msg Exit)))).
+exact(Yhr1 en caller YJq(strlit "jdel")Y8J bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At ltac:(split;reflexivity)ltac:(vm_compute;reflexivity)).
+exact(Yhr3 en z last bs pl rows n bo arr tx log builder msg fence first value Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval).
Qed.
End QcIY.
Module QcIZ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbf QbZL QgW QbfH Qb3 QFw QT QbLc QU QaE QQ Qa9 Qac QE4 Qeq Qab Qaj QeP QbMW QbMV QaL QN Qay Qbx QaT QdS QkR Qa0 QEJ.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:FLOOKUP Yi(strlit "jset")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\ FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader.
Import Ql9 Qbkv Qbkr Qbkt QcIY.
Theorem Yhr5 {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret ca:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb1 en bs tx ->Yb6 en tx -> (forall spec,List.In spec tx_rows ->Ygq en tx spec) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->Ya en(strlit "addr")ca ->Yh9 en bs tx msg fence first ca ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->R t/\Yb1 t bs tx/\Yb6 t tx/\ (forall spec,List.In spec tx_rows ->Ygq t tx spec) /\ Ycc en t bs tx msg fence first/\ YJo en t msg.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st/\Yb1 st bs tx/\Yb6 st tx/\ (forall spec,List.In spec tx_rows ->Ygq st tx spec) /\ Ycc en st bs tx msg fence first/\ YJo en st msg).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked&Pass&Warm);split.
- exact(Yzr u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YFt u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(Yh7 u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*split.
{ intros spec Member;exact(YCm u v tx spec Data Dom Byte(Linked spec Member)). }
split.
{ intros X H;exact(proj1(proj2(Yuh u v bs tx msg fence first Data Dom Byte)X(Pass X H))). }
exact(YPO en u v msg Warm(YgsC u v msg(f_equal fst Data)(f_equal snd Data)Dom Byte)). }
assert(Writers:Yx5 commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yl u)u eq_refl eq_refl eq_refl Inv)as(Tables&Indexes&Ordered&Linked&Pass&Warm).
pose proof(Ynz en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbN)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct(YgsK en u v bs pl rows n bo arr tx log builder msg fence first value ca Map Tables Indexes Ordered Linked Before After J C Visit Addr(YoM en u _ _ _ _ _ _ Pass CK)Eval)as(New&NewIndexes&NewOrder&NewLinks&Own&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros X H;exact(Own X(Pass X H)). }
exact(YPO en u v msg Warm KeepMessage).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)))by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(Y6g u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros X H;exact(proj1(proj2(YgSL u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)X(Pass X H))). }
exact(YPO en u v msg Warm(Yhr4 u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)). }
exact(Y18 en t ret P Code Same Writers Run(conj Ready(conj Reads(conj Floor(conj Links(conj(fun _ H=>H)(YgsF en en msg eq_refl))))))).
Qed.
End QcIZ.
Module QcIa.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbf QbZL QbZM QZ QT QbMQ QU QaE QQ Qa9 Qac QE4 QJ Qeq Qab Qaj QeP QbMW QbMV QaL QN8 QN Qau Qay Qbx QaT Qae QdS QkR Qa0 QEJ QbZJ QZL.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:FLOOKUP Yi(strlit "jset")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\ FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader.
Import Qbkr Qbku QcIY.
Theorem Yhr6 {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb1 en bs tx ->Yb6 en tx -> (forall spec,List.In spec tx_rows ->Ygq en tx spec) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)) -> (forall before z hp row key,reached commit en jset before ->Ya before(strlit "key")key ->reached jset before(Yh guestFn_htab_set)z ->Yn z hp ->Yj z tx 16=Word(Yq row) ->Ybj z hp row ->Ya z(strlit "key")key ->Yav row=20 ->w2n tx+72<=w2n(Yq row) ->YOB z hp row key) ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->YJo en t msg.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st/\Yb1 st bs tx/\Yb6 st tx/\ (forall spec,List.In spec tx_rows ->Ygq st tx spec) /\ YJo en st msg).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked&Cov).
refine(conj(Yzr u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables) (conj(YFt u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)) (conj _(conj _(YPO en u v msg Cov(YgsC u v msg(f_equal fst Data)(f_equal snd Data)Dom Byte)))))).
- apply(Yh7 u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
- intros spec Member;exact(YCm u v tx spec Data Dom Byte(Linked spec Member)). }
assert(Writers:Yx5 commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yl u)u eq_refl eq_refl eq_refl Inv)as(Tables&Indexes&Ordered&Linked&Cov).
pose proof(Ynz en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbN)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct(YfsT en u v bs pl rows n bo arr tx log builder msg fence first value Map Tables Indexes Ordered Linked Before After J C Visit(fun z hp row key=>Supported u z hp row key Visit)Eval)as(New&NewIndexes&NewOrder&NewLinks&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(YPO en u v msg Cov _))))).
exact(YgsJ en u v bs pl rows n bo arr tx log builder msg fence first value Map Tables Indexes Ordered Linked Before After J C Visit(fun z hp row key=>Supported u z hp row key Visit)Eval).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)))by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(Y6g u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(YPO en u v msg Cov _))))).
exact(Yhr4 u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval). }
destruct(Y18 en t ret P Code Same Writers Run(conj Ready(conj Reads(conj Floor(conj Links(YgsC en en msg eq_refl eq_refl eq_refl eq_refl))))))as(_&_&_&_&Cov);exact Cov.
Qed.
End QcIa.
Module QcIb.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbZN QbZC QT QHn QD4 QU QaE QQ Qa9 QJ Qeq QaL Qdm Qay Qbx QdS QkR Qa0 QEJ QbMY QZL.
Open Scope N_scope.
Local Abbreviation move_body:= (Yh guestFn_move_ether).
Local Abbreviation copy_body:= (Yh guestFn_acct_copy).
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Import Parameters.
Import Qbkr QcIa.
Theorem Yhr7 {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret address:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb1 en bs tx ->Yb6 en tx -> (forall spec,List.In spec tx_rows ->Ygq en tx spec) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->Ya en(strlit "addr")address ->YoB tx address ->evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->YJo en t msg.
Proof.
intros R Map Layout Indexes Floor Links Order Buffer Before After Log Cap Addr Bounds Run.
refine(Yhr6 en t bs pl rows n bo arr tx log builder msg fence first ret Map Layout Indexes Floor Links Order Buffer Before After Log Cap _ Run).
intros from z hp row k At Key _ _ _ _ _ Width Lower.
pose proof(Yyw en from address(proj1 Map)Addr At)as Exact.
change(FLOOKUP(locals from)(strlit "key")=Some(ValWord address))in Exact.
assert(Eq:k=address)by(unfold Ya in Key;rewrite Exact in Key;now injection Key).
subst k;left;rewrite Width.
destruct Bounds as[Low|High].
- left;left;lia.
- right;exact High.
Qed.
End QcIb.
Module QcIc.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbZL QbZO Qbi6 QbfI QbfH QbZC QT QD4 QU QaE QQ Qa9 Qac QJ Qab QbMW QbMV Qdm Qay Qbx QaT QEJ QbMY.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).
Import Qbkr Ql9 QcIZ QcIb Qb3.
Local Abbreviation move_body:= (Yh guestFn_move_ether).
Local Abbreviation copy_body:= (Yh guestFn_acct_copy).
Import Parameters.
Theorem Yhr8 {F}(en z t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sender recipient ret:let R:=fun s=>Ybw s bs pl rows n bo arr tx log builder msg fence first in mapped en ->R z ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient -> (YoB tx sender \/Yh9 z bs tx msg fence first sender) -> (YoB tx recipient \/Yh9 z bs tx msg fence first recipient) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t/\Ycc z t bs tx msg fence first/\YJo z t msg.
Proof.
intros R Map Live Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run.
pose proof(path_mapped _ _ _ _ Map Entered)as Ms.
destruct Live as(Layout&Indexes&Floor&Links).
pose proof(Ynz en z move_body commit(or_intror(or_intror eq_refl))(proj1 Map)Entered)as Bind.
assert(B:FLOOKUP(globals z)sk_key=Some(ValWord(YD bs)))by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbN)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(Case:exists key,Ya z(strlit "addr")key/\ (YoB tx key \/Yh9 z bs tx msg fence first key)).
{ destruct(YL7 en z sender recipient(proj1 Map)Sender Recipient Entered)as[From|To].
- exists sender;auto.
- exists recipient;auto. }
destruct Case as(key&Addr& [Sep|Own]).
- destruct(YgS1 z t bs pl rows n bo arr tx log builder msg fence first ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)as(New&NewIndexes&NewFloor&NewLinks&High&Message).
pose proof(YgSO z t bs pl rows n bo arr tx log builder msg fence first ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)as Step.
exact(conj(conj New(conj NewIndexes(conj NewFloor NewLinks))) (conj(fun X V=>proj1(proj2 Step X V))(Yhr7 z t bs pl rows n bo arr tx log builder msg fence first ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run))).
- destruct(Yhr5 z t bs pl rows n bo arr tx log builder msg fence first ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Own Run)as(New&NewIndexes&NewFloor&NewLinks&Keep&Warm).
exact(conj(conj New(conj NewIndexes(conj NewFloor NewLinks)))(conj Keep Warm)).
Qed.
End QcIc.
Module QcId.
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
Import Qez QaD QcQ Qat QZ QT QU Qan Qaa Qah QSv Q0Z QTf QgN QSt QQ QbO Qt5 Qod QQb Qb9l Qac Qai QjH QJ QgS Qab QpU QY Qvm QaL QnA QQX QN QG Qbkr Qbkt Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma Yhr9 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YJo s t msg.
Proof.
intros(top&old&fresh&warm&Ptr&_&_&BT&TF&FM&MF&FH&_&_&Bl&Tx&Warm&Gr&_)H P Le D B Keep.
unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
refine(conj D(conj B(conj _ _))).
- intros off[->| ->];unfold Yj;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros h Ph;unfold Yn in Ph;rewrite H in Ph;injection Ph as<-.
exists stop;split;[exact P|split;[exact Le|]].
intros ws Binding Live r I base len addr Seg[Low End].
assert(Same:ws=warm)by(exact(YhR s hp hp msg _ _ _ Binding Warm Live(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J)))))).
subst ws;destruct(proj1 Gr r(in_or_app _ _ _(or_intror I)))as(Ready&Apart).
pose proof(YkT bs pl rows n bo arr tx log builder fence first)as Prefix.
pose proof(Yeqk s hp r bs base len Ready Seg(Apart _ _ base len Prefix Seg)).
pose proof(YRL s hp r base len Ready Seg).
apply Keep;lia.
Qed.
Lemma YhrA {F}(origin s t:state 64 F)(bs tx msg:word 64):Yl t=Yl s ->YJo origin s msg ->YJo origin t msg.
Proof. intros E I;exact(YPO _ _ _ _ I(YgsF _ _ _ E)). Qed.
Lemma YhrB {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr phase:let RM:=fun x=>Yam x bs pl rows n bo arr tx log builder msg fence first in RM s ->account_key_phase phase s tx addr ->mapped s ->Ya s(strlit "addr")addr ->evaluate(Yd5 8 "addr",s)=(None,t) ->YJo origin s msg -> (RM t/\YJo origin t msg) /\(phase=true ->account_key_phase false t tx addr).
Proof.
intros RM R0 Ready M K Run Init.
assert(Post:RM t/\Y1x t tx/\(phase=true ->account_key_phase false t tx addr)).
{ destruct Ready as[(A&Hi&Fit)|Heap].
- destruct(YdZd s t bs pl rows n bo arr tx log builder msg fence first addr R0 A Hi Fit M K Run)as(Rt&At).
exact(conj Rt(conj At(fun _=>or_introl(conj At(conj Hi Fit))))).
- destruct(YdaG phase s t bs pl rows n bo arr tx log builder msg fence first addr R0 Heap M K Run)as(Rt&At).
split;[exact Rt|destruct phase].
+split;[|intro E;right;exact At]. destruct At as(h&r&H&S&Tr&W&_);exists h,r;auto.
+split;[exact At|discriminate]. }
destruct Post as(R&PostIndex&Repeat).
refine(conj(conj R _)Repeat).
exact(YPO _ _ _ _ Init(YgsG s t bs pl rows n bo arr tx log builder msg fence first addr R0 M K Run)).
Qed.
Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qat.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>Yam x bs pl rows n bo arr tx log builder msg fence first).
Variable origin:state 64 F.
Local Abbreviation Pin:=(fun x:state 64 F=>YJo origin x msg).
Variables(root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->RM en ->evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->Pin en ->RM t/\Pin t.
Lemma YhrC(s t:state 64 F)key ret:reached root start block_lookup_tail s ->RM s ->Yfm s bs key ->Ya s(strlit "addr")key ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Pin s ->Pin t.
Proof.
intros Visit Tables Phase Addr Run Init.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(Yqj _ _ s t key ret Visit(proj1 Ms)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&Key&Write&Next&_&AtWitness&Read&Exit)].
- exact(YhrA origin s t bs tx msg Frame Init).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Ms).
pose proof(Ycr s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
assert(Tz:RM marked).
{ destruct(YiP s mark bs key Entry Phase)as[(Linked&Lo&Hi)|Heap].
- exact(proj1(Y9U mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Linked Lo Hi Mm Key Write)).
- exact(YdaB mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Heap Mm Key Write). }
pose proof(YhrA origin s mark bs tx msg Entry Init)as Pm.
pose proof(YPO _ _ _ _ Pm(YgsH mark marked bs pl rows n bo arr tx log builder msg fence first value Tm Mm Write))as Pz.
destruct(Witness before done_ ret AtWitness(Ycr marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)Read(YhrA origin marked before bs tx msg Next Pz))as(_&End).
exact(YhrA origin done_ t bs tx msg Exit End).
Qed.
Lemma YhrD(s t:state 64 F)key ret:reached root start(Yh guestFn_get_account_optional)s ->RM s ->account_key_phase true s tx key ->Yfm s bs key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->Pin s ->Pin t.
Proof.
intros Visit Tables Phase Block Addr Run Init.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=YnA(Yh guestFn_get_account_optional)).
destruct(YaE(Yd5 8 "addr")tail s t ret eq_refl Run)as(u&Mark&Tail).
destruct(YhrB origin s u bs pl rows n bo arr tx log builder msg fence first key true Tables Phase Ms Addr Mark Init)as(A&PhaseU).
pose proof(proj1 A)as Ru.
pose proof(Y1C s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YED s u key Addr Mark)as Au.
destruct(YyX _ _ u t key ret AtTail(proj1 Mu)Au Tail)as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(YhrA origin u t bs tx msg Same(proj2 A)).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Mu).
pose proof(Ycr u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
destruct(YhrB origin mark marked bs pl rows n bo arr tx log builder msg fence first key false Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM(YhrA origin u mark bs tx msg Entry(proj2 A)))as(C&_).
pose proof(Y1C mark marked bs pl rows n bo arr tx log builder msg fence first key Rm(YiP u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
pose proof(YhrC marked last key value AtBlock(proj1 C)BlockZ(YED mark marked key AddrM MarkM)Read(proj2 C))as D.
exact(YhrA origin last t bs tx msg Exit D).
Qed.
End Account.
Theorem YhrE origin input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account_optional)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,account_key_phase true s tx key ->Yfm s bs key ->Ya s(strlit "addr")key ->Yam s bs pl rows n bo arr tx log builder msg fence first ->YJo origin s msg ->YJo origin t msg.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Init.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(YhrD bs pl rows n bo arr tx log builder msg fence first origin(Yh guestFn_get_account_optional)s Ms _ s t key ret(reached_root _ _)RM Kp Kb Ka Run Init).
- intros x y rv AtW Rm Read I.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yx6 input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
pose proof(YW9 input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv D Where U P ltac:(lia)Rm Sponge Nib Before Read)as Ry.
split;[exact Ry|].
exact(YPO _ _ _ _ I(Yhr9 x y bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn(proj1 Span)Dom Be Keep)).
Qed.
End QcId.
Module QcIe.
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
Import QjC QbZG Qbr5 QbZK QT QU Qan Qni Qgy QbO Qod Qb9l Qai QJ QY Qbi QaL QN Qdm QG Qbkr Qbkt QcId.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation account:=(Yh guestFn_get_account).
Theorem YhrF input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start account s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->Ya s(strlit "addr")key ->YcL bs key ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->YJo s t msg.
Proof.
intros D start At U P Run Time Floor Addr Range(R&Ix&_&Links).
assert(Mode:Yec s bs tx key).
{ destruct Range as[Low|Hi];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first key R Ix Low)|now left]. }
destruct(Ygl s bs tx key Ix Mode)as(Tx&Bl).
set(Tables:=fun u:S=>Yam u bs pl rows n bo arr tx log builder msg fence first).
set(Q:=fun u:S=>Tables u/\YJo s u msg).
refine(proj2(YNH input ctxt initial k account s s t ret Q D At(reached_root _ _)(conj R(YgsF s s msg eq_refl))_ _ _ _ Run)).
- intros u w Frame(L&Read).
exact(conj(proj1(Yh43 bs pl rows n bo arr tx log builder msg fence first u w L Frame)) (YhrA s u w bs tx msg Frame Read)).
- intros u((hp&_&_&_&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_) &_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next(Live&Read)F.
pose proof(YJl u w bs pl rows n bo arr tx log builder msg fence first hp next Live F)as Post.
destruct F as[Before After _ Span _ _ Dom Byte Keep].
split;[exact Post|].
exact(YPO _ _ _ _ Read(Yhr9 u w bs pl rows n bo arr tx log builder msg fence first hp next Live Before After(proj1 Span)Dom Byte(fun a _=>Keep a))).
- intros en last rv Here Fr Ad(L&Read)Opt.
pose proof(Ya7 _ _ _ _ _ _ _ _ Here Run Opt)as Tl.
pose proof(QY.reached_trans _ _ _ _ _ _ At Here)as Visit.
pose proof(account_key_phase_frame true s en tx key Fr Tx)as Te.
pose proof(YiP s en bs key Fr Bl)as Be.
split.
+exact(proj1(YgSJ input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Opt ltac:(lia)Floor key Te Be(Ad key Addr)L _ L)).
+exact(YhrE s input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Opt ltac:(lia)Floor key Te Be(Ad key Addr)L Read).
Qed.
End QcIe.
Module QcIf.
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
Import QbYY QbcG QT QU Qan Qah QSt QQ QbO Qac Qai QJ QnN QY QaL QQX QN Qau QG QaT Qbr5 Qab.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qbkr Qbkt QcId.
Theorem YhrG origin input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account_optional)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Yfr s tx 8 20 key ->Yfr s bs 72 20 key ->Ya s(strlit "addr")key ->Yam s bs pl rows n bo arr tx log builder msg fence first ->YJo origin s msg ->YJo origin t msg.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Init.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(proj2(YgYB bs pl rows n bo arr tx log builder msg fence first(Yh guestFn_get_account_optional)s Ms(fun x=>YJo origin x msg)_ _ _ _ s t key ret(reached_root _ _)RM Kp Kb Ka Run Init)).
- intros x y R E I;exact(YhrA origin x y bs tx msg E I).
- intros x y addr R T Mx Kx A Mark I.
exact(YPO _ _ _ _ I(YgsG x y bs pl rows n bo arr tx log builder msg fence first addr R Mx A Mark)).
- intros x y addr v R T Mx Kx A Mark I.
exact(YPO _ _ _ _ I(YgsH x y bs pl rows n bo arr tx log builder msg fence first v R Mx Mark)).
- intros x y rv AtW Rm Read I.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yx6 input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
pose proof(YW9 input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv D Where U P ltac:(lia)Rm Sponge Nib Before Read)as Ry.
split;[exact Ry|].
exact(YPO _ _ _ _ I(Yhr9 x y bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn(proj1 Span)Dom Be Keep)).
Qed.
End QcIf.
Module QcIg.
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
Import QjC QbZG Qbr5 QT QU Qan QbO Qai QJ QY Qbi QaL QN Qdm QG Qbkr Qbkt QcId.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation account:=(Yh guestFn_get_account).
Import QcIf Qbi4 QnN.
Theorem YhrH input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start account s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->Ya s(strlit "addr")key ->Yfr s tx 8 20 key ->Yfr s bs 72 20 key ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->YJo s t msg.
Proof.
intros D start At U P Run Time Floor Addr Tx Bl(R&Ix&_&Links).
set(Tables:=fun u:S=>Yam u bs pl rows n bo arr tx log builder msg fence first).
set(Q:=fun u:S=>Tables u/\YJo s u msg).
refine(proj2(YNH input ctxt initial k account s s t ret Q D At(reached_root _ _)(conj R(YgsF s s msg eq_refl))_ _ _ _ Run)).
- intros u w Frame(L&Read).
exact(conj(proj1(Yh43 bs pl rows n bo arr tx log builder msg fence first u w L Frame)) (YhrA s u w bs tx msg Frame Read)).
- intros u((hp&_&_&_&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_) &_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next(Live&Read)F.
pose proof(YJl u w bs pl rows n bo arr tx log builder msg fence first hp next Live F)as Post.
destruct F as[Before After _ Span _ _ Dom Byte Keep].
split;[exact Post|].
exact(YPO _ _ _ _ Read(Yhr9 u w bs pl rows n bo arr tx log builder msg fence first hp next Live Before After(proj1 Span)Dom Byte(fun a _=>Keep a))).
- intros en last rv Here Fr Ad(L&Read)Opt.
pose proof(Ya7 _ _ _ _ _ _ _ _ Here Run Opt)as Tl.
pose proof(QY.reached_trans _ _ _ _ _ _ At Here)as Visit.
pose proof(YoG s en tx 8 20 key Fr Tx)as Te.
pose proof(YoG s en bs 72 20 key Fr Bl)as Be.
split.
+exact(proj1(YgnJ input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Opt ltac:(lia)Floor key Te Be(Ad key Addr)L _ L)).
+exact(YhrG s input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Opt ltac:(lia)Floor key Te Be(Ad key Addr)L Read).
Qed.
End QcIg.
Module QcIh.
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
Import QjC QgW QbfK QbYA QE2 Qbi4 QT QU Qan Qvg QbO Qai QJ Qaj QY QN Qdm QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Ql9.
Theorem YhrI input ctxt initial k(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let getter:=Yh guestFn_get_account in let Tables:=fun u:S=>Ybw u bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call boot getter s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->Tables s ->Ya s(strlit "addr")ca ->Yh9 s bs tx msg fence first ca ->w2n YG<=w2n bs ->evaluate(getter,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Tables t/\YsK s t bs tx msg fence first/\YgP2 s t tx msg.
Proof.
intros D boot getter Tables Site U P I Addr Key Floor Call Time.
set(R:=fun u:S=>Tables u/\YsK s u bs tx msg fence first/\YgP2 s u tx msg).
refine(YNH input ctxt initial k getter s s t ret R D Site(reached_root _ _)(conj I(conj(Ywt s s bs tx msg fence first eq_refl)(YgP4 s s tx msg eq_refl)))_ _ _ _ Call).
- intros u w Frame(L&Own&Msg).
split;[exact(Yeg u w bs pl rows n bo arr tx log builder msg fence first(f_equal Yx Frame)(f_equal memaddrs Frame)(f_equal be Frame)L)|].
exact(conj(YqW s u w bs tx msg fence first Own(Ywt u w bs tx msg fence first Frame)) (YgP3 s u w tx msg Msg(YgP4 u w tx msg Frame))).
- intros u(((hp&_&_&_&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_) &_) &_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next((Live&Indexes&Ord&Links) &Own&Msg)F.
pose proof(Ysn u w bs pl rows n bo arr tx log builder msg fence first hp next Live Indexes Ord Links F)as Post.
split;[exact Post|split;[exact(YqW s u w bs tx msg fence first Own(Yxq u w bs tx msg fence first hp next F))|]].
destruct F as[Before _ _ _ _ _ Dom Byte Keep].
exact(YgP3 s u w tx msg Msg(YgP6 u w bs pl rows n bo arr tx log builder msg fence first hp Live(proj1 Post)Before Dom Byte(fun a _=>Keep a))).
- intros en last rv At Fr Ad(L&Own&Msg)Opt.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Call Opt)as Tl.
pose proof(QY.reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(Ygs6 en bs tx msg fence first ca(YoM s en _ _ _ _ _ _(fun X V=>proj1(Own X V))Key) (proj1(proj2 L)))as(Tx&Bl).
destruct(Ygfy input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first ca D Visit U P ltac:(lia)L Floor(Ad ca Addr)Tx Bl Opt)as(New&Words).
split;[exact New|split].
+exact(YqW s en last bs tx msg fence first Own(YgnJ input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Opt ltac:(lia)Floor ca Tx Bl(Ad ca Addr)(proj1 L))).
+exact(YgP3 s en last tx msg Msg(proj2(YgnI input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Opt ltac:(lia)Floor ca Tx Bl(Ad ca Addr)(proj1 L)))).
Qed.
End QcIh.
Module QcIi.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QbZG Qbi5 Qbfi QE2 Qb3 QT QD4 QU QcK Qan Qah Qvg Qni QaE QQ QbO Qa9 QfH QbMi Qac Qai QdH Qaf QJ QY QN Qdm QG Qay Qbx Qak Q2A.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).
Local Example get_declaration:FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeV get=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import Qbs Qae Qbkr Qbkt Ql9 QcIc QcIe QcIg QcIh.
Theorem YhrJ input ctxt initial k en fin value lower bs pl rows n bo arr tx log builder msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let R:=fun s=>Ybw s bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start move en ->R en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient -> (YcL bs sender \/Yh9 en bs tx msg fence first sender) -> (YcL bs recipient \/Yh9 en bs tx msg fence first recipient) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->R fin/\Ycc en fin bs tx msg fence first/\YJo en fin msg.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>R x/\ Ycc en x bs tx msg fence first/\YJo en x msg).
assert(Range:forall addr,YcL bs addr ->YoB tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
apply(YftP en fin P value M(conj Live(conj(fun X V=>V) (YgsF en en msg eq_refl))));[| | | | |exact Whole].
- intros x y Same Domain Byte(Tables&Pass&Word).
refine(conj(Yeg x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables)(conj _ _)).
+intros X V;exact(proj1(YgPE x y bs tx msg fence first Same Domain Byte X(Pass X V))).
+exact(YPO en x y msg Word(YgsC x y msg(f_equal fst Same) (f_equal snd Same)Domain Byte)).
- intros x((Tables&_) &_);destruct Tables as(hp&old&fresh&warm&Ptr&Al&Max&_);exists hp;auto.
- intros x y hp top Mx My((Tables&Idx&Floor&Links) &Pass&Word)Frame Upper _ _.
refine(conj(Ysn x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame)(conj _ _)).
+intros X V;exact(proj1(Yxq x y bs tx msg fence first hp top Frame X(Pass X V))).
+refine(YPO en x y msg Word(YgsD x y msg hp top Frame _)).
destruct Tables as(h&_&_&_&Ptr&_&_&_&_&_&End&Limit&_).
unfold Yn in Ptr;rewrite(table_heap_before _ _ _ _ Frame)in Ptr;injection Ptr as<-;lia.
- intros site args Here x body ls rt r y At(Tables&Pass&Word)Enter Run Flow.
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YcN x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs&_&Lookup&_);pose proof(Yak x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in*.
pose proof(YbI _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(Yeg x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:Ycc en z bs tx msg fence first).
{ intros X V;exact(Ya3 x z _ _ _ _ _ eq_refl X(Pass X V)). }
assert(Case:exists key,Ya z(strlit "addr")key/\ (YcL bs key \/Yh9 z bs tx msg fence first key)).
{ destruct(YPS en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(YoM en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(YoM en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key&Addr&Safe).
assert(Out:R y/\Ycc z y bs tx msg fence first/\YJo z y msg).
{ destruct Safe as[K|K].
- destruct(YXe input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v D Visit Releases Saved Tz Addr K Sponge Run Time)as(Post&Own&_).
exact(conj Post(conj Own(YhrF input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key D Visit Releases Saved Run Time Sponge Addr K Tz))).
- destruct(YhrI input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v D Visit Releases Saved Tz Addr K Sponge Run Time)as(Post&Own&_).
destruct(Ygs6 z bs tx msg fence first key K(proj1(proj2 Tz)))as(Tx&Bl).
exact(conj Post(conj(fun X V=>proj1(Own X V))(YhrH input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key D Visit Releases Saved Run Time Sponge Addr Tx Bl Tz))). }
destruct Out as(Post&Own&Warm).
exact(conj Post(conj(fun X V=>Own X(Oz X V))(YPO en x y msg Word(YPO x z y msg(YgsF x z msg eq_refl)Warm)))).
- intros u last rv Seen(Ready&Pass&Word)Run.
assert(Lift:forall key,YcL bs key \/Yh9 en bs tx msg fence first key ->YoB tx key \/Yh9 u bs tx msg fence first key).
{ intros key[K|K];[left;exact(Range key K)|right;exact(YoM en u _ _ _ _ _ _ Pass K)]. }
destruct(Yhr8 en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready Sender Recipient(Lift _ SenderRange) (Lift _ RecipientRange)Order Buffer Before After Log Cap Seen Run)as(New&Own&Upper).
exact(conj New(conj(fun X V=>Own X(Pass X V))(YPO en u last msg Word Upper))).
Qed.
End QcIi.
Module QcIj.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QT QU Qah Q9P Qni QaE QQ QbO Qac Qai Qaq QJ QY QN Qdm QG Qay Qbx Q2A.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).
Import Q94 QZ Qao Qbn QaG QdD Qzj QjS QcK.
Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.
Import Qab QS8 Q5F Qbj.
Local Lemma loaded_transfer_domains {F}(en caller:state 64 F)site args body ls rt ev msg:mapped en ->YE en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->reached prologue en site caller ->YN site(strlit "move_ether")args ->QJ.entry_call caller(strlit "move_ether")args body ls rt ->memaddrs en(msg+n2w 16)%w/\memaddrs en(msg+n2w 32)%w.
Proof.
intros M E Fr Cell At Here(vs&Args&_).
pose proof(YdaS en caller site args msg(proj1 M)At Here(YYD en ev msg E(Ycm en ev 112 M Fr ltac:(lia)eq_refl)Cell))as Msg.
rewrite(YdaN en caller site args(proj1 M)At Here)in Args.
change(extra.OPT_MMAP(eval caller)[panLang.Load One(increment(strlit "msg")(n2w 16));panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 16))))as[from|]eqn:A;[|discriminate].
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 32))))as[to|]eqn:B;[|discriminate].
rewrite(proj2 M),<-(proj2(path_mapped _ _ _ _ M At));split; [exact(YdoN caller _ _ from(Ybh _ _ _ _ Msg)A) |exact(YdoN caller _ _ to(Ybh _ _ _ _ Msg)B)].
Qed.
Import QbZQ QaC.
Import Qbkr QcIS QlV.
Import Ql9 QcIi QcIU QcIN Qb3 QDT QaL Qbi QaQ Qae.
Lemma YhrK {F}(x y:state 64 F)bs tx msg fence first owns fence' first' other:YJo x y msg ->Ycc x y bs tx msg fence first ->YZ x bs tx msg fence first owns ->YZ x bs tx msg fence' first' other ->YZ y bs tx msg fence' first' other.
Proof.
intros(_&_&_&Cov)Rel(hp&_&_&_&Ptr&_&_&_&T&Fm&M&B&_)X.
pose proof X as(h&_&_&_&H&_&_&_&T' &Fm' &M' &B' &_).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
destruct(Cov hp Ptr)as(stop&Stop&Span&_).
pose proof(Yhqu x bs tx msg fence' first' other fence first hp X Ptr T Fm M B)as Y.
exact(Yhqu y bs tx msg fence first other fence' first' stop(Rel other Y)Stop T' Fm' M' ltac:(lia)).
Qed.
Theorem YhrL input ctxt s0 k lower en ev msg site args x ls rt rv y bs pl rows n bo arr tx log builder fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start prologue en ->YE en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->Yhqz en msg ->YN site(strlit "move_ether")args ->reached prologue en site x ->QJ.entry_call x(strlit "move_ether")args move ls rt ->evaluate(move,set_locals ls(dec_clock x))=(Some(panSem.Return rv),y) ->lower<=clock y ->Yam x bs pl rows n bo arr tx log builder msg fence first ->Yam y bs pl rows n bo arr tx log builder msg fence first/\ YJo x y msg.
Proof.
intros D start U P Pro Ev Fr Msg Index Here Visit Enter Run T Original.
destruct(Yhr0 input ctxt s0 k en msg D Pro Index)as(block&pl' &rows' &n' &bo' &arr' &transaction&journal&builder' &fence' &first' &sender&recipient&Live&Sponge&From&To&SR&RR&Order&Buffer&Before&After&Journal&Cap).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(loaded_transfer_domains en x site args move ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(Y33 en x site args move ls rt ev msg sender recipient Me Visit Here Ev(Ycm en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(_&Same&Sender&Recipient).
set(m:=set_locals ls(dec_clock x))in*.
pose proof(YbI _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(reached_trans _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs x=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yeg en m block pl' rows' n' bo' arr' transaction journal builder' msg fence' first' Same Dom(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(J:FLOOKUP(globals m)(strlit "journal")=Some(ValWord journal))by(now rewrite G).
assert(Buf:FLOOKUP(globals m)sk_key=Some(ValWord(YD block)))by(now rewrite G).
assert(Cap':FLOOKUP(globals m)(strlit "journal_cap")=Some(ValWord(n2w YbN)))by(now rewrite G).
assert(Lift:forall key,YcL block key \/Yh9 en block transaction msg fence' first' key ->YcL block key \/Yh9 m block transaction msg fence' first' key).
{ intros key[K|K];[now left|right;refine(YoM en m _ _ _ _ _ _ _ K)].
intros X H;exact(YSW en m _ _ _ _ _ X H Same Dom(reached_byte_order _ _ _ _ Visit)). }
destruct(YhrJ input ctxt s0 k m y rv lower block pl' rows' n' bo' arr' transaction journal builder' msg fence' first' sender recipient D At Initial U P Run T Sponge Sender Recipient(Lift _ SR)(Lift _ RR)Order Buf Before After J Cap')as(_&Pass&Warm).
pose proof(proj1 Initial)as(_&_&_&_&_&_&_&_&_&_&_&_&B&Tx&_).
pose proof Original as(hp&_&_&_&H&A&L&_&_&_&_&_&B0&Tx0&_).
change(globals m)with(globals x)in B,Tx;rewrite B0 in B;rewrite Tx0 in Tx;injection B as<-;injection Tx as<-.
split.
- refine(YhrK m y bs tx msg fence' first' (YS bs pl' rows' n' bo' arr' tx journal builder' fence' first')fence first(YS bs pl rows n bo arr tx log builder fence first)Warm Pass(proj1 Initial)_).
exact(YXc x m _ _ _ _ _ _ _ _ _ _ _ _ hp hp Original H H A(conj(N.le_refl _)L)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)).
- exact(YPO x m y msg(YgsC x m msg eq_refl eq_refl eq_refl eq_refl)Warm).
Qed.
End QcIj.
Module QcIk.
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
Import List.
Import ListNotations.
Import Qat Qao QaX QaI QJ Qab Qfp QN QcIJ QcIL QT Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
End QcIk.
Module QcIl.
Import Base Classical.
Import words alignment.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QG QT QN QJ Qaf Qac QQ Qah Qaw QbK QfQ QxX Q4e Qx5 Qai QBb Qfp QZ QCX QU QaI QbJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qao.
Definition opened_child_layout {F}(t:state 64 F)child:=YH child/\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\ exists rec,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child.
Import QacW QZ QaG.
Theorem YhrM input ctxt s0 k x ls rt t child lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start root_open x ->QJ.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]YfJ ls rt ->evaluate(YfJ,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->forall m,Ya x(strlit "msg")m ->Yj t child 112=panSem.Word m/\w2n m+176<=scratchStart/\ YE t child/\exists rec,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\w2n rec+104<=w2n child.
Proof.
intros D start U P Site Enter Run Time.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(Yab _ _ _ D).
set(en:=set_locals ls(dec_clock x))in*.
assert(Visit:reached QG.entry_call start YfJ en).
{ eapply reached_child;[exact Site|unfold root_open;apply bound_run with(rt:=rt);exact Enter]. }
assert(Me:=path_mapped _ _ _ _ M Visit).
pose proof(YWU en t _ Run)as Strict.
pose proof(Y5L start en(lower+1)M B U P Visit ltac:(lia))as Arena.
assert(Binds:Ya en(strlit "kind")(n2w 0) /\exists msg,Ya x(strlit "msg")msg/\Ya en(strlit "msg")msg).
{ destruct Enter as(vs&Args&Lookup&Tick).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[v|]eqn:V in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Lookup;rewrite(YJ _ _ C _ _ Site),Ybpx in Lookup.
destruct(_&&_)%bool eqn:Sh in Lookup;[injection Lookup as L _|discriminate Lookup].
apply andb_true_iff in Sh as(_&S);apply bool_decide_spec in S;inversion S as[|a a' b b' Shape Rest];subst.
destruct(YfC v(eq_sym Shape))as[msg ->].
unfold en,Ya;cbn[set_locals locals];split;[vm_compute;reflexivity|exists msg;split;[exact V|vm_compute;reflexivity]]. }
destruct Binds as(Kind&msg&Arg&Msg).
destruct(Ybda start x msg C Site Arg)as(proc&Clock&At&Ptr&_).
assert(Ord:clock en<=clock x)by(unfold en;cbn[clock set_locals dec_clock set_clock];lia).
pose proof(YcST start proc msg(lower+1)M(YLI start(lower+1)M B U P)ltac:(lia)At Ptr)as Extent.
pose proof(YeQ input ctxt s0 k QG.entry_call YfJ en(strlit "cur_cont")D Visit ltac:(cbn;auto))as Cur.
destruct(YeQ input ctxt s0 k QG.entry_call YfJ en(strlit "ev")D Visit ltac:(cbn;auto))as(parent&Ev).
intros m Mx;unfold Ya in Mx,Arg;rewrite Mx in Arg;injection Arg as<-.
destruct(Yd7P en t parent(n2w 0)m _ Me Arena Extent Ev Cur Kind Msg Run)as(ev&rec&E&Active&Current&Gap&Cells&Value&_).
injection E as<-;exact(conj Value(conj Extent(conj Active(ex_intro _ rec(conj Current Gap))))).
Qed.
End QcIl.
Module QcIm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qdu QWs Qao QZ QJ QN QT.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yi guestAst.
Import QbO.
Import QaI Qfx Qxe QJ Qaa Qacy.
  Import Qfp.
Import Qad Ql9 QcIU Qvg Qbs Qae QE2 Qni Qab.
Lemma YhrN {F}(s en:state 64 F)msg:globals en=globals s ->memaddrs en=memaddrs s ->be en=be s -> (forall a,w2n a+8<=scratchStart ->memory en a=memory s a) ->Yhqz s msg ->Yhqz en msg.
Proof.
intros G D B Keep(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&sender&recipient& (R&Ix&Fl&Links) &J&From&To&SR&RR).
pose proof R as(hp&old&fresh&warm&Ptr&A&Limit&_&_&_&Mf&Fh&_).
assert(Frame:table_heap_frame s en hp hp).
{ constructor;[exact Ptr|unfold Yn;now rewrite G|exact A|split;[apply N.le_refl|exact Limit]|now rewrite G|now rewrite G|exact D|exact B|].
intros q Low;apply Keep;change(w2n Yy)with scratchStart in Limit;lia. }
assert(Lift:forall key,YcL bs key \/Yh9 s bs tx msg fence first key ->YcL bs key \/Yh9 en bs tx msg fence first key).
{ intros key[K|K];[now left|right;refine(YoM s en _ _ _ _ _ _ _ K)].
intros X H;exact(proj1(Yxq s en bs tx msg fence first hp hp Frame X H)). }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,sender,recipient.
refine(conj(Ysn s en bs pl rows n bo arr tx log builder msg fence first hp hp R Ix Fl Links Frame) (conj _(conj _(conj _(conj(Lift _ SR)(Lift _ RR)))))).
- now rewrite G.
- unfold Yj;rewrite(table_older_words _ _ _ _ Frame);[exact From|rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
- unfold Yj;rewrite(table_older_words _ _ _ _ Frame);[exact To|rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
Qed.
End QcIm.
Module QcIn.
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
Import List.
Import ListNotations.
Import Qat Qao QaX QaI QJ Qab Qfp QN QcIJ QcIL QT Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
End QcIn.
Module QcIo.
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
Import List.
Import ListNotations.
Import Qat Qao QaX QaI QJ Qab Qfp QN QcIJ QcIL QT Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdu QWs Qao QN QT.
Import QbO.
Import QaI Qfx Qxe QJ Qacy.
  Import Qfp.
End QcIo.
Module QcIp.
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
Import List.
Import ListNotations.
Import Qat Qao QaX QaI QJ Qab Qfp QN QcIJ QcIL QT Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdu QWs Qao QN QT.
Import QbO.
Import QaI Qfx Qxe QJ Qacy.
  Import Qfp.
End QcIp.
Module QcIq.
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
Import List.
Import ListNotations.
Import Qat Qao QaX QaI QJ Qab Qfp QN QcIJ QcIL QT Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdu QWs Qao QN QT.
Import QbO.
Import QaI Qfx Qxe QJ Qacy.
  Import Qfp.
End QcIq.
Module QcIr.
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
Import QvH QnN QaQ Qau QaT.
Open Scope N_scope.
Import Qbi Qa7 Ql9 Qct QdZ Qar.
Lemma YhrO {F}(s:state 64 F)bs tx msg fence first addr owns:aligned 3 addr ->Yca 20 owns addr ->YZ s bs tx msg fence first owns ->Yh9 s bs tx msg fence first addr.
Proof.
intros Al(Size&Cover)(hp&old&fresh&warm&Ptr&A&Cap&BT&TF&FM&MF&FH&B&T&Bl&Tx&W&Gr&ND&Bounds).
split;[exact Al|].
apply aligned_iff in Al;change(w2n addr mod 8=0)in Al.
assert(Lane:forall j,j<20 ->j mod 8=0 ->exists b len,owns b len/\w2n b<=w2n addr+j/\w2n addr+j+8<=w2n b+len).
{ intros j J Mod.
destruct(Cover _(ex_intro _ j(conj J eq_refl)))as(b&len&O&L&H).
exists b,len;split;[exact O|].
rewrite(Yov addr 20 j Size J)in L,H.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate)).
pose proof(N.div_mod j 8 ltac:(discriminate)).
pose proof(N.div_mod(w2n addr+j)8 ltac:(discriminate)).
pose proof(N.mod_lt(w2n addr+j)8 ltac:(discriminate));lia. }
destruct(Lane 0 ltac:(lia)eq_refl)as(b0&l0&O0&L0&H0).
destruct(Lane 8 ltac:(lia)eq_refl)as(b1&l1&O1&L1&H1).
destruct(Lane 16 ltac:(lia)eq_refl)as(b2&l2&O2&L2&H2).
exists(fun p len=>p=addr/\len=24);split;[|auto].
exists hp,old,fresh,warm.
refine(conj Ptr(conj A(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj B(conj T(conj Bl(conj Tx(conj W(conj _(conj ND _))))))))))))))).
- split;[|exact(proj2 Gr)].
intros r I;destruct(proj1 Gr r I)as(R&Apart);split;[exact R|].
intros b len c k[-> ->]Seg.
pose proof(Apart _ _ c k O0 Seg);pose proof(Apart _ _ c k O1 Seg);pose proof(Apart _ _ c k O2 Seg).
destruct R as(Base&_&Wide&Rep).
destruct(YcF s hp _ _ _ _ Rep Base Wide c k Seg)as(_&SizeK&_).
unfold YU in*;lia.
- intros b len[-> ->];pose proof(Bounds _ _ O0);pose proof(Bounds _ _ O2);lia.
Qed.
End QcIr.
Module QcIs.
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
Import List.
Import ListNotations.
Import Qat Qao QaX QaI QJ Qab Qfp QN QcIJ QcIL QT Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdu QWs Qao QN QT.
Import QbO.
Import QaI Qfx Qxe QJ Qacy.
  Import Qfp.
Import alignment.
End QcIs.
Module QcIt.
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
Import List.
Import ListNotations.
Import Qat QT Qao QaX QaI QJ Qab Qfp QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
End QcIt.
Module Qwu.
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
Import List.
Import ListNotations.
Import Qat QT Qao QgN QaX QaI QJ Qab Qfp QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcu.
Import QcHu.
Definition YhrP(start:state 64 HostMemory.HostMemory)lower:=forall pre m env first bs pl rows n bo arr ws cells,Y6P start pre m env first lower bs pl rows n bo arr ws cells ->YcM pre bs/\(Yaw m ->Yaw env).
End Qwu.
Module QcIu.
Import Lia.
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
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Ast.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QJ QN Qao QaI QaG Qa5 QaR Qbr Qcs QaJ Qkd Qhr QbSE Qg8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem YhrQ(start:state 64 HostMemory.HostMemory)cut:Ym4 start(cut+1) ->forall head pre child,reached QG.entry_call start driver head ->Qbr.driver_prefix head pre ->Yan Yaq pre=true ->cut+1<=clock pre ->YE(dec_clock pre)child ->YDY(dec_clock pre)child.
Proof.
intros Warm head pre child At Past On Time Ev.
pose proof(Yay _ _ _ _(Yck head pre Past))as Ck.
destruct(Warm head At ltac:(lia))as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Mh&Seed&Fin&Oth&_).
exact(Yf5o bs pl rows n bo arr tx log builder msg fence first(dec_clock pre)child Ev(YIQ bs pl rows n bo arr tx log builder msg fence first head(cut+1)Mh Seed Fin Oth pre Past On Time)).
Qed.
  End QcIu.
Module QEb.
Import Lia.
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
Import alist.
Import panSem.
Import Base.
Import panProps.
Import finite_map alist.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import ffi.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import panSem.
Import QZ Qa5 QaR Qab QG QN QQ Qao Qaa QaG QaI QJ Qaf QY Qb8 Qcw Qby Qgc Qmt Qly QcH Qb6 Qah Qaw Qai Qad Qxs QLu QgZ Qli QaJ Qbv QyT Qu3 QaZ Qgp QlG QgM QdP Qkc Qg8 QcIu Qjx.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
  Lemma YhrR {F}p(s:state 64 F)q u:child_run p s q u ->forall kind f args,p=panLang.Call kind f args ->clock u+1<=clock s.
Proof.
intros R kind0 f0 args0 E.
destruct R as[| | | |kind f args s body ls rt Ent| | | |dst tag key h f args s body ls rt exn u sh Ent Run Shape Eq Valid| ];try discriminate E.
- pose proof Ent as(vs&Get&Look&Tick);change(clock s-1+1<=clock s);lia.
- pose proof Ent as(vs&Get&Look&Tick).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock u<=clock s-1)in Le;change(clock u+1<=clock s);lia.
Qed.
  Theorem YhrS input ctxt s0 k lower fin:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgR start(lower+1) ->YdyC start ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Qcw.finish_body fin ->lower<=clock fin ->exists ev rec,YE fin ev/\FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) /\YH ev/\ Y0k(Y8(memory fin)rec 48)(Y8(memory fin)rec 56)=true.
Proof.
intros D start Layout Records U P Site T.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YdCd start fin C Site)as(head&pre&call&AtHead&Prefix&On&Route&Edge&Fin).
assert(Loop:reached driver head Yb7 pre).
{ clear - Prefix;induction Prefix as[|a b P IH E S];[apply YaxI|].
destruct(Ye8 a E)as(w&G&Nz&Tick);eapply reached_child;[exact IH|exact(while_next_run _ _ _ w None b G Nz Tick S(or_introl eq_refl))]. }
destruct(Ye8 pre On)as(w&G&Nz&Tick).
pose proof(reached_trans _ _ _ _ _ _ AtHead(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ _ G Nz Tick)))as Iter.
pose proof(reached_child _ _ _ _ _ _(YdG _ _ _ _ _ Route)Edge)as Inside.
pose proof(Yay _ _ _ _ Inside)as Clock;pose proof(Yay _ _ _ _(YdG _ _ _ _ _ Route))as Site0;change(clock call<=clock pre-1)in Site0.
pose proof(YhrR _ _ _ _ Edge _ _ _ eq_refl)as Two.
destruct(Records lower U P head pre AtHead Prefix On ltac:(lia))as(ev&rec&Ev&Cur&Fr&Lo&Gap&Valid).
pose proof(YJ _ _ C _ _ Iter)as Ci.
assert(EvFin:YE fin ev)by exact(eq_trans(Ydxe _ _ _(or_introl eq_refl)Ci Inside)Ev).
assert(CurFin:FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec))by exact(eq_trans(Ydxf _ _ Ci Inside)Cur).
assert(Keep:forall off,off<104 ->Yj fin rec off=Yj pre rec off).
{ intros off Small;destruct(classic(Y0B(dec_clock pre)))as[Clean|Dirty].
- pose proof(YdCw(dec_clock pre)call fin Ci Route Fin Clean)as E.
change(Yj(Yl fin)rec off=Yj(Yl(dec_clock pre))rec off);now rewrite E.
- apply(YgMd input ctxt s0 k(lower+1)head pre call fin rec off D Layout AtHead Prefix On ltac:(lia)Iter Route Edge Cur Dirty).
intros _;change(w2n Yy)with scratchStart;rewrite Yo by(pose proof(w2n_lt ev);lia);lia. }
exists ev,rec;split;[exact EvFin|split;[exact CurFin|split;[exact Fr|]]].
destruct Valid as[Root|Safe].
- destruct(YZZ _ _ _ C Site CurFin)as(kind&Kind&NZ);rewrite(Keep 16 ltac:(lia)),Root in Kind;congruence.
- unfold Y8 in*;change(Y0k(theWord(Yj fin rec 48))(theWord(Yj fin rec 56))=true).
now rewrite(Keep 48 ltac:(lia)),(Keep 56 ltac:(lia)).
Qed.
  Theorem YhrT input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YcMK start ->(forall lower,YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YgR start(lower+1)) ->YdyC start ->Yg3 start.
Proof.
intros D start Out Layout Records tag s Live Site U P;destruct tag.
- exact(Out _ _(or_introl eq_refl)Site U P).
- exact(Out _ _(or_intror eq_refl)Site U P).
- apply YcLM;intros sp fp S Fm.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Yb5p start s sp fp C Site(Yb5V _ _ _ _ S Fm))as(fin&r&At&T&Rc&M48&M56).
destruct(YhrS input ctxt s0 k(clock s)fin D(Layout(clock s)U P)Records U P At T)as(ev&rec&_&Cur&_&Valid).
rewrite Cur in Rc;injection Rc as<-.
change(Y0k(theWord(Yj fin rec 48))(theWord(Yj fin rec 56))=true)in Valid.
rewrite M48,M56 in Valid;exact(YdyD sp fp Valid).
- contradiction Live;reflexivity.
Qed.
  Definition YXb(start:T)(cut:N):Prop:=Ym4 start(cut+1) /\YgR start(cut+1) /\Yf1q start cut.
  Theorem YhrU(start:T):code start=Yi ->YXb start 0 ->YgR start 0.
Proof.
intros C(Warm& (_&Replay&_) &Made);split;[exact(YhrQ start 0 Warm)|split;[|exact Made]].
intros head pre site fin child H P On Time Route Fs Fin Ev Need.
destruct(N.le_gt_cases(0+1+1)(clock pre))as[Late|Low];[exact(Replay head pre site fin child H P On Late Route Fs Fin Ev Need)|exfalso].
assert(Loop:reached driver head Yb7 pre).
{ clear - P;induction P as[|a b P IH E S];[apply YaxI|].
destruct(Ye8 a E)as(w&G&Nz&Tick);eapply reached_child;[exact IH|exact(while_next_run _ _ _ w None b G Nz Tick S(or_introl eq_refl))]. }
pose proof(YJ _ _ C _ _(reached_trans _ _ _ _ _ _ H Loop))as Cp.
destruct(YdCv(dec_clock pre)site Cp Route)as(mid&ep&Step&_&Run&_).
pose proof(evaluate_clock _ _ _ _ Step)as Le;change(clock mid<=clock pre-1)in Le.
apply(Yeqq _ _ _ _ _ Run);lia.
Qed.
  Theorem YhrV input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YcMK start -> (forall lower,YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YXb start lower) ->YdyC start ->Yg3 start/\YgR start 0.
Proof.
intros D start Out Timed Records.
pose proof(YhrT input ctxt s0 k D Out(fun lower U P=>proj1(proj2(Timed lower U P)))Records)as Pairs;split;[exact Pairs|].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(Ygb start M(Yab _ _ _ D)(Ygc _(proj1 M)Pairs))as[U P].
destruct(YcCv QG.entry_call start 0 1 ltac:(lia)U P)as(U1&P1).
exact(YhrU start(proj1 M) (Timed 0 U1 P1)).
Qed.
End QEb.
Module QcIv.
Import QEb.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qg1 Qmo.
Open Scope N_scope.
Import QaMx Qa5.
Import Qai QY QaI Qer Qa3 QG QT QN QJ Qg1 Q5n Qmo.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Opaque Yc9l baselineSubmission YXy.
Import Qu3.
Import Lia.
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
Import SourceSemantics Parameters.
Import alignment.
Import lemmas.
Import extra.
Import asm.
Import list.
Import alist.
Import panSem.
Import Base.
Import panProps.
Import finite_map alist.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import QG QN Qao QaG QaI QJ Qaf QY Qa5 Qb8 QaR Qcw Qby Qgc Qai QaJ QyT Qu3 Qgp.
Open Scope N_scope.
Open Scope N_scope.
Import Qa5 QaR QaG Qcw Qgc Qao Qbr QaX QJ QY.
Lemma YhrW input ctxt s0 k lower fin:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YdyC start ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Qcw.finish_body fin ->lower<=clock fin ->exists rec,FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec.
Proof.
intros D start Records U P Site T.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YdCd start fin C Site)as(head&pre&call&AtHead&Prefix&On&Route&Edge&Fin).
assert(Loop:reached driver head Yb7 pre).
{ clear - Prefix;induction Prefix as[|a b P IH E S];[apply YaxI|].
destruct(Ye8 a E)as(w&G&Nz&Tick);eapply reached_child;[exact IH|exact(while_next_run _ _ _ w None b G Nz Tick S(or_introl eq_refl))]. }
destruct(Ye8 pre On)as(w&G&Nz&Tick).
pose proof(reached_trans _ _ _ _ _ _ AtHead(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ _ G Nz Tick)))as Iter.
pose proof(reached_child _ _ _ _ _ _(YdG _ _ _ _ _ Route)Edge)as Inside.
pose proof(Yay _ _ _ _ Inside)as Clock;change(clock fin<=clock pre-1)in Clock.
destruct(Records lower U P head pre AtHead Prefix On ltac:(lia))as(ev&rec&Ev&Cur&Fr&Lo&Gap&Valid).
pose proof(YJ _ _ C _ _ Iter)as Ci.
assert(EvFin:YE fin ev)by exact(eq_trans(Ydxe _ _ _(or_introl eq_refl)Ci Inside)Ev).
assert(CurFin:FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec))by exact(eq_trans(Ydxf _ _ Ci Inside)Cur).
exists rec;exact(conj CurFin Lo).
Qed.
End QcIv.
Module QcN.
Import Qarh QEb Qxs.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qg4 Qg1 QfZ Qxs Qmo.
Open Scope N_scope.
Import QaMx Qa5.
Import Qai QaI QeI Qer Qa3 QG QT QN QJ Qg1 Qg4 QfZ Qb6 Q5n Qmo.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qhf Qpc QdL Qb2.
Local Opaque Yc9l baselineSubmission YXy.
Import QuR QC5 QDH QahF.
Import Lia.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import SourceSemantics.
Import alignment.
Import lemmas.
Import extra.
Import asm.
Import list.
Import alist.
Import panSem.
Import Base.
Import panProps.
Import finite_map alist.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import QG QN Qao QaI QJ Qa5 QaR Qcw Qai.
Open Scope N_scope.
Open Scope N_scope.
Import Qa5 QaR Qcw Qao Qbr QaX QJ Qb4.
  Definition covered_starts(P:_ ->_ ->_ ->_ ->Prop):Prop:=forall input,declaredGasLimit input<=200000000 ->forall out events,sourceBehaviour input=Terminate out events ->coveredOutcome out ->Y6c input=18 ->YUi input=62 ->le64 input 474<=200000000 ->YAE input<=134217712 ->forall ctxt s0 k res t,decs_stcnames[]guestAst=Some ctxt ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->panSem.evaluate(QG.entry_call,set_clock k s0)=(res,t) ->YV1 res out ->P input ctxt s0 k.
  Definition YhrX credit(_:InputBlob) (_:list(stcname*struct_info)) (s0:state 64 HostMemory.HostMemory)k:Prop:=let start:=set_clock k s0 in let root:=QG.entry_call in Ydxx start credit/\YcMK start/\ (forall lower,YC root start(lower+1) ->YB root start(lower+1) ->YdyH start(lower+1)) /\ (Yg3 start ->Ye26 root start credit) /\ (forall b,reached root start YaO b ->YlG YaO b(Yjb start)Y8b) /\ Ye29 start/\(Yg3 start ->YdVs start) /\ (forall lower,YC root start(lower+1) ->YB root start(lower+1) ->YXb start lower).
  Definition Indexed(_:N):Prop:=covered_starts(YhrX YWd).
Theorem YhrY credit score:YdfG credit=Some score -> (forall input,declaredGasLimit input<=200000000 ->forall out events,sourceBehaviour input=Terminate out events ->coveredOutcome out ->Y6c input=18 ->YUi input=62 ->le64 input 474<=200000000 ->YAE input<=134217712 ->forall ctxt s0 k res t,decs_stcnames[]guestAst=Some ctxt ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->panSem.evaluate(QG.entry_call,set_clock k s0)=(res,t) ->YV1 res out ->let start:=set_clock k s0 in let root:=QG.entry_call in Ydxx start credit/\YcMK start/\ (forall lower,YC root start(lower+1) ->YB root start(lower+1) ->YdyH start(lower+1)) /\ (Yg3 start ->Ye26 root start credit) /\ (forall b,reached root start YaO b ->YlG YaO b(Yjb start)Y8b) /\ Ye29 start/\(Yg3 start ->YdVs start) /\ (forall lower,YC root start(lower+1) ->YB root start(lower+1) ->YXb start lower)) ->covered_starts(YhrX credit).
Proof. intros _ Producer;exact Producer. Qed.
End QcN.
Module QcO.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qg1 Q1Z Qmo.
Open Scope N_scope.
Import QaMx Qas Qa5.
Import QaI Qer Qa3 QQ QG QT QN QJ Qg1 Qb6 Q1Z QafI Q5n Qmo Qj4 QjY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Opaque Yc9l baselineSubmission YXy.
Import Qhh.
Import Lia.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import SourceSemantics.
Import alignment.
Import lemmas.
Import extra.
Import asm.
Import list.
Import alist.
Import panSem.
Import Base.
Import panProps.
Import finite_map alist.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import QG QN Qao QaI QJ Qa5 QaR Qcw.
Open Scope N_scope.
Open Scope N_scope.
Import Qa5 QaR Qcw Qao Qbr QaX QJ Qb4 QcN Qqm.
  Lemma Ybn(P Q:_ ->_ ->_ ->_ ->Prop):(forall input ctxt s0 k,P input ctxt s0 k ->Q input ctxt s0 k) ->covered_starts P ->covered_starts Q.
Proof. intros Step H input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good;exact(Step _ _ _ _(H input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)). Qed.
Lemma Yae(P Q:_ ->_ ->_ ->_ ->Prop):covered_starts P ->covered_starts Q ->covered_starts(fun input ctxt s0 k=>P input ctxt s0 k/\Q input ctxt s0 k).
Proof. intros A B input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good;split;[exact(A input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)|exact(B input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)]. Qed.
Definition start_setup(input:InputBlob)ctxt(s0:state 64 HostMemory.HostMemory) (k:N):Prop:=evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Lemma Ygi:covered_starts start_setup.
Proof. intros input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good;exact D. Qed.
  Definition Ye7(_:InputBlob) (_:list(stcname*struct_info)) (s0:state 64 HostMemory.HostMemory)k:Prop:=let start:=set_clock k s0 in let root:=QG.entry_call in mapped start/\Yg3 start/\YcHv start/\YdPk start/\ YUF root start/\ (forall h,reached root start(Yh guestFn_run_frames)h ->mapped h ->exists n,YeY h n/\n<=YWd) /\ Yb0 root start(Yh guestFn_mpt_set)YcCf/\ Yb0 root start(Yh guestFn_mpt_root)YcA8/\ Yb0 root start(Yh guestFn_htab_truncate) (8+Yaa9(2^64)) /\ (forall u,reached root start(Yh guestFn_decode_witness_to_mpt)u ->mapped u ->Y7 u).
End QcO.
Module QdW.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qb5 QaR Qe3 QaA QbY Qap QT QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Fixpoint str_eqb(a b:string):bool:=match a,b with| [],[]=>true|x::a,y::b=>andb(Ascii.eqb x y) (str_eqb a b) |_,_=>false end.
Definition YeA(a b:mlstring):bool:=match a,b with implode x,implode y=>str_eqb x y end.
Lemma YhrZ a b:reflect(a=b) (str_eqb a b).
Proof.
revert b;induction a as[|x a IH];destruct b as[|y b];cbn[str_eqb];try solve[constructor;congruence].
destruct(Ascii.eqb_spec x y)as[->|N0];cbn[andb];[|constructor;congruence].
destruct(IH b)as[->|N0];constructor;congruence.
Qed.
Lemma YdD a b:reflect(a=b) (YeA a b).
Proof. destruct a as[x],b as[y];cbn[YeA];destruct(YhrZ x y)as[->|D];constructor;congruence. Qed.
Definition env:=list(mlstring*panSem.v 64).
Fixpoint assoc(x:mlstring) (l:env):option(panSem.v 64):=match l with[]=>None|(y,v)::r=>if YeA x y then Some v else assoc x r end.
Fixpoint upd(x:mlstring)v(l:env):env:=match l with[]=>[]|(y,u)::r=>if YeA x y then(y,v)::r else(y,u)::upd x v r end.
Fixpoint drop_name(x:mlstring) (l:env):env:=match l with[]=>[]|(y,u)::r=>if YeA x y then drop_name x r else(y,u)::drop_name x r end.
Lemma Yhra x v l y:assoc y(upd x v l)=if YeA x y then match assoc x l with Some _=>Some v|None=>None end else assoc y l.
Proof.
induction l as[|[z u]r IH];cbn[assoc upd];[destruct(YeA x y);reflexivity|].
destruct(YdD x z)as[->|D];cbn[assoc].
- destruct(YdD y z)as[->|E];[destruct(YdD z z);congruence|destruct(YdD z y);congruence].
- rewrite IH;destruct(YdD y z)as[->|E];[destruct(YdD x z);congruence|reflexivity].
Qed.
Lemma Yhrb x l y:assoc y(drop_name x l)=if YeA x y then None else assoc y l.
Proof.
induction l as[|[z u]r IH];cbn[assoc drop_name];[destruct(YeA x y);reflexivity|].
destruct(YdD x z)as[->|D];cbn[assoc].
- rewrite IH;destruct(YdD z y)as[->|E];[reflexivity|destruct(YdD y z);congruence].
- rewrite IH;destruct(YdD y z)as[->|E];[destruct(YdD x z);congruence|reflexivity].
Qed.
Record world:={wm:word 64 ->panSem.word_lab 64;wg:mlstring ->option(panSem.v 64)}.
Definition Ygo(w:world) (x:word 64):word 64:=match wm w x with Word c=>c end.
Definition stored(w:world)x(c:word 64):world:={|wm:=fun y=>if decide(x=y)then Word c else wm w y;wg:=wg w|}.
Definition Yhrc(w:world)x v:world:={|wm:=wm w;wg:=fun y=>if YeA x y then Some v else wg w y|}.
Definition Yhrd(w:world)m:world:={|wm:=m;wg:=wg w|}.
Definition YrC(w:word 64):=ordinaryDomain(byte_align w).
Section Eval.
Variable e0:env.
Variable w0:world.
Fixpoint fresh(sh:shape) (K:panSem.v 64 ->Prop):Prop:=match sh with|One=>forall c,K(ValWord c) |Comb l=>(fix go l acc:=match l with[]=>K(panSem.RStruct(rev acc))|s::r=>fresh s(fun v=>go r(v::acc))end)l[] |Named n=>forall v,K v end.
Fixpoint words_of(l:list(panSem.v 64)):option(list(word 64)):=match l with| []=>Some[] |panSem.Val(Word c)::r=>match words_of r with Some x=>Some(c::x)|None=>None end|_=>None end.
Definition op_word op(ws:list(word 64)):option(word 64):=match op,ws with|asm.Add,[a;b]=>Some(a+b)%w|asm.Add,[a;b;c]=>Some(a+(b+c))%w|asm.And,[a;b]=>Some(word_and a(word_and b(word_1comp(n2w 0)))) |asm.Or,[a;b]=>Some(word_or a(word_or b(n2w 0))) |asm.Sub,[a;b]=>Some(a-b)%w|_,_=>wordLang.word_op op ws end.
Definition word_of(v:panSem.v 64) (K:word 64 ->Prop):Prop:=match v with panSem.Val(Word c)=>K c|_=>True end.
Fixpoint ev(e:exp 64) (K:panSem.v 64 ->Prop):Prop:=match e with|panLang.Const c=>K(ValWord c) |Var Local x=>match assoc x e0 with Some v=>K v|None=>forall v,K v end|Var Global x=>forall v,wg w0 x=Some v ->K v|panLang.RStruct es=>(fix go l acc:=match l with[]=>K(panSem.RStruct(rev acc))|e::r=>ev e(fun v=>go r(v::acc))end)es[] |RField i e=>ev e(fun v=>match v with panSem.RStruct vs=>K(EL i vs)|_=>True end) |panLang.Load One e=>ev e(fun v=>word_of v(fun c=>ordinaryDomain c ->K(ValWord(Ygo w0 c)))) |panLang.Load sh e=>ev e(fun v=>word_of v(fun c=>fresh sh K)) |LoadByte e=>ev e(fun v=>word_of v(fun c=>YrC c ->forall b:word 8,K(ValWord(w2w b)))) |Op op es=>(fix go l acc:=match l with[]=>match words_of(rev acc)with Some ws=>match op_word op ws with Some c=>K(ValWord c)|None=>True end|None=>True end|e::r=>ev e(fun v=>go r(v::acc))end)es[] |Panop Mul[a;b]=>ev a(fun x=>ev b(fun y=>word_of x(fun c=>word_of y(fun d=>K(ValWord(c*d)%w))))) |Cmp c a b=>ev a(fun x=>ev b(fun y=>word_of x(fun p=>word_of y(fun q=>K(ValWord(if word_cmp c p q then n2w 1 else n2w 0)))))) |panLang.Shift c a b=>ev a(fun x=>ev b(fun y=>word_of x(fun p=>word_of y(fun q=>match wordLang.word_sh c p(w2n q)with Some d=>K(ValWord d)|None=>True end)))) |_=>forall v,K v end.
Definition evs(es:list(exp 64)) (K:list(panSem.v 64) ->Prop):Prop:= (fix go l acc:=match l with[]=>K(rev acc)|e::r=>ev e(fun v=>go r(v::acc))end)es[].
End Eval.
Definition spec:=list(panSem.v 64) ->world ->(N ->Prop) ->(panSem.v 64 ->world ->N ->Prop) ->Prop.
Definition specs:=list(mlstring*spec).
Fixpoint Ydwp(f:mlstring) (T:specs):option spec:=match T with[]=>None|(g,Sp)::r=>if YeA f g then Some Sp else Ydwp f r end.
  Definition after(a k:N):=a+k.
Fixpoint ecost(e:exp 64):positive:=match e with|panLang.RStruct xs|Op _ xs|Panop _ xs=>(fix go l:=match l with[]=>1|x::r=>Pos.add(ecost x) (go r)end)%positive xs|panLang.NStruct _ fs=>(fix go l:=match l with[]=>1|(_,x)::r=>Pos.add(ecost x) (go r)end)%positive fs|RField _ x|NField _ x|panLang.Load _ x|Load32 x|LoadByte x=>Pos.succ(ecost x) |Cmp _ x y|panLang.Shift _ x y=>Pos.succ(Pos.add(ecost x) (ecost y)) |_=>1%positive end.
Definition ecosts:list(exp 64) ->positive:=fix go l:=match l with[]=>1%positive|x::r=>Pos.add(ecost x) (go r)end.
Definition pcost(p:prog 64):N:=N.pos match p with|Dec _ _ e _|Assign _ _ e|If e _ _|While e _|Raise _ e|panLang.Return e|ShMemLoad _ _ _ e=>Pos.succ(ecost e) |panLang.Store e v|Store32 e v|StoreByte e v|ShMemStore _ e v=>Pos.succ(Pos.add(ecost e) (ecost v)) |Primitive _ _ xs|panLang.Call _ _ xs|DecCall _ _ _ xs _=>ecosts xs|ExtCall _ x y z t=>Pos.succ(Pos.add(ecost x) (Pos.add(ecost y) (Pos.add(ecost z) (ecost t)))) |_=>1%positive end.
Lemma Yhre:forall e,operand_steps e=N.pos(ecost e).
Proof.
fix IH 1;intro e.
assert(L:forall l,(forall e,List.In e l ->operand_steps e=N.pos(ecost e)) ->1+fold_right(fun x k=>operand_steps x+k)0 l=N.pos(ecosts l)).
{ induction l as[|x r JH];intro H;[reflexivity|];cbn[fold_right ecosts].
rewrite(H x(or_introl eq_refl));specialize(JH(fun e I=>H e(or_intror I)));change(N.pos(ecost x+ecosts r))with(N.pos(ecost x)+N.pos(ecosts r));lia. }
destruct e as[c|k x|es|i e|n fs|n e|sh e|e|e|op es|op es|c a b|c a b| | |];cbn[operand_steps ecost];try reflexivity.
all:try(refine(L es _);clear -IH;induction es as[|x r JH];intros e' I;[destruct I|destruct I as[<-|I];[exact(IH x)|exact(JH e' I)]]).
all:rewrite ?IH;try lia.
induction fs as[|[n0 x]r JH];[reflexivity|cbn[fold_right snd];rewrite(IH x)].
match goal with|- _=N.pos(?a+?b)=>change(N.pos(a+b))with(N.pos a+N.pos b);rewrite<-JH end;lia.
Qed.
Lemma Yhrf l:1+fold_right(fun x k=>operand_steps x+k)0 l=N.pos(ecosts l).
Proof. induction l as[|x r JH];[reflexivity|cbn[fold_right ecosts];rewrite Yhre;change(N.pos(ecost x+ecosts r))with(N.pos(ecost x)+N.pos(ecosts r));lia]. Qed.
Lemma Yhrg p:YF p=pcost p.
Proof. destruct p;unfold YF,pcost;rewrite ?Yhrf,?Yhre;try reflexivity;lia. Qed.
Section Conditions.
Variable T:specs.
  Definition rest:=prog 64 ->env ->world ->N ->(N ->Prop) ->(env ->world ->N ->Prop) ->(env ->world ->N ->Prop) ->(panSem.v 64 ->world ->N ->Prop) ->Prop.
Variable R:rest.
Definition Yhrh f vs w kx kr:Prop:=match Ydwp f T with Some Sp=>Sp vs w kx kr|None=>False end.
Fixpoint vc(p:prog 64) (e0:env) (w:world) (a:N) (kx:N ->Prop) (kb kn:env ->world ->N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop) {struct p}:Prop:=let a1:=after a(pcost p)in match p with|panLang.Skip|Annot _ _=>kn e0 w a1|Dec x sh e q=>kx a1/\ev e0 w e(fun v=>vc q((x,v)::e0)w a1 kx(fun l=>kb(drop_name x l)) (fun l=>kn(drop_name x l))kr) |Assign Local x e=>kx a1/\ev e0 w e(fun v=>kn(upd x v e0)w a1) |Assign Global x e=>kx a1/\ev e0 w e(fun v=>kn e0(Yhrc w x v)a1) |panLang.Store d e=>kx a1/\ev e0 w d(fun x=>word_of x(fun c=>ev e0 w e(fun v=>match v with|panSem.Val(Word u)=>ordinaryDomain c ->kn e0(stored w c u)a1|_=>forall m,kn e0(Yhrd w m)a1 end))) |StoreByte d e=>kx a1/\ev e0 w d(fun x=>word_of x(fun c=>ev e0 w e(fun v=>YrC c ->forall m,kn e0(Yhrd w m)a1))) |Seq p q=>vc p e0 w a1 kx kb(fun l w a=>vc q l w a kx kb kn kr)kr|If e p q=>kx a1/\ev e0 w e(fun v=>word_of v(fun c=>(c<>n2w 0 ->vc p e0 w a1 kx kb kn kr) /\(c=n2w 0 ->vc q e0 w a1 kx kb kn kr))) |panLang.Break=>kb e0 w a1|panLang.Return e=>kx a1/\ev e0 w e(fun v=>kr v w a1) |Raise _ _=>kx a1|While _ _=>R p e0 w a kx kb kn kr|panLang.Call None f args=>kx a1/\evs e0 w args(fun vs=>Yhrh f vs w(fun c=>kx(after a1 c)) (fun v w c=>kx(after a1 c) /\kr v w(after a1 c))) |panLang.Call(Some(None,None))f args=>kx a1/\evs e0 w args(fun vs=>Yhrh f vs w(fun c=>kx(after a1 c)) (fun v w c=>kx(after a1 c) /\kn e0 w(after a1 c))) |panLang.Call(Some(Some(Local,x),None))f args=>kx a1/\evs e0 w args(fun vs=>Yhrh f vs w(fun c=>kx(after a1 c)) (fun v w c=>kx(after a1 c) /\kn(upd x v e0)w(after a1 c))) |panLang.Call(Some(Some(Global,x),None))f args=>kx a1/\evs e0 w args(fun vs=>Yhrh f vs w(fun c=>kx(after a1 c)) (fun v w c=>kx(after a1 c) /\kn e0(Yhrc w x v) (after a1 c))) |DecCall x sh f args q=>kx a1/\evs e0 w args(fun vs=>Yhrh f vs w(fun c=>kx(after a1 c)) (fun v w c=>kx(after a1 c) /\(shape_of v=sh ->R q((x,v)::e0)w(after a1 c)kx(fun l=>kb(drop_name x l)) (fun l=>kn(drop_name x l))kr))) |_=>False end.
  Definition turn(e:exp 64) (q:prog 64) (I:env ->world ->N ->Prop)l w a kx kn kr:Prop:=let a1:=after a(pcost(While e q))in kx a1/\ev l w e(fun v=>word_of v(fun c=>(c<>n2w 0 ->vc q l w a1 kx kn I kr) /\(c=n2w 0 ->kn l w a1))).
End Conditions.
Definition YNT {F} (s:state 64 F) (w:world):=memory s=wm w/\forall x,FLOOKUP(globals s)x=wg w x.
  Definition env_is {F} (s:state 64 F) (l:env):=forall x v u,assoc x l=Some v ->FLOOKUP(locals s)x=Some u ->u=v.
  Definition loop_price(e:exp 64) (q:prog 64) (e0:env) (w:world) (n:N):Prop:=forall F(s:state 64 F),mapped s ->env_is s e0 ->YNT s w ->Qb5.Ybr s(While e q)n.
Fixpoint goes(T:specs) (n:nat) (p:prog 64) (e0:env) (w:world) (a:N)kx kb kn kr:Prop:=match n with O=>False|S n=>match p with|While e q=>(exists I:env ->world ->N ->Prop,I e0 w a/\forall l w a,I l w a ->turn T(goes T n)e q I l w a kx kn kr) \/ (exists j(J:env ->world ->Prop),loop_price e q e0 w j/\(forall k,k<=a+j ->kx k) /\J e0 w/\forall l w b,J l w ->turn T(goes T n)e q(fun l w _=>J l w)l w b(fun _=>True) (fun l w _=>forall k,k<=a+j ->kn l w k) (fun v w _=>forall k,k<=a+j ->kr v w k)) |_=>vc T(goes T n)p e0 w a kx kb kn kr end end.
Section Sound.
Context {F:Type}.
Lemma Yhri(s:state 64 F):env_is s[].
Proof. intros x v u H;discriminate H. Qed.
Lemma Yhrj(s:state 64 F)l x v:env_is s l ->env_is(set_var x v s) ((x,v)::l).
Proof.
intros H y u z;cbn[assoc set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(YdD y x)as[->|D];[intros[= <-];destruct(decide(x=x));congruence|intro E;destruct(decide(x=y));[congruence|exact(H _ _ _ E)]].
Qed.
Lemma Yhrk(s:state 64 F)l x v:env_is s l ->env_is(set_var x v s) (upd x v l).
Proof.
intros H y u z;rewrite Yhra;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(YdD x y)as[->|D];[destruct(assoc y l);[intros[= <-];destruct(decide(y=y));congruence|discriminate]|].
intro E;destruct(decide(x=y));[congruence|exact(H _ _ _ E)].
Qed.
Lemma Yhrl(t:state 64 F)l x old:env_is t l ->env_is(set_locals(res_var(locals t) (x,old))t) (drop_name x l).
Proof.
intros H y u z;rewrite Yhrb;cbn[set_locals locals];destruct(YdD x y)as[->|D];[discriminate|intro E].
unfold res_var;destruct old;rewrite ?FLOOKUP_UPDATE,?DOMSUB_FLOOKUP_THM;destruct(decide _);try congruence;exact(H _ _ _ E).
Qed.
Lemma Yhrm(s:state 64 F)w m:YNT s w ->YNT(set_memory m s) (Yhrd w m).
Proof. intros[M G];split;[reflexivity|exact G]. Qed.
Lemma fresh_sound sh:forall K v,fresh sh K ->shape_of v=sh ->K v.
Proof.
revert sh;fix IH 1;intros sh K v H E;destruct sh as[|l|n];cbn[fresh]in H.
- destruct v as[[c]|vs|nm fs];try discriminate E;exact(H c).
- destruct v as[[c]|vs|nm fs];try discriminate E;cbn[shape_of]in E;injection E as E.
assert(G:forall l acc vs,(fix go l acc:=match l with[]=>K(panSem.RStruct(rev acc))|s::r=>fresh s(fun v=>go r(v::acc))end)l acc ->map(shape_of(a:=64))vs=l ->K(panSem.RStruct(rev acc++vs))).
{ clear H E vs l;fix JH 1;intros l acc vs H E;destruct l as[|s r];destruct vs as[|v vs];try discriminate E.
- rewrite app_nil_r;exact H.
- cbn[map]in E;injection E as E1 E2.
pose proof(IH s _ v H E1)as H1;cbn beta in H1.
pose proof(JH r(v::acc)vs H1 E2)as H2;cbn[rev]in H2;rewrite<-app_assoc in H2;exact H2. }
exact(G l[]vs H E).
- exact(H v).
Qed.
Lemma Yhrn vs:EVERY(fun w=>match w with panSem.Val(Word _)=>true|_=>false end)vs=true ->words_of vs=Some(map(fun w:panSem.v 64=>match w with panSem.Val(Word n)=>n|_=>ARB end)vs).
Proof.
induction vs as[|[[c]|xs|nm fs]r IH];cbn;intro H;try discriminate H;[reflexivity|].
rewrite(IH H);reflexivity.
Qed.
Lemma Yhro op ws:op_word op ws=wordLang.word_op op ws.
Proof. destruct op,ws as[|a[|b[|c[|d r]]]];try reflexivity;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma Yhrp(s:state 64 F)sh c v:mapped s ->mem_load sh c(memaddrs s) (memory s) (structs s)=Some v ->shape_of v=sh/\(sh=One ->ordinaryDomain c/\v=panSem.Val(memory s c)).
Proof.
intros M L;split;[exact(mem_load_some_shape_eq _ _ _ _ _ _ L)|intros ->].
cbn in L;rewrite(proj2 M)in L;destruct(classical_dec _)as[D|];[|discriminate L].
injection L as<-;split;[exact D|reflexivity].
Qed.
Lemma Yhrq(s:state 64 F)c b:mapped s ->mem_load_byte(memory s) (memaddrs s) (be s)c=Some b ->YrC c.
Proof.
intros M L;unfold mem_load_byte in L;rewrite(proj2 M)in L;destruct(memory s _);destruct(classical_dec _)as[D|];[exact D|discriminate L].
Qed.
Lemma Yhrr(s:state 64 F)e0 w(Q:list(panSem.v 64) ->Prop)es: (forall e,List.In e es ->forall K v,ev e0 w e K ->eval s e=Some v ->K v) ->forall acc vs,(fix go l acc:=match l with[]=>Q(rev acc)|e::r=>ev e0 w e(fun v=>go r(v::acc))end)es acc ->extra.OPT_MMAP(eval s)es=Some vs ->Q(rev acc++vs).
Proof.
induction es as[|e es IH];intros Each acc vs H E.
- injection E as<-;rewrite app_nil_r;exact H.
- cbn[extra.OPT_MMAP]in E;destruct(eval s e)as[v|]eqn:V;[|discriminate E];destruct(extra.OPT_MMAP(eval s)es)as[r|]eqn:R;[|discriminate E].
injection E as<-;pose proof(Each e(or_introl eq_refl)_ v H V)as H1;cbn beta in H1.
pose proof(IH(fun e I=>Each e(or_intror I)) (v::acc)r H1 eq_refl)as H2;cbn[rev]in H2;rewrite<-app_assoc in H2;exact H2.
Qed.
Lemma Yhrs(s:state 64 F)e0 w:mapped s ->env_is s e0 ->YNT s w ->forall e K v,ev e0 w e K ->eval s e=Some v ->K v.
Proof.
intros M E0 W;fix IH 1;intros e K v H E.
assert(Lst:forall es,(forall e,List.In e es ->forall K v,ev e0 w e K ->eval s e=Some v ->K v) ->forall Q vs,(fix go l acc:=match l with[]=>Q(rev acc)|e::r=>ev e0 w e(fun v=>go r(v::acc))end)es[] ->extra.OPT_MMAP(eval s)es=Some vs ->Q vs)by(intros es Each Q vs H' E';exact(Yhrr s e0 w Q es Each[]vs H' E')).
destruct e as[c|k x|es|i e|n fs|n e|sh e|e|e|op es|op es|c a b|c a b| | |];cbn[ev]in H;cbn[eval]in E.
- injection E as<-;exact H.
- destruct k;[|exact(H v(eq_trans(eq_sym(proj2 W x))E))].
destruct(assoc x e0)as[u|]eqn:A;[|exact(H v)].
rewrite<-(E0 _ _ _ A E)in H;exact H.
- destruct(extra.OPT_MMAP _ es)as[vs|]eqn:V;[|discriminate E];injection E as<-.
refine(Lst es _(fun vs=>K(panSem.RStruct vs))vs H V);clear -IH.
induction es as[|e r JH];intros e' I;[destruct I|destruct I as[<-|I];[exact(IH e)|exact(JH e' I)]].
- destruct(eval s e)as[u|]eqn:V;[|discriminate E];pose proof(IH e _ u H V)as H1;cbn beta in H1.
destruct u as[|vs|];try discriminate E;destruct(_<? _)%N;[injection E as<-;exact H1|discriminate E].
- exact(H v).
- exact(H v).
- destruct(is_wf_shape _ _);[|discriminate E].
destruct(eval s e)as[[[c]|vs|nm fs]|]eqn:V;try discriminate E.
destruct(Yhrp s sh c v M E)as[Sh At].
destruct sh as[|l|n].
+pose proof(IH e _ _ H V)as H1;cbn[word_of]in H1;destruct(At eq_refl)as[D ->];specialize(H1 D).
unfold Ygo in H1;rewrite<-(proj1 W)in H1;destruct(memory s c);exact H1.
+pose proof(IH e _ _ H V)as H1;cbn[word_of]in H1;exact(fresh_sound _ _ _ H1 Sh).
+pose proof(IH e _ _ H V)as H1;cbn[word_of]in H1;exact(fresh_sound _ _ _ H1 Sh).
- exact(H v).
- destruct(eval s e)as[[[c]|vs|nm fs]|]eqn:V;try discriminate E.
destruct(mem_load_byte _ _ _ c)as[b|]eqn:B;[|discriminate E];injection E as<-.
exact(IH e _ _ H V(Yhrq s c b M B)b).
- destruct(extra.OPT_MMAP _ es)as[vs|]eqn:V;[|discriminate E].
assert(H1:match words_of vs with Some ws=>match op_word op ws with Some c=>K(ValWord c)|None=>True end|None=>True end).
{ refine(Lst es _(fun vs=>match words_of vs with Some ws=>match op_word op ws with Some c=>K(ValWord c)|None=>True end|None=>True end)vs H V);clear -IH.
induction es as[|e r JH];intros e' I;[destruct I|destruct I as[<-|I];[exact(IH e)|exact(JH e' I)]]. }
destruct(EVERY _ vs)eqn:All;[|discriminate E].
rewrite(Yhrn vs All),Yhro in H1.
destruct(wordLang.word_op op _)as[c|];[injection E as<-;exact H1|discriminate E].
- destruct op;destruct es as[|a[|b[|c r]]];try exact(H v).
cbn[extra.OPT_MMAP]in E.
destruct(eval s a)as[x|]eqn:A;[|discriminate E];destruct(eval s b)as[y|]eqn:B;[|discriminate E].
pose proof(IH b _ y(IH a _ x H A)B)as H1;cbn beta in H1.
destruct x as[[x]|vs|nm fs];try discriminate E;destruct y as[[y]|vs|nm fs];try discriminate E.
injection E as<-;exact H1.
- destruct(eval s a)as[x|]eqn:A;[|discriminate E].
destruct x as[[x]|vs|nm fs];try discriminate E;destruct(eval s b)as[y|]eqn:B;[|discriminate E].
pose proof(IH b _ y(IH a _ _ H A)B)as H1;cbn beta in H1.
destruct y as[[y]|vs|nm fs];try discriminate E;injection E as<-;exact H1.
- destruct(eval s a)as[x|]eqn:A;[|discriminate E].
destruct x as[[x]|vs|nm fs];try discriminate E;destruct(eval s b)as[y|]eqn:B;[|discriminate E].
pose proof(IH b _ y(IH a _ _ H A)B)as H1;cbn beta in H1.
destruct y as[[y]|vs|nm fs];try discriminate E;cbn[word_of]in H1;destruct(wordLang.word_sh _ _ _);[injection E as<-;exact H1|discriminate E].
- exact(H v).
- exact(H v).
- exact(H v).
Qed.
Lemma Yhrt(s:state 64 F)e0 w es K vs:mapped s ->env_is s e0 ->YNT s w ->evs e0 w es K ->extra.OPT_MMAP(eval s)es=Some vs ->K vs.
Proof. intros M E W H V;exact(Yhrr s e0 w K es(fun e _=>Yhrs s e0 w M E W e) []vs H V). Qed.
  Definition entry_env(ps:list(mlstring*shape)) (vs:list(panSem.v 64)):env:=ZIP(map fst ps,vs).
Definition spec_ok(f:mlstring) (Sp:spec):Prop:=forall ps body sh,FLOOKUP Yi f=Some(ps,(body,sh)) ->forall(s:state 64 F)w vs kx kr,mapped s ->YNT s w ->locals s=FEMPTY|++ZIP(map fst ps,vs) ->List.map snd ps=List.map(shape_of(a:=64))vs ->Sp vs w kx kr ->forall r t k,evaluate(body,s)=(r,t) ->r<>Some TimeOut ->source_work YF body s=Some k ->match r with Some(panSem.Return v)=>exists w',YNT t w' /\kr v w' k|_=>kx k end.
Definition specs_ok(T:specs):=forall f Sp,Ydwp f T=Some Sp ->spec_ok f Sp.
Lemma specs_nil:specs_ok[].
Proof. intros f Sp H;discriminate H. Qed.
Lemma specs_cons f Sp T:spec_ok f Sp ->specs_ok T ->specs_ok((f,Sp)::T).
Proof. intros A B g R;cbn[Ydwp];destruct(YdD g f)as[->|];[intros[= <-];exact A|apply B]. Qed.
Definition outcome(r:option(panSem.result 64)) (t:state 64 F)k kx(kb kn:env ->world ->N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):Prop:=match r with|None=>exists l w,env_is t l/\YNT t w/\kn l w k|Some panSem.Break=>exists l w,env_is t l/\YNT t w/\kb l w k|Some(panSem.Return v)=>exists w,YNT t w/\kr v w k|Some panSem.Continue=>False|Some _=>kx k end.
Lemma call_paid T f args(s:state 64 F)e0 w kx kr vs body ls sh k r t:specs_ok T ->mapped s ->env_is s e0 ->YNT s w ->evs e0 w args(fun vs=>Yhrh T f vs w kx kr) ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code Yi f vs=Some(body,(ls,sh)) ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->source_work YF body(set_locals ls(dec_clock s))=Some k ->match r with Some(panSem.Return v)=>exists w',YNT t w' /\kr v w' k|_=>kx k end.
Proof.
intros Ts M E W H V L Run Nt K;pose proof(Yhrt s e0 w args _ vs M E W H V)as C;unfold Yhrh in C.
destruct(Ydwp f T)as[Sp|]eqn:Q;[|destruct C].
unfold lookup_code in L;destruct(FLOOKUP Yi f)as[[ps[b ret]]|]eqn:D;[|discriminate L].
destruct(andb _ _)eqn:Ok;[|discriminate L];injection L as<- <- <-.
apply Bool.andb_true_iff in Ok as[_ Sh];apply bool_decide_spec in Sh.
refine(Ts f Sp Q ps b ret D(set_locals _(dec_clock s))w vs kx kr M W eq_refl _ C r t k Run Nt K).
clear -Sh;revert vs Sh;induction ps as[|p ps IH];intros vs Sh;inversion Sh;subst;[reflexivity|cbn[map];f_equal;[assumption|apply IH;assumption]].
Qed.
Lemma YSV r t k j kx kb kn kr:outcome r t k kx kb kn kr ->k=j ->outcome r t j kx kb kn kr.
Proof. intros H<-;exact H. Qed.
Lemma Yhru r(u:state 64 F)x old k kx kb kn kr:outcome r u k kx(fun l=>kb(drop_name x l)) (fun l=>kn(drop_name x l))kr ->outcome r(set_locals(res_var(locals u) (x,old))u)k kx kb kn kr.
Proof.
destruct r as[[]|];cbn[outcome];try exact(fun H=>H);intros(l&w' &E&W&H).
all:exists(drop_name x l),w';split;[apply Yhrl;exact E|split;[exact W|exact H]].
Qed.
Lemma paid_eq n j k:YiW n(Some j)=Some k ->k=n+j.
Proof. intro H;change(Some(n+j)=Some k)in H;congruence. Qed.
Ltac pay W:=match type of W with _=Some ?k=>apply paid_eq in W;subst k end.
Ltac here W:=pay W;rewrite ?N.add_0_r.
Ltac bad E W Hx:=injection E as<- <-;here W;exact Hx.
Ltac use_ev V H H1:=match type of V with eval ?s ?e=Some ?v=>match goal with M:mapped s,E0:env_is s ?l,W0:YNT s ?w|- _=>pose proof(Yhrs s l w M E0 W0 e _ v H V)as H1;cbn beta in H1 end end.
Definition rest_ok(R:rest):=forall p(s:state 64 F)e0 w a kx kb kn kr,mapped s ->env_is s e0 ->YNT s w ->R p e0 w a kx kb kn kr ->forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YF p s=Some k ->outcome r t(a+k)kx kb kn kr.
Theorem vc_sound T R:specs_ok T ->rest_ok R ->rest_ok(vc T R).
Proof.
intros Ts Rs;unfold rest_ok;fix IH 1;intros p s e0 w a kx kb kn kr M E0 W0 H r t k E Nt W.
destruct p as[|x sh e p|vk x e|x op es|d e|d e|d e|p q|e p q|e p| | |kind f args|x sh f args p|f e1 e2 e3 e4|x e|e|op vk x e|op d e| |n1 n2];cbn[vc]in H;cbv zeta in H;unfold after in H;try rewrite<-!Yhrg in H;try solve[destruct H].
8:exact(Rs _ _ _ _ _ _ _ _ _ M E0 W0 H r t k E Nt W).
all:rewrite YaW in W;rewrite evaluate_eqn in E;cbn[work_layer]in W;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as<- <-;here W;exists e0,w;auto.
- destruct H as[Hx H];destruct(eval s e)as[v|]eqn:V;[|bad E W Hx].
destruct(bool_decide _)eqn:Sh;[|bad E W Hx].
rewrite<-YaW in W.
change(set_locals(locals s|+ (x,v))s)with(set_var x v s)in W,E.
destruct(YaD YF p(set_var x v s))as[j J];rewrite J in W;pay W.
destruct(evaluate(p,set_var x v s))as[o u]eqn:B;injection E as<- <-.
use_ev V H H1.
apply Yhru;eapply YSV;[exact(IH p(set_var x v s) ((x,v)::e0)w _ _ _ _ _ M(Yhrj s e0 x v E0)W0 H1 o u j B Nt J)|lia].
- destruct vk;destruct H as[Hx H];destruct(eval s e)as[v|]eqn:V;try(bad E W Hx);use_ev V H H1; (destruct(is_valid_value _ _ _ _);[|bad E W Hx]);injection E as<- <-;here W;cbn[outcome set_kvar].
+exists(upd x v e0),w;split;[apply Yhrk;exact E0|split;[exact W0|exact H1]].
+exists e0,(Yhrc w x v);split;[exact E0|split;[|exact H1]].
split;[exact(proj1 W0)|intro y;cbn[set_global set_globals globals Yhrc wg];rewrite FLOOKUP_UPDATE].
destruct(YdD x y),(decide(x=y));try congruence;apply(proj2 W0).
- destruct H as[Hx H].
destruct(eval s d)as[dv|]eqn:D;[|bad E W Hx];use_ev D H H1.
destruct dv as[[c]|vs|nm fs];try(bad E W Hx);cbn[word_of]in H1.
destruct(eval s e)as[v|]eqn:V;[|bad E W Hx];use_ev V H1 H2.
destruct(mem_stores _ _ _ _)as[m|]eqn:St;[|bad E W Hx].
injection E as<- <-;here W;cbn[outcome].
destruct v as[[u]|vs|nm fs];[|exists e0,(Yhrd w m);split;[exact E0|split;[exact(Yhrm s w m W0)|exact(H2 m)]]..].
cbn[flatten mem_stores]in St;unfold mem_store in St;rewrite(proj2 M)in St;destruct(classical_dec _)as[Dm|];[|discriminate St].
injection St as<-;exists e0,(stored w c u);split;[exact E0|split;[|exact(H2 Dm)]].
split;[|exact(proj2 W0)];cbn[set_memory memory stored wm].
apply functional_extensionality;intro y;rewrite<-(proj1 W0);unfold combin.UPDATE;destruct(decide _);reflexivity.
- destruct H as[Hx H].
destruct(eval s d)as[dv|]eqn:D;[|bad E W Hx];use_ev D H H1.
destruct dv as[[c]|vs|nm fs];try(bad E W Hx);cbn[word_of]in H1.
destruct(eval s e)as[v|]eqn:V;[|bad E W Hx];use_ev V H1 H2.
destruct v as[[u]|vs|nm fs];try(bad E W Hx).
destruct(mem_store_byte _ _ _ _ _)as[m|]eqn:St;[|bad E W Hx].
assert(B:YrC c)by(unfold mem_store_byte in St;rewrite(proj2 M)in St;destruct(memory s _);destruct(classical_dec _)as[Dm|];[exact Dm|discriminate St]).
injection E as<- <-;here W;exists e0,(Yhrd w m);split;[exact E0|split;[exact(Yhrm s w m W0)|exact(H2 B m)]].
- destruct(evaluate(p,s))as[o u]eqn:A;destruct(YaD YF p s)as[j J].
assert(No:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
pose proof(IH p s e0 w _ _ _ _ _ M E0 W0 H o u j A No J)as Out.
destruct o as[o|].
+cbn beta iota in W;rewrite<-?YaW,J in W;injection E as<- <-;pay W;refine(YSV _ _ _ _ _ _ _ _(_:outcome _ _(a+YF(Seq p q)+j)_ _ _ _)_);[destruct o;exact Out|lia].
+cbn beta iota in W;rewrite<-?YaW,J in W;destruct(YaD YF q u)as[h Hh];rewrite Hh in W;pay W.
destruct Out as(l' &w' &E' &W' &H').
eapply YSV;[exact(IH q u l' w' _ _ _ _ _(YI _ _ _ _ A M)E' W' H' r t h E Nt Hh)|lia].
- destruct H as[Hx H];destruct(eval s e)as[v|]eqn:V;[|bad E W Hx].
use_ev V H H1;destruct v as[[c]|vs|nm fs];try(bad E W Hx);cbn[word_of]in H1;destruct H1 as[Go Stop].
destruct(bool_decide(c=n2w 0))eqn:Z;cbn[negb]in E,W;rewrite<-YaW in W.
+apply bool_decide_spec in Z;destruct(YaD YF q s)as[j J];rewrite J in W;pay W.
eapply YSV;[exact(IH q s e0 w _ _ _ _ _ M E0 W0(Stop Z)r t j E Nt J)|lia].
+assert(NZ:c<>n2w 0)by(intro e';apply(proj2(bool_decide_spec _))in e';congruence).
destruct(YaD YF p s)as[j J];rewrite J in W;pay W.
eapply YSV;[exact(IH p s e0 w _ _ _ _ _ M E0 W0(Go NZ)r t j E Nt J)|lia].
- injection E as<- <-;here W;exists e0,w;auto.
- unfold Yhk in W;destruct kind as[[[[k0 x]|] [h|]]|];try(destruct k0);cbn[vc]in H;cbv zeta in H;unfold after in H;try rewrite<-!Yhrg in H;try solve[destruct H];destruct H as[Hx H].
all:destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|bad E W Hx].
all:rewrite(proj1 M)in E,W;destruct(lookup_code Yi f vs)as[[body[ls ret]]|]eqn:L;[|bad E W Hx].
all:destruct(clock s=?0)eqn:C;[injection E as<- <-;contradiction|].
all:rewrite ?fix_clock_evaluate in E;destruct(evaluate(body,set_locals ls(dec_clock s)))as[o u]eqn:B.
all:assert(No:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
all:destruct(YaD YF body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
all:pose proof(call_paid T f args s e0 w _ _ vs body ls ret j o u Ts M E0 W0 H Args L B No J)as Out.
all:destruct o as[o|];[destruct o|];cbn beta iota in W;cbn beta iota in Out;try contradiction;try solve[injection E as<- <-;pay W;eapply YSV;[exact Out|lia]].
all:destruct Out as(w1&W1&Hy&Out);destruct(negb _);[injection E as<- <-;pay W;eapply YSV;[exact Hy|lia]|].
+destruct(is_valid_value _ _ _ _);injection E as<- <-;pay W;(eapply YSV;[|rewrite N.add_0_r;symmetry;apply N.add_assoc]);[|exact Hy].
exists(upd x v e0),w1;split;[apply(Yhrk(set_locals(locals s)u));exact E0|split;[exact W1|exact Out]].
+destruct(is_valid_value _ _ _ _);injection E as<- <-;pay W;(eapply YSV;[|rewrite N.add_0_r;symmetry;apply N.add_assoc]);[|exact Hy].
exists e0,(Yhrc w1 x v);split;[exact E0|split;[|exact Out]].
split;[exact(proj1 W1)|intro y;cbn[set_kvar set_global set_globals globals Yhrc wg set_locals];rewrite FLOOKUP_UPDATE].
destruct(YdD x y),(decide(x=y));try congruence;apply(proj2 W1).
+injection E as<- <-;pay W;(eapply YSV;[|rewrite N.add_0_r;symmetry;apply N.add_assoc]).
exists e0,w1;split;[exact E0|split;[exact W1|exact Out]].
+injection E as<- <-;pay W;(eapply YSV;[|rewrite N.add_0_r;symmetry;apply N.add_assoc]).
exists w1;split;[exact W1|exact Out].
- destruct H as[Hx H];unfold Yhk in W.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|bad E W Hx].
rewrite(proj1 M)in E,W;destruct(lookup_code Yi f vs)as[[body[ls ret]]|]eqn:L;[|bad E W Hx].
destruct(clock s=?0)eqn:C;[injection E as<- <-;contradiction|].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(body,set_locals ls(dec_clock s)))as[o u]eqn:B.
assert(No:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaD YF body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(call_paid T f args s e0 w _ _ vs body ls ret j o u Ts M E0 W0 H Args L B No J)as Out.
destruct o as[o|];[destruct o|];cbn beta iota in W;cbn beta iota in Out;try contradiction;try solve[injection E as<- <-;pay W;eapply YSV;[exact Out|lia]].
destruct Out as(w1&W1&Hy&Out).
destruct(bool_decide(shape_of v=sh))eqn:Sh;cbn[andb]in E,W;[|injection E as<- <-;pay W;eapply YSV;[exact Hy|lia]].
destruct(bool_decide(shape_of v=ret));[|injection E as<- <-;pay W;eapply YSV;[exact Hy|lia]].
apply bool_decide_spec in Sh;cbn beta iota in E,W;idtac.
destruct(YaD YF p(set_var x v(set_locals(locals s)u)))as[h Hh];rewrite Hh in W;pay W.
change(set_locals(locals(set_locals(locals s)u) |+ (x,v)) (set_locals(locals s)u))with(set_var x v(set_locals(locals s)u))in E.
destruct(evaluate(p,_))as[z y]eqn:Q;injection E as<- <-.
apply Yhru.
eapply YSV;[refine(Rs p(set_var x v(set_locals(locals s)u)) ((x,v)::e0)w1 _ _ _ _ _ _(Yhrj(set_locals(locals s)u)e0 x v E0)W1(Out Sh)z y h Q Nt Hh);exact(YI _ _ _ _ B M)|lia].
- pay W;rewrite N.add_0_r;destruct(FLOOKUP _ _);[destruct(eval s e);[destruct(andb _ _)|]|];injection E as<- <-;exact H.
- destruct H as[Hx H];destruct(eval s e)as[v|]eqn:V;[|bad E W Hx].
use_ev V H H1;destruct(_<=? _)%N;[|bad E W Hx].
injection E as<- <-;here W;exists w;split;[exact W0|exact H1].
- injection E as<- <-;here W;exists e0,w;auto.
Qed.
Lemma turn_sound T R e p I kx kb kn kr:specs_ok T ->rest_ok R ->(forall l w a,I l w a ->turn T R e p I l w a kx kn kr) ->forall n(s:state 64 F)a w e0,clock s=n ->mapped s ->env_is s e0 ->YNT s w ->I e0 w a ->forall r t k,evaluate(While e p,s)=(r,t) ->r<>Some TimeOut ->source_work YF(While e p)s=Some k ->outcome r t(a+k)kx kb kn kr.
Proof.
intros Ts Rs Step;induction n as[n JH]using(well_founded_induction N.lt_wf_0);intros s a w e0 Cl M E0 W0 H0 r t k E Nt W.
pose proof(Step _ _ _ H0)as[Hx H];unfold after in Hx,H;rewrite<-Yhrg in Hx,H.
rewrite YaW in W;cbn[work_layer]in W;unfold Yan in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(eval s e)as[v|]eqn:V;[|bad E W Hx].
use_ev V H H1;destruct v as[[c]|vs|nm fs];try(bad E W Hx);cbn[word_of]in H1;destruct H1 as[Go Stop].
destruct(bool_decide(c=n2w 0))eqn:Z;cbn[negb andb]in E,W.
{ apply bool_decide_spec in Z;injection E as<- <-;here W;exists e0,w;exact(conj E0(conj W0(Stop Z))). }
assert(NZ:c<>n2w 0)by(intro e';apply(proj2(bool_decide_spec _))in e';congruence).
destruct(clock s=?0)eqn:C;[injection E as<- <-;contradiction|apply N.eqb_neq in C].
cbn[negb andb]in W;destruct(evaluate(p,dec_clock s))as[o u]eqn:B.
rewrite<-YaW in W;destruct(YaD YF p(dec_clock s))as[j J];rewrite J in W.
assert(No:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
pose proof(vc_sound T R Ts Rs p(dec_clock s)e0 w _ _ _ _ _ M E0 W0(Go NZ)o u j B No J)as Out.
pose proof(evaluate_clock _ _ _ _ B)as Bound;cbn[clock dec_clock set_clock]in Bound.
pose proof(YI _ _ _ _ B(M:mapped(dec_clock s)))as Mu.
destruct(YaD YF(While e p)u)as[h Hh].
destruct o as[o|];[destruct o|];cbn[YkU]in W;cbn[outcome]in Out;try contradiction.
all:try solve[injection E as<- <-;pay W;eapply YSV;[exact Out|lia]].
destruct Out as(l' &w' &E' &W' &I').
rewrite Hh in W;pay W.
eapply YSV;[exact(JH(clock u)ltac:(lia)u _ w' l' eq_refl Mu E' W' I' r t h E Nt Hh)|lia].
Qed.
Theorem goes_sound T n:specs_ok T ->rest_ok(goes T n).
Proof.
intro Ts;induction n as[|n IH];intros p s e0 w a kx kb kn kr M E0 W0 H;[destruct H|].
destruct p;try exact(vc_sound T _ Ts IH _ s e0 w a kx kb kn kr M E0 W0 H).
destruct H as[(I&H0&Step)|(j&J&Pay&Hx&H0&Step)];[exact(turn_sound T _ e p I kx kb kn kr Ts IH Step _ s a w e0 eq_refl M E0 W0 H0)|].
intros r t k E Nt W;pose proof(Pay F s M E0 W0 r t k E Nt W)as Le.
pose proof(turn_sound T _ e p(fun l w _=>J l w) (fun _=>True) (fun _ _ _=>False)_ _ Ts IH Step _ s 0 w e0 eq_refl M E0 W0 H0 r t k E Nt W)as Out.
assert(Bd:a+k<=a+j)by lia;destruct r as[[]|];cbn[outcome]in*;try exact(Hx _ Bd);try contradiction.
- destruct Out as(? & ? &_&_& []).
- destruct Out as(w1&W1&Q);exists w1;split;[exact W1|exact(Q _ Bd)].
- destruct Out as(l1&w1&E1&W1&Q);exists l1,w1;split;[exact E1|split;[exact W1|exact(Q _ Bd)]].
Qed.
End Sound.
End QdW.
Module QhL.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qb5 QaR Qe3 QaA QbY Qap QT QN QQ Qbu QdW.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Section Contracts.
Variable F:Type.
Local Abbreviation specs_ok:=(@specs_ok F).
Local Abbreviation spec_ok:=(@spec_ok F).
  Fixpoint distinct(l:list mlstring):bool:=match l with[]=>true|x::r=>andb(forallb(fun y=>negb(YeA x y))r) (distinct r)end.
Lemma Yhrv(l:env) (f:fmap mlstring(panSem.v 64))x:forallb(fun y=>negb(YeA x y)) (map fst l)=true ->FLOOKUP(f|++l)x=FLOOKUP f x.
Proof.
revert f;induction l as[|[y v]r IH];intros f H;[reflexivity|].
cbn[map fst forallb]in H;apply andb_true_iff in H as[A B].
change(f|++ ((y,v)::r))with((f|+ (y,v)) |++r);rewrite IH,FLOOKUP_UPDATE by exact B.
destruct(YdD x y);[discriminate A|destruct(decide(y=x));congruence].
Qed.
Lemma list_env(l:env) (f:fmap mlstring(panSem.v 64))x v:distinct(map fst l)=true ->assoc x l=Some v ->FLOOKUP(f|++l)x=Some v.
Proof.
revert f;induction l as[|[y u]r IH];intros f D H;[discriminate H|].
cbn[map fst distinct]in D;apply andb_true_iff in D as[A B];cbn[assoc]in H.
change(f|++ ((y,u)::r))with((f|+ (y,u)) |++r);destruct(YdD x y)as[->|N0].
- injection H as<-;rewrite Yhrv,FLOOKUP_UPDATE by exact A;destruct(decide(y=y));congruence.
- exact(IH _ B H).
Qed.
Lemma zip_names {A B} (l:list A) (m:list B):length l=length m ->map fst(ZIP(l,m))=l.
Proof. revert m;induction l as[|x l IH];intros[|y m]H;try discriminate H;[reflexivity|cbn;f_equal;apply IH;injection H;auto]. Qed.
Theorem body_ok T n f Sp ps body sh:specs_ok T ->FLOOKUP Yi f=Some(ps,(body,sh)) ->distinct(map fst ps)=true -> (forall vs w kx kr,List.map snd ps=List.map(shape_of(a:=64))vs ->Sp vs w kx kr ->goes T n body(entry_env ps vs)w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr) ->spec_ok f Sp.
Proof.
intros Ts D Nd H ps' body' sh' D' s w vs kx kr M W L Sh S0 r t k E Nt K.
rewrite D in D';injection D' as<- <- <-.
assert(En:env_is s(entry_env ps vs)).
{ intros x v u A U;enough(Q:FLOOKUP(locals s)x=Some v)by congruence;rewrite L;apply list_env;[|exact A];unfold entry_env;rewrite zip_names;[exact Nd|].
rewrite length_map;pose proof(f_equal(@length _)Sh)as Q;rewrite !length_map in Q;exact Q. }
pose proof(goes_sound T n Ts body s _ w 0 _ _ _ _ M En W(H vs w kx kr Sh S0)r t k E Nt K)as Out;rewrite N.add_0_l in Out.
destruct r as[[]|];cbn[outcome]in Out;try exact Out;try contradiction;destruct Out as(l&w' &_&_&Q);exact Q.
Qed.
Lemma YEC(s:state 64 F):YNT s {|wm:=memory s;wg:=FLOOKUP(globals s)|}.
Proof. split;reflexivity. Qed.
Theorem goes_work T d p(s:state 64 F)l n:specs_ok T ->mapped s ->env_is s l -> (forall w,YNT s w ->goes T d p l w 0(fun k=>k<=n) (fun _ _ k=>k<=n) (fun _ _ k=>k<=n) (fun _ _ k=>k<=n)) ->Qb5.Ybr s p n.
Proof.
intros Ts M E H r t k Run Nt K.
pose proof(goes_sound T d Ts p s l _ 0 _ _ _ _ M E(YEC s) (H _(YEC s))r t k Run Nt K)as Out;rewrite N.add_0_l in Out.
destruct r as[[]|];cbn[outcome]in Out;try exact Out;try contradiction;[destruct Out as(l' &w' &_&_&Q)|destruct Out as(w' &_&Q)|destruct Out as(l' &w' &_&_&Q)];exact Q.
Qed.
  Lemma Yhrw(s:state 64 F)xs:exists vs,length vs=length xs/\env_is s(ZIP(xs,vs)).
Proof.
induction xs as[|x xs(vs&L&E)];[exists[];split;[reflexivity|apply Yhri]|].
exists((match FLOOKUP(locals s)x with Some v=>v|None=>ValWord(n2w 0)end)::vs);split;[cbn[length];congruence|].
intros y v u;change(ZIP(x::xs,_::vs))with((x,match FLOOKUP(locals s)x with Some v=>v|None=>ValWord(n2w 0)end)::ZIP(xs,vs));cbn[assoc].
destruct(YdD y x)as[->|D];[intros[= <-] ->;reflexivity|apply E].
Qed.
Theorem YqD T d p xs n:specs_ok T -> (forall vs w,length vs=length xs ->goes T d p(ZIP(xs,vs))w 0(fun k=>k<=n) (fun _ _ k=>k<=n) (fun _ _ k=>k<=n) (fun _ _ k=>k<=n)) ->@Yb9 F YF p n.
Proof.
intros Ts H s r t k M E Nt W;destruct(Yhrw s xs)as(vs&L&En).
exact(goes_work T d p s _ n Ts M En(fun w _=>H vs w L)r t k E Nt W).
Qed.
  Definition priced(n:list(panSem.v 64) ->N) (P:list(panSem.v 64) ->panSem.v 64 ->Prop):spec:=fun vs w kx kr=> (forall k,k<=n vs ->kx k) /\forall v w' k,k<=n vs ->P vs v ->kr v w' k.
Definition returns(P:list(panSem.v 64) ->panSem.v 64 ->Prop):spec:=fun vs w kx kr=>(forall k,kx k) /\forall v w' k,P vs v ->kr v w' k.
Definition Yfq(n:N):spec:=priced(fun _=>n) (fun _ _=>True).
Lemma YuY f ps body sh n:FLOOKUP Yi f=Some(ps,(body,sh)) ->@Yb9 F YF body n ->spec_ok f(Yfq n).
Proof.
intros D B ps' body' sh' D' s w vs kx kr M W L Sh[Hx Hr]r t k E Nt K;rewrite D in D';injection D' as<- <- <-.
pose proof(B s r t k M E Nt K)as Le;destruct r as[[]|];try exact(Hx k Le).
exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YEC|exact(Hr _ _ _ Le I)].
Qed.
Lemma Yhrx f n P:(forall ps body sh,FLOOKUP Yi f=Some(ps,(body,sh)) ->forall(s:state 64 F)vs,mapped s ->locals s=FEMPTY|++ZIP(map fst ps,vs) ->List.map snd ps=List.map(shape_of(a:=64))vs ->Qb5.Ybr s body(n vs)) ->spec_ok f(returns P) ->spec_ok f(priced n P).
Proof.
intros B R ps body sh D s w vs kx kr M W L Sh[Hx Hr]r t k E Nt K.
pose proof(B ps body sh D s vs M L Sh r t k E Nt K)as Le.
pose proof(R ps body sh D s w vs(fun _=>True) (fun v _ _=>P vs v)M W L Sh(conj(fun _=>I) (fun v _ _ H=>H))r t k E Nt K)as Q.
destruct r as[[]|];try exact(Hx k Le);destruct Q as(w' &W' &Pv);exists w';split;[exact W'|exact(Hr _ _ _ Le Pv)].
Qed.
End Contracts.
End QhL.
Module QcIw.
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
Import QN QT QU Qaa Qbb QfC QZ Qae Qad QaP QZh.
Import alignment.
Import Qau Qa7.
Import QN QT QU QZ Qaa Qad QQ Qae Qab Qf1 QiQ QJ QaP QZh.
Import SourceSemantics.
Import extra.
Import QiQ.
Import QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha QaBZ QaT.
Import Qeg Qms Qhi Qgq QY Qj0 Qh8.
Import Base.
Import QlW QWm QYM Q2a QaX Qay8.
Import Parameters SourceSemantics.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qay9.
  Theorem Yhry {F}(s t:state 64 F)ad tab1 ret:mapped s ->Yn s tab1 ->sourceBase<=w2n tab1 ->w2n tab1<=w2n Yy ->aligned 3 tab1 ->Ya s(strlit "ad")ad ->w2n ad+40<=w2n tab1 ->evaluate(Y7n,s)=(Some(panSem.Return ret),t) ->exists(caller fin:state 64 F)tab2 stop,YeL2 caller/\FLOOKUP(locals caller)(strlit "addr")=FLOOKUP(locals s)(strlit "addr") /\ reached Y7n s YZp caller/\evaluate(YZp,caller)=(Some(panSem.Return ret),fin) /\ Yl t=Yl fin/\mapped caller/\Ya caller(strlit "ad")ad/\Yn caller stop/\ w2n tab1+88<=w2n tab2/\w2n tab2+88<=w2n stop<=w2n Yy/\ (forall a,w2n a+8<=w2n ad ->memory caller a=memory s a) /\ YBE caller ad tab1 tab2(Build_record_table 0 32 32 4) /\ exists l1,Yj caller ad 16=Word l1/\w2n tab2+88<=w2n l1<=w2n stop/\YBE caller ad tab2 l1(Build_record_table 8 32 32 4).
Proof.
intros M H Low High Al A Old Run;rewrite ensure_fields_schedule in Run.
destruct(YeL5 s t 0 _ ad tab1 ret M H Low High Al A ltac:(lia)Old Run)as(u&fin1&tab2&P1& (Mu&Hu&Au&AdU&Space1&T1&Keep1) &Tail1&Mem&KA1).
destruct(YeL6 u fin1 8 _ ad tab2 ret Mu Hu ltac:(lia) (proj2 Space1)Au AdU ltac:(lia)ltac:(lia)Tail1)as(v&l1&P2& (Mv&Hv&Av&AdV&Space2&T2&Keep2) &Tail2&KA2).
destruct(YeL9 v fin1 ad l1 ret Mv Hv(proj2 Space2)AdV ltac:(lia)Tail2)as(caller&fin&l2&l3&d1&d2&d3&stop&HA&KA3&P3&Publish&Exit&Mc&AdC&Hc&L1&S1&L2&S2&L3&S3&Keep3&Lists).
assert(T1v:YBE v ad tab1 tab2(Build_record_table 0 32 32 4)).
{ apply(Ye2s u v ad tab1 tab2 tab2 0[8]Mu Mv T1);try lia;try solve[cbn;intuition lia].
intros a Bound Off;apply Keep2;[exact Bound|apply Off;cbn;auto]. }
assert(T1c:YBE caller ad tab1 tab2(Build_record_table 0 32 32 4)).
{ apply(Ye2s v caller ad tab1 tab2 tab2 0[16;24;32]Mv Mc T1v);try lia;try solve[cbn;intuition lia].
intros a Bound Off;apply Keep3;[lia|exact Off]. }
assert(T2c:YBE caller ad tab2 l1(Build_record_table 8 32 32 4)).
{ apply(Ye2s v caller ad tab2 l1 l1 8[16;24;32]Mv Mc T2);try lia;try solve[cbn;intuition lia];exact Keep3. }
exists caller,fin,tab2,stop;split;[exact HA|];split;[rewrite KA3,KA2,KA1;reflexivity|];split;[rewrite ensure_fields_schedule;exact(reached_trans _ _ _ _ _ _ P1(reached_trans _ _ _ _ _ _ P2 P3))|].
split;[exact Publish|split;[exact(eq_trans Mem Exit)|split;[exact Mc|split;[exact AdC|split;[exact Hc|]]]]].
assert(Cell16:Yj caller ad 16=Word l1).
{ destruct(Lists(n2w 0)ltac:(right;change(w2n(n2w 0:word 64))with 0;unfold sourceBase in*;lia))as(((_&Slot&_) &_) &_);exact Slot. }
split;[lia|split;[lia|split;[|split;[exact T1c|exists l1;split;[exact Cell16|split;[lia|exact T2c]]]]]].
intros a LowA;assert(Away:forall i,i<=32 ->a<>(ad+n2w i)%w).
{ intros i Bound Eq;rewrite Eq in LowA;rewrite Yo in LowA by(pose proof(w2n_lt tab1);lia);lia. }
rewrite Keep3,Keep2,Keep1;try reflexivity;try lia;try(apply Away;lia).
intros i[<-|[<-|[<-|[]]]];apply Away;lia.
Qed.
End QcIw.
Module QcIx.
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
Import QN QT Qaa Qbb QfC QaP Qar QZh.
Import alignment.
Import Qau QOT Qfj Qa7.
Import QjI.
Import QN QT Qaa Qab Qf1 QiQ QJ QaP Qar QZh.
Import SourceSemantics.
Import extra.
Import QjI QiQ.
Import QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha QaBZ QaT.
Import Qeg Qms Qhi Qgq Qj0 Qh8.
Import QqH.
Import QCF.
Import Base.
Import QlW QaX QCF QqH.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QbJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtO.
  Definition YRK(l:word 64)(n:N):=l=(n2w 1:word 64) /\n=24.
Definition read_segments(Q:word 64->table_instance->Prop)(b:word 64)(n:N):=exists rec q,Q rec q/\YV q b n.
Definition YyE(X:word 64->N->Prop)(Q:word 64->table_instance->Prop)(b:word 64)(n:N):=X b n \/read_segments Q b n.
Record read_tables {F}(s:state 64 F)(hp:word 64)(rows:word 64->table_instance->Prop)(X:word 64->N->Prop)(Q:word 64->table_instance->Prop):Prop:={
read_ready:forall rec q,Q rec q ->YeHA s hp q YRK;read_named:forall rec q,Q rec q ->memory s(rec+n2w 8)%w=Word(Yq q) /\exists r,rows rec r;read_total:forall rec r,rows rec r ->exists q,Q rec q;read_pairs:forall rec q rec' q',Q rec q ->Q rec' q' ->(rec=rec' /\q=q') \/Yau(YV q')q;read_outer:forall rec q,Q rec q ->Yau X q }.
  Definition Ypq {F}(X:word 64->N->Prop)(s:state 64 F)hp acc rows R out Q:=Yfi(YyE X Q)s s hp rows R out/\YjD s hp acc rows R(YyE X Q) /\read_tables s hp rows X Q.
Lemma Yhrz {F}(X Y:word 64->N->Prop)(s0 s:state 64 F)hp rows R out: (forall b n,Y b n ->X b n) ->Yfi X s0 s hp rows R out ->Yfi Y s0 s hp rows R out.
Proof.
intros Sub((G&XS&Fz) &Reg);split;[split;[exact G|split]|exact Reg].
- intros b n Yb;exact(XS b n(Sub b n Yb)).
- intros b n a Yb Ca;exact(Fz b n a(Sub b n Yb)Ca).
Qed.
Lemma Yhs0 {F}(X:word 64->N->Prop)(s0 s:state 64 F)hp rows R out:Yfi X s0 s hp rows R out ->Yfi X s s hp rows R out.
Proof. intros((G&XS&_) &Reg);split;[split;[exact G|split;[exact XS|intros b n a _ _;reflexivity]]|exact Reg]. Qed.
Lemma Yhs1 {F}(X Y:word 64->N->Prop)(s:state 64 F)hp acc rows R: (forall b n,Y b n ->X b n) ->YjD s hp acc rows R X ->YjD s hp acc rows R Y.
Proof.
intros Sub(Acc&Base&AS);split;[exact Acc|split;[exact Base|]].
apply(YeL0 s s hp hp acc _ _ _ _ AS(N.le_refl _)eq_refl eq_refl);[|intros v H;exact H|intros;reflexivity].
intros b len[Rb|[Yb|Rw]];left;[left;exact Rb|right;left;exact(Sub b len Yb)|right;right;exact Rw].
Qed.
  Lemma Yhs2 {F}(s t:state 64 F)hp stop q:YeHA s hp q YRK ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall c k a,YV q c k ->YA c k a ->memory t a=memory s a) ->YeHA t stop q YRK.
Proof.
intros(B32&Row&Apart&Owned)Le Dom Be Same.
split;[exact B32|split;[exact(YrJ t hp stop q(YeM s t hp q Row Dom Be Same)Le)|split;[exact Apart|]]].
exact(YYx s t hp q _ _ Row Dom Same Owned).
Qed.
Lemma reads_kept {F}(s t:state 64 F)hp stop rows rows' R out X Q:Yfi(YyE X Q)s s hp rows R out ->read_tables s hp rows X Q ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall rec r,rows rec r ->exists r',rows' rec r') ->(forall rec r',rows' rec r' ->exists r,rows rec r) -> (forall b n a,Yvi rows R(YyE X Q)b n ->YA b n a ->memory t a=memory s a) ->read_tables t stop rows' X Q.
Proof.
intros Inv[Ready Named Total Pairs Outer]Le Dom Be Up Down Keep;split.
- intros rec q H;apply(Yhs2 s t hp stop q(Ready rec q H)Le Dom Be).
intros c k a Seg;apply(Keep c k a);right;left;right;exists rec,q;auto.
- intros rec q H;destruct(Named rec q H)as(Cell&r&Hr);split;[|exact(Up rec r Hr)].
rewrite<-Cell;apply(Keep rec 24);[right;right;exists rec,r;split;[exact Hr|right;split;reflexivity]|].
destruct(YeLD _ _ _ _ _ _ _ Inv rec 24(or_intror(or_intror(ex_intro _ rec(ex_intro _ r(conj Hr(or_intror(conj eq_refl eq_refl))))))))as(_&_&B).
unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros rec r' H;destruct(Down rec r' H)as(r&Hr);exact(Total rec r Hr).
- exact Pairs.
- exact Outer.
Qed.
End QcIx.
Module QcIy.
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
Import QN QT QU Qaa QaD Qt7 Qbb QfC QZ Qag Qae Qad QaP Qar Q0H QZh.
Import alignment.
Import Qau QOT Qa7.
Import Qbc Qca.
Import QjI.
Import QN QT QU QZ Qaa Qad QQ Qae Qab Qax QaD Qf1 QiQ QJ QaP Qar Qct QwM Q0j QHP Qt7 QZh Q26.
Import SourceSemantics.
Import extra.
Import QjI QHP QiQ QaD Qt7 Q0j QwM.
Import QaxA.
Import QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha QaBZ QaT.
Import Qeg Qms Qhi Qgq Qj0 Qh8 Qay7 QTz.
Import QqH.
Import QCF.
Import Base.
Import QlW QWm QYM QaX QCF QqH Qay7.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import QuH Qew QEf ProtectedGlobal.
Import QbJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtO QrE QcIw QcIx.
Lemma YKr {F}(X:word 64->N->Prop)(s t:state 64 F)hp acc rows R out Q:Yl t=Yl s ->Ypq X s hp acc rows R out Q ->Ypq X t hp acc rows R out Q.
Proof.
intros E(I&A& [Ready Named Total Pairs Outer]).
assert(Mt:memory t=memory s)by exact(f_equal(fun q:state 64 F=>memory q)E).
assert(Dt:memaddrs t=memaddrs s)by exact(f_equal(fun q:state 64 F=>memaddrs q)E).
assert(Bt:be t=be s)by exact(f_equal(fun q:state 64 F=>be q)E).
split;[|split].
- exact(Yhs0 _ s t hp rows R out(Ypp _ s s t hp rows R out E I)).
- change(YjD(Yl t)hp acc rows R(YyE X Q));rewrite E;exact A.
- split;[| |exact Total|exact Pairs|exact Outer].
+intros rec q H;apply(Yhs2 s t hp hp q(Ready rec q H)(N.le_refl _)Dt Bt);intros;now rewrite Mt.
+intros rec q H;rewrite Mt;exact(Named rec q H).
Qed.
  Theorem Yhs3 {F}(X:word 64->N->Prop)(s t:state 64 F)heap acc rows R out Q key ptr:Ypq X s heap acc rows R out Q ->mapped s ->Ya s(strlit "addr")key -> (forall a,YcJ key 20 a ->exists b n,X b n/\YA b n a) ->w2n key+20<=dimword 64 ->evaluate(YIk,s)=(Some(panSem.Return(ValWord ptr)),t) ->exists heap' rows' Q',w2n heap<=w2n heap' /\YFN rows' ptr/\Ypq X t heap' acc rows' R out Q' /\ (forall p r,rows' p r ->rows p r \/exists l,p=ptr/\ptr=heap/\Yj t ptr 16=Word l/\forall c k,YV r c k ->w2n ptr+40<=w2n c/\w2n c+k<=w2n l) /\ (forall p r,Q' p r ->Q p r \/exists l,p=ptr/\ptr=heap/\Yj t ptr 16=Word l/\forall c k,YV r c k ->w2n ptr+40<=w2n c/\w2n c+k<=w2n l) /\ forall b n a,X b n ->YA b n a ->memory t a=memory s a.
Proof.
intros(Inv&AI&Rt)M K Qk Fit Run;pose proof AI as(Acc&Base&AS);set(W:=YyE X Q)in*.
pose proof Inv as(G&Reg);pose proof Reg as(Below&Data&Disj&Formed&Ro&Hp&Al&Limit).
pose proof(YeLE s heap acc _ _ AS)as AccB.
destruct(Below out 96 Ro)as(O1&_&O3).
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&u&Args&Look&CallA&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of CallA with evaluate(_,?en)=_=>destruct(YdU en z(n2w 40)val(proj1 M)eq_refl CallA)as(p&Ptr&Grow&Lim2& -> &Mem&Gz)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in Ptr;pose proof Hp as Hp';unfold Yn in Hp';rewrite Hp' in Ptr;injection Ptr as<-.
set(tab1:=Yac heap(n2w 40))in*.
specialize(Grow Limit);change(w2n heap+40<=w2n tab1)in Grow.
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Me:mapped entry)by exact(YI _ _ _ _ CallA M).
assert(He:Yn entry tab1)by(change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord tab1));rewrite Gz,FLOOKUP_UPDATE;reflexivity).
assert(Te:FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord acc))by(change(FLOOKUP(globals z)(strlit "bal_accounts")=Some(ValWord acc));rewrite Gz,FLOOKUP_UPDATE;exact Acc).
assert(Ke:FLOOKUP(locals entry)(strlit "addr")=Some(ValWord key))by(unfold entry;rewrite YmM by discriminate;exact K).
destruct(evaluate_invariants _ _ _ _ CallA)as(DomZ&_&BeZ&_).
destruct(Yhry entry u heap tab1 _ Me He ltac:(unfold sourceBase in*;lia)Lim2 ltac:(apply aligned_align)(YaT _ _ _)Grow Tail)as(caller&fin&tab2&stop&HA&KA&At&Pub&FrU&Mc&AdC&Hc&Bd1& (Bd8&Bd9) &Before&T1&l1&C16&L1&T2).
assert(Kc:FLOOKUP(locals caller)(strlit "addr")=Some(ValWord key))by(rewrite KA;exact Ke).
destruct accounts_key_preserved as(Entries&Good).
assert(Ac:FLOOKUP(globals caller)(strlit "bal_accounts")=Some(ValWord acc))by(rewrite(proj2(Yaj _ _ Entries _ _ _ _(proj1 Me)Good At));exact Te).
assert(DomC:memaddrs caller=memaddrs s)by(rewrite(proj2 Mc);exact(eq_sym(proj2 M))).
assert(BeC:be caller=be s)by(rewrite(reached_byte_order _ _ _ _ At);change(be z=be s);exact BeZ).
assert(MemKeep:forall a,w2n a+8<=w2n heap ->memory caller a=memory s a).
{ intros a Ba;rewrite(Before a Ba);change(memory z a=memory s a);rewrite Mem;reflexivity. }
pose proof(YeKi W s s caller heap heap rows R R G(N.le_refl _)DomC BeC(fun a _ B=>MemKeep a B)(fun b l H=>or_introl H)(fun l H=>H))as G1.
destruct T1 as((Dom0&Cell0) &T88&Empty1).
destruct(YeKe caller tab2 tab1 R YA5 ltac:(unfold sourceBase in*;lia)Empty1 ltac:(intros b0 n0 Rb;destruct(Below b0 n0 Rb);lia))as(ks&ns&ord&half&St0&Segs).
set(rn:=fresh_row tab1 ks ns ord half)in*.
assert(High1:forall c k,YV rn c k ->w2n c+k<=w2n tab2)by(intros c k Seg;exact(Yjf caller tab2 rn c k(proj1(proj2 St0))Seg)).
assert(St:YeHA caller stop rn R)by(destruct St0 as(B&Rw&Rest);exact(conj B(conj(YrJ caller tab2 stop rn Rw ltac:(lia))Rest))).
assert(Cell:memory caller heap=Word(Yq rn)).
{ unfold Yj in Cell0;rewrite(proj1 WORD_ADD_0)in Cell0;exact Cell0. }
assert(DomH:memaddrs caller heap)by(rewrite(proj1 WORD_ADD_0)in Dom0;exact Dom0).
pose proof(YeLB W s caller heap stop rows R heap rn G1(N.le_refl _)ltac:(lia)ltac:(change(w2n heap+40<=w2n tab1);lia)ltac:(lia)Cell DomH St ltac:(intros b0 n0 Rb;destruct(Below b0 n0 Rb);right;lia)Segs ltac:(intros b0 n0 Rb;exact(proj2(proj2(Below b0 n0 Rb))))ltac:(lia))as G2.
set(rows':=fun rec q=>rows rec q \/(rec=heap/\q=rn))in*.
pose proof(HA stop Hc)as AlC.
assert(RegC:Y8K caller stop R out).
{ apply(regions_kept s caller heap stop R out Reg Hc AlC ltac:(lia)).
intros b0 n0 a0 Rb Ca;apply MemKeep;destruct(Below b0 n0 Rb);unfold YA in Ca;lia. }
assert(InvC:Yfi W s caller stop rows' R out)by exact(conj G2 RegC).
destruct Rt as[Ready Named Total Pairs Outer].
destruct T2 as((Dom2t&Cell2) &_&Empty2).
destruct(YeKe caller l1 tab2 YRK YA5 ltac:(unfold sourceBase in*;lia)Empty2 ltac:(intros b0 n0(-> & ->);change(w2n(n2w 1:word 64))with 1;unfold sourceBase in*;lia))as(ks2&ns2&ord2&half2&St2l&Segs2).
set(qn:=fresh_row tab2 ks2 ns2 ord2 half2)in*.
assert(HighQ:forall c k,YV qn c k ->w2n c+k<=w2n l1)by(intros c k Seg;exact(Yjf caller l1 qn c k(proj1(proj2 St2l))Seg)).
assert(St2:YeHA caller stop qn YRK)by(destruct St2l as(B&Rw&Rest);exact(conj B(conj(YrJ caller l1 stop qn Rw ltac:(lia))Rest))).
set(Q':=fun rec q=>Q rec q \/(rec=heap/\q=qn)).
assert(Lows:forall rec q,Q rec q ->forall c k,YV q c k ->w2n c+k<=w2n heap)by(intros rec q H c k Seg;exact(Yjf s heap q c k(proj1(proj2(Ready rec q H)))Seg)).
assert(QnB:forall c k,YV qn c k ->88<=w2n c/\24<=k/\w2n c+k<=w2n stop)by(intros c k Seg;exact(YC5 caller stop qn c k(proj1(proj2 St2))Seg)).
assert(XB:forall b n,X b n ->w2n b+n<=w2n heap).
{ intros b n Xb;destruct(YeLD W s s heap rows R out Inv b n(or_intror(or_introl(or_introl Xb))))as(_&_&B3);exact B3. }
assert(OldRow:forall rec r,rows rec r ->w2n rec+24<=w2n heap/\forall c k,YV r c k ->w2n c+k<=w2n heap).
{ intros rec r H;destruct(proj1(proj1(proj1 Inv))rec r H)as(_&_& (_&Rw&_) &_&_&B2);split;[exact B2|].
intros c k Seg;exact(Yjf s heap r c k Rw Seg). }
assert(Wide:YeLK stop rows' R(YV qn)).
{ intros b n Seg;destruct(QnB b n Seg)as(B1&B2&B3);pose proof(Segs2 b n Seg)as Hi;split;[exact B1|split;[exact B2|split;[exact B3|split]]].
- intros b' n' Rb;destruct(Below b' n' Rb);right;lia.
- intros rec r[H|(-> & ->)].
+destruct(OldRow rec r H)as(O4&O5);split;[intros c k Sr;pose proof(O5 c k Sr);right;lia|right;lia].
+split;[intros c k Sr;pose proof(High1 c k Sr);right;lia|right;lia]. }
set(W':=YyE X Q').
assert(Sub:forall b n,W' b n ->W b n \/YV qn b n).
{ intros b n[Xb|(rec&q& [H|(-> & ->)] &Seg)];[left;left;exact Xb|left;right;exists rec,q;auto|right;exact Seg]. }
assert(InvC':Yfi W' caller caller stop rows' R out)by exact(Yhrz _ W' caller caller stop rows' R out Sub(YeLL W(YV qn)s caller stop rows' R out InvC Wide)).
assert(ASc:YY0 caller stop acc(Yvi rows' R W')(YFN rows')).
{ apply(YeL0 s caller heap stop acc _ _ _ _ AS ltac:(lia)DomC BeC);[|intros v(r&H);exists r;left;exact H|exact MemKeep].
intros b0 n0[Rb|[Wb|(rec&r& [H|(-> & ->)] & [Seg|(-> & ->)])]].
- left;left;exact Rb.
- destruct(Sub b0 n0 Wb)as[Wo|Seg];[left;right;left;exact Wo|right;pose proof(Segs2 b0 n0 Seg);lia].
- left;right;right;exists rec,r;split;[exact H|left;exact Seg].
- left;right;right;exists rec,r;split;[exact H|right;split;reflexivity].
- right;pose proof(Segs b0 n0 Seg)as Hs;lia.
- right;lia. }
assert(RtC:read_tables caller stop rows' X Q').
{ split.
- intros rec q[H|(-> & ->)];[|exact St2].
apply(Yhs2 s caller heap stop q(Ready rec q H)ltac:(lia)DomC BeC).
intros c k a Seg Ca;apply MemKeep;pose proof(Lows rec q H c k Seg);unfold YA in Ca;lia.
- intros rec q[H|(-> & ->)].
+destruct(Named rec q H)as(Cn&r&Hr);split;[|exists r;left;exact Hr].
rewrite<-Cn;apply MemKeep;destruct(OldRow rec r Hr)as(O4&_);rewrite Yo by(pose proof(w2n_lt heap);lia);lia.
+split;[exact Cell2|exists rn;right;split;reflexivity].
- intros rec r[H|(-> & ->)];[destruct(Total rec r H)as(q&Hq);exists q;left;exact Hq|exists qn;right;split;reflexivity].
- intros rec q rec' q'[H|(-> & ->)][H'|(-> & ->)].
+exact(Pairs rec q rec' q' H H').
+right;intros b n c k Sb Sc;pose proof(Segs2 b n Sb);pose proof(Lows rec q H c k Sc);right;lia.
+right;intros b n c k Sb Sc;pose proof(Segs2 c k Sc);pose proof(Lows rec' q' H' b n Sb);left;lia.
+left;split;reflexivity.
- intros rec q[H|(-> & ->)];[exact(Outer rec q H)|].
intros b n c k Xb Sc;pose proof(Segs2 c k Sc);pose proof(XB b n Xb);left;lia. }
unfold YZp in Pub.
destruct(YaE(Call(Some(None,None))(strlit "htab_set")_)_ _ _ _ eq_refl Pub)as(mid&CallP&Back).
destruct(call_none _ _ _ _ CallP)as(b2&ls2&rt2&v2&z2&EntryP&BodyP& ->).
pose proof EntryP as(vs2&Args2&Look2&_).
change(extra.OPT_MMAP(eval caller)[Var Global(strlit "bal_accounts");Var Local(strlit "addr");Var Local(strlit "ad")]=Some vs2)in Args2.
cbn[extra.OPT_MMAP eval]in Args2;rewrite Ac,Kc,AdC in Args2;injection Args2 as<-.
unfold lookup_code in Look2;rewrite(proj1 Mc),YeHY in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- _|discriminate Look2].
lazymatch type of BodyP with evaluate(_,?x)=_=>set(en2:=x)in*end.
destruct(YeL1 en2 z2 stop acc(Yvi rows' R W')(YFN rows')key heap v2 ASc(YeLD W' caller caller stop rows' R out InvC')ltac:(intros a0 Qa;destruct(Qk a0 Qa)as(b0&n0&Xb&Ca);exists b0,n0;split;[right;left;left;exact Xb|exact Ca])Fit Hc AlC Bd9 ltac:(lia)Mc eq_refl eq_refl eq_refl ltac:(exists rn;right;split;reflexivity)BodyP)as(stop2&Ht2&At2&Bound2&AS2&Keep2).
destruct(evaluate_invariants _ _ _ _ BodyP)as(Dom2&_&Be2&_).
pose proof(return_var _ _ _ _ Back)as Rv;cbn[set_locals locals]in Rv;rewrite AdC in Rv;injection Rv as<-.
pose proof(Yap(strlit "bal_accounts")YhK Entries(Yh guestFn_htab_set,en2)(proj1 Mc)setter_keeps_accounts _ _ BodyP)as GA.
assert(Fz:Yl(set_locals(locals caller)z2)=Yl z2)by reflexivity.
assert(Fin:Yl u=Yl z2)by(rewrite FrU,(return_state _ _ _ _ Back);reflexivity).
assert(MemU:memory u=memory z2)by exact(f_equal(fun q:state 64 F=>memory q)Fin).
assert(RdyZ:Ypq X z2 stop2 acc rows' R out Q').
{ split;[|split].
- apply(Yhs0 W' caller).
split;[exact(YeLC W' caller caller z2 stop stop2 rows' R(proj1 InvC')ltac:(lia)Dom2 Be2 Keep2)|].
apply(regions_kept caller z2 stop stop2 R out RegC Ht2 At2 ltac:(lia)).
intros b0 n0 a0 Rb Ca;exact(Keep2 b0 n0 a0(or_introl Rb)Ca).
- split;[rewrite GA;exact Ac|split;[exact Base|exact AS2]].
- refine(reads_kept caller z2 stop stop2 rows' rows' R out X Q' InvC' RtC ltac:(lia)Dom2 Be2 _ _ Keep2);intros rec r H;exists r;exact H. }
assert(C16t:Yj z2 heap 16=Word l1).
{ refine(eq_trans(Keep2 heap 24(heap+n2w 16)%w(or_intror(or_intror(ex_intro _ heap(ex_intro _ rn(conj(or_intror(conj eq_refl eq_refl))(or_intror(conj eq_refl eq_refl)))))))_)C16).
unfold YA;rewrite Yo by(pose proof(w2n_lt tab1);lia);lia. }
assert(C16u:Yj u heap 16=Word l1)by(unfold Yj;rewrite MemU;exact C16t).
exists stop2,rows',Q';split;[lia|split;[exists rn;right;split;reflexivity|split;[|split;[|split]]]].
- refine(YKr X z2 _ stop2 acc rows' R out Q' _ RdyZ).
transitivity(Yl u);[reflexivity|exact Fin].
- intros p r[H|(-> & ->)];[left;exact H|right;exists l1;split;[reflexivity|split;[reflexivity|split;[exact C16u|]]]].
intros c k Seg;pose proof(Segs c k Seg);pose proof(High1 c k Seg);lia.
- intros p r[H|(-> & ->)];[left;exact H|right;exists l1;split;[reflexivity|split;[reflexivity|split;[exact C16u|]]]].
intros c k Seg;pose proof(Segs2 c k Seg);pose proof(HighQ c k Seg);lia.
- intros b n a Xb Ca;change(memory u a=memory s a);rewrite MemU,(Keep2 b n a(or_intror(or_introl(or_introl Xb)))Ca).
apply MemKeep;pose proof(XB b n Xb);unfold YA in Ca;lia.
Qed.
  Theorem Yhs4 {F}(X:word 64->N->Prop)(s t:state 64 F)heap acc rows R out Q key ptr:Ypq X s heap acc rows R out Q ->mapped s ->Ya s(strlit "addr")key -> (forall a,YcJ key 20 a ->exists b n,X b n/\YA b n a) ->w2n key+20<=dimword 64 ->evaluate(Yh guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->exists heap' rows' Q',w2n heap<=w2n heap' /\YFN rows' ptr/\Ypq X t heap' acc rows' R out Q' /\ (forall p r,rows' p r ->rows p r \/exists l,p=ptr/\ptr=heap/\Yj t ptr 16=Word l/\forall c k,YV r c k ->w2n ptr+40<=w2n c/\w2n c+k<=w2n l) /\ (forall p r,Q' p r ->Q p r \/exists l,p=ptr/\ptr=heap/\Yj t ptr 16=Word l/\forall c k,YV r c k ->w2n ptr+40<=w2n c/\w2n c+k<=w2n l) /\ forall b n a,X b n ->YA b n a ->memory t a=memory s a.
Proof.
intros Rd M K Qk Fit Run;pose proof Rd as(Inv&AI&_).
pose proof AI as(Acc&Base&AS).
rewrite ensure_body_exact in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z1&u&Args&Look&Get&Tail& ->).
change(extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Acc,K in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),get_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Cen:code en=Yi)by exact(proj1 M).
assert(Te:Ya en(strlit "t")acc)by reflexivity.
assert(Ke:Ya en(strlit "key")key)by reflexivity.
pose proof(YeLH s heap acc rows R(YyE X Q)AS)as Outer.
pose proof(YwX en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "m")val(set_locals(locals s)z1))in*.
assert(F1:Yl s1=Yl s)by(transitivity(Yl z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(Yl s1));rewrite F1;exact M).
assert(R1:Ypq X s1 heap acc rows R out Q)by exact(YKr X s s1 heap acc rows R out Q F1 Rd).
assert(Mm1:memory s1=memory s)by exact(f_equal(fun q:state 64 F=>memory q)F1).
assert(Ms:FLOOKUP(locals s1)(strlit "m")=Some val)by(unfold s1;apply YsC).
assert(K1:Ya s1(strlit "addr")key)by(unfold Ya,s1;rewrite YmM by discriminate;exact K).
clearbody s1.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(?g,s1)]=>set(guard:=g)in Tail end.
destruct(evaluate(guard,s1))as[[res|]u1]eqn:Gd in Tail.
- injection Tail as Eres Eu;subst u1 res.
unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(YMw en z1 val Get)as[Missing|(st&v&_&_&Hit)].
{ assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ms,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;discriminate Gd. }
assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ms,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
pose proof(YeLG _ _ _ _ Gd)as Ev;cbn[eval]in Ev;rewrite Ms,Hit in Ev;cbn in Ev;injection Ev as ->.
rewrite Hit in Get.
pose proof(YOr en z1 acc key ptr _ Cen Te Ke Outer Get)as Own.
pose proof(YeHd _ _ _ _ Gd)as Fu.
exists heap,rows,Q;split;[lia|split;[exact Own|split;[|split;[intros p r H;left;exact H|split;[intros p r H;left;exact H|]]]]].
+refine(YKr X s1 _ heap acc rows R out Q _ R1);lazymatch type of Fu with Yl ?w=_=>transitivity(Yl w);[reflexivity|exact Fu]end.
+intros b0 n0 a0 _ _;rewrite<-Mm1;lazymatch type of Fu with Yl ?w=_=>change(memory w a0=memory s1 a0)end.
exact(f_equal(fun q:state 64 F=>memory q a0)Fu).
- unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(YMw en z1 val Get)as[Missing|(st&v&_&_&Hit)].
2:{ assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ms,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
exact(False_ind _(YeHc _ _ _ Gd)). }
assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ms,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as<-.
destruct(Yhs3 X s1 u heap acc rows R out Q key ptr R1 M1 K1 Qk Fit Tail)as(heap' &rows' &Q' &Le&Own&R2&Cr&Cq&Keep).
exists heap',rows',Q';split;[exact Le|split;[exact Own|split;[|split;[exact Cr|split;[exact Cq|]]]]].
+refine(YKr X u _ heap' acc rows' R out Q' _ R2);reflexivity.
+intros b0 n0 a0 Xb Ca;change(memory u a0=memory s a0);rewrite(Keep b0 n0 a0 Xb Ca),Mm1;reflexivity.
Qed.
End QcIy.
Module QcIz.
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
Import QN QT QU Qaa Qbb QfC Qag Qae Qad QaP Qar QZh.
Import alignment.
Import Qau QOT Qa7.
Import Qjj QFU.
Import QjI.
Import QN QT QU Qaa Qad QQ Qae Qab Qf1 QiQ QJ QaP Qar Qct QZh.
Import SourceSemantics.
Import extra.
Import QjI QiQ.
Import QrW Qjc QtC.
Import Q99.
Import QhS Qa6 Qao Qgv QdP Q7O QqB Q6y Q8m QCU QXi Qha QaBZ Qon Qawz QaT.
Import Qeg Qms Qhi Qgq Qj0 Qnm Qh8 QTz.
Import QqH.
Import Base.
Import QlW QaX QqH.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qew QEf ProtectedGlobal.
Import QbJ QtO.
Import QaN QaI Qfp Qom QrT QrE QfA.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Import QcIx.
  Lemma Yhs5 {F}(X:word 64->N->Prop)(s:state 64 F)heap r(V:word 64->N->Prop)key:YeHA s heap r V ->(forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n heap) ->Yau X r ->w2n heap<=w2n Yy -> (forall a,YcJ key 32 a ->exists b n,X b n/\YA b n a) ->YpJ(Yq r)heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r)) (Yc9(table_arrays_at r))(Qau.table_stride r)key 32.
Proof.
intros(B32&Row&_&_)XS Rw Limit Q.
pose proof Row as((_&_&Wide& (_&Aks&_&_&End&pos&next&live&slots&Lay&_)) &_).
pose proof Lay as((TR&NR&OR) &KF&KN&_).
pose proof(w2n_lt Yy)as HL;change(dimword 64)with 18446744073709551616 in HL;change(w2n Yy)with 2952790016 in OR,Limit.
assert(Cell:forall a,YcJ key 32 a ->w2n a+8<=w2n heap/\forall c k,YV r c k ->Ywp a c k).
{ intros a Qa;destruct(Q a Qa)as(b&n&Xb&Ca);destruct(XS b n Xb)as(B1&B2&B3);pose proof(fun c k Seg=>Rw b n c k Xb Seg)as Sg.
split;[unfold YA in Ca;lia|intros c k Seg;pose proof(Sg c k Seg)as Ap;unfold YU,YA,Ywp in*;lia]. }
apply aligned_iff in Aks.
assert(Q0:YcJ key 32(byte_align(byte_offset key 0)))by(exists 0;split;[lia|reflexivity]).
assert(W0:w2n(byte_align(byte_offset key 0))=w2n key/8*8).
{ unfold byte_align;rewrite w2n_align,YzU by(pose proof(w2n_lt key);lia);rewrite N.add_0_r;reflexivity. }
destruct(Cell _ Q0)as(K8&_);rewrite W0 in K8.
assert(Kd:w2n key<w2n key/8*8+8)by(pose proof(N.div_mod(w2n key)8 ltac:(lia));pose proof(N.mod_lt(w2n key)8 ltac:(lia));lia).
assert(Fit:w2n key+32<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Wj:forall j,j<32 ->w2n(byte_align(byte_offset key j))=(w2n key+j)/8*8)by(intros j J;exact(Yov key 32 j Fit J)).
assert(Top:w2n key+32<=w2n heap).
{ assert(Q31:YcJ key 32(byte_align(byte_offset key 31)))by(exists 31;split;[lia|reflexivity]).
destruct(Cell _ Q31)as(T8&_);rewrite Wj in T8 by lia.
pose proof(N.div_mod(w2n key+31)8 ltac:(lia));pose proof(N.mod_lt(w2n key+31)8 ltac:(lia));lia. }
split;[intros a Qa;destruct(Cell a Qa)as(A8&Out);split;[exact A8|exact(Out _ 88(or_introl(conj eq_refl eq_refl)))]|split;[exact Top|split]].
- set(len:=(Yc9(table_arrays_at r)+1)*Qau.table_stride r)in*.
set(ks:=array_keys(table_arrays_at r))in*.
change(w2n ks mod 2^3=0)in Aks;change(2^3)with 8 in Aks.
assert(Lm:len mod 8=0).
{ unfold len,Qau.table_stride;rewrite N.mul_comm,<-N.mul_assoc,N.mul_comm,N.Div0.mod_mul;reflexivity. }
assert(Lp:0<len)by(unfold len;unfold Qau.table_stride in*;nia).
destruct(classical_dec(w2n key+32<=w2n ks \/w2n ks+len<=w2n key))as[Ok|Bad];[exact Ok|exfalso].
destruct(N.le_gt_cases(w2n ks)(w2n key))as[Lo|Hi].
+destruct(Cell _ Q0)as(_&Out);pose proof(Out ks len(or_intror(or_introl(conj eq_refl eq_refl))))as O;unfold Ywp in O.
rewrite W0 in O.
pose proof(N.div_mod(w2n key)8 ltac:(lia));pose proof(N.mod_lt(w2n key)8 ltac:(lia)).
pose proof(N.div_mod(w2n ks)8 ltac:(lia));pose proof(N.div_mod len 8 ltac:(lia)).
assert(D1:w2n ks/8<=w2n key/8)by(apply N.Div0.div_le_mono;lia).
assert(D3:(w2n ks+len)/8=w2n ks/8+len/8).
{ replace(w2n ks+len)with((w2n ks/8+len/8)*8)by lia;rewrite N.div_mul by lia;reflexivity. }
lia.
+set(j:=w2n ks-w2n key).
assert(J:j<32)by(unfold j;lia).
assert(Wq:YcJ key 32(byte_align(byte_offset key j)))by(exists j;split;[exact J|reflexivity]).
destruct(Cell _ Wq)as(_&Out);pose proof(Out ks len(or_intror(or_introl(conj eq_refl eq_refl))))as O;unfold Ywp in O.
rewrite Wj in O by exact J;unfold j in O.
replace(w2n key+(w2n ks-w2n key))with(w2n ks)in O by lia.
pose proof(N.div_mod(w2n ks)8 ltac:(lia));lia.
- intros a Qa;destruct(Cell a Qa)as(_&Out).
split;[exact(Out _ 88(or_introl(conj eq_refl eq_refl)))|split;[exact(Out _ _(or_intror(or_introl(conj eq_refl eq_refl))))|split;[exact(Out _ _(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))|exact(Out _ _(or_intror(or_intror(or_intror(conj eq_refl eq_refl)))))]]].
Qed.
  Theorem Yhs6 {F}(X:word 64->N->Prop)(s t:state 64 F)hp acc rows R out Q rec q slot ret:Ypq X s hp acc rows R out Q ->Q rec q ->mapped s ->Ya s(strlit "t")(Yq q) ->Ya s(strlit "key")slot ->FLOOKUP(locals s)(strlit "value")=Some(ValWord(n2w 1)) -> (forall a,YcJ slot 32 a ->exists b n,X b n/\YA b n a) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop Q',w2n hp<=w2n stop/\Ypq X t stop acc rows R out Q' /\ (forall p r,Q' p r ->forall c k,YV r c k ->(exists old,Q p old/\YV old c k) \/w2n hp<=w2n c) /\ (forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->(forall c k,YV q c k ->YU b len c k) ->YA b len x ->memory t x=memory s x) /\ forall b n a,X b n ->YA b n a ->memory t a=memory s a.
Proof.
intros(Inv&AI&Rt)Hq M T K V QS Run.
pose proof Rt as[Ready Named Total Pairs Outer].
pose proof Inv as(G&Reg);pose proof G as(Gr&XS&_);pose proof Reg as(Below&_&_&_&_&Hp&Al&Limit).
pose proof(Ready rec q Hq)as St;pose proof St as(B32&Row&ApV&Owned).
assert(XB:forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp)by(intros b n Xb;destruct(XS b n(or_introl Xb))as(B1&B2&B3&_);auto).
pose proof(Yhs5 X s hp q YRK slot St XB(Outer rec q Hq)Limit QS)as Rel.
rewrite<-B32 in Rel,Owned.
destruct(YeI6 s t hp q slot(n2w 1)ret(fun l=>YRK l 24)Row Hp Al Limit Rel M T K V(conj eq_refl eq_refl)Owned Run)as(Rows' &Out').
pose proof(Yk7 s t hp q slot(n2w 1)ret(proj1 Row)Hp Limit M T K V Run)as Frame0.
assert(Frame:forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->(forall c k,YV q c k ->YU b len c k) ->YA b len x ->memory t x=memory s x).
{ intros b len x B1 B2 B3 Ap Cx;refine(Frame0 b len x B1 B2 B3 _ Cx).
refine(proj1(YfH(fun b0 n0=>b0=b/\n0=len)q)_ b len(conj eq_refl eq_refl)).
intros b0 n0 c k(-> & ->)Seg;exact(Ap c k Seg). }
destruct(YHv(w2n hp)s t _ M(ex_intro _ hp(conj Hp(conj(N.le_refl _)Limit)))Run Logic.I)as(stop&H&Grows&Fits).
destruct(Y0r s t _ M(ex_intro _ hp(conj Hp Al))Run Logic.I)as(h&P&Ah).
rewrite H in P;injection P as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(New:exists r1,Yq r1=Yq q/\YeHA t stop r1 YRK/\ forall c k,YV r1 c k ->YV q c k \/w2n hp<=w2n c).
{ destruct Rows' as[Same|(nodes&order&stop' &H' &_&Grown)].
- exists q;split;[reflexivity|split;[|intros c k S;left;exact S]].
split;[exact B32|split;[exact(YrJ t hp stop q Same Grows)|split;[exact ApV|rewrite<-B32;exact Out']]].
- unfold Yn in H';rewrite H in H';injection H' as<-.
set(r1:=QtC.relocated_row q hp nodes order)in*.
pose proof Grown as((_&_&_& (_&_&_&_&_&pos' &nx&lv&sl&Lay' &_)) &_).
unfold r1,QtC.relocated_row in Lay';cbn[table_arrays_at array_keys array_nodes array_order Yq]in Lay'.
pose proof Lay' as((_&NR&_) &_&KN&_).
assert(Segs:forall c k,YV r1 c k ->YV q c k \/w2n hp<=w2n c).
{ intros c k Seg;unfold YV,YIS,Yth,r1,QtC.relocated_row in Seg;cbn[table_arrays_at array_keys array_nodes array_order Yq]in Seg.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;left;split;reflexivity|right;lia|right;lia|right;lia]. }
exists r1;split;[reflexivity|split;[|exact Segs]].
split;[exact B32|split;[exact Grown|split;[|rewrite<-B32;exact Out']]].
intros b n c k(-> & ->)Seg;left;change(w2n(n2w 1:word 64))with 1.
destruct(YC5 t stop r1 c k Grown Seg)as(C1&_);lia. }
clear Rows' Out';destruct New as(r1&Addr&St1&Segs).
assert(SegB:forall c k,YV r1 c k ->88<=w2n c/\24<=k/\w2n c+k<=w2n stop)by(intros c k Seg;exact(YC5 t stop r1 c k(proj1(proj2 St1))Seg)).
assert(QX:forall c k,YV q c k ->YyE X Q c k)by(intros c k Seg;right;exists rec,q;auto).
set(Q0:=fun rec' q'=>rec'<>rec/\Q rec' q').
set(Q':=Y59 Q rec r1).
set(W0:=YyE X Q0).
assert(ApQ0:forall b n c k,W0 b n ->YV q c k ->YU b n c k).
{ intros b n c k[Xb|(rec' &q' & (Ne&Hq') &Seg')]Seg;[exact(Outer rec q Hq b n c k Xb Seg)|].
destruct(Pairs rec' q' rec q Hq' Hq)as[(E&_)|Ap];[contradiction|].
pose proof(Ap c k b n Seg Seg')as A;unfold YU in*;lia. }
assert(Sub0:forall b n,W0 b n ->YyE X Q b n)by(intros b n[Xb|(rec' &q' & (_&Hq') &Seg)];[left;exact Xb|right;exists rec',q';auto]).
pose proof(Yhrz _ W0 s s hp rows R out Sub0 Inv)as Inv0.
assert(Keep:forall b n a,Yvi rows R W0 b n ->YA b n a ->memory t a=memory s a).
{ intros b n a Pb Ca;destruct(YeLD W0 s s hp rows R out Inv0 b n Pb)as(B1&B2&B3).
apply(Frame b n a B1 B2 B3);[|exact Ca].
intros c k Seg;destruct(XS c k(QX c k Seg))as(_&_&_&ApR&ApRows).
destruct Pb as[Rb|[Wb|(rec' &r' &Hr& [Seg'|(-> & ->)])]].
- pose proof(ApR b n Rb)as A;unfold YU in*;lia.
- exact(ApQ0 b n c k Wb Seg).
- pose proof(proj1(ApRows rec' r' Hr)b n Seg')as A;unfold YU in*;lia.
- pose proof(proj2(ApRows rec' r' Hr))as A;unfold YU in*;lia. }
assert(InvT:Yfi W0 t t stop rows R out).
{ apply(Yhs0 W0 s);split;[exact(YeLC W0 s s t hp stop rows R(proj1 Inv0)Grows Dom Be Keep)|].
apply(regions_kept s t hp stop R out Reg H Ah ltac:(lia)).
intros b n a Rb Ca;exact(Keep b n a(or_introl Rb)Ca). }
assert(Wide:YeLK stop rows R(YV r1)).
{ intros b n Seg;destruct(SegB b n Seg)as(B1&B2&B3);split;[exact B1|split;[exact B2|split;[exact B3|]]].
destruct(Segs b n Seg)as[Old|High].
- destruct(XS b n(QX b n Old))as(_&_&_&ApR&ApRows);split;[exact ApR|exact ApRows].
- split;[intros b' n' Rb;destruct(Below b' n' Rb)as(_&_&B4);right;lia|].
intros rec' r' Hr;split;[intros c k Sr|].
+destruct(YeLD W0 s s hp rows R out Inv0 c k ltac:(right;right;exists rec',r';split;[exact Hr|left;exact Sr]))as(_&_&B4);right;lia.
+destruct(YeLD W0 s s hp rows R out Inv0 rec' 24 ltac:(right;right;exists rec',r';split;[exact Hr|right;split;reflexivity]))as(_&_&B4);right;lia. }
assert(Sub1:forall b n,YyE X Q' b n ->W0 b n \/YV r1 b n).
{ intros b n[Xb|(rec' &q' & [(Ne&Hq')|(-> & ->)] &Seg)];[left;left;exact Xb|left;right;exists rec',q';split;[split;assumption|exact Seg]|right;exact Seg]. }
exists stop,Q';split;[exact Grows|split;[split;[|split]|split;[|split;[exact Frame|]]]].
- exact(Yhrz _ _ t t stop rows R out Sub1(YeLL W0(YV r1)t t stop rows R out InvT Wide)).
- destruct AI as(Acc&Base&AS);destruct(YKo _ _ _ _ _ AS)as(ks&ns&ord&half&AT).
pose proof(YeLJ s hp acc _ _ ks ns ord half Base AT)as Fit.
destruct accounts_key_preserved as(Entries&Good).
pose proof(Yap(strlit "bal_accounts")YhK Entries(Yh guestFn_htab_set,s)(proj1 M)setter_keeps_accounts _ _ Run)as GA.
split;[rewrite GA;exact Acc|split;[exact Base|]].
apply(Y4L t stop acc _ _ ks ns ord half).
apply(Y85 s t hp stop acc _ _ _ _ ks ns ord half AT Grows Dom Be);[| |intros v Hv;exact Hv].
+intros c k a Seg Ca;destruct(Fit c k Seg)as(C1&C2&C3&Ap).
apply(Frame c k a C1 C2 C3);[|exact Ca].
intros c' k' Seg';exact(Ap c' k'(or_intror(or_introl(QX c' k' Seg')))).
+apply YeLO;intros b n O c k Seg;destruct(Fit c k Seg)as(C1&C2&C3&Ap).
destruct O as[Rb|[Wb|Rw]];[exact(Ap b n(or_introl Rb))| |exact(Ap b n(or_intror(or_intror Rw)))].
destruct(Sub1 b n Wb)as[Wo|S1];[exact(Ap b n(or_intror(or_introl(Sub0 b n Wo))))|].
destruct(Segs b n S1)as[Old|High];[exact(Ap b n(or_intror(or_introl(QX b n Old))))|left;lia].
- assert(Cells:forall rec' r',rows rec' r' ->memory t(rec'+n2w 8)%w=memory s(rec'+n2w 8)%w).
{ intros rec' r' Hr;apply(Keep rec' 24);[right;right;exists rec',r';split;[exact Hr|right;split;reflexivity]|].
destruct(YeLD W0 s s hp rows R out Inv0 rec' 24 ltac:(right;right;exists rec',r';split;[exact Hr|right;split;reflexivity]))as(_&_&B4).
unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(Low:forall rec' q',Q rec' q' ->forall c k,YV q' c k ->w2n c+k<=w2n hp)by(intros rec' q' Hq' c k Seg;exact(Yjf s hp q' c k(proj1(proj2(Ready rec' q' Hq')))Seg)).
split.
+intros rec' q'[(Ne&Hq')|(-> & ->)];[|exact St1].
apply(Yhs2 s t hp stop q'(Ready rec' q' Hq')Grows Dom Be).
intros c k a Seg Ca;apply(Keep c k a);[right;left;right;exists rec',q';split;[split;assumption|exact Seg]|exact Ca].
+intros rec' q'[(Ne&Hq')|(-> & ->)].
*destruct(Named rec' q' Hq')as(Cn&r' &Hr);split;[rewrite(Cells rec' r' Hr);exact Cn|exists r';exact Hr].
*destruct(Named rec q Hq)as(Cn&r' &Hr);split;[rewrite(Cells rec r' Hr),Addr;exact Cn|exists r';exact Hr].
+intros rec' r' Hr;destruct(classical_dec(rec'=rec))as[->|Ne];[exists r1;right;split;reflexivity|].
destruct(Total rec' r' Hr)as(q' &Hq');exists q';left;split;assumption.
+assert(One:forall rec' q',rec'<>rec ->Q rec' q' ->forall b n c k,YV q' b n ->YV r1 c k ->YU b n c k).
{ intros rec' q' Ne Hq' b n c k Sb Sc;destruct(Segs c k Sc)as[Old|High].
- exact(ApQ0 b n c k(or_intror(ex_intro _ rec'(ex_intro _ q'(conj(conj Ne Hq')Sb))))Old).
- pose proof(Low rec' q' Hq' b n Sb);left;lia. }
intros a1 q1 a2 q2[(N1&H1)|(-> & ->)][(N2&H2)|(-> & ->)].
*exact(Pairs a1 q1 a2 q2 H1 H2).
*right;intros b n c k Sb Sc;pose proof(One a1 q1 N1 H1 c k b n Sc Sb)as A;unfold YU in*;lia.
*right;intros b n c k Sb Sc;exact(One a2 q2 N2 H2 b n c k Sb Sc).
*left;split;reflexivity.
+intros rec' q'[(Ne&Hq')|(-> & ->)];[exact(Outer rec' q' Hq')|].
intros b n c k Xb Sc;destruct(Segs c k Sc)as[Old|High];[exact(Outer rec q Hq b n c k Xb Old)|].
destruct(XB b n Xb)as(_&_&B4);left;lia.
- intros p r[(Ne&H1)|(-> & ->)]c k Seg;[left;exists r;split;assumption|].
destruct(Segs c k Seg)as[Old|High];[left;exists q;split;assumption|right;exact High].
- intros b n a Xb Ca;exact(Keep b n a(or_intror(or_introl(or_introl Xb)))Ca).
Qed.
End QcIz.
Module QcJ0.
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
Import QN QT QU QaD Qt7 Qbb QfC QaP Qar QZh.
Import alignment.
Import Qau Qa7.
Import QN QT QU QQ Qab Qax QaD Qf1 QiQ QJ QaP Qar Qct Qt7 QZh Q26.
Import SourceSemantics.
Import extra.
Import QiQ QaD Qt7.
Import QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha QaBZ QaT.
Import Qeg Qms Qhi Qgq Qj0 Qh8.
Import Base.
Import QlW QaX.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QcW QbJ.
Import QaN QaI Qfp Qom QrT QfA.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Import QcIx QcIy QcIz.
  Lemma Yhs7 {F}(y y':state 64 F)f args:evaluate(panLang.Call(Some(None,None))f args,y)=(None,y') ->exists vs pc ls sh v u,extra.OPT_MMAP(eval y)args=Some vs/\lookup_code(code y)f vs=Some(pc,(ls,sh)) /\clock y<>0/\ evaluate(pc,set_locals ls(dec_clock y))=(Some(panSem.Return v),u) /\shape_of v=sh/\y'=set_locals(locals y)u.
Proof.
intro E;pose proof E as E0;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock y=?0)eqn:Ck;[discriminate E|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]u]eqn:Bd;[|discriminate E].
destruct r as[| | | |v|tag exn|evt];try discriminate E;try(repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;discriminate E).
destruct(negb _)eqn:Sh in E;[discriminate E|];injection E as<-.
apply Bool.negb_false_iff,bool_decide_spec in Sh.
exists vs,pc,ls,sh,v,u;repeat split;first[assumption|reflexivity].
Qed.
Example read_body_shape:Yh guestFn_add_storage_read=DecCall(strlit "ad")One(strlit "bal_ensure_account")[Var Local(strlit "addr")] (Seq(Call(Some(None,None))(strlit "htab_set")[panLang.Load One(Op asm.Add[Var Local(strlit "ad");Const(n2w 8)]);Var Local(strlit "slot");Const(n2w 1)]) (panLang.Return(Const(n2w 0)))).
Proof. reflexivity. Qed.
Example touch_body_shape:Yh guestFn_add_touched_account=Seq(Call(Some(None,None))(strlit "bal_ensure_account")[Var Local(strlit "addr")])(panLang.Return(Const(n2w 0))).
Proof. reflexivity. Qed.
  Theorem Yhs8 {F}(X:word 64->N->Prop)(s z:state 64 F)hp acc rows R out Q key slot ret:Ypq X s hp acc rows R out Q ->mapped s ->Ya s(strlit "addr")key ->Ya s(strlit "slot")slot -> (forall a,YcJ key 20 a ->exists b n,X b n/\YA b n a) ->w2n key+20<=dimword 64 -> (forall a,YcJ slot 32 a ->exists b n,X b n/\YA b n a) ->evaluate(Yh guestFn_add_storage_read,s)=(Some(panSem.Return ret),z) ->exists hp' rows' Q',w2n hp<=w2n hp' /\Ypq X z hp' acc rows' R out Q' /\ forall b n a,X b n ->YA b n a ->memory z a=memory s a.
Proof.
intros Rd M K SL QK FitK QS Run;rewrite read_body_shape in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z1&u&Args&Look&Call1&Tail& ->).
pose proof(Ypw _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look Call1)as Sh.
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(Yh guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct val as[[w]|vs'|nm fs];try discriminate Sh.
lazymatch type of Call1 with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Ren:Ypq X en hp acc rows R out Q)by exact(YKr X s en hp acc rows R out Q eq_refl Rd).
destruct(Yhs4 X en z1 hp acc rows R out Q key w Ren M eq_refl QK FitK Call1)as(hp1&rows1&Q1&Le1& (r&Hr) &R1&_&_&Keep1).
lazymatch type of Tail with evaluate(_,?x)=_=>set(s2:=x)in*end.
assert(R2:Ypq X s2 hp1 acc rows1 R out Q1)by exact(YKr X z1 s2 hp1 acc rows1 R out Q1 eq_refl R1).
assert(Ad2:FLOOKUP(locals s2)(strlit "ad")=Some(ValWord w))by(unfold s2;apply YsC).
assert(Sl2:FLOOKUP(locals s2)(strlit "slot")=Some(ValWord slot))by(unfold s2;rewrite YmM by discriminate;exact SL).
assert(M2:mapped s2)by exact(YI _ _ _ _ Call1 M).
assert(K2:forall b n a,X b n ->YA b n a ->memory s2 a=memory s a)by exact Keep1.
clearbody s2.
destruct(YaE(Call(Some(None,None))(strlit "htab_set")_)_ _ _ _ eq_refl Tail)as(mid&CallP&Back).
destruct(call_none _ _ _ _ CallP)as(b2&ls2&rt2&v2&z2&EntryP&BodyP& ->).
pose proof EntryP as(vs2&Args2&Look2&_).
destruct(read_total _ _ _ _ _(proj2(proj2 R2))w r Hr)as(q&Hq).
destruct(read_named _ _ _ _ _(proj2(proj2 R2))w q Hq)as(Cell&_).
cbn[eval extra.OPT_MMAP]in Args2;rewrite Ad2,Sl2 in Args2;cbn in Args2.
rewrite !(proj1 WORD_ADD_0)in Args2.
destruct(classical_dec _)in Args2;[|discriminate Args2].
rewrite Cell in Args2;injection Args2 as<-.
unfold lookup_code in Look2;rewrite(proj1 M2),YeHY in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- _|discriminate Look2].
lazymatch type of BodyP with evaluate(_,?x)=_=>set(en2:=x)in*end.
assert(Ren2:Ypq X en2 hp1 acc rows1 R out Q1)by exact(YKr X s2 en2 hp1 acc rows1 R out Q1 eq_refl R2).
destruct(Yhs6 X en2 z2 hp1 acc rows1 R out Q1 w q slot v2 Ren2 Hq M2 eq_refl eq_refl eq_refl QS BodyP)as(hp2&Q2&Le2&R3&_&_&Keep2).
pose proof(return_state _ _ _ _ Back)as Eu.
exists hp2,rows1,Q2;split;[lia|split].
- refine(YKr X z2 _ hp2 acc rows1 R out Q2 _ R3).
transitivity(Yl u);[reflexivity|rewrite Eu;reflexivity].
- intros b0 n0 a0 Xb Ca;transitivity(memory u a0);[reflexivity|rewrite Eu].
exact(eq_trans(Keep2 b0 n0 a0 Xb Ca)(K2 b0 n0 a0 Xb Ca)).
Qed.
  End QcJ0.
Module QcJ1.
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
Import QN QT QU QaD Qt7 Qbb QfC QZ Qag Qae QaP Qar QZh.
Import alignment.
Import Qau Qa7.
Import QG.
Import QjI.
Import QN QT QU QZ QQ Qae Qab QaD Qf1 QiQ QJ QaP Qar Qct Qt7 QZh Q26.
Import SourceSemantics.
Import extra.
Import QjI QiQ QaD Qt7.
Import QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha QaBZ QaT.
Import Qeg Qms Qhi Qgq QY Qj0 Qh8.
Import Base.
Import QlW Qfn QaX.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qac QEf ProtectedGlobal.
Import QcW QbJ QtO.
Import QaN QaI Qfp Qom QrT QfA.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcJ0 QcIz QcIy QcIx QlA Qie Qdr QG Qfn Qau QBq Qeh Qb6s Qb6r Qb71 QAj QEE Qks QQ.
Import QpV.
Definition none(b:word 64)(n:N):=False.
  Definition YzR {F}(X Y:word 64->N->Prop)(s:state 64 F)hp acc rows R(Q:word 64->table_instance->Prop)parts records zones:=YcV s hp acc parts records zones/\Ylr rows R records zones/\Ylr Q none records zones/\ (forall b n,Y b n ->YxC parts b n) /\forall b n c k,X b n ->YMf records zones c k ->YU b n c k.
Lemma Yhs9 {F}X Y(s t:state 64 F)hp acc rows R Q parts records zones:Yl t=Yl s ->YzR X Y s hp acc rows R Q parts records zones ->YzR X Y t hp acc rows R Q parts records zones.
Proof. intros E(C&Rest);exact(conj(YuO s t hp acc parts records zones E C)Rest). Qed.
Lemma YhsA {F}(s u:state 64 F)hp h rows nextrows R tab parts records zones more rs zs ptr: (forall c k,(R c k \/exists p r,rows p r/\YV r c k) ->w2n c+k<=w2n hp) ->YcV s hp tab parts records zones ->YcV u h tab more rs zs ->YpS hp parts records zones more rs zs ->YewZ u ptr records zones rs zs -> (forall p r,nextrows p r ->rows p r \/exists l,p=ptr/\ptr=hp/\Yj u ptr 16=Word l/\ forall c k,YV r c k ->w2n ptr+40<=w2n c/\w2n c+k<=w2n l) ->Ylr rows R records zones ->Ylr nextrows R rs zs.
Proof.
intros Below Cat Dir(_&GrowRecords&GrowZones)(Created&NewZones)Registry Apart c k Source.
destruct Cat as(_&_&_&Bounds&_& [Lists Recs Covers RA LA Limit]).
assert(Carry:(R c k \/exists p r,rows p r/\YV r c k) -> (forall ad,rs ad ->YU ad 40 c k) /\forall b len,YMf rs zs b len ->YU b len c k).
{ intros Member;pose proof(Below c k Member)as End;destruct(Apart c k Member)as(OldRec&OldZone);split.
- intros p Known;destruct(GrowRecords p Known);[apply OldRec;assumption|right;lia].
- intros b len Known;destruct(GrowZones b len Known);[apply OldZone;assumption|right;lia]. }
destruct Source as[L|(p&r&Member&Seg)];[apply Carry;left;exact L|].
destruct(Registry p r Member)as[Was|(l& -> & -> &Field&Ext)];[apply Carry;right;exists p,r;auto|].
destruct(Ext c k Seg)as(Low&High);split.
- intros ad Known;destruct(Created ad Known)as[Old| ->];[|left;exact Low].
destruct(Recs ad Old)as(b&n&O&Start&End);specialize(Bounds b n O);left;lia.
- intros b len Known;destruct(NewZones b len Known)as[(p&j&Old&Z)|(l' &Seen&Start)].
+specialize(Limit p j b len Old Z);left;lia.
+rewrite Field in Seen;injection Seen as<-;right;lia.
Qed.
Theorem YhsB {F}(X Y:word 64->N->Prop)(start s t:state 64 F)heap acc rows R out Q parts records zones key ptr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_bal_ensure_account)s ->Ypq X s heap acc rows R out Q ->YzR X Y s heap acc rows R Q parts records zones ->Ya s(strlit "addr")key -> (forall a,YcJ key 20 a ->exists b n,(X b n/\Y b n) /\YA b n a) ->w2n key+20<=dimword 64 ->evaluate(Yh guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->exists heap' rows' Q' parts' records' zones',w2n heap<=w2n heap' /\YFN rows' ptr/\Ypq X t heap' acc rows' R out Q' /\ YzR X Y t heap' acc rows' R Q' parts' records' zones' /\forall b n a,X b n ->YA b n a ->memory t a=memory s a.
Proof.
intros M0 Base Root Rd(Cat&PR&PQ&Ys&XZ)K QK Fit Run.
pose proof(path_mapped _ _ _ _ M0 Root)as M.
destruct(Yhs4 X s t heap acc rows R out Q key ptr Rd M K ltac:(intros a A;destruct(QK a A)as(b&n& (Xb&_) &C);exists b,n;exact(conj Xb C))Fit Run)as(heap' &rows' &Q' &Le&Val&Rd' &Cr&Cq&Keep).
pose proof Rd as(Inv&_&Rt);pose proof(proj2 Inv)as(Below&_&_&_&_&H&Al&Limit).
destruct(Yewb start s t heap acc parts records zones key ptr M0 Base Root Cat Al Limit K ltac:(intros a A;destruct(QK a A)as(b&n& (_&Yb) &C);destruct(Ys b n Yb)as(c&k&P&Lo&Hi);exists c,k;split;[exact P|unfold YA in*;lia])Fit Run)as(stop&more&rs&zs&_&_&_&Ext&_&Growth&Private&Final).
pose proof(proj1 Final)as Ptr;pose proof(proj2(proj1 Rd'))as(_&_&_&_&_&Ph&_);unfold Yn in Ptr,Ph;rewrite Ptr in Ph;injection Ph as<-.
exists stop,rows',Q',more,rs,zs;split;[exact Le|split;[exact Val|split;[exact Rd'|split;[|exact Keep]]]].
split;[exact Final|split;[|split;[|split]]].
- refine(YhsA s t heap stop rows rows' R acc parts records zones more rs zs ptr _ Cat Final Growth Private Cr PR).
intros c k[Rc|(p&r&Hr&Seg)];[exact(proj2(proj2(Below c k Rc)))|].
destruct(proj1(proj1(proj1 Inv))p r Hr)as(_&_& (_&Ready&_) &_);exact(Yjf s heap r c k Ready Seg).
- refine(YhsA s t heap stop Q Q' none acc parts records zones more rs zs ptr _ Cat Final Growth Private Cq PQ).
intros c k[Bad|(p&q&Hq&Seg)];[contradiction|].
exact(Yjf s heap q c k(proj1(proj2(read_ready _ _ _ _ _ Rt p q Hq)))Seg).
- intros b n Yb;destruct(Ys b n Yb)as(c&k&P&Cov);exists c,k;exact(conj(Ext c k P)Cov).
- intros b n c k Xb Z;destruct(proj2(proj2 Growth)c k Z)as[Old|High];[exact(XZ b n c k Xb Old)|].
destruct(YeLD(YyE X Q)s s heap rows R out Inv b n(or_intror(or_introl(or_introl Xb))))as(_&_&B3);left;lia.
Qed.
  Lemma YhsC {F}(s:state 64 F)hp tab rows R W parts records zones(Q:word 64->table_instance->Prop)p q:YjD s hp tab rows R W ->(forall c k,YV q c k ->W c k) ->YcV s hp tab parts records zones ->Ylr Q none records zones ->Q p q ->forall b len,YeE s hp tab parts records zones b len ->forall c k,YV q c k ->YU b len c k.
Proof.
intros(_&_&AS)Sub Cat Apart Hq b len Piece c k Seg.
destruct(Apart c k(or_intror(ex_intro _ p(ex_intro _ q(conj Hq Seg)))))as(Recs&Zones).
destruct Piece as[Table|[(Rb& ->)|(ad&kind&Ra&Slot& ->)]].
- refine(YKn s hp tab(Yvi rows R W)(YFN rows)parts b len c k AS Table _).
right;left;exact(Sub c k Seg).
- exact(Recs b Rb).
- destruct(Ye9E s hp parts records zones ad kind b(proj2(proj2(proj2(proj2(proj2 Cat)))))Ra Slot)as(v&n&Z&Start&End).
pose proof(Zones v n(ex_intro _ ad(ex_intro _ kind(conj Ra Z))))as A;unfold YU in*;lia.
Qed.
Theorem YhsD {F}(X Y:word 64->N->Prop)(s t:state 64 F)hp acc rows R out Q parts records zones p q slot ret:Ypq X s hp acc rows R out Q ->YzR X Y s hp acc rows R Q parts records zones ->Q p q ->mapped s ->Ya s(strlit "t")(Yq q) ->Ya s(strlit "key")slot ->FLOOKUP(locals s)(strlit "value")=Some(ValWord(n2w 1)) -> (forall a,YcJ slot 32 a ->exists b n,X b n/\YA b n a) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop Q',w2n hp<=w2n stop/\Ypq X t stop acc rows R out Q' /\YzR X Y t stop acc rows R Q' parts records zones/\ forall b n a,X b n ->YA b n a ->memory t a=memory s a.
Proof.
intros Rd(Cat&PR&PQ&Ys&XZ)Hq M T K V QS Run.
destruct(Yhs6 X s t hp acc rows R out Q p q slot ret Rd Hq M T K V QS Run)as(stop&Q' &Le&Rd' &Class&Frame&Keep).
exists stop,Q';split;[exact Le|split;[exact Rd'|split;[|exact Keep]]].
pose proof(proj2(proj1 Rd'))as(_&_&_&_&_&Ph&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Be&_).
split;[|split;[exact PR|split;[|split;[exact Ys|exact XZ]]]].
- refine(Yp0 s t hp stop acc parts parts records zones Cat M D Be Ph Le(or_introl eq_refl)_ _).
+exact(Yap _ _(proj1 accounts_key_preserved)(Yh guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run).
+intros b len Piece a Ca;destruct(YnP s hp acc parts records zones Cat b len Piece)as(B1&B2&B3).
refine(Frame b len a B1 B2 B3 _ Ca).
refine(YhsC s hp acc rows R(YyE X Q)parts records zones Q p q(proj1(proj2 Rd))_ Cat PQ Hq b len Piece).
intros c k Seg;right;exists p,q;exact(conj Hq Seg).
- refine(Yews s hp acc parts records zones Q Q' none none Cat PQ(fun c k Bad=>False_ind _ Bad)Class).
Qed.
Theorem YhsE {F}(X Y:word 64->N->Prop)(start s z:state 64 F)hp acc rows R out Q parts records zones key slot ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_add_storage_read)s ->Ypq X s hp acc rows R out Q ->YzR X Y s hp acc rows R Q parts records zones ->Ya s(strlit "addr")key ->Ya s(strlit "slot")slot -> (forall a,YcJ key 20 a ->exists b n,(X b n/\Y b n) /\YA b n a) ->w2n key+20<=dimword 64 -> (forall a,YcJ slot 32 a ->exists b n,X b n/\YA b n a) ->evaluate(Yh guestFn_add_storage_read,s)=(Some(panSem.Return ret),z) ->exists hp' rows' Q' parts' records' zones',w2n hp<=w2n hp' /\Ypq X z hp' acc rows' R out Q' /\ YzR X Y z hp' acc rows' R Q' parts' records' zones' /\forall b n a,X b n ->YA b n a ->memory z a=memory s a.
Proof.
intros M0 Base Root Rd Wc K SL QK FitK QS Run;pose proof(path_mapped _ _ _ _ M0 Root)as M;pose proof(reached_root(Yh guestFn_add_storage_read)s)as At.
rewrite read_body_shape in Run;rewrite read_body_shape in At.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&val&z1&u&Args&Look&Visit&Call1&_&Tail&Exit&_).
pose proof(Ypw _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look Call1)as Sh.
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(Yh guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct val as[[w]|vs'|nm fs];try discriminate Sh.
lazymatch type of Call1 with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Ren:Ypq X en hp acc rows R out Q)by exact(YKr X s en hp acc rows R out Q eq_refl Rd).
assert(Wen:YzR X Y en hp acc rows R Q parts records zones)by exact(Yhs9 X Y s en hp acc rows R Q parts records zones eq_refl Wc).
destruct(YhsB X Y start en z1 hp acc rows R out Q parts records zones key w M0 Base(reached_trans _ _ _ _ _ _ Root Visit)Ren Wen eq_refl QK FitK Call1)as(hp1&rows1&Q1&parts1&records1&zones1&Le1& (r&Hr) &R1&W1&Keep1).
lazymatch type of Tail with evaluate(_,?x)=_=>set(s2:=x)in*end.
assert(R2:Ypq X s2 hp1 acc rows1 R out Q1)by exact(YKr X z1 s2 hp1 acc rows1 R out Q1 eq_refl R1).
assert(W2:YzR X Y s2 hp1 acc rows1 R Q1 parts1 records1 zones1)by exact(Yhs9 X Y z1 s2 hp1 acc rows1 R Q1 parts1 records1 zones1 eq_refl W1).
assert(Ad2:FLOOKUP(locals s2)(strlit "ad")=Some(ValWord w))by(unfold s2;apply YsC).
assert(Sl2:FLOOKUP(locals s2)(strlit "slot")=Some(ValWord slot))by(unfold s2;rewrite YmM by discriminate;exact SL).
assert(M2:mapped s2)by exact(YI _ _ _ _ Call1 M).
assert(K2:forall b n a,X b n ->YA b n a ->memory s2 a=memory s a)by exact Keep1.
clearbody s2.
destruct(YaE(Call(Some(None,None))(strlit "htab_set")_)_ _ _ _ eq_refl Tail)as(mid&CallP&Back).
destruct(call_none _ _ _ _ CallP)as(b2&ls2&rt2&v2&z2&EntryP&BodyP& ->).
pose proof EntryP as(vs2&Args2&Look2&_).
destruct(read_total _ _ _ _ _(proj2(proj2 R2))w r Hr)as(q&Hq).
destruct(read_named _ _ _ _ _(proj2(proj2 R2))w q Hq)as(Cell&_).
cbn[eval extra.OPT_MMAP]in Args2;rewrite Ad2,Sl2 in Args2;cbn in Args2.
rewrite !(proj1 WORD_ADD_0)in Args2.
destruct(classical_dec _)in Args2;[|discriminate Args2].
rewrite Cell in Args2;injection Args2 as<-.
unfold lookup_code in Look2;rewrite(proj1 M2),YeHY in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- _|discriminate Look2].
lazymatch type of BodyP with evaluate(_,?x)=_=>set(en2:=x)in*end.
assert(Ren2:Ypq X en2 hp1 acc rows1 R out Q1)by exact(YKr X s2 en2 hp1 acc rows1 R out Q1 eq_refl R2).
assert(Wen2:YzR X Y en2 hp1 acc rows1 R Q1 parts1 records1 zones1)by exact(Yhs9 X Y s2 en2 hp1 acc rows1 R Q1 parts1 records1 zones1 eq_refl W2).
destruct(YhsD X Y en2 z2 hp1 acc rows1 R out Q1 parts1 records1 zones1 w q slot v2 Ren2 Wen2 Hq M2 eq_refl eq_refl eq_refl QS BodyP)as(hp2&Q2&Le2&R3&W3&Keep2).
pose proof(return_state _ _ _ _ Back)as Eu.
assert(Fz:Yl z=Yl z2)by(rewrite Exit,Eu;reflexivity).
exists hp2,rows1,Q2,parts1,records1,zones1;split;[lia|split;[exact(YKr X z2 z hp2 acc rows1 R out Q2 Fz R3)|split;[exact(Yhs9 X Y z2 z hp2 acc rows1 R Q2 parts1 records1 zones1 Fz W3)|]]].
intros b0 n0 a0 Xb Ca;refine(eq_trans(f_equal(fun q0:state 64 F=>memory q0 a0)Fz)_).
exact(eq_trans(Keep2 b0 n0 a0 Xb Ca)(K2 b0 n0 a0 Xb Ca)).
Qed.
Theorem YhsF {F}(X Y:word 64->N->Prop)(start s z:state 64 F)hp acc rows R out Q parts records zones key ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_add_touched_account)s ->Ypq X s hp acc rows R out Q ->YzR X Y s hp acc rows R Q parts records zones ->Ya s(strlit "addr")key -> (forall a,YcJ key 20 a ->exists b n,(X b n/\Y b n) /\YA b n a) ->w2n key+20<=dimword 64 ->evaluate(Yh guestFn_add_touched_account,s)=(Some(panSem.Return ret),z) ->exists hp' rows' Q' parts' records' zones',w2n hp<=w2n hp' /\Ypq X z hp' acc rows' R out Q' /\ YzR X Y z hp' acc rows' R Q' parts' records' zones' /\forall b n a,X b n ->YA b n a ->memory z a=memory s a.
Proof.
intros M0 Base Root Rd Wc K QK FitK Run;pose proof(path_mapped _ _ _ _ M0 Root)as M;pose proof(reached_root(Yh guestFn_add_touched_account)s)as At.
rewrite touch_body_shape in Run;rewrite touch_body_shape in At.
destruct(YaE(Call(Some(None,None))(strlit "bal_ensure_account")_)_ _ _ _ eq_refl Run)as(mid&CallP&Back).
destruct(Yhs7 _ _ _ _ CallP)as(vs2&b2&ls2&sh2&v2&z2&Args2&Look2&Entry&BodyP&Shp& ->).
assert(Visit:reached(Yh guestFn_add_touched_account)s b2(set_locals ls2(dec_clock s)))by(eapply reached_child;[eapply reached_child;[exact At|apply seq_left_run]|exact(called_run _ _ _ _ _ _ sh2(ex_intro _ vs2(conj Args2(conj Look2 Entry))))]).
cbn[extra.OPT_MMAP eval]in Args2;rewrite K in Args2;injection Args2 as<-.
assert(Decl:FLOOKUP Yi(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(Yh guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look2;rewrite(proj1 M),Decl in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- <-|discriminate Look2].
destruct v2 as[[w]|vs'|nm fs];try discriminate Shp.
lazymatch type of BodyP with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Ren:Ypq X en hp acc rows R out Q)by exact(YKr X s en hp acc rows R out Q eq_refl Rd).
assert(Wen:YzR X Y en hp acc rows R Q parts records zones)by exact(Yhs9 X Y s en hp acc rows R Q parts records zones eq_refl Wc).
destruct(YhsB X Y start en z2 hp acc rows R out Q parts records zones key w M0 Base(reached_trans _ _ _ _ _ _ Root Visit)Ren Wen eq_refl QK FitK BodyP)as(hp1&rows1&Q1&parts1&records1&zones1&Le1&_&R1&W1&Keep1).
pose proof(return_state _ _ _ _ Back)as Eu.
assert(Fz:Yl z=Yl z2)by(rewrite Eu;reflexivity).
exists hp1,rows1,Q1,parts1,records1,zones1;split;[exact Le1|split;[exact(YKr X z2 z hp1 acc rows1 R out Q1 Fz R1)|split;[exact(Yhs9 X Y z2 z hp1 acc rows1 R Q1 parts1 records1 zones1 Fz W1)|]]].
intros b0 n0 a0 Xb Ca;refine(eq_trans(f_equal(fun q0:state 64 F=>memory q0 a0)Fz)_);exact(Keep1 b0 n0 a0 Xb Ca).
Qed.
End QcJ1.
Module QcJ2.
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
Import QN QT Qbb QfC QaZ QaP Qar QZh.
Import alignment.
Import Qau Qa7.
Import QN QT QQ Qab Qf1 QiQ QJ QaP Qar Qct QZh.
Import SourceSemantics.
Import extra.
Import QiQ.
Import QhS Qa6 Qao Qgv QdP Q7O QqB Q6y Q8m QrI QXi Qha QaBZ QaT.
Import Qeg Qms Qhi Qgq Qj0 Qh8 QlP Qn0 Qnl QdZ.
Import Base.
Import QlW QaX.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QaDs QbJ.
Import QaN QaI Qfp Qom QrT QfA.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Import QcIx QcIy Qww Qnl QdZ QcJ0.
Local Abbreviation item_body:=(Yh guestFn_htab_item).
Definition record_loop src name f(args:list(exp 64)):prog 64:=While(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap"))) (DecCall name(Comb[One;One;One])(strlit "htab_item")[Var Local src;Var Local(strlit "i")] (Seq(If(Cmp NotEqual(RField 0(Var Local name))(Const(n2w 0)))(Call(Some(None,None))f args)panLang.Skip) (Assign Local(strlit "i")(Op asm.Add[Var Local(strlit "i");Const(n2w 1)])))).
Definition read_loop:=record_loop(strlit "sr")(strlit "s")(strlit "add_storage_read") [RField 1(Var Local(strlit "s"));Op asm.Add[RField 1(Var Local(strlit "s"));Const(n2w 20)]].
Definition touched_loop:=record_loop(strlit "ar")(strlit "s2")(strlit "add_touched_account")[RField 1(Var Local(strlit "s2"))].
  Definition recording {F}(X:word 64->N->Prop)(u:state 64 F)(hp0 acc:word 64)R out(s:state 64 F):=mapped s/\memaddrs s=memaddrs u/\ (exists hp rows Q,w2n hp0<=w2n hp/\Ypq X s hp acc rows R out Q) /\ forall b n a,X b n ->YA b n a ->memory s a=memory u a.
Lemma YhsG {F}(s t:state 64 F)v:code s=Yi ->evaluate(item_body,s)=(Some(panSem.Return v),t) ->Yl t=Yl s.
Proof. intros C Run;exact(YF5 item_body eq_refl s t _ C Run). Qed.
  Lemma YhsH(X:word 64->N->Prop)size owns key off len:Yca size owns key ->off+len<=size ->(forall b n,owns b n ->X b n) ->w2n(byte_offset key off)+len<=dimword 64/\forall a,YcJ(byte_offset key off)len a ->exists b n,X b n/\YA b n a.
Proof.
intros(Fit&Words)Part Sub.
destruct(N.eq_dec len 0)as[->|Pos].
{ split;[pose proof(w2n_lt(byte_offset key off));lia|intros a(j&J&_);lia]. }
split;[rewrite YzU by lia;lia|].
intros a(j&J& ->).
assert(E:byte_offset(byte_offset key off)j=byte_offset key(off+j)).
{ apply word_eq_w2n;rewrite !YzU;[lia|lia|lia|rewrite YzU by lia;lia]. }
rewrite E;destruct(Words(byte_align(byte_offset key(off+j)))ltac:(exists(off+j);split;[lia|reflexivity]))as(b&n&O&C).
exists b,n;split;[exact(Sub b n O)|exact C].
Qed.
Local Lemma YhsI {F}(X:word 64->N->Prop)(u s z t:state 64 F)hp0 acc R out(hp hp':word 64)rows' Q':w2n hp0<=w2n hp ->mapped s ->memaddrs s=memaddrs u -> (forall b n a,X b n ->YA b n a ->memory s a=memory u a) ->w2n hp<=w2n hp' ->Ypq X z hp' acc rows' R out Q' -> (forall b n a,X b n ->YA b n a ->memory z a=memory s a) ->mapped z ->memaddrs z=memaddrs s ->recording X u hp0 acc R out(set_locals(locals t)z).
Proof.
intros Le M D Same Le' Rd Keep Mz Dz;split;[exact Mz|split;[exact(eq_trans Dz D)|split]].
- exists hp',rows',Q';split;[lia|exact(YKr X z(set_locals(locals t)z)hp' acc rows' R out Q' eq_refl Rd)].
- intros b n a Xb Ca;exact(eq_trans(Keep b n a Xb Ca)(Same b n a Xb Ca)).
Qed.
Lemma read_step {F}(X:word 64->N->Prop)(u s t:state 64 F)hp0 acc R out size owns key val:52<=size ->(forall b n,owns b n ->X b n) ->recording X u hp0 acc R out s ->FLOOKUP(locals s)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;val]) ->Yca size owns key ->evaluate(Call(Some(None,None))(strlit "add_storage_read")[RField 1(Var Local(strlit "s"));Op asm.Add[RField 1(Var Local(strlit "s"));Const(n2w 20)]],s)=(None,t) ->recording X u hp0 acc R out t.
Proof.
intros Size Sub(M&D& (hp&rows&Q&Le&Rd) &Same)L Own Run.
destruct(YhsH X size owns key 0 20 Own ltac:(lia)Sub)as(FitK&QK).
destruct(YhsH X size owns key 20 32 Own ltac:(lia)Sub)as(_&QS).
assert(K0:byte_offset key 0=key)by(apply word_eq_w2n;rewrite YzU;[lia|pose proof(w2n_lt key);lia]).
rewrite K0 in FitK,QK.
destruct(Yhs7 _ _ _ _ Run)as(vs&b&ls&sh&v&z&Args&Look&_&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite L in Args;cbn in Args.
injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "add_storage_read")=Some([(strlit "addr",One);(strlit "slot",One)],(Yh guestFn_add_storage_read,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- _|discriminate Look].
rewrite ?(proj1 WORD_ADD_0)in Body.
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Ren:Ypq X en hp acc rows R out Q)by exact(YKr X s en hp acc rows R out Q eq_refl Rd).
destruct(Yhs8 X en z hp acc rows R out Q key(byte_offset key 20)v Ren M eq_refl eq_refl QK FitK QS Body)as(hp' &rows' &Q' &Le' &R' &Keep).
exact(YhsI X u s z s hp0 acc R out hp hp' rows' Q' Le M D Same Le' R' Keep(YI _ _ _ _ Body M) (proj1(evaluate_invariants _ _ _ _ Body))).
Qed.
  End QcJ2.
Module QcJ3.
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
Import QN QT QU Qbb QfC QaZ QaP QZh.
Import alignment.
Import Qau Qa7.
Import QN QT QU QQ Qab Qf1 QiQ QJ QaP QwM Q0j QHP Q0U QZh.
Import SourceSemantics.
Import extra.
Import QHP QiQ Q0j QwM.
Import QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha QaBZ QaT.
Import Qeg Qms Qhi Qgq Qj0 Qh8.
Import Base.
Import QlW QaX.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QaEI QaEJ QbJ.
Import QaN QaI Qfp Qom QrT QfA.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qdr Qau QBq QAj QQ.
Import QcJ1 QcIx Qww.
Import QwM QHP.
Local Abbreviation Yp1:=(Yh guestFn_htab_get).
  Import Qfy.
  Lemma YhsJ {F}(s:state 64 F)e a w:mapped s ->eval s e=Some(ValWord a) ->eval s(panLang.Load One e)=Some w ->ordinaryDomain a.
Proof.
intros(_&D)E Run;cbn[eval]in Run;rewrite E in Run;cbn in Run.
destruct(classical_dec _)as[In|]in Run;[|discriminate Run].
rewrite D in In;exact In.
Qed.
Lemma YhsK {F}(s:state 64 F)x off w:mapped s ->Ya s x(n2w 0) ->off<=4096 ->eval s(panLang.Load One(Op asm.Add[Var Local x;Const(n2w off)]))=Some w ->False.
Proof.
intros M X Off Run.
assert(E:eval s(Op asm.Add[Var Local x;Const(n2w off)])=Some(ValWord(n2w off))).
{ cbn[eval extra.OPT_MMAP];rewrite X;cbn;do 2 f_equal;f_equal;f_equal;apply word_eq_w2n;rewrite ?YhsL;cbn;rewrite ?N.add_0_r,?N.Div0.mod_mod;reflexivity. }
pose proof(YCt _(YhsJ s _ _ w M E Run))as B.
rewrite w2n_n2w in B;change(sourceBase<=off mod 18446744073709551616/\off mod 18446744073709551616+8<=heapEnd)in B;rewrite N.mod_small in B by lia;unfold sourceBase in B;lia.
Qed.
End QcJ3.
Module QcJ4.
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
Import QN QT Qbb QfC QZ QaP Qar Qf4 QIT QZh.
Import alignment.
Import Qau Qa7.
Import Qf4 QIT Qjj Qf9 QdG.
Import QN QT QZ QQ Qab Qf1 QiQ QJ QaP Qar QZh.
Import SourceSemantics.
Import extra.
Import QiQ.
Import Qf9.
Import QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha QaBZ QaT.
Import Qeg Qms Qhi Qgq Qj0 Qh8.
Import Base.
Import QlW QaX.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QbJ QtO.
Import QaN QaI Qfp Qom QrT QrE QfA.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QB2 Qdr Qau QBq Qeh QAj QQ.
Import QcJ1 QcIx Qww.
Import QtO QpV QrE QxP QEE Qf4 QIT QZh Qar.
  Lemma YhsM {F}(s:state 64 F)hp acc parts P vals owns ks ns ord half c k:Yon s hp acc 20 24 parts owns ->accounts_at s hp acc P vals ks ns ord half ->Yth acc ks ns ord(2*half)24 c k ->YU4 s hp acc 20 24 parts c k.
Proof.
intros Ix At Seg.
assert(V:exists ks' ns' ord' pos cap,YdT s acc ks' ns' ord' pos 20 24 cap/\w2n ord'+(cap+1)*8<=w2n hp/\2<=cap/\ Yj s acc 80=Word(n2w cap) /\Ywa parts acc 24 ks' ns' ord' cap).
{ destruct Ix as[(k1&n1&o1&h1&Ly&Head&_&Half&_&_&_&End&Sep)|((k1&n1&o1&h1&p1&x1&Sep& ((Ly&Head) &_) &_&_&Half&_&_&_&End) &_)].
- exists k1,n1,o1,(n2w 0),(2*h1);split;[exact Ly|split;[exact End|split;[lia|split;[exact(proj2(Head 80(n2w(2*h1))ltac:(auto)))|exact Sep]]]].
- exists k1,n1,o1,p1,(2*h1);split;[exact Ly|split;[exact End|split;[lia|split;[exact(proj2(Head 80(n2w(2*h1))ltac:(auto)))|exact Sep]]]]. }
destruct V as(k1&n1&o1&p1&cap&Ly&End&Min&Cap&Sep).
assert(U:exists pos,YdT s acc ks ns ord pos 20 24(2*half) /\w2n ord+(2*half+1)*8<=w2n hp/\Yj s acc 80=Word(n2w(2*half))).
{ destruct At as[(Ly' &Head&_&_&_&_&_&End' &_)|(p2&x2&_& ((Ly' &Head) &_) &_&_&_&_&_&_&End' &_)].
- exists(n2w 0);split;[exact Ly'|split;[exact End'|exact(proj2(Head 80(n2w(2*half))ltac:(auto)))]].
- exists p2;split;[exact Ly'|split;[exact End'|exact(proj2(Head 80(n2w(2*half))ltac:(auto)))]]. }
destruct U as(p2&Ly' &End' &Cap').
pose proof Ly as(_&_&_&_&_&_&_& (_&Keys) & (_&Nodes) &_& (_&Order)).
pose proof Ly' as(_&_&_&_&_&_&_& (_&Keys') & (_&Nodes') &_& (_&Order')).
rewrite Keys in Keys';injection Keys' as ->;rewrite Nodes in Nodes';injection Nodes' as ->;rewrite Order in Order';injection Order' as ->.
pose proof(f_equal(fun v=>match v with Word w=>w2n w end)(eq_trans(eq_sym Cap)Cap'))as Eq;change(w2n(n2w cap:word 64)=w2n(n2w(2*half):word 64))in Eq.
rewrite !w2n_n2w,!N.mod_small in Eq by(pose proof(w2n_lt hp);lia);clear Cap';subst cap.
exists ks,ns,ord,p1,(2*half);split;[exact Ly|split;[exact End|split;[exact Min|split;[exact Cap|split;[exact Sep|exact Seg]]]]].
Qed.
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop) (parts:word 64->N->Prop)(records:word 64->Prop)(zones:YzF).
Hypothesis Rd:Ypq X s1 hp acc rows R out Q.
Hypothesis Wc:YzR X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
  Definition YhsN ad kind l b cap:=records ad/\Yj s1 ad(Yu6 kind)=Word l/\ exists c,Ye4 s1 l b c cap/\c<=cap/\0<cap/\w2n l+24<=w2n b/\YxC(zones ad kind)l 24/\YxC(zones ad kind)b(cap*Yul kind).
Definition YhsO l b cap:=R l 24/\exists c,YRU s1 out l b c cap 40.
Definition sortable b n:=(exists ad kind l cap,YhsN ad kind l b cap/\n=cap*Yul kind) \/(exists l cap,YhsO l b cap/\n=cap*40).
Definition away c k:=forall b n,sortable b n ->YU c k b n.
Lemma YhsP(Z:word 64->N->Prop)b n c k:YxC Z b n ->(forall p m,Z p m ->YU p m c k) ->YU b n c k.
Proof. intros(p&m&H&L1&L2)A;specialize(A p m H);unfold YU in*;lia. Qed.
Lemma apart_sym b n c k:YU b n c k ->YU c k b n.
Proof. unfold YU;tauto. Qed.
  Lemma YhsQ c k:(forall ad kind p m,records ad ->zones ad kind p m ->YU p m c k) ->(forall p m,R p m ->YU p m c k) ->away c k.
Proof.
intros Za Ra b n[(ad&kind&l&cap& (Rec&_&cn&_&_&_&_&_&Cov) & ->)|(l&cap& (Rl&cn&Sl) & ->)].
- apply apart_sym,(YhsP(zones ad kind));[exact Cov|intros p m Z;exact(Za ad kind p m Rec Z)].
- apply apart_sym;pose proof(proj2 Rd);pose proof(proj2(proj1 Rd))as(_&Own&_);exact(Ra b(cap*40)(Own l b cn cap Rl Sl)).
Qed.
Lemma YhsR l:R l 24 ->away l 24.
Proof.
intros Hl b n[(ad&kind&l' &cap& (Rec&_&cn&_&_&_&_&_&Cov) & ->)|(l' &cap& (Rl&cn&Sl) & ->)].
- apply apart_sym,(YhsP(zones ad kind));[exact Cov|].
intros p m Z;exact(proj2(proj1(proj2 Wc)l 24(or_introl Hl))p m(ex_intro _ ad(ex_intro _ kind(conj Rec Z)))).
- pose proof(proj2(proj1 Rd))as(_&Own&Dj&_);pose proof(Own l' b cn cap Rl Sl)as Hb.
destruct(Dj l 24 b(cap*40)Hl Hb)as[(_&Bad)|A];[lia|exact A].
Qed.
Lemma YhsS c k:YeE s1 hp acc parts records zones c k ->away c k.
Proof.
intros Piece b n S;pose proof Wc as(Cat&PR&_);pose proof(proj2(proj2(proj2(proj2(proj2 Cat)))))as Al.
destruct S as[(ad&kind&l&cap& (Rec&Cell&cn&Vec&_&_&Gap&Hd&Cov) & ->)|(l&cap& (Rl&cn&Sl) & ->)].
- destruct Cov as(p&m&Z&L1&L2).
destruct Piece as[Table|[(Rc& ->)|(ad' &kind' &Ra&Slot& ->)]].
+destruct(catalog_coverage _ _ _ _ _ Al ad kind p m Rec Z)as(p' &m' &Pp&L3&L4).
destruct Table as(ks&ns&ord&pos&cp&Ly&End&Min&_&Sep&Seg);destruct(Sep p' m' Pp)as(T1&T2&T3&T4).
destruct Seg as[[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]];unfold YU in*;lia.
+pose proof(catalog_record_apart _ _ _ _ _ Al c ad kind p m Rc Rec Z)as A;unfold YU in*;lia.
+destruct(classic((ad',kind')=(ad,kind)))as[E|Ne].
*injection E as -> ->;rewrite Cell in Slot;injection Slot as<-;left;lia.
*destruct(Ye9E s1 hp parts records zones ad' kind' c Al Ra Slot)as(p' &m' &Z' &L3&L4).
pose proof(catalog_lists_apart _ _ _ _ _ Al ad' ad kind' kind Ra Rec ltac:(destruct(classic(ad'=ad))as[->|N1];[right;intros ->;exact(Ne eq_refl)|left;exact N1])p' m' p m Z' Z)as A.
unfold YU in*;lia.
- pose proof(proj2(proj1 Rd))as(_&Own&_);pose proof(Own l b cn cap Rl Sl)as Hb.
destruct(PR b(cap*40)(or_introl Hb))as(Pa&Pz).
destruct Piece as[Table|[(Rc& ->)|(ad' &kind' &Ra&Slot& ->)]].
+exact(YKn s1 hp acc(Yvi rows R(YyE X Q))(YFN rows)parts c k b(cap*40)(proj2(proj2(proj1(proj2 Rd))))Table(or_introl Hb)).
+exact(Pa c Rc).
+apply(YhsP(zones ad' kind'));[exact(Ye9E s1 hp parts records zones ad' kind' c Al Ra Slot)|].
intros p m Z;exact(Pz p m(ex_intro _ ad'(ex_intro _ kind'(conj Ra Z)))).
Qed.
Lemma YhsT c k:X c k ->away c k.
Proof.
intros Xc;apply YhsQ.
- intros ad kind p m Rec Z;apply apart_sym;exact(proj2(proj2(proj2(proj2 Wc)))c k p m Xc(ex_intro _ ad(ex_intro _ kind(conj Rec Z)))).
- intros p m Hr;apply apart_sym;exact(proj1(proj2(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))c k(or_introl Xc)))))p m Hr).
Qed.
Lemma YhsU p q c k:Q p q ->YV q c k ->away c k.
Proof.
intros Hq Seg;apply YhsQ.
- intros ad kind b n Rec Z;exact(proj2(proj1(proj2(proj2 Wc))c k(or_intror(ex_intro _ p(ex_intro _ q(conj Hq Seg)))))b n(ex_intro _ ad(ex_intro _ kind(conj Rec Z)))).
- intros b n Hr;apply apart_sym;exact(proj1(proj2(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))c k(or_intror(ex_intro _ p(ex_intro _ q(conj Hq Seg))))))))b n Hr).
Qed.
Lemma YhsV p r c k:rows p r ->YV r c k ->away c k.
Proof.
intros Hr Seg;apply YhsQ.
- intros ad kind b n Rec Z;exact(proj2(proj1(proj2 Wc)c k(or_intror(ex_intro _ p(ex_intro _ r(conj Hr Seg)))))b n(ex_intro _ ad(ex_intro _ kind(conj Rec Z)))).
- intros b n Hb;destruct(proj1(proj1(proj1(proj1 Rd)))p r Hr)as(_&_& (_&_&A&_) &_);exact(A b n c k Hb Seg).
Qed.
End Encoding.
End QcJ4.
Module QcJ5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QdP QT QN QJ QaO QaB QaZ Qdc Qa6D QQ Qak Qab QrI Qbb QqB QdM Q26 Qae Qad Qd8 Qaa QiQ Qlf Qex QhD Qax QaD Qa1 Qaj QaSP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma small_less(a b:word 64):w2n a<9223372036854775808 ->w2n b<9223372036854775808 ->word_lt a b=(w2n a<?w2n b).
Proof. intros A B;pose proof(YeiM _ _ A B)as E;rewrite !n2w_w2n in E;exact E. Qed.
Lemma YhsW(a:word 64):w2n a<9223372036854775808 ->w2n(a+n2w 1)%w=w2n a+1.
Proof. intros H;apply Yo;change(dimword 64)with 18446744073709551616;lia. Qed.
Lemma look {F}key v(s:state 64 F)x:FLOOKUP(locals(set_var key v s))x=if decide(key=x)then Some v else FLOOKUP(locals s)x.
Proof. cbn[set_var set_locals locals];apply FLOOKUP_UPDATE. Qed.
Ltac looks:=rewrite ?look;repeat(let E:=fresh in destruct(decide _)as[E|E];[try discriminate E|try(exfalso;apply E;reflexivity)];clear E).
  Lemma YhsX {F}(P:state 64 F->Prop)g body:ordinary_with_bytes body=true ->(forall s,P s ->P(dec_clock s)) ->(forall s:state 64 F,eval(dec_clock s)g=eval s g) -> (forall s t w,P s ->eval s g=Some(ValWord w) ->w<>n2w 0 ->evaluate(body,s)=(None,t) ->P t) ->forall s t,P s ->evaluate(While g body,s)=(None,t) ->P t/\eval t g=Some(ValWord(n2w 0)).
Proof.
intros Safe Tick Same Step s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t Inv Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| | ]|]eqn:G;try discriminate Run.
destruct(bool_decide(w=n2w 0))eqn:On in Run;cbn[negb]in Run.
{ injection Run as<-;apply bool_decide_spec in On;subst w;exact(conj Inv G). }
destruct(clock s=?0)eqn:Time in Run;[discriminate|apply N.eqb_neq in Time].
rewrite fix_clock_evaluate in Run;destruct(evaluate(body,dec_clock s))as[[r|]u]eqn:B in Run.
- pose proof(YfQ body Safe _ _ _ B)as Ord;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ B)as C;change(clock u<=clock s-1)in C.
refine(IH(clock u)ltac:(lia)u eq_refl t(Step _ _ w(Tick _ Inv)_ _ B)Run);[rewrite Same;exact G|intros ->].
rewrite(proj2(bool_decide_spec _)eq_refl)in On;discriminate On.
Qed.
Section Sort.
Context {F:Type}(v0:state 64 F)(p n esz h:word 64).
Hypothesis Esz:0<w2n esz<=64.
Hypothesis Nsmall:w2n n<=4294967296.
Hypothesis Fit:w2n p+w2n n*w2n esz<=w2n h.
Hypothesis Top:w2n h+w2n n*w2n esz<=2952790016.
  Definition YhsY(a:word 64):=(w2n a+8<=w2n p \/w2n p+w2n n*w2n esz<=w2n a) /\w2n a+8<=w2n h.
Definition core(s:state 64 F):=mapped s/\globals s=globals v0/\memaddrs s=memaddrs v0/\forall a,YhsY a ->memory s a=memory v0 a.
Definition room(d:word 64)(len:N):=(w2n p<=w2n d/\w2n d+len<=w2n p+w2n n*w2n esz) \/(w2n h<=w2n d/\w2n d+len<=2952790016).
Definition buffer(b:word 64):=b=p \/b=h.
Lemma YhsZ(s t:state 64 F):code t=code s ->Yl t=Yl s ->core s ->core t.
Proof.
intros C E(M&G&D&K);pose proof(f_equal(@memaddrs _ _)E)as Dm;pose proof(f_equal(@globals _ _)E)as Gl;pose proof(f_equal(@memory _ _)E)as Me.
change(memaddrs t=memaddrs s)in Dm;change(globals t=globals s)in Gl;change(memory t=memory s)in Me.
split;[split;[rewrite C;exact(proj1 M)|rewrite Dm;exact(proj2 M)]|split;[congruence|split;[congruence|intros a A;rewrite Me;exact(K a A)]]].
Qed.
Lemma Yhsa(s t:state 64 F)e1 e2 e3 d len:core s ->eval s e1=Some(ValWord d) ->eval s e3=Some(ValWord len) ->room d(w2n len) ->evaluate(panLang.Call(Some(None,None))(strlit "memcpy")[e1;e2;e3],s)=(None,t) ->core t/\locals t=locals s.
Proof.
intros(M&G&D&K)E1 E3 Rm Run;destruct(call_none _ _ _ _ Run)as(b&ls&rt&v&z& (vs&Args&Look&_) &Body& ->).
cbn[extra.OPT_MMAP]in Args;rewrite E1,E3 in Args;destruct(eval s e2)as[sv|]in Args;[|discriminate Args];injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
assert(Ls:FLOOKUP ls(strlit "dst")=Some(ValWord d) /\FLOOKUP ls(strlit "n")=Some(ValWord len)).
{ unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- _;split;reflexivity|discriminate Look]. }
assert(Small:w2n len+32<dimword 64/\w2n d+w2n len<=dimword 64)by(change(dimword 64)with 18446744073709551616;destruct Rm as[Rm|Rm];lia).
pose proof(YXV(set_locals ls(dec_clock s))z d(w2n len)v(proj1 Ls)ltac:(rewrite n2w_w2n;exact(proj2 Ls))(proj1 Small)(proj2 Small)Body)as Range.
split;[|reflexivity].
split;[exact(YI _ _ _ _ Body M)|split;[|split]].
- exact(eq_trans(YOk(set_locals ls(dec_clock s))z _(proj1 M)Body)G).
- exact(eq_trans(proj1(evaluate_invariants _ _ _ _ Body))D).
- intros a A;refine(eq_trans(Range a _)(K a A));destruct A as(Out&Lo),Rm as[Rm|Rm];lia.
Qed.
Lemma slot_value(d k:word 64):buffer d ->w2n k<w2n n ->w2n(d+k*esz)%w=w2n d+w2n k*w2n esz/\room(d+k*esz)%w(w2n esz).
Proof.
intros B K.
assert(Mul:(w2n k+1)*w2n esz<=w2n n*w2n esz)by(apply N.mul_le_mono_r;lia).
assert(P:w2n(k*esz)%w=w2n k*w2n esz)by(unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
assert(V:w2n(d+k*esz)%w=w2n d+w2n k*w2n esz).
{ unfold word_add;rewrite w2n_n2w,P;apply N.mod_small;change(dimword 64)with 18446744073709551616;destruct B as[->| ->];lia. }
split;[exact V|unfold room;rewrite V;destruct B as[->| ->];lia].
Qed.
  Definition fixed(s:state 64 F)(dst:word 64):=Ya s(strlit "n")n/\Ya s(strlit "esz")esz/\Ya s(strlit "dst")dst/\buffer dst.
Definition cursors(s:state 64 F)(m r:word 64):=Ya s(strlit "mid")m/\Ya s(strlit "right")r/\w2n m<=w2n r/\w2n r<=w2n n/\ exists i j k,Ya s(strlit "i")i/\Ya s(strlit "j")j/\Ya s(strlit "k")k/\ w2n k+w2n m=w2n i+w2n j/\w2n i<=w2n m/\w2n j<=w2n r/\w2n m<=w2n j.
Definition pass(dst m r:word 64)(s:state 64 F):=core s/\fixed s dst/\cursors s m r.
Lemma Yhsb(s t:state 64 F)dst m r:core t ->locals t=locals s ->pass dst m r s ->pass dst m r t.
Proof. intros C L(_&Fx&Cu);split;[exact C|];unfold fixed,cursors,Ya in*;rewrite L;exact(conj Fx Cu). Qed.
Lemma Yhsc(s t:state 64 F)dst m r:core t -> (forall k,List.In k[strlit "n";strlit "esz";strlit "dst";strlit "mid";strlit "right";strlit "i";strlit "j";strlit "k"] ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->pass dst m r s ->pass dst m r t.
Proof.
intros C L(_&Fx&Cu);split;[exact C|];unfold fixed,cursors,Ya in*.
rewrite !L by(cbn;tauto);split;[exact Fx|].
destruct Cu as(A1&A2&A3&A4&i&j&k&I&J&K&Rest).
split;[exact A1|split;[exact A2|split;[exact A3|split;[exact A4|]]]].
exists i,j,k;exact(conj I(conj J(conj K Rest))).
Qed.
Definition Yhsd:=Op Add[loc "dst";Panop Mul[loc "k";loc "esz"]].
Lemma slot_eval(s:state 64 F)dst k:fixed s dst ->Ya s(strlit "k")k ->eval s Yhsd=Some(ValWord(dst+k*esz)%w).
Proof.
intros(_&Ez&Ds&_)K;unfold Yhsd,loc;cbn[eval extra.OPT_MMAP];unfold Ya in*;rewrite Ez,Ds,K.
change(Some(ValWord(dst+(k*esz+n2w 0))%w)=Some(ValWord(dst+k*esz)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Definition bump key:prog 64:=Assign Local key(Op Add[Var Local key;Const(n2w 1)]).
Lemma Yhse(s t:state 64 F)key w:Ya s key w ->evaluate(bump key,s)=(None,t) ->t=set_var key(ValWord(w+n2w 1)%w)s.
Proof.
intros W Run;destruct(YEF _ _ _ _ Run)as(v&E& ->);cbn[eval extra.OPT_MMAP]in E;unfold Ya in W;rewrite W in E.
change(Some(ValWord(w+(n2w 1+n2w 0))%w)=Some v)in E;rewrite(proj1 WORD_ADD_0)in E;injection E as<-;reflexivity.
Qed.
  Lemma copy_row(s t:state 64 F)dst m r src2 sz(key:mlstring): (key=strlit "i" \/key=strlit "j") ->sz=loc "esz" ->pass dst m r s -> (forall i j,Ya s(strlit "i")i ->Ya s(strlit "j")j ->(key=strlit "i" ->w2n i<w2n m) /\(key=strlit "j" ->w2n j<w2n r)) ->forall a b,evaluate(panLang.Call(Some(None,None))(strlit "memcpy")[Yhsd;src2;sz],s)=(None,a) ->evaluate(bump key,a)=(None,b) ->evaluate(bump(strlit "k"),b)=(None,t) ->pass dst m r t.
Proof.
intros Key ->Inv Guard a b Copy Bump1 Bump2.
pose proof Inv as(C&Fx&Mi&Ri&MR&RN&i&j&k&I&J&K&Sum&Im&Jr&Mj).
destruct(Guard i j I J)as(Gi&Gj).
assert(Kn:w2n k<w2n n)by(destruct Key as[E|E];[specialize(Gi E)|specialize(Gj E)];lia).
destruct(slot_value dst k(proj2(proj2(proj2 Fx)))Kn)as(_&Rm).
destruct(Yhsa s a Yhsd src2(loc "esz")_ esz C(slot_eval s dst k Fx K)(proj1(proj2 Fx))Rm Copy)as(Ca&La).
pose proof(Yhsb s a dst m r Ca La Inv)as(_&Fa&Cua).
assert(Ia:Ya a(strlit "i")i)by(unfold Ya;rewrite La;exact I).
assert(Ja:Ya a(strlit "j")j)by(unfold Ya;rewrite La;exact J).
assert(Ka:Ya a(strlit "k")k)by(unfold Ya;rewrite La;exact K).
assert(Ma:Ya a(strlit "mid")m)by(unfold Ya;rewrite La;exact Mi).
assert(Ra:Ya a(strlit "right")r)by(unfold Ya;rewrite La;exact Ri).
destruct Fa as(F1&F2&F3&F4).
assert(Any:forall z,core(set_locals z a))by(intros z;exact(YhsZ a(set_locals z a)eq_refl eq_refl Ca)).
destruct Key as[-> | ->].
- pose proof(Yhse _ _ _ i Ia Bump1)as ->.
assert(Kb:Ya(set_var(strlit "i")(ValWord(i+n2w 1)%w)a)(strlit "k")k)by(unfold Ya;rewrite YmM by discriminate;exact Ka).
pose proof(Yhse _ _ _ k Kb Bump2)as ->.
split;[exact(Any _)|split].
+unfold fixed,Ya in*;rewrite !YmM by discriminate;auto.
+unfold cursors,Ya in*;rewrite !YmM by discriminate.
refine(conj Ma(conj Ra(conj MR(conj RN _)))).
exists(i+n2w 1)%w,j,(k+n2w 1)%w;looks.
specialize(Gi eq_refl);rewrite !YhsW by lia.
refine(conj eq_refl(conj Ja(conj eq_refl _)));lia.
- pose proof(Yhse _ _ _ j Ja Bump1)as ->.
assert(Kb:Ya(set_var(strlit "j")(ValWord(j+n2w 1)%w)a)(strlit "k")k)by(unfold Ya;rewrite YmM by discriminate;exact Ka).
pose proof(Yhse _ _ _ k Kb Bump2)as ->.
split;[exact(Any _)|split].
+unfold fixed,Ya in*;rewrite !YmM by discriminate;auto.
+unfold cursors,Ya in*;rewrite !YmM by discriminate.
refine(conj Ma(conj Ra(conj MR(conj RN _)))).
exists i,(j+n2w 1)%w,(k+n2w 1)%w;looks.
specialize(Gj eq_refl);rewrite !YhsW by lia.
refine(conj Ia(conj eq_refl(conj eq_refl _)));lia.
Qed.
Lemma Yhsf(s:state 64 F)i j m r w:Ya s(strlit "i")i ->Ya s(strlit "j")j ->Ya s(strlit "mid")m ->Ya s(strlit "right")r ->eval s(fst Y3K)=Some(ValWord w) ->w<>n2w 0 ->word_lt i m=true/\word_lt j r=true.
Proof.
intros I J Mi Ri E Ne;unfold Ya in*.
change(fst Y3K)with(Op And[Cmp NotEqual(Const(n2w 0))(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "mid")));Cmp NotEqual(Const(n2w 0))(Cmp Less(Var Local(strlit "j"))(Var Local(strlit "right")))]:exp 64)in E.
cbn[eval extra.OPT_MMAP]in E;rewrite I,J,Mi,Ri in E;cbn[ValWord word_cmp]in E.
destruct(word_lt i m),(word_lt j r);[split;reflexivity|exfalso..];apply Ne;injection E as<-;vm_compute;reflexivity.
Qed.
Lemma Yhsg(s:state 64 F)x y a b w:Ya s x a ->Ya s y b ->eval s(Cmp Less(Var Local x)(Var Local y))=Some(ValWord w) ->w<>n2w 0 ->word_lt a b=true.
Proof.
intros A B E Ne;unfold Ya in*;cbn[eval]in E;rewrite A,B in E;cbn[ValWord word_cmp]in E.
destruct(word_lt a b);[reflexivity|exfalso;apply Ne;injection E as<-;reflexivity].
Qed.
Lemma Yhsh dst m r(s:state 64 F):pass dst m r s ->pass dst m r(dec_clock s).
Proof. intros I;refine(Yhsb s(dec_clock s)dst m r(YhsZ s(dec_clock s)eq_refl eq_refl(proj1 I))eq_refl I). Qed.
Lemma Yhsi dst m r(s t:state 64 F):pass dst m r s ->evaluate(YAf Yb03,s)=(None,t) ->pass dst m r t.
Proof.
intros I Run;refine(proj1(YhsX(pass dst m r)(fst Yb03)(snd Yb03)ltac:(vm_compute;reflexivity)(Yhsh dst m r)(fun _=>eq_refl)_ s t I Run)).
clear s t I Run;intros s t w I G Ne Run.
change(snd Yb03)with(Seq(panLang.Call(Some(None,None))(strlit "memcpy")[Yhsd;Op Add[loc "src";Panop Mul[loc "i";loc "esz"]];loc "esz"]) (Seq(bump(strlit "i"))(bump(strlit "k"))))in Run.
destruct(seq_none _ _ _ _ Run)as(a&R1&Rest);destruct(seq_none _ _ _ _ Rest)as(b&R2&R3).
pose proof I as(_&_&Mi&Ri&MR&RN&_).
refine(copy_row s t dst m r _ _(strlit "i")(or_introl eq_refl)eq_refl I _ a b R1 R2 R3).
intros i j Hi Hj;split;[intros _|discriminate].
pose proof(Yhsg s _ _ i m w Hi Mi G Ne)as L.
destruct I as(_&_&_&_&_&_&i' &j' &k' &I' &J' &K' &Sum&Im&Jr&Mj).
unfold Ya in Hi,I';rewrite Hi in I';injection I' as<-.
rewrite small_less in L by lia;apply N.ltb_lt in L;exact L.
Qed.
Lemma Yhsj dst m r(s t:state 64 F):pass dst m r s ->evaluate(YAf Yb04,s)=(None,t) ->pass dst m r t.
Proof.
intros I Run;refine(proj1(YhsX(pass dst m r)(fst Yb04)(snd Yb04)ltac:(vm_compute;reflexivity)(Yhsh dst m r)(fun _=>eq_refl)_ s t I Run)).
clear s t I Run;intros s t w I G Ne Run.
change(snd Yb04)with(Seq(panLang.Call(Some(None,None))(strlit "memcpy")[Yhsd;Op Add[loc "src";Panop Mul[loc "j";loc "esz"]];loc "esz"]) (Seq(bump(strlit "j"))(bump(strlit "k"))))in Run.
destruct(seq_none _ _ _ _ Run)as(a&R1&Rest);destruct(seq_none _ _ _ _ Rest)as(b&R2&R3).
pose proof I as(_&_&Mi&Ri&MR&RN&_).
refine(copy_row s t dst m r _ _(strlit "j")(or_intror eq_refl)eq_refl I _ a b R1 R2 R3).
intros i j Hi Hj;split;[discriminate|intros _].
pose proof(Yhsg s _ _ j r w Hj Ri G Ne)as L.
destruct I as(_&_&_&_&_&_&i' &j' &k' &I' &J' &K' &Sum&Im&Jr&Mj).
unfold Ya in Hj,J';rewrite Hj in J';injection J' as<-.
rewrite small_less in L by lia;apply N.ltb_lt in L;exact L.
Qed.
Example gt_reads:Ymo(fun _=>false)(Yh guestFn_bal_sort_gt)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yhsk dst m r(s t:state 64 F):code t=code s ->Yl t=Yl s -> (forall k,List.In k[strlit "n";strlit "esz";strlit "dst";strlit "mid";strlit "right";strlit "i";strlit "j";strlit "k"] ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->pass dst m r s ->pass dst m r t.
Proof. intros C E L I;exact(Yhsc s t dst m r(YhsZ s t C E(proj1 I))L I). Qed.
Definition Yhsl:=If(Cmp Equal(loc "gt")(Const(n2w 0))) (Seq(panLang.Call(Some(None,None))(strlit "memcpy")[Yhsd;loc "a";loc "esz"])(bump(strlit "i"))) (Seq(panLang.Call(Some(None,None))(strlit "memcpy")[Yhsd;loc "b";loc "esz"])(bump(strlit "j"))).
Lemma Yhsm(s u:state 64 F)key x:key<>x ->FLOOKUP(locals(YcU s u key))x=FLOOKUP(locals u)x.
Proof.
intros Ne;unfold YcU,res_var;cbn[set_locals locals].
destruct(FLOOKUP(locals s)key);[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];destruct(decide _);congruence.
Qed.
Lemma Yhsn k:List.In k[strlit "a";strlit "b";strlit "gt"] ->List.In k[strlit "n";strlit "esz";strlit "dst";strlit "mid";strlit "right";strlit "i";strlit "j";strlit "k"] ->False.
Proof.
intros A B;cbn[List.In]in A;repeat(destruct A as[A|A];[subst k;cbn[List.In]in B;repeat(destruct B as[B|B];[discriminate B|]);exact B|]);exact A.
Qed.
Lemma Yhso dst m r(s u:state 64 F)key:List.In key[strlit "a";strlit "b";strlit "gt"] ->pass dst m r u ->pass dst m r(YcU s u key).
Proof.
intros In I;refine(Yhsk dst m r u(YcU s u key)eq_refl eq_refl _ I);intros k K;apply Yhsm;intros ->;exact(Yhsn _ In K).
Qed.
Lemma Yhsp dst m r(u:state 64 F)key v:List.In key[strlit "a";strlit "b";strlit "gt"] ->pass dst m r u ->pass dst m r(set_var key v u).
Proof.
intros In I;refine(Yhsk dst m r u(set_var key v u)eq_refl eq_refl _ I);intros k K;rewrite look;destruct(decide _)as[->|];[|reflexivity].
exfalso;exact(Yhsn _ In K).
Qed.
Lemma Yhsq dst m r(s t:state 64 F):pass dst m r s ->evaluate(YAf Y3K,s)=(None,t) ->pass dst m r t.
Proof.
intros I Run;refine(proj1(YhsX(pass dst m r)(fst Y3K)(snd Y3K)ltac:(vm_compute;reflexivity)(Yhsh dst m r)(fun _=>eq_refl)_ s t I Run)).
clear s t I Run;intros s t w I G Ne Run.
change(snd Y3K)with(Dec(strlit "a")One(Op Add[loc "src";Panop Mul[loc "i";loc "esz"]])(Dec(strlit "b")One(Op Add[loc "src";Panop Mul[loc "j";loc "esz"]]) (DecCall(strlit "gt")One(strlit "bal_sort_gt")[loc "a";loc "b";loc "kind"](Seq Yhsl(bump(strlit "k"))))))in Run.
pose proof I as(_&_&Mi&Ri&MR&RN&i&j&k&Hi&Hj&Hk&Sum&Im&Jr&Mj).
destruct(Yhsf s i j m r w Hi Hj Mi Ri G Ne)as(L1&L2).
rewrite small_less in L1 by lia;rewrite small_less in L2 by lia;apply N.ltb_lt in L1,L2.
destruct(YdV _ _ _ _ _ _ Run)as(va&u1&_&Run1& ->);clear Run.
destruct(YdV _ _ _ _ _ _ Run1)as(vb&u2&_&Run2& ->);clear Run1.
destruct(Yhl _ _ _ _ _ _ _ Run2)as(vs&b&ls&rt&gv&z&u3&Args&Look&Cmp1&Run3& ->);clear Run2.
apply Yhso;[cbn;tauto|];apply Yhso;[cbn;tauto|];apply Yhso;[cbn;tauto|].
set(s2:=set_var(strlit "b")vb(set_var(strlit "a")va s))in*.
assert(I2:pass dst m r s2)by(unfold s2;apply Yhsp;[cbn;tauto|];apply Yhsp;[cbn;tauto|exact I]).
assert(Cu:cursors s2 m r)by exact(proj2(proj2 I2)).
assert(Fn:FLOOKUP Yi(strlit "bal_sort_gt")=Some([(strlit "a",One);(strlit "b",One);(strlit "kind",One)],(Yh guestFn_bal_sort_gt,One)))by(vm_compute;reflexivity).
pose proof(proj1(proj1 I2))as M2.
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M2)Fn Look)as ->.
pose proof(YF5(Yh guestFn_bal_sort_gt)gt_reads(set_locals ls(dec_clock s2))z _(proj1 M2)Cmp1)as Fz.
pose proof(YI _ _ _ _ Cmp1 M2)as Mz.
assert(I3:pass dst m r(set_locals(locals s2)z)).
{ refine(Yhsb s2(set_locals(locals s2)z)dst m r(YhsZ s2(set_locals(locals s2)z)_ _(proj1 I2))eq_refl I2);[exact(eq_trans(proj1 Mz)(eq_sym(proj1 M2)))|exact Fz]. }
set(s3:=set_var(strlit "gt")gv(set_locals(locals s2)z))in*.
assert(I4:pass dst m r s3)by(unfold s3;apply Yhsp;[cbn;tauto|exact I3]).
assert(Hi3:Ya s3(strlit "i")i)by(unfold Ya,s3,s2;rewrite look;change(locals(set_locals(locals(set_var(strlit "b")vb(set_var(strlit "a")va s)))z))with(locals(set_var(strlit "b")vb(set_var(strlit "a")va s)));looks;exact Hi).
assert(Hj3:Ya s3(strlit "j")j)by(unfold Ya,s3,s2;rewrite look;change(locals(set_locals(locals(set_var(strlit "b")vb(set_var(strlit "a")va s)))z))with(locals(set_var(strlit "b")vb(set_var(strlit "a")va s)));looks;exact Hj).
destruct(seq_none _ _ _ _ Run3)as(c&Choice&R3).
assert(Lim:forall key i0 j0,Ya s3(strlit "i")i0 ->Ya s3(strlit "j")j0 ->(key=strlit "i" ->w2n i0<w2n m) /\(key=strlit "j" ->w2n j0<w2n r)).
{ intros key i0 j0 X Y;unfold Ya in X,Y,Hi3,Hj3;rewrite Hi3 in X;rewrite Hj3 in Y;injection X as<-;injection Y as<-;split;intros _;assumption. }
unfold Yhsl in Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice.
destruct(eval s3 _)as[[[g]|vs'|nm fs]|]in Choice;try discriminate Choice.
destruct(negb _)in Choice;destruct(seq_none _ _ _ _ Choice)as(e&R1&R2).
- exact(copy_row s3 u3 dst m r _ _(strlit "i")(or_introl eq_refl)eq_refl I4(Lim _)e c R1 R2 R3).
- exact(copy_row s3 u3 dst m r _ _(strlit "j")(or_intror eq_refl)eq_refl I4(Lim _)e c R1 R2 R3).
Qed.
  Lemma Yhsr key x y body(s t:state 64 F)a b:key=strlit "mid" \/key=strlit "right" ->Ya s x a ->Ya s y b ->Ya s(strlit "n")n ->evaluate(Yb0B key x y body,s)=(None,t) ->exists mid out,evaluate(body,mid)=(None,out) /\t=YcU s out key/\code mid=code s/\Yl mid=Yl s/\ Ya mid key(clipped n a b) /\(forall k,k<>key ->FLOOKUP(locals mid)k=FLOOKUP(locals s)k).
Proof.
intros Key A B N E;assert(Diff:key<>strlit "n")by(destruct Key as[->| ->];discriminate).
destruct(YdV _ _ _ _ _ _ E)as(v&z&V&SQ&End).
cbn[eval extra.OPT_MMAP]in V;unfold Ya in A,B;rewrite A,B in V.
change(Some(ValWord(a+(b+n2w 0))%w)=Some v)in V;rewrite(proj1 WORD_ADD_0)in V;injection V as<-.
destruct(seq_none _ _ _ _ SQ)as(mid&C&Tail).
set(entry:=set_var key(ValWord(a+b)%w)s)in*.
assert(Kept:forall k,k<>key ->FLOOKUP(locals entry)k=FLOOKUP(locals s)k)by(intros k K;unfold entry;rewrite look;destruct(decide _);congruence).
assert(Ne:Ya entry(strlit "n")n)by(unfold Ya;rewrite Kept by congruence;exact N).
assert(Ve:Ya entry key(a+b)%w)by(unfold Ya,entry;rewrite look;destruct(decide _);congruence).
destruct(Yb0C key entry mid n _ Diff Ne Ve C)as(Vm&Rest).
assert(Fr:code mid=code entry/\Yl mid=Yl entry).
{ unfold Yb0A in C;rewrite evaluate_eqn in C;cbn[evaluate_body]in C.
destruct(eval entry _)as[[[g]|vs|nm fs]|]in C;try discriminate C.
destruct(negb _)in C.
- destruct(YEF _ _ _ _ C)as(v&_& ->);split;reflexivity.
- rewrite evaluate_eqn in C;cbn[evaluate_body]in C;injection C as<-;split;reflexivity. }
exists mid,z;split;[exact Tail|split;[exact End|split;[exact(proj1 Fr)|split;[exact(proj2 Fr)|split;[exact Vm|]]]]].
intros k K;rewrite Rest,Kept by exact K;reflexivity.
Qed.
Lemma Yhss(s u:state 64 F)key:core u ->core(YcU s u key).
Proof. exact(YhsZ u(YcU s u key)eq_refl eq_refl). Qed.
Lemma Yhst(s t:state 64 F)dst left width:core s ->fixed s dst ->Ya s(strlit "left")left ->Ya s(strlit "width")width ->w2n left<w2n n ->w2n width<=8589934592 ->evaluate(snd YPs,s)=(None,t) ->core t.
Proof.
intros C(N1&Ez&Ds&Bf)L W Less Wide Run;rewrite Yb0F in Run.
destruct(Yhsr(strlit "mid")_ _ _ _ _ _ _(or_introl eq_refl)L W N1 Run)as(a&o&Next& -> &Ca&Fa&Mid&Ka).
assert(Wa:Ya a(strlit "width")width)by(unfold Ya;rewrite Ka by discriminate;exact W).
assert(Na:Ya a(strlit "n")n)by(unfold Ya;rewrite Ka by discriminate;exact N1).
destruct(Yhsr(strlit "right")_ _ _ _ _ _ _(or_intror eq_refl)Mid Wa Na Next)as(c&d&End& -> &Cc&Fc&Right&Kc).
apply Yhss,Yhss.
set(m:=clipped n left width)in*;set(r:=clipped n m width)in*.
assert(Vm:w2n m=N.min(w2n n)(w2n left+w2n width))by(apply Yb0J;lia).
assert(Vr:w2n r=N.min(w2n n)(w2n m+w2n width))by(apply Yb0J;lia).
assert(Get:forall k v,k<>strlit "mid" ->k<>strlit "right" ->Ya s k v ->Ya c k v).
{ intros k v K1 K2 H0;unfold Ya;rewrite Kc by exact K2;rewrite Ka by exact K1;exact H0. }
assert(Mc:Ya c(strlit "mid")m)by(unfold Ya;rewrite Kc by discriminate;exact Mid).
assert(Lc:Ya c(strlit "left")left)by(apply Get;[discriminate|discriminate|exact L]).
assert(Core:core c)by exact(YhsZ s c(eq_trans Cc Ca)(eq_trans Fc Fa)C).
change Yb0E with(Dec(strlit "i")One(loc "left") (Dec(strlit "j")One(loc "mid")(Dec(strlit "k")One(loc "left") (Seq(YAf Y3K)(Seq(YAf Yb03)(Seq(YAf Yb04)Yb0G))))))in End.
destruct(YdV _ _ _ _ _ _ End)as(vi&u1&Ei&Run1& ->);clear End.
change(FLOOKUP(locals c)(strlit "left")=Some vi)in Ei;unfold Ya in Lc;rewrite Lc in Ei;injection Ei as<-.
destruct(YdV _ _ _ _ _ _ Run1)as(vj&u2&Ej&Run2& ->);clear Run1.
change(FLOOKUP(locals(set_var(strlit "i")(ValWord left)c))(strlit "mid")=Some vj)in Ej;rewrite look in Ej.
destruct(decide _)as[Bad|_]in Ej;[discriminate Bad|];unfold Ya in Mc;rewrite Mc in Ej;injection Ej as<-.
destruct(YdV _ _ _ _ _ _ Run2)as(vk&u3&Ek&Run3& ->);clear Run2.
change(FLOOKUP(locals(set_var(strlit "j")(ValWord m)(set_var(strlit "i")(ValWord left)c)))(strlit "left")=Some vk)in Ek;rewrite !look in Ek.
destruct(decide _)as[Bad|_]in Ek;[discriminate Bad|];destruct(decide _)as[Bad|_]in Ek;[discriminate Bad|];rewrite Lc in Ek;injection Ek as<-.
do 3 apply Yhss.
destruct(seq_none _ _ _ _ Run3)as(x1&R1&Q1);destruct(seq_none _ _ _ _ Q1)as(x2&R2&Q2);destruct(seq_none _ _ _ _ Q2)as(x3&R3&R4).
lazymatch type of R1 with evaluate(_,?st)=_=>set(e:=st)in*end.
assert(I0:pass dst m r e).
{ split;[exact(YhsZ c e eq_refl eq_refl Core)|split].
- unfold fixed,Ya,e;rewrite !look;looks.
refine(conj(Get _ _ _ _ N1)(conj(Get _ _ _ _ Ez)(conj(Get _ _ _ _ Ds)Bf)));discriminate.
- unfold cursors,Ya,e;rewrite !look;looks.
refine(conj Mc(conj Right(conj _(conj _ _))));[lia|lia|].
exists left,m,left;refine(conj eq_refl(conj eq_refl(conj eq_refl _)));lia. }
pose proof(Yhsj dst m r _ _(Yhsi dst m r _ _(Yhsq dst m r _ _ I0 R1)R2)R3)as I3.
destruct(YEF _ _ _ _ R4)as(v&_& ->).
exact(YhsZ x3 _ eq_refl eq_refl(proj1 I3)).
Qed.
Definition Yhsu(dst width:word 64)(s:state 64 F):=core s/\fixed s dst/\Ya s(strlit "width")width/\exists l,Ya s(strlit "left")l/\w2n l<=w2n n.
Lemma Yhsv(s t:state 64 F)dst width:0<w2n width<=4294967296 ->Yhsu dst width s ->evaluate(YAf YPs,s)=(None,t) ->Yhsu dst width t.
Proof.
intros Wide I Run;refine(proj1(YhsX(Yhsu dst width)(fst YPs)(snd YPs)ltac:(vm_compute;reflexivity)_(fun _=>eq_refl)_ s t I Run)).
{ intros x(C&R);exact(conj(YhsZ x(dec_clock x)eq_refl eq_refl C)R). }
clear s t I Run;intros s t w(C&Fx&W&l&L&Le)G Ne Run.
pose proof(Yhsg s _ _ l n w L(proj1 Fx)G Ne)as Lt.
rewrite small_less in Lt by lia;apply N.ltb_lt in Lt.
split;[exact(Yhst s t dst l width C Fx L W Lt ltac:(lia)Run)|].
destruct Fx as(F1&F2&F3&F4).
assert(Keep:forall key v,QaO.framed key(snd YPs)=true ->Ya s key v ->Ya t key v)by(intros key v K H0;exact(kept_word key _ s t v K Run H0)).
split;[split;[|split;[|split]];[..|exact F4];apply Keep;try assumption;vm_compute;reflexivity|].
split;[apply Keep;[vm_compute;reflexivity|exact W]|].
destruct(Yb0K s t l width n L W F1 Lt Wide Nsmall Run)as(next&Nx&V&_).
exists next;split;[exact Nx|lia].
Qed.
Definition passes(s:state 64 F):=core s/\Ya s(strlit "n")n/\Ya s(strlit "esz")esz/\Ya s(strlit "p")p/\ (exists a b,Ya s(strlit "src")a/\Ya s(strlit "dst")b/\buffer a/\buffer b) /\ exists w,Ya s(strlit "width")w/\0<w2n w<=8589934592.
Lemma Yhsw(s t:state 64 F):passes s ->evaluate(YAf Yty,s)=(None,t) ->passes t.
Proof.
intros I Run;refine(proj1(YhsX passes(fst Yty)(snd Yty)ltac:(vm_compute;reflexivity)_(fun _=>eq_refl)_ s t I Run)).
{ intros x(C&R);exact(conj(YhsZ x(dec_clock x)eq_refl eq_refl C)R). }
clear s t I Run;intros s t g(C&N1&Ez&P1& (a&b&Sa&Db&Ba&Bb) &w&W&Wp)G Ne Run.
pose proof(Yhsg s _ _ w n g W N1 G Ne)as Lt.
rewrite small_less in Lt by lia;apply N.ltb_lt in Lt.
pose proof(Yb09 s t w W Run)as Wt.
assert(Keep:forall key v,QaO.framed key(snd Yty)=true ->Ya s key v ->Ya t key v)by(intros key v K H0;exact(kept_word key _ s t v K Run H0)).
assert(Nt:Ya t(strlit "n")n)by(apply Keep;[vm_compute;reflexivity|exact N1]).
assert(Et:Ya t(strlit "esz")esz)by(apply Keep;[vm_compute;reflexivity|exact Ez]).
assert(Pt:Ya t(strlit "p")p)by(apply Keep;[vm_compute;reflexivity|exact P1]).
rewrite Yb08 in Run.
destruct(YdV _ _ _ _ _ _ Run)as(v0' &out&V&SeqRun& ->);clear Run;cbn[eval]in V;injection V as<-.
destruct(seq_none _ _ _ _ SeqRun)as(mid&Pre&Tail).
change Yb05 with(YAf YPs)in Pre.
assert(I0:Yhsu b w(set_var(strlit "left")(ValWord(n2w 0))s)).
{ split;[exact(YhsZ s _ eq_refl eq_refl C)|split;[|split]].
- unfold fixed,Ya;rewrite !look;looks;auto.
- unfold Ya;rewrite look;looks;exact W.
- exists(n2w 0);split;[unfold Ya;rewrite look;looks;reflexivity|apply N.le_0_l]. }
pose proof(Yhsv _ _ b w ltac:(lia)I0 Pre)as(Cm& (_&_&Dm&_) &_).
assert(Sm:Ya mid(strlit "src")a).
{ refine(kept_word(strlit "src")(YAf YPs)_ mid a _ Pre _);[vm_compute;reflexivity|unfold Ya;rewrite look;looks;exact Sa]. }
destruct(YdV _ _ _ _ _ _ Tail)as(tmp&e&Tmp&Swaps& ->).
change(FLOOKUP(locals mid)(strlit "src")=Some tmp)in Tmp;unfold Ya in Sm,Dm;rewrite Sm in Tmp;injection Tmp as<-.
destruct(seq_none _ _ _ _ Swaps)as(x1&A1&Q1);destruct(seq_none _ _ _ _ Q1)as(x2&A2&A3).
destruct(YEF _ _ _ _ A1)as(y1&E1& ->).
change(FLOOKUP(locals(set_var(strlit "swap")(ValWord a)mid))(strlit "dst")=Some y1)in E1;rewrite look in E1;destruct(decide _)as[Bad|_]in E1;[discriminate Bad|].
rewrite Dm in E1;injection E1 as<-.
destruct(YEF _ _ _ _ A2)as(y2&E2& ->).
change(FLOOKUP(locals(set_var(strlit "src")(ValWord b)(set_var(strlit "swap")(ValWord a)mid)))(strlit "swap")=Some y2)in E2;rewrite !look in E2.
destruct(decide _)as[Bad|_]in E2;[discriminate Bad|];destruct(decide _)as[_|Bad]in E2;[|exfalso;apply Bad;reflexivity];injection E2 as<-.
destruct(YEF _ _ _ _ A3)as(y3&_& ->).
split;[apply Yhss,Yhss;exact(YhsZ mid _ eq_refl eq_refl Cm)|].
split;[exact Nt|split;[exact Et|split;[exact Pt|split]]].
- exists b,a;unfold Ya;rewrite !Yhsm by discriminate;rewrite !look;looks.
exact(conj eq_refl(conj eq_refl(conj Bb Ba))).
- exists(w*n2w 2)%w;split;[exact Wt|].
assert(V:w2n(w*n2w 2)%w=w2n w*2)by(unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;change(w2n(n2w 2:word 64))with 2;lia).
rewrite V;lia.
Qed.
End Sort.
Lemma Yhsx {F}a b(s t:state 64 F)v:ordinary_with_bytes a=true ->evaluate(Seq a b,s)=(Some(panSem.Return v),t) ->exists u,evaluate(a,s)=(None,u) /\evaluate(b,u)=(Some(panSem.Return v),t).
Proof.
intros Ord Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(a,s))as[[r|]u]eqn:A in Run;[|exists u;exact(conj A Run)].
pose proof(YfQ a Ord _ _ _ A)as X;injection Run as -> <-;exact(False_rect _ X).
Qed.
Lemma Yhsy {F}(s t:state 64 F)w v:Ya s(strlit "m")w ->evaluate(Yh guestFn_heap_release,s)=(Some(panSem.Return v),t) ->memory t=memory s/\globals t=globals s|+(strlit "heap_ptr",ValWord w).
Proof.
intros W R;unfold Yh in R;cbn[guestFn_heap_release body]in R.
rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite fix_clock_evaluate in R.
rewrite(evaluate_eqn(Assign _ _ _))in R;cbn[evaluate_body eval lookup_kvar]in R;unfold Ya in W;rewrite W in R.
destruct(is_valid_value _ _ _ _)in R;[|discriminate R];rewrite evaluate_eqn in R;cbn[evaluate_body eval]in R.
destruct(_<=?_)in R;[injection R as _<-|discriminate R];split;reflexivity.
Qed.
Lemma Yhsz {F}(g:fmap decname(panSem.v 64))(s:state 64 F)q h:globals s=g ->Yn s h -> (g|+(strlit "heap_ptr",ValWord q))|+(strlit "heap_ptr",ValWord h)=g.
Proof.
intros<- H;apply fmap_eq_flookup;intros x;rewrite !FLOOKUP_UPDATE;unfold Yn in H.
destruct(decide _)as[<-|];[exact(eq_sym H)|reflexivity].
Qed.
  Theorem Yht0 {F}(s t:state 64 F)p n esz h ret:mapped s ->Yn s h ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->Ya s(strlit "esz")esz ->0<w2n esz<=64 ->w2n n<=4294967296 ->w2n p+w2n n*w2n esz<=w2n h ->w2n h<=w2n Yy ->evaluate(Yh guestFn_sort_elems,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\memaddrs t=memaddrs s/\forall a,YhsY p n esz h a ->memory t a=memory s a.
Proof.
intros M H P N1 Ez Esz Small Fit Lim Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(Hl:w2n Yy=2952790016)by(vm_compute;reflexivity).
assert(Goal2:globals t=globals s/\forall a,YhsY p n esz h a ->memory t a=memory s a);[|exact(conj(proj1 Goal2)(conj Dom(proj2 Goal2)))].
change(Yh guestFn_sort_elems)with(Seq(If(Cmp Lower(loc "n")(Const(n2w 2)))(panLang.Return(Const(n2w 0)))panLang.Skip) (DecCall(strlit "mark")One(strlit "heap_mark")[] (DecCall(strlit "aux")One(strlit "alloc")[Panop Mul[loc "n";loc "esz"]] (Dec(strlit "src")One(loc "p")(Dec(strlit "dst")One(loc "aux")(Dec(strlit "width")One(Const(n2w 1)) (Seq(YAf Yty) (Seq(If(Cmp NotEqual(loc "src")(loc "p"))(panLang.Call(Some(None,None))(strlit "memcpy")[loc "p";loc "src";Panop Mul[loc "n";loc "esz"]])panLang.Skip) (Seq(panLang.Call(Some(None,None))(strlit "heap_release")[loc "mark"])(panLang.Return(Const(n2w 0))))))))))))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(If _ _ _,s))as[r0 u]eqn:First in Run.
rewrite evaluate_eqn in First;cbn[evaluate_body]in First.
destruct(eval s _)as[[[g]|vs|nm fs]|]in First;try(injection First as<- <-;discriminate Run).
destruct(negb _)in First.
{ destruct r0 as[r0|];[|exfalso;rewrite evaluate_eqn in First;cbn[evaluate_body]in First;destruct(eval s _)in First;[destruct(_<=?_)in First|];discriminate First].
injection Run as -> <-;pose proof(Yj6 _ _ _ _ First)as E.
split;[exact(f_equal(@globals _ _)E)|intros a _;exact(f_equal(fun q:state 64 F=>memory q a)E)]. }
rewrite evaluate_eqn in First;cbn[evaluate_body]in First;injection First as<- <-.
destruct(Ycdi s t _ h ret M H Run)as(b&fin&Mb&Lb&MG&Run1&Mt&Gt);clear Run.
pose proof(f_equal fst MG)as Me;pose proof(f_equal snd MG)as Gl;cbn[fst snd Yx]in Me,Gl.
assert(Get:forall k v,k<>strlit "mark" ->Ya s k v ->Ya b k v).
{ intros k v Ne V;unfold Ya;rewrite Lb,FLOOKUP_UPDATE;destruct(decide _);[congruence|exact V]. }
assert(Mk:Ya b(strlit "mark")h)by(unfold Ya;rewrite Lb,FLOOKUP_UPDATE;destruct(decide _);congruence).
pose proof(Get(strlit "p")p ltac:(discriminate)P)as Pb;pose proof(Get(strlit "n")n ltac:(discriminate)N1)as Nb;pose proof(Get(strlit "esz")esz ltac:(discriminate)Ez)as Eb.
destruct(Ybd _ _ _ _ _ _ _ _ Run1)as(vs1&bd&ls&rt&aux&z&u1&Args&Look&Al&Run2&Ef);clear Run1.
assert(Ev:forall x:state 64 F,Ya x(strlit "n")n ->Ya x(strlit "esz")esz ->eval x(Panop Mul[loc "n";loc "esz"])=Some(ValWord(n*esz)%w)).
{ intros x Nx Ex;unfold loc;cbn[eval extra.OPT_MMAP];unfold Ya in*;rewrite Nx,Ex;reflexivity. }
cbn[extra.OPT_MMAP]in Args;rewrite(Ev b Nb Eb)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
assert(Ln:FLOOKUP ls(strlit "n")=Some(ValWord(n*esz)%w)).
{ unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- _;reflexivity|discriminate Look]. }
destruct(YdU(set_locals ls(dec_clock b))z(n*esz)%w aux(proj1 Mb)Ln Al)as(h' &H' &Grow&Hi& -> &Mz&Gz).
change(FLOOKUP(globals b)(strlit "heap_ptr")=Some(ValWord h'))in H';rewrite Gl in H';unfold Yn in H;rewrite H in H';injection H' as<-.
change(memory z=memory b)in Mz;change(globals z=globals b|+(strlit "heap_ptr",ValWord(Yac h(n*esz)%w)))in Gz.
assert(Bytes:w2n(n*esz)%w=w2n n*w2n esz)by(unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
specialize(Grow Lim);rewrite Bytes in Grow.
pose proof(YI _ _ _ _ Al Mb)as Mz'.
set(v0:=set_var(strlit "aux")(ValWord h)(set_locals(locals b)z))in*.
assert(Top:w2n h+w2n n*w2n esz<=2952790016)by lia.
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(x1&w1&E1&Run3& ->);clear Run2.
destruct(returned_decl _ _ _ _ _ _ _ Run3)as(x2&w2&E2&Run4& ->);clear Run3.
destruct(returned_decl _ _ _ _ _ _ _ Run4)as(x3&w3&E3&Run5& ->);clear Run4.
assert(V0:forall k v,k<>strlit "aux" ->Ya b k v ->Ya v0 k v).
{ intros k v Ne V;unfold Ya,v0;rewrite look;destruct(decide _);[congruence|exact V]. }
change(FLOOKUP(locals v0)(strlit "p")=Some x1)in E1;pose proof(V0(strlit "p")p ltac:(discriminate)Pb)as P0;unfold Ya in P0;rewrite P0 in E1;injection E1 as<-.
change(FLOOKUP(locals(set_var(strlit "src")(ValWord p)v0))(strlit "aux")=Some x2)in E2;unfold v0 in E2;rewrite !look in E2.
destruct(decide _)as[Bad|_]in E2;[discriminate Bad|];destruct(decide _)as[_|Bad]in E2;[|exfalso;apply Bad;reflexivity];injection E2 as<-.
cbn[eval]in E3;injection E3 as<-.
lazymatch type of Run5 with evaluate(_,?st)=_=>set(e:=st)in*end.
assert(C0:core v0 p n esz h v0)by(split;[exact Mz'|split;[reflexivity|split;[reflexivity|reflexivity]]]).
assert(I0:passes v0 p n esz h e).
{ split;[exact(YhsZ v0 p n esz h v0 e eq_refl eq_refl C0)|].
assert(Ge:forall k v,k<>strlit "src" ->k<>strlit "dst" ->k<>strlit "width" ->Ya v0 k v ->Ya e k v).
{ intros k v K1 K2 K3 V;unfold Ya,e;rewrite !look;repeat(destruct(decide _);[congruence|]);exact V. }
pose proof(V0(strlit "n")n ltac:(discriminate)Nb)as N0;pose proof(V0(strlit "esz")esz ltac:(discriminate)Eb)as E0.
refine(conj(Ge(strlit "n")n ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)N0)(conj(Ge(strlit "esz")esz ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)E0) (conj(Ge(strlit "p")p ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)P0)(conj _ _)))).
- exists p,h;unfold Ya,e;split;[looks;reflexivity|split;[looks;reflexivity|split;[left;reflexivity|right;reflexivity]]].
- exists(n2w 1);unfold Ya,e;split;[looks;reflexivity|change(w2n(n2w 1:word 64))with 1;lia]. }
destruct(Yhsx(YAf Yty)_ _ _ _ ltac:(vm_compute;reflexivity)Run5)as(y1&Loop&Run6);clear Run5.
pose proof(Yhsw v0 p n esz h Esz Small Fit Top _ _ I0 Loop)as(Cy&Ny&Ey&Py& (sa&da&Sy&_&Bs&_) &_).
assert(My:Ya y1(strlit "mark")h).
{ refine(kept_word(strlit "mark")(YAf Yty)e y1 h _ Loop _);[vm_compute;reflexivity|].
unfold Ya,e,v0;looks;exact Mk. }
lazymatch type of Run6 with evaluate(Seq ?a ?b,_)=_=>destruct(YaE a b _ _ _ eq_refl Run6)as(y2&Copy&Run7)end;clear Run6.
assert(C2:core v0 p n esz h y2/\locals y2=locals y1).
{ rewrite evaluate_eqn in Copy;cbn[evaluate_body]in Copy.
destruct(eval y1 _)as[[[g2]|vs|nm fs]|]in Copy;try discriminate Copy.
destruct(negb _)in Copy.
- refine(Yhsa v0 p n esz h Esz Small Fit Top y1 y2(loc "p")(loc "src")(Panop Mul[loc "n";loc "esz"])p(n*esz)%w Cy Py(Ev y1 Ny Ey)_ Copy).
left;rewrite Bytes;lia.
- rewrite evaluate_eqn in Copy;cbn[evaluate_body]in Copy;injection Copy as<-;exact(conj Cy eq_refl). }
destruct C2 as(C2&L2).
lazymatch type of Run7 with evaluate(Seq ?a ?b,_)=_=>destruct(YaE a b _ _ _ eq_refl Run7)as(y3&Rel&Last)end;clear Run7.
destruct(call_none _ _ _ _ Rel)as(bd2&ls2&rt2&rv2&z2& (vs2&Args2&Look2&_) &Body2& ->).
assert(My2:Ya y2(strlit "mark")h)by(unfold Ya;rewrite L2;exact My).
cbn[extra.OPT_MMAP]in Args2;change(eval y2(loc "mark"))with(FLOOKUP(locals y2)(strlit "mark"))in Args2;unfold Ya in My2;rewrite My2 in Args2;injection Args2 as<-.
assert(Fr:FLOOKUP Yi(strlit "heap_release")=Some([(strlit "m",One)],(Yh guestFn_heap_release,One)))by(vm_compute;reflexivity).
destruct C2 as(M2&G2&D2&K2).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M2)Fr Look2)as ->.
assert(Lm:FLOOKUP ls2(strlit "m")=Some(ValWord h)).
{ unfold lookup_code in Look2;rewrite(proj1 M2),Fr in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- _;reflexivity|discriminate Look2]. }
destruct(Yhsy(set_locals ls2(dec_clock y2))z2 h _ Lm Body2)as(Mr&Gr).
change(memory z2=memory y2)in Mr;change(globals z2=globals y2|+(strlit "heap_ptr",ValWord h))in Gr.
pose proof(Yj6 _ _ _ _ Last)as Fl.
pose proof(f_equal(@globals _ _)Fl)as Gw;pose proof(f_equal(@memory _ _)Fl)as Mw.
change(globals w3=globals z2)in Gw;change(memory w3=memory z2)in Mw.
rewrite Mt,Gt,Ef;split.
- change(globals w3=globals s);rewrite Gw,Gr,G2;change(globals z|+(strlit "heap_ptr",ValWord h)=globals s);rewrite Gz.
rewrite Gl;exact(Yhsz(globals s)s _ h eq_refl H).
- intros a A;change(memory w3 a=memory s a);rewrite Mw,Mr,(K2 a A);change(memory z a=memory s a);rewrite Mz,Me;reflexivity.
Qed.
End QcJ5.
