From Candidate Require Import ProofBatch0077 ProofBatch0000 ProofBatch0024 ProofBatch0007 ProofBatch0012 ProofBatch0013 ProofBatch0001 ProofBatch0034 ProofBatch0070 ProofBatch0053 ProofBatch0046 ProofBatch0040 ProofBatch0059 ProofBatch0035 ProofBatch0020 ProofBatch0025 ProofBatch0029 ProofBatch0055 ProofBatch0021 ProofBatch0036 ProofBatch0065 ProofBatch0074 ProofBatch0069 ProofBatch0011 ProofBatch0045 ProofBatch0057 ProofBatch0054 ProofBatch0002 ProofBatch0006 ProofBatch0047 ProofBatch0075 ProofBatch0076 ProofBatch0003 ProofBatch0087 ProofBatch0044 ProofBatch0023 ProofBatch0037 ProofBatch0051 ProofBatch0026 ProofBatch0056 ProofBatch0078 ProofBatch0028 ProofBatch0039 ProofBatch0014 ProofBatch0018 ProofBatch0062 ProofBatch0041 ProofBatch0064 ProofBatch0058 ProofBatch0049 ProofBatch0010 ProofBatch0005 ProofBatch0022 ProofBatch0009 ProofBatch0004 ProofBatch0042 ProofBatch0067 ProofBatch0068 ProofBatch0071 ProofBatch0066 ProofBatch0086 ProofBatch0063 ProofBatch0079 ProofBatch0038 ProofBatch0080 ProofBatch0032 ProofBatch0050 ProofBatch0043 ProofBatch0052 ProofBatch0081 ProofBatch0073 ProofBatch0072 ProofBatch0008 ProofBatch0030 ProofBatch0061 ProofBatch0031 ProofBatch0033 ProofBatch0019 ProofBatch0084 ProofBatch0060 ProofBatch0082 ProofBatch0083.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Stdlib.Sorting Require Permutation.
Module QbKa.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QU QQ QJ QqP Qcg QhV QaH Qfv Qj5 QcF Qkf QdK Qfr Qg8 QaC Qat QfQ QbU Qas Qac Qay Qhj QcB QaU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import Qdp QaT Qau QbKW QbKZ Qhx QCx Qcw Qa0.
Local Abbreviation row:=(Build_record_table 40 52 56 8).
Theorem Yfnx {F}(start x z:state 64 F)body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(owns:word 64->N->Prop):let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let call:=set_locals ls(dec_clock x)in let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbI s msg in(forall b len,Yaj base packet stop b len ->owns b len) ->mapped start ->reached QG.entry_call start(Ylm transaction_code)x ->installed_key_address x ->QJ.entry_call x(strlit "htab_set")(table_arguments transaction_code)body ls rt ->evaluate(body,call)=(r,z) ->Yah r ->scan call ->scan z/\forall a,Yi6 pl bo a ->memory z a=memory call a.
Proof.
intros base call scan Sub M At(bs0&Bs0&Sk)En Eval Flow(Gr&Ix).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcN x z(strlit "htab_set") (table_arguments transaction_code)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
set(key:=YD bs).
pose proof(proj1 Gr)as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&Fit&End&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Bs0;injection Bs0 as<-.
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(Yfnw start x key(proj1 M)At Sk ltac:(lia))as K.
assert(Tin:List.In row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(YBs x transaction_code body ls rt(proj1 Mx)En)as(-> &holder&dst&actual& (Hg&Dom&Slot&Dst&Key&Val) &Actual).
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
change(Ya x(strlit "k")actual)in Actual;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as<-.
refine(Yfno call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop row dst key(n2w 1)v owns Sub Mx Gr Ix Tin ltac:(cbn;tauto)Slot ltac:(change(w2n key+52<=dimword 64);lia)_ Dst Key Val Eval).
- intros a(j&J& ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold YC;rewrite(YoB key 52 j ltac:(lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
Qed.
Theorem Yfny {F}(start x z:state 64 F)body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first:let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let owns:=Yaj(fun b len=>base b len \/(b=bo/\len=Ydl bo arr))packet stop in let call:=set_locals ls(dec_clock x)in let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbI s msg in mapped start ->reached QG.entry_call start(Ylm transaction_code)x ->installed_key_address x ->QJ.entry_call x(strlit "htab_set")(table_arguments transaction_code)body ls rt ->evaluate(body,call)=(r,z) ->Yah r ->scan call ->scan z/\forall a,Yi6 pl bo a ->memory z a=memory call a.
Proof.
intros base owns call scan.
apply(Yfnx start x z body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns).
intros b len[I|I];[left;now left|now right].
Qed.
End QbKa.
Module QHS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QQ QJ QY QqP Qcg QgF Qbg QaW Qbv QhV QaH Qfv Qj5 QcF Q9D Qb3k Qkf Qf7 Qa9 Qec Qak QdK Qfr Qg8 QaC QfQ QbU Qas Qaa Qay Qhj QcB QaU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma wrapper_path_key input ctxt s0 k lower root after msg packet p en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in wrapper_packet_origin start lower root after msg packet ->reached root after p en ->installed_key_address en.
Proof.
intros D start(site&ls&ret&At&Enter&Run&Time&Named&Heap&Path)To.
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yi)as C.
assert(Wrapper:reached QG.entry_call start Ybe(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct block_output_dominates_messages as(Closed&Base&Bad&Only&_).
destruct(Yfz _ _ _ Closed _ _ _ _ C Base Bad Wrapper)as(q&out&Mark&R&Sub).
pose proof(Yc3 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exact(Yo1 input ctxt s0 k out p en D R(reached_trans _ _ _ _ _ _ Sub(reached_trans _ _ _ _ _ _ Path To))).
Qed.
Theorem Yfnz {F}(x z:state 64 F)args body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(owns:word 64->N->Prop):let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbI s msg in(forall b len,Yaj base packet stop b len ->owns b len) ->mapped x ->installed_key_address x ->w2n pl+64<=w2n bs ->w2n(YD bs)+52<=w2n bo ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->QJ.entry_call x(strlit "sk_make")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->scan call ->scan z/\forall a,Yi6 pl bo a ->memory z a=memory call a.
Proof.
intros base scan Sub M(bs0&Name&Key)Pl Bound Early Tx Enter call Eval Flow(Gr&Ix).
pose proof(proj1 Gr)as(h&old&fresh&warm&Ptr&A&Max&BsEnd&TxEnd&Fence&After&Fit&Bs&_).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Name;injection Name as<-.
set(key:=YD bs)in*;assert(Low:w2n bs+80<=w2n key)by(apply YlI;lia).
destruct(YcN x z(strlit "sk_make")args body ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YjT call z key v(proj1 M)Key ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&W).
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_).
assert(Own:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Bo72:owns bo 72)by(apply Sub;left;left;left;right;right;right;left;left;right;left;auto).
pose proof(proj1 Gr)as(h0&os&fs&ws0&Ptr0&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(Fits bo 72 Bo72)as(_&_&BoRoom).
assert(Size:w2n key+52<=w2n arr+128)by lia.
assert(Before:w2n key+52<=w2n tx)by lia.
assert(Order:Yal bs tx)by(split;[exact Low|change(w2n key+64<=w2n tx);lia]).
split;[split|].
- exact(YeZB call z bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns key 52 M Gr(or_intror(conj eq_refl(conj eq_refl Size)))Low Before Own G D B W).
- refine(YeoB call z bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first _ Ix Order Size G D B W).
exact(conj(Yd3 call bs tx msg fence first owns _ Sub(proj1 Gr))(proj2 Gr)).
- intros a[L|[Lo Hi]];apply W;[|right;lia].
destruct L as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by(pose proof(w2n_lt tx);pose proof(w2n_lt h0);lia);[left|left|right|right];lia.
Qed.
Theorem Yfo0 {F}(x z:state 64 F)args body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first:let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let owns:=Yaj(fun b len=>base b len \/(b=bo/\len=Ydl bo arr))packet stop in let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbI s msg in mapped x ->installed_key_address x ->w2n pl+64<=w2n bs ->w2n(YD bs)+52<=w2n bo ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->QJ.entry_call x(strlit "sk_make")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->scan call ->scan z/\forall a,Yi6 pl bo a ->memory z a=memory call a.
Proof.
intros base owns scan.
apply(Yfnz x z args body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns).
intros b len[I|I];[left;now left|now right].
Qed.
End QHS.
Module QbKb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QPL QaU Qar Qa5s QaAL QaEp QlW QJ QQ Qdu Qj5 QfQ Qr7 Qfr Qg8 Qae Qaa QN QT QWM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yfo1 {F}(x z:state 64 F)args body ls rt r:mapped x ->YZ x ->QJ.entry_call x(strlit "compute_jumpdests")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r -> (forall k,List.In k(strlit "heap_ptr"::dispatch_names) ->FLOOKUP(globals z)k=FLOOKUP(globals call)k) /\ forall a,w2n a+8<=scratchStart ->memory z a=memory call a.
Proof.
intros M(h&fp&sp& (_&Fp&Sp) &_&_&Floor&Range&_)Enter call Eval Flow.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
destruct Enter as(vs&Args&Look&Tick);rewrite(proj1 M)in Look.
exfalso;exact(Yn2 6 _ bitmap_no_error _ _ _ _ Look call z ex(proj1 M)Eval). }
destruct(YbVR x z args body ls rt v M Enter Eval)as(len& -> &N&Fit).
destruct(Y3l call z len fp sp v(proj1 M)N Fit Fp Sp Range Eval)as(bm&_&Base&End&G&Keep).
split;[|intros a Bound;apply Keep;left;lia].
intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem Yfo2 {F}(x z:state 64 F)args body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:mapped x ->YZ x ->QJ.entry_call x(strlit "compute_jumpdests")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbI s msg in scan call ->owns fence(w2n first-w2n fence) ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->scan z/\forall a,Yi6 pl bo a ->memory z a=memory call a.
Proof.
intros M A Enter call Eval Flow scan(Gr&Ix)Region Pl Bo.
destruct(Yfo1 x z args body ls rt r M A Enter Eval Flow)as(Keys&Words).
pose proof(proj1 Gr)as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&Fit&End&_).
assert(Top:Yn z h)by(unfold Yn;rewrite Keys by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&Byte&_).
split.
- refine(Yen6 call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns h h 48 ltac:(lia)ltac:(lia)ltac:(lia)M Gr Ix Region Ptr Top Al(conj(N.le_refl _)Max) (fun k I=>Keys k(or_intror I))Dom Byte _).
change(w2n h<=scratchStart)in Max;intros;apply Words;lia.
- intros a[L|[_ Bound]];apply Words;change(w2n h<=scratchStart)in Max;[|lia].
destruct L as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by(pose proof(w2n_lt h);lia);lia.
Qed.
End QbKb.
Module QSN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyC QcF QO1 QQA QcB QbKQ Qj5 QaC Qas Qhj QfG Qbs QaM Qab QJ QN QT QaH Qfv ProtectedGlobal.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section RegisteredTail.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation regions tx log buf fence first:= (fun b len=>YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/ (b=bo/\ len=Ydl bo arr)).
End RegisteredTail.
End QSN.
Module QbKc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaq QfG Qdg QaM QJ Qaf QN QT Qfv Qaj Qab QaH QZT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QB9 QacV QaEl QfZ Qbc QcZ.
Example delegation_prefix_check:reached_prefix_check Yd26 Y8u Yme(fun _=>false)Ya1=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yfo3 {F}(en u:state 64 F)q args:code en=Yi ->reached Ya1 en q u ->YN q(strlit "set_delegation")args ->Yx u=Yx en.
Proof.
intros C At Here.
refine(reached_prefix_sound Yd26 Y8u Yme(fun _=>false)Ya1 en(fun s=>Yx s=Yx en)_ _ _ nested_delegation_excluded _ delegation_prefix_check en q u C(reached_root _ _)eq_refl At _).
- intros s t E H;exact(eq_trans E H).
- intros p Pure x o y Visit E Run _;exact(eq_trans(YdD _(@YhH _)p Pure x y o(YJ _ _ C _ _ Visit)Run)E).
- discriminate.
- destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity.
Qed.
End QbKc.
Module QbKd.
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
Import lemmas.
Import QN QT QQ Qab QJ Qau QqD QaD Qi7 QZ QU.
Local Opaque Yi guestAst evaluate.
Import QPL Qav QxD QhA QP1 QaU QfP Qaf.
Open Scope N_scope.
Import QaO QbH Qbp.
Import alist.
Fixpoint scoped_discard key(mark:prog 64->bool)allow(p:prog 64):bool:=match p with|Seq a b=>framed key a&&scoped_discard key mark allow a&&scoped_discard key mark allow b|If _ a b=>scoped_discard key mark allow a&&scoped_discard key mark allow b|Dec k _ _ b=>negb(bool_decide(key=k)) &&scoped_discard key mark allow b|DecCall k _ f _ b=>allow f&&negb(bool_decide(key=k)) &&scoped_discard key mark allow b|Call(Some(None,None))f _=>allow f|Store _ _=>true|_=>excludes_site mark allow p end.
Lemma Yfo4 {F} key mark allow(closed:forallb(YaF mark allow)(functions guestAst)=true)p:scoped_discard key mark allow p=true ->forall(s t:state 64 F)q,code s=Yi ->reached p s q t ->mark q=true ->FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
induction p;intro Check;intros st t q C At Q;try solve[exfalso;pose proof(YaU mark allow closed _ _ _ _ C Check At);congruence];destruct(Ya5 _ _ _ _ At)as[(_& ->)|(a&u&Step&More)];try reflexivity;pose proof(YfB _ _ _ _ C Step)as Cu;cbn[scoped_discard]in Check;repeat rewrite andb_true_iff in Check.
- destruct Check as(D&Ok);inversion Step;subst;rewrite(IHp Ok _ _ _ Cu More Q);apply Y4Q,D.
- inversion Step.
- destruct Check as((Fr&L) &R);inversion Step;subst.
+exact(IHp1 L _ _ _ Cu More Q).
+rewrite(IHp2 R _ _ _ Cu More Q);eapply Ybf;[exact Fr|eassumption|exact Logic.I].
- destruct Check as(L&R);inversion Step;subst.
match type of More with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[dst handler]|];try destruct dst;try destruct handler;try solve[exfalso;pose proof(YaU mark allow closed _ _ _ _ C Check At);congruence].
inversion Step;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP mark allow closed _ _ _ _ _ _ C H Check)as Safe end.
exfalso;pose proof(YaU mark allow closed _ _ _ _ Cu Safe More);congruence.
- destruct Check as((Allowed&D) &Ok);inversion Step;subst.
+match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP mark allow closed _ _ _ _ _ _ C H Allowed)as Safe end.
exfalso;pose proof(YaU mark allow closed _ _ _ _ Cu Safe More);congruence.
+rewrite(IHp Ok _ _ _ Cu More Q);apply Y4Q,D.
Qed.
Example copied_warm_key_scope:forallb(YaF Yeo7 Ypf)(functions guestAst)=true/\ scoped_discard(strlit "daddr")Yeo7 Ypf Yld=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yfo5 {F}(mid u y:state 64 F)q key frame p ls rt o:code mid=Yi ->Ya mid(strlit "daddr")key ->reached Yld mid q u ->Yeo7 q=true ->QJ.entry_call u(strlit "warm_address")[Var Local(strlit "daddr")]p ls rt ->let call:=set_locals ls(dec_clock u)in FLOOKUP(globals call)(strlit "ev")=Some(ValWord frame) ->evaluate(p,call)=(o,y) ->Yah o ->exists en fin tab ret,Yl call frame 168=Word tab/\ reached p call(Yh guestFn_htab_set)en/\Yj en=Yj call/\Ya en(strlit "t")tab/\Ya en(strlit "key")key/\ Ya en(strlit "value")(n2w 1) /\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return ret),fin) /\ Yj y=Yj fin/\clock y=clock fin.
Proof.
intros C Word At Mark Enter call Ev Run Flow.
pose proof(YJ _ _ C _ _ At)as Cu.
assert(K:Ya u(strlit "daddr")key).
{ unfold Ya;rewrite(Yfo4(strlit "daddr")Yeo7 Ypf(proj1 copied_warm_key_scope)Yld(proj2 copied_warm_key_scope)mid u q C At Mark);exact Word. }
destruct(Ydv u _ _ p ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "daddr"))Cu Enter warm_address_lookup eq_refl eq_refl)as(w& -> &Arg&Bound).
change(Ya u(strlit "daddr")w)in Arg;unfold Ya in Arg,K;rewrite K in Arg;injection Arg as<-.
destruct o as[[| | | |v|tag v|]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yj1(Yh guestFn_warm_address,call)Cu ltac:(vm_compute;reflexivity)_ _ Run v eq_refl). }
destruct warm_address_facts as[Bd Lookup];rewrite Bd in Run.
pose proof(fun Fall=>YaE _ _ call y v Fall Run)as Steps;destruct(Steps eq_refl)as(st&Ins&Exit).
destruct(call_none _ _ call st Ins)as(b&ll&sh&ret&fin&En&Body& ->).
destruct(Ydv call _ _ b ll sh _ _ _ 0%nat(strlit "t") (panLang.Load One(Op asm.Add[Var Global(strlit "ev");Const(n2w 168)]))Cu En Lookup eq_refl eq_refl)as(tab& -> &ReadSlot&T).
destruct(Ydv call _ _ _ ll sh _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))Cu En Lookup eq_refl eq_refl)as(kw&_&Kw&Key).
change(Ya call(strlit "addr")kw)in Kw;unfold Ya in Kw,Bound;change(FLOOKUP(locals call)(strlit "addr")=Some(ValWord key))in Bound;rewrite Bound in Kw;injection Kw as<-.
destruct(Ydv call _ _ _ ll sh _ _ _ 2%nat(strlit "value")(Const(n2w 1))Cu En Lookup eq_refl eq_refl)as(vw&_&Val&V);cbn[eval]in Val;injection Val as<-.
assert(EndFrame:Yj y=Yj fin/\clock y=clock fin).
{ rewrite evaluate_eqn in Exit;cbn[evaluate_body eval]in Exit;destruct(_<=?_)in Exit;injection Exit as _<-;split;reflexivity. }
assert(Reached:reached(Yh guestFn_warm_address)call(Yh guestFn_htab_set)(set_locals ll(dec_clock call))).
{ rewrite Bd;eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|eapply called_run;exact En]. }
exists(set_locals ll(dec_clock call)),fin,tab,ret.
exact(conj(YecJ call _ frame 168 tab Ev ReadSlot)(conj Reached(conj eq_refl(conj T(conj Key(conj V(conj Body EndFrame))))))).
Qed.
Import Qac.
Theorem Yfo6 {F}(mid u y:state 64 F)q key frame p ls rt o lower(P:state 64 F->Prop)(saved:word 64->Prop):code mid=Yi ->Ya mid(strlit "daddr")key ->reached Yld mid q u ->Yeo7 q=true ->QJ.entry_call u(strlit "warm_address")[Var Local(strlit "daddr")]p ls rt ->let call:=set_locals ls(dec_clock u)in FLOOKUP(globals call)(strlit "ev")=Some(ValWord frame) ->evaluate(p,call)=(o,y) ->Yah o ->lower<=clock y ->P call -> (forall s t,mapped s ->Yj t=Yj s ->P s ->P t) ->mapped call -> (forall en fin tab ret,reached p call(Yh guestFn_htab_set)en ->Yj en=Yj call ->Yl en frame 168=Word tab ->Ya en(strlit "t")tab ->Ya en(strlit "key")key ->Ya en(strlit "value")(n2w 1) ->evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->P en ->P fin/\forall a,saved a ->memory fin a=memory en a) ->P y/\forall a,saved a ->memory y a=memory call a.
Proof.
intros C Key At Mark Enter call Ev Run Good Cut Init Move Mc Insert.
destruct(Yfo5 mid u y q key frame p ls rt o C Key At Mark Enter Ev Run Good)as(en&fin&tab&ret&Slot&Reach&Before&T&K&V&Exec&After&Time).
assert(SlotE:Yl en frame 168=Word tab).
{ unfold Yl in*;rewrite(f_equal(@memory _ _)Before:memory en=memory call);exact Slot. }
destruct(Insert en fin tab ret Reach Before SlotE T K V Exec ltac:(lia)(Move call en Mc Before Init))as(Post&Keep).
split;[apply(Move fin y(YI _ _ _ _ Exec(path_mapped _ _ _ _ Mc Reach))After Post)|].
intros a S;rewrite(f_equal(@memory _ _)After:memory y=memory fin), (Keep a S),(f_equal(@memory _ _)Before:memory en=memory call);reflexivity.
Qed.
End QbKd.
Module QbKe.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ Qoz QTO QZ QaP Qhl Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import Qhx Qj7 Qaa.
Import SourceSemantics.
Import QBa QaH Qab Qao Qfv.
Local Opaque guestAst.
Import FrameIterationWork QfG Qab QhA.
Import QaT Qaa.
Import alignment.
Import QTP QhA Qgb.
Import lemmas.
Import asm.
Import panLang.
Import QbL Qak Qbp Qav.
Local Opaque guestAst Yi evaluate.
Import QaM Qab QxD Qbk QaZ Qrl Qbb Qac3 QjF.
Import QPL QbKd QhA Qbp Qav QbH Qak Qac3 QjF Qab QZs.
Local Opaque Yi evaluate.
Example warm_prefix_plan:excludes_site Yeo7 Ypf(Yd6q 100)=true/\ excludes_site Yeo7 Ypf(Yd6q 3000)=true/\ excludes_site Yeo7 Ypf YjU=true/\ Ypf(strlit "warm_address")=true/\Ypf(strlit "is_warm_address")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yfo7 {F}(copied paid:state 64 F)q frame:code copied=Yi ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord frame) ->reached Yld copied q paid ->Yeo7 q=true ->globals paid=globals copied/\forall a,a<>(frame+n2w 64)%w ->a<>(frame+n2w 184)%w ->memory paid a=memory copied a.
Proof.
intros C Ev At Mark.
destruct warm_prefix_plan as(Hot&Cold&Later&WarmFn&TestFn).
pose proof(proj1 copied_warm_key_scope)as Closed.
assert(Avoid:forall p(s:state 64 F),code s=Yi ->excludes_site Yeo7 Ypf p=true ->reached p s q paid ->False).
{ intros p s Cs Check R;pose proof(YaU _ _ Closed _ _ _ _ Cs Check R);congruence. }
rewrite(proj1 cold_access_shape)in At.
destruct(Ya5 _ _ _ _ At)as[(<- &_)|(p&st&Step&R)];[discriminate Mark|].
inversion Step;subst.
- exfalso;eapply Avoid;[| |exact R];[exact C|eapply YeP;[exact Closed|exact C|eassumption|exact TestFn]].
- match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>destruct En as(vs&Args&Look&_)end.
assert(Fn:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as BodyEq;rewrite BodyEq in*.
match goal with E:evaluate(Yh guestFn_is_warm_address,?x)=(_,?z) |- _=>pose proof(Yd6o x z _ C E)as Data end.
lazymatch type of R with reached _ ?x _ _=>set(mid:=x)in*end.
assert(Mem:memory mid=memory copied)by exact(f_equal fst Data).
assert(Glob:globals mid=globals copied)by exact(f_equal snd Data).
assert(Cm:code mid=Yi)by exact(YfB _ _ _ _ C Step).
rewrite(proj2 cold_access_shape)in R.
destruct(Ya5 _ _ _ _ R)as[(<- &_)|(p1&s1&SeqEdge&R1)];[discriminate Mark|].
inversion SeqEdge;subst.
2:{ exfalso;eapply Avoid;[exact(YfB _ _ _ _ Cm SeqEdge)|exact Later|exact R1]. }
destruct(Ya5 _ _ _ _ R1)as[(<- &_)|(p2&s2&Choice&R2)];[discriminate Mark|].
inversion Choice;subst;match type of R2 with reached(if ?b then _ else _)_ _ _=>destruct b end.
{ exfalso;exact(Avoid _ _ Cm Hot R2). }
destruct(Ya5 _ _ _ _ R2)as[(<- &_)|(p3&s3&Pay&R3)];[discriminate Mark|].
inversion Pay;subst.
{ exfalso;exact(Avoid _ _ Cm Cold R3). }
destruct(Ya5 _ _ _ _ R3)as[(_& <-)|(p4&s4&Warm&R4)].
2:{ inversion Warm;subst;exfalso;eapply Avoid;[exact(YfB _ _ _ _(YfB _ _ _ _ Cm Pay)Warm)|eapply YeP;[exact Closed|exact(YfB _ _ _ _ Cm Pay)|eassumption|exact WarmFn]|exact R4]. }
match goal with E:evaluate(Yd6q 3000,_)=(None,?z) |- _=>destruct(Ydi mid z None _ _ E)as(pc&l&sh&rv&done_& (vals&_&L&_) &Call&Fr&Names)end.
assert(Fee:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ Cm Fee L)as BodyEq2;rewrite BodyEq2 in Call.
assert(Evm:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord frame))by(now rewrite Glob).
destruct(YI6(set_locals l(dec_clock mid))done_ frame rv Evm Call)as(G&Word).
split;[change(globals(Yj s3)=globals copied);rewrite Fr;exact(eq_trans G Glob)|].
intros a A B;change(memory(Yj s3)a=memory copied a);rewrite Fr;exact(eq_trans(Word a A B)(f_equal(fun m=>m a)Mem)).
Qed.
Import QI5 Qao Qaa QZ.
Import Parameters.
Definition Yfo8 {F}(s:state 64 F)frame msg:=exists tab,Yl s frame 168=Word tab/\YzF s msg tab/\ w2n msg+176<=scratchStart/\w2n tab+88<=scratchStart.
Theorem Yfo9 {F}(mid u en:state 64 F)q frame msg tab:code mid=Yi ->FLOOKUP(globals mid)(strlit "ev")=Some(ValWord frame) ->YH frame ->reached Yld mid q u ->Yeo7 q=true ->Yj en=Yj u ->Yfo8 mid frame msg ->Yl en frame 168=Word tab ->YzF en msg tab.
Proof.
intros C Ev(Lo&Hi&Al)At Mark Same(w&Handle& (Slot&Head) &Msg&Tab)Seen.
pose proof(proj2(Yfo7 mid u q frame C Ev At Mark))as Keep.
assert(Dim:w2n frame+280<=dimword 64)by(unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(WordFrame:forall base off,w2n base+off+8<=dimword 64 ->w2n base+off<>w2n frame+64 ->w2n base+off<>w2n frame+184 ->Yl en base off=Yl mid base off).
{ intros base off Limit A B;unfold Yl;rewrite(f_equal(@memory _ _)Same:memory en=memory u);apply Keep;intro E;apply(f_equal w2n)in E;rewrite !Yo in E by lia;lia. }
rewrite(WordFrame frame 168 ltac:(lia)ltac:(lia)ltac:(lia)),Handle in Seen;injection Seen as<-.
split;[rewrite(WordFrame msg 152 ltac:(lia)ltac:(lia)ltac:(lia));exact Slot|rewrite(WordFrame w 72 ltac:(lia)ltac:(lia)ltac:(lia));exact Head].
Qed.
End QbKe.
Module QQm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbs QZ Qaa.
Open Scope N_scope.
Import Qau Qa8 Qae QaQ Qbi QI5 QbKe Qbb Qao.
Definition YfoA {F}(s:state 64 F)frame msg:=exists tab,Yl s frame 168=Word tab/\YzF s msg tab.
Theorem YfoB {F}(gate mid:state 64 F)frame msg bs tx fence first key owns:Y7 gate bs tx msg fence first owns ->Yn gate key ->YH frame ->YdV gate mid(w2n key)20 ->w2n key+24<=scratchStart ->YfoA gate frame msg ->Yfo8 mid frame msg.
Proof.
intros(h&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Ptr(Lo&Hi&Al)Keep Room(tab&Slot& (Field&Head)).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
inversion Warm as[|spec item tail rest Fields Rest];subst.
destruct Fields as((_&S) &Bytes&_);change(Yl gate msg 152=Word(Yq item))in S.
rewrite Field in S;injection S as ->.
destruct(proj1(proj1 Gr item(in_or_app(os++fs) (item::rest)item(or_intror(or_introl eq_refl)))))as(L&Width&Wide&Live).
pose proof(YcI _ _ _ _ _ _ Live L Wide(Yq item)88(or_introl(conj eq_refl eq_refl)))as Size.
assert(FrameEnd:w2n frame+280<=dimword 64)by(unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia).
exists(Yq item);unfold YzF,Yl in*;split.
- rewrite Keep;[exact Slot|right;rewrite Yo by lia;lia].
- split;[split|lia];rewrite Keep;try assumption;left;rewrite Yo by(pose proof(w2n_lt key);lia);lia.
Qed.
End QQm.
Module QbKf.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qaf Qav Qbp QbH QdO QbD QacU Qdu Qaj Qaq Qa5 Qb3e.
Section Prefix.
Variables(mark:prog 64->bool)(allow:funname->bool)(leaf:prog 64->bool)(callee:prog 64->funname->bool).
Fixpoint site_prefix_check(p:prog 64):bool:=if excludes_site mark allow p then true else match p with|Dec _ _ _ b=>site_prefix_check b|Seq a b=>site_prefix_check a&&site_prefix_check b&&(excludes_site mark allow b||site_invariant_check leaf callee a) |If _ a b=>site_prefix_check a&&site_prefix_check b|While _ b=>site_prefix_check b&&ordinary_with_bytes b&&site_invariant_check leaf callee b|DecCall _ _ f _ b=>allow f&&(excludes_site mark allow b||callee p f) &&site_prefix_check b|Call(Some(_,None))f _=>allow f|_=>false end.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,Yx t=Yx s ->P s ->P t.
Hypothesis leaves:forall p,leaf p=true ->Yej root start P p.
Hypothesis calls:forall p f args,callee p f=true ->YN p f args ->YcR root start P p f args.
Hypothesis closed:forallb(YaF mark allow)(functions guestAst)=true.
Theorem YfoC p:site_prefix_check p=true ->forall s q t,code s=Yi ->reached root start p s ->P s ->reached p s q t ->mark q=true ->P t.
Proof.
induction p;intros Check st site fin C Root Init At Mark;cbn[site_prefix_check]in Check;match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;try solve[pose proof(YaU mark allow closed _ _ _ _ C Safe At);congruence];try discriminate Check;destruct(Ya5 _ _ _ _ At)as[(_& ->)|(x&u&Edge&Tail)];try exact Init;pose proof(YfB _ _ _ _ C Edge)as Cu;pose proof(reached_child _ _ _ _ _ _ Root Edge)as Next;repeat rewrite andb_true_iff in Check.
- inversion Edge;subst;eapply IHp;[exact Check|exact Cu|exact Next|exact(same st(set_var m val st)eq_refl Init)|exact Tail|exact Mark].
- destruct Check as((L&R) &Prefix);inversion Edge;subst.
+eapply IHp1;eassumption.
+eapply IHp2;[exact R|exact Cu|exact Next| |exact Tail|exact Mark].
apply orb_true_iff in Prefix as[Bad|Good];[pose proof(YaU mark allow closed _ _ _ _ Cu Bad Tail);congruence|].
eapply(Yenh root start P same leaf callee leaves calls _ Good);[eapply reached_child;[exact Root|apply seq_left_run]|exact Init|eassumption|exact Logic.I].
- destruct Check as(L&R);inversion Edge;subst;match type of Tail with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct Check as((Prefix&Ordinary) &Body).
destruct(Yd7q root start P e p same Ordinary(Yenh root start P same leaf callee leaves calls _ Body)st site fin Root Init At)as(head&AtHead&Live& [(_& ->)|(BodyAt&BodyLive&InBody)]).
+exact Live.
+assert(StartCode:code start=Yi)by(rewrite<-(YlT _ _ _ _ Root);exact C).
exact(IHp Prefix _ _ _(YJ _ _ StartCode _ _ BodyAt)BodyAt BodyLive InBody Mark).
- destruct o as[[dst[handler|]]|];try discriminate Check;inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP mark allow closed _ _ _ _ _ _ C E Check)as Off end.
pose proof(YaU mark allow closed _ _ _ _ Cu Off Tail);congruence.
- destruct Check as((Allowed&Effect) &Rest);inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP mark allow closed _ _ _ _ _ _ C E Allowed)as Off end.
pose proof(YaU mark allow closed _ _ _ _ Cu Off Tail);congruence.
+apply orb_true_iff in Effect as[Excluded|Paid].
{ pose proof(YaU mark allow closed _ _ _ _ Cu Excluded Tail);congruence. }
eapply IHp;[exact Rest|exact Cu|exact Next| |exact Tail|exact Mark].
lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),?z) |- _=>lazymatch goal with|-P ?endp=>apply(same z endp eq_refl)end;eapply(calls(DecCall m(shape_of val)m0 l x)m0 l Paid(conj eq_refl eq_refl));[exact Root|exact Init|exact E|exact B|exact Logic.I]end.
Qed.
End Prefix.
End QbKf.
Module QbKg.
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
Import QJ Qaq QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qhx QU ProtectedGlobal Qbe.
Import Qbp QlA QbL QCZ Qbv Qc2 QDi QhA QND Qav QZ Qb3f.
Definition YfoD(q:prog 64):=match q with|DecCall _ _ name _ _=>bool_decide(name=strlit "get_pre_state_account") |_=>false end.
Definition YfoE:=Dec(strlit "recipient")One Yd2b Yenn.
Example noncreation_read_exclusion:forallb(YaF YfoD Ypf)(functions guestAst)=true/\ excludes_site YfoD Ypf YfoE=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YfoF {F}(en u:state 64 F)ev msg bs q f args:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yl en ev 112=panSem.Word msg ->YsN en msg bs ->reached YaM en q u ->YN q f args ->YfoD q=false.
Proof.
intros C Ev D Link(ptr&Low&High&Target&Dest)Visit Here.
rewrite dispatch_reads_message in Visit;destruct(Ya5 _ _ _ _ Visit)as[(<- &_)|(p&t&First&Tail)];[contradiction|].
inversion First;subst;pose proof(Ye4 en ev 112 msg Ev D Link)as Read.
match goal with E:eval en _=Some _|- _=>rewrite Read in E;injection E as<- end.
set(s:=set_var(strlit "msg")(ValWord msg)en)in*.
assert(M:Ya s(strlit "msg")msg)by(unfold s;apply YaT).
assert(Zero:forall w,eval s YM4=Some(ValWord w) ->w=n2w 0).
{ intros w G;change(eval s(Cmp Equal Y11(panLang.Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval s Y11)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(YJV s _ 24 v V)as(m&Ptr&T);unfold Ya in Ptr,M;rewrite M in Ptr;injection Ptr as<-.
change(Yl en msg 24=Word v)in T;rewrite Target in T;injection T as<-.
change(Some(ValWord(if bool_decide(ptr=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in G.
destruct(bool_decide(ptr=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst ptr;change(sourceBase<=0)in Low;unfold sourceBase in Low;lia|now injection G]. }
rewrite recipient_prefix in Tail.
destruct(ProofBatch0055.QND.Yd2e _ _ _ _ _ _ _ _ Zero Here Tail)as(R1&_).
exact(YaU YfoD Ypf(proj1 noncreation_read_exclusion)YfoE s q u C(proj2 noncreation_read_exclusion)R1).
Qed.
End QbKg.
Module QbKh.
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
Import QxD QEC Qv5 QhA QacV Qdu QJ Qav QWM QfZ.
Open Scope N_scope.
Import QN Qao.
Import Parameters.
Local Opaque evaluate Yi guestAst.
Import QbKf Qb3f QbKg.
Definition YfoG q:=YfoD q||Y0r q.
Definition YfoH q f:=YbRp f||Yp3 f||YfoG q.
Example allocation_prefix_check:forallb(YaF YW0 Ypf)(functions guestAst)=true/\ site_prefix_check YW0 Ypf Yme YfoH YaM=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YfoI(frame msg tab addr:word 64):=addr=(frame+n2w 168)%w \/addr=(msg+n2w 152)%w \/addr=(tab+n2w 72)%w.
End QbKh.
Module QbKi.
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
Import Qzk.
Open Scope N_scope.
Import Qam QZ QN QT QU.
Import FrameIterationWork Qex.
Import QvO Qc2 Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import QQ Qaa Qaj Qab.
Local Opaque evaluate.
Import QaH Qaf QG.
Import SourceSemantics.
Import Qak Qag Qck QbD Qaq QaU QhS Qac Qdz Qdu Qbc QcZ Qao QaI Qdg Qca QV9 Qaa.
Import asm.
Import panLang.
Import QhA.
Import Parameters.
Import SourceSemantics Parameters.
Import QOq QaEl Qu2 QGT QcC Qab.
Lemma YfoJ {F}(en:state 64 F)ev msg addr:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yd9 ev ->Yl en ev 112=panSem.Word msg ->w2n addr+8<=w2n ev+192 ->addr<>(msg+n2w 48)%w -> (forall p s args b ls rt r t,reached Ya1 en p s ->YN p(strlit "set_delegation")args ->QJ.entry_call s(strlit "set_delegation")args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->Yah r ->memory t addr=memory s addr) ->Ybp3 en addr depth_authorizations.
Proof.
intros M Ev Cells Value Below Apart Delegate initial final At Run.
set(P:=fun s:state 64 F=>memory s addr=memory initial addr).
assert(Same:forall s t:state 64 F,Yx t=Yx s ->P s ->P t).
{ intros s t Eq;unfold P;rewrite(f_equal fst Eq:memory t=memory s);auto. }
assert(Dom:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity).
assert(Act:Yej Ya1 en P depth_authorizations).
{ refine(YzC Ya1 en P Same Y1n Ybp8 _ _ _ authorization_plan).
- intros p Q s r t Visit Prior E Flow;unfold Y1n in Q;apply orb_true_iff in Q as[Pure|Q].
+exact(Same _ _(YdD _(@YhH F)p Pure s t r(YJ _ _(proj1 M)_ _ Visit)E)Prior).
+pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(proj2(Yai _ _(proj1 active_writer_table)_ _ _ _(proj1 M)depth_keeps_active Visit))as Global.
assert(Active:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))by exact(eq_trans Global Ev).
destruct(YbR6 p Q)as[Eq|[Eq|Eq]];subst p;pose proof(YLX _ _ _ _ _ E Flow)as ->;unfold P in*.
*rewrite(Ys6 _ _ _ _ _(w2n ev+200)Ms(YdJ s _ ev 200 Active)ltac:(rewrite Yo by(pose proof(proj1 Cells);lia);lia)E); [exact Prior|lia].
*rewrite(Ys6 _ _ _ _ _(w2n ev+192)Ms(YdJ s _ ev 192 Active)ltac:(rewrite Yo by(pose proof(proj1 Cells);lia);lia)E); [exact Prior|lia].
*pose proof(Ybp0 en s ev msg(proj1 M)Ev Dom Value Visit)as Local.
destruct(Yl s ev 72)as[w]eqn:W.
assert(D:memaddrs s(ev+n2w 72)%w)by(rewrite(proj2 Ms);apply(proj2 Cells);try lia;reflexivity).
destruct(YbQ s t _ _ _ _(Ybg s _ msg(n2w 48)Local) (Ye4 s ev 72 w Active D W)E)as(_&_&Keep).
rewrite Keep;[exact Prior|exact Apart].
- intros p f args Q Here s b ls rt r t Visit Prior Enter E Flow;unfold Ybp8 in Q;apply orb_true_iff in Q as[H|H];apply bool_decide_spec in H;subst f;pose proof(YJ _ _(proj1 M)_ _ Visit)as C;pose proof Enter as(vs&_&L&_).
+unfold P in*;rewrite(Delegate p s args b ls rt r t Visit Here Enter E Flow);exact Prior.
+assert(Fn:FLOOKUP Yi(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(Yh guestFn_frame_state_gas_used,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn L)as ->.
exact(Same _ _(YdD _(@YhH F) (Yh guestFn_frame_state_gas_used)eq_refl(set_locals ls(dec_clock s))t r C E)Prior). }
exact(Act initial None final At eq_refl Run Logic.I).
Qed.
Theorem YfoK {F}(en call:state 64 F)ev msg addr:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yd9 ev ->Yl en ev 112=panSem.Word msg ->w2n addr+8<=w2n ev+192 ->addr<>(msg+n2w 48)%w -> (forall p s args b ls rt r t,reached Ya1 en p s ->YN p(strlit "set_delegation")args ->QJ.entry_call s(strlit "set_delegation")args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->Yah r ->memory t addr=memory s addr) ->reached Ya1 en YaM call ->memory call addr=memory en addr.
Proof.
intros M Ev Cells Link Lo Apart Del At.
destruct dispatch_call_origin as(D&Parents).
destruct(Ygi _ _ _ D Parents Ya1 en call YaM(proj1 M)eq_refl eq_refl At dispatch_body_marked)as(site&s&R&_& [Bad|(f&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
unfold Yd2V in Name;apply bool_decide_spec in Name;subst f.
apply(Ybp5 en addr Ya1(Ybp6 en addr(YfoJ en ev msg addr M Ev Cells Link Lo Apart Del))en site s(proj1 M)(reached_root _ _)R).
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity.
Qed.
End QbKi.
Module Q5A.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU Qaq Qca QfG Qaa QZ Qdg QaM QJ QG QQ QN QT Qfv Qab QaH QZT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaG QhA QDi QbKi QI5 QbKh Qao.
Definition YiR ev msg tab a:=YfoI ev msg tab a \/a=(msg+n2w 24)%w \/a=(msg+n2w 32)%w.
Theorem YfoL {F}(en call:state 64 F)ev msg bs tab:mapped en ->YF en ev ->Yd9 ev ->YH ev ->Yl en ev 112=Word msg ->YsN en msg bs ->Yl en ev 168=Word tab ->YzF en msg tab ->w2n msg+176<=w2n tab ->w2n tab+88<=scratchStart -> (forall p s args b ls rt r t,reached Ya1 en p s ->YN p(strlit "set_delegation")args ->QJ.entry_call s(strlit "set_delegation")args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->Yah r ->forall a,YiR ev msg tab a ->memory t a=memory s a) ->reached Ya1 en YaM call ->YsN call msg bs/\Yl call ev 168=Word tab/\YzF call msg tab.
Proof.
intros M Ev Cells(Lo&Hi&Al)Link(ptr&Low&High&Src&Dest)Handle(Slot&Head)Floor Bound Del To.
assert(Dim:w2n ev+280<=dimword 64)by exact(proj1 Cells).
assert(Frame:forall a,YiR ev msg tab a ->memory call a=memory en a).
{ intros a Member;refine(YfoK en call ev msg a M Ev Cells Link _ _ _ To).
- destruct Member as[[Eq|[Eq|Eq]]|[Eq|Eq]];subst a;rewrite Yo by lia;lia.
- intros E;apply(f_equal w2n)in E;destruct Member as[[Eq|[Eq|Eq]]|[Eq|Eq]];subst a;rewrite !Yo in E by lia;lia.
- intros p s args b ls rt r t At H Enter Run Flow;exact(Del p s args b ls rt r t At H Enter Run Flow a Member). }
unfold YzF,YsN,Yl in*.
split;[exists ptr;split;[exact Low|split;[exact High|split]]|split;[|split]];rewrite Frame by(unfold YiR,YfoI;tauto);assumption.
Qed.
End Q5A.
Module QbKj.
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
Import QJ Qaq QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qhx ProtectedGlobal.
Import QbL Qb3f QPL Qv5.
Lemma YfoM q f args:Y0r q=true ->YN q f args ->YyJ f=true/\f<>strlit "memcpy" /\Y3u q f=true.
Proof.
intros Primary Here.
assert(Outer:Y3u q f=true).
{ unfold Y3u;rewrite Primary;destruct(negb _),(bool_decide _);reflexivity. }
split;[|split;[|exact Outer]];clear Outer;destruct q;cbn[Y0r]in Primary;try discriminate;destruct Here as[<- <-];repeat match type of Primary with context[match ?v with _=>_ end]=>destruct v;try discriminate Primary end;apply andb_true_iff in Primary as[_ FQ];apply orb_true_iff in FQ as[FQ|FQ];apply bool_decide_spec in FQ;subst;first[reflexivity|discriminate].
Qed.
End QbKj.
Module QbKk.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbD Qaj QJ Qaq QN QT QQ QY Qab Qac QTX QbKf Qav.
Theorem YfoN {F} root(start:state 64 F)(P:state 64 F->Prop)mark allowed leaf allow p:mapped start -> (forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) -> (forall q,leaf q=true ->Yej root start P q) -> (forall site f args,allow site f=true ->YN site f args ->YcR root start P site f args) ->forallb(YaF mark allowed)(functions guestAst)=true ->site_prefix_check mark allowed leaf allow p=true ->forall st site fin,reached root start p st ->P st ->reached p st site fin ->mark site=true ->P fin.
Proof.
intros M Move Leaves Calls Closed Check.
set(Live:=fun x:state 64 F=>exists u,mapped u/\P u/\memaddrs u=memaddrs start/\be u=be start/\Yx x=Yx u).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->Live x ->Live y).
{ intros x y G(u&Mu&Pu&Du&Bu&Gu);exists u;exact(conj Mu(conj Pu(conj Du(conj Bu(eq_trans G Gu))))). }
assert(Get:forall q x,reached root start q x ->Live x ->P x).
{ intros q x At(u&Mu&Pu&Du&Bu&Eq).
refine(Move u x Mu Eq _ _ Pu);[rewrite Du,(proj2 M),(proj2(path_mapped _ _ _ _ M At));reflexivity|rewrite Bu;exact(reached_byte_order _ _ _ _ At)]. }
assert(Pack:forall x,mapped x ->be x=be start ->P x ->Live x).
{ intros x Mx B Px;exists x;split;[exact Mx|split;[exact Px|split;[rewrite(proj2 Mx),(proj2 M);reflexivity|auto]]]. }
assert(Run:forall st site fin,code st=Yi ->reached root start p st ->Live st ->reached p st site fin ->mark site=true ->Live fin).
{ refine(YfoC mark allowed leaf allow root start Live Same _ _ Closed p Check).
- intros q Leaf x r t At Prior E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Pack t(YI _ _ _ _ E Mx)).
+exact(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))(reached_byte_order _ _ _ _ At)).
+exact(Leaves q Leaf x r t At(Get q x At Prior)E Flow).
- intros q f args Test Here x b ls rt r t At Prior Enter E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Pack t(YI _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))).
+exact(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))(reached_byte_order _ _ _ _ At)).
+exact(Calls q f args Test Here x b ls rt r t At(Get q x At Prior)Enter E Flow). }
intros st site fin At Prior To Mark.
pose proof(path_mapped _ _ _ _ M At)as Ms.
apply(Get site fin(reached_trans _ _ _ _ _ _ At To)).
exact(Run st site fin(proj1 Ms)At(Pack st Ms(reached_byte_order _ _ _ _ At)Prior)To Mark).
Qed.
End QbKk.
Module QbKl.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaa QaG Qab QfZ Qbc Qaj QcZ Qdu QbD QWM Qca Qao Qck Qag QJ Qaq Qac QQ QbA QT.
Open Scope N_scope.
Local Opaque evaluate.
Import Qr7 Qfr Qg8 Qj5 QhA QEC Qv5 QcF Qb0j QlD Qae QxD QPL QbKk QbKf QbKh QacZ.
Definition YfoO q f:=if YfoG q then true else if Yp3 f then true else arithmetic_reader 8 f.
Example allocation_scan_checked:site_prefix_check YW0 Ypf Yme YfoO YaM=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfoP {F}(en gate:state 64 F)ev msg tab bs pl rows n bo arr tx log buf ws dir floor packet bytes fence first owns:let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbI s msg in let words:=fun s:state 64 F=>forall a,YfoI ev msg tab a ->memory s a=memory en a in mapped en ->YF en ev ->YH ev ->Yd9 ev ->w2n msg+176<=scratchStart ->w2n tab+88<=scratchStart ->owns fence(w2n first-w2n fence) ->scan en -> (forall q f args,YfoG q=true ->YN q f args ->YcR YaM en(fun s=>scan s/\ words s)q f args) ->reached YaM en YAg gate ->scan gate/\words gate.
Proof.
intros scan words M Ev Rec Cells Msg Tab Region Seed Data AtGate.
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->scan s/\words s ->scan t/\words t).
{ intros s t Ms Eq D B(Gr&Keep);split.
- exact(Yzi s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ms(f_equal fst Eq)(f_equal snd Eq)D B Region Gr).
- intros a Member;rewrite(f_equal fst Eq:memory t=memory s);now apply Keep. }
refine(YfoN YaM en(fun s=>scan s/\words s)YW0 Ypf Yme YfoO YaM M Same _ _(proj1 allocation_prefix_check)allocation_scan_checked en YAg gate(reached_root _ _) (conj Seed(fun a _=>eq_refl))AtGate eq_refl).
- intros q Pure x o y At Prior Run Flow;destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(path_mapped _ _ _ _ M At)as Mx.
exact(Same x y Mx(YdD no_reads YhH q Pure x y o(proj1 Mx)Run)D B Prior).
- intros q f args Test Here;unfold YfoO in Test.
destruct(YfoG q)eqn:Query;[exact(Data q f args Query Here)|].
destruct(Yp3 f)eqn:Fee.
+intros x p ls rt o y At(Gr&Keep)Enter Run Good;pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1 Gr))as(hp&os&fs&warm&Ptr&Al&Max&_).
pose proof(Yeo5 x y _ _ _ _ _ _(proj1 Mx)Fee Enter Run)as G.
assert(Top:Yn y hp)by(unfold Yn;rewrite G by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Cur:YF x ev)by(unfold YF;rewrite(proj2(Yai _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev At));exact Ev).
assert(Outside:forall a,(forall i,List.In i[64;72;184;192] ->a<>(ev+n2w i)%w) ->memory y a=memory x a).
{ intros a Sep;exact(YhE p(set_locals ls(dec_clock x))a(proj1 Mx) (Yd7w x f args p ls rt ev a(proj1 Mx)Cur Cells Sep Fee Enter) (_,_) (reached_root _ _)(QbA.checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o y Run). }
pose proof(proj1 Rec)as Lo;pose proof(proj1 Cells)as Hi;change(w2n hp<=scratchStart)in Max.
split.
*refine(Yen6 x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)Mx(proj1 Gr)(proj2 Gr)Region Ptr Top Al(conj(N.le_refl _)Max) (fun k I=>G k(or_intror I))D B _).
intros a Fit _;apply Outside;intros i I E;apply(f_equal w2n)in E;destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo in E by lia;lia.
*intros a Member;rewrite Outside;[now apply Keep|].
intros i I E;apply(f_equal w2n)in E;destruct Member as[Eq|[Eq|Eq]];subst a;destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yo in E by lia;lia.
+intros x p ls rt o y At Prior(vs&Args&Look&Tick)Run Good;pose proof(path_mapped _ _ _ _ M At)as Mx.
rewrite(proj1 Mx)in Look;destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(Same x y Mx(Yb3 8 f Test vs p ls rt Look(set_locals ls(dec_clock x))y o(proj1 Mx)Run)D B Prior).
Qed.
End QbKl.
Module QP7.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QU Qak QxD Qb3g QJ Qaf QCx Qhx Qav QN QT QbU Qd6 QhA.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaq Qb3f QPL Qv5 Qb3h.
Definition YfoQ f:=Ypf f&&negb(bool_decide(f=strlit "warm_address")).
Example warm_set_exclusion:forallb(YaF(Yenj warm_addresses)YfoQ)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfoR {F}(x a:state 64 F)f args body ls rt:code x=Yi ->YyJ f=true ->QJ.entry_call x f args body ls rt ->reached body(set_locals ls(dec_clock x))(Ylm warm_addresses)a ->f=strlit "warm_address".
Proof.
intros C W En At;destruct(decide(f=strlit "warm_address"))as[E|N];[exact E|].
assert(Out:YfoQ f=true).
{ unfold YyJ in W;apply existsb_exists in W as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
cbn[map List.In]in In;repeat destruct In as[<-|In];try contradiction;reflexivity. }
pose proof(YeP _ _ warm_set_exclusion _ _ _ _ _ _ C En Out)as Safe.
pose proof(YaU _ _ warm_set_exclusion body(set_locals ls(dec_clock x))_ _ C Safe At)as Bad;discriminate Bad.
Qed.
Lemma YfoS q f args:Yeo7 q=true ->YN q f args ->f=strlit "warm_address" /\ args=[Var Local(strlit "daddr")].
Proof.
destruct q;cbn[Yeo7];try discriminate;intros Test[<- <-].
repeat match type of Test with context[match ?v with _=>_ end]=>destruct v;try discriminate Test end.
apply andb_true_iff in Test as[A B];apply bool_decide_spec in A,B;subst;auto.
Qed.
Lemma YfoT q f args:Yenz q=true ->YN q f args ->f=strlit "ext_code_of" /\ args=[Var Local(strlit "daddr")].
Proof.
destruct q;cbn[Yenz];try discriminate;intros Test[<- <-].
repeat match type of Test with context[match ?v with _=>_ end]=>destruct v;try discriminate Test end.
apply andb_true_iff in Test as[A B];apply bool_decide_spec in A,B;subst;auto.
Qed.
Theorem YfoU {F}(mid u a:state 64 F)q f args p ls rt key top owns tab:code mid=Yi ->aligned 3 key ->w2n key+24<=w2n top ->Ya mid(strlit "daddr")key ->reached Yld mid q u ->YyJ f=true ->YOq q f=true ->YN q f args ->QJ.entry_call u f args p ls rt ->reached p(set_locals ls(dec_clock u))(Ylm tab)a -> (tab=Ytp \/tab=block_reads) ->Ya a(strlit "addr")key/\Yca 20(Yaj owns key top)key.
Proof.
intros C Al Size Word At W Mark Here En Inside Read.
unfold YOq in Mark;rewrite W in Mark;cbn in Mark.
apply orb_true_iff in Mark as[Delegated|Warm].
- destruct(YfoT q f args Delegated Here)as[-> ->].
exact(Yeo1 mid u a q p ls rt tab key top owns C Word Al Size At Delegated En Inside Read).
- destruct(YfoS q f args Warm Here)as[-> ->].
pose proof(YJ _ _ C _ _ At)as Cu.
pose proof(YeP _ _ read_helpers_closed _ _ _ _ _ _ Cu En eq_refl)as Safe.
pose proof(YaU _ _ read_helpers_closed p(set_locals ls(dec_clock u))_ _ Cu Safe Inside)as Bad.
destruct Read as[->| ->];discriminate Bad.
Qed.
Lemma YfoV q f args:YyJ f=true ->Y3u q f=true ->YN q f args ->f<>strlit "warm_address".
Proof.
intros W Test H ->.
unfold Y3u in Test;rewrite W in Test.
change((Y0r q||Yeo6 q)=true)in Test.
apply orb_true_iff in Test as[T|T].
- destruct q;cbn[Y0r]in T;try discriminate T.
destruct H as[->_];repeat match type of T with context[match ?v with _=>_ end]=>destruct v;try discriminate T end.
apply andb_true_iff in T as[_ Bad];discriminate Bad.
- destruct q;cbn[Yeo6]in T;try discriminate T;destruct H as[->_];discriminate T.
Qed.
End QP7.
Module QbKm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaQ Qab QT QJ QqP Qeg.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas Qbi Qhx Qau Qae QZ Qa8 Qaa QaT QaP.
Import lemmas.
Import Qbi QbKh Qao Qad.
Lemma YfoW {F}(s:state 64 F)bs tx msg fence first owns frame tab:Y7 s bs tx msg fence first owns ->Yl s msg 152=Word tab ->YH frame ->w2n msg<=w2n tab ->exists hp,Yn s hp/\w2n hp<=w2n Yy/\forall a,YfoI frame msg tab a -> (a=(frame+n2w 168)%w/\w2n a=w2n frame+168/\scratchStart<=w2n a) \/ (w2n msg<=w2n a/\w2n a+8<=w2n hp).
Proof.
intros(hp&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Slot(Lo&Hi&Al)Floor.
inversion Warm as[|spec item tail rest Fields Rest];subst.
destruct Fields as((_&S) &Bytes&Stride);change(Yl s msg 152=Word(Yq item))in S.
rewrite Slot in S;injection S as ->.
destruct(proj1(proj1 Gr item(in_or_app(os++fs) (item::rest)item(or_intror(or_introl eq_refl)))))as(L&Width&Wide&Live).
pose proof(YcI _ _ _ _ _ _ Live L Wide(Yq item)88(or_introl(conj eq_refl eq_refl)))as Size.
exists hp;split;[exact H|split;[exact Max|]].
intros a[E|[E|E]];subst a.
- left;split;[reflexivity|];rewrite Yo by(unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia);lia.
- right;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- right;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QbKm.
Module QbKn.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QC4 QbJ Qaw QeX QhJ Qfn QbA QQ Qah Qaf QJ Qaq QG QY Qab QeA QN QT.
Open Scope N_scope.
Local Opaque evaluate.
Local Example optional_decl:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example empty_decl:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)).
Proof. vm_compute;reflexivity. Qed.
Local Definition YfoX f:=bool_decide(f=strlit "get_account_optional")||bool_decide(f=strlit "acct_empty").
Local Example read_account_checked:checked_frame_control(fun _=>false)YfoX(Yh guestFn_get_account)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfoY input ctxt initial k s t ret a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)(Yh guestFn_acct_empty)s ->scratchStart<=w2n a ->evaluate(Yh guestFn_acct_empty,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Decls Visit Above Run.
set(start:=set_clock k initial)in*.
assert(Map:mapped start).
{ split.
- change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial Decls).
- change(memaddrs initial=ordinaryDomain);exact(YQ guestAst _ initial Decls). }
pose proof(YJ _ _(proj1 Map)_ _ Visit)as Code.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Make&Rest&Tail&Frame&Tick).
lazymatch type of Args with extra.OPT_MMAP _ ?es=_=>set(operands:=es)in*end.
assert(Here:YN(Yh guestFn_acct_empty)(strlit "acct_new")operands)by(split;reflexivity).
assert(Entry:QJ.entry_call s(strlit "acct_new")operands body ls rt).
{ exists vs;split;[exact Args|split;[exact Lookup|eapply Yaod;exact Run]]. }
assert(Root:Yiq start(strlit "empty_trie_root")).
{ change(Yiq initial(strlit "empty_trie_root")).
eapply(Y3O _ guestAst _ initial false);[discriminate|exact Decls|vm_compute;reflexivity]. }
pose proof(Yboc start s _ _ body ls rt a Map(Qaw.Yac _ _ _ Decls)Root Visit Here Entry Above)as Writes.
pose proof(YhE body(set_locals ls(dec_clock s))a Code Writes(body,set_locals ls(dec_clock s))(reached_root _ _) (QbA.checked_callee _ _ _ _ _ _ Code Entry)_ _ Make)as Keep.
change(memory(Yj t)a=memory s a).
rewrite Frame,(Yke _ _ _ _ Tail);exact Keep.
Qed.
Definition YfoZ {F} root(start:state 64 F)a:Prop:=forall s t value,reached root start(Yh guestFn_get_account_optional)s ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return value),t) ->memory t a=memory s a.
Theorem Yfoa input ctxt initial k root scope s t ret a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start root scope ->YfoZ root scope a ->reached root scope(Yh guestFn_get_account)s ->scratchStart<=w2n a ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Decls start Root Optional Visit Above Run.
assert(Code:code start=Yi).
{ change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial Decls). }
pose proof(YJ QG.entry_call start Code _ _ Root)as ScopeCode.
set(P:=fun u:state 64 HostMemory.HostMemory=>memory u a=memory s a).
assert(Calls:Yyg root scope P YfoX).
{ intros f vs body ls rt Allowed Lookup u v value At Eval Before.
unfold YfoX in Allowed;apply orb_true_iff in Allowed as[Name|Name];apply bool_decide_spec in Name;subst f.
- unfold lookup_code in Lookup;rewrite optional_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
unfold P in*;change(memory v a=memory s a).
rewrite(Optional u v value At Eval);exact Before.
- unfold lookup_code in Lookup;rewrite empty_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
unfold P in*;change(memory v a=memory s a).
rewrite(YfoY input ctxt initial k u v value a Decls(reached_trans _ _ _ _ _ _ Root At)Above Eval);exact Before. }
exact(YNv root scope P ScopeCode(fun _=>false)YfoX Calls ltac:(intros p No;discriminate No)_ read_account_checked s t _ Visit Run Logic.I eq_refl).
Qed.
End QbKn.
Module QbKo.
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
Import QcX QaMl QaP QQ QWM QcY Qai Qaqw Qaf Qgv QJ QN QG Qhp QhG.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.
Import QT QbKh QbKm QaQ Qao QZ QBg QbKn Qec Q6e Qan.
Theorem Yfob input ctxt s0 k en last rv nib frame msg tab bs tx fence first owns sp lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->Y7 en bs tx msg fence first owns ->Yl en msg 152=Word tab ->YH frame ->w2n msg<=w2n tab ->w2n msg+176<=scratchStart ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n frame+168 ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->w2n nib+64<=w2n msg ->w2n YG<=w2n msg ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->forall a,YfoI frame msg tab a ->memory last a=memory en a.
Proof.
intros D start At Gr Slot Rec Order Room Sp Cap Nib NBound Sponge U P Run Time a Member.
destruct(YfoW en bs tx msg fence first owns frame tab Gr Slot Rec Order)as(hp&H&Max&Bounds).
destruct(Bounds a Member)as[(_&Off&High)|(Lo&End)].
- exact(YdyZ input ctxt s0 k en last rv nib a hp sp lower D At High H Max Sp ltac:(lia)U P Time Nib ltac:(lia)Run).
- refine(YkG en last a rv(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ At)_ Run).
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At H Max End Nib ltac:(lia)ltac:(lia)U P Run Time).
Qed.
Theorem Yfoc input ctxt s0 k en last rv frame msg tab bs tx fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_acct_empty)en ->mapped en ->Y7 en bs tx msg fence first owns ->Yl en msg 152=Word tab ->YH frame ->w2n msg<=w2n tab ->evaluate(Yh guestFn_acct_empty,en)=(Some(panSem.Return rv),last) ->forall a,YfoI frame msg tab a ->memory last a=memory en a.
Proof.
intros D start At M Gr Slot Rec Order Run a Member.
destruct(YfoW en bs tx msg fence first owns frame tab Gr Slot Rec Order)as(hp&H&Max&Bounds).
destruct(Bounds a Member)as[(_&_&High)|(Lo&End)].
- exact(YfoY input ctxt s0 k en last rv a D At High Run).
- exact(YYf en last hp rv M H Max Run a ltac:(lia)).
Qed.
Theorem Yfod {F}(en last:state 64 F)rv buf frame msg tab bs tx fence first owns:code en=Yi ->Y7 en bs tx msg fence first owns ->Yl en msg 152=Word tab ->YH frame ->w2n msg<=w2n tab ->w2n msg+176<=scratchStart ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n msg ->evaluate(Yh guestFn_sk_make,en)=(Some(panSem.Return rv),last) ->forall a,YfoI frame msg tab a ->memory last a=memory en a.
Proof.
intros C Gr Slot Rec Order Room Buf Before Run a Member.
destruct(YfoW en bs tx msg fence first owns frame tab Gr Slot Rec Order)as(hp&H&Max&Bounds).
apply(proj2(YjT en last buf rv C Buf ltac:(pose proof(w2n_lt msg);lia)Run));right.
destruct(Bounds a Member)as[(_&_&High)|(Lo&End)];lia.
Qed.
End QbKo.
Module QbKp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaQ QQ Qab QT QJ QqP Qeg.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas QaC QaK Qbi Qhx Qat Qau Qa0 Qbh QZ Qa8 Qaa QaT QU QbC QaP.
Import lemmas.
Import Qbi Qbl.
Definition warm_peer_frame {F}(s t:state 64 F)msg:=forall h ws,List.Forall2(YaV s msg)message_access_rows ws -> (forall r,List.In r ws ->Ybi s h r) ->forall r,List.In r ws ->forall b len a,YV r b len ->YC b len a ->memory t a=memory s a.
Theorem Yfoe {F}(s t:state 64 F)bs tx msg fence first owns tab:Y7 s bs tx msg fence first owns ->Yl s msg 152=Word tab -> (forall a,YC fence(w2n first-w2n fence)a ->memory t a=memory s a) ->warm_peer_frame s t msg ->Yl t msg 152=Yl s msg 152/\Yl t tab 72=Yl s tab 72.
Proof.
intros(hp&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Slot Words Peers.
inversion Warm as[|spec item tail rest Fields Rest];subst.
destruct Fields as((_&S) &Bytes&Stride);change(Yl s msg 152=Word(Yq item))in S.
rewrite Slot in S;injection S as ->.
assert(Ready:forall r,List.In r(item::rest) ->Ybi s hp r).
{ intros r InR;exact(proj1(proj1 Gr r(in_or_app(os++fs) (item::rest)r(or_intror InR)))). }
destruct(Ready item(or_introl eq_refl))as(L&Width&Wide&Live).
pose proof(YcI _ _ _ _ _ _ Live L Wide(Yq item)88(or_introl(conj eq_refl eq_refl)))as Size.
unfold Yl;split.
- apply Words;unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- refine(Peers hp(item::rest)Warm Ready item(or_introl eq_refl) (Yq item)88 _(or_introl(conj eq_refl eq_refl))_).
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
Import QDq Qao Qad.
Theorem Yfof {F}(s t:state 64 F)bs tx msg fence first owns spec dst key value ret:Y7 s bs tx msg fence first owns -> ((List.In spec(block_rows++[YaJ]) /\Yl s bs(record_offset spec)=Word dst) \/ (List.In spec tx_rows/\Yl s tx(record_offset spec)=Word dst)) ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros(hp&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Choice M D K V Run a Hi.
assert(Bound:exists r,List.In r((os++fs)++ws) /\Yq r=dst).
{ destruct Choice as[(InS&Slot)|(InS&Slot)].
- destruct(Ybq s bs _ _ spec Block InS)as(pre&r&post& -> & ((_&S) &_)).
exists r;split;[apply in_or_app;left;apply in_or_app;left;apply in_or_app;right;now left|rewrite Slot in S;congruence].
- destruct(Ybq s tx _ _ spec Tx InS)as(pre&r&post& -> & ((_&S) &_)).
exists r;split;[apply in_or_app;left;apply in_or_app;right;apply in_or_app;right;now left|rewrite Slot in S;congruence]. }
destruct Bound as(r&InR& <-).
exact(YM3 s t hp r key value ret(proj1(proj1 Gr r InR))H Max M D K V Run a Hi).
Qed.
End QbKp.
Module QbKq.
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
Import QDs Qau Qa8 Qat Qaa Qa0 Qdi QaT Qbl QZ QQ QJ Qab QU Qad QT QpS.
Open Scope N_scope.
Import QjQ QdB QFO.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAq QJa Qln Qe3 QIz QYG.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qfr Qb4A Qcw QbKp Q6w QYG QbKh Qao.
Import Parameters.
Theorem Yfog {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)owns frame tab spec dst key value ret:owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->YH frame ->Yl s msg 152=Word tab ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns -> ((List.In spec(block_rows++[YaJ]) /\Yl s bs(record_offset spec)=Word dst/\Yemg s tx spec owns key) \/ (List.In spec tx_rows/\Yl s tx(record_offset spec)=Word dst/\List.In(record_offset spec)[8;24;40;56] /\ w2n key+record_key_size spec<=dimword 64/\ (forall x,YcM key(record_key_size spec)x ->exists b len,owns b len/\YC b len x))) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->forall a,YfoI frame msg tab a ->memory t a=memory s a.
Proof.
intros Bs Tx Fence M Rec Tab Scan Choice D K V Run a Member.
destruct(Y0v s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Scan)as(Runtime&Cat).
destruct Member as[->|Low].
- refine(Yfof s t bs tx msg fence first owns spec dst key value ret Runtime _ M D K V Run _ _).
+tauto.
+destruct Rec as(Lo&Hi&_);change(w2n Yy)with scratchStart;rewrite Yo by(unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia);lia.
- assert(Frame:(forall x,YC fence(w2n first-w2n fence)x ->memory t x=memory s x) /\warm_peer_frame s t msg).
{ destruct Choice as[(Bin&BSlot&Query)|(Tin&TSlot&Mark&Fit&Query)].
- destruct(Yemi s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec dst key value ret owns Bs Tx Fence M Runtime Cat Bin BSlot Query D K V Run)as(_&Words).
split;[exact(fun x=>Words fence _ x Fence)|exact(YepG s t bs tx msg fence first owns spec dst key value ret Runtime Bin BSlot M D K V Run)].
- destruct(Yemo s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec dst key value ret owns Bs Tx Fence M Runtime Cat Tin Mark TSlot Fit Query D K V Run)as(_&Words&Peers).
exact(conj(fun x=>Words fence _ x Fence)Peers). }
destruct(Yfoe s t bs tx msg fence first owns tab Runtime Tab(proj1 Frame)(proj2 Frame))as(MsgWord&TabWord).
destruct Low as[->| ->];assumption.
Qed.
End QbKq.
Module QbKr.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QU QQ QJ QqP Qcg QhV QaH Qfv Qj5 QcF Qkf Qak QdK Qfr Qg8 QaC Qat QfQ QbU Qas QZ Qac Qay QcB QaU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import Qdp QaT Qau QbKZ Qhx QCx Qcw Qa0 Qbl.
Local Abbreviation row:=(Build_record_table 40 52 56 8).
Import Qd6 QbKa QbKp QbKq QbKh Qao.
Theorem Yfoh {F}(start x z:state 64 F)body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first frame tab(owns:word 64->N->Prop):let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let call:=set_locals ls(dec_clock x)in let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbI s msg in(forall b len,Yaj base packet stop b len ->owns b len) ->mapped start ->reached QG.entry_call start(Ylm transaction_code)x ->installed_key_address x ->QJ.entry_call x(strlit "htab_set")(table_arguments transaction_code)body ls rt ->evaluate(body,call)=(r,z) ->Yah r ->scan call ->YH frame ->Yl call msg 152=Word tab ->forall a,YfoI frame msg tab a ->memory z a=memory call a.
Proof.
intros base call scan Sub M At(bs0&Bs0&Sk)En Eval Flow(Gr&Ix)Rec Handle.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcN x z(strlit "htab_set") (table_arguments transaction_code)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
set(key:=YD bs).
pose proof(proj1 Gr)as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&Fit&End&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Bs0;injection Bs0 as<-.
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(Yfnw start x key(proj1 M)At Sk ltac:(lia))as K.
assert(Tin:List.In row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(YBs x transaction_code body ls rt(proj1 Mx)En)as(-> &holder&dst&actual& (Hg&Dom&Slot&Dst&Key&Val) &Actual).
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
change(Ya x(strlit "k")actual)in Actual;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as<-.
assert(BsO:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Sub;left;left;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
refine(Yfog call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns frame tab row dst key(n2w 1)v BsO TxO FenceO Mx Rec Handle Gr _ Dst Key Val Eval).
right;split;[exact Tin|split;[exact Slot|split;[cbn;tauto|split;[change(w2n key+52<=dimword 64);lia|]]]].
intros a(j&J& ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold YC;rewrite(YoB key 52 j ltac:(lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
Qed.
Theorem Yfoi {F}(x z:state 64 F)field body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first frame tab(owns:word 64->N->Prop):let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let call:=set_locals ls(dec_clock x)in let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbI s msg in(forall b len,Yaj base packet stop b len ->owns b len) ->mapped x ->(field=Ytp \/field=block_reads) ->(exists key,Ya x(strlit "addr")key/\Yca 20 owns key) ->QJ.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->evaluate(body,call)=(r,z) ->Yah r ->scan call ->YH frame ->Yl call msg 152=Word tab ->forall a,YfoI frame msg tab a ->memory z a=memory call a.
Proof.
intros base call scan Sub M Cases(key&Named&Query)En Eval Flow(Gr&Ix)Rec Handle.
destruct(YcN x z(strlit "htab_set") (table_arguments field)body ls rt r(proj1 M)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
destruct(YBs x field body ls rt(proj1 M)En)as(-> &holder&dst&actual&Fields&Actual).
pose proof(proj1 Gr)as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&Fence&Fit&End&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds).
assert(BsO:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Sub;left;left;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
destruct Cases as[->| ->];destruct Fields as(Hg&Dom&Slot&D&K&V);change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Named;rewrite Named in Actual;injection Actual as<-.
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
refine(Yfog call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns frame tab(Build_record_table 8 20 24 32)dst key(n2w 1)v BsO TxO FenceO M Rec Handle Gr _ D K V Eval).
right;split;[left;reflexivity|split;[exact Slot|split;[left;reflexivity|exact Query]]].
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as<-.
refine(Yfog call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns frame tab YaJ dst key(n2w 1)v BsO TxO FenceO M Rec Handle Gr _ D K V Eval).
left;split;[apply in_or_app;right;now left|exact(conj Slot(or_introl Query))].
Qed.
End QbKr.
Module QbKs.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU QyC Qaq QcF QO1 QQA Qr7 Qfr Qg8 QcB QbKQ Qj5 QaC QbU Qas Qhj QfQ QfG Qbs QZ QaM QY Qab Qaj QJ QG QQ QN QT Qac QaH Qfv QU Qai ProtectedGlobal.
Import Qb3f QbKY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbKX QbKa Qhx QCx Qb3p Qan QcX QHS Qay QSN Qak QbKj QbKh QWM QP7 Qb3g QbU QdK QbG Qbn QcY Qcg Qao QbKo QbKr Qb47 Q0j.
Theorem Yfoj input ctxt s0 k x z lower site fn argv body ls rt r frame tab bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first key:let start:=set_clock k s0 in let en:=set_locals ls(dec_clock x)in let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let owns:=Yaj(fun b len=>base b len \/(b=bo/\len=Ydl bo arr))packet stop in let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbI s msg in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->mapped start ->reached QG.entry_call start body en ->mapped x ->Y0r site=true ->YN site fn argv ->QJ.entry_call x fn argv body ls rt ->Ya en(strlit "addr")key ->sourceBase<=w2n key ->w2n key+20<=w2n bs ->YH frame ->Yl en msg 152=Word tab ->w2n msg<=w2n tab ->w2n msg+176<=scratchStart ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->w2n(YD bs)+52<=w2n bo ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->YB QG.entry_call start lower ->YA QG.entry_call start lower -> (forall q u,reached body en q u ->installed_key_address u) -> (forall u,reached body en after_block_read u ->exists nib,FLOOKUP(globals u)YaG=Some(ValWord nib) /\w2n nib+64<=w2n pl) -> (forall u o t,reached body en after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaZ o ->lower<=clock t ->exists sp,FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n frame+168) ->evaluate(body,en)=(r,z) ->Yah r ->lower<=clock z ->scan en ->forall a,YfoI frame msg tab a ->memory z a=memory en a.
Proof.
intros start en base owns scan D M Global Mx Primary Here Enter Key Low High Rec Slot Order Room Sponge PlBs BsBo BoArr Floor Before Buf Pl Bo KeyBo KeyArr ArrTx U P KeyAt NibAt SpAt Eval Flow Cut Init.
pose proof(YfoM site fn argv Primary Here)as(Writer&NC&_).
assert(Names:fn=strlit "is_account_alive" \/fn=strlit "ext_code_of").
{ destruct site;cbn[Y0r]in Primary;try discriminate;destruct Here as[<- <-].
repeat match type of Primary with context[match ?v with _=>_ end]=>destruct v;try discriminate Primary end.
apply andb_true_iff in Primary as[_ Pass];apply orb_true_iff in Pass as[Eq|Eq];apply bool_decide_spec in Eq;auto. }
assert(Non:account_leaf fn=false)by(destruct Names as[->| ->];reflexivity).
assert(NB:fn<>strlit "compute_jumpdests")by(destruct Names as[->| ->];discriminate).
assert(Reg:owns fence(w2n first-w2n fence))by(left;left;right;auto).
assert(Sub:forall b len,Yaj base packet stop b len ->owns b len)by(intros b len[I|I];[left;now left|now right]).
set(W:=fun u:state 64 HostMemory.HostMemory=>forall a,YfoI frame msg tab a ->memory u a=memory en a).
assert(HSlot:forall u,W u ->Yl u msg 152=Word tab).
{ intros u Keep;unfold Yl;rewrite Keep;[exact Slot|right;now left]. }
assert(Move:forall u t,mapped u ->Yx t=Yx u ->memaddrs t=memaddrs u ->be t=be u ->scan u/\W u ->scan t/\W t).
{ intros u t Mu E Dom B(Gr&Old);split.
- exact(Yzi u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mu(f_equal fst E)(f_equal snd E)Dom B Reg Gr).
- intros a Member;rewrite(f_equal fst E:memory t=memory u);exact(Old a Member). }
assert(Tree:scan z/\W z).
{ refine(Yeoy x z fn argv body ls rt r(fun s=>scan s/\W s)lower Yuc account_leaf 5 Mx Move _ _ Non(Yep0 fn Writer NC NB)Enter Eval Flow Cut(conj Init(fun a _=>eq_refl))).
- intros q u o t Mark At Run Out Time(Gr&Old).
pose proof(path_mapped _ _ _ _(Mx:mapped en)At)as Mu.
apply orb_true_iff in Mark as[Witness|SetterMark].
+apply Y28 in Witness;subst q.
destruct(NibAt u At)as(nib&Nw&Below).
destruct(SpAt u o t At Run Out Time)as(sp&SPtr&Cap).
pose proof(reached_trans _ _ _ _ _ _ Global At)as All.
split;[exact(proj1(YeoX input ctxt s0 k u t lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first nib o D All Nw Below Sponge PlBs BsBo BoArr Floor Before Buf Pl Bo U P Run Out Time Gr))|].
destruct(Y42 u t o(proj1 Mu)Run Out)as[v ->].
intros a InA;rewrite(Yfob input ctxt s0 k u t v nib frame msg tab bs tx fence first owns sp lower D All(proj1(proj1 Gr)) (HSlot u Old)Rec Order Room SPtr Cap Nw ltac:(lia)ltac:(lia)U P Run Time a InA);exact(Old a InA).
+destruct(Yenl q SetterMark)as[field ->].
destruct(YSH field u t o(proj1 Mu)Run Out)as(pc&l&sh&v&fin&En&SetRun& ->).
set(sub:=set_locals l(dec_clock u))in*.
destruct(Move u sub Mu eq_refl eq_refl eq_refl(conj Gr Old))as(SG&WO).
assert(Post:scan fin/\W fin).
{ assert(Keep: (scan fin/\forall a,Yi6 pl bo a ->memory fin a=memory sub a) /\ (forall a,YfoI frame msg tab a ->memory fin a=memory sub a)).
{ destruct(decide(field=transaction_code))as[->|Other].
- pose proof(reached_trans _ _ _ _ _ _ Global At)as All;pose proof(KeyAt _ _ At)as Addr.
split;[exact(Yfny start u fin pc l sh _ bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first M All Addr En SetRun I SG)|].
exact(Yfoh start u fin pc l sh _ bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first frame tab owns Sub M All Addr En SetRun I SG Rec(HSlot sub WO)).
- assert(Cases:field=Qhx.Ytp \/field=block_reads).
{ destruct field;try tauto;exfalso;pose proof(YfoR x u fn argv body ls rt(proj1 Mx)Writer Enter At);destruct Names as[->| ->];congruence. }
destruct(Yfnt site fn argv Primary Here)as(Read&Args).
destruct(Yenu fn Read)as(p0&sh0&Look&Check).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Look Found)as ->.
assert(Local:Ya u(strlit "addr")key).
{ apply(Yeny p0 en key(proj1 Mx)Check Key _ u At);destruct Cases as[->| ->];reflexivity. }
assert(Lo:88<=w2n key)by(unfold sourceBase in Low;lia).
split;[exact(Yfns u fin field pc l sh _ bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first Mu Cases(ex_intro _ key(conj Local(conj Lo High)))En SetRun I SG)|].
refine(Yfoi u fin field pc l sh _ bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first frame tab owns Sub Mu Cases _ En SetRun I SG Rec(HSlot sub WO)).
exists key;split;[exact Local|apply(Yfnq bs key owns);try assumption].
left;left;left;left;unfold YbC;right;right;right;right;right;auto. }
split;[exact(proj1(proj1 Keep))|intros a InA;exact(eq_trans(proj2 Keep a InA)(WO a InA))]. }
exact(Move fin(set_locals(locals u)fin) (YI _ _ _ _ SetRun Mu)eq_refl eq_refl eq_refl Post).
- intros q g xs u pc l sh o t Leaf At H En sub Run Out Time(Gr&Old).
pose proof(path_mapped _ _ _ _(Mx:mapped en)At)as Mu.
pose proof(YbD body en q u g xs pc l sh At H En)as Into;fold sub in Into.
unfold account_leaf in Leaf;apply existsb_exists in Leaf as(g0&Member&Eq);apply bool_decide_spec in Eq;subst g0.
cbn[List.map List.In]in Member;destruct Member as[<-|[<-|[]]].
+pose proof(KeyAt _ _ At)as Addr.
split;[exact(proj1(Yfo0 u t xs pc l sh o bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first Mu Addr PlBs KeyBo KeyArr ArrTx En Run Out Gr))|].
destruct(YcN u t(strlit "sk_make")xs pc l sh o(proj1 Mu)ltac:(vm_compute;reflexivity)En Run Out)as[v ->].
destruct En as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look)as ->;destruct Addr as(bs0&Bs0&Sk).
pose proof(proj1(proj1 Gr))as(hp&os&fs&ws0&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&_).
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Bs0;injection Bs0 as<-.
intros a InA;rewrite(Yfod sub t v(YD bs)frame msg tab bs tx fence first owns(proj1 Mu)(proj1(proj1 Gr))(HSlot sub Old)Rec Order Room Sk ltac:(lia)Run a InA);exact(Old a InA).
+split;[exact(proj1(Yep1 u t xs pc l sh o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns Mu En Run Out Gr Reg Pl Bo))|].
destruct(YcN u t(strlit "acct_empty")xs pc l sh o(proj1 Mu)ltac:(vm_compute;reflexivity)En Run Out)as[v ->].
destruct En as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look)as ->.
intros a InA;rewrite(Yfoc input ctxt s0 k sub t v frame msg tab bs tx fence first owns D(reached_trans _ _ _ _ _ _ Global Into)Mu(proj1(proj1 Gr))(HSlot sub Old)Rec Order Run a InA);exact(Old a InA). }
exact(proj2 Tree).
Qed.
End QbKs.
Module QQW.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyC QcF QO1 QQA QcB QbKQ Qj5 Qas QfG Qbs Qaa Qad QaM Qab QJ QN QT QaH Qfv ProtectedGlobal.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qhx QSN Q5A QWM Qao QxB QlD.
Lemma Y5e(frame msg tab written pl bo a:word 64):YH frame ->w2n msg+176<=w2n written ->w2n tab+88<=w2n written ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->Yi6 pl bo a \/YiR frame msg tab a ->w2n a+8<=w2n written \/w2n Yy<=w2n a.
Proof.
intros(Lo&Hi&Al)Msg Tab Pl Bo WordAt;pose proof(w2n_lt written)as Wd;change(w2n Yy)with scratchStart.
destruct WordAt as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
- destruct Early as[<-|[<-|[<-|[<-|[]]]]];left;rewrite Yo by lia;lia.
- destruct Inside;left;lia.
- subst a;right;rewrite Yo by(pose proof(w2n_lt frame);unfold scratchEnd,scratchStart in Hi;change(dimword 64)with 18446744073709551616;lia);lia.
- subst a;left;rewrite Yo by lia;lia.
- subst a;left;rewrite Yo by lia;lia.
- subst a;left;rewrite Yo by lia;lia.
- subst a;left;rewrite Yo by lia;lia.
Qed.
End QQW.
Module QbKt.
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
Open Scope N_scope.
Import alignment.
Import QcA Qcy Qau Qat Qfw Qae QaT Qa8 QQ QT QJ QaP Qb2 Qit QdB Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Qit QeG QQ Qab QJ Qat Qae Qad.
Open Scope N_scope.
Import Qa8 Qln QBR QVG QeG QNh Qb5b QRX Qg8 Qb3j.
Definition Y8s {F}(s:state 64 F)hp(X:word 64->N->Prop):=forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq ix)) ->YaD s hp ix ->forall b len,YV ix b len ->X b len.
Theorem Yfok {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first hp top(owns X:word 64->N->Prop):mapped s ->YxB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->YbI s msg ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->Yj5 s bs tx msg owns X -> (forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq ix)) ->YaD s hp ix ->forall b n,YV ix b n ->X b n) -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall b n a,X b n ->YC b n a ->memory t a=memory s a) ->YxB t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\YbI t msg/\ Yj5 t bs tx msg owns X/\Y8s t top X.
Proof.
intros M Scan IxSep H Stop Al Span Cover IxCover G Dom Byte Keep.
split;[exact(Yewk s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns X M Scan H Stop Al Span Cover IxCover G Dom Byte Keep)|].
destruct Scan as(Tables&h&parts&records&zones&old&fresh&index&H0&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Rest).
unfold Yn in H0,H;rewrite H in H0;injection H0 as<-.
pose proof Tables as(h&os&fs&ws&Ptr&_&Max&Bl&Tr&Fence&Msg&Bound&_).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(YAr s bs tx msg fence first hp owns Tables H)as(os0&fs0&ws0&Block&Tx&Warm&Gr&Recover).
assert(Read:forall a,YiJ bs tx msg((os0++fs0)++ws0)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os0 fs0 ws0 H Block Tx Warm Gr a C)as(b&k&Owned&Inside);exact(Keep b k a Owned Inside). }
assert(NewName:FLOOKUP(globals t)(Yag false)=Some(ValWord(Yq index)))by(rewrite G by(cbn;tauto);exact Name).
assert(NewReady:YaD t top index).
{ destruct Ready as(L&W&S0&Ct);split;[exact L|split;[exact W|split;[exact S0|]]].
apply(Yf8 s t hp top _ _ _(table_lanes index)_ Ct(proj1 Span)W eq_refl Dom Byte).
intros b k a Seg C;exact(Keep b k a(IxCover index Name(conj L(conj W(conj S0 Ct)))b k Seg)C). }
assert(NewIndex:Y8s t top X).
{ intros ix Ni Ri;rewrite NewName in Ni;injection Ni as Addr.
pose proof(Ya9 t top top index ix(YaQ _ _ _ NewReady) (YaQ _ _ _ Ri)Addr)as ->;exact(IxCover ix Name Ready). }
split;[|split;[|exact NewIndex]].
2:{ apply(Yeto s t bs tx msg fence first hp top owns X Tables H(proj1 Span)Dom Byte Cover).
intros os1 fs1 ws1 B0 T0 W0 G0 a C;destruct(Cover hp os1 fs1 ws1 H B0 T0 W0 G0 a C)as(b&k&Owned&Inside);exact(Keep b k a Owned Inside). }
refine(YeoA s t msg hp top index ws0 IxSep H ltac:(lia) (proj1 Span)Name(G(Yag false)ltac:(cbn;tauto))Ready Warm _ Dom Byte _ _ _).
- intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I)))).
- intros a C;apply Read;right;right;left;exact C.
- intros b k a Seg C;exact(Keep b k a(IxCover index Name Ready b k Seg)C).
- intros r I b k a Seg C;apply Read;right;right;right;exists r,b,k;split;[apply in_or_app;right;exact I|auto].
Qed.
End QbKt.
Module QbKu.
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
Open Scope N_scope.
Import alignment.
Import Qau Qat Qfw Qae QaT Qa8 QQ QT QJ QaP Qb2 Qel Qbi QaQ Qit QdB Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Qit QQ Qab QJ Qat Qae Qad.
Open Scope N_scope.
Import Qbi Qa8 QaQ Qln QBR Qfr QNh QRX Qg8 QbKt QHr QOE QlD QbIi.
Definition Yfol(written base:word 64)(len:N):=88<=w2n base/\24<=len/\w2n base+len<=w2n written.
Lemma Yfom {F}(s:state 64 F)bs tx msg fence first written owns:Y7 s bs tx msg fence first owns ->Yn s written ->88<=w2n bs ->Yj5 s bs tx msg owns(Yfol written).
Proof.
intros(h&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Rest)H Bs.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
intros hp os fs ws Ptr B T W Gr a Cell.
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct Cell as[C|[C|[C|(r&b&len&I&Seg&C)]]].
- exists bs,80;split;[unfold Yfol;lia|exact C].
- exists tx,72;split;[unfold Yfol;lia|exact C].
- exists msg,176;split;[unfold Yfol;lia|exact C].
- destruct(proj1(proj1 Gr r I))as(Base&Width&Stride&Live).
exists b,len;split;[exact(YcI s written _ _ _ _ Live Base Stride b len Seg)|exact C].
Qed.
Lemma Yfon {F}(s:state 64 F)written second:YiY s written second ->exists hp a b,Yn s hp/\aligned 3 hp/\w2n hp<=w2n Yy/\ Yd6 s hp(Yfol written)[auth_row written a;auth_row second b].
Proof.
intros(hp&a&b&H&A&Cap&Rows&Peers);exists hp,a,b;split;[exact H|split;[exact A|split;[exact Cap|]]].
split;[|exact Peers];intros row I;destruct(Rows row I)as(Ready&Sep);split;[exact Ready|].
intros base len ptr k(Low&Size&End)Seg.
pose proof(Sep Ync(w2n written-w2n Ync)ptr k(conj eq_refl eq_refl)Seg)as Apart.
unfold YU in*;change(w2n Ync)with 88 in Apart;lia.
Qed.
Theorem Yfoo {F}(s head:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first written top owns:mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YbI s msg ->88<=w2n bs ->Yn s written ->YTG s head written ->Yn head top ->aligned 3 top ->w2n top<=w2n Yy ->let X:=Yfol written in YxB head bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ YbI head msg/\Yj5 head bs tx msg owns X/\Y8s head top X.
Proof.
intros M Scan Sep Bs H(Names&Dom&Byte& (old&new&Old&New&Span) &Frame)Top Al Cap X.
unfold Yn in Old,New,H,Top;rewrite H in Old;injection Old as<-;rewrite Top in New;injection New as<-.
pose proof(Yfom s bs tx msg fence first written owns(proj1 Scan)H Bs)as Cover.
assert(Keep:forall b len a,X b len ->YC b len a ->memory head a=memory s a).
{ intros b k a(_&_&Bound)In;apply Frame;left;unfold YC in In;lia. }
assert(IndexCover:forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq ix)) ->YaD s written ix ->forall b k,YV ix b k ->X b k).
{ intros ix Name(Base&Width&Stride&Live)b k Seg.
exact(YhM s written _ _ _ _ Live Base Stride b k Seg). }
exact(Yfok s head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first written top owns X M(Yewj s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X written Scan H(fun p r z D=>Yn1 s written dir p r z D))Sep H Top Al(conj Span Cap)Cover IndexCover Names Dom Byte Keep).
Qed.
End QbKu.
Module QTe.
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
Open Scope N_scope.
Import alignment.
Import Qau Qat Qfw Qae QaT Qa8 QU QQ QN QT QJ QaP Qb2 Qit QdB QdQ Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QU Qit QQ Qab QJ QN Qat Qae Qad.
Open Scope N_scope.
Import QdQ Qln QBR Qfr QNh QRX Qg8.
Import QbKu QbIL QHr QOE SiteTracker Qa2 Qu1 QoR ProtectedGlobal QlD Q80 QJ Qa8 Qau QbKt.
Import panLang.
Local Opaque evaluate Yi guestAst.
Definition Yfop:=[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false].
Example setter_scan_names_checked:forallb(fun k=>call_global_check k(preserves_key k 8)(Yh guestFn_htab_set))Yfop=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yfoq {F}(s t:state 64 F)hp tab ar key rv:YaD s hp(auth_row tab ar) ->Yn s hp ->w2n hp<=w2n Yy ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")(n2w 1) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros(_&Width&_&Ct)H Cap M T K V Body a High.
change(Y0P s hp tab 20 24 ar)in Ct.
destruct Ct as(Min&Ak&An&Ao&End& [(Lay&Head&Empty)|(pos&next&Ready&Range&Count)]).
- apply(Ybcs s t tab(n2w 1)20 24(array_keys ar) (array_nodes ar) (array_order ar) (n2w 0) (Yc5 ar) (Word(n2w 1))rv M T V Empty Head ltac:(change(1<=2*array_half ar);lia)ltac:(change(0<2*array_half ar);lia)Lay Body);unfold Y4d;lia.
- pose proof Ready as(((Ranges&_) &_) &_);destruct Ranges as(Lo&Mid&Hi).
exact(YcPs s t tab hp _ _ _ pos 20 24 _ next(Word(n2w 1))key rv Ready(proj1 Range)(proj2 Range)ltac:(lia)ltac:(change(2<=2*array_half ar);lia)H ltac:(lia)Cap M T V K Width Body a High).
Qed.
Section Insert.
Context {F:Type}(head u t:state 64 F) (ls:fmap mlstring(panSem.v 64)) (written second:word 64).
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(packet stop msg fence first:word 64) (owns:word 64->N->Prop).
Local Definition scan(s:state 64 F):=registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbI s msg.
Local Definition entry:=set_locals ls(dec_clock u).
Definition YlO(s:state 64 F)(extra:word 64->N->Prop):=exists hp a b(X:word 64->N->Prop),Yn s hp/\aligned 3 hp/\w2n hp<=w2n Yy/\ Yd6 s hp(fun b len=>X b len \/extra b len)[auth_row written a;auth_row second b] /\ (forall base len,X base len ->88<=w2n base/\24<=len/\w2n base+len<=w2n hp) /\ X Ync(w2n written-w2n Ync) /\ Yj5 s bs tx msg owns X/\ YxB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ (forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq ix)) ->YaD s hp ix ->forall b k,YV ix b k ->X b k).
Definition Yfor(s:state 64 F)key:=YlO s(fun b len=>b=key/\ len=24).
Lemma Yfos(s:state 64 F)extra:YlO s extra ->YlO s(fun _ _=>False).
Proof.
intros(hp&a&b&X&H&A&Cap&Group&Rest);exists hp,a,b,X.
split;[exact H|split;[exact A|split;[exact Cap|split;[|exact Rest]]]].
split;[|exact(proj2 Group)];intros row I;destruct(proj1 Group row I)as(R&Sep);split;[exact R|].
intros p k c m[O|[]]S;exact(Sep p k c m(or_introl O)S).
Qed.
Lemma Yfot(s:state 64 F)top:sourceBase<=w2n written ->YiY s written second ->Yn s top ->let X:=Yfol written in YxB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Yj5 s bs tx msg owns X ->Y8s s top X ->YlO s(fun _ _=>False).
Proof.
intros Low Pair H X Dir Lookup Index.
destruct(Yfon s written second Pair)as(hp&a&b&Ptr&A&Cap&Group&Peers).
unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
exists top,a,b,X;split;[exact H|split;[exact A|split;[exact Cap|]]].
split.
- split;[|exact Peers];intros row I;destruct(Group row I)as(R&Apart);split;[exact R|].
intros q k p m[O|[]]S;exact(Apart q k p m O S).
- pose proof(Yvh s written second top Pair H)as Floor.
split;[intros q k(L&Size&End);split;[exact L|split;[exact Size|lia]]|].
assert(P:X Ync(w2n written-w2n Ync))by(unfold X,Yfol;change(w2n Ync)with 88;unfold sourceBase in Low;lia).
exact(conj P(conj Lookup(conj Dir Index))).
Qed.
Lemma YRq(s z:state 64 F)hp top extra:YlO s extra ->YbI s msg ->mapped s ->Yn s hp ->Yn z top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->YfgY s z ->memaddrs z=memaddrs s ->be z=be s -> (forall c,w2n c+8<=w2n hp ->memory z c=memory s c) ->YlO z extra.
Proof.
intros(h&a&b&X&H&A&Cap&Gr&Bound&Prefix&Cover&Dir&Index)Sep M Ptr Top Al Span Names Dom Byte Mem.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
assert(Keep:forall p k c,X p k ->YC p k c ->memory z c=memory s c)by(intros p k c O C;apply Mem;destruct(Bound p k O)as(_&_&End);unfold YC in C;lia).
destruct(Yfok s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns X M Dir Sep Ptr Top Al Span Cover Index Names Dom Byte Keep)as(Dz&_&Cz&Iz).
exists top,a,b,X;split;[exact Top|split;[exact Al|split;[exact(proj2 Span)|]]].
split.
- refine(Ycxm s z hp top _ _ Gr(proj1 Span)Dom Byte _);intros c Fit _;exact(Mem c Fit).
- split;[intros p k O;destruct(Bound p k O)as(L&Size&End);split;[exact L|split;[exact Size|lia]]|].
exact(conj Prefix(conj Cz(conj Dz Iz))).
Qed.
Definition Yfou(s:state 64 F)key:=forall hp row,Yn s hp ->YaD s hp row -> (Yq row=written \/Yq row=second) ->forall b len,YV row b len ->YU key 24 b len.
Lemma Yfov(s:state 64 F)key:YlO s(fun _ _=>False) ->Yfou s key ->Yfor s key.
Proof.
intros(hp&a&b&X&H&A&Cap&Group&Rest)Query.
exists hp,a,b,X;split;[exact H|split;[exact A|split;[exact Cap|split;[|exact Rest]]]].
split;[|exact(proj2 Group)];intros row I;destruct(proj1 Group row I)as(R&Sep);split;[exact R|].
intros p k c m[O|(-> & ->)]S;[exact(Sep p k c m(or_introl O)S)|].
apply(Query hp row H R);[destruct I as[<-|[<-|[]]];cbn;auto|exact S].
Qed.
End Insert.
End QTe.
Module QbKv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdu Qaj QQ QJ.
Open Scope N_scope.
Import QN QT QcF.
Local Opaque evaluate Yi guestAst.
Import QxB.
Import SourceSemantics Parameters.
Import QHr Qfr Qr7 Qg8 QlD Qae Qad.
Import QpN SiteTracker QTe.
Section loop.
Context {F:Type}(start head:state 64 F) (lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop) (written second:word 64)(watch:word 64->Prop).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition layout(s:state 64 F):=YlO written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s(fun _ _=>False).
Local Definition scan(u:state 64 F):=registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbI u msg.
Definition authorization_invariant u:=layout u/\scan u/\YiY u written second/\forall a,watch a ->memory u a=memory head a.
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a.
Lemma authorization_same_data s t:mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->authorization_invariant s ->authorization_invariant t.
Proof.
intros M E D B(Layout&Gr&Pair&Words);pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
pose proof Pair as(h0&a0&b0&Ptr&Al&Max&_).
assert(Top:Yn t h0)by(unfold Yn;rewrite Gl;exact Ptr).
split;[|split;[exact(Yzi s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns M Mem Gl D B owned Gr)|split]].
- refine(YRq written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s t h0 h0 _ Layout(proj2 Gr)M Ptr Top Al(conj(N.le_refl _)Max)_ D B _);[intros k _;rewrite Gl;reflexivity|intros c _;rewrite Mem;reflexivity].
- pose proof Pair as(hp&a&b&H&A&Cap&_);assert(T:Yn t hp)by(unfold Yn;rewrite Gl;exact H).
exact(Yvt s t written second hp hp Pair H T A ltac:(lia)D B(fun c _ _=>f_equal(fun m=>m c)Mem)ltac:(lia)).
- intros;rewrite Mem;auto.
Qed.
End loop.
End QbKv.
Module QbKw.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QHr QP1 Qau Qa8 Qat QlD QU Qad Qae QOE QZ QQ QJ QcN Q6N QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qae Qad QQ Qab QJ QcN Qau Qat Qi7 QZ QU.
Import alignment.
Import words.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT QZ QU Qhf QbY Qab Qau Qfw Qa8 QcN Qae Qat Qao Qcy QbJk QP1.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Theorem Yfow {F}(s t:state 64 F)child warm hp key written second a b ret:let pair:=[auth_row written a;auth_row second b]in mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yl s child 168=Word(Yq warm) ->Ya s(strlit "addr")key ->YaS s hp warm ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yau warm<=24 ->aligned 3 key ->w2n key+24<=w2n hp ->Yav(fun c k=>c=key/\k=24)warm ->Yd6 s hp(YtM Ync written)pair -> (forall row,List.In row pair ->Yav(YV row)warm) ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->exists stop moved,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Yq moved=Yq warm/\Yau moved=Yau warm/\table_stride moved=table_stride warm/\ YaS t stop moved/\Yd6 t stop(YtM Ync written)pair/\ (forall row,List.In row pair ->Yav(YV row)moved) /\ (forall X,Yav X warm ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yav X moved) /\ (forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->Yav(fun c k=>c=base/\k=bytes)warm ->YC base bytes cell ->memory t cell=memory s cell) /\ memaddrs t=memaddrs s/\be t=be s.
Proof.
intros pair M Ev Slot Key T H Al Lim W Ak Kh Ap G Apart Run.
destruct(YflB s t child warm hp key written second a b(Some(panSem.Return ret))M Ev Slot Key T H Al Lim W Ak Kh Ap G Apart Run Logic.I)as(stop1&m1&H1&A1&S1&Ad1&T1&G1&P1).
destruct(YecK s t child warm hp key ret M Ev Slot Key T H Al Lim W Ak Kh Ap Run)as(stop2&m2&H2&A2&S2&Ad2&By2&St2&T2&Tr2&Keep2&D2&B2).
assert(E:stop1=stop2)by(unfold Yn in H1,H2;rewrite H1 in H2;injection H2 as ->;reflexivity);subst stop2.
assert(Em:m1=m2)by exact(Ya9 t stop1 stop1 m1 m2(proj1 T1)(proj1 T2)(eq_trans Ad1(eq_sym Ad2))).
subst m2.
exists stop1,m1;split;[exact H1|split;[exact A1|split;[exact S1|split;[exact Ad1|split;[exact By2|split;[exact St2|split;[exact T1|split;[exact G1|split;[exact P1|split;[exact Tr2|split;[exact Keep2|split;[exact D2|exact B2]]]]]]]]]]]].
Qed.
End QbKw.
Module Q5B.
Import Qdi Qbl.
Import alignment.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import QaX Qae Qad.
Import SourceSemantics.
Import Qbl QaT Qaa.
Import lemmas.
Import Qhf QbY Qab Qau Qfw Qa0 Qa8 Qbh.
Import Qat QaK Qbs Qbi QbC QaC QZ Qaa.
Open Scope N_scope.
Lemma Yfox(m:word 64)o:w2n m+o<dimword 64 ->w2n(m+n2w o)%w=w2n m+o.
Proof. intro B;exact(Yo m o B). Qed.
  Lemma Yfoy {F}(s t:state 64 F)msg items:List.Forall2(YaV s msg)message_access_rows items ->memaddrs t=memaddrs s ->memory t(msg+n2w 152)%w=memory s(msg+n2w 152)%w ->memory t(msg+n2w 160)%w=memory s(msg+n2w 160)%w ->List.Forall2(YaV t msg)message_access_rows items.
Proof.
intros W D G1 G2.
inversion W as[|? a ? tl RA Rest];subst;inversion Rest as[|? b ? e RB End];subst;inversion End;subst.
destruct RA as((Da&Sa) &Wa&Ta),RB as((Db&Sb) &Wb&Tb).
change(Yl s msg 152=Word(Yq a))in Sa;change(Yl s msg 160=Word(Yq b))in Sb.
constructor;[|constructor;[|constructor]].
- split;[split;[rewrite D;exact Da|change(Yl t msg 152=Word(Yq a));unfold Yl in*;rewrite G1;exact Sa]|exact(conj Wa Ta)].
- split;[split;[rewrite D;exact Db|change(Yl t msg 160=Word(Yq b));unfold Yl in*;rewrite G2;exact Sb]|exact(conj Wb Tb)].
Qed.
  Lemma Yfoz {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory s a) ->Yam t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span BG TG Dom Byte Keep.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
assert(M48:w2n(msg+n2w 48)%w=w2n msg+48)by(rewrite Yfox by(pose proof(w2n_lt hp);lia);reflexivity).
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;[lia|intros Ex;subst x;lia]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;[lia|intros Ex;subst x;lia]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(Yfoy s t msg warm Warm Dom);unfold Yl;apply Keep; (rewrite Yfox by(pose proof(w2n_lt hp);lia);lia)||(intros Ex;apply(f_equal(@w2n 64))in Ex;rewrite !Yfox in Ex by(pose proof(w2n_lt hp);lia);lia).
*split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(Yly s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg[Low End].
destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Rep).
destruct(YcI s hp _ _ _ _ Rep Base Wide b len Seg)as(_&_&Limit);apply Keep;[lia|].
pose proof(proj2(proj1 Gr r I)(fence)(w2n first-w2n fence)b len(or_intror(conj eq_refl eq_refl))Seg)as Ap.
intros Ex;subst a;unfold YU in Ap;lia.
Qed.
Import Qhv Qfk Qj1 Qb0 Qbu Qao.
  Lemma Yfp0 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->YbV s msg 152 ->YbV s msg 160 ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory s a) ->YbV t msg 152/\YbV t msg 160.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&W&G&Unique&Bounds)Ptr L1 L2 Dom Byte Keep.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
assert(M48:w2n(msg+n2w 48)%w=w2n msg+48)by(apply Yo;pose proof(w2n_lt hp);lia).
inversion W as[|? a ? tl RA Rest];subst;inversion Rest as[|? b ? e RB End];subst;inversion End;subst.
destruct RA as((Da&Sa) &Wa&Ta),RB as((Db&Sb) &Wb&Tb).
change(Yl s msg 152=Word(Yq a))in Sa;change(Yl s msg 160=Word(Yq b))in Sb.
assert(Ia:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Ib:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Move:forall r,List.In r((old++fresh)++[a;b]) ->forall off,Yl s msg off=Word(Yq r) ->(off=152 \/off=160) ->YbV s msg off ->YbV t msg off).
{ intros r I off Sr Off Lr.
destruct(proj1 G r I)as(Ready&Ap).
pose proof(conj Ready(Yf6J s msg off hp r Lr Sr Ready))as T.
exists hp,r;split.
- unfold Yl in*;rewrite Keep;[exact Sr|rewrite Yo by(pose proof(w2n_lt hp);lia);destruct Off as[-> | ->];lia|].
intros Ex;apply(f_equal(@w2n 64))in Ex;rewrite Yo in Ex by(pose proof(w2n_lt hp);destruct Off as[-> | ->];lia);rewrite M48 in Ex;destruct Off as[-> | ->];lia.
- apply(YeU s t hp r T Dom Byte).
intros b0 len cell Seg(C1&C2);pose proof(Yjm s hp r b0 len T Seg)as Hb.
pose proof(Ap fence(w2n first-w2n fence)b0 len(or_intror(conj eq_refl eq_refl))Seg)as Sep.
apply Keep;[lia|intros Ex;subst cell;unfold YU in Sep;lia]. }
exact(conj(Move a Ia 152 Sa(or_introl eq_refl)L1)(Move b Ib 160 Sb(or_intror eq_refl)L2)).
Qed.
  Definition Yvb {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev:=Yam s bs pl rows n bo arr tx log builder msg fence first/\Ybh s ev msg/\ YbV s msg 152/\YbV s msg 160.
Lemma Yfp1 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev:YH ev ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,a<>(msg+n2w 48)%w ->w2n a<w2n ev+192 ->memory t a=memory s a) ->Yvb s bs pl rows n bo arr tx log builder msg fence first ev ->Yvb t bs pl rows n bo arr tx log builder msg fence first ev.
Proof.
intros Fr Gl Dom Byte Keep(G& (C1&C2) &L1&L2).
pose proof G as(hp&old&fresh&warm&H&Al&Lim&_&_&_&Msg&Top&_).
pose proof(proj1 Fr)as Low;change(w2n Yy<=w2n ev)in Low.
pose proof(proj1(proj2 Fr))as Upr;change(w2n ev+280<=2965299200)in Upr.
assert(M48:w2n(msg+n2w 48)%w=w2n msg+48)by(apply Yo;pose proof(w2n_lt hp);lia).
assert(Kh:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory s a)by(intros a A N;apply Keep;[exact N|change(w2n Yy)with 2952790016 in Lim,Low;lia]).
assert(Ht:Yn t hp)by(unfold Yn;rewrite Gl;exact H).
split;[apply(Yfoz s t bs pl rows n bo arr tx log builder msg fence first hp hp G H Ht Al(conj(N.le_refl _)Lim)); [rewrite Gl;reflexivity|rewrite Gl;reflexivity|exact Dom|exact Byte|exact Kh]|].
assert(Cell:forall off,(off=168 \/off=176) ->memory t(ev+n2w off)%w=memory s(ev+n2w off)%w).
{ intros off Off;apply Keep.
- intros Ex;apply(f_equal(@w2n 64))in Ex;rewrite M48,Yo in Ex by(destruct Off as[-> | ->];change(dimword 64)with 18446744073709551616;lia);change(w2n Yy)with 2952790016 in Lim,Low;lia.
- rewrite Yo by(destruct Off as[-> | ->];change(dimword 64)with 18446744073709551616;lia);destruct Off as[-> | ->];lia. }
assert(MsgCell:forall off,(off=152 \/off=160) ->memory t(msg+n2w off)%w=memory s(msg+n2w off)%w).
{ intros off Off;apply Kh.
- rewrite Yo by(pose proof(w2n_lt hp);destruct Off as[-> | ->];lia);destruct Off as[-> | ->];lia.
- intros Ex;apply(f_equal(@w2n 64))in Ex;rewrite M48,Yo in Ex by(pose proof(w2n_lt hp);destruct Off as[-> | ->];lia);destruct Off as[-> | ->];lia. }
split;[unfold Ybh,Y8 in*;split;[rewrite(Cell 168),(MsgCell 152)by auto;exact C1|rewrite(Cell 176),(MsgCell 160)by auto;exact C2]|].
exact(Yfp0 s t bs pl rows n bo arr tx log builder msg fence first hp G H L1 L2 Dom Byte Kh).
Qed.
End Q5B.
Module QbKx.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import lemmas.
Import option.
Import asm.
Import list.
Import alist.
Import ffi.
Import QbO Qcw Qkp QBs QZ QT Qag QU Qbe Qb12 Qb14 Qb1J Q8c Qan Qaa QcV Qc7 QaJ QdO Qcr QaL QaM QQ Qy5 QbB QJ Qce Qa5 QY QN Qae Qak Qiz Qvo Qb2A QHq Qad QlD Qb3J QcN Qfk QaA QaK Qau Qab Qgm Qa8 QjC Qdj Qat Qd4 QoL Qbi Qarx Qhv.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Definition linked_companion {F}(s:state 64 F)(lo tab:word 64)size lanes:=exists hp r,Yn s hp/\Yq r=tab/\Yau r=size/\table_lanes r=lanes/\ YaS s hp r/\Yav(YtM lo tab)r.
Section InsertLinked.
Context {F:Type}(u t:state 64 F)(x:varname)(key:exp 64)(lo tab kv:word 64)(size stride lanes:N).
Hypothesis Mu:mapped u.
Hypothesis Run:evaluate(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],u)=(None,t).
Hypothesis Lx:FLOOKUP(locals u)x=Some(ValWord tab).
Hypothesis Ek:eval u key=Some(ValWord kv).
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Str8:8<=stride.
Hypothesis Lo88:88<=w2n lo.
Hypothesis Gap:w2n lo+24<=w2n tab.
Hypothesis Fit:w2n kv+size<=dimword 64.
Hypothesis Cover:forall a,YcM kv size a ->YC lo(w2n tab-w2n lo)a.
Hypothesis State:YQb u lo tab size stride.
Hypothesis Comp:linked_companion u lo tab size lanes.
Theorem table_insert_linked:linked_companion t lo tab size lanes.
Proof.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&p&ls&rt&v&z&Args&L&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lx,Ek in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(e:=en)in Body end.
assert(Me:mapped e)by exact Mu.
assert(Ht:Ya e(strlit "t")tab)by(unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hk:Ya e(strlit "key")kv)by(unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hv:Ya e(strlit "value")(n2w 1))by(unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct Comp as(hp&r&H&At&Bt&Lt&Tr&Ap).
destruct State as(hp' &a&H' &Al&Lim&Contents&_).
assert(Eh:hp'=hp)by(unfold Yn in H,H';rewrite H in H';injection H' as ->;reflexivity);subst hp'.
assert(Owns:forall b len,YtM lo tab b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len(-> & ->).
pose proof(YhM u hp tab size stride a Contents Base Str8)as Segs.
pose proof(Segs tab 88 ltac:(left;split;reflexivity));lia. }
assert(Te:YaS e hp r)by(apply(YiL u e hp r);[reflexivity|exact Tr]).
assert(He:Yn e hp)by exact H.
assert(G:Ydd e hp(YtM lo tab)[r]).
{ split;[intros r0[<-|[]];exact(conj(proj1 Te)Ap)|intros r0 q[<-|[]][<-|[]]N;contradiction]. }
assert(Cv:forall cell,YcM kv(Yau r)cell ->exists b n,YnU(YtM lo tab)[]b n/\YC b n cell).
{ intros cell Q;rewrite Bt in Q;exists lo,(w2n tab-w2n lo);split;[left;split;reflexivity|exact(Cover cell Q)]. }
assert(Ft:w2n kv+Yau r<=dimword 64)by(rewrite Bt;exact Fit).
assert(Tt:Ya e(strlit "t")(Yq r))by(rewrite At;exact Ht).
destruct(YemP e z hp(YtM lo tab)r[]kv(n2w 1)v Te G(fun q I=>match I with end)Owns Cv Ft He Al Lim Me Tt Hk Hv Body)as(stop&new&Hz&Alz&Span&_&Tz&Gz&_).
exists stop,(YdP r new);split;[exact Hz|split;[exact At|split;[exact Bt|split;[exact Lt|split]]]].
- apply(YiL z _ stop _);[reflexivity|exact Tz].
- exact(proj2(proj1 Gz _(or_introl eq_refl))).
Qed.
End InsertLinked.
Lemma companion_frame {F}(s t:state 64 F)lo tab size lanes:Yj t=Yj s ->linked_companion s lo tab size lanes ->linked_companion t lo tab size lanes.
Proof.
intros E(hp&r&H&A&B&L&T&Ap);exists hp,r.
assert(G:globals t=globals s)by exact(f_equal(@globals 64 F)E).
split;[unfold Yn;rewrite G;exact H|split;[exact A|split;[exact B|split;[exact L|split;[exact(YiL s t hp r E T)|exact Ap]]]]].
Qed.
  Section PrecompilesL.
Context {F:Type}(lo tab base:word 64).
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Lo88:88<=w2n lo.
Hypothesis Gap:w2n lo+24<=w2n tab.
Hypothesis Cover:forall j a,j<18 ->YcM(base+n2w(j*20))%w 20 a ->YC lo(w2n tab-w2n lo)a.
Hypothesis Room:w2n base+360<=w2n tab.
End PrecompilesL.
Section WarmLoopL.
Context {F:Type}(x i:varname)(key g:exp 64)(lo tab:word 64)(size stride lanes bound:N)(s0:state 64 F).
Hypothesis Xi:x<>i.
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Width:Ylj size.
Hypothesis Str:stride=8*lanes.
Hypothesis Str8:8<=stride.
Hypothesis Lo88:88<=w2n lo.
Hypothesis Gap:w2n lo+24<=w2n tab.
Hypothesis Bytes:ordinary_with_bytes(warm_body x i key)=true.
Hypothesis Bound:bound<dimword 64.
  Definition warm_frameL(s:state 64 F):= (forall y,y<>i ->FLOOKUP(locals s)y=FLOOKUP(locals s0)y) /\ (forall a,YC lo(w2n tab-w2n lo)a ->memory s a=memory s0 a) /\memaddrs s=memaddrs s0/\ FLOOKUP(globals s)YEC=FLOOKUP(globals s0)YEC.
Hypothesis Guard:forall(s:state 64 F)j w,warm_frameL s ->Ya s i(n2w j) ->j<=bound ->eval s g=Some(ValWord w) ->w<>n2w 0 ->j<bound.
Hypothesis Key:forall(s:state 64 F)j,warm_frameL s ->Ya s i(n2w j) ->j<bound ->exists kv,eval s key=Some(ValWord kv) /\w2n kv+size<=dimword 64/\ forall a,YcM kv size a ->YC lo(w2n tab-w2n lo)a.
Lemma warm_body_stepL(s t:state 64 F)j:mapped s ->Ya s x tab ->j<bound ->warm_frameL s ->YQb s lo tab size stride ->linked_companion s lo tab size lanes ->Ya s i(n2w j) ->evaluate(warm_body x i key,s)=(None,t) ->Ya t i(n2w(j+1)) /\warm_frameL t/\YQb t lo tab size stride/\linked_companion t lo tab size lanes/\Yeie lo tab s t.
Proof.
intros M Ax J Fr Ts Lc I Run;rewrite evaluate_eqn in Run;cbn[warm_body evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],s))as[[r|]u]eqn:Insert in Run;[discriminate|].
destruct(Key s j Fr I J)as(kv&Ek&Fit&Cov).
destruct(Yeid s u x key lo tab kv size stride lanes M Insert Ax Ek Base Width Str Str8 Lo88 Gap Fit Cov Ts)as(Tu&Keep&Grow&Loc&Dom&Byte&Code&Keys).
pose proof(table_insert_linked s u x key lo tab kv size stride lanes M Insert Ax Ek Base Str8 Lo88 Gap Fit Cov Ts Lc)as Lu.
assert(Iu:Ya u i(n2w j))by(unfold Ya;rewrite Loc;exact I).
pose proof(Yap _ _ protected_precompiles(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],s)(proj1 M)eq_refl _ _ Insert)as Pk.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(Ybg u i _(n2w 1)Iu)in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
rewrite word_add_n2w;split;[apply YaT|split;[split;[|split;[|split]]|split;[exact Tu|split;[(apply(companion_frame u);[reflexivity|exact Lu])|]]]].
- intros y Ny;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|rewrite Loc;exact(proj1 Fr y Ny)].
- intros a C;cbn[set_var set_locals memory];rewrite(Keep a C);exact(proj1(proj2 Fr)a C).
- cbn[set_var set_locals memaddrs];rewrite Dom;exact(proj1(proj2(proj2 Fr))).
- cbn[set_var set_locals globals];rewrite Pk;exact(proj2(proj2(proj2 Fr))).
- split;[exact Keep|split;[exact Grow|split;[exact Dom|split;[exact Byte|split;[exact Code|exact Keys]]]]].
Qed.
Theorem warm_loop_stateL(s t:state 64 F)j:mapped s ->Ya s x tab ->j<=bound ->warm_frameL s ->YQb s lo tab size stride ->linked_companion s lo tab size lanes ->Ya s i(n2w j) ->evaluate(While g(warm_body x i key),s)=(None,t) ->Ya t x tab/\warm_frameL t/\YQb t lo tab size stride/\linked_companion t lo tab size lanes/\Yeie lo tab s t.
Proof.
remember(bound-j)as left;revert j s Heqleft;induction left as[left IH]using(well_founded_induction N.lt_wf_0).
intros j s ->M Ax Range Fr Ts Lc I Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s g)as[[[w]| | ]|]eqn:Gd in Run;try discriminate.
destruct(negb _)eqn:On in Run.
2:{ injection Run as<-;split;[exact Ax|split;[exact Fr|split;[exact Ts|split;[exact Lc|]]]].
split;[intros;reflexivity|split;[pose proof Ts as(hp&_&H&_);exists hp,hp;split;[exact H|split;[exact H|lia]]|split;[reflexivity|split;[reflexivity|split;[reflexivity|intros;reflexivity]]]]]. }
assert(J:j<bound).
{ apply(Guard s j w Fr I Range Gd);intros ->;rewrite(proj2(bool_decide_spec _)eq_refl)in On;discriminate On. }
destruct(clock s=?0)eqn:Tick in Run;[discriminate|].
destruct(evaluate(warm_body x i key,dec_clock s))as[[r|]u]eqn:Step in Run.
{ pose proof(YfF _ Bytes(dec_clock s)u _ Step)as Ex;destruct r;try discriminate;contradiction. }
destruct(warm_body_stepL(dec_clock s)u j M Ax J Fr Ts(companion_frame s(dec_clock s)_ _ _ _ eq_refl Lc)I Step)as(Iu&Fu&Tu&Lu&Eff).
assert(Au:Ya u x tab)by(unfold Ya;rewrite(proj1 Fu x Xi);rewrite<-(proj1 Fr x Xi);exact Ax).
destruct(IH(bound-(j+1))ltac:(lia)(j+1)u eq_refl(YI _ _ _ _ Step M)Au ltac:(lia)Fu Tu Lu Iu Run)as(At&Ft&Tt&Lt&Eff2).
split;[exact At|split;[exact Ft|split;[exact Tt|split;[exact Lt|exact(Yeif lo tab s u t Eff Eff2)]]]].
Qed.
End WarmLoopL.
  Lemma companion_of_empty {F}(s:state 64 F)lo tab size lanes:sourceBase<=w2n tab ->Ylj size ->8<=8*lanes ->YQb s lo tab size(8*lanes) ->Yep s tab ->linked_companion s lo tab size lanes.
Proof.
intros Base Wid Str8(hp&a&H&Al&Lim&Contents&Out)Root.
exists hp,(Build_table_instance tab size lanes a);split;[exact H|split;[reflexivity|split;[reflexivity|split;[reflexivity|split]]]].
- split;[split;[exact Base|split;[exact Wid|split;[exact Str8|exact(YKU s hp tab size(8*lanes)a Contents)]]]|left;exact Root].
- intros b n c k(-> & ->)Seg.
unfold YV,YIm,Ytg in Seg;cbn[Yq table_stride table_arrays_at table_lanes]in Seg.
destruct Out as(O1&O2&O3&O4).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];assumption.
Qed.
  Local Abbreviation lo:=(n2w 88:word 64).
Theorem level2_walkL {F}(m:state 64 F)h0 bo arr pl rows n bs cells s1 tab stop site(root:prog 64)(st0:state 64 F){result:Prop}:mapped m ->Yn m h0 ->w2n h0<=w2n Yy ->Ylv bo arr pl rows n bs cells m ->(exists c,cells c) -> (forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n YG<=w2n a) ->FLOOKUP(locals s1)(strlit "aa")=Some(ValWord tab) ->YyG s1 tab stop 20 24 ->w2n h0<=w2n tab ->aligned 3 tab=true ->mapped s1 ->be s1=be m ->frozen bo arr pl rows n bs cells m h0 s1 -> (exists kv,FLOOKUP(locals s1)(strlit "sender")=Some(ValWord kv) /\w2n lo<=w2n kv/\w2n kv+20<=w2n tab) -> (exists base,FLOOKUP(globals s1)YEC=Some(ValWord base) /\w2n lo<=w2n base/\w2n base+360<=w2n tab) -> (exists nalv,FLOOKUP(locals s1)(strlit "nal")=Some(ValWord nalv) /\w2n nalv+1<9223372036854775808/\ forall(s:state 64 F)j,(forall y,y<>strlit "i" ->FLOOKUP(locals s)y=FLOOKUP(locals s1)y) -> (forall a,YC lo(w2n tab-w2n lo)a ->memory s a=memory s1 a) ->memaddrs s=memaddrs s1 ->Ya s(strlit "i")(n2w j) ->j<w2n nalv+1 ->exists kv,eval s address_key=Some(ValWord kv) /\w2n lo<=w2n kv/\w2n kv+20<=w2n tab) -> (forall s3,YQb s3 lo tab 20 24 ->linked_companion s3 lo tab 20 3 ->mapped s3 ->be s3=be m ->frozen bo arr pl rows n bs cells m h0 s3 -> (forall y,y<>strlit "i" ->FLOOKUP(locals s3)y=FLOOKUP(locals s1)y) -> (forall a,YC lo(w2n tab-w2n lo)a ->memory s3 a=memory s1 a) ->memaddrs s3=memaddrs s1 ->reached root st0 Yeil s3 ->caller_path YnP YcQ site Yeil s3 ->result) ->reached root st0 YMn s1 ->caller_path YnP YcQ site YMn s1 ->result.
Proof.
intros Mm H0 Lh Im Cells Sp La Created Tlo At M1 B1 P1(kv&Ls&Kl&Kh)(base&Bp&Bl&Bh)(nalv&Ln&Nb&KA)L3 Q R.
pose proof(Yein m h0 bo arr pl rows n bs cells H0 Lh Im Cells Sp)as G80.
assert(Lo88:88<=w2n lo)by(vm_compute;discriminate).
assert(Wlo:w2n lo=88)by reflexivity.
assert(Gap:w2n lo+24<=w2n tab)by(rewrite Wlo;change(w2n YG)with 2701132496 in G80;lia).
assert(Sp88:forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n lo<=w2n a)by(intros c a Hc Rd;rewrite Wlo;pose proof(Sp c a Hc Rd);change(w2n YG)with 2701132496 in*;lia).
assert(Base:sourceBase<=w2n tab)by(change(w2n YG)with 2701132496 in G80;unfold sourceBase;lia).
assert(Xi:strlit "aa"<>strlit "i")by discriminate.
pose proof(w2n_lt tab)as Tt.
rewrite aa_cont_shape in R,Q.
  destruct(YwC _ _ _ _ _ _ _ _ Q R eq_refl)as(x0&E0&R0&Q0);apply skip_run in E0;subst x0.
  destruct(YwC _ _ _ _ _ _ _ _ Q0 R0 eq_refl)as(x1&E1&R1&Q1).
destruct(Yeid s1 x1(strlit "aa")(Var Local(strlit "sender"))lo tab kv 20 24 3 M1 E1 La ltac:(cbn[eval];exact Ls)Base ltac:(left;left;reflexivity)eq_refl ltac:(lia)Lo88 Gap ltac:(lia)(Y0f lo tab kv 20 Yeiq At Kl Kh) (created_state s1 lo tab stop 20 24 Created Gap))as(T1&Keep1&Grow1&Loc1&Dom1&Byte1&Code1&Keys1).
assert(Cm0:linked_companion s1 lo tab 20 3).
{ apply(companion_of_empty s1 lo tab 20 3 Base ltac:(left;left;reflexivity)ltac:(lia)(created_state s1 lo tab stop 20 24 Created Gap)).
destruct Created as(_&_&_&ks&ns&od&hf&_&_&Rt&_);exact Rt. }
pose proof(table_insert_linked s1 x1(strlit "aa")(Var Local(strlit "sender"))lo tab kv 20 24 3 M1 E1 La ltac:(cbn[eval];exact Ls)Base ltac:(lia)Lo88 Gap ltac:(lia)(Y0f lo tab kv 20 Yeiq At Kl Kh)(created_state s1 lo tab stop 20 24 Created Gap)Cm0)as Cm1.
pose proof(YI _ _ _ _ E1 M1)as Mx1.
assert(Eff1:Yeie lo tab s1 x1)by exact(conj Keep1(conj Grow1(conj Dom1(conj Byte1(conj Code1 Keys1))))).
pose proof(Yeip m h0 bo arr pl rows n bs cells lo tab s1 x1 H0 Im Sp88 Tlo P1 M1 B1 Eff1 Mx1 ltac:(destruct T1 as(hq&_&Hq&_&Lq&_);exists hq;split;[exact Hq|exact Lq]))as Px1.
assert(Bx1:be x1=be m)by(rewrite Byte1;exact B1).
pose proof(Yap _ _ protected_precompiles(Yeii,s1)(proj1 M1)eq_refl _ _ E1)as Pk1.
  destruct(YwC _ _ _ _ _ _ _ _ Q1 R1 eq_refl)as(x2&E2&R2&Q2);apply skip_run in E2;subst x2.
  destruct(YwC _ _ _ _ _ _ _ _ Q2 R2 eq_refl)as(x3&E3&R3&Q3).
destruct(YcZ _ _ _ _ E3)as(v3&Ev3& ->);cbn[eval]in Ev3;injection Ev3 as<-.
set(x3:=set_var(strlit "i")(ValWord(n2w 0))x1)in*.
assert(L3a:FLOOKUP(locals x3)(strlit "aa")=Some(ValWord tab))by(unfold x3;rewrite Yhf by discriminate;rewrite Loc1;exact La).
  destruct(YwC _ _ _ _ _ _ _ _ Q3 R3 eq_refl)as(x4&E4&R4&Q4).
rewrite warm_loop_body in E4.
assert(Ptr3:FLOOKUP(globals x3)YEC=Some(ValWord base))by(unfold x3;cbn[set_var set_locals globals];rewrite Pk1;exact Bp).
assert(Mx3:mapped x3)by exact Mx1.
assert(Px3:frozen bo arr pl rows n bs cells m h0 x3)by(apply(frozen_same bo arr pl rows n bs cells m h0 x1 x3);[reflexivity|exact Px1]).
assert(I3:Ya x3(strlit "i")(n2w 0))by(apply YaT).
assert(Cm3:linked_companion x3 lo tab 20 3)by(apply(companion_frame x1);[reflexivity|exact Cm1]).
destruct(warm_loop_stateL(strlit "aa")(strlit "i")YbdM YbdP lo tab 20 24 3 18 x3 Xi Base ltac:(left;left;reflexivity)eq_refl ltac:(lia)Lo88 Gap(proj1 warm_bodies_bytes)ltac:(change(dimword 64)with 18446744073709551616;lia))with(s:=x3)(t:=x4)(j:=0)as(L4a&Fr4&T4&Cm4&Eff4).
- intros s j w _ I J Gd Nz;cbn[YbdP eval]in Gd;unfold YvL in Gd;unfold Ya in I;rewrite I in Gd;cbn[asm.word_cmp ValWord]in Gd;rewrite Yeim in Gd by lia;destruct(N.ltb_spec j 18);[lia|injection Gd as<-;contradiction].
- intros s j(_&_&_&Ps)I J;exists(base+n2w(j*20))%w.
assert(W:w2n(base+n2w(j*20))%w=w2n base+j*20)by(rewrite Yo by lia;reflexivity).
split;[cbn[YbdM eval extra.OPT_MMAP];unfold YvL;rewrite Ps,Ptr3;unfold Ya in I;rewrite I;change(Some(ValWord(base+(n2w j*n2w 20+n2w 0))%w)=Some(ValWord(base+n2w(j*20))%w));rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity|].
split;[lia|apply Y0f;[exact Yeiq|exact At|lia|lia]].
- exact Mx3.
- exact L3a.
- lia.
- split;[intros;reflexivity|split;[intros;reflexivity|split;reflexivity]].
- exact T1.
- exact Cm3.
- exact I3.
- exact E4.
- pose proof(YI _ _ _ _ E4 Mx3)as Mx4.
pose proof(Yeip m h0 bo arr pl rows n bs cells lo tab x3 x4 H0 Im Sp88 Tlo Px3 Mx3 Bx1 Eff4 Mx4 ltac:(destruct T4 as(hq&_&Hq&_&Lq&_);exists hq;split;[exact Hq|exact Lq]))as Px4.
destruct Eff4 as(Keep4&Grow4&Dom4&Byte4&Code4&Keys4).
destruct Fr4 as(Loc4&Mem4&Adr4&_).
  destruct(YwC _ _ _ _ _ _ _ _ Q4 R4 eq_refl)as(x5&E5&R5&Q5).
destruct(YcZ _ _ _ _ E5)as(v5&Ev5& ->);cbn[eval]in Ev5;injection Ev5 as<-.
set(x5:=set_var(strlit "i")(ValWord(n2w 0))x4)in*.
assert(Mx5:mapped x5)by exact Mx4.
assert(Px5:frozen bo arr pl rows n bs cells m h0 x5)by(apply(frozen_same bo arr pl rows n bs cells m h0 x4 x5);[reflexivity|exact Px4]).
assert(Bx5:be x5=be m)by(unfold x5;cbn[set_var set_locals be];rewrite Byte4;exact Bx1).
  assert(Lc5:forall y,y<>strlit "i" ->FLOOKUP(locals x5)y=FLOOKUP(locals s1)y).
{ intros y Ny;unfold x5;rewrite Yhf by(intros E;exact(Ny(eq_sym E)));rewrite(Loc4 y Ny);unfold x3;rewrite Yhf by(intros E;exact(Ny(eq_sym E)));rewrite Loc1;reflexivity. }
assert(Mc5:forall a,YC lo(w2n tab-w2n lo)a ->memory x5 a=memory s1 a).
{ intros a C;unfold x5;cbn[set_var set_locals memory];rewrite(Mem4 a C);unfold x3;cbn[set_var set_locals memory];exact(Keep1 a C). }
assert(Ad5:memaddrs x5=memaddrs s1)by(unfold x5;cbn[set_var set_locals memaddrs];rewrite Adr4;unfold x3;cbn[set_var set_locals memaddrs];exact Dom1).
assert(Lna:FLOOKUP(locals x5)(strlit "nal")=Some(ValWord nalv))by(rewrite Lc5 by discriminate;exact Ln).
assert(L5a:FLOOKUP(locals x5)(strlit "aa")=Some(ValWord tab))by(rewrite Lc5 by discriminate;exact La).
  destruct(YwC _ _ _ _ _ _ _ _ Q5 R5 eq_refl)as(x6&E6&R6&Q6).
unfold Yeik in E6.
assert(Cm5:linked_companion x5 lo tab 20 3)by(apply(companion_frame x4);[reflexivity|exact Cm4]).
destruct(warm_loop_stateL(strlit "aa")(strlit "i")address_key Yeij lo tab 20 24 3(w2n nalv+1)x5 Xi Base ltac:(left;left;reflexivity)eq_refl ltac:(lia)Lo88 Gap(proj2 warm_bodies_bytes)ltac:(change(dimword 64)with 18446744073709551616;lia))with(s:=x5)(t:=x6)(j:=0)as(L6a&Fr6&T6&Cm6&Eff6).
+intros s j w(Fl&_&_&_)I J Gd Nz.
assert(Ns:Ya s(strlit "nal")nalv)by(unfold Ya;rewrite Fl by discriminate;exact Lna).
assert(Ge:eval s Yeij=Some(ValWord(if word_lt(n2w j)(nalv+n2w 1)%w then n2w 1 else n2w 0))).
{ apply Yeio;[cbn[eval];exact I|exact(Ybg s(strlit "nal")nalv(n2w 1)Ns)]. }
rewrite Gd in Ge;injection Ge as Ge.
rewrite<-(n2w_w2n nalv)in Ge;rewrite word_add_n2w,Yeim in Ge by lia.
destruct(N.ltb_spec j(w2n nalv+1));[exact H|contradiction].
+intros s j(Fl&Fm&Fa&_)I J.
destruct(KA s j ltac:(intros y Ny;rewrite(Fl y Ny);exact(Lc5 y Ny))ltac:(intros a C;rewrite(Fm a C);exact(Mc5 a C))ltac:(rewrite Fa;exact Ad5)I J)as(kv' &Ek&K1&K2).
exists kv';split;[exact Ek|split;[lia|apply Y0f;[exact Yeiq|exact At|lia|lia]]].
+exact Mx5.
+exact L5a.
+lia.
+split;[intros;reflexivity|split;[intros;reflexivity|split;reflexivity]].
+exact T4.
+exact Cm5.
+apply YaT.
+exact E6.
+pose proof(YI _ _ _ _ E6 Mx5)as Mx6.
pose proof(Yeip m h0 bo arr pl rows n bs cells lo tab x5 x6 H0 Im Sp88 Tlo Px5 Mx5 Bx5 Eff6 Mx6 ltac:(destruct T6 as(hq&_&Hq&_&Lq&_);exists hq;split;[exact Hq|exact Lq]))as Px6.
destruct Eff6 as(Keep6&Grow6&Dom6&Byte6&Code6&Keys6).
destruct Fr6 as(Loc6&Mem6&Adr6&_).
destruct(YwC _ _ _ _ _ _ _ _ Q6 R6 eq_refl)as(x7&E7&R7&Q7);apply skip_run in E7;subst x7.
apply(L3 x6 T6 Cm6 Mx6 ltac:(rewrite Byte6;exact Bx5)Px6);[| |exact(eq_trans Adr6 Ad5)|exact Q7|exact R7].
*intros y Ny;rewrite(Loc6 y Ny);exact(Lc5 y Ny).
*intros a C;rewrite(Mem6 a C);exact(Mc5 a C).
Qed.
  Lemma truncate_row_mono {F}(s:state 64 F)hp hq r:YaS s hp r ->w2n hp<=w2n hq ->YaS s hq r.
Proof.
intros((Base&Width&Wide&Rep) &Shape)Le;split;[|exact Shape].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(Yma s s hp hq _ _ _(table_lanes r)_ Rep Le Width eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
Qed.
Lemma companion_grow {F}(s t:state 64 F)lo tab size lanes(hs B ht:word 64):linked_companion s lo tab size lanes ->Yn s hs ->w2n hs<=w2n B ->Yn t ht ->w2n hs<=w2n ht ->memaddrs t=memaddrs s ->be t=be s ->(forall c:word 64,88<=w2n c ->w2n c+8<=w2n B ->memory t c=memory s c) ->linked_companion t lo tab size lanes.
Proof.
intros(hp&r&H&A&Bt&L&T&Ap)Hs HB Ht Le Dom Byte Keep.
assert(E:hp=hs)by(unfold Yn in H,Hs;rewrite H in Hs;injection Hs as ->;reflexivity);subst hp.
exists ht,r;split;[exact Ht|split;[exact A|split;[exact Bt|split;[exact L|split;[|exact Ap]]]]].
apply(truncate_row_mono t hs ht r);[|exact Le].
apply(YeU s t hs r T Dom Byte).
intros b len cell Seg(C1&C2).
destruct T as((Base&_&Wide&Rep) &_).
destruct(YcI s hs _ _ _ _ Rep Base Wide b len Seg)as(B88&_&Hi).
apply Keep;lia.
Qed.
  Theorem level3_table_keysL {F}(m:state 64 F)h0 bo arr pl rows n bs cells s3 tab site(root:prog 64)(st0:state 64 F){result:Prop}:mapped m ->Yn m h0 ->w2n h0<=w2n Yy ->Ylv bo arr pl rows n bs cells m ->(exists c,cells c) -> (forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n YG<=w2n a) ->w2n h0<=w2n tab ->YQb s3 lo tab 20 24 ->linked_companion s3 lo tab 20 3 ->mapped s3 ->be s3=be m ->frozen bo arr pl rows n bs cells m h0 s3 -> (exists akv nk,FLOOKUP(locals s3)(strlit "al_keys")=Some(ValWord akv) /\FLOOKUP(locals s3)(strlit "nkeys")=Some(ValWord nk) /\ w2n nk<9223372036854775808/\88<=w2n akv/\w2n akv+52*w2n nk<=w2n tab) -> (forall s5 tab_ak,linked_companion s5 lo tab 20 3 ->linked_companion s5(n2w 88)tab_ak 52 7 ->YQb s5(n2w 88)tab_ak 52 56 ->YBQ s5 lo tab 20 24 tab_ak ->w2n tab+88<=w2n tab_ak ->aligned 3 tab_ak=true -> (exists hp,Yn s5 hp/\aligned 3 hp=true/\w2n tab_ak+88<=w2n hp<=w2n Yy) ->mapped s5 ->be s5=be m ->frozen bo arr pl rows n bs cells m h0 s5 ->FLOOKUP(locals s5)(strlit "ak")=Some(ValWord tab_ak) -> (forall y,y<>strlit "i" ->y<>strlit "ak" ->FLOOKUP(locals s5)y=FLOOKUP(locals s3)y) -> (forall c,88<=w2n c ->w2n c+8<=w2n tab_ak ->memory s5 c=memory s3 c) ->memaddrs s5=memaddrs s3 ->reached root st0 YOs s5 ->caller_path YnP YcQ site YOs s5 ->result) ->reached root st0 Yeil s3 ->caller_path YnP YcQ site Yeil s3 ->result.
Proof.
intros Mm H0 Lh Im Cells Sp Tlo T3 CmA3 M3 B3 P3(akv&nk&Lak&Lnk&Nb&A88&Aend)L4 Q R.
pose proof(Yein m h0 bo arr pl rows n bs cells H0 Lh Im Cells Sp)as G80.
assert(Base:sourceBase<=w2n tab)by(change(w2n YG)with 2701132496 in G80;unfold sourceBase;lia).
pose proof T3 as(hk&a3&Hk&Alk&Limk&Ct3&_).
pose proof(YhM s3 hk tab 20 24 a3 Ct3 Base ltac:(lia)tab 88 ltac:(left;split;reflexivity))as(_&_&Tk).
assert(Basek:sourceBase<=w2n hk)by lia.
pose proof(Yeiu s3 lo tab 20 24 hk T3 Base ltac:(lia)Hk)as Ti3.
pose proof(YEY bo arr pl rows n bs cells m h0 s3 M3 B3 P3)as Cs.
rewrite ak_node_shape in R,Q.
inversion R as[Mk|? ? ? ? ? ? Mk|? ? ? ? Mk|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path];subst;try(vm_compute in Mk;discriminate Mk).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Args&Look&_);cbn[YHS extra.OPT_MMAP eval]in Args;injection Args as<-.
pose proof Look as Look';unfold lookup_code in Look';rewrite(proj1 M3),Fn in Look';destruct(_&&_)%bool in Look';[injection Look' as Body Loc Shape;subst|discriminate Look'].
lazymatch type of Ev with evaluate(_,?ent)=_=>destruct(Y4J ent mid hk 52 56 8 _ M3 Hk Basek Limk Alk ltac:(vm_compute;reflexivity)ltac:(unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ltac:(unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Ev)as(-> &stop&Created)end.
assert(Af:Yede(strlit "htab_new")=true)by(vm_compute;reflexivity).
destruct(Yee0 s3 mid _ _ _ _ _ _ hk Af M3 Enter Ev Hk Limk)as(Grow&Low&Keys).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byte&_).
pose proof(YI _ _ _ _ Ev(M3:mapped(set_locals _(dec_clock s3))))as Mmid.
assert(Pmid:frozen bo arr pl rows n bs cells m h0 mid).
{ apply YJf;apply(Yedy bo arr pl rows n bs cells m h0 Im H0 s3 mid hk Cs Hk);[exact Mmid|rewrite Byte;exact B3|exact Grow|exact Low|exact Keys]. }
pose proof Created as(Hs&Als& (Rg1&Rg2) &_).
assert(Timid:YBQ mid lo tab 20 24 hk).
{ apply(Yeiv s3 mid lo tab 20 24 3 hk Ti3 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl Dom Byte).
- intros hs Hs';unfold Yn in Hs',Hk;rewrite Hk in Hs';injection Hs' as<-;exists stop;split;[exact Hs|split;[exact Als|lia]].
- intros c _ C;exact(Low c C). }
assert(Qc:reached root st0 Yeis(set_var(strlit "ak")(ValWord hk)(set_locals(locals s3)mid)))by(eapply reached_child;[exact Q|eapply continuation_run;eassumption]).
set(s4:=set_var(strlit "ak")(ValWord hk)(set_locals(locals s3)mid))in*.
rewrite ak_cont_shape in Path,Qc.
  destruct(YwC _ _ _ _ _ _ _ _ Qc Path eq_refl)as(x5&E5&R5&Q5).
destruct(YcZ _ _ _ _ E5)as(v5&Ev5& ->);cbn[eval]in Ev5;injection Ev5 as<-.
set(x5:=set_var(strlit "i")(ValWord(n2w 0))s4)in*.
assert(Mx5:mapped x5)by exact Mmid.
assert(Bx5:be x5=be m)by(unfold x5,s4;cbn[set_var set_locals be];rewrite Byte;exact B3).
assert(Px5:frozen bo arr pl rows n bs cells m h0 x5)by(apply(frozen_same bo arr pl rows n bs cells m h0 mid x5);[reflexivity|exact Pmid]).
assert(Lk5:FLOOKUP(locals x5)(strlit "ak")=Some(ValWord hk)).
{ unfold x5;rewrite Yhf by discriminate;unfold s4;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]. }
assert(Lc5:forall y,y<>strlit "i" ->y<>strlit "ak" ->FLOOKUP(locals x5)y=FLOOKUP(locals s3)y).
{ intros y Ni Na;unfold x5;rewrite Yhf by(intros E;exact(Ni(eq_sym E)));unfold s4;rewrite Yhf by(intros E;exact(Na(eq_sym E)));reflexivity. }
assert(Ti5:YBQ x5 lo tab 20 24 hk)by exact Timid.
assert(Ck5:YyG x5 hk stop 52 56)by exact Created.
assert(Lakx:FLOOKUP(locals x5)(strlit "al_keys")=Some(ValWord akv))by(rewrite Lc5 by discriminate;exact Lak).
assert(Lnkx:FLOOKUP(locals x5)(strlit "nkeys")=Some(ValWord nk))by(rewrite Lc5 by discriminate;exact Lnk).
assert(W88:w2n(n2w 88:word 64)=88)by reflexivity.
  destruct(YwC _ _ _ _ _ _ _ _ Q5 R5 eq_refl)as(x6&E6&R6&Q6).
unfold key_loop in E6.
destruct(warm_loop_stateL(strlit "ak")(strlit "i")key_entry Yeit(n2w 88)hk 52 56 7(w2n nk)x5 ltac:(discriminate)Basek ltac:(left;right;left;reflexivity)eq_refl ltac:(lia)ltac:(rewrite W88;lia)ltac:(rewrite W88;lia)key_body_bytes ltac:(change(dimword 64)with 18446744073709551616;lia))with(s:=x5)(t:=x6)(j:=0)as(Lk6&Fr6&T6&CmK6&Eff6).
- intros s j w(Fl&_&_&_)I J Gd Nz.
assert(Ns:eval s(Var Local(strlit "nkeys"))=Some(ValWord nk))by(cbn[eval];rewrite Fl by discriminate;exact Lnkx).
pose proof(Yeio s(Var Local(strlit "i"))(Var Local(strlit "nkeys"))(n2w j)nk I Ns)as Ge.
change(eval s Yeit=Some(ValWord(if word_lt(n2w j)nk then n2w 1 else n2w 0)))in Ge.
rewrite Gd in Ge;injection Ge as Ge.
rewrite<-(n2w_w2n nk)in Ge;rewrite Yeim in Ge by lia.
destruct(N.ltb_spec j(w2n nk));[exact H|contradiction].
- intros s j(Fl&_&_&_)I J;exists(akv+n2w(j*52))%w.
assert(As:FLOOKUP(locals s)(strlit "al_keys")=Some(ValWord akv))by(rewrite Fl by discriminate;exact Lakx).
assert(W:w2n(akv+n2w(j*52))%w=w2n akv+j*52)by(rewrite Yo by(pose proof(w2n_lt tab);lia);reflexivity).
split;[cbn[key_entry eval extra.OPT_MMAP];rewrite As;unfold Ya in I;rewrite I;change(Some(ValWord(akv+(n2w j*n2w 52+n2w 0))%w)=Some(ValWord(akv+n2w(j*52))%w));rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity|].
split;[pose proof(w2n_lt tab);lia|apply Y0f;[exact Yeiq|exact Alk|rewrite W88;lia|lia]].
- exact Mx5.
- exact Lk5.
- lia.
- split;[intros;reflexivity|split;[intros;reflexivity|split;reflexivity]].
- exact(created_state x5(n2w 88)hk stop 52 56 Ck5 ltac:(rewrite W88;lia)).
- apply(companion_of_empty x5(n2w 88)hk 52 7 Basek ltac:(left;right;left;reflexivity)ltac:(lia)(created_state x5(n2w 88)hk stop 52 56 Ck5 ltac:(rewrite W88;lia))).
destruct Ck5 as(_&_&_&ks&ns&od&hf&_&_&Rt&_);exact Rt.
- apply YaT.
- exact E6.
- pose proof(YI _ _ _ _ E6 Mx5)as Mx6.
pose proof T6 as(h6&a6&H6&Al6&Lim6&Ct6&_).
pose proof(YhM x6 h6 hk 52 56 a6 Ct6 Basek ltac:(lia)hk 88 ltac:(left;split;reflexivity))as(_&_&Hk6).
assert(Sp88:forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n(n2w 88:word 64)<=w2n a)by(intros c a Hc Rd;rewrite W88;pose proof(Sp c a Hc Rd);change(w2n YG)with 2701132496 in*;lia).
pose proof(Yeip m h0 bo arr pl rows n bs cells(n2w 88)hk x5 x6 H0 Im Sp88 ltac:(lia)Px5 Mx5 Bx5 Eff6 Mx6 ltac:(exists h6;split;[exact H6|exact Lim6]))as Px6.
destruct Eff6 as(Keep6& (g5&g6&G5&G6&Gle) &Dom6&Byte6&Code6&Keys6).
destruct Fr6 as(Loc6&Mem6&Adr6&_).
assert(Ti6:YBQ x6 lo tab 20 24 hk).
{ apply(Yeiv x5 x6 lo tab 20 24 3 hk Ti5 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl Dom6 Byte6).
- intros hs Hs';unfold Yn in Hs',G5,G6,H6;rewrite G5 in Hs';injection Hs' as<-;rewrite G6 in H6;injection H6 as<-.
exists g6;split;[exact G6|split;[exact Al6|lia]].
- intros c C1 C2;apply Keep6;unfold YC;rewrite W88;lia. }
destruct(YwC _ _ _ _ _ _ _ _ Q6 R6 eq_refl)as(x7&E7&R7&Q7);apply skip_run in E7;subst x7.
assert(MemA:forall c,88<=w2n c ->w2n c+8<=w2n hk ->memory x6 c=memory s3 c).
{ intros c C1 C2;rewrite(Mem6 c ltac:(unfold YC;rewrite W88;lia));unfold x5,s4;cbn[set_var set_locals memory];exact(Low c C2). }
assert(CmA6:linked_companion x6 lo tab 20 3).
{ apply(companion_grow s3 x6 lo tab 20 3 hk hk h6 CmA3 Hk(N.le_refl _)H6 ltac:(lia)); [rewrite Adr6;unfold x5,s4;cbn[set_var set_locals memaddrs];exact Dom|rewrite Byte6;unfold x5,s4;cbn[set_var set_locals be];exact Byte|exact MemA]. }
apply(L4 x6 hk CmA6 CmK6 T6 Ti6 ltac:(lia)Alk ltac:(exists h6;split;[exact H6|split;[exact Al6|lia]])Mx6 ltac:(rewrite Byte6;exact Bx5)Px6 Lk6); [| |rewrite Adr6;unfold x5,s4;cbn[set_var set_locals memaddrs];exact Dom|exact Q7|exact R7].
+intros y Ni Na;rewrite(Loc6 y Ni);exact(Lc5 y Ni Na).
+intros c C1 C2;rewrite(Mem6 c ltac:(unfold YC;rewrite W88;lia));unfold x5,s4;cbn[set_var set_locals memory];exact(Low c C2).
Qed.
  Lemma companion_keep_above {F}(s t:state 64 F)tab size lanes(hs ht:word 64):linked_companion s(n2w 88)tab size lanes ->Yn s hs ->Yn t ht ->w2n hs<=w2n ht ->memaddrs t=memaddrs s ->be t=be s -> (forall c:word 64,w2n tab<=w2n c ->w2n c+8<=w2n hs ->memory t c=memory s c) ->linked_companion t(n2w 88)tab size lanes.
Proof.
intros(hp&r&H&A&Bt&L&T&Ap)Hs Ht Le Dom Byte Keep.
assert(E:hp=hs)by(unfold Yn in H,Hs;rewrite H in Hs;injection Hs as ->;reflexivity);subst hp.
exists ht,r;split;[exact Ht|split;[exact A|split;[exact Bt|split;[exact L|split;[|exact Ap]]]]].
apply(truncate_row_mono t hs ht r);[|exact Le].
apply(YeU s t hs r T Dom Byte).
intros b len cell Seg(C1&C2).
pose proof T as((Base&_&Wide&Rep) &_).
destruct(YcI s hs _ _ _ _ Rep Base Wide b len Seg)as(B88&L24&Hi).
pose proof(Ap(n2w 88)(w2n tab-w2n(n2w 88:word 64))b len(conj eq_refl eq_refl)Seg)as Sa.
unfold YU in Sa;change(w2n(n2w 88:word 64))with 88 in Sa.
pose proof Base as Bs;rewrite A in Bs;change(2701131776<=w2n tab)in Bs.
apply Keep;lia.
Qed.
  Lemma insert_call_linked {F}(u t:state 64 F)x key tab kv hp r(owns:word 64->N->Prop):mapped u ->evaluate(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],u)=(None,t) ->FLOOKUP(locals u)x=Some(ValWord tab) ->eval u key=Some(ValWord kv) ->Yn u hp ->aligned 3 hp=true ->w2n hp<=w2n Yy ->YaS u hp r ->Yq r=tab ->Yav owns r -> (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) -> (forall cell,YcM kv(Yau r)cell ->exists b n,owns b n/\YC b n cell) ->w2n kv+Yau r<=dimword 64 ->exists stop new,Yn t stop/\w2n hp<=w2n stop/\YaS t stop(YdP r new) /\Yav owns(YdP r new) /\ forall b n a,owns b n ->YC b n a ->memory t a=memory u a.
Proof.
intros Mu Run Lx Ek H Al Lim Tr At Ap Owns Cover Fit.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&p&ls&rt&v&z&Args&L&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lx,Ek in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(e:=en)in Body end.
assert(Me:mapped e)by exact Mu.
assert(Ht:Ya e(strlit "t")(Yq r))by(rewrite At;unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hk:Ya e(strlit "key")kv)by(unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hv:Ya e(strlit "value")(n2w 1))by(unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Te:YaS e hp r)by(apply(YiL u e hp r);[reflexivity|exact Tr]).
assert(He:Yn e hp)by exact H.
assert(G:Ydd e hp owns[r]).
{ split;[intros r0[<-|[]];exact(conj(proj1 Te)Ap)|intros r0 q[<-|[]][<-|[]]N;contradiction]. }
assert(Cv:forall cell,YcM kv(Yau r)cell ->exists b n,YnU owns[]b n/\YC b n cell).
{ intros cell Q;destruct(Cover cell Q)as(b&n&O&C);exists b,n;split;[left;exact O|exact C]. }
destruct(YemP e z hp owns r[]kv(n2w 1)v Te G(fun q I=>match I with end)Owns Cv Fit He Al Lim Me Ht Hk Hv Body)as(stop&new&Hz&Alz&Span&_&Tz&Gz&Keep).
exists stop,new;split;[exact Hz|split;[exact(proj1 Span)|split;[apply(YiL z _ stop _);[reflexivity|exact Tz]|split]]].
- exact(proj2(proj1 Gz _(or_introl eq_refl))).
- intros b n a O C;exact(Keep b n a(or_introl O)C).
Qed.
  Theorem level4_reached_tablesL {F}(m:state 64 F)h0 bo arr pl rows n bs cells s5 tab tab_ak site mv:Yn m h0 ->w2n h0<=w2n Yy ->Ylv bo arr pl rows n bs cells m ->(exists c,cells c) -> (forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n YG<=w2n a) ->w2n h0<=w2n tab ->aligned 3 tab=true ->aligned 3 tab_ak=true ->YBQ s5(n2w 88)tab 20 24 tab_ak ->w2n tab+88<=w2n tab_ak ->linked_companion s5(n2w 88)tab 20 3 ->linked_companion s5(n2w 88)tab_ak 52 7 -> (exists hp,Yn s5 hp/\aligned 3 hp=true/\w2n tab_ak+88<=w2n hp<=w2n Yy) ->mapped s5 ->be s5=be m ->frozen bo arr pl rows n bs cells m h0 s5 ->FLOOKUP(locals s5)(strlit "aa")=Some(ValWord tab) ->FLOOKUP(locals s5)(strlit "ak")=Some(ValWord tab_ak) ->FLOOKUP(locals s5)(strlit "m")=Some(ValWord mv) ->w2n h0<=w2n mv ->w2n mv+176<=w2n tab -> (exists r,(forall u:state 64 F,FLOOKUP(locals u)(strlit "tx")=FLOOKUP(locals s5)(strlit "tx") ->memaddrs u=memaddrs s5 ->memory u=memory s5 ->eval u(YMk 152)=Some(ValWord r)) /\(r<>n2w 0 ->88<=w2n r/\w2n r+20<=w2n tab)) -> (forall u,reached YOs s5 YQs u ->memory u=memory s5 ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals s5)(strlit "sender") ->YejH m h0 bo arr pl rows n bs cells u(clock site)) -> (exists st pad,Yb6 s5 st pad YG) ->caller_path YnP YcQ site YOs s5 ->(YQb s5(n2w 88)tab_ak 52 56 -> (YbV site mv 152/\YbV site mv 160) /\Ya site(strlit "m")mv/\(YN8 site mv h0 tab/\(eval s5(YMk 152)=Some(ValWord(n2w 0)) ->YejM site mv h0)) /\(forall field,(field<=24 \/field=40 \/field=48) ->Yl site mv field=Yl s5 mv field) /\(forall recipient,eval s5(YMk 152)=Some(ValWord recipient) ->recipient<>n2w 0 ->Yl site mv 32=panSem.Word recipient)) /\frozen bo arr pl rows n bs cells m h0 site/\ forall x,w2n YG<=w2n x ->w2n x+8<=w2n h0 -> (forall u,reached YOs s5 YQs u ->memory u=memory s5 ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals s5)(strlit "sender") ->YejI u(clock site)x) ->memory site x=memory s5 x.
Proof.
intros H0 Lh Im Cells Sp Tlo At Atk Ti5 Gk CmA5 CmK5(hp5&Hp5&Al5&Lo5&Hi5)M5 B5 P5 La5 Lk5 Lm5 Hm Mt(r&Er&Rr)GA(st&pad&Lay5)R.
pose proof(Yein m h0 bo arr pl rows n bs cells H0 Lh Im Cells Sp)as G80.
assert(Fh:w2n YG<=w2n h0)by lia.
assert(Base:sourceBase<=w2n tab)by(change(w2n YG)with 2701132496 in G80;unfold sourceBase;lia).
assert(W88:w2n(n2w 88:word 64)=88)by reflexivity.
pose proof(w2n_lt tab)as Tt.
rewrite empty_node_shape in R.
inversion R as[Mk|? ? ? ? ? ? Mk|? ? ? ? Mk|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path];subst;try(vm_compute in Mk;discriminate Mk).
destruct(Yeiz s5 mid _ _ _ _ _(proj1 M5)Enter Ev)as(p&nb&Hp&Av& -> &Mm6&Dm6&Bm6&Cm6&Gm6&Hn6&Room6&Lim6).
cbn[extra.OPT_MMAP eval]in Av;injection Av as Enb;subst nb.
unfold Yn in Hp,Hp5;rewrite Hp5 in Hp;injection Hp as<-.
set(s6:=set_var(strlit "empty")(ValWord hp5)(set_locals(locals s5)mid))in*.
set(H6:=Yab hp5(n2w 8))in*.
assert(M6:mapped s6)by(split;[exact(eq_trans Cm6(proj1 M5))|exact(eq_trans Dm6(proj2 M5))]).
assert(B6:be s6=be m)by(unfold s6;cbn[set_var set_locals be];rewrite Bm6;exact B5).
assert(Hs6:Yn s6 H6)by exact Hn6.
assert(Room:w2n hp5+8<=w2n H6)by(pose proof(Room6 Hi5);change(w2n(n2w 8:word 64))with 8 in*;lia).
assert(Mem6:memory s6=memory s5)by exact Mm6.
assert(D6:memaddrs s6=memaddrs s5)by exact Dm6.
assert(Lc6:forall y,y<>strlit "empty" ->FLOOKUP(locals s6)y=FLOOKUP(locals s5)y)by(intros y Ny;unfold s6;rewrite Yhf by(intros E;exact(Ny(eq_sym E)));reflexivity).
assert(P6:frozen bo arr pl rows n bs cells m h0 s6).
{ pose proof(YEY bo arr pl rows n bs cells m h0 s5 M5 B5 P5)as C5.
apply YJf;apply(Yedy bo arr pl rows n bs cells m h0 Im H0 s5 s6 hp5 C5 Hp5 M6 B6).
- exists H6;split;[exact Hs6|pose proof C5 as(_&_& (q&Q&Ql&_) &_);unfold Yn in Q;rewrite Hp5 in Q;injection Q as<-;split;[lia|exact Lim6]].
- intros a _;rewrite Mem6;reflexivity.
- intros k In;exact(Gm6 k(Yej6 k In)). }
assert(Ti6:YBQ s6(n2w 88)tab 20 24 tab_ak).
{ apply(YejD s5 s6 tab 20 24 3 tab_ak Ti5 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl D6 ltac:(rewrite B6;exact(eq_sym B5))).
- intros hs Hs';unfold Yn in Hs';rewrite Hp5 in Hs';injection Hs' as<-;exists H6;split;[exact Hs6|split;[exact(Ymf _ _)|lia]].
- intros c _ _;rewrite Mem6;reflexivity. }
assert(La6:FLOOKUP(locals s6)(strlit "aa")=Some(ValWord tab))by(rewrite Lc6 by discriminate;exact La5).
assert(Lk6:FLOOKUP(locals s6)(strlit "ak")=Some(ValWord tab_ak))by(rewrite Lc6 by discriminate;exact Lk5).
assert(Lm6:FLOOKUP(locals s6)(strlit "m")=Some(ValWord mv))by(rewrite Lc6 by discriminate;exact Lm5).
assert(Le6:FLOOKUP(locals s6)(strlit "empty")=Some(ValWord hp5))by(unfold s6;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
assert(Er6:eval s6(YMk 152)=Some(ValWord r))by(apply Er;[rewrite Lc6 by discriminate;reflexivity|exact D6|exact Mem6]).
assert(Lay6:Yb6 s6 st pad YG).
{ destruct Lay5 as(Ks&Kp&Rest);split;[|split;[|exact Rest]].
- change(FLOOKUP(globals mid)(strlit "keccak_st")=Some(ValWord st));rewrite(Gm6(strlit "keccak_st")ltac:(discriminate));exact Ks.
- change(FLOOKUP(globals mid)(strlit "keccak_pad")=Some(ValWord pad));rewrite(Gm6(strlit "keccak_pad")ltac:(discriminate));exact Kp. }
rewrite empty_cont_shape in Path.
  destruct(path_seq _ _ _ _ _ _ Path eq_refl)as(s7&E7&R7).
rewrite if_piece_shape in E7;rewrite evaluate_eqn in E7;cbn[evaluate_body]in E7.
assert(Gd:eval s6 recipient_guard=Some(ValWord(if bool_decide(r=n2w 0)then n2w 1 else n2w 0)))by exact(YejK s6(YMk 152)(panLang.Const(n2w 0))r(n2w 0)Er6 eq_refl).
rewrite Gd in E7.
assert(Post:(r=n2w 0 ->Yl s7 mv 104=panSem.Word(n2w 0)) /\(forall field,(field<=24 \/field=40 \/field=48) ->Yl s7 mv field=Yl s6 mv field) /\(forall x,w2n YG<=w2n x ->w2n x+8<=w2n h0 -> (forall u,reached YOs s5 YQs u ->memory u=memory s5 ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals s5)(strlit "sender") ->YejI u(clock site)x) ->memory s7 x=memory s6 x) /\frozen bo arr pl rows n bs cells m h0 s7/\mapped s7/\be s7=be m/\ FLOOKUP(locals s7)(strlit "aa")=Some(ValWord tab) /\FLOOKUP(locals s7)(strlit "ak")=Some(ValWord tab_ak) /\ FLOOKUP(locals s7)(strlit "m")=Some(ValWord mv) /\memaddrs s7=memaddrs s6/\ (forall c:word 64,w2n tab<=w2n c ->w2n c+8<=w2n H6 ->memory s7 c=memory s6 c) /\ exists H7 kv,Yn s7 H7/\aligned 3 H7=true/\w2n H6<=w2n H7<=w2n Yy/\ memory s7(mv+n2w 32)%w=panSem.Word kv/\pred_set.IN(mv+n2w 32)%w(memaddrs s6) /\ (r=n2w 0 ->aligned 3 kv=true/\w2n H6<=w2n kv/\w2n kv+24<=w2n H7) /\(r<>n2w 0 ->kv=r) /\((88<=w2n kv/\w2n kv+20<=w2n tab) \/(w2n tab_ak<=w2n kv/\w2n kv+20<=w2n H7))).
{ destruct(bool_decide(r=n2w 0))eqn:Rz;cbn[negb]in E7.
- apply bool_decide_spec in Rz;subst r.
change(evaluate(YQs,s6)=(None,s7))in E7.
assert(A6:reached YOs s5 Yej0 s6).
{ rewrite empty_node_shape;unfold s6;eapply reached_child;[apply reached_root|eapply continuation_run;eassumption]. }
assert(Qif:reached YOs s5 Yej1 s6)by(eapply reached_child;[exact A6|rewrite empty_cont_shape;apply seq_left_run]).
assert(Qc:reached YOs s5 YQs s6).
{ eapply reached_child;[exact Qif|rewrite if_piece_shape;exact(branch_run _ _ _ _ _ Gd)]. }
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ R7))as T7.
destruct(YejJ m s6 s7 h0 bo arr pl rows n bs cells mv tab hp5 H6 st pad(clock site)H0 Im Sp(GA s6 Qc Mem6(Lc6(strlit "sender")ltac:(discriminate)))T7 M6 B6 P6 Lm6 Le6 Hm Mt Fh Hs6 ltac:(exact(Ymf _ _))Lim6 Lay6 E7)as(Code7&Field7&W7&P7&M7&B7&Lc7&D7&K7& (H7&ctv&Hh7&Ah7&Act&Lc&Rc&Li7&Mw) &Dw).
split;[intros;exact Code7|].
split;[intros field Small;apply Field7;lia|].
split;[intros x A Z GAword;exact(W7 x A Z(GAword s6 Qc Mem6(Lc6(strlit "sender")ltac:(discriminate))))|].
split;[exact P7|split;[exact M7|split;[exact B7|split;[rewrite Lc7 by discriminate;exact La6|split;[rewrite Lc7 by discriminate;exact Lk6|]]]]].
split;[rewrite Lc7 by discriminate;exact Lm6|split;[exact D7|split;[intros c C1 C2;apply K7;lia|]]].
exists H7,ctv;split;[exact Hh7|split;[exact Ah7|split;[lia|split;[exact Mw|split;[exact Dw|split;[intros _;split;[exact Act|lia]|split;[congruence|right;lia]]]]]]].
- assert(Rnz:r<>n2w 0)by(intros E;subst r;rewrite(proj2(bool_decide_spec _)eq_refl)in Rz;discriminate Rz).
change(evaluate(Yej2,s6)=(None,s7))in E7.
destruct(YejE m s6 s7 h0 bo arr pl rows n bs cells mv tab r hp5 H0 Im M6 B6 P6 Lm6 Le6 Hm Mt Er6 E7)as(Field7&W7&P7&M7&B7&L7&G7&D7&K7&Mw&Dw).
split;[contradiction|].
split;[exact Field7|].
split;[intros x A Z _;apply W7;lia|].
split;[exact P7|split;[exact M7|split;[exact B7|split;[rewrite L7;exact La6|split;[rewrite L7;exact Lk6|]]]]].
split;[rewrite L7;exact Lm6|split;[exact D7|split;[intros c C1 _;exact(K7 c C1)|]]].
exists H6,r;split;[unfold Yn;rewrite G7;exact Hs6|split;[exact(Ymf _ _)|split;[lia|split;[exact Mw|split;[exact Dw|split;[contradiction|split;[auto|left;exact(Rr Rnz)]]]]]]]. }
destruct Post as(Code7&Field7&W7&P7&M7&B7&La7&Lk7&Lm7&D7&K7&H7&kv&Hh7&Ah7& (Lo7&Hi7) &Mw7&Dw&IfCreate&IfCall&Cov).
assert(Ti7:YBQ s7(n2w 88)tab 20 24 tab_ak).
{ apply(YejD s6 s7 tab 20 24 3 tab_ak Ti6 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl D7 ltac:(rewrite B7;exact(eq_sym B6))).
- intros hs Hs';unfold Yn in Hs',Hs6;rewrite Hs6 in Hs';injection Hs' as<-;exists H7;split;[exact Hh7|split;[exact Ah7|lia]].
- intros c Lo Hi;apply K7;lia. }
  destruct(path_seq _ _ _ _ _ _ R7 eq_refl)as(x7&E8&R8);apply skip_run in E8;subst x7.
destruct(path_seq _ _ _ _ _ _ R8 eq_refl)as(s8&E9&R9).
destruct(Yej7 s7 s8 136(panLang.Const(n2w 1))mv E9 Lm7 ltac:(intros v E;cbn[eval]in E;injection E as<-;eauto))as(w136&_&K8&_&_&L8&G8&D8&B8&C8).
assert(Ne136:forall c:word 64,(w2n c<w2n mv \/w2n mv+144<=w2n c \/(w2n mv<=w2n c/\w2n c+8<=w2n mv+136)) ->c<>(mv+n2w 136)%w)by(intros c Oc E;subst c;rewrite Yyr in Oc by lia;lia).
assert(M8:mapped s8)by(split;[rewrite C8;exact(proj1 M7)|rewrite D8;exact(proj2 M7)]).
assert(B8':be s8=be m)by(rewrite B8;exact B7).
assert(P8:frozen bo arr pl rows n bs cells m h0 s8).
{ pose proof(YEY bo arr pl rows n bs cells m h0 s7 M7 B7 P7)as C7.
apply YJf;apply(Yedz bo arr pl rows n bs cells m h0 Im H0 s7 s8 C7 M8 B8' G8);intros a A;apply K8,Ne136;left;lia. }
assert(Ti8:YBQ s8(n2w 88)tab 20 24 tab_ak).
{ apply(YejD s7 s8 tab 20 24 3 tab_ak Ti7 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl D8 ltac:(rewrite B8;reflexivity)).
- intros hs Hs';exists hs;split;[unfold Yn in*;rewrite G8;exact Hs'|unfold Yn in Hs',Hh7;rewrite Hh7 in Hs';injection Hs' as<-;split;[exact Ah7|lia]].
- intros c C1 _;apply K8,Ne136;right;left;lia. }
assert(Mw8:memory s8(mv+n2w 32)%w=panSem.Word kv)by(rewrite K8;[exact Mw7|apply Ne136;right;right;rewrite Yyr by lia;lia]).
assert(Hh8:Yn s8 H7)by(unfold Yn;rewrite G8;exact Hh7).
assert(CmA8:linked_companion s8(n2w 88)tab 20 3).
{ apply(companion_keep_above s5 s8 tab 20 3 hp5 H7 CmA5 Hp5 Hh8 ltac:(lia));[rewrite D8,D7;exact D6|exact(eq_trans B8'(eq_sym B5))|].
intros c C1 C2;rewrite(K8 c(Ne136 c ltac:(right;left;lia))),(K7 c ltac:(lia)ltac:(lia)),Mem6;reflexivity. }
assert(CmK8:linked_companion s8(n2w 88)tab_ak 52 7).
{ apply(companion_keep_above s5 s8 tab_ak 52 7 hp5 H7 CmK5 Hp5 Hh8 ltac:(lia));[rewrite D8,D7;exact D6|exact(eq_trans B8'(eq_sym B5))|].
intros c C1 C2;rewrite(K8 c(Ne136 c ltac:(right;left;lia))),(K7 c ltac:(lia)ltac:(lia)),Mem6;reflexivity. }
  destruct(path_seq _ _ _ _ _ _ R9 eq_refl)as(s9&E10&R10).
pose proof Ti8 as(hq&a&Hq&Alq&Limq&Ctq&Outq&Endq).
unfold Yn in Hq,Hh8;rewrite Hh8 in Hq;injection Hq as<-.
pose proof(YhM s8 H7 tab 20 24 a Ctq Base ltac:(lia))as Segs.
assert(Tq:w2n tab+88<=w2n H7)by(pose proof(Segs tab 88 ltac:(left;split;reflexivity));lia).
set(owns:=fun(b:word 64)(len:N)=>(b=n2w 88/\len=w2n tab-88) \/(b=tab_ak/\len=w2n H7-w2n tab_ak)).
assert(Ek:eval s8(panLang.Load One(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w 32)]))=Some(ValWord kv)).
{ apply(Yej5 s8 _(mv+n2w 32)%w kv);[exact(Ybg s8(strlit "m")mv(n2w 32)ltac:(unfold Ya;rewrite L8;exact Lm7))|rewrite D8,D7;exact Dw|exact Mw8]. }
assert(State:exists hp a,Yn s8 hp/\aligned 3 hp=true/\w2n hp<=w2n Yy/\Y0P s8 hp tab 20 24 a/\ forall b len,owns b len ->YoM b len tab(array_keys a)(array_nodes a)(array_order a)(Yc5 a)24/\ 88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ exists H7,a;split;[exact Hh8|split;[exact Ah7|split;[exact Hi7|split;[exact Ctq|]]]].
intros b len[(-> & ->)|(-> & ->)].
- split;[rewrite W88 in Outq;exact Outq|rewrite W88;lia].
- split;[|lia].
unfold YoM,YU.
pose proof(Endq tab 88 ltac:(left;split;reflexivity))as E1;pose proof(Endq _ _ ltac:(right;left;split;reflexivity))as E2;pose proof(Endq _ _ ltac:(right;right;left;split;reflexivity))as E3;pose proof(Endq _ _ ltac:(right;right;right;split;reflexivity))as E4.
lia. }
assert(Cover:forall c,YcM kv 20 c ->exists b len,owns b len/\YC b len c).
{ intros c Q;destruct Cov as[(C1&C2)|(C1&C2)].
- exists(n2w 88),(w2n tab-88);split;[left;split;reflexivity|].
pose proof(Y0f(n2w 88)tab kv 20 Yeiq At ltac:(rewrite W88;lia)C2 c Q)as Qc;rewrite W88 in Qc;exact Qc.
- exists tab_ak,(w2n H7-w2n tab_ak);split;[right;split;reflexivity|].
exact(Y0f tab_ak H7 kv 20 Atk Ah7 C1 C2 c Q). }
assert(Fitk:w2n kv+20<=dimword 64).
{ pose proof Tt as Tt';change(dimword 64)with 18446744073709551616 in*;change(w2n Yy)with 2952790016 in Hi7;destruct Cov as[(_&C2)|(_&C2)];lia. }
destruct(Yeix s8 s9(strlit "aa")(panLang.Load One(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w 32)]))tab kv 20 24 3 owns M8 E10 ltac:(rewrite L8;exact La7)Ek Base ltac:(left;left;reflexivity)eq_refl Fitk State Cover)as((stop&anew&Stop&Contents&Apart) &Kept9& (hu9&ht9&Hu9&Ht9&At9&Lo9&Hi9) &L9&D9&B9&C9&Keys9).
unfold Yn in Hu9,Hh8;rewrite Hh8 in Hu9;injection Hu9 as<-.
destruct CmA8 as(ha&ra&Ha&Ara&Bra&Lra&Tra&Apa).
assert(Eh:ha=H7)by(unfold Yn in Ha;rewrite Hh8 in Ha;injection Ha as ->;reflexivity);subst ha.
pose proof Tra as((_&_&_&RepA) &_);rewrite Ara in RepA.
pose proof(Ye4N s8 H7 H7 tab _ _ _ _ _ _ RepA(YKU s8 H7 tab 20 24 a Ctq))as Ea.
assert(ApO:Yav owns ra).
{ intros b len c k[(-> & ->)|(-> & ->)]Seg.
- pose proof(Apa(n2w 88)(w2n tab-w2n(n2w 88:word 64))c k(conj eq_refl eq_refl)Seg)as Sa.
unfold YU in*;rewrite W88 in*;lia.
- unfold YV in Seg;rewrite Ara,Ea in Seg;unfold table_stride in Seg;rewrite Lra in Seg.
pose proof(Endq c k Seg);unfold YU;lia. }
destruct(insert_call_linked s8 s9(strlit "aa")(panLang.Load One(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w 32)]))tab kv H7 ra owns M8 E10 ltac:(rewrite L8;exact La7)Ek Hh8 Ah7 Hi7 Tra Ara ApO ltac:(intros b0 n0[(-> & ->)|(-> & ->)];rewrite ?W88;lia)ltac:(rewrite Bra;intros cell Q;destruct(Cover cell Q)as(b0&n0&O&C);exists b0,n0;exact(conj O C))ltac:(rewrite Bra;exact Fitk))as(stopA&newA&HA&LeA&TA&ApA&KeepA).
assert(CmA9:linked_companion s9(n2w 88)tab 20 3).
{ exists stopA,(YdP ra newA);split;[exact HA|split;[exact Ara|split;[exact Bra|split;[exact Lra|split;[exact TA|]]]]].
intros b0 n0 c k(-> & ->)Seg;rewrite W88.
exact(ApA(n2w 88)(w2n tab-88)c k(or_introl(conj eq_refl eq_refl))Seg). }
assert(CmK9:linked_companion s9(n2w 88)tab_ak 52 7).
{ apply(companion_keep_above s8 s9 tab_ak 52 7 H7 stopA CmK8 Hh8 HA LeA D9 B9).
intros c C1 C2;exact(Kept9 tab_ak(w2n H7-w2n tab_ak)c(or_intror(conj eq_refl eq_refl))ltac:(unfold YC;lia)). }
pose proof(YI _ _ _ _ E10 M8)as M9.
assert(B9':be s9=be m)by(rewrite B9;exact B8').
assert(P9:frozen bo arr pl rows n bs cells m h0 s9).
{ pose proof(YEY bo arr pl rows n bs cells m h0 s8 M8 B8' P8)as Cq.
pose proof Cq as(_&_& (q&Q&Ql&_) &_);unfold Yn in Q;rewrite Hh8 in Q;injection Q as<-.
apply YJf;apply(Yeeo m h0 bo arr pl rows n bs cells s8 s9 Cq M9 B9').
- exists ht9;split;[exact Ht9|lia].
- intros c(cc&Hc&Rd);apply(Kept9(n2w 88)(w2n tab-88)c(or_introl(conj eq_refl eq_refl))).
unfold YC;rewrite W88;pose proof(Sp cc c Hc Rd);pose proof(Yedx bo arr pl rows n bs cells m h0 Im H0 cc c Hc Rd).
change(w2n YG)with 2701132496 in*;lia.
- exact Keys9. }
assert(Lm9:FLOOKUP(locals s9)(strlit "m")=Some(ValWord mv))by(rewrite L9,L8;exact Lm7).
  destruct(path_seq _ _ _ _ _ _ R10 eq_refl)as(x9&E11&R11);apply skip_run in E11;subst x9.
destruct(path_seq _ _ _ _ _ _ R11 eq_refl)as(s10&E12&R12).
destruct(Yej7 s9 s10 152(Var Local(strlit "aa"))mv E12 Lm9 ltac:(intros v E;cbn[eval]in E;rewrite L9,L8,La7 in E;injection E as<-;eauto))as(w152&E152&K10&W152&A152&L10&G10&D10&B10&C10).
assert(M10:mapped s10)by(split;[rewrite C10;exact(proj1 M9)|rewrite D10;exact(proj2 M9)]).
assert(B10':be s10=be m)by(rewrite B10;exact B9').
assert(P10:frozen bo arr pl rows n bs cells m h0 s10).
{ pose proof(YEY bo arr pl rows n bs cells m h0 s9 M9 B9' P9)as Cq.
apply YJf;apply(Yedz bo arr pl rows n bs cells m h0 Im H0 s9 s10 Cq M10 B10' G10).
intros c A;apply K10;intros E;subst c;rewrite Yyr in A by lia;lia. }
destruct(path_seq _ _ _ _ _ _ R12 eq_refl)as(s11&E13&R13).
destruct(Yej7 s10 s11 160(Var Local(strlit "ak"))mv E13 ltac:(rewrite L10;exact Lm9)ltac:(intros v E;cbn[eval]in E;rewrite L10,L9,L8,Lk7 in E;injection E as<-;eauto))as(w160&E160&K11&W160&A160&L11&G11&D11&B11&C11).
assert(M11:mapped s11)by(split;[rewrite C11;exact(proj1 M10)|rewrite D11;exact(proj2 M10)]).
assert(B11':be s11=be m)by(rewrite B11;exact B10').
assert(P11:frozen bo arr pl rows n bs cells m h0 s11).
{ pose proof(YEY bo arr pl rows n bs cells m h0 s10 M10 B10' P10)as Cq.
apply YJf;apply(Yedz bo arr pl rows n bs cells m h0 Im H0 s10 s11 Cq M11 B11' G11).
intros c A;apply K11;intros E;subst c;rewrite Yyr in A by lia;lia. }
pose proof(YejL _ _ _ _ _ R13 invoke_tail_marked)as SiteEq;subst site.
assert(HA11:Yn s11 stopA)by(unfold Yn in*;rewrite G11,G10;exact HA).
assert(Far:forall c:word 64,w2n tab<=w2n c ->memory s11 c=memory s9 c).
{ intros c C;rewrite K11,K10;[reflexivity| |];intros E;subst c;rewrite Yyr in C by lia;lia. }
assert(CmA11:linked_companion s11(n2w 88)tab 20 3).
{ apply(companion_keep_above s9 s11 tab 20 3 stopA stopA CmA9 HA HA11(N.le_refl _));[rewrite D11,D10;reflexivity|rewrite B11,B10;reflexivity|].
intros c C1 _;exact(Far c C1). }
assert(CmK11:linked_companion s11(n2w 88)tab_ak 52 7).
{ apply(companion_keep_above s9 s11 tab_ak 52 7 stopA stopA CmK9 HA HA11(N.le_refl _));[rewrite D11,D10;reflexivity|rewrite B11,B10;reflexivity|].
intros c C1 _;apply Far;lia. }
assert(Links:YbV s11 mv 152/\YbV s11 mv 160).
{ split.
- destruct CmA11 as(h&r0&_&Ar0&_&_&Tr0&_);exists h,r0;split;[rewrite Ar0|exact Tr0].
unfold Yl;rewrite K11;[pose proof E152 as Q;cbn[eval]in Q;rewrite L9,L8,La7 in Q;injection Q as<-;exact W152|].
intros E;apply(f_equal w2n)in E;rewrite !Yyr in E by lia;lia.
- destruct CmK11 as(h&r0&_&Ar0&_&_&Tr0&_);exists h,r0;split;[rewrite Ar0|exact Tr0].
unfold Yl;pose proof E160 as Q;cbn[eval]in Q;rewrite L10,L9,L8,Lk7 in Q;injection Q as<-;exact W160. }
split.
{ intros Tk5;split;[exact Links|];split;[unfold Ya;rewrite L11,L10;exact Lm9|].
split.
2:{ split.
2:{ intros recipient Eval Nz;pose proof(Er s5 eq_refl eq_refl eq_refl)as Read.
rewrite Read in Eval;injection Eval as<-;rewrite<-(IfCall Nz).
unfold Yl;rewrite K11,K10 by(intros E;apply(f_equal(@w2n 64))in E;rewrite !Yyr in E by lia;lia).
rewrite(Kept9(n2w 88)(w2n tab-88)(mv+n2w 32)%w(or_introl(conj eq_refl eq_refl)))by(unfold YC;rewrite W88,Yyr by lia;change(w2n YG)with 2701132496 in Fh;lia).
exact Mw8. }
intros field Small;unfold Yl in*;assert(Off:w2n(mv+n2w field)%w=w2n mv+field)by(apply Yyr;lia).
rewrite K11,K10 by(intros E;apply(f_equal(@w2n 64))in E;rewrite !Yyr in E by lia;lia).
rewrite(Kept9(n2w 88)(w2n tab-88)(mv+n2w field)%w(or_introl(conj eq_refl eq_refl)))by(unfold YC;rewrite W88;change(w2n YG)with 2701132496 in Fh;lia).
rewrite K8 by(apply Ne136;right;right;lia);rewrite(Field7 field Small),Mem6;reflexivity. }
pose proof(eq_trans(eq_sym Stop)Ht9)as Eq;injection Eq as<-.
assert(H11:Yn s11 stop)by(unfold Yn;rewrite G11,G10;exact Stop).
assert(Bak:sourceBase<=w2n tab_ak)by lia.
pose proof(Yeiu s5(n2w 88)tab_ak 52 56 hp5 Tk5 Bak ltac:(lia)Hp5)as Tk.
assert(Tk11:YBQ s11(n2w 88)tab_ak 52 56 hp5).
{ apply(YejD s5 s11 tab_ak 52 56 7 hp5 Tk Bak ltac:(lia)ltac:(left;right;left;reflexivity)eq_refl).
- rewrite D11,D10,D9,D8,D7;exact D6.
- rewrite B11';exact(eq_sym B5).
- intros h H;pose proof(eq_trans(eq_sym H)Hp5)as E;injection E as<-;exists stop;split;[exact H11|split;[exact At9|lia]].
- intros x X Y;rewrite K11,K10 by(intros E;subst x;rewrite Yyr in X by lia;lia).
rewrite(Kept9 tab_ak(w2n H7-w2n tab_ak)x(or_intror(conj eq_refl eq_refl)))by(unfold YC;lia).
rewrite(K8 x(Ne136 x ltac:(right;left;lia))),(K7 x ltac:(lia)ltac:(lia)),Mem6;reflexivity. }
destruct Tk11 as(hk&knew&Hk&_&_&Ck&_&KEnd).
pose proof(eq_trans(eq_sym Hk)H11)as Eq;injection Eq as<-.
set(aa:=Build_table_instance tab 20 3 anew).
set(ak:=Build_table_instance tab_ak 52 7 knew).
assert(Ar:YaD s9 hk aa).
{ split;[exact Base|split;[left;left;reflexivity|split;[change(8<=24);lia|exact Contents]]]. }
assert(A11:YaD s11 hk aa).
{ split;[exact Base|split;[left;left;reflexivity|split;[exact(proj1(proj2(proj2 Ar)))|]]].
apply(Yf8 s9 s11 hk hk tab 20 24 3 anew Contents(N.le_refl _) (or_introl(or_introl eq_refl))eq_refl).
- rewrite D11,D10;reflexivity.
- rewrite B11,B10;reflexivity.
- intros b len x Seg[X Y];pose proof(proj1(Ydo s9 hk aa b len Ar Seg))as Begin.
change(w2n tab<=w2n b)in Begin;rewrite K11,K10 by(intros E;subst x;rewrite Yyr in X by lia;lia);reflexivity. }
assert(K11r:YaD s11 hk ak).
{ split;[exact Bak|split;[left;right;left;reflexivity|split;[change(8<=56);lia|exact Ck]]]. }
assert(S152:Yao s11 mv 152 tab).
{ split;[rewrite D11,D10;exact A152|];unfold Yl;rewrite K11.
- cbn[eval]in E152;rewrite L9,L8,La7 in E152;injection E152 as<-;exact W152.
- intros E;apply(f_equal w2n)in E;rewrite !Yyr in E by lia;lia. }
assert(S160:Yao s11 mv 160 tab_ak).
{ split;[rewrite D11;exact A160|];cbn[eval]in E160;rewrite L10,L9,L8,Lk7 in E160;injection E160 as<-;exact W160. }
destruct(YeiY s11 hk mv tab tab_ak H7 aa ak eq_refl eq_refl Gk eq_refl eq_refl eq_refl eq_refl S152 S160 A11 K11r ltac:(apply(proj2(YfK _ _));intros b l I;exact(Apart b l(or_intror I)))ltac:(intros b l Sg;pose proof(KEnd b l Sg);lia))as(Rows&Both&Unique&Floor).
split.
2:{ intros Rzero;pose proof(Er s5 eq_refl eq_refl eq_refl)as Er5;rewrite Rzero in Er5;injection Er5 as EqR.
destruct(IfCreate ltac:(congruence))as(AlKey&KeyLow&KeyEnd).
split.
{ unfold Yl;rewrite K11,K10 by(intros E;apply(f_equal(@w2n 64))in E;rewrite !Yyr in E by lia;lia).
rewrite(Kept9(n2w 88)(w2n tab-88)(mv+n2w 104)%w(or_introl(conj eq_refl eq_refl)))by(unfold YC;rewrite W88,Yyr by lia;change(w2n YG)with 2701132496 in Fh;lia).
rewrite K8 by(apply Ne136;right;right;rewrite Yyr by lia;lia).
apply Code7;congruence. }
exists kv,hp5,H7,hk,[aa;ak].
split.
- unfold Yl;rewrite K11,K10 by(intros E;apply(f_equal(@w2n 64))in E;rewrite !Yyr in E by lia;lia).
rewrite(Kept9(n2w 88)(w2n tab-88)(mv+n2w 32)%w(or_introl(conj eq_refl eq_refl)))by(unfold YC;rewrite W88,Yyr by lia;change(w2n YG)with 2701132496 in Fh;lia).
exact Mw8.
- split;[exact H11|split;[exact AlKey|split;[lia|split;[lia|split;[lia|split;[lia|split]]]]]].
+split;[exact Fitk|intros x Q;exists hp5,(w2n H7-w2n hp5);split;[auto|]].
exact(Y0f hp5 H7 kv 20 Al5 Ah7 ltac:(lia)ltac:(lia)x Q).
+split;[exact Rows|intros q[<-|[<-|[]]];split;[exact A11| |exact K11r|]].
*intros b len Seg.
assert(Away:YU tab_ak(w2n H7-w2n tab_ak)b len).
{ apply(proj2(YfK owns aa)Apart tab_ak _ b len(or_intror(conj eq_refl eq_refl))Seg). }
unfold YU in*;lia.
*intros b len Seg;pose proof(KEnd b len Seg);unfold YU;lia. }
exists hk,[aa;ak];split;[exact H11|split;[exact At9|split;[exact Hi9|split;[exact Hm|split;[exact Mt|split;[lia|]]]]]].
exact(conj Rows(conj Both(conj Unique Floor))). }
split;[exact P11|].
intros x A Z Lookup;rewrite K11,K10 by(intros E;subst x;rewrite Yyr in Z by lia;lia).
rewrite(Kept9(n2w 88)(w2n tab-88)x(or_introl(conj eq_refl eq_refl)))by(unfold YC;rewrite W88;change(w2n YG)with 2701132496 in A;lia).
rewrite(K8 x(Ne136 x ltac:(left;lia))),(W7 x A Z Lookup),Mem6;reflexivity.
Qed.
  Theorem warming_from_framed_msg_tablesL {F}(a:state 64 F)mv bo arr pl rows n bs cells site(watch:word 64->Prop): (forall x,watch x ->w2n YG<=w2n x/\w2n x+8<=w2n mv) ->mapped a ->Yn a mv ->w2n mv<=w2n Yy ->Ylv bo arr pl rows n bs cells a ->(exists c,cells c) -> (forall c x,cells c ->catalog_read_word a mv bs pl rows n bo arr c x ->w2n YG<=w2n x) -> (exists st pad,Yb6 a st pad YG) -> (exists kv,FLOOKUP(locals a)(strlit "sender")=Some(ValWord kv) /\88<=w2n kv/\w2n kv+20<=w2n mv) -> (exists akv nk,FLOOKUP(locals a)(strlit "al_keys")=Some(ValWord akv) /\FLOOKUP(locals a)(strlit "nkeys")=Some(ValWord nk) /\ w2n nk<9223372036854775808/\88<=w2n akv/\w2n akv+52*w2n nk<=w2n mv) -> (forall sn s1 tab,reached Ykk a Yut sn ->child_run Yut sn YMn s1 ->Yn sn tab -> (exists base,FLOOKUP(globals s1)YEC=Some(ValWord base) /\w2n lo<=w2n base/\w2n base+360<=w2n tab) /\ (exists nalv,FLOOKUP(locals s1)(strlit "nal")=Some(ValWord nalv) /\w2n nalv+1<9223372036854775808/\ forall(s:state 64 F)j,(forall y,y<>strlit "i" ->FLOOKUP(locals s)y=FLOOKUP(locals s1)y) -> (forall x,YC lo(w2n tab-w2n lo)x ->memory s x=memory s1 x) ->memaddrs s=memaddrs s1 ->Ya s(strlit "i")(n2w j) ->j<w2n nalv+1 ->exists kv,eval s address_key=Some(ValWord kv) /\w2n lo<=w2n kv/\w2n kv+20<=w2n tab) /\ (exists r,(forall u:state 64 F,FLOOKUP(locals u)(strlit "tx")=FLOOKUP(locals s1)(strlit "tx") ->memaddrs u=memaddrs s1 -> (forall x,88<=w2n x ->w2n x+8<=w2n tab ->memory u x=memory s1 x) ->eval u(YMk 152)=Some(ValWord r)) /\ (r<>n2w 0 ->88<=w2n r/\w2n r+20<=w2n tab))) -> (forall u,reached Ykk a YQs u ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") -> (forall x,88<=w2n x ->w2n x+8<=w2n mv ->memory u x=memory a x) ->YejH a mv bo arr pl rows n bs cells u(clock site) /\forall x,watch x ->YejI u(clock site)x) ->caller_path YnP YcQ site Ykk a ->(exists first,(YbV site mv 152/\YbV site mv 160) /\Ya site(strlit "m")mv/\YN8 site mv mv first/\ (forall valid,(forall sn s1 tab,reached Ykk a Yut sn ->child_run Yut sn YMn s1 ->Yn sn tab ->YejS s1 mv valid) ->YejT site mv valid) /\YejU a site mv/\YejV a site mv) /\frozen bo arr pl rows n bs cells a mv site/\forall x,watch x ->memory site x=memory a x.
Proof.
intros Bounds Ma Ha Lh Ia Cells Sp(st&pad&Lay)(kv&Lsa&Ks1&Ks2)(akv&nk&Laka&Lnka&Nb&A88&Aend)Keys GA R.
pose proof(Yein a mv bo arr pl rows n bs cells Ha Lh Ia Cells Sp)as G80.
assert(Pa:frozen bo arr pl rows n bs cells a mv a).
{ apply YJf;split;[exact Ma|split;[reflexivity|split;[exists mv;split;[exact Ha|split;[lia|exact Lh]]|split]]];intros;reflexivity. }
assert(Q0:reached Ykk a(DecCall(strlit "m")One(strlit "msg_new")[]Y13)a)by(rewrite<-msg_node_shape;apply reached_root).
rewrite msg_node_shape in R.
inversion R as[Mk|? ? ? ? ? ? Mk|? ? ? ? Mk|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path];subst;try(vm_compute in Mk;discriminate Mk).
assert(Qm:reached Ykk a Y13(set_var(strlit "m")v(set_locals(locals a)mid)))by(eapply reached_child;[exact Q0|eapply continuation_run;[eassumption|exact Ev|first[eassumption|reflexivity]..]]).
assert(Af:Yede(strlit "msg_new")=true)by(vm_compute;reflexivity).
destruct(Yee0 a mid _ _ _ _ _ _ mv Af Ma Enter Ev Ha Lh)as(Grow&Low&Keys0).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Look&_).
pose proof Ev as Ev';rewrite(Yak _ _ _ _ _ _ _ _ _(proj1 Ma)Fn Look)in Ev'.
destruct(msg_new_heap(set_locals ls(dec_clock a))mid v mv(proj1 Ma)Ha Ev')as(Hmid& ->).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dmid&_&Bmid&_).
pose proof(YI _ _ _ _ Ev(Ma:mapped(set_locals _(dec_clock a))))as Mmid.
assert(Ttab:w2n mv+176<=w2n(Yab mv(n2w 176))).
{ pose proof(YejO mv(n2w 176)ltac:(change(w2n(n2w 176:word 64))with 176;change(w2n Yy)with 2952790016 in Lh;change(dimword 64)with 18446744073709551616;lia))as Hg.
change(w2n(n2w 176:word 64))with 176 in Hg;exact Hg. }
set(tab:=Yab mv(n2w 176))in*.
pose proof(YEY bo arr pl rows n bs cells a mv a Ma eq_refl Pa)as Ca.
assert(Pmid:frozen bo arr pl rows n bs cells a mv mid).
{ apply YJf;apply(Yedy bo arr pl rows n bs cells a mv Ia Ha a mid mv Ca Ha Mmid ltac:(rewrite Bmid;reflexivity)Grow Low Keys0). }
set(sm:=set_var(strlit "m")(ValWord mv)(set_locals(locals a)mid))in*.
assert(Msm:mapped sm)by exact Mmid.
assert(Bsm:be sm=be a)by(unfold sm;cbn[set_var set_locals be];exact Bmid).
assert(Psm:frozen bo arr pl rows n bs cells a mv sm)by(apply(frozen_frame bo arr pl rows n bs cells a mv mid);[reflexivity|exact Pmid]).
assert(Lmm:FLOOKUP(locals sm)(strlit "m")=Some(ValWord mv))by(unfold sm;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
rewrite msg_cont_shape in Path,Qm.
destruct(YejQ YejP Yut Ykk a sm site mv Path Qm Msm Lmm ltac:(intros o e In;pose proof msg_store_offsets as O;rewrite List.forallb_forall in O;specialize(O _ In);cbn[fst]in O;apply N.ltb_lt in O;change(w2n Yy)with 2952790016 in Lh;change(dimword 64)with 18446744073709551616;lia))as(sn&Psn&Qsn&Ksn&Lsn&Gsn&Dsn&Bsn&Csn).
assert(Msn:mapped sn)by(split;[rewrite Csn;exact(proj1 Msm)|rewrite Dsn;exact(proj2 Msm)]).
assert(Bsn':be sn=be a)by(rewrite Bsn;exact Bsm).
assert(Pfsn:frozen bo arr pl rows n bs cells a mv sn).
{ pose proof(YEY bo arr pl rows n bs cells a mv sm Msm Bsm Psm)as Cq.
apply YJf;apply(Yedz bo arr pl rows n bs cells a mv Ia Ha sm sn Cq Msn Bsn' Gsn Ksn). }
assert(Hsn:Yn sn tab)by(unfold Yn;rewrite Gsn;exact Hmid).
pose proof(YEY bo arr pl rows n bs cells a mv sn Msn Bsn' Pfsn)as(_&_& (q&Q&Ql&Qh) &_).
unfold Yn in Q,Hsn;rewrite Hsn in Q;injection Q as<-.
destruct(YejR a sn mv bo arr pl rows n bs cells site Ha Ia Msn Bsn' Pfsn ltac:(intros hp Hp;unfold Yn in Hp;rewrite Hsn in Hp;injection Hp as<-;exact(Ymf _ _))ltac:(intros hp Hp;unfold Yn in Hp;rewrite Hsn in Hp;injection Hp as<-;change(w2n YG)with 2701132496 in G80;unfold sourceBase;lia)Psn)as(s1&tab' &stop&P1&Cr1&La1&Created&Tab1&Pf1&M1&B1&Lc1&Low1).
unfold Yn in Tab1;rewrite Hsn in Tab1;injection Tab1 as<-.
destruct(Keys sn s1 tab Qsn Cr1 Hsn)as(KP&KA& (r&Er&Rr)).
assert(La_s1:forall y,y<>strlit "aa" ->y<>strlit "m" ->FLOOKUP(locals s1)y=FLOOKUP(locals a)y).
{ intros y Na Nm;rewrite Lc1 by exact Na;rewrite Lsn;unfold sm;rewrite Yhf by(intros E;exact(Nm(eq_sym E)));reflexivity. }
assert(KS:exists kv',FLOOKUP(locals s1)(strlit "sender")=Some(ValWord kv') /\w2n lo<=w2n kv' /\w2n kv'+20<=w2n tab)by(exists kv;split;[rewrite La_s1 by discriminate;exact Lsa|split;[change(w2n lo)with 88;exact Ks1|lia]]).
assert(Lak:FLOOKUP(locals s1)(strlit "al_keys")=Some(ValWord akv))by(rewrite La_s1 by discriminate;exact Laka).
assert(Lnk:FLOOKUP(locals s1)(strlit "nkeys")=Some(ValWord nk))by(rewrite La_s1 by discriminate;exact Lnka).
assert(Q1:reached Ykk a YMn s1)by exact(reached_child _ _ _ _ _ _ Qsn Cr1).
assert(Lm1:FLOOKUP(locals s1)(strlit "m")=Some(ValWord mv))by(rewrite Lc1 by discriminate;rewrite Lsn;exact Lmm).
apply(level2_walkL a mv bo arr pl rows n bs cells s1 tab stop site Ykk a Ma Ha Lh Ia Cells Sp La1 Created ltac:(lia) (Ymf _ _)M1 B1 Pf1 KS KP KA);[|exact Q1|exact P1].
intros s3 T3 CmA3 M3 B3 P3 Lc3 Mc3 Ad3 Q3 R3.
apply(level3_table_keysL a mv bo arr pl rows n bs cells s3 tab site Ykk a Ma Ha Lh Ia Cells Sp ltac:(lia)T3 CmA3 M3 B3 P3);[| |exact Q3|exact R3].
- exists akv,nk;split;[rewrite Lc3 by discriminate;exact Lak|split;[rewrite Lc3 by discriminate;exact Lnk|split;[exact Nb|split;[exact A88|lia]]]].
- intros s5 tab_ak CmA5 CmK5 Tk5 Ti5 Gk Atk Hp5 M5 B5 P5 Lk5 Lc5 Mc5 Ad5 Q5 R5.
assert(La5:FLOOKUP(locals s5)(strlit "aa")=Some(ValWord tab))by(rewrite Lc5 by discriminate;rewrite Lc3 by discriminate;exact La1).
assert(Lm5:FLOOKUP(locals s5)(strlit "m")=Some(ValWord mv))by(rewrite Lc5 by discriminate;rewrite Lc3 by discriminate;exact Lm1).
assert(Origin:forall u,reached YOs s5 YQs u ->memory u=memory s5 ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals s5)(strlit "sender") ->YejH a mv bo arr pl rows n bs cells u(clock site) /\forall x,watch x ->YejI u(clock site)x).
{ intros u Rcre Mem Send;apply(GA u(reached_trans _ _ _ _ _ _ Q5 Rcre)).
- rewrite Send,Lc5 by discriminate;rewrite Lc3 by discriminate;apply La_s1;discriminate.
- intros x X1 X2;rewrite Mem,(Mc5 x X1 ltac:(lia)),(Mc3 x ltac:(unfold YC;change(w2n lo)with 88;lia)), (Low1 x ltac:(lia)),(Ksn x ltac:(lia));exact(Low x X2). }
enough(Result:(YQb s5(n2w 88)tab_ak 52 56 ->(YbV site mv 152/\YbV site mv 160) /\Ya site(strlit "m")mv/\(YN8 site mv mv tab/\(eval s5(YMk 152)=Some(ValWord(n2w 0)) ->YejM site mv mv)) /\(forall field,(field<=24 \/field=40 \/field=48) ->Yl site mv field=Yl s5 mv field) /\(forall recipient,eval s5(YMk 152)=Some(ValWord recipient) ->recipient<>n2w 0 ->Yl site mv 32=panSem.Word recipient)) /\frozen bo arr pl rows n bs cells a mv site/\forall x,w2n YG<=w2n x ->w2n x+8<=w2n mv -> (forall u,reached YOs s5 YQs u ->memory u=memory s5 ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals s5)(strlit "sender") ->YejI u(clock site)x) ->memory site x=memory s5 x).
{ destruct Result as(Tables&Fr&Kept);destruct(Tables Tk5)as(Links&Bind& (Pair&CreatedKey) &Field&Dest).
assert(Header:YejU a site mv).
{ intros field value Size Init;rewrite(Field field Size);unfold Yl.
assert(Off:w2n(mv+n2w field)%w=w2n mv+field)by(apply Yyr;pose proof(w2n_lt tab);lia).
change(w2n YG)with 2701132496 in G80.
rewrite(Mc5(mv+n2w field)%w ltac:(lia)ltac:(lia)),(Mc3(mv+n2w field)%w ltac:(unfold YC;change(w2n lo)with 88;lia));exact(Init sn s1 tab Qsn Cr1 Hsn). }
assert(Older:YejV a site mv).
{ intros x Floor Below Lookup;rewrite(Kept x Floor Below).
- change(w2n YG)with 2701132496 in Floor.
rewrite(Mc5 x ltac:(lia)ltac:(lia)),(Mc3 x ltac:(unfold YC;change(w2n lo)with 88;lia)), (Low1 x ltac:(lia)),(Ksn x ltac:(lia));exact(Low x Below).
- intros u AtU Mem Send;apply(Lookup u(reached_trans _ _ _ _ _ _ Q5 AtU)).
+rewrite Send,Lc5 by discriminate;rewrite Lc3 by discriminate;apply La_s1;discriminate.
+intros y Y1 Y2;rewrite Mem,(Mc5 y Y1 ltac:(lia)),(Mc3 y ltac:(unfold YC;change(w2n lo)with 88;lia)), (Low1 y ltac:(lia)),(Ksn y ltac:(lia));exact(Low y Y2). }
split;[|split;[exact Fr|]].
- exists tab;split;[exact Links|split;[exact Bind|split;[exact Pair|split;[|exact(conj Header Older)]]]];intros valid Seed.
destruct(Seed sn s1 tab Qsn Cr1 Hsn)as(key&Target&Read&Safe);exists key;split.
2:{ split;[|exact Safe].
assert(Read5:eval s5(YMk 152)=Some(ValWord key)).
{ pose proof(Er s1 eq_refl eq_refl(fun x _ _=>eq_refl))as E1.
rewrite Read in E1;injection E1 as<-.
apply Er;[rewrite Lc5,Lc3 by discriminate;reflexivity|rewrite Ad5;exact Ad3|].
intros x Lo Hi;rewrite(Mc5 x Lo ltac:(lia));apply Mc3;unfold YC;change(w2n lo)with 88;lia. }
split;[exact(Dest key Read5)|intros ->;exact(CreatedKey Read5)]. }
rewrite(Field 24 ltac:(lia));unfold Yl in*.
assert(Off:w2n(mv+n2w 24)%w=w2n mv+24)by(apply Yyr;pose proof(w2n_lt tab);lia).
change(w2n YG)with 2701132496 in G80.
rewrite(Mc5(mv+n2w 24)%w ltac:(lia)ltac:(lia)),(Mc3(mv+n2w 24)%w ltac:(unfold YC;change(w2n lo)with 88;lia));exact Target.
- intros x W;destruct(Bounds x W)as(Floor&Below).
exact(Older x Floor Below(fun u AtU Send Keep=>proj2(GA u AtU Send Keep)x W)). }
apply(level4_reached_tablesL a mv bo arr pl rows n bs cells s5 tab tab_ak site mv Ha Lh Ia Cells Sp ltac:(lia)(Ymf _ _)Atk Ti5 Gk CmA5 CmK5 Hp5 M5 B5 P5 La5 Lk5 Lm5 ltac:(lia)Ttab);[|intros u Rcre Mem Send;exact(proj1(Origin u Rcre Mem Send))| |exact R5].
+exists r;split;[|exact Rr].
intros u Tu Du Mu;apply Er.
*rewrite Tu;rewrite Lc5 by discriminate;rewrite Lc3 by discriminate;reflexivity.
*rewrite Du,Ad5;exact Ad3.
*intros x X1 X2;rewrite Mu,(Mc5 x X1 ltac:(lia));apply Mc3;unfold YC;change(w2n lo)with 88;lia.
+destruct Lay as(Ks&Kp&Rest).
pose proof sponge_keys_kept as K;cbn[map forallb]in K;repeat rewrite Bool.andb_true_iff in K.
destruct K as((Cs&_) & (Cp&_) &_).
pose proof msg_sponge_keys as Km;cbn[map forallb]in Km;repeat rewrite Bool.andb_true_iff in Km.
destruct Km as(Bs&Bp&_).
destruct(Yai _ _ Cs Ykk a YOs s5(proj1 Ma)Bs Q5)as(_&Gs).
destruct(Yai _ _ Cp Ykk a YOs s5(proj1 Ma)Bp Q5)as(_&Gp).
exists st,pad;split;[rewrite Gs;exact Ks|split;[rewrite Gp;exact Kp|exact Rest]].
Qed.
End QbKx.
Module QbKy.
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
Import Qe3 Qau Qbh QbG Qa0 QeN QcP QmV Qat Qfw Qae QaK QaT Qa8 QT QJ QZ QaP Qb2 Qbi Qit QdB Qbl QbC Qdi Qeu Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qaa Qit QbG Qab QJ QaK Qat Qae.
Open Scope N_scope.
Import Qbi Qbh Qbl QbC Qdi Qa0 Qa8 Ql5 Qln Qiy QBR Qkx.
Definition Yfp2(bs tx:word 64)(old fresh:list table_instance)index b len:= (b=bs/\len=80) \/(b=tx/\len=72) \/exists r,(r=index \/List.In r(old++fresh)) /\YV r b len.
Theorem Yfp3 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes(extra ending:word 64 -> (word 64->N->Prop) -> (word 64->Prop) ->YzW ->Prop):YVS s bs pl rows n bo arr tx log buf cell dir floor packet bytes extra ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) -> (forall hp parts records zones old fresh index,Yn s hp ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq index)) ->YaD s hp index ->YuV parts records zones index ->Yav(YOg bs tx(old++fresh))index ->List.Forall2(YaV s bs)(block_rows++[YaJ])old ->YcW s hp dir parts records zones ->YTE parts records zones bs tx buf cell ->List.Forall2(YaV s tx)tx_rows fresh ->Ydd s hp(YdF(YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh) -> (forall r,List.In r(old++fresh) ->YuV parts records zones r) ->extra hp parts records zones ->exists top more rs zs,w2n hp<=w2n top/\ Yp2 hp parts records zones more rs zs/\ YcW t top dir more rs zs/\ (forall base len a,Yfp2 bs tx old fresh index base len ->YC base len a ->memory t a=memory s a) /\ ending top more rs zs) ->YVS t bs pl rows n bo arr tx log buf cell dir floor packet bytes ending.
Proof.
intros(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads&IX)Dom Byte Global Advance.
destruct(Advance hp parts records zones old fresh index H Name Ready Safe Apart B Dir Regions T Group Sep Reads)as(top&more&rs&zs&Grow&Step&End&Keep&Next).
assert(Below:forall b len,YcL parts records zones b len ->w2n b+len<=w2n hp).
{ intros b len((q&cap&Known&Lower&Upper) &_);pose proof(proj1(proj2(proj2(proj2 Dir)))q cap Known);lia. }
assert(Protect:forall b len,YcL parts records zones b len ->YcL more rs zs b len).
{ intros b len R;exact(YZt hp _ _ _ _ _ _ _ _ R(Below b len R)Step). }
assert(Move:forall r,YaD s hp r ->(r=index \/List.In r(old++fresh)) ->YaD t top r).
{ intros r(Base&W&Wide&Live)S;split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yf8 s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg Inside;exact(Keep b len a(or_intror(or_intror(ex_intro _ r(conj S Seg))))Inside). }
pose proof Regions as(Bs&Tx&Cell&Buf&Key).
pose proof(Below _ _ Bs)as BsEnd;pose proof(Below _ _ Tx)as TxEnd.
exists top,more,rs,zs,old,fresh,index;split;[exact(proj1 End)|split;[exact End|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>Keep bs 80 a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>Keep tx 72 a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*eapply Yly;[exact Group|exact Grow|exact Dom|exact Byte|].
intros r b len a I Seg;exact(Keep b len a(or_intror(or_intror(ex_intro _ r(conj(or_intror I)Seg))))).
*split.
-- intros r I Case;apply(Move r);[apply(Strong r I)|now right].
destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yl in*;rewrite<-Slot;symmetry;apply(Keep tx 72 _(or_intror(or_introl(conj eq_refl eq_refl)))).
unfold YC;assert(i+8<=72)by(cbn in Off;lia).
rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
-- split;[intros r I b len Seg;apply Protect;exact(Sep r I b len Seg)|].
split;[now rewrite Global|split;[exact Width|split;[exact Start|split;[exact(Move index Ready(or_introl eq_refl))|split;[exact Apart|split;[exact Scratch|]]]]]].
split;[intros b len Seg;apply Protect;exact(Safe b len Seg)|].
split;[exact(Ye9e hp dir _ _ _ _ _ _ floor Floor Bound Step)|split;[lia|]].
exact(conj(conj(Protect _ _ Bs)(conj(Protect _ _ Tx)(conj(Protect _ _ Cell)(conj(Protect _ _ Buf)(Protect _ _ Key)))))(conj Next IX)).
Qed.
End QbKy.
Module QbKz.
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
Import QDs Qau Qa8 Qat Qae Qa0 Qdi QbC QaT Qbl QZ QQ QJ Qab QU QT QpS.
Open Scope N_scope.
Import QjQ QdB QFO.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAq QaQ QaK QaC QIz Q8H Qcw Qd6.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QYG.
Theorem Yfp4 {F}(s t:state 64 F)bs tx msg fence first dst key value ret(owns:word 64->N->Prop):owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->Y7 s bs tx msg fence first owns ->Yl s msg 152=Word dst -> (forall h target,Yn s h ->Ybi s h target ->Yq target=dst ->YaD s h target) ->Yca 20 owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Y7 t bs tx msg fence first owns/\ forall b len a,owns b len ->YC b len a ->memory t a=memory s a.
Proof.
intros BsOwn TxOwn FenceOwn M(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Slot Strong(Fit&Query)ArgD Key Val Run.
set(spec:=Build_record_table 152 20 24 4).
assert(Member:List.In spec message_access_rows)by(left;reflexivity).
destruct(Ybq s msg _ _ spec Warm Member)as(pre&target&post&WarmEq& ((_&Dptr) &Dw&_)).
change(Yl s msg 152=Word(Yq target))in Dptr;change(Yau target=20)in Dw.
rewrite Slot in Dptr;injection Dptr as Di.
set(front:=(old++fresh)++pre).
assert(Eq:(old++fresh)++warm=front++target::post)by(unfold front;rewrite WarmEq;repeat rewrite<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(Strong hp target Ptr(proj1(proj1 Gr target ltac:(apply in_elt))) (eq_sym Di))as Ready0.
assert(Q:forall x,YcM key(Yau target)x ->exists b len,YnU owns(front++post)b len/\YC b len x).
{ rewrite Dw;intros x W;destruct(Query x W)as(b&len&O&Cell);exists b,len;exact(conj(or_introl O)Cell). }
destruct(YeGT s t hp owns front target post key value ret M ltac:(congruence)Key Val ND Bounds Q ltac:(congruence)Ptr A Max Ready0 Gr Run)as(top&arrays&P&Al&Span&Origin&Ready&Group&Keep).
assert(W:forall b len a,owns b len ->YC b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split;[|exact W].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YDk s t ret M Run)as Gl.
exists top,old,fresh,(pre++YdP target arrays::post).
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(YWq t msg _ pre target post arrays);rewrite<-WarmEq.
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold YC;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*replace((old++fresh)++(pre++YdP target arrays::post))with(front++YdP target arrays::post)by(unfold front;repeat rewrite<-app_assoc;reflexivity).
split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
End QbKz.
Module QbL0.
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
Import QDs Qau Qa8 Qat Qa0 Qbh Qdi QbC QaT Qbl QZ QQ QJ Qab QU Qad QT QpS.
Open Scope N_scope.
Import QjQ Ql5 Qiy QdB QFO.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAq QaK QaC QJa Qln QeN Qe3 QIz QYG Qb48.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qcw Q6w QwM Qd6 QeN Qb48.
Theorem Yfp5 {F}(s t:state 64 F)hp dir parts records zones msg warm dst key value ret owns:YcW s hp dir parts records zones ->aligned 3 hp ->w2n hp<=w2n Yy ->List.Forall2(YaV s msg)message_access_rows warm ->Ydd s hp owns warm ->List.NoDup(map Yq warm) ->YBY s hp parts records zones msg ->owns msg 176 -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->Yl s msg 152=Word dst -> (forall row,List.In row warm ->Yq row=dst ->YaD s hp row) ->Yca 20 owns key ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->exists top later,let more:=Yw6 parts hp top in w2n hp<=w2n top/\Yp2 hp parts records zones more records zones/\YcW t top dir more records zones/\ YBY t top more records zones msg/\List.Forall2(YaV t msg)message_access_rows later/\ Ydd t top owns later/\forall b len a,owns b len ->YC b len a ->memory t a=memory s a.
Proof.
intros Dir A Max Bind Gr Unique Heat Msg Bounds Slot Strong(Fit&Query)M T K V Run.
pose proof(YeZ4 s hp parts records zones msg Heat warm Bind(fun r I=>proj1(proj1 Gr r I)))as Sep.
inversion Bind as[|spec item tail rest Fields Rest];subst.
destruct Fields as((_&S) &Bytes&_);change(Yl s msg 152=Word(Yq item))in S;change(Yau item=20)in Bytes;rewrite Slot in S;injection S as Addr.
assert(Ne:forall r,List.In r rest ->Yq item<>Yq r).
{ cbn[map]in Unique;apply List.NoDup_cons_iff in Unique as[NoDup RestUnique];intros r I E;apply NoDup;rewrite E;apply in_map;exact I. }
assert(Q:forall x,YcM key(Yau item)x ->exists b len,YnU owns rest b len/\YC b len x).
{ rewrite Bytes;intros x W;destruct(Query x W)as(b&len&O&Cell);exists b,len;exact(conj(or_introl O)Cell). }
destruct(Yep9 s t hp owns item rest key value dir parts records zones ret M ltac:(congruence)K V Q ltac:(congruence)Ne Bounds Dir A Max(Strong item(or_introl eq_refl)(eq_sym Addr))Gr Sep Run)as(top&arrays&Ptr&Al&Span&Final&Growth&New&Group&SepNew&ReadCells&Keep).
assert(WordFrame:forall b len a,owns b len ->YC b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(B:List.Forall2(YaV t msg)message_access_rows(YdP item arrays::rest)).
{ apply(YWq t msg _[]item rest arrays).
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(Bounds _ _ Msg);pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>WordFrame msg 176 a Msg))|exact Bind].
intros row[<-|[<-|[]]];vm_compute;discriminate. }
exists top,(YdP item arrays::rest);cbv zeta.
split;[lia|split;[exact Growth|split;[exact Final|split;[|exact(conj B(conj Group WordFrame))]]]].
split;[exact(YZt hp _ _ _ _ _ _ _ _(proj1 Heat) (proj2(proj2(Bounds _ _ Msg)))Growth)|].
exists(YdP item arrays::rest);split;[exact B|intros r I;exact(conj(proj1(proj1 Group r I))(SepNew r I))].
Qed.
End QbL0.
Module QbL1.
Import list.
Import pan_commonProps.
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
Import QDs Qau Qa8 Qat Qae Qa0 Qbh Qdi QaT Qbl QJ Qab QT QpS.
Open Scope N_scope.
Import QjQ QdB Qb2 QFO.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAq QaQ QaK QaC QJa Qln Qqv Qe3 QIz QYG.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Q6w Qd6 Qg8 Qbi QaP.
Definition Yfp6(owns:word 64->N->Prop)msg old fresh index b n:=owns b n \/(b=msg/\n=176) \/YV index b n \/exists r,List.In r(old++fresh) /\YV r b n.
Theorem Yfp7 {F}(s:state 64 F)hp bs tx msg fence first old fresh index owns:Y7 s bs tx msg fence first owns ->Yn s hp ->owns fence(w2n first-w2n fence) ->YbI s msg ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq index)) ->YaD s hp index ->List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh -> (forall r,List.In r(old++fresh) ->Ybi s hp r) ->let extended:=Yfp6 owns msg old fresh index in(forall b n,extended b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) /\ exists warm,List.Forall2(YaV s msg)message_access_rows warm/\ List.NoDup(map Yq warm) /\Ydd s hp extended warm.
Proof.
intros(h&os&fs&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Hp Fence IX Name Ready B T Checked extended.
unfold Yn in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(YhY s hp hp bs _ _ _ B Block);intros r I; [apply Checked;apply in_or_app;auto|apply(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(YhY s hp hp tx _ _ _ T Tx);intros r I; [apply Checked;apply in_or_app;auto|apply(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs;rewrite map_app in ND.
pose proof(Bounds _ _ Fence)as(F0&F1&F2).
split.
- intros b len[O|[(-> & ->)|[Ix|(q&Q&Seg)]]].
+exact(Bounds b len O).
+lia.
+destruct Ready as(Base&Width&Wide&Live);exact(YhM _ _ _ _ _ _ Live Base Wide b len Ix).
+destruct(Checked q Q)as(Base&Width&Wide&Live);exact(YcI _ _ _ _ _ _ Live Base Wide b len Seg).
- exists warm;split;[exact Warm|split;[exact(NoDup_app_remove_l _ _ ND)|]].
assert(Inside:forall q,List.In q warm ->List.In q((old++fresh)++warm))by(intros;apply in_or_app;auto).
split;[|intros r q I J Ne;exact(proj2 Gr r q(Inside r I)(Inside q J)Ne)].
intros r I;destruct(proj1 Gr r(Inside r I))as(Rdy&Away).
split;[exact Rdy|intros b len p bytes[O|[(-> & ->)|[Ix|(q&Q&Seg)]]]Part].
+exact(Away b len p bytes O Part).
+pose proof(Away fence(w2n first-w2n fence)p bytes Fence Part);unfold YU in*;lia.
+exact(proj2(IX hp index Hp Name Ready b len Ix)warm r p bytes Warm I Rdy Part).
+assert(Ne:Yq r<>Yq q).
{ intro E;apply(NoDup_app_disj(map Yq(old++fresh))(map Yq warm)ND(Yq q)); [apply in_map;exact Q|rewrite<-E;apply in_map;exact I]. }
apply(proj2 Gr r q(Inside r I)(in_or_app _ _ _(or_introl Q))Ne b len p bytes Seg Part).
Qed.
End QbL1.
Module QbL2.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qau Qhk Qd6 QnE Ql0 Qa8 Qat QQ QJ Qab QU Qad Qae QT.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QaK Q0X QAq Qb4j QcN QoK.
  Theorem Yfp8 {F}(s t:state 64 F)hp owns pre dst post key value rv:mapped s ->Ya s(strlit "t")(Yq dst) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->List.NoDup(map Yq(pre++dst::post)) -> (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->YpV(Yq dst)hp(array_keys(table_arrays_at dst))(array_nodes(table_arrays_at dst))(array_order(table_arrays_at dst)) (Yc5(table_arrays_at dst))(table_stride dst)key(Yau dst) ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YaS s hp dst ->Ydd s hp owns(pre++dst::post) ->evaluate(setter,s)=(Some(panSem.Return rv),t) ->exists top arrays,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ (YdP dst arrays=dst \/w2n hp<=w2n(array_keys arrays)) /\ YaS t top(YdP dst arrays) /\Ydd t top owns(pre++YdP dst arrays::post) /\ forall b len x,YnU owns(pre++post)b len ->YC b len x ->memory t x=memory s x.
Proof.
intros M T K V ND Bounds Rq H Al Max Row G Run.
assert(Ne:forall q,List.In q(pre++post) ->Yq dst<>Yq q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yq pre)(map Yq post)(Yq dst)ND);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(YCd s hp owns _(dst::pre++post) (fun r=>proj2(middle_members pre post dst r))G)as Group.
destruct(YerZ s t hp owns dst(pre++post)key value rv Row Group Ne Bounds Rq H Al Max M T K V Run)as(top&arrays&P&A&Span&Origin&New&Rows&Frame).
exists top,arrays;refine(conj P(conj A(conj Span(conj Origin(conj New(conj _ Frame)))))).
exact(YCd t top owns _ _(fun r=>proj1(middle_members pre post(YdP dst arrays)r))Rows).
Qed.
End QbL2.
Module QbL3.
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
Import QDs Qau Qa8 Qat Qa0 Qbh Qdi QbC QaT Qbl QZ QQ QJ Qab QU Qad QT QpS.
Open Scope N_scope.
Import QjQ Ql5 Qiy QdB QFO.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAq QaK QaC QJa Qln QeN Qe3 QIz QYG.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Q6w QwM Qd6 QeN.
Import words alignment.
Import Qawa Qau Qa8 Qat Qel Ql5 QdB Qiy QD2 QFO QQ QT QJ QU Qad Q0X QaK QcN.
Import Parameters.
Import Qau QaK QoL Qa8 Qat QJ QZ Qad Qab QQ QT QU QaP Qb4j QcN QoK.
  Theorem Yfp9 {F}(s t:state 64 F)hp dir parts records zones msg warm dst key value ret owns:YcW s hp dir parts records zones ->aligned 3 hp ->w2n hp<=w2n Yy ->List.Forall2(YaV s msg)message_access_rows warm ->Ydd s hp owns warm ->List.NoDup(map Yq warm) ->YBY s hp parts records zones msg ->owns msg 176 -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->Yl s msg 152=Word dst -> (forall row,List.In row warm ->Yq row=dst ->YaS s hp row/\ YpV(Yq row)hp(array_keys(table_arrays_at row))(array_nodes(table_arrays_at row))(array_order(table_arrays_at row)) (Yc5(table_arrays_at row))(table_stride row)key(Yau row)) ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->exists top later,let more:=Yw6 parts hp top in w2n hp<=w2n top/\Yp2 hp parts records zones more records zones/\YcW t top dir more records zones/\ YBY t top more records zones msg/\List.Forall2(YaV t msg)message_access_rows later/\ Ydd t top owns later/\(forall b len a,owns b len ->YC b len a ->memory t a=memory s a) /\ (forall b len a,YeK s hp dir parts records zones b len ->YC b len a ->memory t a=memory s a) /\ (exists item arrays rest,warm=item::rest/\later=YdP item arrays::rest/\Yq item=dst/\ (YdP item arrays=item \/w2n hp<=w2n(array_keys arrays))).
Proof.
intros Dir A Max Bind Gr Unique Heat Msg Bounds Slot Strong M T K V Run.
pose proof(YeZ4 s hp parts records zones msg Heat warm Bind(fun r I=>proj1(proj1 Gr r I)))as Sep.
inversion Bind as[|spec item tail rest Fields Rest];subst.
destruct Fields as((_&S) &Bytes&_);change(Yl s msg 152=Word(Yq item))in S;change(Yau item=20)in Bytes;rewrite Slot in S;injection S as Addr.
assert(Ne:forall r,List.In r rest ->Yq item<>Yq r).
{ cbn[map]in Unique;apply List.NoDup_cons_iff in Unique as[NoDup RestUnique];intros r I E;apply NoDup;rewrite E;apply in_map;exact I. }
destruct(Strong item(or_introl eq_refl)(eq_sym Addr))as(TrI&Rq).
destruct(Yera s t hp owns item rest key value dir parts records zones ret M ltac:(congruence)K V Rq Ne Bounds Dir A Max TrI Gr Sep Run)as(top&arrays&Ptr&Al&Span&Origin&Final&Growth&New&Group&SepNew&ReadCells&Keep).
assert(WordFrame:forall b len a,owns b len ->YC b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(B:List.Forall2(YaV t msg)message_access_rows(YdP item arrays::rest)).
{ apply(YWq t msg _[]item rest arrays).
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(Bounds _ _ Msg);pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>WordFrame msg 176 a Msg))|exact Bind].
intros row[<-|[<-|[]]];vm_compute;discriminate. }
exists top,(YdP item arrays::rest);cbv zeta.
split;[lia|split;[exact Growth|split;[exact Final|split;[|exact(conj B(conj Group(conj WordFrame(conj ReadCells(ex_intro _ item(ex_intro _ arrays(ex_intro _ rest(conj eq_refl(conj eq_refl(conj(eq_sym Addr)Origin))))))))))]]]].
split;[exact(YZt hp _ _ _ _ _ _ _ _(proj1 Heat) (proj2(proj2(Bounds _ _ Msg)))Growth)|].
exists(YdP item arrays::rest);split;[exact B|intros r I;exact(conj(proj1(proj1 Group r I))(SepNew r I))].
Qed.
End QbL3.
Module QbL4.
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
Import QDs Qau Qa8 Qat Qae Qa0 Qdi QbC QaT Qbl QZ QQ QJ Qab QU QT QpS.
Open Scope N_scope.
Import QjQ QdB QFO.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAq QaQ QaK QaC QIz Q8H Qd6.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QYG QbL2 QcN QoK.
  Theorem YfpA {F}(s t:state 64 F)bs tx msg fence first dst key value ret(owns:word 64->N->Prop):owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->Y7 s bs tx msg fence first owns ->Yl s msg 152=Word dst -> (forall h target,Yn s h ->Ybi s h target ->Yq target=dst ->YaS s h target/\ YpV(Yq target)h(array_keys(table_arrays_at target))(array_nodes(table_arrays_at target))(array_order(table_arrays_at target)) (Yc5(table_arrays_at target))(table_stride target)key(Yau target)) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Y7 t bs tx msg fence first owns/\ (forall b len a,owns b len ->YC b len a ->memory t a=memory s a) /\ (exists hp top target arrays,Yn s hp/\Ybi s hp target/\Yn t top/\Yq target=dst/\ YaS t top(YdP target arrays) /\(YdP target arrays=target \/w2n hp<=w2n(array_keys arrays))).
Proof.
intros BsOwn TxOwn FenceOwn M(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Slot Strong ArgD Key Val Run.
set(spec:=Build_record_table 152 20 24 4).
assert(Member:List.In spec message_access_rows)by(left;reflexivity).
destruct(Ybq s msg _ _ spec Warm Member)as(pre&target&post&WarmEq& ((_&Dptr) &Dw&_)).
change(Yl s msg 152=Word(Yq target))in Dptr;change(Yau target=20)in Dw.
rewrite Slot in Dptr;injection Dptr as Di.
set(front:=(old++fresh)++pre).
assert(Eq:(old++fresh)++warm=front++target::post)by(unfold front;rewrite WarmEq;repeat rewrite<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as RdT.
destruct(Strong hp target Ptr RdT(eq_sym Di))as(Row0&Rq).
destruct(Yfp8 s t hp owns front target post key value ret M ltac:(congruence)Key Val ND Bounds Rq Ptr A Max Row0 Gr Run)as(top&arrays&P&Al&Span&Origin&Ready&Group&Keep).
assert(W:forall b len a,owns b len ->YC b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split;[|split;[exact W|exists hp,top,target,arrays;exact(conj Ptr(conj RdT(conj P(conj(eq_sym Di)(conj Ready Origin)))))]].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YDk s t ret M Run)as Gl.
exists top,old,fresh,(pre++YdP target arrays::post).
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(YWq t msg _ pre target post arrays);rewrite<-WarmEq.
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold YC;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*replace((old++fresh)++(pre++YdP target arrays::post))with(front++YdP target arrays::post)by(unfold front;repeat rewrite<-app_assoc;reflexivity).
split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
End QbL4.
Module QbL5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QHr QP1 Qau Qa8 Qat QlD QU QaD Qad Qae QOE QZ QQ QJ QcN Q6N QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qae Qad QQ Qaj Qab QJ QcN Qau Qat QqD QaD Qi7 QZ QU Qaa Qfk.
Import alignment.
Import Qaa.
Import words.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Import Parameters.
Import Qaj QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT QZ QU Qaj Qhf QaD QbY Qab Qau Qfw Qa8 Qbu QcN QaC QaK Qae Qaa Qbi Qat Qao Qb0 QP1 Qhv.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QN QU QaP QrB Qao.
Import Qaa QZ Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qaj Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 QaD Qc7 QKY Qhx Qeg Qgv Qoz QhS QaK QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import Qbu QKy QLG Qfw Qas QKF QEU QdB QDH Qat QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG QqD.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Import QJ QU Qad QbL Qkm QeL Qo3.
Import Qo7 QDD Qow QL7 QN Qbb QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import SiteTracker.
Import Qab QQ QaD.
Import Qit QSM Qaj QaP QaT QjN QCF QRz Qau Qae Qv8.
Import Qat QaK Qbs Qbi QaC QZ Qaa Qhv Qfk QcN Qb0 Qbu Qao.
Import ffi.
Import QaC QBs QZ QT QU Qb12 Qb14 Q8c Qaa Qc7 QaM QQ QaZ QJ QN Qae Qiz Qad QlD QcN QaK Qau Qab Qa8 Qat Qhv QbKw Qazs Q5B QbKx Qfk Qbi.
Import QP1 QDq QYG Qb2.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Theorem YfpB {F}(s t:state 64 F)child r hp a ret:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yl s child 168=Word(Yq r) ->Ya s(strlit "addr")a ->YaS s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yau r<=24 ->aligned 3 a ->w2n a+24<=w2n hp ->Yav(fun b len=>b=a/\len=24)r ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) -> (forall cell,w2n Yy<=w2n cell ->memory t cell=memory s cell) /\ (forall key,List.In key[strlit "bs";strlit "ts";Yag false] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key).
Proof.
intros M Ev Slot Ha Tr H Al Lim Bytes Aa Ka Ap Run.
destruct warm_address_facts as(Bd&Tset).
rewrite Bd in Run.
pose proof(fun Hf=>YaE _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u&Call&Rt).
destruct(call_none _ _ s u Call)as(b&ls&rt&v&z&En&Body&Eu).
destruct(Ydv s(strlit "htab_set")_ b ls rt _ _ _ 0%nat(strlit "t") (panLang.Load One(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 168)]))(proj1 M)En Tset eq_refl eq_refl)as(tab& -> &Etab&Ht).
destruct(Ydv s(strlit "htab_set")_ _ ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))(proj1 M)En Tset eq_refl eq_refl)as(kw&_&Ek&Hk).
destruct(Ydv s(strlit "htab_set")_ _ ls rt _ _ _ 2%nat(strlit "value")(panLang.Const(n2w 1))(proj1 M)En Tset eq_refl eq_refl)as(vw&_&_&Hv).
cbn[eval lookup_kvar]in Ek;unfold Ya in Ha;rewrite Ha in Ek;injection Ek as<-.
assert(Etr:tab=Yq r).
{ pose proof(YecJ s _ child 168 tab Ev Etab)as Sl;rewrite Slot in Sl;injection Sl as E0;exact(eq_sym E0). }
subst tab.
set(e2:=set_locals ls(dec_clock s))in*.
assert(Me2:mapped e2)by exact M.
assert(Tr2:YaS e2 hp r)by exact(Yij s e2 hp r eq_refl eq_refl eq_refl Tr).
assert(H2:Yn e2 hp)by exact H.
pose proof(Ygp(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl u t _ ltac:(rewrite Eu;exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)(proj1 M)))Rt)as Dt.
destruct(evaluate_invariants _ _ _ _ Body)as(Dz&_&Bz&_).
destruct(evaluate_invariants _ _ _ _ Rt)as(Dt' &_&Bt' &_).
assert(Mt:memory t=memory z)by(pose proof(f_equal fst Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Gt:globals t=globals z)by(pose proof(f_equal snd Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Dmt:memaddrs t=memaddrs s)by(rewrite Dt',Eu;exact Dz).
assert(Bmt:be t=be s)by(rewrite Bt',Eu;exact Bz).
split.
- intros cell Hc;rewrite Mt;exact(YM3 e2 z hp r a vw v(proj1 Tr2)H2 Lim Me2 Ht Hk Hv Body cell Hc).
- intros key In;rewrite Gt;exact(YDk e2 z v Me2 Body key In).
Qed.
  Theorem YfpC {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child key written second pa pb ret:let pair:=[auth_row written pa;auth_row second pb]in mapped s ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yvb s bs pl rows n bo arr tx log builder msg fence first child ->(exists v,Yl s child 168=Word v) ->Ya s(strlit "addr")key ->aligned 3 key -> (forall hp r,Yn s hp ->Yl s msg 152=Word(Yq r) ->Ybi s hp r ->w2n key+24<=w2n hp/\Yav(fun c k=>c=key/\k=24)r/\Yd6 s hp(YtM Ync written)pair/\ (forall row,List.In row pair ->Yav(YV row)r)) ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->exists hp stop moved,Yn s hp/\Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Yl s msg 152=Word(Yq moved) /\YaS t stop moved/\Yd6 t stop(YtM Ync written)pair/\ (forall row,List.In row pair ->Yav(YV row)moved) /\ Yvb t bs pl rows n bo arr tx log builder msg fence first child.
Proof.
intros pair M Fr Ev(G& (C1&C2) &L1&L2)(v&V168)Key Ak KeyFacts Run.
destruct G as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&Bsg&Tsg&Bl&Tr&W&Gr&ND&Bnd).
inversion W as[|? a ? tl RA Rest];subst;inversion Rest as[|? b ? e RB End];subst;inversion End;subst.
destruct RA as((Da&Sa) &Wa&Ta),RB as((Db&Sb) &Wb&Tb).
change(Yl s msg 152=Word(Yq a))in Sa;change(Yl s msg 160=Word(Yq b))in Sb.
assert(Ia:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Ib:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Nab:Yq a<>Yq b).
{ rewrite map_app in ND;apply NoDup_app_remove_l in ND;cbn in ND;inversion ND as[|? ? Na _];intros E;apply Na;left;exact(eq_sym E). }
destruct(proj1 Gr a Ia)as(Ra&ApO).
pose proof(conj Ra(Yf6J s msg 152 hp a L1 Sa Ra))as TrA.
destruct(proj1 Gr b Ib)as(Rb&_).
pose proof(conj Rb(Yf6J s msg 160 hp b L2 Sb Rb))as TrB.
assert(Slot:Yl s child 168=Word(Yq a)).
{ unfold Ybh,Y8 in C1;unfold Yl in*;rewrite V168,Sa in C1;cbn in C1;subst v;exact V168. }
assert(Wb24:Yau a<=24)by(rewrite Wa;vm_compute;discriminate).
destruct(KeyFacts hp a H Sa Ra)as(Kh&ApK&Gp&PAp).
destruct(Yfow s t child a hp key written second pa pb ret M Ev Slot Key TrA H Al Lim Wb24 Ak Kh ApK Gp PAp Run)as(stop&moved&Hs&Als&Sp&Ad&By&St&Tm&Gm&Pm&Xm&Keep&D&B).
destruct(YfpB s t child a hp key ret M Ev Slot Key TrA H Al Lim Wb24 Ak Kh ApK Run)as(Hi&Gn).
assert(High:forall off,off=168 \/off=176 ->memory t(child+n2w off)%w=memory s(child+n2w off)%w).
{ intros off Off;apply Hi;pose proof(proj1 Fr)as Lw;change(w2n Yy<=w2n child)in Lw;pose proof(proj1(proj2 Fr))as Up;change(w2n child+280<=2965299200)in Up.
rewrite Yo by(destruct Off as[-> | ->];change(dimword 64)with 18446744073709551616;lia);lia. }
set(owns:=YS bs pl rows n bo arr tx log builder fence first)in*.
assert(KeepB:forall b0 len x,88<=w2n b0 ->24<=len ->w2n b0+len<=w2n hp ->(forall c k,YV a c k ->YU b0 len c k) ->YC b0 len x ->memory t x=memory s x).
{ intros b0 len x L0 L24 Lh Sep C;apply(Keep b0 len x L0 L24 Lh);[|exact C].
intros b' n0 c k(-> & ->)Sg;exact(Sep c k Sg). }
destruct(YeaA s t bs pl rows n bo arr tx log builder msg fence first hp old fresh[a;b][]a moved stop Lay Gr(fun q m Q=>match Q with end)Ia Hs Als Sp(Gn _(or_introl eq_refl))(Gn _(or_intror(or_introl eq_refl)))D B KeepB Ad By St(proj1 Tm)Xm)as(RMt&_).
destruct(Bnd fence(w2n first-w2n fence)(or_intror(conj eq_refl eq_refl)))as(F88&F24&Fh).
assert(MsgKeep:forall off,(off=152 \/off=160) ->memory t(msg+n2w off)%w=memory s(msg+n2w off)%w).
{ intros off Off;apply(KeepB fence(w2n first-w2n fence));[exact F88|exact F24|exact Fh| |].
- intros c k Sg;exact(ApO fence(w2n first-w2n fence)c k(or_intror(conj eq_refl eq_refl))Sg).
- unfold YC;rewrite Yo by(pose proof(w2n_lt hp);destruct Off as[-> | ->];lia);destruct Off as[-> | ->];lia. }
assert(TrBt:YaS t stop b).
{ apply(truncate_row_mono t hp stop b);[|exact(proj1 Sp)].
apply(YeU s t hp b TrB D B).
intros c k x Sg Cx.
destruct(YcI s hp _ _ _ _(proj2(proj2(proj2 Rb)))(proj1 Rb)(proj1(proj2(proj2 Rb)))c k Sg)as(C88&C24&Ch).
apply(KeepB c k x C88 C24 Ch);[|exact Cx].
intros c' k' Sa';exact(proj2 Gr a b Ia Ib Nab c k c' k' Sg Sa'). }
exists hp,stop,moved;split;[exact H|split;[exact Hs|split;[exact Als|split;[exact Sp|split;[rewrite Ad;exact Sa|split;[exact Tm|split;[exact Gm|split;[exact Pm|]]]]]]]].
split;[exact RMt|split].
- unfold Ybh,Y8 in*;rewrite(High 168),(High 176),(MsgKeep 152),(MsgKeep 160)by auto;exact(conj C1 C2).
- split.
+exists stop,moved;split;[unfold Yl;rewrite(MsgKeep 152)by auto;rewrite Ad;exact Sa|exact Tm].
+exists stop,b;split;[unfold Yl;rewrite(MsgKeep 160)by auto;exact Sb|exact TrBt].
Qed.
End QbL5.
Module QbL6.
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
Import QDs Qau Qa8 Qat Qae Qa0 Qdi QaT Qbl QZ QQ QJ Qab QU QT QpS QjQ Ql5 QdB Qb2 QFO.
Import alignment.
Import QAq QaK QJa Qln Qe3 QIz QYG Q6w QwM Qd6 QeN QV3 Qg8 Qb3U QbKy Qkx QbKz QbL0 QbL1.
Import words alignment.
Import Qawa Qau Qa8 Qat Qel Ql5 QdB QD2 QFO QQ QT QJ QU Qae Q0X QaK QcN.
Import Parameters.
Import Qau QoL Qa8 Qat Qae QJ QZ Qab QQ QT QU QaP.
Import QAq QaK QIz Q8H Qd6 QYG QbL2 QcN QoK QbL3 QbL4 QRX Qln.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
  Theorem YfpD {F}(s t:state 64 F)(X:word 64->N->Prop)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first dst key value ret owns:YxB s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->YbI s msg ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Yl s msg 152=Word dst -> (forall h target,Yn s h ->Ybi s h target ->Yq target=dst ->YaS s h target/\ YpV(Yq target)h(array_keys(table_arrays_at target))(array_nodes(table_arrays_at target))(array_order(table_arrays_at target)) (Yc5(table_arrays_at target))(table_stride target)key(Yau target)) ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) -> (YxB t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X/\YbI t msg) /\ (forall b len a,owns b len ->YC b len a ->memory t a=memory s a) /\ (exists hp top target arrays,Yn s hp/\Ybi s hp target/\Yn t top/\Yq target=dst/\ YaS t top(YdP target arrays) /\(YdP target arrays=target \/w2n hp<=w2n(array_keys arrays))).
Proof.
intros(RunTables&Catalog)Index Bo To Fence Slot Strong M T K V Run.
destruct(YfpA s t bs tx msg fence first dst key value ret owns Bo To Fence M RunTables Slot Strong T K V Run)as(Final&Frame&Moved).
split;[|exact(conj Frame Moved)].
set(extra:=fun(top:word 64)parts records zones=>(YcL parts records zones packet bytes/\YBY t top parts records zones msg) /\ (forall b len,YeK t top dir parts records zones b len ->X b len)).
assert(After:YVS t bs pl rows n bo arr tx log buf cell dir floor packet bytes(fun h ps rs zs=>extra h ps rs zs/\YbI t msg)).
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(YDk s t ret M Run(Yag false)ltac:(cbn;tauto))as Global.
refine(Yfp3 s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Catalog Dom Byte Global _).
intros hp parts records zones old fresh index Hp Name Ready Safe Apart Block Dir Regions Tx Group Sep((Packet&Heat) &Cov).
destruct(Yfp7 s hp bs tx msg fence first old fresh index owns RunTables Hp Fence Index Name Ready Block Tx(fun r I=>proj1(proj1 Group r I)))as(Bounds&warm&Bind&Unique&Gr).
set(ext:=Yfp6 owns msg old fresh index)in*.
destruct RunTables as(h&os&fs&ws&H&A&Max&_);unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
destruct(Yfp9 s t hp dir parts records zones msg warm dst key value ret ext Dir A Max Bind Gr Unique Heat(or_intror(or_introl(conj eq_refl eq_refl)))Bounds Slot(fun row I=>Strong hp row Hp(proj1(proj1 Gr row I)))M T K V Run)as(top&later&Grow&Step&EndDir&Heated&BoundRows&NewGroup&Keep&ReadCells&ExD).
exists top,(Yw6 parts hp top),records,zones;split;[exact Grow|split;[exact Step|split;[exact EndDir|split]]].
- intros b len a Fields C;apply(Keep b len a);[|exact C].
destruct Fields as[(-> & ->)|[(-> & ->)|(r& [->|I] &Piece)]].
+now left.
+now left.
+right;right;now left.
+right;right;right;exists r;auto.
- split;[split;[exact(conj(proj1(YeZ1 s t hp top dir parts records zones _ _ _ packet bytes Dir Packet Step EndDir))Heated)|]|].
{ intros b0 l0 Piece;apply Cov;exact(YwP s t hp top dir parts(Yw6 parts hp top)records zones Dir(fun b1 l1 P1 a1 C1=>ReadCells b1 l1 a1 P1 C1)b0 l0 Piece). }
refine(Yen3 t msg top index later _ _ BoundRows(fun r I=>proj1(proj1 NewGroup r I))_).
+now rewrite Global.
+destruct Ready as(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Yf8 s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg;apply(Keep b len a);right;right;now left.
+intros b len Ix;split;[exact(proj1(Index hp index Hp Name Ready b len Ix))|].
intros r p bytes0 I Seg;exact(proj2(proj1 NewGroup r I)b len p bytes0(or_intror(or_intror(or_introl Ix)))Seg). }
destruct After as(h&ps&rs&zs&old&fresh&index&H&D&B&Tx&Group&Rdy&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heated&IX) &Gap).
split;[split;[exact Final|]|exact IX].
exists h,ps,rs,zs,old,fresh,index;do 17(split;[assumption|]);exact(conj Heated Gap).
Qed.
End QbL6.
Module QbL7.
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
Import QAq QaC QbU QJa Qln Qe3 QIz QYG.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qfr Qb4B QIz Qab QaT QU Qb7n Qj9 QcX.
Import SourceSemantics Parameters.
Import Qb3o Qb7o QVb Qcb QcY Qan Qah Qai QaV.
Theorem YfpE input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out block_lookup_tail s ->FLOOKUP(globals s)YaG=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->Ya s(strlit "addr")addr ->Yl s tx 16=Word aw ->YiE s aw addr ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns.
Proof.
intros owns D start Root At Nib lo L F I U P Init Arg Slot Row Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
apply(Yeya block_lookup_tail s s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw ret(path_mapped _ _ _ _ M Full)(reached_root _ _)Init Arg Slot Row);[|exact Run].
intros u v r W Inv E.
assert(K:FLOOKUP(globals u)YaG=Some(ValWord nib)).
{ rewrite(Ykv input ctxt s0 k out u _ D Root(reached_trans _ _ _ _ _ _ At W)), <-(Ykv input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(YaP _ _ _ _ W)as Time;rewrite Run,E in Time;cbn[snd]in Time.
exact(YeoV input ctxt s0 k u v lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib r D(reached_trans _ _ _ _ _ _ Full W)K L F I U P Inv E ltac:(lia)).
Qed.
End QbL7.
Module QbL8.
Import Qas.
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
Import QbC.
Import alignment.
Import Qfr QaC QaK Qas QbU QbC Qaub QzR QG Qab Qg8 Qag.
Local Abbreviation allocation:=(Yh1 false).
Import QoL Qb7e Qb3V QatJ.
Theorem YfpF {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YbI s msg ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->YbI t msg.
Proof.
intros owns M Base Root Low Before Hi Align KB Init Stable Run.
destruct(YeyK initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB Init Stable Run)as(Final&MsgWords&WarmWords).
destruct Init as((h&os&fs&ws&Ph&Al&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&More) &hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Rest).
unfold Yn in Ph,H;rewrite H in Ph;injection Ph as<-.
set(none:=fun(_:word 64)(_:N)=>False).
assert(Away:Yav(Yvf none buf)index)by(intros b k q n0[[]|B];apply Scratch;exact B).
assert(Range:forall b k,Yvf none buf b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n hp)by(intros b k[[]|(-> & ->)];unfold sourceBase in Low;lia).
destruct(YeBb initial s t hp index buf rv none M Base Root H Al ltac:(lia)Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)as(top&arrays&Ptr&A&Span&New&Kept&Origin&_).
assert(R:forall r,List.In r ws ->Ybi s hp r)by(intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yen5 s t msg hp top index(YdP index arrays)ws Stable H ltac:(lia)Name Ready _ New eq_refl Origin Warm _ R _).
- rewrite(Yap _ _(proj1 fill_preserves_builder_index)(allocation,s)(YJ _ _(proj1 M)_ _ Root)(proj2 fill_preserves_builder_index)_ _ Run);exact Name.
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom MsgWords)|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;destruct(R r I)as(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(Yma s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte(fun b k a=>WarmWords hp ws H Warm R r b k a I)).
Qed.
End QbL8.
Module QbL9.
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
Import QAq QaC QbU QJa Qln Qe3 QIz QYG.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qfr Qb4B Q5c QIz Qab QaT QU Qb7n Qj9 QcX.
Import SourceSemantics Parameters.
Import Qb7o QVb Qcb QcY Qan Qah Qai QaV Qg8 Qb6W Qb7q Qb7n Qb3m Q5c Qj9.
Theorem YfpG input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out block_lookup_tail s ->FLOOKUP(globals s)YaG=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YbI s msg ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->Ya s(strlit "addr")addr ->Yl s tx 16=Word aw ->YiE s aw addr ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YbI t msg.
Proof.
intros owns D start Root At Nib lo L F I U P Init Stable Low Hi Arg Slot Row Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(Yqn block_lookup_tail s s t addr ret(reached_root _ _) (proj1 Ms)Arg Run)as[Eq|(en&fin&before&last&rv&Mark&Entry&In&Exec&Next&_&Visit&RunW&Exit)].
- exact(YnT s t msg Eq Stable).
- assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
pose proof(Yr5 s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Init)as Te.
pose proof(Yeyc en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr rv Me Te(YnT s en msg Entry Stable)In Exec)as Se.
assert(SlotE:Yl en tx 16=Word aw)by(change(Yl(Yj en)tx 16=Word aw);now rewrite Entry).
assert(RowE:YiE en aw addr)by(change(YiE(Yj en)aw addr);rewrite Entry;exact Row).
destruct(YeyZ en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv Me Te In SlotE RowE Exec)as(Tf&_).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)YaG=Some(ValWord nib)).
{ rewrite(Ykv input ctxt s0 k out before _ D Root To),<-(Ykv input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
exact(YnT last t msg Exit(YeoD input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(reached_trans _ _ _ _ _ _ Root To)Nb L F I U P(Yr5 fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next Tf)Low Hi(YnT fin before msg Next Se)RunW ltac:(lia))).
Qed.
End QbL9.
Module QbLA.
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
Import QDs Qau Qa8 Qat Qa0 Qdi QaT Qbl QZ QQ QG QJ QY Qab Qac QU QT QpS.
Open Scope N_scope.
Import QjQ QdB QFO.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAq QaC QbU QJa Qln Qe3 QIz QYG.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qfr Qb4B Q5c QIz Qab QaT QU Qb7n Qj9 QcX.
Import SourceSemantics Parameters.
Import Qb7o QVb Qcb QcY Qan Qah Qai QaV Qb7q Qb7n Q5c Qj9 Qb7r Qb7s Q6G.
Theorem YfpH input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out block_lookup_tail s ->FLOOKUP(globals s)YaG=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->Ya s(strlit "addr")addr ->Yl s tx 16=Word aw ->YiE s aw addr ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yn8 s t tx/\forall b len a,owns b len ->YC b len a ->lo<=w2n a ->memory t a=memory s a.
Proof.
intros owns D start Root At Nib lo L F I U P Init Arg Slot Row Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(Yqn block_lookup_tail s s t addr ret(reached_root _ _) (proj1 Ms)Arg Run)as[Eq|(en&fin&before&last&rv&Mark&Entry&In&Exec&Next&_&Visit&RunW&Exit)].
- split;[split|].
+exact(f_equal(fun z=>Yl z tx 16)Eq).
+intros q Sq off O;exact(f_equal(fun z=>Yl z q off)Eq).
+intros b len a Own Cell Lo;exact(f_equal(fun z=>memory z a)Eq).
- assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
pose proof(Yr5 s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Init)as Te.
destruct(Yeye en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr rv Me Te In Exec)as((Aw&Fields) &MarkW).
assert(SlotE:Yl en tx 16=Word aw)by(change(Yl(Yj en)tx 16=Word aw);now rewrite Entry).
assert(RowE:YiE en aw addr)by(change(YiE(Yj en)aw addr);rewrite Entry;exact Row).
destruct(YeyZ en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv Me Te In SlotE RowE Exec)as(Tf&_).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)YaG=Some(ValWord nib)).
{ rewrite(Ykv input ctxt s0 k out before _ D Root To),<-(Ykv input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
destruct(Yeyd input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(reached_trans _ _ _ _ _ _ Root To)Nb L F I U P(Yr5 fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next Tf)RunW ltac:(lia))as((Bw&Later) &WitW).
assert(Bf:Yl before tx 16=Yl fin tx 16)by(exact(f_equal(fun z=>Yl z tx 16)Next)).
split;[split|].
+change(Yl(Yj t)tx 16=Yl(Yj s)tx 16);rewrite Exit,<-Entry;exact(eq_trans Bw(eq_trans Bf Aw)).
+intros q Sq off O;change(Yl(Yj t)q off=Yl(Yj s)q off);rewrite Exit,<-Entry.
assert(Se:Yl en tx 16=Word q)by(change(Yl(Yj en)tx 16=Word q);rewrite Entry;exact Sq).
exact(eq_trans(Later q(eq_trans Bf(eq_trans Aw Se))off O)(eq_trans(f_equal(fun z=>Yl z q off)Next)(Fields q Se off O))).
+intros b len a Own Cell Lo;change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
exact(eq_trans(WitW b len a Own Cell Lo)(eq_trans(f_equal(fun z=>memory z a)Next)(MarkW b len a Own Cell))).
Qed.
End QbLA.
Module QbLB.
Import Qas Qaa.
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
Import QQ QaX QG Qae.
Import SourceSemantics.
Import Qbl QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qaa Qhf QbY Qab Qau Qfw Qe6 QbO Qa8 Qat.
Import alignment.
Import QcP QbG QbC.
Import alignment.
Import QmV Qfr Qas Qbi QbC Qaub QzR QG Qaa Qab QaT Qcy QcA.
Theorem YfpI {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns rv:mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial(Yh1 false)s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->evaluate(Yh1 false,s)=(Some(panSem.Return rv),t) ->forall h r,Yn t h ->YaD t h r ->Yl t bs 72=Word(Yq r) ->exists hp,Yn s hp/\YaD s hp r/\Yl s bs 72=Word(Yq r).
Proof.
intros M Base Root Low Before Hi Align KB(Rt&hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Rest)Run.
destruct Rt as(h&os&fs&ws&Ph&Al&Max&BTx&Tx&Fence&After&Top&_).
unfold Yn in Ph,H;rewrite H in Ph;injection Ph as<-.
set(prefix:=w2n arr+128-88).
set(pinned:=fun b k=>YOg bs tx(old++fresh)b k \/(b=n2w 88/\k=prefix)).
assert(IdxEnd:w2n(Yq index)+88<=w2n hp)by(exact(proj2(Ydo s hp index _ _ Ready(or_introl(conj eq_refl eq_refl))))).
assert(Range:forall b k,Yvf pinned buf b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n hp).
{ intros b k[[[(-> & ->)|[(-> & ->)|(q&In&Seg)]]|(-> & ->)]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 G q In))as(L&W&Wide&Live);exact(YcI s hp _ _ _ _ Live L Wide b k Seg).
- unfold prefix;change(w2n(n2w 88:word 64))with 88;lia.
- unfold sourceBase in Low;lia. }
assert(Away:Yav(Yvf pinned buf)index)by(intros b k q m[[A|(-> & ->)]|A]Seg;[exact(Apart _ _ _ _ A Seg)|left;unfold prefix;change(w2n(n2w 88:word 64))with 88;pose proof(Ydo s hp index q m Ready Seg);lia|exact(Scratch _ _ _ _ A Seg)]).
destruct(YeBb initial s t hp index buf rv pinned M Base Root H Al ltac:(lia)Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)as(top&arrays&_&_&_&_&_&_&Words).
intros h r P R Slot.
assert(Member:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq s bs _ _ YaJ Bl Member)as(xs&q&ys&Eq&Bind&_).
assert(Q:List.In q old)by(rewrite Eq;apply in_elt);assert(InQ:List.In q(old++fresh))by(apply in_or_app;now left).
pose proof(Strong q InQ(or_introl Q))as Rq;pose proof(proj2 Bind)as S;change(Yl s bs 72=Word(Yq q))in S.
assert(Cell:Yl t bs 72=Yl s bs 72).
{ unfold Yl;apply(Words(n2w 88)(w2n bs+80-88));[left;left;auto|unfold YC;change(w2n(n2w 88:word 64))with 88;rewrite Yo by(pose proof(w2n_lt hp);lia);unfold sourceBase in Low;lia|rewrite Yo by(pose proof(w2n_lt hp);lia);left;lia]. }
assert(Id:Yq r=Yq q)by congruence.
assert(Seg:YV q(Yq q)88)by(left;auto).
assert(Pin:pinned(Yq q)88)by(left;right;right;exists q;auto).
destruct(Range _ _(or_introl Pin))as(_&_&End).
assert(Own:YdF(YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold YbC;cbn[builder_base YqX];right;right;right;right;left;split;[reflexivity|rewrite Yo by(pose proof(w2n_lt tx);lia);lia]. }
assert(Kp:forall off,List.In off[0;8;32;40;48;80] ->Yl t(Yq q)off=Yl s(Yq q)off).
{ intros off O;unfold Yl;apply(Words _ _ _ Pin);assert(off+8<=88)by(cbn in O;lia).
- unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- rewrite Yo by(pose proof(w2n_lt hp);lia);destruct(proj2(proj1 G q InQ)_ _ _ _ Own Seg);[right|left];lia. }
assert(D:YC6 t(Yq q)=YC6 s(Yq q))by(unfold YC6,YP0;repeat rewrite Kp by(cbn;tauto);reflexivity).
assert(E:r=q)by(rewrite<-(Yrq t h r(YaQ t h r R)),Id,D;exact(Yrq s hp q(YaQ s hp q Rq))).
subst r;exists hp;auto.
Qed.
End QbLB.
Module QbLC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ QG Qab Qac QT QJ QqP Qeg.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas QaC Qhx Qat Qau Qae Qa8 QaT QU QbU QaP.
Import lemmas.
Import Qb7O Qas.
Import alignment.
Import SourceSemantics Parameters.
Import Qag QEH Qb7P Qb7Q Qb7S Qb7R Qsx.
Import Qb7X Qaub Qb7f QzR Qg8 Qe6 QatJ QaP Qas QdB Qb7T QAN Qb2 Qb7U Qlt QES.
Local Abbreviation allocation:=(Yh1 false).
Theorem YfpJ {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(X:word 64->N->Prop)out:let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Y:=Yg3 s t X in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->X buf 64 ->(forall hp ix,Yn s hp ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq ix)) ->YaD s hp ix ->forall b len,YV ix b len ->X b len) ->YdZ s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YDJ X s dir out) ->YbI s msg ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->YdZ t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YDJ Y t dir out) /\ exists top ix,Yn t top/\YaD t top ix/\(forall b len,YV ix b len ->Y b len) /\FLOOKUP(globals t)(Yag false)=Some(ValWord(Yq ix)).
Proof.
intros owns Y M Base Root Low Before Hi Align KB Xb Cov Init Stable Run.
pose proof(YeyL initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB(Yed s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)Stable Run)as Final.
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&IXapart&Scratch&SI&Floor&Limit&Regions& (Heat&origin&registry&R&Group&Accounts&Private) &IX).
destruct Accounts as(_&Addr&AC);destruct(YKC s hp dir _ _ AC)as(ks&ns&ord&half&AT).
set(keep:=Yexv s hp dir registry R ks ns ord half parts records zones).
pose proof(proj2 Group)as(_&_&_&_&_&Hp&Al&Max).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof Runtime as(heap&os&fs&ws&P&_&_&BL&TL&MF&Fst&Limit0&_).
assert(heap=hp)by(unfold Yn in H,P;rewrite H in P;now injection P);subst heap.
destruct Regions as(Bs&Tx&Cell&Buf&Key).
assert(Bounds:forall b n0,Yvf keep buf b n0 ->88<=w2n b/\24<=n0/\w2n b+n0<=w2n hp).
{ intros b n0[Phys|(-> & ->)];[exact(Yexw X origin s hp dir registry R ks ns ord half parts records zones out Group AT Dir b n0 Phys)|unfold sourceBase in Low;lia]. }
assert(Apart:Yav(Yvf keep buf)ix).
{ intros b n0 c k[Phys|BufReg]Piece;[|exact(Scratch _ _ _ _ BufReg Piece)].
exact(Y6T X origin s hp dir registry R ks ns ord half parts records zones out c k Group AT Dir(Cov hp ix H Name Ready c k Piece)(SI c k Piece)b n0 Phys). }
destruct(YeBb initial s t hp ix buf rv keep M Base Root H Al ltac:(lia)Max Width Ready Apart Bounds Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)as(top&arrays&Hit&A&Grow&New&Kept&Origin&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Names:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(exact(Yap _ _(proj1 accounts_key_preserved)(allocation,s)(proj1 Ms)ltac:(vm_compute;reflexivity)_ _ Run)).
split.
- refine(Yexz X Y origin s t hp registry R out dir ks ns ord half parts records zones bs pl rows n bo arr tx log buf cell floor packet _ msg fence first owns Group Private Dir Addr Ms AT(ex_intro _ top(conj Hit(conj A Grow)))_ Dom Byte Names Final(fun top T=>Yey2 s t hp top X H T)).
intros b len a Phys Cell0;apply(Words b len a Phys Cell0).
pose proof(Y6T X origin s hp dir registry R ks ns ord half parts records zones out buf 64 Group AT Dir Xb Buf b len Phys)as Away.
unfold YC,YU in*;lia.
- exists top,(YdP ix arrays);refine(conj Hit(conj New(conj _ _)));[|rewrite(Yap _ _(proj1 fill_preserves_builder_index)(allocation,s)(proj1 Ms)(proj2 fill_preserves_builder_index)_ _ Run);exact Name].
exact(Yey3 s t hp top X ix(YdP ix arrays)H Hit New eq_refl Origin(Cov hp ix H Name Ready)).
Qed.
End QbLC.
Module QbLD.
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
Import QQ QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qhf Qag QbY Qab Qau Qfw Qa8.
Import alignment.
Import alignment.
Import Qb2 Qfr QaC Qas QbU QzR QG Qab Qg8 Qag.
Local Abbreviation allocation:=(Yh1 false).
Example allocation_record_names: (forallb(Qag.entry_ok(strlit "bs")YPt)(functions guestAst)=true/\keeps_key(strlit "bs")YPt allocation=true) /\ (forallb(Qag.entry_ok(strlit "ts")YPt)(functions guestAst)=true/\keeps_key(strlit "ts")YPt allocation=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qb7d QNh Qb5b.
Theorem YfpK {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YbI s msg ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->forall X,Yj5 s bs tx msg owns X ->Yj5 t bs tx msg owns X.
Proof.
intros owns M Base Root Low Before Hi Align KB Tables Sep Run X Cov.
destruct(YeyJ initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB Tables Sep Run)as(Words&_).
pose proof(proj1 Tables)as R;pose proof R as(hp&os&fs&ws&H&Rest).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yeto s t bs tx msg fence first hp hp owns X R H(N.le_refl _)Dom Byte Cov).
intros os0 fs0 ws0;exact(Words hp os0 fs0 ws0 H).
Qed.
End QbLD.
Module QbLE.
Import QBY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ QG Qab Qac QT QJ QqP Qeg.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas QaC Qhx Qat Qau Qcy Qae Qa8 Qaa QaT QU QbU QaP.
Import lemmas.
Import Qb7O Qas Qaa.
Import alignment.
Import SourceSemantics Parameters.
Import Qag QEH Qb7P Qb7Q Qb7S Qb7R Qsx.
Import Qb7X Qaub Qb7f QzR Qg8 Qe6 QatJ QaP Qas Qaa QcA QdB Qb7T QAN Qb2 Qlt.
Local Abbreviation allocation:=(Yh1 false).
Import QbLC QPu QCV Qb87 Qb88 Qbu QayC QkK QFx.
Theorem YfpL {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(X:word 64->N->Prop):let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Y:=Yg3 s t X in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->X buf 64 ->(forall hp ix,Yn s hp ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq ix)) ->YaD s hp ix ->forall b len,YV ix b len ->X b len) ->YdZ s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ymz X s dir packet) ->YbI s msg ->YOG s dir buf ->YzX s ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->YdZ t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ymz Y t dir packet) /\ YrI s t/\ YOG t dir buf/\YzX t/\Y8(memory t)tx 40=Y8(memory s)tx 40.
Proof.
intros owns Y M Base Root Low Before Hi Align KB Xb Cov Init Stable Span Pairs Run.
pose proof(Y98 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(proj1(YfpJ initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X packet M Base Root Low Before Hi Align KB Xb Cov PlainStorage Stable Run))as Next.
pose proof(YeyL initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB(Yed s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)Stable Run)as Final.
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&IXapart&Scratch&SI&Floor&Limit&Regions& (Heat& (origin&registry&R&Group&Accounts&Private) &item&Named&Width60&Ready60&Guard) &IX).
destruct Accounts as(_&Addr&AC);destruct(YKC s hp dir _ _ AC)as(ks&ns&ord&half&AT).
set(keep:=fun b len=>Yexv s hp dir registry R ks ns ord half parts records zones b len \/YV item b len \/ (b=tx/\len=72)).
pose proof(proj2 Group)as(_&_&_&_&_&Hp&Al&Max).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof Runtime as(heap&os&fs&ws&P&_&_&BL&TL&MF&Fst&Limit0&_).
assert(heap=hp)by(unfold Yn in H,P;rewrite H in P;now injection P);subst heap.
destruct Regions as(Bs&Tx&Cell&Buf&Key).
assert(Bounds:forall b n0,Yvf keep buf b n0 ->88<=w2n b/\24<=n0/\w2n b+n0<=w2n hp).
{ intros b n0[[Phys|[Seg|(-> & ->)]]|(-> & ->)];try(unfold sourceBase in Low;lia).
- exact(Yexw X origin s hp dir registry R ks ns ord half parts records zones packet Group AT Dir b n0 Phys).
- destruct Ready60 as(B0&W&Wide&Live);exact(YhM _ _ _ _ _ _ Live B0 Wide b n0 Seg). }
assert(Apart:Yav(Yvf keep buf)ix).
{ intros b n0 c k[[Phys|[Seg|TxSeg]]|BufReg]Piece;[|exact(Yez7 _ _(Pairs hp ix item H Name Named Ready Ready60)b n0 c k Seg Piece)|exact(IXapart _ _ _ _(or_intror(or_introl TxSeg))Piece)|exact(Scratch _ _ _ _ BufReg Piece)].
exact(Y6T X origin s hp dir registry R ks ns ord half parts records zones packet c k Group AT Dir(Cov hp ix H Name Ready c k Piece)(SI c k Piece)b n0 Phys). }
destruct(YeBb initial s t hp ix buf rv keep M Base Root H Al ltac:(lia)Max Width Ready Apart Bounds Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)as(top&arrays&Hit&A&Grow&New&Kept&Origin&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Names:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(exact(Yap _ _(proj1 accounts_key_preserved)(allocation,s)(proj1 Ms)ltac:(vm_compute;reflexivity)_ _ Run)).
assert(NamedT:FLOOKUP(globals t)(Yag true)=Some(ValWord(Yq item))).
{ rewrite(Yap _ _(proj1 storage_index_global_closed)(allocation,s)(proj1 Ms)ltac:(vm_compute;reflexivity)_ _ Run);exact Named. }
assert(Ret:YaD t top item).
{ pose proof(Span hp item H Named Ready60)as Slab;destruct Ready60 as(Base0&Wi&Wide&Live);split;[exact Base0|split;[exact Wi|split;[exact Wide|]]].
apply(Yf8 s t hp top _ _ _(table_lanes item)_ Live(proj1 Grow)Wi eq_refl Dom Byte).
intros b len a Seg C;apply(Words b len a(or_intror(or_introl Seg))C);specialize(Slab b len Seg);unfold YC in C;lia. }
split;[|split;[exact(Yez3 s t hp top item H Named Ready60 NamedT Ret)|split;[exact(Yeyu t dir buf top item NamedT Ret(Span hp item H Named Ready60))|split]]].
- refine(Yez6 t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns Y top parts records zones item Next _ NamedT Width60(conj Ret Guard)).
refine(Yp8 s t hp top dir parts parts records zones Dir Ms Dom Byte Hit(proj1 Grow)(or_introl eq_refl)Names _).
intros b len Piece a C;assert(Phys:Yexv s hp dir registry R ks ns ord half parts records zones b len)by(now right).
apply(Words b len a(or_introl Phys)C).
pose proof(Y6T X origin s hp dir registry R ks ns ord half parts records zones packet buf 64 Group AT Dir Xb Buf b len Phys);unfold YC,YU in*;lia.
- intros h ac st P0 Na Ns Ra Rs.
assert(st=item)by(apply(Ya9 t h top st item(YaQ t h st Rs)(YaQ t top item Ret));rewrite NamedT in Ns;now injection Ns).
assert(ac=YdP ix arrays).
{ apply(Ya9 t h top ac _(YaQ t h ac Ra)(YaQ t top _ New)).
assert(NamedA:FLOOKUP(globals t)(Yag false)=Some(ValWord(Yq ix)))by(rewrite(Yap _ _(proj1 fill_preserves_builder_index)(allocation,s)(proj1 Ms)(proj2 fill_preserves_builder_index)_ _ Run);exact Name).
rewrite NamedA in Na;now injection Na. }
subst st ac;exact(Yez8 s t hp top ix item _ Ready60 New eq_refl Origin(Pairs hp ix item H Name Named Ready Ready60)).
- unfold Y8;rewrite(Words tx 72 _(or_intror(or_intror(conj eq_refl eq_refl))));[reflexivity| |].
all:try unfold YC;rewrite Yo by(pose proof(w2n_lt fence);lia);lia.
Qed.
End QbLE.
Module QbLF.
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
Import QjQ QdB Qb2 QcA QFO.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAq QaC Qcy QcA QbU QJa Qln Qe3 QIz QYG.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qb4B Q5c QIz Qab QaT QU Qb7n Qj9 QcX.
Import SourceSemantics Parameters.
Import Qb7o Qcb QcY Qan Qah Qai QbL7 QKV.
Import alignment.
Import Qaw QAG QbLA QW0 QbLB QcA Qcy Q0x QbLC Qlt Qb7X QbL9 Qg8 Qb6W Qb7l QbLD QNh Qb8F QPu QCV Qb85 Qb8A QQF QBY Qbu QbLE.
Theorem YfpM input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret(X:word 64->N->Prop)prefix:let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(YqP false)s ->FLOOKUP(globals s)YaG=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix -> (forall h r,Yn s h ->YaD s h r ->Yl s bs 72=Word(Yq r) ->forall b len,YV r b len ->X b len) -> (forall h r,Yn s h ->YaD s h r ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq r)) ->forall b len,YV r b len ->X b len) ->YdZ s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ymz X s dir packet) ->YbI s msg ->Ya s(strlit "addr")addr ->Yl s tx 16=Word aw ->YiE s aw addr ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YOG s dir buf ->Ys4 s bs ->evaluate(YqP false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YrI s t/\YOG t dir buf/\Ys4 t bs/\Y8(memory t)tx 40=Y8(memory s)tx 40/\exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(Yj5 s bs tx msg owns X ->Yj5 t bs tx msg owns Y) /\YCl t bs Y/\YdZ t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ymz Y t dir packet).
Proof.
intros owns D start Root At Nib lo L F I U P Buf Old EndPrefix Block Index Init Stable Arg Slot Row KB Low Hi Align Span InitialSep Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(C:code s=Yi)by exact(YJ _ _(proj1 M)_ _ Full).
destruct(Ye5F false _ s s t addr buf ret C(reached_root _ _)Arg KB Run)as(g&m&a&z&v&G&En&Ga&Read&A&After&Key&Alloc&Exit&Cl&Time).
assert(Sg:Yl g tx 16=Word aw)by(change(Yl(Yj g)tx 16=Word aw);now rewrite En).
assert(Rg:YiE g aw addr)by(change(YiE(Yj g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)YaG=Some(ValWord nib))by(change(FLOOKUP(globals(Yj g))YaG=Some(ValWord nib));now rewrite En).
assert(SgT:=YJY s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X En Init).
assert(BlockG:forall h r,Yn g h ->YaD g h r ->Yl g bs 72=Word(Yq r) ->forall b len,YV r b len ->X b len).
{ intros hp r Hp R S;apply(Block hp r);[change(Yn(Yj g)hp)in Hp;now rewrite En in Hp|change(YaD(Yj g)hp r)in R;now rewrite En in R|change(Yl(Yj g)bs 72=Word(Yq r))in S;now rewrite En in S]. }
destruct(YezQ input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P Old EndPrefix BlockG SgT Ga Sg Rg(YezB s g dir buf En Span)(YM5 s g bs En InitialSep)Read ltac:(lia))as(OriginM&SpanM&SepM&WM&Y&Ext&Track&Origin&BlockM&Reg).
assert(IndexA:forall h r,Yn a h ->FLOOKUP(globals a)(Yag false)=Some(ValWord(Yq r)) ->YaD a h r ->forall b len,YV r b len ->Y b len).
{ intros h r P0 N0 R0 q len Piece;destruct(YBA s g a(YEq s g En)(YBA g m a Origin(YEq m a After))h r P0 R0 N0)as(h0&H0&Ready0&Name0).
apply Ext;exact(Index h0 r H0 Ready0 Name0 q len Piece). }
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n YG)with 2701132496 in L;unfold sourceBase;lia).
pose proof(YfpG input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P(Yed g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SgT) (YnT s g msg En Stable)Low Hi Ga Sg Rg Read ltac:(lia))as Sep.
pose proof(YJY m a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y After Reg)as RegA.
pose proof(YM5 m a bs After SepM)as SepA.
destruct(YfpL start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret Y M(Yac _ _ _ D)(reached_trans _ _ _ _ _ _ Full A)B Low Hi Align Key(Ext _ _ Buf)IndexA RegA(YnT m a msg After Sep)(YezB m a dir buf After SpanM)(proj1 SepA)Alloc)as(DoneI&OriginS&SpanZ&PairZ&WZ).
destruct(YfpJ start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret Y packet M(Yac _ _ _ D)(reached_trans _ _ _ _ _ _ Full A)B Low Hi Align Key(Ext _ _ Buf)IndexA(Y98 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RegA) (YnT m a msg After Sep)Alloc)as(Done&top&ix&Ptr&IxR&NewCover&IxName).
assert(SepZ:Ys4 z bs).
{ split;[exact PairZ|];intros h st r P0 N0 Rs Rr Eq.
destruct(YezP z bs tx msg fence first owns(proj1 DoneI))as(tab&Cell).
change(Yq r=theWord(Yl z bs 72))in Eq;rewrite Cell in Eq;cbn in Eq.
destruct(YfpI start a z bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns ret M(Yac _ _ _ D)(reached_trans _ _ _ _ _ _ Full A)B Low Hi Align Key(Yed a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RegA)Alloc h r P0 Rr ltac:(rewrite Eq;exact Cell))as(h0&H0&Ready0&B0).
destruct(OriginS h st P0 N0 Rs)as(h1&H1&St&SR).
unfold Yn in H0,H1;rewrite H0 in H1;injection H1 as<-.
apply(proj2 SepA h0 st r H0 St SR Ready0);change(Yq r=theWord(Yl a bs 72));now rewrite B0. }
split;[exact(YFV s g _(YDI s g En) (YFV g m _ OriginM(YFV m a _(YDI m a After) (YFV a z _ OriginS(YDI z t Exit)))))|].
split;[exact(YezB z t dir buf Exit SpanZ)|split;[exact(YM5 z t bs Exit SepZ)|split]].
{ change(Y8(memory(Yj t))tx 40=Y8(memory(Yj s))tx 40);rewrite Exit,<-En;change(Y8(memory z)tx 40=Y8(memory g)tx 40);rewrite WZ,<-WM;exact(f_equal(fun z=>Y8(memory z)tx 40)After). }
exists(Yg3 a z Y);split;[intros b len H;left;now apply Ext|]. split.
{ intros Cs;pose proof(YUo m a bs tx msg owns Y After(Track(YUo s g bs tx msg owns X En Cs)))as Ca.
pose proof(YfpK start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret M(Yac _ _ _ D)(reached_trans _ _ _ _ _ _ Full A)B Low Hi Align Key(Yr5 m a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ After(Yed m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)) (YnT m a msg After Sep)Alloc Y Ca)as Cz.
apply(YUo z t bs tx msg owns _ Exit).
exact(YeyW z bs tx msg owns Y(Yg3 a z Y)(fun b len Own=>or_introl Own)Cz). }
split;[|exact(YJY z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit DoneI)].
apply(YeyQ z t bs _ Exit);intros hp r H R[Field|Name]b0 len Piece.
- destruct(YfpI start a z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ret M(Yac _ _ _ D)(reached_trans _ _ _ _ _ _ Full A)B Low Hi Align Key(Yr5 m a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ After(Yed m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))Alloc hp r H R Field)as(h0&P0&R0&Field0).
left;exact(Yeyr m a bs Y After BlockM h0 r P0 R0 Field0 b0 len Piece).
- assert(E:r=ix)by(apply(Ya9 z hp top r ix(YaQ z hp r R)(YaQ z top ix IxR));rewrite IxName in Name;now injection Name).
subst r;exact(NewCover b0 len Piece).
Qed.
End QbLF.
Module QVU.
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
Import QDs Qau Qa8 Qat QaL Qae Qa0 Qdi QbC QaT Qbl QZ QQ QG QJ Qaf QY Qab Qac QU QT QN QpS.
Open Scope N_scope.
Import QjQ QdB Qb2 QFO.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAq QaK QaC QbU QJa Qln Qe3 QIz QYG.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qb4B QqS QIz Qab QaT QU Qb7n Qj9 QcX.
Import SourceSemantics Parameters.
Import Qb7o QVb Qcb QcY Qan Qah Qai QaV QbL7 QKV.
Import alignment.
Import Qaw QAG QbLA Q0x Qlt QbL9 Qg8 Qb7l Qb8F QPu QCV Qb85 Qb8A QQF QoL QbLF QlP Qcv Qj9 QsM Qhp QhG Qaub Qe6.
  Lemma YyS {F}(s t:state 64 F)hp r:Yj t=Yj s ->Ybi s hp r ->Ybi t hp r.
Proof.
intros E(L&W&Wide&Content).
assert(Dom:memaddrs t=memaddrs s)by(change(memaddrs(Yj t)=memaddrs(Yj s));now rewrite E).
assert(Be:be t=be s)by(change(be(Yj t)=be(Yj s));now rewrite E).
assert(Mem:memory t=memory s)by(change(memory(Yj t)=memory(Yj s));now rewrite E).
split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(Yma s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl Dom Be(fun _ _ c _ _=>f_equal(fun m=>m c)Mem)).
Qed.
Theorem YfpN input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret(X:word 64->N->Prop)prefix(K:word 64->N->Prop):let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(YqP false)s ->FLOOKUP(globals s)YaG=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix -> (forall h r,Yn s h ->YaD s h r ->Yl s bs 72=Word(Yq r) ->forall b len,YV r b len ->X b len) -> (forall h r,Yn s h ->YaD s h r ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq r)) ->forall b len,YV r b len ->X b len) ->YdZ s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ymz X s dir packet) ->YbI s msg ->Ya s(strlit "addr")addr ->Yl s tx 16=Word aw ->YiE s aw addr ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YOG s dir buf ->Ys4 s bs ->(forall h b len,Yn s h ->K b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h/\lo<=w2n b) -> (forall b len,K b len ->YU b len buf 64) -> (forall h r,Yn s h ->Ybi s h r ->Yl s bs 72=Word(Yq r) ->Yav K r) -> (forall h r,Yn s h ->YaD s h r ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq r)) ->Yav(Yvf K buf)r) ->evaluate(YqP false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ycd K s t.
Proof.
intros owns D start Root At Nib lo L F I U P Buf Old EndPrefix Block Index Init Stable Arg Slot Row KB Low Hi Align Span InitialSep KBd KBf K72 KAI Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(C:code s=Yi)by exact(YJ _ _(proj1 M)_ _ Full).
destruct(Ye5F false _ s s t addr buf ret C(reached_root _ _)Arg KB Run)as(g&m&a&z&v&G&En&Ga&Read&A&After&Key&Alloc&Exit&Cl&Time).
assert(Sg:Yl g tx 16=Word aw)by(change(Yl(Yj g)tx 16=Word aw);now rewrite En).
assert(Rg:YiE g aw addr)by(change(YiE(Yj g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)YaG=Some(ValWord nib))by(change(FLOOKUP(globals(Yj g))YaG=Some(ValWord nib));now rewrite En).
assert(SgT:=YJY s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X En Init).
assert(BlockG:forall h r,Yn g h ->YaD g h r ->Yl g bs 72=Word(Yq r) ->forall b len,YV r b len ->X b len).
{ intros hp r Hp R S;apply(Block hp r);[change(Yn(Yj g)hp)in Hp;now rewrite En in Hp|change(YaD(Yj g)hp r)in R;now rewrite En in R|change(Yl(Yj g)bs 72=Word(Yq r))in S;now rewrite En in S]. }
destruct(YezQ input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P Old EndPrefix BlockG SgT Ga Sg Rg(YezB s g dir buf En Span)(YM5 s g bs En InitialSep)Read ltac:(lia))as(OriginM&SpanM&SepM&WM&Y&Ext&Track&Origin&BlockM&Reg).
pose proof(proj1 Init)as(hs&os&fs&ws&Hs&Als&Ms&BsTx&TxF&FM&MF&FH&Bsg&Tsg&Bl&Tl&Wl&Gr&ND&OB).
destruct(Ybq s bs _ _ YaJ Bl ltac:(apply List.in_or_app;right;now left))as(xs&q&ys&Eq& (Slot72&_&_)).
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
pose proof(proj1(proj1 Gr q Iq))as Rq.
assert(G72:Yl s bs 72=Word(Yq q))by(exact(proj2 Slot72)).
pose proof(K72 hs q Hs Rq G72)as Kq.
assert(Lm:lower<=clock m)by lia.
assert(Hg:Yn g hs)by(change(Yn(Yj g)hs);rewrite En;exact Hs).
assert(Cg:code g=Yi)by(change(code(Yj g)=Yi);rewrite En;exact C).
destruct(Yh2(YTS false)g m(w2n hs)v Cg eq_refl eq_refl eq_refl(ex_intro _ hs(conj Hg(conj(N.le_refl _)Ms)))Read)as(hm&Hm&HmB).
assert(KeepM:Ycd K s m).
{ destruct(Yqn block_lookup_tail g g m addr v(reached_root _ _)Cg Ga Read)as[Fm|(en2&fin2&before&last2&rv2&Mk&Entry2&In2&Exec2&Next2&_&Visit2&RunW&Exit2)].
- intros b len c Kb Cc;change(memory(Yj m)c=memory s c);rewrite Fm;change(memory(Yj g)c=memory s c);rewrite En;reflexivity.
- assert(Ce2:code en2=Yi)by(change(code(Yj en2)=Yi);rewrite Entry2;exact Cg).
assert(Bs2:FLOOKUP(globals en2)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yj en2))(strlit "bs")=Some(ValWord bs));rewrite Entry2;change(FLOOKUP(globals(Yj g))(strlit "bs")=Some(ValWord bs));rewrite En;exact Bsg).
assert(Sl2:Yao en2 bs 72(Yq q))by(change(Yao(Yj en2)bs 72(Yq q));rewrite Entry2;change(Yao(Yj g)bs 72(Yq q));rewrite En;exact Slot72).
destruct(YpW en2 fin2 bs(Yq q)rv2 Ce2 Bs2 Sl2 Exec2)as(en3&fin3&v3&key3&Entry3&Exit3&_&T3&K3&V3&Body3).
assert(R3:Ybi en3 hs q)by(exact(YyS en2 en3 hs q Entry3(YyS g en2 hs q Entry2(YyS s g hs q En Rq)))).
assert(H3:Yn en3 hs)by(change(Yn(Yj en3)hs);rewrite Entry3;change(Yn(Yj en2)hs);rewrite Entry2;exact Hg).
assert(M3:mapped en3)by(change(mapped(Yj en3));rewrite Entry3;change(mapped(Yj en2));rewrite Entry2;change(mapped(Yj g));rewrite En;exact(path_mapped _ _ _ _ M Full)).
assert(Keep3:forall b len c,K b len ->YC b len c ->memory fin3 c=memory en3 c).
{ intros b len c Kb Cc;destruct(KBd hs b len Hs Kb)as(B1&B2&B3&_).
exact(Yla en3 fin3 hs q key3(n2w 1)v3 R3 H3 Ms M3 T3 K3 V3 Body3 b len c B1 B2 B3(proj1(YfK K q)Kq b len Kb)Cc). }
assert(He2:Yn en2 hs)by(change(Yn(Yj en2)hs);rewrite Entry2;exact Hg).
destruct(Yh2(Yh guestFn_record_pre_state_read)en2 fin2(w2n hs)rv2 Ce2 eq_refl eq_refl eq_refl(ex_intro _ hs(conj He2(conj(N.le_refl _)Ms)))Exec2)as(hb&Hf2&HbB).
assert(Hb:Yn before hb)by(change(Yn(Yj before)hb);rewrite Next2;exact Hf2).
assert(Cb:code before=Yi)by(exact(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Full(reached_trans _ _ _ _ _ _ G Visit2)))).
assert(ToB:reached QG.entry_call start after_block_read before)by(exact(reached_trans _ _ _ _ _ _ Full(reached_trans _ _ _ _ _ _ G Visit2))).
assert(NibB:FLOOKUP(globals before)YaG=Some(ValWord nib)).
{ rewrite(Ykv input ctxt s0 k out before _ D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ G Visit2))),<-(Ykv input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(YaP _ _ _ _ Visit2)as TimeW;change(evaluate(YTS false,g))with(evaluate(block_lookup_tail,g))in Read;rewrite Read,RunW in TimeW;cbn[snd]in TimeW.
assert(KeepW:forall b len c,K b len ->YC b len c ->memory last2 c=memory before c).
{ intros b len c Kb(C1&C2);destruct(KBd hs b len Hs Kb)as(B1&B2&B3&B4).
assert(Lo1:w2n nib+64<=w2n c/\w2n YG<=w2n c)by(unfold lo in B4;lia).
apply(YkG before last2 c v Cb);[|exact RunW].
exact(initialized_witness_word input ctxt s0 k before last2 hb nib c lower v D ToB Hb(proj2 HbB)ltac:(lia)NibB(proj1 Lo1)(proj2 Lo1)U P RunW ltac:(lia)). }
intros b len c Kb Cc.
change(memory(Yj m)c=memory s c);rewrite Exit2;change(memory last2 c=memory s c);rewrite(KeepW b len c Kb Cc).
change(memory(Yj before)c=memory s c);rewrite Next2;change(memory(Yj fin2)c=memory s c);rewrite Exit3;change(memory fin3 c=memory s c);rewrite(Keep3 b len c Kb Cc).
change(memory(Yj en3)c=memory s c);rewrite Entry3;change(memory(Yj en2)c=memory s c);rewrite Entry2;change(memory(Yj g)c=memory s c);rewrite En;reflexivity. }
destruct Reg as(RtM&hp2&parts&records&zones&old&fresh&ai&Ptr&Dir&B&T&G2&Strong&Sep&NameAI&WidthAI&StartAI&ReadyAI&_).
assert(hp2=hm)by(unfold Yn in Ptr,Hm;rewrite Hm in Ptr;now injection Ptr);subst hp2.
pose proof RtM as(hm' &_&_&_&Hm' &AlM&_).
assert(hm'=hm)by(unfold Yn in Hm',Hm;rewrite Hm in Hm';now injection Hm');subst hm'.
assert(OriginB:YNr s m)by(exact(YBA s g m(YEq s g En)Origin)).
destruct(OriginB hm ai Hm ReadyAI NameAI)as(h0&H0&R0&N0).
assert(h0=hs)by(unfold Yn in H0,Hs;rewrite Hs in H0;now injection H0);subst h0.
pose proof(KAI hs ai Hs R0 N0)as ApartAI.
assert(Ha:Yn a hm)by(change(Yn(Yj a)hm);rewrite After;exact Hm).
assert(RA:YaD a hm ai)by(change(YaD(Yj a)hm ai);rewrite After;exact ReadyAI).
assert(NA:FLOOKUP(globals a)(Yag false)=Some(ValWord(Yq ai)))by(change(FLOOKUP(globals(Yj a))(Yag false)=Some(ValWord(Yq ai)));rewrite After;exact NameAI).
assert(AlA:aligned 3 hm)by exact AlM.
assert(SB:sourceBase<=w2n hm)by(unfold lo in L;change(w2n YG)with 2701132496 in L;unfold sourceBase;lia).
assert(Bounds:forall b len,Yvf K buf b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hm).
{ intros b len[Kb|(-> & ->)];[destruct(KBd hs b len Hs Kb)as(B1&B2&B3&_);lia|unfold lo in L;change(w2n YG)with 2701132496 in L;lia]. }
destruct(YeBb start a z hm ai buf ret K M(Yac _ _ _ D)(reached_trans _ _ _ _ _ _ Full A)Ha AlA SB(proj2 HmB)WidthAI RA ApartAI Bounds Align ltac:(pose proof(w2n_lt tx);lia)Key NA Alloc)as(top&arrays&_&_&_&_&_&_&KeepZ).
intros b len c Kb Cc.
change(memory(Yj t)c=memory s c);rewrite Exit;change(memory z c=memory s c).
rewrite(KeepZ b len c Kb Cc);[|pose proof(KBf b len Kb)as Sa;destruct Cc;unfold YU in Sa;lia].
change(memory(Yj a)c=memory s c);rewrite After;change(memory m c=memory s c);exact(KeepM b len c Kb Cc).
Qed.
End QVU.
Module QbLG.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QP1 Qau Qa8 Qat QlD QU QaD Qad Qae QOE QZ QQ QJ QcN Qce Q6N QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae Qad QQ Qaj Qab QJ Q7B QcN Qau Qat QqD QaD Qi7 QZ QU Qfk Qdi Qbl.
Import alignment.
Import Qce Qay.
Import words.
Import QT QJ QaM Qc7 QU ProtectedGlobal.
Import Parameters.
Import Qaj QQ Qg4 QaX Qae Qad.
Import SourceSemantics.
Import Qfc Qbl Qce QeK QaT Qc8 QZ QU Qdn Qaj Qhf QaD QbY Qab Qay Qau Qfw Qe6 Qa0 Qa8 QcN QaK Qae Qat Qao Qcy QP1.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qaj Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 QaD Qc7 QKY Qhx Qyn QjA Qeg Qgv Qoz QhS QaK QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas Qay QKF QcX QEU Qe3 QdB QjQ QDH QeF QGh Qj9 Qat Qa0 Qbl QaT Qau QLw QaM Qg4 QaX Qfc Qce QeK Qc8 Qdn Qhf QbY Qe6 Qa8 Qdi QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QsR QjY QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 QHW Qfc Qh5 QmM Qhl Qj7 QnD Qh7 Ql0 Qnx Qoi Qoj QnE Qd6 Qpc QjC Qqz QsK Qzl Qyr QmQ QxW QGC QGP QGQ QGV QA8 QAv QzP.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG QqD.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qwo Qae QZ Qeg.
Import Classical.
Import QJ QU Qad QbL Qkm QeL Qo3.
Import Qo7 Qbl QDD Qow QL7 Qbb QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import SiteTracker.
Import Qab Qcy QAq QQ QaD.
Import QoK Qit QSM Qaj QaP QeK QaT Qc8 Qa0 QxW QjN QCF QRz Qau Qae Qv8.
Import Qat QaK QoL Qbs QZ Qfk QcN Qao.
Import ffi.
Import QBs Qc8 Qb12 Qb14 Q8c Qc7 QaM Qce Qiz QlD QjC Qfk QP1 Qas QDs Qa0 Qdi QaT Qbl QpS QjQ Qb2 QJa Qe3.
Import Q6w Qg8 QbKz QbL0 QbL1 Qawa QdB QD2 QFO Q0X Qau QoL Qa8 Qat Qae QJ QZ Qad Qab QQ QT QU QaP.
Import QAq QaK QIz Q8H Qd6 QYG QbL2 QcN QoK QbL3 QbL4 QRX Qlt Qln QbL6 Q7B Qcy Qr7 QVU.
Import pan_commonProps.
Import Qay Qe3 Qas QjQ Qcy Qau QoN Qe6 Qfw QaT QUn QaP Qce Qb2 QdB QZ QT QU Qit QQ Qab QJ QaK Qat Qae Qad Qbl Qdi Qa0 Qa8 Qln QBR QoL QNh.
Import QRX Qlt.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
    Theorem YfpO {F}(s t:state 64 F)(X:word 64->N->Prop)child r hp a ret bs pl rows n bo arr tx log buf cell dir floor packet(endp:word 64)msg fence first owns:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yl s child 168=Word(Yq r) ->Ya s(strlit "addr")a ->YaS s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yau r<=24 ->aligned 3 a ->w2n a+24<=w2n hp ->Yav(fun b len=>b=a/\len=24)r ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Yl s msg 152=Word(Yq r) ->YxB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n endp-w2n packet)msg fence first owns X ->YbI s msg ->Yj5 s bs tx msg owns X -> (forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq ix)) ->YaD s hp ix ->forall b n0,YV ix b n0 ->X b n0) ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->exists z:state 64 F,mapped z/\Yx t=Yx z/\memaddrs t=memaddrs z/\be t=be z/\ (YxB z bs pl rows n bo arr tx log buf cell dir floor packet(w2n endp-w2n packet)msg fence first owns X/\YbI z msg) /\ (forall b len a0,owns b len ->YC b len a0 ->memory z a0=memory s a0) /\ (exists h0 top target arrays,Yn s h0/\Ybi s h0 target/\Yn z top/\Yq target=Yq r/\ YaS z top(YdP target arrays) /\(YdP target arrays=target \/w2n h0<=w2n(array_keys arrays))).
Proof.
intros M Ev Slot Ha Tr H Al Lim Bytes Aa Ka Ap Run S152 Scan Ix Cov IxCov Bo To Fo.
destruct warm_address_facts as(Bd&Tset).
rewrite Bd in Run.
pose proof(fun Hf=>YaE _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u&Call&Rt).
destruct(call_none _ _ s u Call)as(b&ls&rt&v&z&En&Body&Eu).
destruct(Ydv s(strlit "htab_set")_ b ls rt _ _ _ 0%nat(strlit "t") (panLang.Load One(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 168)]))(proj1 M)En Tset eq_refl eq_refl)as(tab& -> &Etab&Ht).
destruct(Ydv s(strlit "htab_set")_ _ ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))(proj1 M)En Tset eq_refl eq_refl)as(kw&_&Ek&Hk).
destruct(Ydv s(strlit "htab_set")_ _ ls rt _ _ _ 2%nat(strlit "value")(panLang.Const(n2w 1))(proj1 M)En Tset eq_refl eq_refl)as(vw&_&_&Hv).
cbn[eval lookup_kvar]in Ek;unfold Ya in Ha;rewrite Ha in Ek;injection Ek as<-.
assert(Etr:tab=Yq r).
{ pose proof(YecJ s _ child 168 tab Ev Etab)as Sl;rewrite Slot in Sl;injection Sl as E0;exact(eq_sym E0). }
subst tab.
set(e2:=set_locals ls(dec_clock s))in*.
assert(Me2:mapped e2)by exact M.
assert(Tr2:YaS e2 hp r)by exact(Yij s e2 hp r eq_refl eq_refl eq_refl Tr).
assert(H2:Yn e2 hp)by exact H.
pose proof(Ygp(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl u t _ ltac:(rewrite Eu;exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)(proj1 M)))Rt)as Dt.
destruct(evaluate_invariants _ _ _ _ Body)as(Dz&_&Bz&_).
destruct(evaluate_invariants _ _ _ _ Rt)as(Dt' &_&Bt' &_).
assert(Mt:memory t=memory z)by(pose proof(f_equal fst Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Gt:globals t=globals z)by(pose proof(f_equal snd Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Dmt:memaddrs t=memaddrs s)by(rewrite Dt',Eu;exact Dz).
assert(Bmt:be t=be s)by(rewrite Bt',Eu;exact Bz).
assert(Strong:forall h target,Yn e2 h ->Ybi e2 h target ->Yq target=Yq r ->YaS e2 h target/\YpV(Yq target)h(array_keys(table_arrays_at target))(array_nodes(table_arrays_at target)) (array_order(table_arrays_at target))(Yc5(table_arrays_at target))(table_stride target)a(Yau target)).
{ intros h target Hh Rt0 Ad.
assert(Eh:h=hp)by(unfold Yn in Hh,H2;rewrite H2 in Hh;injection Hh as ->;reflexivity);subst h.
assert(Et:target=r)by exact(eq_sym(Ya9 e2 hp hp r target(proj1 Tr2)Rt0(eq_sym Ad)));subst target.
split;[exact Tr2|exact(YecI hp r a 3 Aa ltac:(cbn;lia)ltac:(cbn;lia)Ap)]. }
destruct(Yzi s e2 bs pl rows n bo arr tx log buf cell dir floor packet(w2n endp-w2n packet)msg fence first owns M eq_refl eq_refl eq_refl eq_refl Fo(conj(Yed s bs pl rows n bo arr tx log buf cell dir floor packet(w2n endp-w2n packet)msg fence first owns _ Scan)Ix))as(_&Ix2).
pose proof(Yewk s e2 bs pl rows n bo arr tx log buf cell dir floor packet endp msg fence first hp hp owns X M Scan H H2 Al(conj(N.le_refl _)Lim)Cov IxCov(fun k _=>eq_refl)eq_refl eq_refl(fun b0 n0 a0 _ _=>eq_refl))as Scan2.
destruct(YfpD e2 z X bs pl rows n bo arr tx log buf cell dir floor packet(w2n endp-w2n packet)msg fence first(Yq r)a vw v owns Scan2 Ix2 Bo To Fo S152 Strong Me2 Ht Hk Hv Body)as(ScIx&Frame&Moved).
exists z;split;[exact(conj(eq_trans(evaluate_code_invariant _ _ _ _ Body)(proj1 M))(eq_trans Dz(proj2 M)))|].
split;[unfold Yx;rewrite Mt,Gt;reflexivity|split;[exact(eq_trans Dmt(eq_sym Dz))|split;[exact(eq_trans Bmt(eq_sym Bz))|]]].
split;[exact ScIx|split;[exact Frame|]].
destruct Moved as(h0&top&target&arrays&Hh0&Rd0&Ht0&At0&Tt0&Or0).
exists h0,top,target,arrays;split;[exact Hh0|split;[exact(YyS e2 s h0 target eq_refl Rd0)|split;[exact Ht0|split;[exact At0|split;[exact Tt0|exact Or0]]]]].
Qed.
End QbLG.
Module QbLH.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qa8 Qat QlD Qae QZ QJ Q6N QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae Qab QJ Qau Qat Qi7 QZ Qaa Qdi Qbl.
Import alignment.
Import Qaa.
Import words.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import Qg4 QaX Qae.
Import SourceSemantics.
Import Qbl QaT QZ Qhf QbY Qab Qau Qfw Qa0 Qa8 Qbh QaC QaK Qae Qaa Qbi Qat Qao Qcy.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qaa QZ Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs ProtectedGlobal Qae.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhS QaK QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH Qat Qa0 Qbl QaT Qbh Qau QLw QaM Qg4 QaX Qhf QbY Qa8 Qdi QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QsR QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Import QJ QbL Qkm QeL Qo3.
Import Qo7 Qbl QDD Qow QL7 Qbb QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import SiteTracker.
Import Qab Qcy Qbh.
Import Qit QSM QaP QaT Qa0 QjN QCF QRz Qau Qae Qv8.
Import Qat QaK Qbs Qbi QaC QZ Qaa Qao.
Import ffi.
Import QBs Qb12 Qb15 Qb14 Qb1J Q8c Qc7 QaM Qiz QlD Qas Qaa Qa0 Qbh Qdi QaT Qbl Qb2.
Import QdB Qau Qa8 Qbi Qat Qae QJ QZ Qab QT QaP.
Import QaK QaC QcA QRX Qln Qcy.
Import pan_commonProps.
Import Qas Qfw Qb2 QaC QT Qit Qab.
Import Qln QBR.
Import QdB QaK Qbi QaT Qa0 Qbh Qcy Qae QaP Qat QZ QcA QNh Qdi Qbl QUi Qaa.
Import SiteTracker ProtectedGlobal QlD QJ Qa8 Qau.
Import Q0d QRX.
Open Scope N_scope.
  Lemma YfpP {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(X Y:word 64->N->Prop):YxB s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->(forall b len,X b len ->Y b len) ->YxB s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns Y.
Proof.
intros(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat0&DirCover) &IX)Sub.
split;[exact Tables|exists h0,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|intros b len P;exact(Sub b len(DirCover b len P))]|exact IX].
Qed.
Import Qdi Qbl Qcy Qbi QUi.
  Lemma YfpQ {F}(s z:state 64 F)(bs tx msg fence first:word 64)(owns X:word 64->N->Prop)(hp:word 64)old fresh warm target moved(top:word 64):Yn s hp ->List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->List.Forall2(YaV s msg)message_access_rows warm ->Ydd s hp owns((old++fresh)++warm) ->Yj5 s bs tx msg owns X ->w2n bs+80<=w2n hp ->w2n tx+72<=w2n hp ->w2n fence<=w2n msg ->w2n msg+176<=w2n first ->w2n first<=w2n hp ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) -> (forall b len a,owns b len ->YC b len a ->memory z a=memory s a) ->List.In target((old++fresh)++warm) ->Yn z top ->Ybi z top moved ->Yq moved=Yq target -> (forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->Yav(fun c k=>c=base/\k=bytes)target ->YC base bytes cell ->memory z cell=memory s cell) ->Yj5 z bs tx msg owns(fun b len=>X b len \/YV moved b len).
Proof.
intros Hp B T W G Cover Bsh Txh FM MF Fh Ob Ot Of Frame It Ht Rm Am Keep.
pose proof(w2n_lt hp)as HL.
apply(YeyV s z bs tx msg owns hp old fresh warm X _ Hp B T W G Cover(fun b len P=>or_introl P)).
- intros spec I.
assert(Off:record_offset spec+8<=80)by(apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity]).
unfold Yl;apply(Frame bs 80 _ Ob);unfold YC;rewrite Yo by lia;lia.
- intros spec I.
assert(Off:record_offset spec+8<=72)by(unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity||(vm_compute;discriminate)).
unfold Yl;apply(Frame tx 72 _ Ot);unfold YC;rewrite Yo by lia;lia.
- intros spec[<-|[<-|[]]];unfold Yl;apply(Frame fence(w2n first-w2n fence)_ Of);unfold YC;change(record_offset _)with 152||change(record_offset _)with 160;rewrite Yo by lia;lia.
- intros r q top' Ir Ht' Rq Aq.
destruct(classic(Yq r=Yq target))as[E|NE].
+right;assert(Eq:q=moved).
{ unfold Yn in Ht,Ht';rewrite Ht in Ht';injection Ht' as<-.
exact(Ya9 z top top q moved Rq Rm(eq_trans Aq(eq_trans E(eq_sym Am)))). }
subst q;intros b len S;right;exact S.
+left;destruct(proj1 G r Ir)as((Base&Wd&Wide&Rep) &_).
apply(YG8 s z hp top' r q(conj Base(conj Wd(conj Wide Rep)))Rq Aq).
intros a C;destruct(YcI s hp _ _ _ _ Rep Base Wide(Yq r)88(or_introl(conj eq_refl eq_refl)))as(H88&_&Hh).
apply(Keep(Yq r)88 a H88 ltac:(lia)Hh);[|exact C].
intros b' n' c k(-> & ->)Sg.
exact(proj2 G target r It Ir(fun E=>NE(eq_sym E))(Yq r)88 c k(or_introl(conj eq_refl eq_refl))Sg).
Qed.
Import QcA.
  Lemma YfpR {F}(s z:state 64 F)(hp top:word 64)ix0 moved(X:word 64->N->Prop):Yn s hp ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq ix0)) ->YaD s hp ix0 -> (forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq ix)) ->YaD s hp ix ->forall b n,YV ix b n ->X b n) ->FLOOKUP(globals z)(Yag false)=FLOOKUP(globals s)(Yag false) ->YRj s z(Yq ix0) ->Yn z top ->forall ix,FLOOKUP(globals z)(Yag false)=Some(ValWord(Yq ix)) ->YaD z top ix ->forall b n,YV ix b n ->X b n \/YV moved b n.
Proof.
intros H G0 R0 IxCov Gz Hd Ht ix Gix Rix b n Sg.
rewrite Gz,G0 in Gix;injection Gix as Ea.
assert(E:ix=ix0)by exact(YG8 s z hp top ix0 ix(YaQ s hp ix0 R0)(YaQ z top ix Rix)(eq_sym Ea)Hd).
subst ix;left;exact(IxCov ix0 G0 R0 b n Sg).
Qed.
Import Qau.
  End QbLH.
Module QbLI.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHr QP1 QdQ Qau Qa8 QlD QU Qad Qae QOE QQ QJ Qi7 QaU Q6N QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsM Qjq QaK Qab QN QJ Qyk QbEb.
Import alist.
Definition YfpS {F}(en:state 64 F)written second:=forall hp a b,Yn en hp ->Yd6 en hp(YtM Ync written) [auth_row written a;auth_row second b] ->exists dest,Ya en(strlit "t")(Yq dest) /\ Ybi en hp dest/\ forall row,List.In row[auth_row written a;auth_row second b] ->Yav(YV row)dest.
Theorem YfpT {F}(s t:state 64 F)xs body ls rt out written second hp a b:mapped s ->w2n written<=w2n second ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yd6 s hp(YtM Ync written)[auth_row written a;auth_row second b] ->QJ.entry_call s(strlit "htab_set")xs body ls rt ->YfpS(set_locals ls(dec_clock s))written second ->evaluate(body,set_locals ls(dec_clock s))=(out,t) ->Yah out ->exists top,Yn t top/\aligned 3 top/\w2n top<=w2n Yy/\ Yd6 t top(YtM Ync written)[auth_row written a;auth_row second b].
Proof.
intros M Order H A Cap Group Enter Layout Run Good.
pose proof Enter as(vs&Av&_).
destruct warm_address_facts as(_&Fn).
destruct(QbEb.entry3 s _ _ _ _ _ _ vs body ls rt(proj1 M)Fn Av Enter)as(tab&key&val& -> & -> &Loc).
set(e:=set_locals ls(dec_clock s))in*.
destruct(YcO9 e t out(proj1 M)Run Good)as(rv& ->).
assert(Gr:Yd6 e hp(YtM Ync written)[auth_row written a;auth_row second b]).
{ apply(Yyc s e hp hp _ _ Group ltac:(lia)eq_refl eq_refl);reflexivity. }
destruct(Layout hp a b H Gr)as(dest&T&Ready&Peers).
assert(K:Ya e(strlit "key")key)by(unfold e,Ya;rewrite Loc;reflexivity).
assert(V:Ya e(strlit "value")val)by(unfold e,Ya;rewrite Loc;reflexivity).
destruct(YHF(w2n hp)e t _ M(ex_intro _ hp(conj H(conj(N.le_refl _)Cap)))Run Logic.I)as(top&Pt&Size).
destruct(Y0L e t _ M(ex_intro _ hp(conj H A))Run Logic.I)as(h&P&Al);rewrite Pt in P;injection P as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exists top;split;[exact Pt|split;[exact Al|split;[exact(proj2 Size)|]]].
apply(Yyc e t hp top _ _ Gr(proj1 Size)D B).
intros row base n cell I Seg Inside;destruct(proj1(proj1 Gr row I))as(Base&Width&Wide&Contents).
destruct(YhM e hp _ _ _ _ Contents Base Wide base n Seg)as(L&Len&Hi).
assert(Apart:Yav(fun c k=>c=base/\k=n)dest)by(intros c k x m(-> & ->)Part;exact(Peers row I _ _ _ _ Seg Part)).
exact(Yla e t hp dest key val rv Ready H Cap M T K V Run base n cell L Len Hi(proj1(YfK _ _)Apart base n(conj eq_refl eq_refl))Inside).
Qed.
Theorem YfpU {F}(s t:state 64 F)xs body ls rt out written second:mapped s ->w2n written<=w2n second ->YiY s written second ->QJ.entry_call s(strlit "htab_set")xs body ls rt ->YfpS(set_locals ls(dec_clock s))written second ->evaluate(body,set_locals ls(dec_clock s))=(out,t) ->Yah out ->YiY t written second.
Proof.
intros M Order(hp&a&b&H&A&Cap&Gr)Ent Layout E Good.
destruct(YfpT s t xs body ls rt out written second hp a b M Order H A Cap Gr Ent Layout E Good)as(top&Pt&Al&Size&Rows);exists top,a,b;auto.
Qed.
End QbLI.
Module QbLJ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QxB QOE Qbc Qae QnJ QJ SiteTracker QeL Qav Qcf QFg Q8c QQ QT.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QHr QlD Qau Qa8.
Import QbJ9 QfZ Qdu Qab QF5 QpN QbJf QbLI QbIM Qb46 QBg Qod QaU Q6N.
Definition account_query f:=existsb(fun k=>bool_decide(f=strlit k))["account_exists";"validate_authorization_checks";"get_pre_state_account";"get_account"].
Definition YfpV f:=bool_decide(f=strlit "htab_set") ||bool_decide(f=strlit "get_code") ||bool_decide(f=strlit "ws_get_account_optional").
Definition YfpW f:=arithmetic_reader 8 f||bool_decide(f=strlit "acct_empty")||YfpV f.
Fixpoint query_check(depth:nat)f:bool:=match depth with|O=>YfpW f|S d=>YfpW f||Ye8 Yme(query_check d)(bodyof f)end.
Example YfpX:forallb(query_check 5)(map strlit["account_exists";"validate_authorization_checks";"get_pre_state_account";"get_account"])=true.
Proof. vm_compute;reflexivity. Qed.
Definition YfpY {F} root(en:state 64 F)written second:= (forall u,reached root en(Yh guestFn_htab_set)u ->YfpS u written second) /\ (forall u hp a b,reached root en(Yh guestFn_get_code)u ->Yn u hp ->Yd6 u hp(YtM Ync written)[auth_row written a;auth_row second b] ->Yfl0 u written second a b) /\ (forall u t hp cell out,reached root en YwJ u ->YiY u written second ->Yn u hp ->w2n written<=w2n cell ->w2n cell+8<=w2n hp ->evaluate(YwJ,u)=(out,t) ->Yah out ->memory t cell=memory u cell).
Lemma YfpZ:bodyof(strlit "acct_empty")=Yh guestFn_acct_empty.
Proof. vm_compute;reflexivity. Qed.
Lemma Yfpa:bodyof(strlit "htab_set")=Yh guestFn_htab_set.
Proof. vm_compute;reflexivity. Qed.
Lemma Yfpb:bodyof(strlit "get_code")=Yh guestFn_get_code.
Proof. vm_compute;reflexivity. Qed.
Lemma Yfpc:bodyof(strlit "ws_get_account_optional")=Yh guestFn_ws_get_account_optional.
Proof. vm_compute;reflexivity. Qed.
Lemma Yfpd {F}(e t:state 64 F)written second r:mapped e ->w2n written<=w2n second ->YiY e written second ->evaluate(Yh guestFn_acct_empty,e)=(r,t) ->Yah r ->YiY t written second.
Proof.
intros Me Order Pe Run Good;destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- pose proof Pe as(hp&a&d&H&A&Cap&_);destruct(Y3w(w2n hp)e t _ Me(ex_intro _ hp(conj H(conj(N.le_refl _)Cap)))Run Logic.I)as(top&Pt&Size);destruct(Y3v e t _ Me(ex_intro _ hp(conj H A))Run Logic.I)as(h&Ph&Al);rewrite Pt in Ph;injection Ph as<-;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Bt&_);exact(Yvt e t written second hp top Pe H Pt Al Size Dom Bt(fun a _ Hi=>YYf e t hp rv Me H Cap Run a ltac:(lia))Order).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YcDM(strlit "EvmErr")err(Yh guestFn_acct_empty,e)t Run)as(label&ex&v&At& -> &_).
pose proof(YaU Y8N YpA dispatch_nonfee_closed(Yh guestFn_acct_empty)e(Raise(strlit "EvmErr")ex)v(proj1 Me)ltac:(vm_compute;reflexivity)At)as Bad;discriminate Bad.
Qed.
Lemma Yfpe {F}(e t:state 64 F)written second r:mapped e ->w2n written<=w2n second ->YiY e written second -> (forall hp a d,Yn e hp ->Yd6 e hp(YtM Ync written)[auth_row written a;auth_row second d] ->Yfl0 e written second a d) ->evaluate(Yh guestFn_get_code,e)=(r,t) ->Yah r ->YiY t written second.
Proof.
intros Me Order Pe Codes Run Good;destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- destruct Pe as(hp&a&d&H&A&Cap&Gr).
exact(Yfl2 e t hp written second a d rv Me Order H A Cap Gr(Codes hp a d H Gr)Run).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YcDM(strlit "EvmErr")err(Yh guestFn_get_code,e)t Run)as(label&ex&v&At& -> &_).
pose proof(YaU Y8N YpA dispatch_nonfee_closed(Yh guestFn_get_code)e(Raise(strlit "EvmErr")ex)v(proj1 Me)ltac:(vm_compute;reflexivity)At)as Bad;discriminate Bad.
Qed.
End QbLJ.
Module QbLK.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHr Qau Qa8 QlD QU Qae QOE QJ Qi7 Q6N Qav QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qab QN QJ Qaf.
Import alist.
Import QbLI QbLJ QjA QcC Qlo Qhx Qdp QbJ6 QaQ Qa0 Qbl Qaxa QaT QU Qcf Qaq.
Definition Yfpf:=[block_reads;Qhx.Ytp;transaction_code].
Definition Yfpg(p:prog 64):=match p with|Call _ f args|DecCall _ _ f args _=>YJr f&&negb(existsb(fun k=>YcO0 k args)Yfpf) |_=>false end.
Definition Yfph:=map strlit["account_exists";"validate_authorization_checks";"get_pre_state_account";"get_account"].
Definition Yfpi:=Eval vm_compute in grow_preparation 14 Yfph.
Definition Yfpj f:=existsb(fun k=>bool_decide(f=k))Yfpi.
Definition Yfpk f:=excludes_site Yfpg Yfpj(bodyof f) &&excludes_site(Yip YGt(fun _=>false))(fun _=>true)(bodyof f) &&negb(YGt(bodyof f)).
Example query_origin_quote:forallb(YaF Yfpg Yfpj)(functions guestAst)=true/\ forallb Yfpk Yfph=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yfpl {F} f(en v:state 64 F):account_query f=true ->code en=Yi ->reached(bodyof f)en(Yh guestFn_htab_set)v ->exists field holder tab key,List.In field Yfpf/\YEX v field holder tab key.
Proof.
intros Q C At;unfold account_query in Q;apply existsb_exists in Q as(k&K&Eq);apply bool_decide_spec in Eq;subst f.
assert(In:List.In(strlit k)Yfph)by(now apply in_map).
pose proof(proj1(forallb_forall _ _)(proj2 query_origin_quote)_ In)as Checks.
unfold Yfpk in Checks;repeat rewrite Bool.andb_true_iff in Checks;destruct Checks as((Exclude&NoParents) &Off).
apply Bool.negb_true_iff in Off.
destruct setter_incoming_checked as(Decl&Parents).
destruct(Ygi YGt(fun _=>false)YJr Decl Parents(bodyof(strlit k))en v(Yh guestFn_htab_set)C NoParents Off At eq_refl)as(site&x&V&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(YaU _ _(proj1 query_origin_quote)_ _ _ _ C Exclude V)as Good.
assert(M:existsb(fun d=>YcO0 d args)Yfpf=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];change(negb(existsb(fun d=>YcO0 d args)Yfpf)=false)in Good;now apply Bool.negb_false_iff in Good. }
apply existsb_exists in M as(field&I&Arg);rewrite(YcO2 _ _ Arg)in Enter.
destruct(YBs x field _ ls rt(YJ _ _ C _ _ V)Enter)as(_&h&tab&key&Fields&_).
exists field,h,tab,key;auto.
Qed.
Definition Yfpm {F}(en:state 64 F)written second:=forall hp a d,Yn en hp ->Yd6 en hp(YtM Ync written)[auth_row written a;auth_row second d] ->exists bs tx msg fence first owns,Y7 en bs tx msg fence first owns/\ forall row,List.In row[auth_row written a;auth_row second d] ->forall c k,YV row c k ->exists b n,owns b n/\w2n b<=w2n c/\w2n c+k<=w2n b+n.
Theorem Yfpn {F} f(en v:state 64 F)written second:account_query f=true ->code en=Yi ->reached(bodyof f)en(Yh guestFn_htab_set)v ->Yfpm v written second ->YfpS v written second.
Proof.
intros Q C At Reg hp a d Heap Group.
destruct(Reg hp a d Heap Group)as(bs&tx&msg&fence&first&owns&Tables&Cover).
destruct(Yfpl f en v Q C At)as(field&holder&tab&key&Member&Fields).
pose proof Tables as(h&os&fs&ws&_&_&_&_&_&_&_&_&Bs&Ts&_).
assert(Slot:YeJn v bs tx msg tab/\Ya v(strlit "t")tab).
{ destruct Member as[<-|[<-|[<-|[]]]];destruct Fields as(G&Dom&Slot&T&_);split;try exact T.
- rewrite Bs in G;injection G as<-;exists bs,(block_rows++[YaJ]),YaJ;split;[auto|split;[apply List.in_or_app;right;now left|exact(conj Dom Slot)]].
- rewrite Ts in G;injection G as<-;exists tx,tx_rows,(Build_record_table 8 20 24 32);split;[right;left;auto|split;[cbn;tauto|exact(conj Dom Slot)]].
- rewrite Ts in G;injection G as<-;exists tx,tx_rows,(Build_record_table 40 52 56 8);split;[right;left;auto|split;[cbn;tauto|exact(conj Dom Slot)]]. }
destruct Slot as(Slot&T).
destruct(Yfiz v bs tx msg fence first owns tab Tables Slot)as(h0&dest&H&_&Addr&Ready&Away).
unfold Yn in H,Heap;rewrite Heap in H;injection H as<-.
exists dest;split;[now rewrite Addr|split;[exact Ready|]].
intros row I c k x len Seg Part;destruct(Cover row I c k Seg)as(b&n&O&Low&High).
destruct(Away b n x len O Part);[left|right];lia.
Qed.
End QbLK.
Module QbLL.
Import Base.
Import words.
Import panSem.
Import string.
Import mlstring.
Import finite_map.
Import Qbi Qab Qat QNh QaQ Qau QcA Qcy QaT Qae QJ Qa8 QaP.
Open Scope N_scope.
Import Qb8I QTe QbLK QHr QOE QlD Qa8.
  Lemma Yfpo {F}(s:state 64 F)hp bs tx msg fence first region X peers:Y7 s bs tx msg fence first region ->Yj5 s bs tx msg region X ->Yn s hp ->(forall peer,List.In peer peers ->YaD s hp peer/\Yav X peer) ->Y7 s bs tx msg fence first(YnU region peers).
Proof.
intros(h&os&fs&ws&Ptr&A&Cap&Bs&Tx&Fence&Msg&Top&Bg&Tg&Block&Fresh&Warm&Gr&ND&Bounds)Cover H Peers.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
exists hp,os,fs,ws;do 13(split;[assumption|]);split;[|split;[exact ND|]].
- split;[|exact(proj2 Gr)];intros row I;pose proof(proj1 Gr row I)as(R&Old).
split;[exact R|];intros c k b n[O|(peer&J&Seg)]Part;[exact(Old c k b n O Part)|].
destruct(Peers peer J)as((Low&_&Wide&Live) &Away).
destruct R as(L&_&Stride&Values).
destruct(YcI s hp _ _ _ _ Values L Stride b n Part)as(_&Mn&Fit).
destruct(YhM s hp _ _ _ _ Live Low Wide c k Seg)as(_&Mk&_).
assert(Sep:YU b n c k).
{ apply(YezW b c n k X);[lia|pose proof(w2n_lt hp);lia|lia| |intros p len O;exact(Away p len c k O Seg)].
intros a Cell;eapply(Cover hp os fs ws H Block Fresh Warm Gr);right;right;right;exists row,b,n;auto. }
destruct Sep;unfold YU;auto.
- intros b n[O|(peer&J&Seg)];[exact(Bounds b n O)|].
destruct(proj1(Peers peer J))as(L&_&W&Contents).
exact(YhM s hp _ _ _ _ Contents L W b n Seg).
Qed.
Theorem Yfpp {F}(s:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra:YlO written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s extra ->forall hp a d,Yn s hp ->Yd6 s hp(YtM Ync written)[auth_row written a;auth_row second d] ->Y7 s bs tx msg fence first(YnU owns[auth_row written a;auth_row second d]).
Proof.
intros(h&a0&d0&X&H&A&Cap&Group&Bounds&Below&Cover&Scan&_)hp a d Ptr Pair.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
assert(Same:forall p q,YaD s hp p ->YaD s hp q ->Yq p=Yq q ->p=q).
{ intros p q P Q;exact(Ya9 s hp hp p q(YaQ _ _ _ P)(YaQ _ _ _ Q)). }
pose proof(Same _ _(proj1(proj1 Group _(or_introl eq_refl))) (proj1(proj1 Pair _(or_introl eq_refl)))eq_refl)as E.
pose proof(Same _ _(proj1(proj1 Group _(or_intror(or_introl eq_refl)))) (proj1(proj1 Pair _(or_intror(or_introl eq_refl))))eq_refl)as D.
rewrite E,D in Group.
apply(Yfpo s hp bs tx msg fence first owns X _(proj1 Scan)Cover Ptr).
intros peer I;destruct(proj1 Group peer I)as(R&Apart);split;[exact R|].
intros c k b len O Seg;exact(Apart c k b len(or_introl O)Seg).
Qed.
Lemma Yfpq {F}(s:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra:YlO written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s extra ->Yfpm s written second.
Proof.
intros Layout hp a d Ptr Pair;exists bs,tx,msg,fence,first,(YnU owns[auth_row written a;auth_row second d]);split.
- exact(Yfpp s written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra Layout hp a d Ptr Pair).
- intros peer I c k Seg;exists c,k;split;[right;exists peer;auto|lia].
Qed.
Lemma Yfpr {F}(s:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)buf size len:Y7 s bs tx msg fence first owns ->owns buf size ->24<=len<=size ->Y7 s bs tx msg fence first(fun b n=>owns b n \/(b=buf/\n=len)).
Proof.
intros(h&os&fs&ws&Ptr&A&Cap&Bs&Tx&Fence&Msg&Top&Bg&Tg&Block&Fresh&Warm&Gr&ND&Bounds)Own Fit.
exists h,os,fs,ws;do 13(split;[assumption|]);split;[|split;[exact ND|]].
- split;[|exact(proj2 Gr)];intros row I;destruct(proj1 Gr row I)as(R&Away);split;[exact R|].
intros b n c k[O|(-> & ->)]Seg;[exact(Away b n c k O Seg)|].
specialize(Away buf size c k Own Seg);unfold YU in*;lia.
- intros b n[O|(-> & ->)];[exact(Bounds b n O)|specialize(Bounds buf size Own);lia].
Qed.
End QbLL.
Module QbLM.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbJ0 QbIh QxB QcF QpC SiteEm SiteTracker Qcf QJ Qaf QT QN QnJ.
Open Scope N_scope.
Local Opaque evaluate.
Import QbJ2.
Import QeL.
Definition account_mark(p:prog 64):=match p with|panLang.Call _ f(panLang.Load One(Op asm.Add[Var Global g;Const off])::_) |DecCall _ _ f(panLang.Load One(Op asm.Add[Var Global g;Const off])::_)_=>bool_decide(f=strlit "htab_set")&&((bool_decide(g=strlit "bs")&&bool_decide(off=n2w 72))|| (bool_decide(g=strlit "ts")&&bool_decide(off=n2w 8))) |_=>false end.
Definition Yfps:=map strlit["record_pre_state_read";"get_account_optional";"get_pre_state_account_optional"].
Definition Yfpt(p:prog 64):=match p with|Seq(Call(Some(_,None))_ _)tail=>forallb(fun x=>negb(account_mark x))(subs tail) |_=>false end.
Example account_mark_owners:forallb(fun p=>negb(account_mark p))(subs YcA)=true/\ forallb(fun g=>existsb(fun k=>bool_decide(g=k))Yfps||forallb(fun p=>negb(account_mark p))(subs(bodyof g)))YQ9=true/\ forallb(fun g=>Yfpt(bodyof g))Yfps=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yfpu {F} p(e u:state 64 F)site:Yfpt p=true ->lreach p e site u ->account_mark site=true ->u=e.
Proof.
destruct p;try discriminate;destruct p1;try discriminate.
lazymatch goal with o:option _|- _=>destruct o as[[dst catch]|];try discriminate;destruct catch;try discriminate end.
intros Check Path Hit;destruct(lreach_seq _ _ _ _ _ Path)as[(-> & ->)|[First|(v&Run&Tail)]];[discriminate| |].
- exact(proj2(YFA _ _ _ _ _ _ First)).
- pose proof(proj1(forallb_forall _ _)Check _(lreach_sub _ _ _ _ Tail))as Bad.
change(negb(account_mark site)=true)in Bad;rewrite Hit in Bad;discriminate.
Qed.
Theorem Yfpv {F}(en s:state 64 F)site:code en=Yi ->reached YcA en site s ->account_mark site=true ->exists g,In g Yfps/\reached YcA en(bodyof g)s.
Proof.
intros C Visit Mark;destruct account_mark_owners as(No&Class&Heads);destruct delegation_update_scope as(A&B&_).
pose(Yfim:=fun f I=>Yso f YQ9(proj1(forallb_forall _ _)A f I)).
pose(child_member:=fun g f Ig I=>Yso f YQ9(proj1(forallb_forall _ _) (proj1(forallb_forall _ _)B g Ig)f I)).
destruct(YPl _ _ _ _ Visit)as[L|(p&u&g&xs&b&ls&sh&Prior&Here&Enter&L)].
- pose proof(proj1(forallb_forall _ _)No _(lreach_sub _ _ _ _ L))as Bad;change(negb(account_mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
- assert(Ig:In g YQ9).
{ destruct(YdiB YcA en YQ9 C Yfim child_member _ _ Prior)as[P|(f&If&Ip)].
- exact(Yfim g(YKG _ _ _ _(lreach_sub _ _ _ _ P)Here)).
- exact(child_member f g If(YKG _ _ _ _ Ip Here)). }
pose proof(YbD _ _ _ _ _ _ _ _ _ Prior Here Enter)as Inside.
pose proof(entry_body _ _ _ _ _ _(YJ _ _ C _ _ Prior)Enter)as Body.
pose proof(proj1(forallb_forall _ _)Class _ Ig)as K;apply orb_true_iff in K as[K|K].
+apply existsb_exists in K as(g' &Ig' &Eq);apply bool_decide_spec in Eq;subst g'.
pose proof(proj1(forallb_forall _ _)Heads g Ig')as Head;subst b.
pose proof(Yfpu _ _ _ _ Head L Mark)as ->;exists g;auto.
+subst b;pose proof(proj1(forallb_forall _ _)K _(lreach_sub _ _ _ _ L))as Bad;change(negb(account_mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
Qed.
End QbLM.
Module QbLN.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbg QbIh QbIl QbLM QxB Q8c Qav QJ QN QT Qcf SiteTracker.
Definition Yfpw(p:prog 64):=match p with|Dec a _ _(Dec n _ _(Dec i _ _ _))=>bool_decide(a=strlit "auths") &&bool_decide(n=strlit "n") &&bool_decide(i=strlit "i") |_=>false end.
Definition reader_entry(p:prog 64):=match p with|Seq a _=>account_mark a|DecCall x _ f[Var Local k;Var Global empty;Const _]_=>bool_decide(x=strlit "eq") &&bool_decide(f=strlit "memeq") &&bool_decide(k=strlit "code_hash") &&bool_decide(empty=strlit "empty_code_hash") |_=>false end.
Definition Yfpx:=Eval vm_compute in fwd_iter 24(map strlit["htab_new";"htab_set";"u256_is_zero"]).
Definition Yfpy f:=existsb(fun k=>bool_decide(f=k))Yfpx.
Example reader_gate_checks:forallb(cut_entry Yfpw reader_entry Yfpy)(functions guestAst)=true/\ Yfu Yfpw reader_entry Yfpy YcA=true/\ forallb(fun g=>negb(Yfu Yfpw reader_entry Yfpy(bodyof g)))Yfps=true/\ Yfu Yfpw reader_entry Yfpy(Yh guestFn_get_code)=false/\ forallb(YaF Yfpw Yfhf)(functions guestAst)=true/\ filter Yfpw(subs YcA)=[Ykc].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yfpz {F}(en s:state 64 F)body:code en=Yi ->reached YcA en body s -> ((exists g,In g Yfps/\body=bodyof g) \/body=Yh guestFn_get_code) ->exists gate,lreach YcA en Ykc gate/\reached Ykc gate body s.
Proof.
intros C Visit Reader;destruct reader_gate_checks as(Closed&Init&Acct&Get&Lex&Unique).
assert(Bad:Yfu Yfpw reader_entry Yfpy body=false).
{ destruct Reader as[(g&I& ->)| ->];[|exact Get].
apply negb_true_iff;exact(proj1(forallb_forall _ _)Acct g I). }
destruct(Yfz _ _ _ Closed _ _ _ _ C Init Bad Visit)as(q&gate&On&Pre&Post).
pose proof(Yfhg Yfpw en gate q Lex C Pre On)as Path.
assert(InQ:In q(filter Yfpw(subs YcA))).
{ apply filter_In;split;[exact(lreach_sub _ _ _ _ Path)|exact On]. }
rewrite Unique in InQ;destruct InQ as[<-|[]];exists gate;auto.
Qed.
End QbLN.
Module QbLO.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM Qsw Q9V Qaq QU Qey QeL Qbe Qac Q6t Qaj Qbc QJ QN QT SiteTracker QrD QQu Qec Qak QeF Quz QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst arithmetic_reader arithmetic_read_only.
Lemma Yfq0 {F} mark allow target(u:state 64 F)p s: @read_env F allow ->caller_path mark target u p s ->find_read_prefix allow mark p=Some target ->code s=Yi ->Yx u=Yx s.
Proof.
intros Readers Path;induction Path;intros Found C;[reflexivity| | |];cbn[find_read_prefix]in Found;rewrite H in Found;try discriminate Found.
- destruct(arithmetic_read_only allow a)eqn:Read in Found;[|discriminate Found].
rewrite(IHPath Found(eq_trans(evaluate_code_invariant _ _ _ _ H0)C)).
exact(YdD _ Readers a Read _ _ _ C H0).
- destruct(allow f)eqn:Read in Found;[|discriminate Found].
assert(Cmid:code mid=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ H1);exact C).
rewrite(IHPath Found Cmid);destruct H0 as(vs&Args&Lookup&Tick);rewrite C in Lookup.
exact(Readers f Read _ _ _ _ Lookup(set_locals ls(dec_clock s))_ _ C H1).
Qed.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Example code_mark_scope:first_mark_before_call YcuV(strlit "htab_set")getcode=Some YcuW/\ allcalls(strlit "htab_set")YI0=[].
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yfq1 {F}(s u:state 64 F)q args buf:mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=dimword 64 ->lreach getcode s q u ->YN q(strlit "htab_set")args ->q=Yec 40 "k" /\Ya u(strlit "k")buf/\globals u=globals s/\ memaddrs u=memaddrs s/\be u=be s/\YdV s u(w2n buf)52.
Proof.
intros M Buf Fit At Here.
destruct(YtP _ _ _ _ _ _ _ _(proj1 code_mark_scope)At Here)as(en&Path&Tail).
pose proof(Yfq0 _ _ _ _ _ _(Yb3 8)Path(proj1 get_code_read_prefix)(proj1 M))as Data.
pose proof(Ydb _ _ _ _(proj1 M)(YAH _ _ _ _ _ Path))as C.
rewrite(proj1 code_insert_suffix)in Tail.
destruct(Yl9 _ _ _ _ _ _ _ _ Tail)as[(-> &_)|(b&ls&rt&val&z&En&E&Sh&Rest)].
{ destruct Here as[Bad _];discriminate Bad. }
destruct(lreach_seq _ _ _ _ _ Rest)as[(-> &_)|[Hit|(mid&_&Wrong)]];[contradiction| |].
2:{ pose proof(Yf2 _ _ _ _ _ _ Wrong Here)as Bad;rewrite(proj2 code_mark_scope)in Bad;contradiction. }
apply YFA in Hit as(-> & ->).
destruct En as(vs&Args&Lookup&Tick).
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Lookup)as ->.
set(mk:=set_locals ls(dec_clock en))in*.
assert(Sk:FLOOKUP(globals mk)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite(f_equal snd Data:globals en=globals s);exact Buf).
pose proof(YRf mk z buf val C Sk Fit E)as ->.
destruct(YjT mk z buf _ C Sk Fit E)as(G&W).
split;[reflexivity|split;[apply YaT|split]].
- change(globals z=globals s);rewrite G;exact(f_equal snd Data).
- split;[exact(eq_trans(proj2(path_mapped _ _ _ _ M(Yaa _ _ _ _ At)))(eq_sym(proj2 M)))|split].
+exact(Quz.reached_byte_order _ _ _ _(Yaa _ _ _ _ At)).
+intros a Away;change(memory z a=memory s a);rewrite(W a Away);change(memory en a=memory s a);now rewrite(f_equal fst Data:memory en=memory s).
Qed.
End QbLO.
Module QbLP.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QsE Qcg Qa7 Qbg QaW Qdh Qag QG Qaf QJ QT QN QY Qay Qby.
Open Scope N_scope.
Local Opaque evaluate.
Example destroy_requires_initialization:Yfu Yea ProofBatch0087.QsE.Y3S ProofBatch0087.QsE.Yfi0(Yh guestFn_destroy_storage)=false.
Proof. vm_compute;reflexivity. Qed.
Theorem Yfq2 input ctxt s0 k en bs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_destroy_storage)en ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->forall p u,reached(Yh guestFn_destroy_storage)en p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)).
Proof.
intros D start Root G p u Within.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0087.QsE.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfz _ _ _ Closed _ _ _ _ C Good destroy_requires_initialization Root)as(q&st&Q&At&Path).
pose proof(Yc3 Yea _ _ _ _ C At Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D At)as(base&BG&Key).
pose proof(YJ _ _ C _ _ At)as Cs.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Path)),BG in G;injection G as<-.
rewrite(proj2(Yai _ _ Keeps _ _ _ _ Cs Stable(reached_trans _ _ _ _ _ _ Path Within)));exact Key.
Qed.
End QbLP.
Module QBJ.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcg Qa7 Qdh Qag QG Qaf QJ QQ QT Qay Qby Qdr Qea QbCI QbCJ QaE Qez Qaw Qah.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YA3 input ctxt s0 k st p u bs tx:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YeH st ->reached YeH st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->w2n bs+80<=w2n tx ->exists log,w2n(YD bs)+64<=w2n log/\w2n log+YP<=w2n tx/\ FLOOKUP(globals st)(strlit "journal")=Some(ValWord log).
Proof.
intros D start Init At B T Positive.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YJ _ _(proj1 M)_ _ Init)as C.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)At)),BG in B;injection B as<-.
destruct(YzB start st M(Yac _ _ _ D)Init)as(buf&log&stop& (Buf&J&Cap&Pt) &Pre&Size).
change(FLOOKUP(globals st)sk_key=Some(ValWord buf))in Buf;rewrite Key in Buf;injection Buf as<-.
assert(Floor:Ykg(Ylf(w2n log+YP))st)by(exists stop;exact(conj Pt Size)).
destruct(YfI2 st _ C Floor(YfI6 input ctxt s0 k st D Init)_ _ At)as(w&W&Bound).
rewrite T in W;injection W as<-;exists log;split;[exact Pre|split;[|exact J]].
destruct Bound as[->|Ok];[change(w2n block+80<=0)in Positive;lia|exact Ok].
Qed.
End QBJ.
Module QbLQ.
Import Base.
Import Ast.
Import QbKF Qbg QsE.
Example written_after_initialization:Yfu Yea ProofBatch0087.QsE.Y3S ProofBatch0087.QsE.Yfi0 Yfmj=false.
Proof. vm_compute;reflexivity. Qed.
End QbLQ.
Module QbLR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qag QaW Qc7 Qa7 Qbg QQ Qaf QJ QY QG Qby Qdo Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import QbKF QbIf QTe QbLL QHr QbIl QlD QbJf QxB QBJ QaQ QaE Qez Qdr Qea Qaw Qah Qay Qcg Qdh QsE SiteTracker Qc7 QQ Qau Qas.
Import QbLQ QU.
Local Opaque evaluate Yi guestAst Yfu YfhT.
Theorem Yfq3 {F}(start en gate:state 64 F)written:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcA en ->lreach YcA en Ykc gate ->Ya gate(strlit "written")written ->exists st key log,reached QG.entry_call start YeH st/\ reached YeH st Ykc gate/\ FLOOKUP(globals st)sk_key=Some(ValWord key) /\FLOOKUP(globals st)(strlit "journal")=Some(ValWord log) /\w2n key+64<=w2n log/\w2n log+YP<=w2n written.
Proof.
intros M Base Root Prefix W;destruct(Yfmk start en gate written M Base Root Prefix W)as(pre&At&H&Rest).
destruct ProofBatch0087.QsE.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Good written_after_initialization At)as(q&st&Q&Visit&Path).
pose proof(Yc3 Yea _ _ _ _(proj1 M)Visit Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YzB start st M Base Visit)as(key&log&stop& (Buf&J&Cap&Top) &Gap&Size).
assert(Floor:Ykg(Ylf(w2n log+YP))st)by(exists stop;auto).
destruct constructor_heap_checks as(Writers&_).
destruct(YpQ YfhT YeH st pre Yfmj(w2n log+YP)Writers(YJ _ _(proj1 M)_ _ Visit)(proj1(proj2 initialized_tail_checked))Floor Path ltac:(vm_compute;reflexivity))as(hp&Ptr&Bound&_).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
exists st,key,log;exact(conj Visit(conj(reached_trans _ _ _ _ _ _ Path Rest)(conj Buf(conj J(conj Gap Bound))))).
Qed.
Theorem Yfq4 input ctxt s0 k en gate written p u bs tx:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YcA en ->lreach YcA en Ykc gate ->Ya gate(strlit "written")written ->reached Ykc gate p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->w2n bs+80<=w2n tx ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)) /\w2n(YD bs)+64<=w2n written/\w2n(YD bs)+64<=w2n tx.
Proof.
intros D start Root Prefix W Here Bs Ts Positive.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
destruct(Yfq3 start en gate written M(Qaw.Yac _ _ _ D)Root Prefix W)as(st&key&log&Visit&Path&Buf&J&Gap&Fit).
pose proof(reached_trans _ _ _ _ _ _ Path Here)as Full.
destruct(YA3 input ctxt s0 k st p u bs tx D Visit Full Bs Ts Positive)as(j&Lo&Hi&_).
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(base&BG&Key).
rewrite Key in Buf;injection Buf as<-.
pose proof(YJ _ _(proj1 M)_ _ Visit)as C.
rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Full)),BG in Bs;injection Bs as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
rewrite(proj2(Yai _ _ Keeps _ _ _ _ C Stable Full));split;[exact Key|lia].
Qed.
Definition Yfq5 {F}(s:state 64 F)written second a d:=exists bs tx msg fence first owns,Y7 s bs tx msg fence first owns/\ (exists bytes,52<=bytes/\owns(YD bs)bytes) /\ forall row,List.In row[auth_row written a;auth_row second d] ->forall c k,YV row c k ->exists b n,owns b n/\w2n b<=w2n c/\w2n c+k<=w2n b+n.
Theorem Yfq6 input ctxt s0 k en gate written second p u a d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YcA en ->lreach YcA en Ykc gate ->Ya gate(strlit "written")written ->reached Ykc gate p u ->Yfq5 u written second a d ->Yfl0 u written second a d.
Proof.
intros D start Root Prefix W Here(bs&tx&msg&fence&first&owns&Tables& (bytes&Len&Buf) &Cover).
pose proof Tables as(h&os&fs&ws&_&_&_&Pos&_&_&_&_&B&T&_).
destruct(Yfq4 input ctxt s0 k en gate written p u bs tx D Root Prefix W Here B T Pos)as(Sk&Old&Before).
set(addr:=YD bs).
exists bs,tx,msg,fence,first,(fun b n=>owns b n \/(b=addr/\n=52)),addr.
split;[exact(Yfpr u bs tx msg fence first owns addr bytes 52 Tables Buf ltac:(lia))|].
split;[exact Sk|split;[unfold addr;lia|split;[unfold addr;lia|split;[right;auto|]]]].
intros peer I c width Seg;destruct(Cover peer I c width Seg)as(b&n&O&Lo&Hi);exists b,n;auto.
Qed.
End QbLR.
Module QbLS.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM QeL Qbc QJ QN QT SiteTracker QrD QQu QQ Qbb Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst arithmetic_reader arithmetic_read_only.
Import QbLO Qau QbIe Qaq QaQ Qae QnJ Qat QaT Qbs Qas.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import Qf7 QVG Qay QlD QOE QbO QdQ QHr.
Lemma Yfq7 {F}(s t:state 64 F)bs tx msg fence first owns bytes:Y7 s bs tx msg fence first owns ->owns(YD bs)bytes ->52<=bytes ->w2n(YD bs)+52<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdV s t(w2n(YD bs))52 ->Y7 t bs tx msg fence first owns.
Proof.
intros Tabs O Len Gap G D B W;pose proof Tabs as(hp&os&fs&ws&H&A&Cap&Bs&Tx&Fence&Msg&Bound&_).
pose proof(YlI bs ltac:(lia))as KLow.
destruct(YAr s bs tx msg fence first hp owns Tabs H)as(old&fresh&warm&_&_&_&Group&Frame).
apply(Frame t hp);try solve[unfold Yn;now rewrite G|exact A|lia|now rewrite G|exact D|exact B].
intros a Cell;apply W;destruct Cell as[Old|[New|[Mslot|(r&b&n&I&Seg&Word)]]].
- left;unfold YC in Old;lia.
- right;unfold YC in New;lia.
- right;unfold YC in Mslot;lia.
- pose proof(proj2(proj1 Group r I)_ _ _ _ O Seg)as Apart.
unfold YC in Word;unfold YU in Apart;lia.
Qed.
Lemma Yfq8 {F}(s u:state 64 F)ls q xs hp written second a d buf:mapped s ->w2n written<=w2n second ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n written ->lreach getcode s q u ->YN q(strlit "htab_set")xs ->let e:=set_locals ls(dec_clock u)in Yn e hp ->Yd6 e hp(YtM Ync written)[auth_row written a;auth_row second d] ->Yn s hp/\Yd6 s hp(YtM Ync written)[auth_row written a;auth_row second d].
Proof.
intros M Order Sk End Lex Call e H Group.
destruct(Yfq1 s u q xs buf M Sk ltac:(pose proof(w2n_lt written);lia)Lex Call)as(_&_&G&D&B&W).
split;[unfold Yn in*;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in H;now rewrite G in H|].
apply(Yyc e s hp hp _ _ Group(N.le_refl _) (eq_sym D)(eq_sym B)).
intros row c n cell I Seg Inside;pose proof(proj1(Ydo e hp row c n(proj1(proj1 Group row I))Seg))as Low.
symmetry;apply W;right;unfold YC in Inside;destruct I as[<-|[<-|[]]];cbn[auth_row Yq]in Low;lia.
Qed.
End QbLS.
Module QbLT.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbJ0 QbIh QxB QcF QpC SiteEm SiteTracker Qcf QJ Qaf QT QN QnJ.
Open Scope N_scope.
Local Opaque evaluate.
Import QbJ2.
Definition Yfq9(p:prog 64):=match p with|panLang.Call _ f(panLang.Load One(Op asm.Add[Var Global g;Const off])::_) |DecCall _ _ f(panLang.Load One(Op asm.Add[Var Global g;Const off])::_)_=>bool_decide(f=strlit "htab_set")&&bool_decide(g=strlit "ts")&&bool_decide(off=n2w 40) |_=>false end.
Example delegated_code_check:forallb(fun p=>negb(Yfq9 p))(subs YcA)=true/\ forallb(fun g=>bool_decide(g=strlit "get_code") ||forallb(fun p=>negb(Yfq9 p))(subs(bodyof g)))YQ9=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YfqA {F} mark(en s:state 64 F)site:forallb(fun p=>negb(mark p))(subs YcA)=true ->forallb(fun g=>bool_decide(g=strlit "get_code") ||forallb(fun p=>negb(mark p))(subs(bodyof g)))YQ9=true ->code en=Yi ->reached YcA en site s ->mark site=true ->exists u,reached YcA en(Yh guestFn_get_code)u/\ lreach(Yh guestFn_get_code)u site s.
Proof.
intros No Class C Visit Mark;destruct delegation_update_scope as(A&B&_).
pose(Yfim:=fun f I=>Yso f YQ9(proj1(forallb_forall _ _)A f I)).
pose(child_member:=fun g f Ig I=>Yso f YQ9(proj1(forallb_forall _ _) (proj1(forallb_forall _ _)B g Ig)f I)).
destruct(YPl _ _ _ _ Visit)as[L|(p&u&g&xs&b&ls&sh&Prior&Here&Enter&L)].
- pose proof(proj1(forallb_forall _ _)No _(lreach_sub _ _ _ _ L))as Bad;change(negb(mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
- assert(Ig:In g YQ9).
{ destruct(YdiB YcA en YQ9 C Yfim child_member _ _ Prior)as[P|(f&If&Ip)].
- exact(Yfim g(YKG _ _ _ _(lreach_sub _ _ _ _ P)Here)).
- exact(child_member f g If(YKG _ _ _ _ Ip Here)). }
pose proof(YbD _ _ _ _ _ _ _ _ _ Prior Here Enter)as Inside.
pose proof(entry_body _ _ _ _ _ _(YJ _ _ C _ _ Prior)Enter)as Body.
pose proof(proj1(forallb_forall _ _)Class _ Ig)as K;apply orb_true_iff in K as[K|K].
+apply bool_decide_spec in K;subst g;exists(set_locals ls(dec_clock u));subst b;exact(conj Inside L).
+subst b;pose proof(proj1(forallb_forall _ _)K _(lreach_sub _ _ _ _ L))as Bad;change(negb(mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
Qed.
End QbLT.
Module QbLU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdu QQ QJ.
Open Scope N_scope.
Import QfZ QN QT QcF.
Local Opaque evaluate Yi guestAst.
Import QxB QU.
Import QpN SiteTracker.
Import Q7H Q7C QbJd QHr QbJK Qau.
Definition YfqB(f:funname):=existsb(fun g=>bool_decide(f=g))(map strlit["recover_authority";"warm_address";"validate_authorization_checks"]).
Example selector_end_quote:Ye8 Yme YfqB YEe=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfqC {F}(s chosen:state 64 F)written second tab key:mapped s ->YiY s written second ->(tab=written \/tab=second) ->Ya s(strlit "authority")(n2w 0) ->evaluate(YEe,s)=(None,chosen) ->Ya chosen(strlit "authority")key ->key<>n2w 0 ->Yx8 chosen tab=Yx8 s tab ->Yx8 chosen tab<=w2n key.
Proof.
intros M(hp&a&b&Ptr&A&Cap&Pair)Table Zero Run K NZ Frame.
destruct(Yfku s chosen key M Zero Run K NZ)as(ls&z&_&_&Recover&_).
assert(Nonzero:ValWord key<>ValWord(n2w 0))by(intros Eq;injection Eq as Eq;contradiction).
destruct(YfWI(set_locals ls(dec_clock s))z hp _ M Ptr A Cap Recover Nonzero)as(Eq&_);injection Eq as Eq;subst key.
rewrite Frame;destruct Table as[->| ->].
- exact(YfjZ s hp(auth_row written a)(proj1(proj1 Pair _(or_introl eq_refl)))).
- exact(YfjZ s hp(auth_row second b)(proj1(proj1 Pair _(or_intror(or_introl eq_refl))))).
Qed.
End QbLU.
Module QbLV.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qdu Qaj QpN Qaq Qcf QeL SiteTracker QJ QfM QbJd QfZ.
Section Prefix.
Variables(mark leaf:prog 64->bool)(callee:funname->bool).
Definition YfqD(p:prog 64):=existsb mark(subs p).
Fixpoint before_setter(p:prog 64):bool:=if YfqD p then match p with|Dec _ _ _ a=>before_setter a|DecCall _ _ f _ a=>negb(mark p) &&callee f&&before_setter a|Seq a b=>before_setter a&&before_setter b&&(negb(YfqD b)||(negb(YfqD a) &&Ye8 leaf callee a)) |If _ a b=>before_setter a&&before_setter b|Call(Some(_,None))_ _=>true|_=>false end else true.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall x y,Yx y=Yx x ->P x ->P y.
Hypothesis leaves:forall p,leaf p=true ->ProofBatch0063.QfM.Yxz root start P p.
Hypothesis calls:forall p f xs,mark p=false ->callee f=true ->YN p f xs ->YhW root start P p f xs.
Lemma YfqE p s q(u:state 64 F):lreach p s q u ->mark q=true ->YfqD p=true.
Proof. intros R Hit;apply existsb_exists;exists q;split;[exact(lreach_sub _ _ _ _ R)|exact Hit]. Qed.
Theorem YfqF p:before_setter p=true ->forall s q u,lreach root start p s ->P s ->lreach p s q u ->mark q=true ->P u.
Proof.
induction p;intros Check st q u At Live Path Hit;pose proof(YfqE _ _ _ _ Path Hit)as Seen;cbn[before_setter]in Check;rewrite Seen in Check;try discriminate Check;destruct(lreach_first _ _ _ _ Path)as[(_& ->)|(v&z&Step&Rest)];try exact Live;pose proof(lrs _ _ _ _ _ _ At Step)as Next.
- inversion Step;subst;eapply IHp;[exact Check|exact Next|exact(same st(set_var m val st)eq_refl Live)|exact Rest|exact Hit].
- repeat rewrite andb_true_iff in Check;destruct Check as((L&R) &Pre);inversion Step;subst.
+eapply IHp1;eassumption.
+pose proof(YfqE _ _ _ _ Rest Hit)as InR;rewrite InR in Pre;cbn in Pre.
eapply IHp2;[exact R|exact Next| |exact Rest|exact Hit].
apply andb_true_iff in Pre as(Absent&Full);apply negb_true_iff in Absent.
assert(Left:lreach root start p1 st)by(eapply lrs;[exact At|apply l_seql]).
refine(YetV p1 st P same leaf callee _ _ p1 Full st None _(lr0 _ _)Live _ Logic.I);[| |assumption].
*intros node Ok x o endp Local;exact(leaves node Ok x o endp(Yqa _ _ _ _ _ _ Left Local)).
*intros node f xs Ok Here x body ls rt o endp Local.
assert(Off:mark node=false)by(destruct(mark node)eqn:Test;[pose proof(YfqE _ _ _ _ Local Test);congruence|reflexivity]).
exact(calls node f xs Off Ok Here x body ls rt o endp(Yqa _ _ _ _ _ _ Left Local)).
- apply andb_true_iff in Check as(L&R);inversion Step;subst;match type of Rest with lreach(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[dst[h|]]|];try discriminate;inversion Step.
- repeat rewrite andb_true_iff in Check;destruct Check as((Off&C) &B);apply negb_true_iff in Off;inversion Step;subst.
eapply IHp;[exact B|exact Next| |exact Rest|exact Hit].
lazymatch type of At with lreach _ _ ?site _=>lazymatch goal with E:QJ.entry_call st ?f ?xs ?body ?ls ?rt,Bdy:evaluate(_,_)=(Some(panSem.Return ?rv),?fin) |- P ?dst=>exact(same fin dst eq_refl(calls site f xs Off C(conj eq_refl eq_refl)st body ls rt _ fin At Live E Bdy Logic.I))end end.
Qed.
End Prefix.
Definition YfqG(name:mlstring)(p:prog 64):=match p with|Call _ f(Var Local k::_)|DecCall _ _ f(Var Local k::_)_=>bool_decide(f=strlit "htab_set") &&bool_decide(k=name) |_=>false end.
Definition YfqH(f:funname):=existsb(fun n=>bool_decide(f=n)) (map strlit["account_exists";"charge_state_gas";"charge_gas";"htab_has"]).
Definition YfqI(f:funname):=YfqH f||existsb(fun n=>bool_decide(f=n)) (map strlit["htab_set";"get_pre_state_account";"get_code";"is_valid_delegation";"memeq"]).
Example authority_setter_prefixes:before_setter(YfqG(strlit "written"))Yme YfqH Yi7=true/\ before_setter(YfqG(strlit "set_for"))Yme YfqI Yi7=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qaq.
Open Scope N_scope.
End QbLV.
Module QbLW.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbJ0 QxB QcF QpC SiteEm SiteTracker Qcf QJ Qaq Qaf QT QN QnJ.
Open Scope N_scope.
Local Opaque evaluate.
Import QbJ2 QcC Qav.
Import QeL QbLM QbLT QbLK QbLJ Qhx QjA QcC QbLV.
Definition read_mark(p:prog 64):=account_mark p||Yfq9 p.
Definition YfqJ g:=existsb(fun k=>bool_decide(g=k))Yfps||bool_decide(g=strlit "get_code").
Example query_mark_declarations:forallb(Yrn(YfqD read_mark)YfqJ)(functions guestAst)=true/\ forallb(fun g=>negb(YfqD read_mark(bodyof g)))Yfph=true/\ forallb(fun g=>forallb(fun p=>negb(Yfq9 p))(subs(bodyof g)))Yfps=true/\ forallb(fun p=>negb(account_mark p))(subs(Yh guestFn_get_code))=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YfqK {F} root(e s:state 64 F)q:YfqD read_mark root=false ->code e=Yi ->reached root e q s ->read_mark q=true -> (exists g,In g Yfps/\reached root e(bodyof g)s) \/exists getter,reached root e(Yh guestFn_get_code)getter/\lreach(Yh guestFn_get_code)getter q s.
Proof.
intros Off C At Mark;destruct query_mark_declarations as(Decl&_&Readers&Code).
assert(Has:forall p z,lreach p z q s ->YfqD read_mark p=true).
{ intros p z Path;apply existsb_exists;exists q;split;[exact(lreach_sub _ _ _ _ Path)|exact Mark]. }
destruct(YPl _ _ _ _ At)as[L|(node&u&g&xs&b&ls&rt&Prior&Here&Enter&L)].
{ pose proof(Has _ _ L)as On;rewrite Off in On;discriminate On. }
pose proof(YJ _ _ C _ _ Prior)as Cu.
pose proof(Yb32(YfqD read_mark)YfqJ Decl _ _ _ _ _ _ Cu Enter(Has _ _ L))as Name.
pose proof(entry_body _ _ _ _ _ _ Cu Enter)as Body.
pose proof(YbD _ _ _ _ _ _ _ _ _ Prior Here Enter)as Visit;subst b.
unfold YfqJ in Name;apply orb_true_iff in Name as[Acct|Lookup].
- apply existsb_exists in Acct as(k&I&Eq);apply bool_decide_spec in Eq;subst k.
pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)Readers _ I)_(lreach_sub _ _ _ _ L))as No.
assert(M:account_mark q=true)by(unfold read_mark in Mark;change(negb(Yfq9 q)=true)in No;apply negb_true_iff in No;rewrite No,orb_false_r in Mark;exact Mark).
pose proof(proj1(forallb_forall _ _)(proj2(proj2 account_mark_owners))_ I)as Head.
pose proof(Yfpu _ _ _ _ Head L M)as ->;left;exists g;auto.
- apply bool_decide_spec in Lookup;subst g;right;exists(set_locals ls(dec_clock u));auto.
Qed.
Lemma YfqL site args:YN site(strlit "htab_set")args ->existsb(fun d=>YcO0 d args)Yfpf=true ->read_mark site=true.
Proof.
intros Here Fields;apply existsb_exists in Fields as(field&Fld&Match).
rewrite(YcO2 _ _ Match)in Here;destruct Fld as[<-|[<-|[<-|[]]]];destruct site;try contradiction;destruct Here as[-> ->];reflexivity.
Qed.
Lemma YfqM site args:YN site(strlit "htab_set")args ->Yfpg site=false ->existsb(fun d=>YcO0 d args)Yfpf=true.
Proof.
intros Here Good;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];change(negb(existsb(fun d=>YcO0 d args)Yfpf)=false)in Good;now apply Bool.negb_false_iff in Good.
Qed.
Lemma YfqN {F} (root:prog 64)(e v:state 64 F):excludes_site Yfpg Yfpj root=true ->excludes_site(Yip YGt(fun _=>false))(fun _=>true)root=true ->YGt root=false ->YfqD read_mark root=false ->code e=Yi ->reached root e(Yh guestFn_htab_set)v ->exists q u args ls,(reached root e q u/\YN q(strlit "htab_set")args/\v=set_locals ls(dec_clock u)) /\ ((exists g,In g Yfps/\reached root e(bodyof g)u) \/exists getter,reached root e(Yh guestFn_get_code)getter/\lreach(Yh guestFn_get_code)getter q u).
Proof.
intros Exclude NoParents Off No C At;destruct setter_incoming_checked as(Decl&Parents).
destruct(Ygi YGt(fun _=>false)YJr Decl Parents root e v(Yh guestFn_htab_set)C NoParents Off At eq_refl)as(site&x&V&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(YaU _ _(proj1 query_origin_quote)_ _ _ _ C Exclude V)as Good.
assert(M:existsb(fun d=>YcO0 d args)Yfpf=true).
{ exact(YfqM site args Here Good). }
exists site,x,args,ls;split;[auto|].
exact(YfqK root e x site No C V(YfqL site args Here M)).
Qed.
Lemma YfqO f:account_query f=true ->List.In f Yfph.
Proof.
unfold account_query;intros Q;apply existsb_exists in Q as(k&K&Eq).
apply bool_decide_spec in Eq;subst f;now apply in_map.
Qed.
Definition YfqP f:=Yfpk f&&negb(YfqD read_mark(bodyof f)).
Example quoted_reader_checks:forallb YfqP Yfph=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YfqQ a b c d:(a&&b&&negb c&&negb d)%bool=true ->a=true/\b=true/\c=false/\d=false.
Proof. destruct a,b,c,d;simpl;intuition discriminate. Qed.
Local Opaque bodyof excludes_site YfqD YGt Yfpj.
Theorem YfqR {F} f(e v:state 64 F):account_query f=true ->code e=Yi ->reached(bodyof f)e(Yh guestFn_htab_set)v ->exists q u args ls,(reached(bodyof f)e q u/\YN q(strlit "htab_set")args/\v=set_locals ls(dec_clock u)) /\ ((exists g,In g Yfps/\reached(bodyof f)e(bodyof g)u) \/exists getter,reached(bodyof f)e(Yh guestFn_get_code)getter/\lreach(Yh guestFn_get_code)getter q u).
Proof.
intros Q C At.
pose proof(proj1(forallb_forall _ _)quoted_reader_checks f(YfqO f Q))as Check.
unfold YfqP,Yfpk in Check.
destruct(YfqQ _ _ _ _ Check)as(A&B&Off&No).
exact(YfqN(bodyof f)e v A B Off No C At).
Qed.
End QbLW.
Module QbLX.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM QeL Qac Qbc QJ Qaf QN QT SiteTracker QrD QQu QY QQ Qbb Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst arithmetic_reader arithmetic_read_only.
Import QbLO Qau QbIe Qaq Qae QnJ Qac QaT QU Qbs Qas.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import Qay QlD QOE QHr QbLR QbLK.
Import SourceSemantics Parameters.
Import QbLS Qa7 Qag QG QbIl Qaw Qah QxB Qay Qby.
Theorem YfqS input ctxt s0 k en gate written second s q u xs ls:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YcA en ->lreach YcA en Ykc gate ->Ya gate(strlit "written")written ->w2n written<=w2n second ->reached Ykc gate getcode s ->lreach getcode s q u ->YN q(strlit "htab_set")xs -> (forall hp a d,Yn s hp ->Yd6 s hp(YtM Ync written) [auth_row written a;auth_row second d] ->Yfq5 s written second a d) ->Yfpm(set_locals ls(dec_clock u))written second.
Proof.
intros D start Root Pre W Order Getter Path Here Rows hp a d Ptr Pair.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)(Yaa _ _ _ _ Pre))Getter)as Mg.
destruct(Yfq3 start en gate written M(Qaw.Yac _ _ _ D)Root Pre W)as(st&key&log&At&Tail&Sk&J&Old&Top).
pose proof(YJ _ _(proj1 M)_ _ At)as Cs.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
assert(Key:FLOOKUP(globals s)sk_key=Some(ValWord key)).
{ rewrite(proj2(Yai _ _ Keeps _ _ _ _ Cs Stable(reached_trans _ _ _ _ _ _ Tail Getter)));exact Sk. }
destruct(Yfq8 s u ls q xs hp written second a d key Mg Order Key ltac:(lia)Path Here Ptr Pair)as(H&Before).
destruct(Rows hp a d H Before)as(bs&tx&msg&fence&first&owns&Tables& (bytes&Len&Buf) &Cover).
pose proof Tables as(h0&os&fs&ws&_&_&_&Pos&_&_&_&_&B&T&_).
destruct(Yfq4 input ctxt s0 k en gate written _ s bs tx D Root Pre W Getter B T Pos)as(Sk0&_&End).
rewrite Key in Sk0;injection Sk0 as ->.
destruct(Yfq1 s u q xs(YD bs)Mg Key ltac:(pose proof(w2n_lt tx);lia)Path Here)as(_&_&G&Dom&Byte&Words).
exists bs,tx,msg,fence,first,owns;split;[|exact Cover].
apply(Yfq7 s(set_locals ls(dec_clock u))bs tx msg fence first owns bytes Tables Buf Len ltac:(lia)G Dom Byte Words).
Qed.
End QbLX.
Module QbLY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QxB Qbc QnJ QG QY Qaf QJ Qaq SiteTracker QeL Qcf QFg Q8c QQ QN QT Qac.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QHr QlD Qau Qa8.
Import QbJ9 QcZ QfZ Qdu Qab QbJE QF5 QpN QbLI QbIM QaU QCr Qch QbLJ.
Local Opaque arithmetic_reader arithmetic_read_only Ye8 bodyof Yi guestAst.
Lemma YfqT {F}(s t:state 64 F)f args body ls rt r written second:mapped s ->base_addr s=n2w sourceBase ->w2n written<=w2n second ->YfpW f=true ->QJ.entry_call s f args body ls rt ->YfpY body(set_locals ls(dec_clock s))written second ->YiY s written second ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->Yah r ->YiY t written second.
Proof.
intros Ms Base Order Leaf Enter(Setters&Codes&Witness)Pair Run Good.
pose proof(entry_body _ _ _ _ _ _(proj1 Ms)Enter)as Id.
set(e:=set_locals ls(dec_clock s))in*;assert(Me:mapped e)by exact Ms.
pose proof(Y0d s e written second Order eq_refl eq_refl eq_refl Pair)as Pe.
unfold YfpW in Leaf;repeat rewrite Bool.orb_true_iff in Leaf;destruct Leaf as[[Reader|Empty]|Special].
- destruct Enter as(vs&_&Look&_);rewrite(proj1 Ms)in Look.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(Y0d e t written second Order(Yb3 8 f Reader _ _ _ _ Look e t r(proj1 Me)Run)D B Pe).
- apply bool_decide_spec in Empty;subst f;rewrite YfpZ in Id;subst body.
exact(Yfpd e t written second r Me Order Pe Run Good).
- unfold YfpV in Special;repeat rewrite Bool.orb_true_iff in Special;destruct Special as[[Setter|Code]|Ws].
+apply bool_decide_spec in Setter;subst f;rewrite Yfpa in Id;subst body.
exact(YfpU s t args _ ls rt r written second Ms Order Pair Enter(Setters e(reached_root _ _))Run Good).
+apply bool_decide_spec in Code;subst f;rewrite Yfpb in Id;subst body.
exact(Yfpe e t written second r Me Order Pe(fun hp a d=>Codes e hp a d(reached_root _ _))Run Good).
+apply bool_decide_spec in Ws;subst f;rewrite Yfpc in Id;subst body.
pose proof Pe as(hp&a&d&H&A&Cap&Gr);pose proof(proj1(proj1(proj1 Gr _(or_introl eq_refl))))as BaseW;change(sourceBase<=w2n written)in BaseW;pose proof(Yvh e written second hp Pe H)as Floor;assert(Res:Yb2b r)by(clear -Good;destruct r as[[| | | |v|tag err|event]|];cbn in*;tauto);destruct(Yfge e t hp r(proj1 Me)Base H ltac:(lia)A Cap Run Res)as(top&Pt&Al&Size);destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Bt&_);exact(Yvt e t written second hp top Pe H Pt Al Size Dom Bt(fun cell Low High=>Witness e t hp cell r(reached_root _ _)Pe H Low High Run Good)Order).
Qed.
Definition YfqU {F} root(en:state 64 F)written second(allow:funname->bool):=forall f site args s body ls rt r t,allow f=true ->reached root en site s ->YN site f args ->QJ.entry_call s f args body ls rt ->YfpY body(set_locals ls(dec_clock s))written second ->YiY s written second ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->Yah r ->YiY t written second.
Lemma YfqV {F} root(en:state 64 F)written second(allow:funname->bool):mapped en ->w2n written<=w2n second ->YfqU root en written second allow ->forall f site args s body ls rt r t,Ye8 Yme allow body=true ->reached root en site s ->YN site f args ->QJ.entry_call s f args body ls rt ->YfpY body(set_locals ls(dec_clock s))written second ->YiY s written second ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->Yah r ->YiY t written second.
Proof.
intros M Order IH f site args s body ls rt r t Desc At Here Enter Layout Pair Run Good.
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(e:=set_locals ls(dec_clock s))in*;assert(Me:mapped e)by exact Ms.
pose proof(YTT _ _ _ _ _ _ _ _ _ At Here Enter _ _(reached_root _ _))as Full.
pose proof(Y0d s e written second Order eq_refl eq_refl eq_refl Pair)as Pe.
destruct Layout as(Setters&Codes&Witness).
refine(YEz _ e(fun x=>YiY x written second)Yme allow Me(fun x y _=>Y0d x y written second Order)_ _ Desc r t Pe Run _).
+intros q Leaf x o z Lex Live Ev Flow;destruct(evaluate_invariants _ _ _ _ Ev)as(D&_&B&_).
exact(Y0d x z written second Order(YdD no_reads YhH q Leaf x z o(Ydb _ _ _ _(proj1 Me)Lex)Ev)D B Live).
+intros q g xs Allow Call x b loc sh o z Lex Live Ent Ev Flow.
refine(IH g q xs x b loc sh o z Allow(reached_trans _ _ _ _ _ _ Full(Yaa _ _ _ _ Lex))Call Ent _ Live Ev Flow).
pose proof(YTT _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Lex)Call Ent _ _(reached_root _ _))as Child.
split;[intros v V;exact(Setters _(reached_trans _ _ _ _ _ _ Child V))|split].
*intros v h a d V;exact(Codes _ h a d(reached_trans _ _ _ _ _ _ Child V)).
*intros v y h cell out V;exact(Witness _ y h cell out(reached_trans _ _ _ _ _ _ Child V)).
+destruct r;[exact Good|contradiction].
Qed.
Lemma YfqW d f:query_check(S d)f=true ->YfpW f=true \/Ye8 Yme(query_check d)(bodyof f)=true.
Proof. exact(proj1(Bool.orb_true_iff _ _)). Qed.
Theorem YfqX {F} root(en:state 64 F)written second depth:mapped en ->base_addr en=n2w sourceBase ->w2n written<=w2n second ->YfqU root en written second(query_check depth).
Proof.
intros M Base Order.
assert(Leaves:YfqU root en written second YfpW).
{ intros f site args s body ls rt r t Ch At Here Enter Layout Pair Run Good.
exact(YfqT s t f args body ls rt r written second(path_mapped _ _ _ _ M At) (eq_trans(YQX _ _ _ _ At)Base)Order Ch Enter Layout Pair Run Good). }
induction depth as[|depth IH];intros f site args s body ls rt r t Ch At Here Enter Layout Pair Run Good.
- exact(Leaves _ _ _ _ _ _ _ _ _ Ch At Here Enter Layout Pair Run Good).
- destruct(YfqW depth f Ch)as[Leaf|Desc].
+exact(Leaves _ _ _ _ _ _ _ _ _ Leaf At Here Enter Layout Pair Run Good).
+pose proof(entry_body _ _ _ _ _ _(YJ _ _(proj1 M)_ _ At)Enter)as Id.
rewrite<-Id in Desc;exact(YfqV root en written second(query_check depth)M Order IH f site args s body ls rt r t Desc At Here Enter Layout Pair Run Good).
Qed.
End QbLY.
Module QbLZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QxB QOE Qae QnJ QG QY Qaf QJ SiteTracker QeL QU Qcf QFg Q8c QQ QT.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QHr QbIl QlD Qau Qa8.
Import QbJ9 Qdu Qab QF5 QpN QbJf QbLK QbLJ QbKN QbKM QbJ QyI QBI Qar Qdr Qea.
Definition YfqY {F} b(e:state 64 F)written second:= (forall v,reached b e(Yh guestFn_htab_set)v ->Yfpm v written second) /\ (forall v hp a d,reached b e(Yh guestFn_get_code)v ->Yn v hp ->Yd6 v hp(YtM Ync written)[auth_row written a;auth_row second d] ->Yfl0 v written second a d).
Theorem YfqZ {F}(start parent gate e:state 64 F)written second f b:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcA parent -> (forall k,List.In k YAY ->Yiq start k) -> (forall v,reached YcA parent Yws v ->YZ v) ->lreach YcA parent Ykc gate ->Ya gate(strlit "written")written ->reached Ykc gate b e ->account_query f=true ->b=bodyof f ->YfqY b e written second ->YfpY b e written second.
Proof.
intros M Base Root Constants Arena Prefix W Path Q Id(Sets&Codes).
pose proof(Yaa _ _ _ _ Prefix)as Begin.
pose proof(reached_trans _ _ _ _ _ _ Begin Path)as Child.
pose proof(reached_trans _ _ _ _ _ _ Root Child)as Source.
split;[|split;[exact Codes|]].
- intros v Visit;apply(Yfpn f e v written second Q(YJ _ _(proj1 M)_ _ Source)); [rewrite<-Id;exact Visit|exact(Sets _ Visit)].
- intros v z hp cell out Visit Pv H Low High E Flow.
pose proof(reached_trans _ _ _ _ _ _ Path Visit)as ToV.
assert(Floor:Ykg(Ylf(w2n cell+8))v).
{ destruct Pv as(h&a&d&P&_&Cap&_);unfold Yn in H,P;rewrite H in P;injection P as<-;exists hp;auto. }
refine(initialized_witness_word start parent gate v z written cell out M Base Root Prefix W ToV Low Floor _ E Flow).
exact(Yfn6 start v cell M Base Constants(reached_trans _ _ _ _ _ _ Source Visit)Floor(fun x V=>Arena _(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Visit V)))).
Qed.
End QbLZ.
Module QbLa.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QZ QT QIq QU QaE QQ Qac Qab QJ QDq QHU QaK QVo Qau QaT Qae Qa0 Qad.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation journal_set:= (Yh guestFn_jset).
Local Abbreviation table_set:= (Yh guestFn_htab_set).
Local Definition Yfqa:=Build_record_table 16 20 24 32.
Theorem Yfqb {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->reached commit en journal_set s ->evaluate(journal_set,s)=(Some(panSem.Return ret),t) ->exists inside last v hp row key value,reached commit en table_set inside/\evaluate(table_set,inside)=(Some(panSem.Return v),last) /\ Yj t=Yj last/\R inside/\Ybi inside hp row/\ Yn inside hp/\w2n hp<=w2n Yy/\ Yl inside tx 16=Word(Yq row) /\ Ya inside(strlit "t")(Yq row) /\Ya inside(strlit "key")key/\ Ya inside(strlit "value")value/\ (forall a,w2n Yy<=w2n a ->memory inside a=memory s a).
Proof.
intros R Map Layout Before After Log Cap Visit Run.
pose proof Layout as(h&past&fresh&warm&Ptr&Al&Fit&Bs&Tx&Fence&Msg&First&Block&Ts&_).
destruct(Yzs en s tx(proj1 Map)Visit Ts)as(tab&key&value&_&Field&T&K&V).
destruct(YeVG commit en s t bs pl rows n bo arr tx log builder msg fence first tab key value ret Map Layout Before After Log Cap T K V Visit Run)as(inside&last&v&Seen&Eval&End&Live&Table&Key&Value&Old&High).
pose proof(eq_trans(Old 16 ltac:(lia))Field)as Fld.
destruct(Yz4 inside bs pl rows n bo arr tx log builder msg fence first Yfqa tab Live ltac:(unfold Yfqa;cbn[tx_rows List.In];tauto)Fld)as(hp&row&Hp&Hi&Address&_&Ready&Apart).
subst tab;exists inside,last,v,hp,row,key,value;repeat first[assumption|split].
Qed.
Theorem Yfqc {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret a:mapped en ->Yam s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->reached commit en journal_set s ->evaluate(journal_set,s)=(Some(panSem.Return ret),t) ->scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros Map Layout Before After Log Cap Visit Run High.
destruct(Yfqb en s t bs pl rows n bo arr tx log builder msg fence first ret Map Layout Before After Log Cap Visit Run)as(inside&last&v&hp&row&key&value&Seen&Eval&End&_&Ready&Heap&Fit&_&Table&Key&Value&Older).
change(memory(Yj t)a=memory s a);rewrite End.
change(memory last a=memory s a).
rewrite(YM3 inside last hp row key value v Ready Heap Fit(path_mapped _ _ _ _ Map Seen)Table Key Value Eval a High).
exact(Older a High).
Qed.
End QbLa.
Module QNX.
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
Import Qas Qau Qat Qfw Qae QaC QaT Qa8 QU QQ QN QT Qaf QJ QZ QaP QaE Qit QdB QbC QcB QFk Q0i Qac Qab Qb4E Qkq QIq QHR Qww Qd6 QbU.
Import panLang.
Import Q5S Qbc QeX QE7 Q1F Qaj Qbs.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Fixpoint indexed_commit_callee(fuel:nat)(f:funname):bool:=commit_writer f||arithmetic_reader 10 f||match fuel with|O=>false|S k=>match FLOOKUP Yi f with|Some(_,(p,_))=>checked_frame_control(fun _=>false)(indexed_commit_callee k)p|None=>false end end.
Local Example commit_control:checked_frame_control(fun _=>false)(indexed_commit_callee 4)commit=true.
Proof. vm_compute;reflexivity. Qed.
Local Example commit_writer_decls:FLOOKUP Yi(strlit "jset")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\ FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader.
Theorem Y15 {F}(en t:state 64 F)(P:state 64 F->Prop)ret:mapped en ->evaluate(commit,en)=(Some(panSem.Return ret),t) -> (forall s z,Yj z=Yj s ->P s ->P z) -> (forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z) -> (forall b u v value,(b=jset \/b=clear_storage) ->reached commit en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v) ->P en ->P t.
Proof.
intros Map Run Lift Same Step Start;pose proof(proj1 Map)as Code.
assert(Writers:Yyg commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
apply(Lift v(Yj v)eq_refl).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
exact(Step jset u v value(or_introl eq_refl)Visit Eval(Lift(Yj u)u eq_refl Inv)).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
exact(Step clear_storage u v value(or_intror eq_refl)Visit Eval(Lift(Yj u)u eq_refl Inv)). }
assert(Callees:forall fuel,Yyg commit en P(indexed_commit_callee fuel)).
{ induction fuel as[|fuel IH];intros f vs body ls rt Check Lookup u v value Visit Eval Inv;cbn[indexed_commit_callee]in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Write|Pure]|Nested].
all:try solve[exact(Writers f vs body ls rt Write Lookup u v value Visit Eval Inv)].
all:try solve[pose proof(YJ _ _ Code _ _ Visit)as C;destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);apply(Lift v(Yj v)eq_refl);exact(Same u v(path_mapped _ _ _ _ Map Visit) (@Yb3 F 10 f Pure vs body ls rt Lookup u v _ C Eval)D B(Lift(Yj u)u eq_refl Inv))].
- discriminate Nested.
- unfold lookup_code in Lookup;destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:Decl;[|discriminate Lookup].
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end; [injection Lookup as<- _ _|discriminate Lookup].
exact(YNv commit en P Code(fun _=>false)(indexed_commit_callee fuel)IH ltac:(intros p' Impossible;discriminate Impossible)p Nested u v _ Visit Eval Logic.I Inv). }
apply(Lift(Yj t)t eq_refl).
exact(YNv commit en P Code(fun _=>false)(indexed_commit_callee 4) (Callees 4%nat)ltac:(intros p Impossible;discriminate Impossible)commit commit_control en t _(reached_root _ _)Run Logic.I(Lift en(Yj en)eq_refl Start)).
Qed.
Import QbLa Qkf.
Theorem Yfqd {F}(en t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word64->Prop)key ret:let base:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbE st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in mapped en ->Ya en(strlit "addr")key ->Yca 20 owns key -> (forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet -> (forall a,watch a ->scratchStart<=w2n a \/exists b len,owns b len/\YC b len a) -> (forall a,watch a ->~(w2n log<=w2n a<w2n log+YP)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n arr+128 ->w2n log+YP<=floor ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->reg en ->commit_rows en tx fence ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->commit_rows t tx fence/\reg t/\forall a,watch a ->memory t a=memory en a.
Proof.
intros base reg Map Key Q Base Room Cover Away Before After IxLo FloorLo J Cap Init Rows Run.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
set(P:=fun s:state 64 F=>commit_rows s tx fence/\reg s/\forall a,watch a ->memory s a=memory en a).
assert(Lift:forall s z,Yj z=Yj s ->P s ->P z).
{ intros s z E(C&R&W);split;[change(commit_rows(Yj z)tx fence);now rewrite E|split].
- exact(Ygz s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R).
- intros a A;exact(eq_trans(f_equal(fun st=>memory st a)E)(W a A)). }
assert(Same:forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z).
{ intros s z Ms Data Dom Byte((S&hp&H&A) &R&W).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[split|split].
- apply(YEr s z tx fence S Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold Yn;now rewrite Gl|].
apply(YWU s z tx hp A Dom Byte);[unfold Yl;now rewrite Mem|intros;now rewrite Mem].
- refine(Yhr s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl.
- intros a Wa;rewrite Mem;exact(W a Wa). }
assert(Writers:forall b u v value,(b=jset \/b=clear_storage) ->reached commit en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v).
{ intros body u v value Kind Visit Eval(C&R&W).
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct Kind as[->| ->].
- pose proof(YnC en u commit jset(or_introl eq_refl)Code Visit)as Bind.
destruct(Yepm en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value Map Visit Key Q Base R Before After IxLo FloorLo ltac:(rewrite Bind;[exact J|cbn[transfer_table_bindings List.map List.In];tauto])ltac:(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto])C Eval)as(C1&R1&Kept).
split;[exact C1|split;[exact R1|intros a Wa]];transitivity(memory u a);[|exact(W a Wa)].
destruct(Cover a Wa)as[High|(b&len&O&Fit)];[|exact(Kept b len a O Fit(Away a Wa))].
refine(Yfqc en u v bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first value a Map _ Before After _ _ Visit Eval High).
+exact(Yd3 u bs tx msg fence first owns _(fun b len B=>Base b len(or_introl B))(proj1 R)).
+rewrite Bind;[exact J|cbn[transfer_table_bindings List.map List.In];tauto].
+rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto].
- pose proof(YRA u v value Mu(Yemk u tx fence(proj1 C))Eval)as Data.
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);exact(Same u v Mu Data D B(conj C(conj R W))). }
exact(Y15 en t P ret Map Run Lift Same Writers(conj Rows(conj Init(fun _ _=>eq_refl)))).
Qed.
Theorem Yfqe {F}(en t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word64->Prop)key ret:let base:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbE st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in mapped en ->Ya en(strlit "addr")key ->Yca 20 owns key -> (forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet -> (forall a,watch a ->exists b len,owns b len/\YC b len a) -> (forall a,watch a ->~(w2n log<=w2n a<w2n log+YP)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n arr+128 ->w2n log+YP<=floor ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->reg en ->commit_rows en tx fence ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->commit_rows t tx fence/\reg t/\forall a,watch a ->memory t a=memory en a.
Proof.
intros base reg M Key Query Included Room Cover.
exact(Yfqd en t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch key ret M Key Query Included Room(fun a W=>or_intror(Cover a W))).
Qed.
End QNX.
Module QbLb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHr QdQ Qau QbO Qa8 Qat QlD QU Qae QOE QQ QJ Qi7 Q6N Qav QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qab QN QJ.
Import lemmas.
Import QaT QaC.
Import QbI QkC Qch Qni Qfe Qfj QaS Qav SiteTracker QJ.
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Example commit_frontier_checks:check_marks[]commit_body=true/\Yg5 commit_body=true/\ excludes_site YmI YmR commit_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QNX QcB Qit QaE Qas Qdv Q5S QaC QbU Qd6.
Definition Yfqf {F}(en:state 64 F)written second:=forall hp a d,Yn en hp ->Yd6 en hp(YtM Ync written)[auth_row written a;auth_row second d] ->exists bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key,YbE en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\ Q5S.commit_rows en tx fence/\Ya en(strlit "addr")key/\Yca 20 owns key/\ (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) /\ w2n msg+176<=w2n packet/\YbF en log/\YbX bs tx log bo arr floor/\ w2n log+YP<=w2n written/\ forall row,List.In row[auth_row written a;auth_row second d] ->forall c k,YV row c k ->exists b len,owns b len/\w2n b<=w2n c/\w2n c+k<=w2n b+len.
Theorem Yfqg {F}(en t:state 64 F)written second rv:mapped en ->w2n written<=w2n second ->YiY en written second ->Yfqf en written second ->evaluate(commit_body,en)=(Some(panSem.Return rv),t) ->YiY t written second.
Proof.
intros M Order Pair Reg Run;destruct Pair as(hp&a&d&H&A&Cap&Group).
destruct(Reg hp a d H Group)as(bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&msg&fence&first&packet&stop&owns&key&R&Rows&Key&Owned&Included&Room& (J&JC) &Bounds&Before&Cover).
destruct Bounds as(BL&LB&BA&AT&AF).
set(watch:=fun cell=>exists row c k,List.In row[auth_row written a;auth_row second d] /\ YV row c k/\YC c k cell).
assert(Protected:forall cell,watch cell ->exists b len,owns b len/\YC b len cell).
{ intros cell(row&c&k&I&Seg& (Lo&Hi));destruct(Cover row I c k Seg)as(b&len&O&L&U).
exists b,len;split;[exact O|unfold YC;lia]. }
assert(Away:forall cell,watch cell ->~(w2n log<=w2n cell<w2n log+YP)).
{ intros cell(row&c&k&I&Seg& (Lo&Hi)).
pose proof(proj1(Ydo en hp row c k(proj1(proj1 Group row I))Seg))as Low.
destruct I as[<-|[<-|[]]];cbn[auth_row Yq]in Low;lia. }
destruct(Yfqe en t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch key rv M Key Owned Included Room Protected Away BL ltac:(lia)ltac:(lia)ltac:(lia)J JC R Rows Run)as(_& (Final&_) &Keep).
destruct commit_frontier_checks as(Mark&Pure&No).
destruct Final as(top&os&fs&ws0&Ptr&Al&Max&_).
assert(Init:YaK(w2n hp)(globals en))by(exists hp;exact(conj H(conj(N.le_refl _)Cap))).
destruct(YNX _ _ _ _ _(proj1 M)Mark Pure No Init Run Logic.I)as(h&P&Size).
unfold Yn in Ptr;rewrite Ptr in P;injection P as<-.
exists top,a,d;split;[exact Ptr|split;[exact Al|split;[exact(proj2 Size)|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);apply(Yyc en t hp top _ _ Group(proj1 Size)D B).
intros row c k cell I Seg In;apply Keep;exists row,c,k;auto.
Qed.
End QbLb.
Module QbLc.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QxB Qbc QnJ QY QJ Qaq SiteTracker QeL Qav Qcf QFg Q8c QQ QN QT Qac.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QHr QlD Qau Qa8.
Import QbJ9 QcZ QfZ Qdu Qab QbJE QF5 QpN Qod QaU QCr QbLJ.
Local Opaque arithmetic_reader arithmetic_read_only Ye8 bodyof Yi guestAst.
Import QbEn Qbs QbLY QbLb Qlo Q6N.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Example authorization_getter_check:Ye8 Yme(query_check 5)getter=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yfqh {F}(en t:state 64 F)written second rv:mapped en ->base_addr en=n2w sourceBase ->w2n written<=w2n second ->YiY en written second ->YfpY getter en written second ->evaluate(getter,en)=(Some(panSem.Return rv),t) ->YiY t written second.
Proof.
intros M Base Order Pair(Sets&Codes&Witness)Run.
refine(YEz getter en(fun v=>YiY v written second)Yme(query_check 5)M(fun x y _=>Y0d x y written second Order)_ _ authorization_getter_check _ t Pair Run Logic.I).
- intros q Leaf x o z Lex Live Ev Flow;destruct(evaluate_invariants _ _ _ _ Ev)as(D&_&B&_).
exact(Y0d x z written second Order(YdD no_reads YhH q Leaf x z o(Ydb _ _ _ _(proj1 M)Lex)Ev)D B Live).
- intros q f xs Ch Here x b ls rt o z Path Live Ent E Flow;pose proof(Yaa _ _ _ _ Path)as Visit.
refine(YfqX getter en written second 5 M Base Order f q xs x b ls rt o z Ch Visit Here Ent _ Live E Flow).
pose proof(YTT _ _ _ _ _ _ _ _ _ Visit Here Ent _ _(reached_root _ _))as Enter.
split;[intros v V;exact(Sets _(reached_trans _ _ _ _ _ _ Enter V))|split].
+intros v h a d V;exact(Codes _ h a d(reached_trans _ _ _ _ _ _ Enter V)).
+intros v y h cell out V;exact(Witness _ y h cell out(reached_trans _ _ _ _ _ _ Enter V)).
Qed.
Definition Yfqi:=Eval vm_compute in grow_preparation 14[strlit "increment_nonce"].
Definition Yfqj f:=existsb(fun k=>bool_decide(f=k))Yfqi.
Example nonce_avoids_evm:forallb(YaF Y8N Yfqj)(functions guestAst)=true/\excludes_site Y8N Yfqj nonce=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yfqk {F}(en t:state 64 F)written second r:mapped en ->base_addr en=n2w sourceBase ->w2n written<=w2n second ->YiY en written second -> (forall x,reached nonce en getter x ->YfpY getter x written second) -> (forall x,reached nonce en commit x ->Yfqf x written second) ->evaluate(nonce,en)=(r,t) ->Yah r ->YiY t written second.
Proof.
intros M Base Order Pair Get Commit Run Good;destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- refine(YfVY en t rv(fun v=>YiY v written second)M Pair _ _ _ _ _ Run).
+intros x z E;change(YiY(Yj x)written second ->YiY(Yj z)written second);now rewrite E.
+intros x z v At Live E;exact(Yfqh x z written second v(path_mapped _ _ _ _ M At) (eq_trans(YQX _ _ _ _ At)Base)Order Live(Get x At)E).
+intros x At(h&a&d&H&A&Cap&_);eauto.
+intros x z h top At Live Fr.
refine(Yvt x z written second h top Live(table_heap_before _ _ _ _ Fr)(table_heap_after _ _ _ _ Fr) (table_heap_aligned _ _ _ _ Fr)(table_heap_span _ _ _ _ Fr)(table_memory_domain _ _ _ _ Fr) (table_byte_order _ _ _ _ Fr) (fun c _ Hi=>table_older_words _ _ _ _ Fr c Hi)Order).
+intros x z v At Live E;exact(Yfqg x z written second v(path_mapped _ _ _ _ M At)Order Live(Commit x At)E).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YcDM(strlit "EvmErr")err(nonce,en)t Run)as(label&ex&v&At& -> &_).
pose proof(YaU _ _(proj1 nonce_avoids_evm)nonce en _ _(proj1 M)(proj2 nonce_avoids_evm)At)as Bad;discriminate Bad.
Qed.
End QbLc.
Module QbLd.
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
Open Scope N_scope.
Import alignment.
Import Qas Qau Qfw Qae QaT Qa8 QT QJ QaP Qit QdB QcB Q0i Qab QIq QHR Qww.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Definition commit_rows {F}(s:state 64 F)tx fence:=storage_before s tx fence/\exists hp,Yn s hp/\YRw s tx hp.
End QbLd.
Module QbLe.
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
Import Qas Qcy Qau Qa0 Qat Qfw Qae QaT Qa8 QT QJ QZ QaP Qbi QaQ QaE Qit QdB QbC QcB Q0i Qab QIq QHR Qww.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Definition commit_rows {F}(s:state 64 F)tx fence:=storage_before s tx fence/\exists hp,Yn s hp/\YRw s tx hp.
Import Qb8p Qfk QcN QN0.
Lemma Yfql {F}(s t:state 64 F)bs tx msg fence first owns h top spec dst log:Y7 s bs tx msg fence first owns ->Yn s h ->Yn t top ->w2n h<=w2n top ->owns log YP ->List.In spec tx_rows ->Yl s tx(record_offset spec)=Word dst ->Yf1C s dst ->memaddrs t=memaddrs s ->be t=be s ->Yyp s t h log ->Yf1C t dst.
Proof.
intros(hp&os&fs&ws&Hp&_&_&_&_&_&_&_&_&_&_&Tx&_&Group&_)H T Span Own Member Field Strong Dom Byte Write.
pose proof(eq_trans(eq_sym Hp)H)as Equal;injection Equal as<-.
destruct(Ybq s tx _ fs _ Tx Member)as(xs&q&ys&Eq& (_&Sl) &_).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q Iq)as(Rq&Apart).
assert(Addr:Yq q=dst)by(congruence).
pose proof(Strong hp q Hp Addr Rq)as Ready.
assert(After:YaS t top q).
{ eapply YrR;[|exact Span].
apply(YeU s t hp q(conj Rq Ready)Dom Byte).
intros b len a Seg[Lo Hi];pose proof(Apart _ _ _ _ Own Seg)as Far.
pose proof Rq as(Base&Width&Wide&Live).
pose proof(YcI _ _ _ _ _ _ Live Base Wide b len Seg).
apply Write;unfold YU in Far;lia. }
intros p row Ptr Same Item;pose proof(eq_trans(eq_sym T)Ptr)as Ident;injection Ident as<-.
assert(row=q)by(apply(Ya9 t top top row q Item(proj1 After));congruence).
subst row;exact(proj2 After).
Qed.
End QbLe.
Module QbLf.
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
Import Qas Qau Qa0 Qat Qfw Qae QaC QaT Qa8 QU QQ QT QJ QZ QaP Qb2 QaE Qit QdB QcB Q0i Qac Qab Qkq Qb4F QIq QHR QkY Qww Qd6 QbU Qaa.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Definition commit_rows {F}(s:state 64 F)tx fence:=storage_before s tx fence/\exists hp,Yn s hp/\YRw s tx hp.
Import QbLd Qdv QbLe Qb8p Qb8q.
Theorem Yfqm {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec dst key val rv:let base:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbE st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in mapped s ->(forall b len,base b len ->owns b len) ->YbF s log ->YbX bs tx log bo arr floor ->List.In spec tx_rows ->record_offset spec<=64 ->Yl s tx(record_offset spec)=Word dst -> ~List.In(record_offset spec)[8;24;40;56] ->Yf1C s dst ->Yca(record_key_size spec)owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->reg s ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->reg t/\forall b len a,owns b len ->YC b len a -> ~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a.
Proof.
intros base reg Ms Base(J&Cap) (Before&Bo&Arr&Tx&Floor)Member Off Slot Mut Ready Query Tab K0 Value R Run.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_&_&_&_&_&Bounds).
destruct(Y0y jset s s t h log dst key val rv Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value(reached_root _ _)Run)as(en&fin&v&top&count&Visit&Exec&End&_&T&K&V&Al&Span&_&Names&Dom&Byte&Write).
assert(Jown:owns log YP)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:Yn en top)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(YepU s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Ms R Ptr Top Al Span Before ltac:(lia)ltac:(lia)ltac:(lia)Jown Nm Dom Byte Write)as Ren.
assert(Strong:Yf1C en dst).
{ exact(Yfql s en bs tx msg fence first owns h top spec dst log(proj1 R)Ptr Top(proj1 Span)Jown Member Slot Ready Dom Byte Write). }
assert(Field:Yl en tx(record_offset spec)=Word dst).
{ rewrite<-Slot;unfold Yl;apply Write;rewrite Yo by(pose proof(w2n_lt h);lia);lia. }
destruct(Yf1F false en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop spec dst key val v owns Base(path_mapped _ _ _ _ Ms Visit)Ren Member Mut Strong Field(proj1 Query)(proj2 Query)T K V Exec)as(_&RF&Cells).
split;[exact(Ygz fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End RF)|].
intros b len a O Cell Away;change(memory(Yj t)a=memory s a);rewrite End.
exact(eq_trans(Cells b len a O Cell)(Write a ltac:(destruct Cell;pose proof(Bounds b len O);lia)Away)).
Qed.
End QbLf.
Module QbLg.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qce Qa8 Qau QT QN Qhl Qab QaT Qa0 QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Q8H QIz Qeg QjA Q0X.
Import QAq SiteTracker.
Import Permutation.
Import Qawk.
Import lemmas.
Import Qit QaP.
Import Qfk QoL.
Import Qb0V Qb0a Qbc QeX.
Local Abbreviation destroy:=(Yh guestFn_destroy_storage).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation make_key:=(Yh guestFn_sk_make).
Local Abbreviation journal_del:=(Yh guestFn_jdel).
Definition destroy_callee f:=arithmetic_reader 10 f||bool_decide(f=strlit "htab_set") ||bool_decide(f=strlit "sk_make") ||bool_decide(f=strlit "jdel").
Example destroy_directory_checks:checked_frame_control(fun _=>false)destroy_callee destroy=true/\ FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)) /\ FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(make_key,One)) /\ FLOOKUP Yi(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(journal_del,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst arithmetic_reader.
Import QUl.
End QbLg.
Module QbLh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT Qbu Qao Qaa Qjm Qec Qbb Qau Qat QcN Qfk.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem Yfqn {F}(s t:state 64 F)floor child a b buf ret:code s=Yi ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=scratchStart -> (forall r,r=a \/r=b ->forall base len,YV r base len ->YU buf 64 base len) ->YH child ->Yfs s floor child a b ->evaluate(Yh guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->Yfs t floor child a b.
Proof.
intros C Buf High ApartBuf(Low&End&_) (Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb)Run.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&Bt&_).
destruct(YjT s t buf ret C Buf ltac:(change scratchStart with 2952790016 in High;change(dimword 64)with 18446744073709551616;lia)Run)as(_&W).
assert(P:forall r,(r=a \/r=b) ->YaS s floor r ->YaS t floor r).
{ intros r Bound R;apply(YeU s t floor r R D Bt).
intros base len addr Seg(Lo&Hi);specialize(ApartBuf r Bound base len Seg);unfold YU in ApartBuf;apply W;lia. }
assert(H:forall off,off<=176 ->Y8(memory t)child off=Y8(memory s)child off).
{ intros off Small;unfold Y8;f_equal;apply W;right;change(w2n child+280<=2965299200)in End;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold Yfs;rewrite !H by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a(or_introl eq_refl)Ra)(conj(P b(or_intror eq_refl)Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
End QbLh.
Module QbLi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT Qad Qbu Qao Qjm Qbb Qau Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaT Qcy QZ QaQ.
Lemma Yfqo {F}(s:state 64 F)bs tx msg fence first owns child floor a b:Y7 s bs tx msg fence first owns ->Yfs s floor child a b ->Y8(memory s)child 168=Y8(memory s)msg 152 ->Y8(memory s)child 176=Y8(memory s)msg 160 ->forall r,r=a \/r=b ->forall buf count base len,owns buf count ->YV r base len ->YU buf count base len.
Proof.
intros(h&old&fresh&warm&H&Al&Limit&Bsf&Txf&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)C Ac St.
inversion Warm as[|? ? ? ? Ba Tail];subst;inversion Tail as[|? ? ? ? Bb End];subst;inversion End;subst.
destruct Ba as((_&Sa) &_),Bb as((_&Sb) &_).
cbn[record_offset]in Sa,Sb.
pose proof C as(Pa&Pb&Wa&Wb&Ra&Rb&_);rewrite Ac in Pa;rewrite St in Pb.
unfold Y8 in Pa,Pb;unfold Yl in Sa,Sb;rewrite Sa in Pa;rewrite Sb in Pb;cbn[theWord]in Pa,Pb.
lazymatch type of Pa with Yq a=Yq ?x=>set(account:=x)in*end.
lazymatch type of Pb with Yq b=Yq ?x=>set(storage:=x)in*end.
assert(Ia:List.In account((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(Ib:List.In storage((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(Aeq:a=account)by(exact(Ya9 s floor h a account(proj1 Ra)(proj1(proj1 Group account Ia))Pa)).
assert(Beq:b=storage)by(exact(Ya9 s floor h b storage(proj1 Rb)(proj1(proj1 Group storage Ib))Pb)).
intros r[->| ->]buf n base len Own Seg.
- rewrite Aeq in Seg;exact(proj2(proj1 Group account Ia)buf n base len Own Seg).
- rewrite Beq in Seg;exact(proj2(proj1 Group storage Ib)buf n base len Own Seg).
Qed.
Import QbLh.
Theorem Yfqp {F}(s t:state 64 F)bs tx msg fence first owns child floor a b buf ret:Y7 s bs tx msg fence first owns ->owns buf 64 ->Y8(memory s)child 168=Y8(memory s)msg 152 ->Y8(memory s)child 176=Y8(memory s)msg 160 ->code s=Yi ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->YH child ->Yfs s floor child a b ->evaluate(Yh guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->Yfs t floor child a b.
Proof.
intros Group Own Ac St C B Fr Rows Run.
pose proof Group as(h&os&fs&ws&Hp&Al&Limit&Bs&Tx&Fence&Top&First&Gb&Gt&Or&Tr&Wr&Gr&Unique&Bounds).
pose proof(Bounds buf 64 Own)as(_&_&End).
apply(Yfqn s t floor child a b buf ret C B);[change(w2n Yy)with scratchStart in Limit;lia| |exact Fr|exact Rows|exact Run].
intros r One base len Seg;exact(Yfqo s bs tx msg fence first owns child floor a b Group Rows Ac St r One buf 64 base len Own Seg).
Qed.
End QbLi.
Module QbLj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT Qae Qad Qbu Qao Qaa Qjm Qbb Qau Qat QcN Qfk.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbi QaQ QbLi QkQ Qit QaE Qa8.
Theorem Yfqq {F}(s t:state 64 F)bs tx msg fence first owns child floor a b hp top log:Y7 s bs tx msg fence first owns ->Yn s hp ->owns log YP ->Y8(memory s)child 168=Y8(memory s)msg 152 ->Y8(memory s)child 176=Y8(memory s)msg 160 ->YH child ->Yfs s floor child a b ->w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s ->YSZ s t hp top log ->Yfs t hp child a b.
Proof.
intros Group Ptr Own Ac St(Low&End&Al)Rows Limit Dom Byte Frame.
pose proof(YyR s bs tx hp msg fence first owns child floor a b Group Ptr Rows Ac St)as At.
pose proof Group as(h&os&fs&ws&H&_&Hi&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds log YP Own)as(_&_&LogEnd).
destruct At as(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
assert(P:forall r,(r=a \/r=b) ->YaS s hp r ->YaS t hp r).
{ intros r One R;apply(YeU s t hp r R Dom Byte).
pose proof R as((Base&Width&Wide&Rep) &_);intros base len addr Seg(Lo&EndWord).
pose proof(YcI s hp _ _ _ _ Rep Base Wide base len Seg)as(_&_&Bound).
pose proof(Yfqo s bs tx msg fence first owns child floor a b Group Rows Ac St r One log YP base len Own Seg)as Sep.
unfold YU in Sep;apply Frame;[left;lia|lia]. }
assert(C:forall off,off<=176 ->Y8(memory t)child off=Y8(memory s)child off).
{ intros off Small;unfold Y8;f_equal;apply Frame;change(w2n child+280<=2965299200)in End;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);change(w2n Yy)with scratchStart in Hi,Limit;[right;lia|lia]. }
unfold Yfs;rewrite !C by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a(or_introl eq_refl)Ra)(conj(P b(or_intror eq_refl)Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
End QbLj.
Module QbLk.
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
Import QQ Qaj QT QN QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qab QaA QaZd QaM QaD QaX QaE QaP Qad Qo3 Qrl Qae Qbb.
Import Qit QbL Qdm.
Import alignment.
Import QkY Qaxg.
Definition Yfqr:=Call(Some(None,None))(strlit "htab_del")[Var Local(strlit "t");Var Local(strlit "key")]:prog 64.
Theorem Yfqs {F} root(start s t:state 64 F)hp log tab key n ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->reached root start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s \/exists en fin rv next,reached root start(Yh guestFn_htab_del)en/\ evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin) /\Yj t=Yj fin/\ Ya en(strlit "t")tab/\Ya en(strlit "key")key/\ aligned 3 next/\w2n hp<=w2n next<=w2n Yy/\ globals en=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w) /\ memaddrs en=memaddrs s/\be en=be s/\YSZ s en hp next log.
Proof.
intros M H Fit Bound J Cap T K N At Run.
destruct(YeK6 root start s t hp log ret M H Fit Bound J Cap At Run)as[Same|(z&last&next&Site&Pub&Frame&Al&Size&G&D&B&Mem&L)];[left;exact Same|right].
destruct(YaE journal_increment(Seq Yfqr(panLang.Return(Const(n2w 0))))z last ret eq_refl Pub)as(u&Inc&Tail).
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(E:u=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w)z).
{ unfold journal_increment in Inc;rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc.
assert(Add:eval z(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite Nz;reflexivity).
rewrite Add in Inc;destruct(is_valid_value _ _ _ _)in Inc;[now injection Inc|discriminate Inc]. }
subst u;set(u:=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w)z)in*.
assert(AtCall:reached root start Yfqr u)by(eapply reached_child;[eapply reached_child;[exact Site|apply seq_right_run;exact Inc]|apply seq_left_run]).
destruct(YaE Yfqr _ u last ret eq_refl Tail)as(after&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&rv&fin&Args&Look&Ev&_& ->).
assert(ArgsEq:vs=[ValWord tab;ValWord key]).
{ change(extra.OPT_MMAP(eval u)[Var Local(strlit "t");Var Local(strlit "key")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;change(locals u)with(locals z)in Args.
rewrite(L _(or_introl eq_refl)),(L _(or_intror(or_introl eq_refl))),T,K in Args;now injection Args. }
subst vs;assert(C:code u=Yi).
{ pose proof(evaluate_code_invariant _ _ _ _ Ev)as Cpu;change(code fin=code u)in Cpu.
pose proof(f_equal code Frame)as Ct;change(code t=code fin)in Ct;rewrite<-Cpu,<-Ct,(evaluate_code_invariant _ _ _ _ Run);exact(proj1 M). }
assert(Fn:FLOOKUP Yi(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_del,One)))by(vm_compute;reflexivity).
pose proof Look as LL;unfold lookup_code in LL;rewrite C,Fn in LL;destruct(_&&_)%bool in LL;[injection LL as<- <- <-|discriminate LL].
lazymatch type of Ev with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(SiteEn:reached root start(Yh guestFn_htab_del)en).
{ eapply reached_child;[exact AtCall|apply called_run with(rt:=One);exists[ValWord tab;ValWord key];split;[exact Args|split;[exact Look|exact(YkA _ _ _ _ Call)]]]. }
exists en,fin,rv,next;refine(conj SiteEn(conj Ev(conj Frame(conj eq_refl(conj eq_refl(conj Al(conj Size(conj _(conj D(conj B Mem)))))))))).
change(globals z|+(strlit "journal_n",ValWord(n+n2w 1)%w)=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w));now rewrite G.
Qed.
End QbLk.
Module QbLl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QU Qae Qad Qbu Qao Qjm Qbb Qau.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaQ Qit QaE Qa8 QbLj QQ QJ Qac Qab QFv QkY Qay1 QaK QU7.
Section Journal.
Context {F}(s t:state 64 F)(bs tx msg fence first:word 64)(owns:word 64->N->Prop)(child tab hp log:word 64)(ret:panSem.v 64).
Hypothesis M:mapped s.
Hypothesis Fr:YH child.
Hypothesis Group:Y7 s bs tx msg fence first owns.
Hypothesis Ptr:Yn s hp.
Hypothesis Own:owns log YP.
Hypothesis Ac:Y8(memory s)child 168=Y8(memory s)msg 152.
Hypothesis St:Y8(memory s)child 176=Y8(memory s)msg 160.
Hypothesis J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log).
Hypothesis Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)).
Hypothesis T:Ya s(strlit "t")tab.
Context(floor:word 64)(a b row:table_instance).
Hypothesis Seed:Yfs s floor child a b.
Hypothesis Target:Yq row=tab.
Hypothesis Ready:Ybi s hp row.
Hypothesis ApartA:Yav(YV a)row.
Hypothesis ApartB:Yav(YV b)row.
Hypothesis ApartLog:Yav(fun p size=>p=log/\size=YP)row.
Local Lemma Yfqt:w2n hp<=w2n Yy/\w2n log+YP<=dimword 64.
Proof.
destruct Group as(h&os&fs&ws&H&_&Hi&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-;pose proof(Bounds log YP Own)as(_&_&Bound);pose proof(w2n_lt hp);lia.
Qed.
Local Lemma Yfqu en last rv top count:mapped en ->Ya en(strlit "t")tab ->w2n hp<=w2n top<=w2n Yy ->globals en=(globals s|+(strlit "heap_ptr",ValWord top))|+(strlit "journal_n",ValWord count) ->memaddrs en=memaddrs s ->be en=be s ->YSZ s en hp top log -> ((exists k v,Ya en(strlit "key")k/\Ya en(strlit "value")v/\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),last)) \/evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),last)) ->Yfs last hp child a b.
Proof.
intros Mapped Tab(Grow&Hi)G D B W E.
pose proof(Yfqq s en bs tx msg fence first owns child floor a b hp top log Group Ptr Own Ac St Fr Seed Hi D B W)as R.
pose proof(YebR s en hp top log row Ready ApartLog Grow D B W)as Live.
assert(H:Yn en top)by(unfold Yn;rewrite G,!FLOOKUP_UPDATE;reflexivity).
rewrite<-Target in Tab;exact(YeKl en last hp top child a b row rv R Fr Grow Live ApartA ApartB H Hi Mapped Tab E).
Qed.
Theorem Yfqv key value:Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->Yfs t hp child a b.
Proof.
intros Key Value Run;destruct Yfqt as(Fit&Bound).
destruct(YEH _ s s t hp log tab key value ret M Ptr Fit Bound J Cap T Key Value(reached_root _ _)Run)as(en&last&rv&top&n&At&E&Frame&_&Tab&K&V&_&Size&_&G&D&B&W).
apply(YdDI last t hp child a b(f_equal(@memory _ _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame)).
apply(Yfqu en last rv top _(path_mapped _ _ _ _ M At)Tab Size G D B W);left;exists key,value;auto.
Qed.
End Journal.
End QbLl.
Module QbLm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QU Qbu Qao Qbb Qau.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaQ Qit QaE Qa8 QQ QJ Qab QGU QAQ QbLl.
Section JournalEntry.
Context {F}(s t:state 64 F)(bs tx hp log buf msg fence first child tab kind:word 64)(outer:table_instance)(rows:list table_instance)(owns:word 64->N->Prop)(ret:panSem.v 64).
Hypothesis M:mapped s.
Hypothesis Fr:YH child.
Hypothesis Group:Y7 s bs tx msg fence first owns.
Hypothesis Tx:owns tx 72.
Hypothesis Log:owns log YP.
Hypothesis Reg:forall r,List.In r rows ->forall b n,YV r b n ->owns b n.
Hypothesis Dir:YnB s tx hp log buf outer rows.
Hypothesis Ac:Y8(memory s)child 168=Y8(memory s)msg 152.
Hypothesis St:Y8(memory s)child 176=Y8(memory s)msg 160.
Hypothesis Known:Yw9 s tx(Yq outer)rows tab kind.
Hypothesis T:Ya s(strlit "t")tab.
End JournalEntry.
End QbLm.
Module QbLn.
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
Import QQ QaX.
Import SourceSemantics.
Import Qac QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import Qac Qhf QbY Qab Qau Qfw Qa0 Qa8.
Import alignment.
Import Qg7 ProtectedGlobal.
Import Qao Qbu QaQ QkQ Qb0a Qac QjM Qad3.
Theorem Yfqw {F}(start s t:state 64 F)bs tx msg fence first owns child ret:mapped start ->reached(Yh guestFn_destroy_storage)start(Yh guestFn_htab_set)s ->Y7 s bs tx msg fence first owns ->YH child ->Y8(memory s)child 168=Y8(memory s)msg 152 ->Y8(memory s)child 176=Y8(memory s)msg 160 ->YD6 s child ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YD6 t child.
Proof.
intros M Visit Group Fr Ac St(floor&a&b&Bound&Rows)Run.
pose proof Group as(hp&os&fs&ws&Ptr&Al&Lim&Bs&Tx&Fence&Top&First&Gb&Ts&O&T&W&Gr&Unique&Bounds).
destruct(Y3k start s tx(proj1 M)Visit Ts)as(tab&addr&_&Field&Tab&Key&Val).
pose proof(YyR s bs tx hp msg fence first owns child floor a b Group Ptr Rows Ac St)as At.
exists hp,a,b;split;[exact Bound|].
apply(YdBJ s t bs tx msg fence first owns child hp a b transaction_fields(Build_record_table 24 52 56 32)tab addr(n2w 1)ret Group Ptr At Fr Ac St);[discriminate|unfold owner_rows,tx_rows;cbn;tauto|exact Field|exact(path_mapped _ _ _ _ M Visit)|exact Tab|exact Key|exact Val|exact Run].
Qed.
End QbLn.
Module QbLo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeX QJ Qab Qbc QN QT.
Open Scope N_scope.
Local Definition set_body:=Yh guestFn_set_account.
Local Definition delete_storage_body:=Yh guestFn_destroy_storage.
Local Definition destroy_body:=Yh guestFn_destroy_account.
Local Definition commit_body:=Yh guestFn_modify_state_commit.
Local Definition account_writes f:bool:=bool_decide(f=strlit "set_account")||bool_decide(f=strlit "destroy_storage").
Local Definition commit_calls f:bool:=account_writes f||bool_decide(f=strlit "destroy_account")||arithmetic_reader 8 f.
Local Example commit_control_checked:checked_frame_control(fun _=>false)account_writes destroy_body=true/\ checked_frame_control(fun _=>false)commit_calls commit_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example commit_leaf_declarations:FLOOKUP Yi(strlit "set_account")=Some([(strlit "addr",One);(strlit "a",One)],(set_body,One)) /\ FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(delete_storage_body,One)) /\ FLOOKUP Yi(strlit "destroy_account")=Some([(strlit "addr",One)],(destroy_body,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yi evaluate.
Import QjM.
Section Rows.
Context {F}(s t:state 64 F)(child:word 64)(ret:panSem.v 64).
Local Abbreviation P:=(fun u:state 64 F=>YD6 u child).
Hypothesis C:code s=Yi.
Hypothesis Leaves:forall b en last rv, (b=set_body \/b=delete_storage_body) ->reached commit_body s b en ->evaluate(b,en)=(Some(panSem.Return rv),last) ->P en ->P last.
End Rows.
End QbLo.
Module QbLp.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QN QT QJ Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaP Qac Qae Qab QMU QAQ QaE QaxU.
Import ProtectedGlobal.
Import QNe Qat.
Import QaT.
Import QGU Qa8 Qaxm.
Import Parameters.
Import QAQ QaK Qit QMU QNe Qb0c Qb0e Qb0f QU7 QbLk QmE.
Theorem Yfqx {F}(s t:state 64 F)tx hp log buf outer rows n tab addr ret:mapped s ->w2n tx+72<=w2n hp ->88<=w2n tx ->88<=w2n log ->w2n log+YP<=w2n tx ->YnB s tx hp log buf outer rows ->YebK s tx hp log outer rows n ->Ya s(strlit "t")tab ->Ya s(strlit "key")addr ->Yw9 s tx(Yq outer)rows tab hp ->YeJb s tx hp log outer rows ->YBL(Yh guestFn_jdel)s log ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->exists top c,w2n hp<=w2n top/\(c=n \/w2n c=w2n n+1) /\YnB t tx top log buf outer rows/\YebK t tx top log outer rows c.
Proof.
intros M End Tx Low Hi D Hist T K Good(r&Target&Ready&Apart)U Run.
unfold Ya in Target;rewrite T in Target;injection Target as Id;subst tab.
pose proof D as(_&_&_&_&H&Fit&Log&Limit&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&BE&_).
destruct(Yfqs _ s s t hp log(Yq r)addr n ret M H Fit ltac:(pose proof(w2n_lt hp);lia)Log Limit T K(proj1 Hist)(reached_root _ _)Run)as[Same|(en&fin&rv&next&At&Ev&Exit&Te&Ke&Al&Size&G&Dom&Byte&Mem)].
- pose proof(f_equal snd Same:globals t=globals s)as Names;pose proof(f_equal fst Same:memory t=memory s)as Memory.
assert(Final:Yn t hp)by(unfold Yn;rewrite Names;exact H).
assert(Dt:YnB t tx hp log buf outer rows).
{ apply(YeJG s t tx hp hp log buf outer rows D End Final(proj1(proj2(proj2(proj2 D))))ltac:(lia));[intros;rewrite Names;reflexivity|exact Domain|exact BE|intros;rewrite Memory;reflexivity]. }
destruct(YebP true s t tx hp hp log buf outer rows n(Yq r)addr ret M End Low D Hist T K Good U Run Final ltac:(intros;rewrite Memory;reflexivity))as(c&Choice&Last).
exists hp,c;exact(conj(N.le_refl _) (conj Choice(conj Dt Last))).
- destruct(YebQ s en tx hp next log buf outer rows(n+n2w 1)%w D End Hi Al Size G Dom Byte Mem)as(Dir&Words).
assert(Re:Ybi en next r).
{ refine(YebR s en hp next log r Ready _(proj1 Size)Dom Byte Mem).
intros b len d k Own Seg;exact(Apart b len d k(or_intror Own)Seg). }
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YeJc en fin tx next log buf outer rows rv Dir Tx ltac:(lia)Low ltac:(lia)Me(ex_intro _ r(conj Te(conj Re Apart)))(or_intror Ev))as(top&Grow&Done&_).
pose proof(YeJQ fin t _ _ _ _ _ _ Exit Done)as Dt.
pose proof Dt as(_&_&_&_&Ht&_).
assert(Word:forall a,YC tx 72 a ->memory t a=memory s a).
{ intros a Cell;rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<-(Words a Cell).
apply(YwH en fin r next rv Re(proj1 Me)Te Ev).
intros(b&len&Seg&L&R);pose proof(Apart tx 72 b len(or_introl(or_introl(conj eq_refl eq_refl)))Seg)as Gap;unfold YU in Gap;unfold YC in Cell;lia. }
destruct(YebP true s t tx hp top log buf outer rows n(Yq r)addr ret M End Low D Hist T K Good U Run Ht Word)as(c&Choice&Last).
exists top,c;split;[lia|exact(conj Choice(conj Dt Last))].
Qed.
End QbLp.
Module QbLq.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QN QT QJ Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QaP Qab.
Import ProtectedGlobal.
Import Qaf.
Import QaT.
Import Qa8.
Import Parameters.
Import QG Qit Qaxb QbL.
Import list.
Lemma Yfqy {F}(deleting:bool)(start s:state 64 F):let body:=if deleting then Yh guestFn_jdel else Yh guestFn_jset in code start=Yi ->reached QG.entry_call start body s ->exists tab key,Ya s(strlit "t")tab/\Ya s(strlit "key")key/\ (deleting=false ->exists val,Ya s(strlit "value")val).
Proof.
intros body C At.
assert(Kind:body=Yh guestFn_jset \/body=Yh guestFn_jdel)by(destruct deleting;auto).
destruct(YeJu start s body C Kind At)as(k&f&x&xs&caller&ls&rt&Path&N&_& (vs&Args&Lookup&Tick) & ->).
unfold journal_name in N;apply Bool.orb_true_iff in N as[N|N];apply bool_decide_spec in N;subst f;unfold lookup_code in Lookup;rewrite(YJ _ _ C _ _ Path)in Lookup.
- assert(D:FLOOKUP Yi(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_jset,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_&&_)%bool eqn:Shape in Lookup;[injection Lookup as Ebody Els Ert;subst ls|discriminate Lookup].
apply andb_true_iff in Shape as(_&Types);apply bool_decide_spec in Types.
inversion Types as[|? a ? ? A Rest1];subst.
inversion Rest1 as[|? b ? ? B Rest2];subst.
inversion Rest2 as[|? c ? ? V Rest3];subst.
inversion Rest3;subst.
destruct(YfD a(eq_sym A))as(tab& ->).
destruct(YfD b(eq_sym B))as(key& ->).
destruct(YfD c(eq_sym V))as(value& ->).
exists tab,key;split;[reflexivity|split;[reflexivity|intro;exists value;reflexivity]].
- assert(D:FLOOKUP Yi(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_jdel,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_&&_)%bool eqn:Shape in Lookup;[injection Lookup as BodyEq Els Ert;subst ls|discriminate Lookup].
assert(Del:deleting=true)by(destruct deleting;[reflexivity|discriminate BodyEq]).
apply andb_true_iff in Shape as(_&Types);apply bool_decide_spec in Types.
inversion Types as[|? a ? ? A Rest1];subst.
inversion Rest1 as[|? b ? ? B Rest2];subst.
inversion Rest2;subst.
destruct(YfD a(eq_sym A))as(tab& ->).
destruct(YfD b(eq_sym B))as(key& ->).
exists tab,key;split;[reflexivity|split;[reflexivity|discriminate]].
Qed.
End QbLq.
Module QbLr.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qa8 Qau QT QU QN Qhl Qab QaT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import QaP.
Import QG QDH.
Import QaT.
Import Qaxb.
Import QbL Qit.
Lemma Yfqz {F}(s:state 64 F)f x xs ls rt:code s=Yi ->journal_name f=true ->QJ.entry_call s f(x::xs)(Yh guestFn_jset)ls rt ->f=strlit "jset" /\exists tab,Ya(set_locals ls(dec_clock s))(strlit "t")tab/\eval s x=Some(ValWord tab).
Proof.
intros C Name(vs&Args&Lookup&Tick).
change(extra.OPT_MMAP(eval s)(x::xs)=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;destruct(eval s x)as[v|]eqn:E in Args;[|discriminate Args].
destruct(extra.OPT_MMAP(eval s)xs)as[tail|]in Args;[|discriminate Args];injection Args as<-.
unfold journal_name in Name;apply Bool.orb_true_iff in Name as[N|N];apply bool_decide_spec in N;subst f;unfold lookup_code in Lookup;rewrite C in Lookup.
- assert(D:FLOOKUP Yi(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_jset,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_&&_)%bool eqn:G in Lookup;[injection Lookup as<- <-|discriminate Lookup].
apply andb_true_iff in G as(_&Types);apply bool_decide_spec in Types;inversion Types as[|a b aa bb Sh Rest];subst.
destruct(YfD v(eq_sym Sh))as(tab& ->);split;[reflexivity|exists tab;destruct tail as[|a[|b rest]];split;congruence||reflexivity].
- assert(D:FLOOKUP Yi(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_jdel,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_&&_)%bool in Lookup;discriminate Lookup.
Qed.
End QbLr.
Module QbLs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import panLang.
Import Ast.
Import QN QT Qao Qbb Qau.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qit Qa8 QJ Qab QbLl Qaxb.
Local Abbreviation direct_set off key value:=(panLang.Call(Some(None,None))(strlit "jset")[YeJq off;key;value]).
End QbLs.
Module QbLt.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qce Qa8 Qau QT QU QN Qhl Qab QaT Qa0 QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Q8H QIz Qeg QjA Q0X.
Import QAq SiteTracker.
Import Permutation.
Import Qawk.
Import lemmas.
Import Qit QaP.
Import Qfk QoL.
Import Qb0V Qb0a.
Local Abbreviation destroy:=(Yh guestFn_destroy_storage).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation make_key:=(Yh guestFn_sk_make).
Local Abbreviation journal_del:=(Yh guestFn_jdel).
Import QUl QbLg Qao.
Import alignment.
Import Qaxb QkN QnA.
Import lemmas.
Definition Yfr0:prog 64:=panLang.Call(Some(None,None))(strlit "jset")[YeJq 48;Var Local(strlit "h");Var Local(strlit "sl")].
Definition Yfr1:prog 64:=Seq(Store(Var Local(strlit "sl"))(Var Local(strlit "code"))) (Seq(Store(increment(strlit "sl")(n2w 8))(Var Local(strlit "code_len")))Yfr0).
Definition YI7:prog 64:=DecCall(strlit "sl")One(strlit "alloc")[Const(n2w 16)]Yfr1.
Local Lemma Yfr2 {F}(s t:state 64 F)de ve addr word:eval s de=Some(ValWord addr) ->eval s ve=Some(ValWord word) ->evaluate(Store de ve,s)=(None,t) ->locals t=locals s/\globals t=globals s/\forall p,p<>addr ->memory t p=memory s p.
Proof.
intros D V E;pose proof(Yac7 s t de ve addr(panSem.Word word)D V E)as W.
destruct(store_step de ve s t None E)as[(X&_)|(_&d&v&m&_&_&_& ->)];[discriminate X|exact(conj eq_refl(conj eq_refl W))].
Qed.
End QbLt.
Module QJi.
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
Import Qbq QaX Qcu Qeg.
Import ProtectedGlobal.
Import Qrl Qbb QJ.
Import lemmas.
Import extra.
Import QaP Qau Qa8.
Definition Yjj:=match Yh guestFn_set_code with|DecCall _ _ _ _(Seq _(DecCall _ _ _ _ updates))=>updates|_=>panLang.Skip end.
End QJi.
Module Q6o.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QJ Qao QJi.
Import asm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Y7w:exp 64:=Cmp Equal(Var Local(strlit "eq")) (panLang.Const(n2w 0)).
Definition Yfr3:=match Yjj with Seq _(DecCall _ _ _ _ body)=>body|_=>panLang.Skip end.
End Q6o.
Module QbLu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao QfG QaH QJ Qa4 FrameIterationWork QaR Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao FrameIterationWork.
Import Parameters.
Import Qbq QaX Qcu Qeg.
Import ProtectedGlobal.
Import Qrl Qbb QJ.
Import lemmas.
Import extra.
Definition Y0J:prog 64:=Seq(Call(Some(Some(Local,strlit "a"),None))(strlit "acct_copy")[Var Local(strlit "a")]) (Seq(Store(increment(strlit "a")(n2w 48))(Var Local(strlit "h"))) (Seq(Call(Some(None,None))(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")])(panLang.Return(Const(n2w 0))))).
End QbLu.
Module Q68.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qao Qaa QfG QaH QJ Qaf Qa4 FrameIterationWork QaR Qab QaA QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao Qaa FrameIterationWork.
Import Parameters.
Import Qbq QaX Qcu Qeg.
Import ProtectedGlobal Qa2.
Import Qae Qbk QaA Qaa Qad Qrl Qbb QJ.
Import lemmas.
Import extra.
Import QbLu QajA Qbs QbLt Qab Qsy.
Local Definition copy_a:prog 64:=Call(Some(Some(Local,strlit "a"),None))(strlit "acct_copy")[Var Local(strlit "a")].
Local Example copy_names:forallb(fun key=>call_global_check key(preserves_key key 5)copy_a)[strlit "bal_accounts";strlit "bal_idx_accts"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yfr4 {F}(s t:state 64 F)hp hash ret:mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Ya s(strlit "h")hash ->evaluate(Y0J,s)=(Some(panSem.Return ret),t) ->exists en fin value,reached Y0J s(Yh guestFn_modify_state_commit)en/\ (forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) /\ Ya en(strlit "a")hp/\table_heap_frame s en hp(Yab hp(n2w 56)) /\ (forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts"] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\ evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return value),fin) /\Yj t=Yj fin/\forall a,scratchStart<=w2n a ->memory en a=memory s a.
Proof.
intros M H Al Fit Hv Run.
unfold Y0J in Run.
lazymatch type of Run with evaluate(Seq ?q ?rest,_)=_=>destruct(YdA q rest s _ _(Ynh q eq_refl)Run)as(u&Copy&Tail);pose proof(reached_child Y0J s _ _ _ _(reached_root _ _)(seq_right_run q rest s u Copy))as At end.
destruct(YdbC s u(strlit "a")hp M H Al Fit Copy)as(Au&End&_&Fm&HighCopy).
assert(Hu:Ya u(strlit "h")hash)by(unfold Ya;rewrite(Ymy(strlit "h")copy_a eq_refl s u None Copy I);exact Hv).
lazymatch type of Tail with evaluate(Seq ?q ?rest,_)=_=>destruct(YdA q rest u _ _(Ynh q eq_refl)Tail)as(v&Put&Next);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest u v Put))as St end.
assert(Dest:eval u(increment(strlit "a")(n2w 48))=Some(ValWord(hp+n2w 48)%w))by(exact(Ybg u _ _ _ Au)).
destruct(QbLt.Yfr2 u v(increment(strlit "a")(n2w 48)) (Var Local(strlit "h")) (hp+n2w 48)%w hash Dest Hu Put)as(Loc&G&W).
destruct(evaluate_invariants _ _ _ _ Put)as(D&_&Bt&_).
assert(Updated:table_heap_frame s v hp(Yab hp(n2w 56))).
{ destruct Fm as[Old New Align Span Bs Ts Dom Byte Older].
constructor;[exact Old|unfold Yn;now rewrite G|exact Align|exact Span|now rewrite G|now rewrite G|exact(eq_trans D Dom)|exact(eq_trans Bt Byte)|].
intros x Bound;rewrite W;[exact(Older x Bound)|intros ->;rewrite Yo in Bound by(pose proof(w2n_lt Yy);lia);lia]. }
lazymatch type of Next with evaluate(Seq ?q ?rest,_)=_=>destruct(YdA q rest v _ _(Ynh q eq_refl)Next)as(z&Commit&Ret);pose proof(reached_child _ _ _ _ _ _ St(seq_left_run q rest v))as Site end.
destruct(Ydi v z None _ _ Commit)as(p&ls&sh&value&fin&Ent&Body&Last&Nm).
pose proof(reached_child _ _ _ _ _ _ Site(called_run _ _ _ _ _ _ _ Ent))as Visit.
pose proof Ent as(args&Get&Look&Tick).
assert(Fs:FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(Yh guestFn_modify_state_commit,One)))by(vm_compute;reflexivity).
assert(Acopy:Ya v(strlit "a")hp)by(unfold Ya;now rewrite Loc).
cbn[extra.OPT_MMAP eval]in Get;rewrite Acopy in Get;destruct(FLOOKUP(locals v)(strlit "addr"))as[addr|]eqn:Addr in Get;[injection Get as<-|discriminate Get].
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ Site),Fs in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
pose proof(Yp5 _ _ _ Ret)as ->.
eexists;exists fin,value;refine(conj Visit(conj _(conj eq_refl(conj _(conj _(conj Body(conj Last _))))))).
- intros key Key;unfold Ya in Key;rewrite Loc,(Ymy(strlit "addr")copy_a eq_refl s u None Copy I),Key in Addr;injection Addr as<-;reflexivity.
- eapply(Yd3R s v);[reflexivity|exact Updated].
- intros key K;change(FLOOKUP(globals v)key=FLOOKUP(globals s)key);rewrite G.
pose proof copy_names as All;rewrite forallb_forall in All;exact(YbN key _(YbK key 5)copy_a(All key K)s u None(proj1 M)Copy).
- intros a High;change(memory v a=memory s a);rewrite W;[exact(HighCopy a High)|].
intros ->;pose proof(proj2(table_heap_span _ _ _ _ Fm))as Bound.
change(w2n(Yab hp(n2w 56))<=2952790016)in Bound;change(2952790016<=w2n(hp+n2w 48)%w)in High;rewrite Yo in High by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem Yfr5 {F}(s t:state 64 F)hp hash ret:mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Ya s(strlit "h")hash ->evaluate(Y0J,s)=(Some(panSem.Return ret),t) ->exists en fin value,reached Y0J s(Yh guestFn_modify_state_commit)en/\ (forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) /\ Ya en(strlit "a")hp/\table_heap_frame s en hp(Yab hp(n2w 56)) /\ (forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts"] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\ evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return value),fin) /\Yj t=Yj fin.
Proof.
intros M HP Al Fit Hash Run;destruct(Yfr4 s t hp hash ret M HP Al Fit Hash Run)as(en&fin&v&At&Key&A&Heap&Names&E&Last&_).
exists en,fin,v;auto 12.
Qed.
Import QkC.
End Q68.
Module QbLv.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qce Qa8 Qau Qbk Qad QT QU QQ QN Qhl Qab QaT Qa0 QJ Qaa Qae Qaf.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Q8H QIz Qeg QjA Q0X.
Import QAq SiteTracker.
Import Permutation.
Import Qawk.
Import lemmas.
Import Qit QZ QaP.
Import Qfk QoL.
Import QG Qb0V Qb0a.
Local Abbreviation destroy:=(Yh guestFn_destroy_storage).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation make_key:=(Yh guestFn_sk_make).
Local Abbreviation journal_del:=(Yh guestFn_jdel).
Import QUl QbLg Qao QbLo QG.
Import alignment.
Import QaZ Qba Qbj Qaxb QaB Qtj.
Import lemmas.
Import QbLt Qak QbLr Qaxc Qbk Qbs QlD Qab.
Theorem Yfr6 {F}(s t:state 64 F)hp tx hash codeptr n:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Ya s(strlit "h")hash ->Ya s(strlit "code")codeptr ->Ya s(strlit "code_len")n ->evaluate(YI7,s)=(None,t) ->exists en fin val tab,reached YI7 s(Yh guestFn_jset)en/\ Ya en(strlit "t")tab/\Ya en(strlit "key")hash/\Ya en(strlit "value")hp/\ Yl en tx 48=Word tab/\table_heap_frame s en hp(Yab hp(n2w 16)) /\ (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\ evaluate(Yh guestFn_jset,en)=(Some(panSem.Return val),fin) /\Yj t=Yj fin/\forall a,w2n Yy<=w2n a ->memory en a=memory s a.
Proof.
intros Ms H Fit Ts Hs Code Len Run;pose proof(reached_root YI7 s)as At.
destruct(Yhp _ _ _ _ _ s t Run)as(args&p&ls&sh&val&z&last&Args&Look&Al&Stores& ->).
change(Some[ValWord(n2w 16)]=Some args)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
assert(Tick:clock s<>0)by(exact(YH1 _ _ _ _ _ s _ Run)).
assert(Ent:QJ.entry_call s(strlit "alloc")[Const(n2w 16)]p ls sh)by(exists[ValWord(n2w 16)];auto).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?en)=_=>destruct(YdX en z(n2w 16)val(proj1 Ms)eq_refl Al)as(base&P&Size&Hi& -> &Mem&G)end.
change(Yn s base)in P;unfold Yn in H,P;rewrite H in P;injection P as<-;specialize(Size Fit);change(w2n hp+16<=w2n(Yab hp(n2w 16)))in Size.
pose proof(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ _ _ _ _ _ _ Ent Al eq_refl eq_refl))as Start.
lazymatch type of Stores with evaluate(_,?entry)=_=>set(b:=entry)in*end.
assert(Sl:Ya b(strlit "sl")hp)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Cb:Ya b(strlit "code")codeptr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Code).
assert(Nb:Ya b(strlit "code_len")n)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
destruct(Ya2 _ _ _ _ Stores)as(u&S0&Tail);destruct(Ya2 _ _ _ _ Tail)as(v&S8&Put).
destruct(QbLt.Yfr2 b u(Var Local(strlit "sl"))(Var Local(strlit "code"))hp codeptr Sl Cb S0)as(Lu&Gu&W0).
assert(Su:Ya u(strlit "sl")hp)by(unfold Ya;rewrite Lu;exact Sl).
assert(Nu:Ya u(strlit "code_len")n)by(unfold Ya;rewrite Lu;exact Nb).
destruct(QbLt.Yfr2 u v(increment(strlit "sl")(n2w 8))(Var Local(strlit "code_len")) (hp+n2w 8)%w n(Ybg _ _ _ _ Su)Nu S8)as(Lv&Gv&W8).
pose proof(reached_child _ _ _ _ _ _ Start(seq_right_run _ _ _ _ S0))as Next.
pose proof(reached_child _ _ _ _ _ _ Next(seq_right_run _ _ _ _ S8))as Visit.
assert(Global:globals v=globals s|+(strlit "heap_ptr",ValWord(Yab hp(n2w 16))))by(rewrite Gv,Gu;exact G).
assert(Ptr:Yn v(Yab hp(n2w 16)))by(unfold Yn;rewrite Global,FLOOKUP_UPDATE;reflexivity).
pose proof(Qba.YbJ _ _ _ _ Visit)as D.
pose proof(Qbj.reached_byte_order _ _ _ _ Visit)as B.
assert(Keep:forall addr,w2n addr+8<=w2n hp \/scratchStart<=w2n addr ->memory v addr=memory s addr).
{ intros addr Bound;rewrite W8,W0;[exact(f_equal(fun m=>m addr)Mem)|intro Eq;subst addr;change(w2n Yy)with scratchStart in Hi;lia|intro Eq;subst addr;rewrite Yo in Bound by(change(dimword 64)with 18446744073709551616;change(w2n Yy)with 2952790016 in Hi;lia);change(w2n Yy)with scratchStart in Hi;lia]. }
destruct(Ydi v last None _ _ Put)as(pc&env&rt&value&fin&EntJ&Body&Last&_).
pose proof(reached_child _ _ _ _ _ _ Visit(called_run _ _ _ _ _ _ _ EntJ))as Enter.
pose proof(YJ _ _(proj1 Ms)_ _ Visit)as Cv.
assert(Fs:FLOOKUP Yi(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_jset,One)))by(vm_compute;reflexivity).
pose proof EntJ as(vs&Av&Lk&_);pose proof(Yak v _ _ _ _ _ _ _ _ Cv Fs Lk)as ->.
destruct(Yfqz v(strlit "jset")(YeJq 48)[Var Local(strlit "h");Var Local(strlit "sl")]env rt Cv eq_refl EntJ)as(_&tab&Tab&Tv).
assert(Hv:Ya v(strlit "h")hash).
{ unfold Ya;rewrite Lv,Lu;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hs. }
assert(Sv:Ya v(strlit "sl")hp)by(unfold Ya;rewrite Lv;exact Su).
change(extra.OPT_MMAP(eval v)[YeJq 48;Var Local(strlit "h");Var Local(strlit "sl")]=Some vs)in Av.
cbn[extra.OPT_MMAP]in Av;rewrite Tv in Av;cbn[eval]in Av;rewrite Hv,Sv in Av;injection Av as<-.
unfold lookup_code in Lk;rewrite Cv,Fs in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <-|discriminate Lk].
assert(TvName:FLOOKUP(globals v)(strlit "ts")=Some(ValWord tx))by(rewrite Global,FLOOKUP_UPDATE;exact Ts).
pose proof(YeJv v tx 48 tab TvName Tv)as Slot.
eexists;exists fin,value,tab;refine(conj Enter(conj Tab(conj eq_refl(conj eq_refl(conj(proj2 Slot)(conj _(conj _(conj Body(conj Last _))))))))).
- constructor;[exact H|exact Ptr|apply Ymf|lia| | |exact D|exact B|intros;apply Keep;auto];lazymatch goal with|- _=FLOOKUP(globals s)?k=>change(FLOOKUP(globals v)k=FLOOKUP(globals s)k);rewrite Global,FLOOKUP_UPDATE;reflexivity end.
- intros k Ne;change(FLOOKUP(globals v)k=FLOOKUP(globals s)k);rewrite Global,FLOOKUP_UPDATE;destruct(decide _);congruence.
- intros a High;apply Keep;right;exact High.
Qed.
Theorem Yfr7 {F}(s t:state 64 F)hp tx hash codeptr n:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Ya s(strlit "h")hash ->Ya s(strlit "code")codeptr ->Ya s(strlit "code_len")n ->evaluate(YI7,s)=(None,t) ->exists en fin val tab,reached YI7 s(Yh guestFn_jset)en/\ Ya en(strlit "t")tab/\Ya en(strlit "key")hash/\Ya en(strlit "value")hp/\ Yl en tx 48=Word tab/\table_heap_frame s en hp(Yab hp(n2w 16)) /\ (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\ evaluate(Yh guestFn_jset,en)=(Some(panSem.Return val),fin) /\Yj t=Yj fin.
Proof.
intros M HP Max Ts Hash Code Len Run;destruct(Yfr6 s t hp tx hash codeptr n M HP Max Ts Hash Code Len Run)as(en&fin&v&tab&V&T&K&N&Slot&Heap&Names&E&Last&_).
exists en,fin,v,tab;auto 12.
Qed.
End QbLv.
Module QbLw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QJ Qaf QY QQ Qao QbLt QJi QcV Qsy QbB QU QaA QBA.
Import asm.
Import extra.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Q6o Q68 QbLv Qbs Qab QZ Qsy QU Qac Qad Qae.
Open Scope N_scope.
Section Updates.
Context {F:Type}(s:state 64 F)(P:state 64 F->Prop)(tx ptr n hash:word 64).
Local Abbreviation root:=Yjj.
Hypothesis M:mapped s.
Hypothesis Same:forall x y,Yj y=Yj x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,Yn x hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yy.
Hypothesis Transfer:forall x y hp top,mapped x ->table_heap_frame x y hp top -> (forall k,List.In k[strlit "bal_accounts";strlit "bal_idx_accts"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->P x ->P y.
Hypothesis Publish:forall x y v tab desc,reached root s(Yh guestFn_jset)x ->Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->Yl x tx 48=Word tab ->P x ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->P y.
Hypothesis Account:forall b x y v,(b=Yh guestFn_get_account \/b=Yh guestFn_modify_state_commit) ->reached root s b x ->(forall key,Ya s(strlit "addr")key ->Ya x(strlit "addr")key) ->P x ->evaluate(b,x)=(Some(panSem.Return v),y) ->P y.
Theorem Yfr8 t ret:FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Ya s(strlit "h")hash ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")n ->evaluate(root,s)=(Some(panSem.Return ret),t) ->P s ->P t.
Proof.
intros Ts Hash Code Len Run Ps.
set(g:=If Y7w YI7 panLang.Skip).
set(q:=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]Yfr3).
change(evaluate(Seq g q,s)=(Some(panSem.Return ret),t))in Run.
assert(Exit:forall(u v:state 64 F)w,evaluate(g,u)<>(Some(panSem.Return w),v)).
{ intros u v w E;exact(no_return_sound(g,u)eq_refl _ _ E w eq_refl). }
destruct(YdA g q s t ret Exit Run)as(u&Test&Rest).
pose proof(reached_root Yjj s)as Root.
pose proof(reached_child _ _ _ _ _ _ Root(seq_left_run g q s))as Guard.
pose proof(reached_child _ _ _ _ _ _ Root(seq_right_run g q s u Test))as Next.
assert(Pu:P u).
{ destruct(Yq9 _ _ _ _ Test)as[(flag&V&NZ&Install)| ->];[|exact Ps].
assert(Site:reached root s YI7 s).
{ eapply reached_child;[exact Guard|];pose proof(branch_run Y7w YI7 panLang.Skip s flag V)as B.
destruct(bool_decide(flag=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|exact B]. }
destruct(Heap s Ps)as(hp&H&Al&Max).
destruct(Yfr7 s u hp tx hash ptr n M H Max Ts Hash Code Len Install)as(x&fin&v&tab&Visit&T&K&Val&Slot&Fm&G&Ev&Back).
apply(Same fin u Back).
exact(Publish x fin v tab hp(reached_trans _ _ _ _ _ _ Site Visit)T K Val Slot(Transfer s x _ _ M Fm ltac:(intros k[<-|[<-|[]]];apply G;discriminate)Ps)Ev). }
assert(Address:forall key,Ya s(strlit "addr")key ->Ya u(strlit "addr")key)by(intros key K;unfold Ya;rewrite(Ymy(strlit "addr")g eq_refl _ _ _ Test I);exact K).
assert(Hu:Ya u(strlit "h")hash)by(unfold Ya;rewrite(Ymy(strlit "h")g eq_refl _ _ _ Test Logic.I);exact Hash).
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&p&ls&sh&val&z&last&A&Look&Site&Ev&Body&E& ->).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof Look as Lookup.
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ Next),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Site with reached _ _ _ ?st=>set(en:=st)in*end.
assert(Key:forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key).
{ intros key Named;cbn[extra.OPT_MMAP eval]in A;rewrite(Address key Named)in A;injection A as<-;reflexivity. }
pose proof(Account _ en z val(or_introl eq_refl)Site Key(Same u en eq_refl Pu)Ev)as Pz.
lazymatch type of E with evaluate(_,?x)=_=>set(c:=x)in*end.
assert(Pc:P c)by(exact(Same z c eq_refl Pz)).
assert(Hc:Ya c(strlit "h")hash)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hu).
assert(Ac:forall key,Ya s(strlit "addr")key ->Ya c(strlit "addr")key)by(intros key K;unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact(Address key K)).
destruct(Heap c Pc)as(hp&Ptr&Al&Max).
destruct(Yfr5 c last hp hash ret(path_mapped _ _ _ _ M Body)Ptr Al Max Hc E)as(x&fin&v&Visit&Addr&Fresh&Frame&Keys&Exec&Back).
eapply(Same fin);[exact Back|].
exact(Account _ x fin v(or_intror eq_refl) (reached_trans _ _ _ _ _ _ Body Visit) (fun key K=>Addr key(Ac key K)) (Transfer c x _ _(path_mapped _ _ _ _ M Body)Frame Keys Pc)Exec).
Qed.
End Updates.
End QbLw.
Module QbLx.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHr QdQ Qau QbO Qa8 QlD Qae QOE QJ Qi7 Q6N Qav QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qab QN QJ Qgm.
Import lemmas.
Import Qbh QaT.
Import QbI QkC Qch Qfe Qfj Qav SiteTracker QJ.
Import QcB Qit QaE Qas Qdv QaC QbU Qd6.
Import Qb8p Qbs.
Local Abbreviation publish:=(Yh guestFn_jset).
Local Abbreviation code_row:=(Build_record_table 48 32 32 8).
Example publish_frontier_checks:check_marks[]publish=true/\Yg5 publish=true/\ excludes_site YmI YmR publish=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition Yfr9 {F}(en:state 64 F)written second tx dst key:=forall hp a d,Yn en hp ->Yd6 en hp(YtM Ync written)[auth_row written a;auth_row second d] ->exists bs pl rows n bo arr log buf ws dir floor msg fence first packet stop owns,YbE en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\ Yf1C en dst/\Yca 32 owns key/\ (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) /\ YbF en log/\YbX bs tx log bo arr floor/\w2n log+YP<=w2n written/\ forall row,List.In row[auth_row written a;auth_row second d] ->forall c k,YV row c k ->exists b len,owns b len/\w2n b<=w2n c/\w2n c+k<=w2n b+len.
Import Qab.
End QbLx.
Module Q69.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qao QfG QaH QJ Qaf Qa4 FrameIterationWork QaR Qab QaA QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao FrameIterationWork.
Import Parameters.
Import Qbq QaX Qcu Qeg.
Import ProtectedGlobal Qa2.
Import Qae QBA Qbk QaA Qad Qrl Qbb QJ.
Import lemmas.
Import extra.
Import QaY Qgc QeZ QXo Qcr QaP Qau Qa8 Qsd QJi Qab Qb2.
Local Definition deposit_hash_statement:=discard "keccak256"[Var Local(strlit "code");Var Local(strlit "code_len");Var Local(strlit "h")].
Local Definition named:=strlit "heap_ptr"::[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false].
Local Example hash_globals_checked:forallb(fun key=>call_global_check key(preserves_key key 6)deposit_hash_statement)named=true.
Proof. vm_compute;reflexivity. Qed.
Import alignment.
Lemma YfrA {F} (s t:state 64 F)src len dst st pad out n a:code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->eval s dst=Some(ValWord out) ->eval s len=Some(ValWord n) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->w2n out+32<=dimword 64 ->evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->memory t a=memory s a.
Proof.
intros C St Pad D L As Ap Rs Rp Ro Fit E.
pose proof(w2n_lt a)as Room.
apply(YbnH s t src len dst st pad out n C St Pad D L As Ap ltac:(lia)ltac:(lia)Fit E(Yja a(memory s a))).
- unfold Yy8,YiA,YnO;cbn[Yja cells];destruct Ro;repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
Theorem YfrB {F}(s t:state 64 F)hp n st pad frontier ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "code_len")n ->Yb6 s st pad frontier ->evaluate(Yh guestFn_set_code,s)=(Some(panSem.Return ret),t) ->exists en fin,reached(Yh guestFn_set_code)s Yjj en/\ Ya en(strlit "h")hp/\Ya en(strlit "code_len")n/\ (forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\ Yn en(Yab hp(n2w 32)) /\w2n hp+32<=w2n(Yab hp(n2w 32))<=w2n Yy/\ (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\ memaddrs en=memaddrs s/\be en=be s/\ (forall a,w2n frontier<=w2n a ->(w2n a+8<=w2n hp \/w2n hp+32<=w2n a) ->memory en a=memory s a) /\ evaluate(Yjj,en)=(Some(panSem.Return ret),fin) /\Qab.Yj t=Qab.Yj fin.
Proof.
intros M Ptr Fit Len Scratch Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&val&z&last&Args&Look&_&Al&At&Tail& ->).
change(Some[ValWord(n2w 32)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?en)=_=>destruct(YdX en z(n2w 32)val(proj1 M)eq_refl Al)as(p&P&Grow&Limit& -> &Mem&G)end.
change(Yn s p)in P;unfold Yn in Ptr,P;rewrite Ptr in P;injection P as<-.
specialize(Grow Fit);change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Grow.
lazymatch type of Tail with evaluate(Seq ?q ?rest,?x)=_=>set(c:=x)in*;destruct(YdA q rest c last ret(Ynh q eq_refl)Tail)as(u&Hash&Compare);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest c u Hash))as Visit end.
assert(D:Ya c(strlit "h")hp)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nc:Ya c(strlit "code_len")n)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
assert(S:Yb6 c st pad frontier).
{ destruct Scratch as(St&Pd&Rest);unfold Yb6;unfold c;cbn[set_var set_locals globals];rewrite G;cbn[set_locals dec_clock globals];rewrite !FLOOKUP_UPDATE;exact(conj St(conj Pd Rest)). }
pose proof(evaluate_invariants _ _ _ _ Al)as(Dz&_&Bz&_).
destruct(Ydi c u None _ _ Hash)as(hbody&hls&hsh&hval&hfin&Hen&Hrun&Hframe&Names).
change(locals u=locals c)in Names.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Visit Compare)as(vs&pc&ls&sh&v&mid&fin&_&L&_&Eq&Hit&Updates& ->).
pose proof(YJ _ _(proj1 M)_ _ Visit)as Cu;rewrite Cu in L.
pose proof(YPI(strlit "memeq")eq_refl vs pc ls sh L(set_locals ls(dec_clock u))mid _ Cu Eq)as Obs.
lazymatch type of Updates with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(V:forall k w,k<>strlit "eq" ->Ya c k w ->Ya en k w).
{ intros k w Ne H;unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names;exact H]. }
pose proof(evaluate_invariants _ _ _ _ Eq)as(Dm&_&Bm&_).
assert(Keys:forall k,List.In k named ->FLOOKUP(globals u)k=FLOOKUP(globals c)k).
{ intros k K;pose proof hash_globals_checked as All;rewrite forallb_forall in All.
exact(YbN k _(@YbK F k 6)deposit_hash_statement(All k K)c u None(YJ _ _(proj1 M)_ _ At)Hash). }
pose proof(evaluate_invariants _ _ _ _ Hash)as(Du&_&Bu&_).
assert(Ge:globals en=globals u)by exact(f_equal snd Obs).
exists en,fin;split;[exact Hit|split;[exact(V(strlit "h")hp ltac:(discriminate)D)|split;[exact(V(strlit "code_len")n ltac:(discriminate)Nc)|]]].
split.
- intros k Neh Nee;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names].
unfold c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- split.
{ unfold Yn;rewrite Ge,(Keys _(or_introl eq_refl));change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yab hp(n2w 32))));rewrite G,FLOOKUP_UPDATE;reflexivity. }
split;[lia|split].
+intros k K;rewrite Ge,(Keys k(or_intror K));change(FLOOKUP(globals z)k=FLOOKUP(globals s)k);rewrite G,FLOOKUP_UPDATE;destruct(decide _);[cbn in K;intuition congruence|reflexivity].
+split;[exact(eq_trans Dm(eq_trans Du Dz))|split;[exact(eq_trans Bm(eq_trans Bu Bz))|split;[|exact(conj Updates eq_refl)]]].
intros a Low Old;rewrite(f_equal(fun m=>m a)(f_equal fst Obs):memory en a=memory u a).
transitivity(memory c a);[|exact(f_equal(fun m=>m a)Mem)].
destruct S as(St&Pad&Ast&Ap&Sp&Pf).
eapply(YfrA c u(Var Local(strlit "code")) (Var Local(strlit "code_len")) (Var Local(strlit "h"))st pad hp n a(YJ _ _(proj1 M)_ _ At)St Pad D Nc Ast Ap);try exact Hash;try lia.
pose proof(w2n_lt Yy);lia.
Qed.
Theorem YfrC {F}(s t:state 64 F)hp n st pad frontier ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "code_len")n ->Yb6 s st pad frontier ->evaluate(Yh guestFn_set_code,s)=(Some(panSem.Return ret),t) ->exists en fin,reached(Yh guestFn_set_code)s Yjj en/\ Ya en(strlit "h")hp/\Ya en(strlit "code_len")n/\ (forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\ Yn en(Yab hp(n2w 32)) /\w2n hp+32<=w2n(Yab hp(n2w 32))<=w2n Yy/\ (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\ memaddrs en=memaddrs s/\be en=be s/\ (forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a) /\ evaluate(Yjj,en)=(Some(panSem.Return ret),fin) /\Qab.Yj t=Qab.Yj fin.
Proof.
intros M HP Max Narg Layout Run.
destruct(YfrB s t hp n st pad frontier ret M HP Max Narg Layout Run)as(en&fin&Hit&Hash&Len&Names&Ptr&Room&Keys&Dom&Byte&Mem&Updates&Last).
exists en,fin;refine(conj Hit(conj Hash(conj Len(conj Names(conj Ptr(conj Room(conj Keys(conj Dom(conj Byte(conj _(conj Updates Last))))))))))).
intros addr Low Bound;exact(Mem addr Low(or_introl Bound)).
Qed.
End Q69.
Module Q3d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qav Qcr Qan QG QQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qbp QlY Qcr Qe7 QtW QlJ QiP Qc7.
Local Definition code_mark(p:prog 64):=match p with|DecCall k _ f _(Seq(panLang.Call _ name _)_)=>bool_decide(k=strlit "h" /\f=strlit "alloc" /\name=strlit "keccak256") |_=>false end.
Example early_set_code_exclusion:forallb(YaF code_mark YKO)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YfrD {F} a b(s dest:state 64 F)p:code s=Yi ->excludes_site code_mark YKO a=true ->code_mark p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaU _ _ early_set_code_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem YfrE {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->code_mark p=true ->reached QG.entry_call s p u ->Yb6 u Yc1 Yc0 YG.
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YfrD YgB _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YfrD Ynl _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YfrD YnR _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
exact(Y97 entry a b c M Base Mem Sha Sponge p u T3).
Qed.
Corollary YfrF {F}(s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->reached QG.entry_call s(Yh guestFn_set_code)u ->Yb6 u Yc1 Yc0 YG.
Proof. intros M B Site;exact(YfrE s u(Yh guestFn_set_code)M B eq_refl Site). Qed.
End Q3d.
Module QbLy.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QxB Qbc QnJ QJ SiteTracker QeL Qav Qcf QFg Q8c QN QT.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QlD Qau Qa8.
Import QbJ9 Qdu Qab QF5 QpN Qod.
Local Opaque arithmetic_reader arithmetic_read_only Ye8 bodyof Yi guestAst.
Import Qbs Qlo Q6N.
Local Abbreviation YsY:=(Yh guestFn_set_code).
Definition code_family:=Eval vm_compute in grow_preparation 14[strlit "set_code"].
Definition code_member f:=existsb(fun k=>bool_decide(f=k))code_family.
Example code_avoids_evm:forallb(YaF Y8N code_member)(functions guestAst)=true/\excludes_site Y8N code_member YsY=true.
Proof. vm_compute;split;reflexivity. Qed.
End QbLy.
Module QbLz.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbLJ QbLY QCr Qac QQ QJ QY Qaq Qdu QpN Qaj Qab Qbc QcZ QfZ QaU Qcf QN QT SiteTracker.
Local Opaque evaluate Yi guestAst arithmetic_reader arithmetic_read_only Ye8 bodyof.
Section Query.
Context {F}(root:prog 64)(en:state 64 F)(P:state 64 F->Prop).
Definition YfrG(allow:funname->bool):=forall site f xs u b ls rt o t,allow f=true ->reached root en site u ->YN site f xs ->QJ.entry_call u f xs b ls rt ->P u ->evaluate(b,set_locals ls(dec_clock u))=(o,t) ->Yah o ->P t.
Theorem YfrH depth:mapped en ->(forall x y:state 64 F,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->YfrG YfpW ->YfrG(query_check depth).
Proof.
intros M Same Leaves;induction depth as[|depth IH];[exact Leaves|].
intros q f xs u b ls rt o t Ch At Here Ent Inv Ev Good.
destruct(YfqW depth f Ch)as[Leaf|Desc];[exact(Leaves q f xs u b ls rt o t Leaf At Here Ent Inv Ev Good)|].
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(entry_body _ _ _ _ _ _(proj1 Mu)Ent)as Id;rewrite<-Id in Desc.
pose proof(YTT _ _ _ _ _ _ _ _ _ At Here Ent _ _(reached_root _ _))as Full.
set(e:=set_locals ls(dec_clock u))in*;assert(Me:mapped e)by exact Mu.
refine(YEz b e P Yme(query_check depth)Me(fun x y _=>Same x y)_ _ Desc o t(Same u e eq_refl eq_refl eq_refl Inv)Ev ltac:(destruct o;[exact Good|contradiction])).
- intros site Check x r z Path Live Run Flow;destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(Same x z(YdD no_reads YhH site Check x z r(Ydb _ _ _ _(proj1 Me)Path)Run)D B Live).
- intros site g args Allow Call x body loc sh r z Path Live Enter Run Flow.
exact(IH site g args x body loc sh r z Allow(reached_trans _ _ _ _ _ _ Full(Yaa _ _ _ _ Path))Call Enter Live Run Flow).
Qed.
End Query.
End QbLz.
Module QbM0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbJK QbKL QHr QbO Qa8 Qaa QU QZ Qau QJ QG QQ QxB SiteTracker Qeq QaU QN QT.
Import Qae Qaq QbIl Qac QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YfrI {F}(s t:state 64 F)written second hp tab:YiY s written second ->Yn s hp ->w2n written<=w2n second -> (tab=written \/tab=second) -> (forall c,w2n written<=w2n c ->w2n c+8<=w2n hp ->memory t c=memory s c) ->Yx8 t tab=Yx8 s tab.
Proof.
intros(h&a&d&H&A&Cap&G)P Order Which Keep.
unfold Yn in H,P;rewrite H in P;injection P as<-.
assert(Span:forall r,List.In r[auth_row written a;auth_row second d] ->w2n(Yq r)+88<=w2n h).
{ intros r I;exact(proj2(Ydo s h r(Yq r)88(proj1(proj1 G r I))(or_introl(conj eq_refl eq_refl)))). }
assert(Range:w2n written<=w2n tab/\w2n tab+88<=w2n h).
{ destruct Which as[->| ->];split;try lia;[exact(Span _(or_introl eq_refl))|exact(Span _(or_intror(or_introl eq_refl)))]. }
apply Yfja;unfold Yl;apply Keep;rewrite Yo by(pose proof(w2n_lt h);lia);lia.
Qed.
Theorem YfrJ {F}(start parent gate:state 64 F)site xs written second tab:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcA parent ->lreach YcA parent Ykc gate ->Ya gate(strlit "written")written ->FLOOKUP(globals start)Yib=Some(ValWord(n2w 0)) ->YN site(strlit "recover_authority")xs ->w2n written<=w2n second ->(tab=written \/tab=second) ->forall u b ls rt o t,lreach Ykc gate site u ->YiY u written second ->QJ.entry_call u(strlit "recover_authority")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o,t) ->Yah o ->Yx8 t tab=Yx8 u tab.
Proof.
intros M Base Root Pre W Zero Here Order Which u b ls rt o t At Pair Ent E Good.
pose proof Pair as(hp&a&d&Ptr&_).
exact(YfrI u t written second hp tab Pair Ptr Order Which(Yfmw start parent gate site xs written second M Base Root Pre W Zero Here u b ls rt o t hp At Ent Pair Ptr E Good)).
Qed.
Import QbLU QbJE QbJG QbJd QpN Qdu Qbc Qaj Qab QcZ QfZ.
Theorem YfrK {F}(start parent gate before chosen:state 64 F)written second tab key:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcA parent ->lreach YcA parent Ykc gate ->Ya gate(strlit "written")written ->FLOOKUP(globals start)Yib=Some(ValWord(n2w 0)) ->lreach Ykc gate YEe before ->w2n written<=w2n second ->(tab=written \/tab=second) ->YiY before written second ->Ya before(strlit "authority")(n2w 0) ->evaluate(YEe,before)=(None,chosen) ->Ya chosen(strlit "authority")key ->key<>n2w 0 -> (forall site f xs u b ls rt o t,(f=strlit "warm_address" \/f=strlit "validate_authorization_checks") ->lreach YEe before site u ->YN site f xs ->YiY u written second ->QJ.entry_call u f xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o,t) ->Yah o ->YiY t written second/\Yx8 t tab=Yx8 u tab) ->YiY chosen written second/\Yx8 chosen tab<=w2n key.
Proof.
intros M Base Root Pre W Zero Select Order Which Pair K0 Run K Pos Other.
pose proof(reached_trans _ _ _ _ _ _ Root(Yaa _ _ _ _ Pre))as Gate.
pose proof(path_mapped _ _ _ _ M Gate)as Mg.
pose proof(path_mapped _ _ _ _ Mg(Yaa _ _ _ _ Select))as Mb.
set(P:=fun x:state 64 F=>YiY x written second/\Yx8 x tab=Yx8 before tab).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq Dom Byte(Rows&End);split;[exact(Y0d x y written second Order Eq Dom Byte Rows)|].
rewrite<-End;apply Yfja;unfold Yl;now rewrite(f_equal fst Eq:memory y=memory x). }
assert(Final:P chosen).
{ refine(YEz YEe before P Yme YfqB Mb(fun x y _=>Same x y)_ _ selector_end_quote None chosen(conj Pair eq_refl)Run Logic.I).
- intros q Leaf x o z Here Live Ev Good;destruct(evaluate_invariants _ _ _ _ Ev)as(D&_&B&_).
exact(Same x z(YdD no_reads YhH q Leaf x z o(Ydb _ _ _ _(proj1 Mb)Here)Ev)D B Live).
- intros q f xs Write Here x b ls rt o z Path(Rows&End)Ent E Good.
unfold YfqB in Write;apply existsb_exists in Write as(g&In&Eq);apply bool_decide_spec in Eq;subst f.
destruct In as[<-|In].
+pose proof(Yqa _ _ _ _ _ _ Select Path)as Full.
split;[|rewrite<-End;exact(YfrJ start parent gate q xs written second tab M Base Root Pre W Zero Here Order Which x b ls rt o z Full Rows Ent E Good)].
exact(YfjS _ gate q xs written second Mg(eq_trans(YQX _ _ _ _ Gate)Base)Order(Yfmw start parent gate q xs written second M Base Root Pre W Zero Here)x b ls rt o z Full Rows Ent E Good).
+assert(Kind:g=strlit "warm_address" \/g=strlit "validate_authorization_checks")by(destruct In as[<-|[<-|[]]];auto).
destruct(Other q g xs x b ls rt o z Kind Path Here Rows Ent E Good)as(Rows' &Keep);exact(conj Rows'(eq_trans Keep End)). }
destruct Final as(Final&End);exact(conj Final(YfqC before chosen written second tab key Mb Pair Which K0 Run K Pos End)).
Qed.
End QbM0.
Module QbM1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbJK QHr QOE Qae Qaq QJ QT QN QbIl QQ SiteTracker QbJm QbJg Qcf Qac Qcy QcA Qau QdQ Qa8 QaU QlD QpN QxB QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YfrL {F}(s t:state 64 F)hp top r:YaD s hp r ->YaD t top r ->Yx8 t(Yq r)=Yx8 s(Yq r).
Proof.
intros R T;unfold Yx8;rewrite(Yrq _ _ _(YaQ _ _ _ R)), (Yrq _ _ _(YaQ _ _ _ T));reflexivity.
Qed.
Theorem YfrM {F}(parent gate:state 64 F)written second site xs tab:mapped parent ->lreach YcA parent Ykc gate ->YflE parent ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->(tab=written \/tab=second) ->YN site(strlit "warm_address")xs ->forall u b ls rt o t,lreach Ykc gate site u ->YiY u written second ->QJ.entry_call u(strlit "warm_address")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o,t) ->Yah o ->YiY t written second/\Yx8 t tab=Yx8 u tab.
Proof.
intros M Prefix Reg W S Which Here u b ls rt o t Path(hp&a&d&H&A&Cap&G)Ent E Good.
pose proof(Yaa _ _ _ _(Yqa _ _ _ _ _ _ Prefix Path))as At.
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(entry_body _ _ _ _ _ _(proj1 Mu)Ent)as Id.
change(b=Yh guestFn_warm_address)in Id;subst b.
set(e:=set_locals ls(dec_clock u))in*.
destruct(Reg site u xs _ ls rt At Here Ent)as(h&child&warm&Ptr&Max&Ev&Slot&Ready&Peers).
change(Yn u h)in Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(Ge:Yd6 e hp(YtM Ync written)[auth_row written a;auth_row second d]).
{ apply(Yyc u e hp hp _ _ G ltac:(lia)eq_refl eq_refl);reflexivity. }
destruct(Yfl5 e t child warm hp written second a d o Mu Ev Slot Ready H A Cap Ge(Peers gate written second a d Prefix Path W S G)E Good)as(top&Pt&Al&Size&New).
split;[exists top,a,d;auto|].
destruct Which as[->| ->].
- exact(YfrL u t hp top _(proj1(proj1 G _(or_introl eq_refl)))(proj1(proj1 New _(or_introl eq_refl)))).
- exact(YfrL u t hp top _(proj1(proj1 G _(or_intror(or_introl eq_refl))))(proj1(proj1 New _(or_intror(or_introl eq_refl))))).
Qed.
Import SourceSemantics Parameters.
Import QG QbM0 QbJd Qeq.
Theorem YfrN {F}(start parent gate before chosen:state 64 F)written second tab key:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcA parent ->lreach YcA parent Ykc gate ->YflE parent ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->FLOOKUP(globals start)Yib=Some(ValWord(n2w 0)) ->lreach Ykc gate YEe before ->w2n written<=w2n second ->(tab=written \/tab=second) ->YiY before written second ->Ya before(strlit "authority")(n2w 0) ->evaluate(YEe,before)=(None,chosen) ->Ya chosen(strlit "authority")key ->key<>n2w 0 -> (forall site xs u b ls rt o t,lreach YEe before site u ->YN site(strlit "validate_authorization_checks")xs ->YiY u written second ->QJ.entry_call u(strlit "validate_authorization_checks")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o,t) ->Yah o ->YiY t written second/\Yx8 t tab=Yx8 u tab) ->YiY chosen written second/\Yx8 chosen tab<=w2n key.
Proof.
intros M Base Root Pre Reg W S Zero Select Order Which Pair K0 Run K Pos Validate.
refine(YfrK start parent gate before chosen written second tab key M Base Root Pre W Zero Select Order Which Pair K0 Run K Pos _).
intros site f xs u b ls rt o t[->| ->]At Here Rows Ent E Good.
- exact(YfrM parent gate written second site xs tab(path_mapped _ _ _ _ M Root)Pre Reg W S Which Here u b ls rt o t(Yqa _ _ _ _ _ _ Select At)Rows Ent E Good).
- exact(Validate site xs u b ls rt o t At Here Rows Ent E Good).
Qed.
End QbM1.
Module QbM2.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qdu QJ Qaq Qaj QN SiteTracker QfR.
Open Scope N_scope.
Import QfM QQ Qac Qbj.
Local Opaque evaluate Yi.
Import QbLV.
Theorem YfrO {F} root(start:state 64 F)(P:state 64 F->Prop)mark leaf allow:mapped start -> (forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) -> (forall q,leaf q=true ->ProofBatch0063.QfM.Yxz root start P q) -> (forall q f xs,mark q=false ->allow f=true ->YN q f xs ->YhW root start P q f xs) ->before_setter mark leaf allow root=true ->forall q t,P start ->lreach root start q t ->mark q=true ->P t.
Proof.
intros M Move Leaves Calls Check.
set(Lift:=fun x:state 64 F=>exists u,mapped u/\be u=be start/\P u/\Yx x=Yx u).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->Lift x ->Lift y).
{ intros x y Eq(u&Mu&B&Pu&E);exists u;repeat split;try apply Mu;auto;congruence. }
assert(Get:forall x:state 64 F,mapped x ->be x=be start ->Lift x ->P x).
{ intros x Mx Bx(u&Mu&B&Pu&E);apply(Move u x Mu E);[rewrite(proj2 Mx),(proj2 Mu);reflexivity|congruence|exact Pu]. }
assert(Pack:forall x:state 64 F,mapped x ->be x=be start ->P x ->Lift x)by(intros;exists x;auto).
intros q t Init Path Hit;pose proof(Yaa _ _ _ _ Path)as Re.
apply(Get t(path_mapped _ _ _ _ M Re)(reached_byte_order _ _ _ _ Re)).
refine(YfqF mark leaf allow root start Lift Same _ _ root Check start q t(lr0 _ _) (Pack start M eq_refl Init)Path Hit).
- intros node Ok x r z At Live E Flow;pose proof(Yaa _ _ _ _ At)as R.
pose proof(path_mapped _ _ _ _ M R)as Mx;pose proof(reached_byte_order _ _ _ _ R)as B.
apply(Pack z(YI _ _ _ _ E Mx)(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))B)).
exact(Leaves node Ok x r z At(Get x Mx B Live)E Flow).
- intros node f xs Off Ok Here x body ls rt r z At Live En E Flow;pose proof(Yaa _ _ _ _ At)as R.
pose proof(path_mapped _ _ _ _ M R)as Mx;pose proof(reached_byte_order _ _ _ _ R)as B.
apply(Pack z(YI _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x)))) (eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))B)).
exact(Calls node f xs Off Ok Here x body ls rt r z At(Get x Mx B Live)En E Flow).
Qed.
End QbM2.
Module QbM3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QxB QOE Qbc QnJ QG QY Qaf QJ Qaq SiteTracker QeL QU Qav Qcf QFg Q8c QQ QN QT Qac.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QHr QbIl QlD Qau Qa8.
Import QbJ9 QcZ QfZ Qdu Qaj Qab QbJE QF5 QpN QZ QdQ Qeq QbJf QbJm QbLI QBg Qod QaU QCr QbLJ.
Local Opaque arithmetic_reader arithmetic_read_only Ye8 bodyof Yi guestAst.
Import Q6N QbLz QbJK QbM0 QbM1.
Lemma YfrP {F}(s t:state 64 F)f args body ls rt r written second tab:mapped s ->w2n written<=w2n second ->(tab=written \/tab=second) ->YfpW f=true ->QJ.entry_call s f args body ls rt ->YfpY body(set_locals ls(dec_clock s))written second ->YiY s written second ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->Yah r ->Yx8 t tab=Yx8 s tab.
Proof.
intros M Order Which Leaf Enter(Sets&Codes&Witness)Pair Run Good.
pose proof(entry_body _ _ _ _ _ _(proj1 M)Enter)as Id.
set(e:=set_locals ls(dec_clock s))in*.
pose proof Pair as(hp&a&d&H&A&Cap&G).
assert(Ge:Yd6 e hp(YtM Ync written)[auth_row written a;auth_row second d]).
{ apply(Yyc s e hp hp _ _ G ltac:(lia)eq_refl eq_refl);reflexivity. }
assert(Fixed:forall top,Yd6 t top(YtM Ync written)[auth_row written a;auth_row second d] ->Yx8 t tab=Yx8 s tab).
{ intros top New;destruct Which as[->| ->].
- exact(YfrL s t hp top _(proj1(proj1 G _(or_introl eq_refl)))(proj1(proj1 New _(or_introl eq_refl)))).
- exact(YfrL s t hp top _(proj1(proj1 G _(or_intror(or_introl eq_refl))))(proj1(proj1 New _(or_intror(or_introl eq_refl))))). }
unfold YfpW in Leaf;repeat rewrite Bool.orb_true_iff in Leaf;destruct Leaf as[[Reader|Empty]|Special].
- destruct Enter as(vs&_&Look&_);rewrite(proj1 M)in Look.
pose proof(Yb3 8 f Reader _ _ _ _ Look e t r(proj1 M)Run)as Data.
apply Yfja;unfold Yl;rewrite(f_equal fst Data:memory t=memory e);reflexivity.
- apply bool_decide_spec in Empty;subst f;rewrite YfpZ in Id;subst body.
destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
+refine(YfrI s t written second hp tab Pair H Order Which _).
intros c L U;exact(YYf e t hp rv M H Cap Run c ltac:(lia)).
+change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YcDM(strlit "EvmErr")err _ _ Run)as(label&ex&v&At& -> &_).
pose proof(YaU Y8N YpA dispatch_nonfee_closed(Yh guestFn_acct_empty)e(Raise(strlit "EvmErr")ex)v(proj1 M)ltac:(vm_compute;reflexivity)At)as Bad;discriminate Bad.
- unfold YfpV in Special;repeat rewrite Bool.orb_true_iff in Special;destruct Special as[[Setter|Code]|Ws].
+apply bool_decide_spec in Setter;subst f;rewrite Yfpa in Id;subst body.
destruct(YfpT s t args _ ls rt r written second hp a d M Order H A Cap G Enter(Sets e(reached_root _ _))Run Good)as(top&_&_&_&New);exact(Fixed top New).
+apply bool_decide_spec in Code;subst f;rewrite Yfpb in Id;subst body.
destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
*destruct(Yfl1 e t hp written second a d rv M Order H A Cap Ge(Codes e hp a d(reached_root _ _)H Ge)Run)as(top&_&_&_&New);exact(Fixed top New).
*change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YcDM(strlit "EvmErr")err _ _ Run)as(label&ex&v&At& -> &_).
pose proof(YaU Y8N YpA dispatch_nonfee_closed(Yh guestFn_get_code)e(Raise(strlit "EvmErr")ex)v(proj1 M)ltac:(vm_compute;reflexivity)At)as Bad;discriminate Bad.
+apply bool_decide_spec in Ws;subst f;rewrite Yfpc in Id;subst body.
refine(YfrI s t written second hp tab Pair H Order Which _).
intros c L U;exact(Witness e t hp c r(reached_root _ _)(ex_intro _ hp(ex_intro _ a(ex_intro _ d(conj H(conj A(conj Cap Ge))))))H L U Run Good).
Qed.
Import QbLY.
Theorem YfrQ {F} root(en t:state 64 F)written second tab depth r:mapped en ->base_addr en=n2w sourceBase ->w2n written<=w2n second ->(tab=written \/tab=second) ->Ye8 Yme(query_check depth)root=true ->YfpY root en written second ->YiY en written second ->evaluate(root,en)=(r,t) ->Yah r ->YiY t written second/\Yx8 t tab=Yx8 en tab.
Proof.
intros M Base Order Which Check Layout Pair Run Good.
set(P:=fun x:state 64 F=>YiY x written second/\Yx8 x tab=Yx8 en tab).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Data Dom Byte(Rows&End);split;[exact(Y0d x y written second Order Data Dom Byte Rows)|].
rewrite<-End;apply Yfja;unfold Yl;now rewrite(f_equal fst Data:memory y=memory x). }
assert(Leaves:YfrG root en P YfpW).
{ intros q f xs u b ls rt o z Leaf At Here Ent(Rows&End)E Flow.
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(YTT _ _ _ _ _ _ _ _ _ At Here Ent _ _(reached_root _ _))as V.
assert(Sub:YfpY b(set_locals ls(dec_clock u))written second).
{ destruct Layout as(Sets&Codes&Witness);split;[|split].
- intros x X;exact(Sets _(reached_trans _ _ _ _ _ _ V X)).
- intros x h a d X;exact(Codes _ h a d(reached_trans _ _ _ _ _ _ V X)).
- intros x y h c o' X;exact(Witness _ y h c o'(reached_trans _ _ _ _ _ _ V X)). }
split;[exact(YfqT u z f xs b ls rt o written second Mu(eq_trans(YQX _ _ _ _ At)Base)Order Leaf Ent Sub Rows E Flow)|].
exact(eq_trans(YfrP u z f xs b ls rt o written second tab Mu Order Which Leaf Ent Sub Rows E Flow)End). }
refine(YEz root en P Yme(query_check depth)M(fun x y _=>Same x y)_ _ Check r t(conj Pair eq_refl)Run ltac:(destruct r;[exact Good|contradiction])).
- intros q Leaf x o z Path Live E Flow;destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
exact(Same x z(YdD no_reads YhH q Leaf x z o(Ydb _ _ _ _(proj1 M)Path)E)D B Live).
- intros q f xs Allow Here x b ls rt o z Path Live Ent E Flow.
exact(YfrH root en P depth M Same Leaves q f xs x b ls rt o z Allow(Yaa _ _ _ _ Path)Here Ent Live E Flow).
Qed.
Example validate_end_quote:Ye8 Yme(query_check 5)(Yh guestFn_validate_authorization_checks)=true.
Proof. vm_compute;reflexivity. Qed.
Import QbJd QbLZ QyI QbJ QBI Qar.
Theorem YfrR {F}(start parent gate before chosen:state 64 F)written second tab key:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcA parent ->lreach YcA parent Ykc gate ->YflE parent ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->FLOOKUP(globals start)Yib=Some(ValWord(n2w 0)) ->lreach Ykc gate YEe before ->w2n written<=w2n second ->(tab=written \/tab=second) ->YiY before written second ->Ya before(strlit "authority")(n2w 0) ->evaluate(YEe,before)=(None,chosen) ->Ya chosen(strlit "authority")key ->key<>n2w 0 -> (forall k,List.In k YAY ->Yiq start k) -> (forall v,reached YcA parent Yws v ->YZ v) -> (forall site xs u b ls rt,lreach YEe before site u ->YN site(strlit "validate_authorization_checks")xs ->QJ.entry_call u(strlit "validate_authorization_checks")xs b ls rt ->YfqY b(set_locals ls(dec_clock u))written second) ->YiY chosen written second/\Yx8 chosen tab<=w2n key.
Proof.
intros M Base Root Pre Reg W S Zero Select Order Which Pair K0 Run K Pos Constants Arena Validate.
refine(YfrN start parent gate before chosen written second tab key M Base Root Pre Reg W S Zero Select Order Which Pair K0 Run K Pos _).
intros site xs u b ls rt o t Path Here Rows Ent E Good.
pose proof(Yaa _ _ _ _(Yqa _ _ _ _ _ _ Select Path))as At.
pose proof(YTT _ _ _ _ _ _ _ _ _ At Here Ent _ _(reached_root _ _))as V.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _(Yaa _ _ _ _ Pre)At))as U.
pose proof(entry_body _ _ _ _ _ _(YJ _ _(proj1 M)_ _ U)Ent)as Id.
pose proof(YfqZ start parent gate _ written second(strlit "validate_authorization_checks")b M Base Root Constants Arena Pre W V ltac:(change(account_query(strlit "validate_authorization_checks")=true);vm_compute;reflexivity)Id(Validate site xs u b ls rt Path Here Ent))as Layout.
assert(B:bodyof(strlit "validate_authorization_checks")=Yh guestFn_validate_authorization_checks)by(vm_compute;reflexivity).
rewrite B in Id;subst b.
exact(YfrQ _(set_locals ls(dec_clock u))t written second tab 5 o(path_mapped _ _ _ _ M U) (eq_trans(YQX _ _ _ _ U)Base)Order Which validate_end_quote Layout(Y0d u _ written second Order eq_refl eq_refl eq_refl Rows)E Good).
Qed.
End QbM3.
Module QbM4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QxB Qae QnJ QG Qaf QJ SiteTracker QeL QFg Q8c QQ QT.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QHr QbIl QlD Qau Qa8.
Import QbJ9 Qdu Qab QbA Qv5 QF5 Qag Qck Qaa QpN.
Import QbJF QbM0 QbJK.
Theorem YfrS {F}(en gate:state 64 F)ev written second tab site f xs:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->lreach YcA en Ykc gate ->w2n written<=w2n second ->(tab=written \/tab=second) ->Yp3 f=true ->forall u b ls rt r t,lreach Ykc gate site u ->YiY u written second ->QJ.entry_call u f xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(r,t) ->YiY t written second/\Yx8 t tab=Yx8 u tab.
Proof.
intros M Ev Low Room Prefix Order Which Fee u b ls rt r t Path Pair Enter Run.
pose proof(Yaa _ _ _ _(Yqa _ _ _ _ _ _ Prefix Path))as At.
pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof(proj2(Yai _ _(proj1 active_writer_table)_ en _ _(proj1 M)delegation_keeps_active At))as G.
assert(Member:fee_member f=true)by(unfold fee_member;rewrite Fee;reflexivity).
pose proof(YBv _ _ charge_heap_check _ _ _ _ _ _ C Enter Member)as Stable.
pose proof(Yap _ _ charge_heap_check(_,set_locals ls(dec_clock u))C Stable _ _ Run)as HPtr.
pose proof Pair as(hp&a&d&Ptr&Al&Max&_).
assert(Top:Yn t hp)by(unfold Yn;rewrite HPtr;exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Keep:forall cell,w2n written<=w2n cell ->w2n cell+8<=w2n hp ->memory t cell=memory u cell).
{ intros cell _ Below.
assert(Away:forall i,List.In i[64;72;184;192] ->cell<>(ev+n2w i)%w).
{ intros i In Eq;assert(Small:i<280)by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
subst cell;rewrite Yo in Below by lia;change(w2n hp<=scratchStart)in Max;lia. }
pose proof(YTx u f xs b ls rt ev cell C(eq_trans G Ev)Away Fee Enter)as Safe.
exact(YhE b(set_locals ls(dec_clock u))cell C Safe(_,set_locals ls(dec_clock u))(reached_root _ _)(checked_callee u f xs b ls rt C Enter)_ _ Run). }
split;[exact(Yvt u t written second hp hp Pair Ptr Top Al ltac:(lia)D B Keep Order)|exact(YfrI u t written second hp tab Pair Ptr Order Which Keep)].
Qed.
End QbM4.
Module QbM5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QxB Qbc QnJ QG QY QJ Qaq SiteTracker QeL QU Qcf QFg Q8c QQ QN QT Qac.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QHr QbIl QlD Qau Qa8.
Import QbJ9 QcZ QfZ Qdu Qaj Qab QbJE Qv5 QF5 QpN QZ QCr QbLJ.
Local Opaque arithmetic_reader arithmetic_read_only Ye8 bodyof Yi guestAst.
Import Q6N QbJK.
Import QbM2 QbM3 QbJd QbLV QbM4 QbLZ QyI QbJ QBI Qar.
Example account_exists_end_quote:Ye8 Yme(query_check 5)(Yh guestFn_account_exists)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfrT {F}(start parent gate chosen u:state 64 F)ev written second site(key:word 64):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcA parent ->FLOOKUP(globals parent)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->lreach YcA parent Ykc gate ->Ya gate(strlit "written")written ->lreach Ykc gate Yi7 chosen ->w2n written<=w2n second ->YiY chosen written second ->Yx8 chosen written<=w2n key ->lreach Yi7 chosen site u ->YfqG(strlit "written")site=true -> (forall k,List.In k YAY ->Yiq start k) -> (forall v,reached YcA parent Yws v ->YZ v) -> (forall q xs x b ls rt,lreach Yi7 chosen q x ->YN q(strlit "account_exists")xs ->QJ.entry_call x(strlit "account_exists")xs b ls rt ->YfqY b(set_locals ls(dec_clock x))written second) ->YiY u written second/\Yx8 u written<=w2n key.
Proof.
intros M Base Root Ev EvLo EvHi Prefix W Suffix Order Pair Bound Site Hit Constants Arena Reg.
pose proof(reached_trans _ _ _ _ _ _ Root(Yaa _ _ _ _ Prefix))as Gate.
pose proof(reached_trans _ _ _ _ _ _ Gate(Yaa _ _ _ _ Suffix))as Chosen.
pose proof(path_mapped _ _ _ _ M Chosen)as Mc.
set(P:=fun x:state 64 F=>YiY x written second/\Yx8 x written<=w2n key).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Data Dom Byte(Rows&End);split;[exact(Y0d x y written second Order Data Dom Byte Rows)|].
assert(Keep:Yx8 y written=Yx8 x written).
{ apply Yfja;unfold Yl;now rewrite(f_equal fst Data:memory y=memory x). }
now rewrite Keep. }
refine(YfrO Yi7 chosen P(YfqG(strlit "written"))Yme YfqH Mc(fun x y _=>Same x y)_ _(proj1 authority_setter_prefixes)site u(conj Pair Bound)Site Hit).
- intros q Leaf x o z Path Live E Flow;destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
exact(Same x z(YdD no_reads YhH q Leaf x z o(Ydb _ _ _ _(proj1 Mc)Path)E)D B Live).
- intros q f xs Off Ok Here x b ls rt o z Path(Rows&End)Ent E Good.
pose proof(Yqa _ _ _ _ _ _ Suffix Path)as Full.
pose proof(reached_trans _ _ _ _ _ _ Gate(Yaa _ _ _ _ Full))as ToX.
pose proof(path_mapped _ _ _ _ M ToX)as Mx.
destruct(Yp3 f)eqn:Fee.
+destruct(YfrS parent gate ev written second written q f xs(path_mapped _ _ _ _ M Root)Ev EvLo EvHi Prefix Order(or_introl eq_refl)Fee x b ls rt o z Full Rows Ent E)as(Pz&Keep);split;[exact Pz|now rewrite Keep].
+destruct(arithmetic_reader 8 f)eqn:Read.
*destruct Ent as(vs&_&Look&_);rewrite(proj1 Mx)in Look.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
exact(Same x z(Yb3 8 f Read _ _ _ _ Look(set_locals ls(dec_clock x))z o(proj1 Mx)E)D B(conj Rows End)).
*assert(Name:f=strlit "account_exists").
{ unfold YfqH in Ok;apply existsb_exists in Ok as(g&In&Eq);apply bool_decide_spec in Eq;subst f.
destruct In as[<-|[<-|[<-|[<-|[]]]]];try reflexivity;vm_compute in Fee,Read;congruence. }
subst f;pose proof(entry_body _ _ _ _ _ _(proj1 Mx)Ent)as Id.
pose proof(YTT _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Full)Here Ent _ _(reached_root _ _))as V.
pose proof(YfqZ start parent gate _ written second(strlit "account_exists")b M Base Root Constants Arena Prefix W V ltac:(vm_compute;reflexivity)Id(Reg q xs x b ls rt Path Here Ent))as Layout.
assert(B:bodyof(strlit "account_exists")=Yh guestFn_account_exists)by(vm_compute;reflexivity).
rewrite B in Id;subst b.
destruct(YfrQ _(set_locals ls(dec_clock x))z written second written 5 o Mx(eq_trans(YQX _ _ _ _ ToX)Base)Order(or_introl eq_refl)account_exists_end_quote Layout(Y0d x _ written second Order eq_refl eq_refl eq_refl Rows)E Good)as(Pz&Keep);split;[exact Pz|rewrite Keep;exact End].
Qed.
End QbM5.
Module QbM6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QxB Qbc QnJ QG QJ Qaq SiteTracker QeL QU Qcf QFg Q8c QN QT.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QbIl QlD Qau Qa8.
Import QbJ9 Qdu Qab QF5 QpN QbLJ.
Local Opaque arithmetic_reader arithmetic_read_only Ye8 bodyof Yi guestAst.
Import Q6N.
Import QbJd QbLV QbLZ.
Lemma YfrU {F} root(gate before chosen:state 64 F)key:lreach root gate Y2K before ->evaluate(YEe,before)=(None,chosen) ->Ya chosen(strlit "authority")key ->key<>n2w 0 ->lreach root gate YEe before/\lreach root gate Yi7 chosen.
Proof.
intros P Run K NZ;destruct selection_shapes as(_&_&_&_&Shape&_);rewrite Shape in P.
split;[exact(lrs _ _ _ _ _ _ P(l_seql _ _ _))|].
pose proof(lrs _ _ _ _ _ _ P(l_seqr _ _ _ _ Run))as Tail.
pose proof(lrs _ _ _ _ _ _ Tail(l_seql _ _ _))as IfAt.
assert(Guard:eval chosen Yfkj=Some(ValWord(n2w 1))).
{ cbn[Yfkj eval];rewrite K;change(Some(ValWord(if negb(bool_decide(key=n2w 0))then n2w 1 else n2w 0))=Some(ValWord(n2w 1:word 64)));destruct(bool_decide(key=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|reflexivity]. }
exact(lrs _ _ _ _ _ _ IfAt(l_branch _ _ _ _ _ Guard)).
Qed.
Definition YfrV {F}(gate:state 64 F)written second:=forall q f xs u b ls rt,lreach Ykc gate q u ->account_query f=true ->YN q f xs ->QJ.entry_call u f xs b ls rt ->YfqY b(set_locals ls(dec_clock u))written second.
End QbM6.
Module QbM7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QxB Qbc QnJ Qey QG QJ Qaq SiteTracker QeL QU QFg Q8c QN QT.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QbIl QlD Qau Qa8.
Import QbJ9 QbJC Qdu Qab Qv5 QF5 QpN QZ QbLJ QbKM QbLZ QbLb QbLx QJi.
Definition YfrW F:=prog 64 ->state 64 F ->word 64 ->word 64 ->Prop.
Definition YfrX F:=prog 64 ->state 64 F ->prog 64 ->list(exp 64) ->word 64 ->word 64 ->Prop.
Definition YfrY {F}(query:YfrW F)root(gate:state 64 F)site f xs written second:=forall u b ls rt,lreach root gate site u ->QJ.entry_call u f xs b ls rt ->let e:=set_locals ls(dec_clock u)in query b e written second.
Definition YfrZ {F}:=YfrY(@YfqY F).
Local Opaque arithmetic_reader arithmetic_read_only Ye8 guestAst Yi.
Lemma Yfra f:account_query f=true ->query_check 5 f=true.
Proof.
intros Q;unfold account_query in Q;apply existsb_exists in Q as(k&K&Eq).
apply bool_decide_spec in Eq;subst f.
pose proof YfpX as C;rewrite forallb_forall in C.
apply C;now apply in_map.
Qed.
Definition Yfrb F:=state 64 F ->word 64 ->Prop ->Prop.
Definition Yfrc {F}:Yfrb F:=fun _ _ claim=>claim.
Definition Yfrd {F}(guard:Yfrb F)(query:YfrW F)root(gate:state 64 F)site xs written second:=forall u b ls rt,lreach root gate site u ->QJ.entry_call u(strlit "increment_nonce")xs b ls rt ->let e:=set_locals ls(dec_clock u)in(forall x,reached b e(Yh guestFn_get_account)x ->query(Yh guestFn_get_account)x written second) /\ (forall x,reached b e(Yh guestFn_modify_state_commit)x ->guard x written(Yfqf x written second)).
Definition Yfre {F}(guard:Yfrb F)(query:YfrW F)root(gate:state 64 F)site xs written second:=forall u b ls rt,lreach root gate site u ->QJ.entry_call u(strlit "set_code")xs b ls rt ->let e:=set_locals ls(dec_clock u)in exists tx,FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) /\ (forall v x tab hash,reached b e Yjj v ->Ya v(strlit "h")hash ->reached Yjj v(Yh guestFn_jset)x ->Ya x(strlit "key")hash ->Yl x tx 48=Word tab ->guard x written(Yfr9 x written second tx tab hash)) /\ (forall x,reached b e(Yh guestFn_get_account)x ->query(Yh guestFn_get_account)x written second) /\ (forall x,reached b e(Yh guestFn_modify_state_commit)x ->guard x written(Yfqf x written second)).
Lemma Yfrf f:YfjK f=true ->Yp3 f=false ->account_query f=false ->f<>strlit "warm_address" ->bool_decide(f=strlit "get_code")=false ->bool_decide(f=strlit "htab_set")=false ->bool_decide(f=strlit "recover_authority")=false ->bool_decide(f=strlit "increment_nonce")=false ->f=strlit "set_code".
Proof.
intros W;unfold YfjK in W;apply existsb_exists in W as(k&K&Eq);apply bool_decide_spec in Eq;subst f.
repeat destruct K as[<-|K];try contradiction;vm_compute;intuition congruence.
Qed.
Definition Yfrg {F}(guard:Yfrb F)(lookup:YfrX F)(query:YfrW F)(en:state 64 F):=forall gate written second,lreach YcA en Ykc gate ->w2n written+88<=w2n second ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->forall site f xs,YfjK f=true ->Yp3 f=false ->YN site f xs ->f<>strlit "warm_address" ->if bool_decide(f=strlit "get_code")then lookup Ykc gate site xs written second else if bool_decide(f=strlit "htab_set")then True else if bool_decide(f=strlit "recover_authority")then True else if account_query f then YfrY query Ykc gate site f xs written second else if bool_decide(f=strlit "increment_nonce")then Yfrd guard query Ykc gate site xs written second else Yfre guard query Ykc gate site xs written second.
Example no_loop_get_account:allcalls(strlit "get_account")Ykc=[].
Proof. vm_compute;reflexivity. Qed.
End QbM7.
Module QbM8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qag Qc7 Qbg QQ Qaf QJ QY QG Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import QbIf QTe QbLL QHr QOE QbIl QlD QxB QhV QaE Qez SiteTracker Qc7 QQ QaC Qau Qas.
Import QU.
Local Opaque evaluate Yi guestAst Yfu YfhT.
Import QbLR Qdv QcB QbLb QbU Q5S Qd6 QaP.
Lemma Yfrh {F}(start en gate u:state 64 F)written p log:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcA en ->lreach YcA en Ykc gate ->Ya gate(strlit "written")written ->reached Ykc gate p u ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->YbF u log/\w2n log+YP<=w2n written.
Proof.
intros M Base Root Prefix W Here J.
destruct(Yfq3 start en gate written M Base Root Prefix W)as(st&key&j&Visit&Path&_&Initial&_&Old).
pose proof(reached_trans _ _ _ _ _ _ Path Here)as Full.
assert(Keep:forall k,Y7R k ->FLOOKUP(globals u)k=FLOOKUP(globals st)k).
{ intros k[Stable All];exact(proj2(Yai _ _ All _ _ _ _(YJ _ _(proj1 M)_ _ Visit)Stable Full)). }
destruct journal_globals_fixed as(Journal&Capacity).
rewrite(Keep _ Journal),Initial in J;injection J as<-.
destruct(YzB start st M Base Visit)as(buf&actual&stop& (_&_&Cap&_) &_).
split;[unfold YbF;rewrite(Keep _ Journal),(Keep _ Capacity);auto|exact Old].
Qed.
Lemma Yfri {F}(u:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra:YlO written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u extra ->forall hp a d,Yn u hp ->Yd6 u hp(YtM Ync written)[auth_row written a;auth_row second d] ->YbE u bs pl rows n bo arr tx log buf ws dir floor msg fence first(YnU owns[auth_row written a;auth_row second d])packet(w2n stop-w2n packet).
Proof.
intros Layout hp a d Ptr Pair;split.
- exact(Yfpp u written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra Layout hp a d Ptr Pair).
- destruct Layout as(h&aa&dd&X&_&_&_&_&_&_&_&Scan&_).
destruct Scan as(T&h0&parts&records&zones&old&fresh&index&A&B&C&D&E&F1&G&H&I&J&K&L&M&N1&O&P&Q& ((Packet&_) &_) &IX).
exists h0,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX.
Qed.
Lemma Yfrj size(owns:word 64->N->Prop)peers key:Yca size owns key ->Yca size(YnU owns peers)key.
Proof.
intros(Fit&Words);split;[exact Fit|intros c At].
destruct(Words c At)as(b&n&O&Cell);exists b,n;split;[left;exact O|exact Cell].
Qed.
Theorem Yfrk {F}(start en gate u:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra key:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcA en ->lreach YcA en Ykc gate ->Ya gate(strlit "written")written ->reached Ykc gate(Yh guestFn_modify_state_commit)u ->YlO written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u extra ->Q5S.commit_rows u tx fence ->Ya u(strlit "addr")key ->Yca 20 owns key -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n msg+176<=w2n packet ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->YbX bs tx log bo arr floor ->Yfqf u written second.
Proof.
intros M Base Root Prefix W At Layout Rows Key Owned Regions Room J Geometry hp a d Ptr Pair.
destruct(Yfrh start en gate u written _ log M Base Root Prefix W At J)as(Names&Old).
exists bs,pl,rows,n,bo,arr,tx,log,buf,ws,dir,floor,msg,fence,first,packet,stop,(YnU owns[auth_row written a;auth_row second d]),key.
split;[exact(Yfri u written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra Layout hp a d Ptr Pair)|].
split;[exact Rows|split;[exact Key|split;[apply Yfrj;exact Owned|]]].
split;[intros b len R;left;exact(Regions b len R)|split;[exact Room|split;[exact Names|split;[exact Geometry|split;[exact Old|]]]]].
intros row I c k Seg;exists c,k;split;[right;exists row;auto|lia].
Qed.
Theorem Yfrl {F}(u:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra:YlO written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u extra -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->forall hp a d,Yn u hp ->Yd6 u hp(YtM Ync written)[auth_row written a;auth_row second d] ->Yfq5 u written second a d.
Proof.
intros Layout Regions hp a d Ptr Pair.
exists bs,tx,msg,fence,first,(YnU owns[auth_row written a;auth_row second d]).
split;[exact(Yfpp u written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra Layout hp a d Ptr Pair)|].
split;[exists 64;split;[lia|left;apply Regions;left;apply QhV.active_key_region]|].
intros row I c k Seg;exists c,k;split;[right;exists row;auto|lia].
Qed.
End QbM8.
Module QbM9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QxB QOE Qbc Qae QnJ QG QJ SiteTracker QeL Qcf QFg Q8c QN QT.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QHr QlD Qau Qa8.
Import QbJ9 Qdu Qab QF5 QpN QbLK QbM7 QbLR.
Definition Yfrm {F} root(gate:state 64 F)site xs written second:=forall u b ls rt,lreach root gate site u ->QJ.entry_call u(strlit "get_code")xs b ls rt ->forall hp a d,Yn u hp ->Yd6 u hp(YtM Ync written) [auth_row written a;auth_row second d] ->Yfq5(set_locals ls(dec_clock u))written second a d.
Definition Yfrn {F} b(e:state 64 F)written second:= (forall v,reached b e(Yh guestFn_htab_set)v ->Yfpm v written second) /\ (forall v hp a d,reached b e(Yh guestFn_get_code)v ->Yn v hp ->Yd6 v hp(YtM Ync written)[auth_row written a;auth_row second d] ->Yfq5 v written second a d).
Import Qdv QaE.
Definition Yfro {F}(s:state 64 F)(written:word 64):=forall log,FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YbF s log/\ w2n log+YP<=w2n written.
Definition Yfrp {F}:Yfrb F:=fun s written claim=>Yfro s written ->claim.
Definition Yfrq {F}:=Yfrg(@Yfrp F) (@Yfrm F)(@Yfrn F).
Local Opaque evaluate arithmetic_reader bodyof guestAst Yi.
End QbM9.
Module QbMA.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM QeL Qbc QJ Qaf QN QT SiteTracker Qcf QrD QQu QY Qbb Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst arithmetic_reader arithmetic_read_only.
Import QbLO Qau QbIe Qae QnJ QaT QU Qbs Qas.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QlD QOE QdQ QHr QbLR QbLK.
Import SourceSemantics Parameters.
Import QbLS QG QbIl QxB.
Import QbLW QbLX QbLJ Qcf QbLM QbM9 QxP.
Definition Yfrr {F} root(e:state 64 F)written second:= (forall g u,In g Yfps ->reached root e(bodyof g)u ->Yfpm u written second) /\ (forall u hp a d,reached root e getcode u ->Yn u hp ->Yd6 u hp(YtM Ync written)[auth_row written a;auth_row second d] ->Yfq5 u written second a d).
Lemma Yfrs {F}(s:state 64 F)ls written second:Yfpm s written second ->Yfpm(set_locals ls(dec_clock s))written second.
Proof.
intros Rows hp a d H Group;set(e:=set_locals ls(dec_clock s))in*.
assert(G0:Yd6 s hp(YtM Ync written)[auth_row written a;auth_row second d]).
{ apply(Yyc e s hp hp _ _ Group(N.le_refl _)eq_refl eq_refl);reflexivity. }
destruct(Rows hp a d H G0)as(bs&tx&msg&fence&first&owns&Tables&Cover).
exists bs,tx,msg,fence,first,owns;split;[|exact Cover].
pose proof Tables as(top&os&fs&ws&P&Al&Cap&_).
apply(YGl s e bs tx msg fence first top top owns Tables P P Al ltac:(lia));reflexivity.
Qed.
Theorem Yfrt input ctxt s0 k en gate written second f e:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YcA en ->lreach YcA en Ykc gate ->Ya gate(strlit "written")written ->w2n written<=w2n second ->reached Ykc gate(bodyof f)e ->account_query f=true ->Yfrr(bodyof f)e written second ->Yfrn(bodyof f)e written second.
Proof.
intros D start Root Pre W Order Visit Q(Accounts&Codes);split;[|exact Codes].
assert(C:code e=Yi)by exact(YJ QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _(Yaa _ _ _ _ Pre)Visit))).
intros v Hit;destruct(YfqR f e v Q C Hit)as(q&u&xs&ls& (At&Here& ->) & [Acct|Code]).
- destruct Acct as(g&Name&Entry);exact(Yfrs u ls written second(Accounts g u Name Entry)).
- destruct Code as(getter&Enter&Path).
refine(YfqS input ctxt s0 k en gate written second getter q u xs ls D Root Pre W Order(reached_trans _ _ _ _ _ _ Visit Enter)Path Here _).
intros hp a d H G;exact(Codes getter hp a d Enter H G).
Qed.
End QbMA.
Module QbMB.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM QeL Qbc QJ QN QT SiteTracker QrD QQu Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst arithmetic_reader arithmetic_read_only.
Import QbLO Qau QbIe QnJ QaT QU Qbs Qas.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QlD.
Import SourceSemantics Parameters.
Import QbLS QbIl QxB.
Import QbLX QbLM.
Import QbMA Qas.
Definition Yfru {F}(en:state 64 F):=forall gate written second,lreach YcA en Ykc gate ->w2n written+88<=w2n second ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->Yfrr Ykc gate written second.
End QbMB.
Module QbMC.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QU.
Open Scope N_scope.
Import asm.
Import QPa QPO Qoz Qtb QbL QaB Qao QBG.
Import list.
Import Qcu QsL QU5 QE6 Qa4 Qab QaB.
Import Qkt.
Import FrameIterationWork.
Import Qa9F Qa3 Qta Qbm Qao Qam.
Import lemmas.
Import Qrl Qbb Qakc Qa3D Qdb Qmk Qyh QaB.
Definition output_window {F}(s:state 64 F)(rec:word 64):=exists size,Ya s(strlit "out_size")size/\(size=n2w 0 \/exists base off,eval s(Ybb(strlit "ev")24)=Some(ValWord base) /\Ya s(strlit "out_start")off/\ w2n(base+off)%w+w2n size<=w2n rec).
Lemma copied_message_output {F}(s t:state 64 F)ev rec tail:code s=Yi ->YjY ev rec tail ->output_window s rec ->evaluate(Ytj,s)=(None,t) ->forall a,w2n rec<=w2n a ->memory t a=memory s a.
Proof.
intros C Geo(size&Size&Window)Run.
destruct(Yhp _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&u&Args&Look&Call&Body& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "out_size");YlD 128]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Size in Args.
destruct(eval s(YlD 128))as[loaded|]eqn:Read;[|discriminate Args].
destruct(Yg4 _ _ _ Read)as(len& ->);injection Args as<-.
rewrite C in Look;change(strlit "min")with(Yadi true)in Look.
pose proof(Yadk true size len _ _ _(dec_clock s)z val Look Call)as ->.
unfold lookup_code in Look;rewrite Yadj in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof(@YCb F _(fun x=>x) (fun _=>false)ltac:(intros f Bad;discriminate Bad) (Yh guestFn_min)eq_refl(set_locals ls(dec_clock s))z _ C Call)as Same.
set(actual:=YTw true size len)in*.
set(st:=set_var(strlit "actual")(ValWord actual)(set_locals(locals s)z))in*.
assert(Mem:memory st=memory s)by exact(f_equal(@memory 64 F)Same).
assert(Fr:Yj st=Yj s)by exact Same.
assert(A:Ya st(strlit "actual")actual)by(unfold Ya,st;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Bound:w2n actual<=w2n size)by(unfold actual;rewrite Yadl;apply N.le_min_l).
rewrite evaluate_eqn in Body;cbn[evaluate_body eval]in Body;rewrite A in Body;cbn[ValWord word_cmp]in Body.
destruct(decide(actual=n2w 0))as[Z|NZ].
- subst actual;rewrite Z in Body;change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Body;cbn iota in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;injection Body as<-;intros a I;change(memory st a=memory s a);rewrite Mem;reflexivity.
- assert(T:bool_decide(actual=n2w 0)=false)by(unfold bool_decide;destruct(decide _);congruence).
rewrite T in Body;cbn iota in Body.
destruct Window as[Z|(base&off&Base&Off&W)].
+rewrite Z in Bound;change(w2n actual<=0)in Bound;exfalso;apply NZ;rewrite<-(n2w_w2n actual);f_equal;lia.
+assert(Here:Ya st(strlit "out_start")off)by(unfold st,Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Off).
assert(Bs:eval st(Ybb(strlit "ev")24)=Some(ValWord base))by(change(eval(Yj st)(Ybb(strlit "ev")24)=Some(ValWord base));rewrite Fr;exact Base).
assert(Cs:code st=Yi)by(change(code(Yj st)=Yi);rewrite Fr;exact C).
pose proof(YaL4 st(Ybb(strlit "ev")24)(Var Local(strlit "out_start"))base off Bs Here)as Dst.
intros a I;change(memory u a=memory s a);rewrite<-Mem.
apply(Yde8 st u ev rec tail _(Ybb(strlit "ev")144)(Var Local(strlit "actual")) (base+off)%w(w2n actual)Cs Geo Dst);[rewrite n2w_w2n;exact A|lia|exact Body|exact I].
Qed.
End QbMC.
Module QPP.
Import QFg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QU.
Open Scope N_scope.
Import asm.
Import Qsy QPa QPO Qoz Qaq Qtb QbL QZ Qao QBG.
Import list.
Import Qcu QsL QU5 QjD QE6 Qa4 Qab.
Import Qkt.
Import FrameIterationWork.
Import Qa9F Qa3 Qta Qao Qam.
Import lemmas.
Import Qrl Qbb QbMC Qyh Q48 Qa3D Qdb Qmk Qab.
Import QeL Qey QEO SiteTracker.
  Definition copy_call:prog 64:=panLang.Call(Some(None,None))(strlit "memcpy") [Op asm.Add[Ybb(strlit "ev")24;Var Local(strlit "out_start")];Ybb(strlit "ev")144;Var Local(strlit "actual")].
Lemma cc_eq:Ytj=DecCall(strlit "actual")One(strlit "min")[Var Local(strlit "out_size");YlD 128] (If(Cmp NotEqual(Var Local(strlit "actual"))(panLang.Const(n2w 0)))copy_call panLang.Skip).
Proof. reflexivity. Qed.
Lemma Yfrv {F}(s u:state 64 F)q args size:code s=Yi ->Ya s(strlit "out_size")size ->lreach Ytj s q u ->YN q(strlit "memcpy")args ->forall d src n,extra.OPT_MMAP(eval u)args=Some[ValWord d;ValWord src;ValWord n] ->exists len,eval s(YlD 128)=Some(ValWord len) /\ w2n n=N.min(w2n size)(w2n len) /\0<w2n n/\ forall base off,eval s(Ybb(strlit "ev")24)=Some(ValWord base) ->Ya s(strlit "out_start")off ->d=(base+off)%w.
Proof.
intros C Size R Here.
rewrite cc_eq in R.
destruct(Yl9 _ _ _ _ _ _ _ _ R)as[(-> &_)|(b&ls&rt&val&z&En&Call&Sh&R1)];[notsite Here|].
pose proof En as(vs&Args&Look&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Size in Args.
destruct(eval s(YlD 128))as[loaded|]eqn:Read;[|discriminate Args].
destruct(Yg4 _ _ _ Read)as(len& ->);injection Args as<-.
rewrite C in Look;change(strlit "min")with(Yadi true)in Look.
pose proof(Yadk true size len _ _ _(dec_clock s)z val Look Call)as ->.
unfold lookup_code in Look;rewrite Yadj in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof(@YCb F _(fun x=>x) (fun _=>false)ltac:(intros f Bad;discriminate Bad) (Yh guestFn_min)eq_refl(set_locals ls(dec_clock s))z _ C Call)as Same.
set(actual:=YTw true size len)in*.
set(st:=set_var(strlit "actual")(ValWord actual)(set_locals(locals s)z))in*.
assert(Fr:Yj st=Yj s)by exact Same.
assert(A:FLOOKUP(locals st)(strlit "actual")=Some(ValWord actual))by(unfold st;exact(YoU _ _ _)).
assert(Bound:w2n actual=N.min(w2n size)(w2n len))by(unfold actual;rewrite Yadl;reflexivity).
destruct(YdMx _ _ _ _ _ _ R1)as[(-> &_)|(gw&Gw&Rb)];[notsite Here|].
destruct(negb(bool_decide(gw=n2w 0)))eqn:Nz.
2:{ apply YJp in Rb;[subst q;notsite Here|intros rr ww LL;inversion LL]. }
change(lreach copy_call st q u)in Rb;unfold copy_call in Rb;apply YFA in Rb;destruct Rb as(-> & ->).
cbn[YN]in Here;destruct Here as[_<-].
intros d src n Av;destruct(mmap3 _ _ _ _ _ _ _ Av)as(A1&_&A3).
cbn[eval]in A3;rewrite A in A3;injection A3 as<-.
exists len;split;[reflexivity|split;[exact Bound|split]].
- destruct(N.eq_dec(w2n actual)0)as[Zero|Pos];[|lia].
assert(A0:actual=n2w 0)by(rewrite<-(n2w_w2n actual),Zero;reflexivity).
cbn[eval]in Gw;rewrite A,A0 in Gw;vm_compute in Gw;injection Gw as<-;vm_compute in Nz;discriminate Nz.
- intros base off Base Off.
assert(Ho:Ya st(strlit "out_start")off)by(unfold st,Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Off).
assert(Bs:eval st(Ybb(strlit "ev")24)=Some(ValWord base))by(change(eval(Yj st)(Ybb(strlit "ev")24)=Some(ValWord base));rewrite Fr;exact Base).
pose proof(YaL4 st(Ybb(strlit "ev")24)(Var Local(strlit "out_start"))base off Bs Ho)as Dst;rewrite Dst in A1;now injection A1.
Qed.
Theorem Yfrw {F}(s u:state 64 F)q f args rec:code s=Yi ->output_window s rec ->lreach Ytj s q u ->YN q f args ->bulk_f f=true ->YfUy u f args rec.
Proof.
intros C(size&Size&Window)R Here Bf.
destruct(YfUz f Bf)as[->| ->];[exfalso;pose proof(Yf2 _ _ _ _ _ _ R Here)as I;vm_compute in I;exact I|].
split;[intro Q;discriminate Q|intros _ d src n Av].
destruct(Yfrv s u q args size C Size R Here d src n Av)as(len&_&Min&Pos&Dst).
destruct Window as[->|(base&off&Base&Off&Bound)].
- change(w2n(n2w 0:word 64))with 0 in Min;lia.
- rewrite(Dst base off Base Off);lia.
Qed.
Ltac skipseq P R Here:=let P':=fresh "P" in let R':=fresh "R" in destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[?Rl|(?w& ?Ew&P' &R')]]; [notsite Here|exfalso;match goal with Rl:lreach _ _ _ _|- _=>pose proof(Yf2 _ _ _ _ _ _ Rl Here)as I;vm_compute in I;exact I end|];clear P R;rename P' into P;rename R' into R.
Import QuO QzF Qmo.
Local Opaque evaluate Yi guestAst.
Lemma Yfrx {F} (ds s:state 64 F):evaluate(If(Cmp NotEqual(YlD 160)(panLang.Const(n2w 0)))Ykj YlU,ds)=(None,s) ->exists arm,(arm=Ykj \/arm=YlU) /\evaluate(arm,ds)=(None,s).
Proof.
intros Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval ds _)as[[[w]| |]|]in Run;try discriminate Run.
destruct(negb(bool_decide(w=n2w 0)))in Run;eauto.
Qed.
Lemma Y1H {F} key e(s t:state 64 F):evaluate(Assign Global key e,s)=(None,t) ->memory t=memory s/\ locals t=locals s.
Proof.
intros Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[v|]in Run;[|discriminate];destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-;split;reflexivity|discriminate].
Qed.
Lemma Yfry {F} (s mid:state 64 F)w:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) ->negb(bool_decide(w=n2w 0))=false ->evaluate(YcE,s)=(None,mid) ->mid=s.
Proof.
intros Test Message Run;apply Bool.negb_false_iff in Message;apply bool_decide_spec in Message;subst w.
set(yes:=match YcE with If _ a _=>a|_=>panLang.Skip end).
pose proof(YaxU _ yes panLang.Skip s mid None Test Run)as Skip.
rewrite evaluate_eqn in Skip;injection Skip as<-;reflexivity.
Qed.
Lemma Yfrz {F}(en:state 64 F)actual ch value rec parent:eval en(Var Global(strlit "cur_cont"))=Some actual ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->Yl en rec 0=panSem.Word parent ->eval(set_var(strlit "child")ch(set_var(strlit "rec")actual en))(YaXd 0)=Some value ->value=ValWord parent.
Proof.
intros R Cur Cell Read;change(FLOOKUP(globals en)(strlit "cur_cont")=Some actual)in R;rewrite Cur in R;injection R as<-.
lazymatch type of Read with eval ?st _=_=>apply(YFJ st rec 0 parent value);[|exact Cell|exact Read]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Yfs0 {F}(sn mid ds:state 64 F)e parent:Ya sn(strlit "parent")parent ->evaluate(Assign Global(strlit "ev")(Var Local(strlit "parent")),sn)=(None,mid) ->evaluate(Assign Global(strlit "cur_cont")e,mid)=(None,ds) ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent).
Proof.
intros Par A B;rewrite evaluate_eqn in A;cbn[evaluate_body eval]in A;rewrite Par in A.
destruct(is_valid_value _ _ _ _)in A;[injection A as<-|discriminate].
rewrite evaluate_eqn in B;cbn[evaluate_body]in B;destruct(eval _ e)as[v|]in B;[|discriminate].
destruct(is_valid_value _ _ _ _)in B;[injection B as<-|discriminate].
cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Ltac keepseq P R Here E:=let P':=fresh "P" in let R':=fresh "R" in destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[?Rl|(?w&E&P' &R')]]; [notsite Here|exfalso;match goal with Rl:lreach _ _ _ _|- _=>pose proof(Yf2 _ _ _ _ _ _ Rl Here)as I;vm_compute in I;exact I end|];clear P R;rename P' into P;rename R' into R.
Lemma Yfs1 {F}(e u:state 64 F)q args:lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "memcpy")args ->exists ds arm s,lreach(Yh guestFn_finish_child)e Yeo ds/\ memory ds=memory e/\(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\(arm=Ykj \/arm=YlU) /\ evaluate(arm,ds)=(None,s) /\ lreach(Yh guestFn_finish_child)e Ytj s/\lreach Ytj s q u.
Proof.
intros R Here.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Yf2 _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
destruct(negb(bool_decide(gwz=n2w 0)))eqn:Message.
{ exfalso;pose proof(Yf2 _ _ _ _ _ _ Rb Here)as I;vm_compute in I;exact I. }
destruct(tseq _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|[Rl2|(w3z&Arm&P3&R3)]];[notsite Here| |].
{ exfalso;pose proof(Yf2 _ _ _ _ _ _ Rl2 Here)as I;vm_compute in I;exact I. }
lazymatch type of Arm with evaluate(_,?ds)=_=>destruct(Yfrx ds w3z Arm)as(arm&Which&Run);exists ds,arm,w3z;split;[exact P|split;[|split;[|exact(conj Which(conj Run(conj P3 R3)))]]]end.
all:destruct(Y1H _ _ _ _ SetRec)as(Mrec&Lrec).
all:destruct(Y1H _ _ _ _ SetEv)as(Mev&Lev).
all:pose proof(Ymy(strlit "kind")YcE eq_refl _ _ None Create Logic.I)as K.
all:cbn[eval]in Test;rewrite Lrec,Lev,K in Test.
all:lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>pose proof(Yfry sn mid gwz Test Message Create)as Same end.
- now rewrite Mrec,Mev,Same.
- intros rec parent Cur Word;rewrite Same in SetEv.
refine(Yfs0 _ _ _ _ parent _ SetEv SetRec).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(Yfrz e v v0 v1 rec parent Ev Cur Word Ev1).
Qed.
Lemma Yfs2 {F}(e u:state 64 F)q args:lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "memcpy")args ->exists ds arm s,lreach(Yh guestFn_finish_child)e Yeo ds/\ memory ds=memory e/\ (arm=Ykj \/arm=YlU) /\ evaluate(arm,ds)=(None,s) /\ lreach(Yh guestFn_finish_child)e Ytj s/\lreach Ytj s q u.
Proof.
intros Site Here;destruct(Yfs1 e u q args Site Here)as(ds&arm&s&D&Mem&_&Which&Run&Scope&Copy);exists ds,arm,s;auto 8.
Qed.
Lemma Yfs3 {F}(e u:state 64 F)q args:lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "memcpy")args ->exists s,lreach(Yh guestFn_finish_child)e Ytj s/\lreach Ytj s q u.
Proof.
intros Site Here;destruct(Yfs2 e u q args Site Here)as(ds&arm&s&_&_&_&_&Scope&Copy);now exists s.
Qed.
  Import Parameters.
End QPP.
Module QSi.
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
Import QPP QtH SiteTracker QFg QeL QEO Qey QsL QjD QuO QzF Qmo QBm QC5 QZ Qao QaG Qaq Qej QeU QQ Qae QN QT QJ Qsy QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma call_leaf {F} o f xs(s u:state 64 F)q:lreach(panLang.Call o f xs)s q u ->match o with Some(_,Some _)=>False|_=>True end ->q=panLang.Call o f xs/\u=s.
Proof.
intros R H;destruct(lreach_first _ _ _ _ R)as[E|(r&w&L&_)];[exact E|exfalso].
inversion L;subst;exact H.
Qed.
Lemma Yfs4 {F} key ex(s t:state 64 F):evaluate(Assign Global key ex,s)=(None,t) -> (exists v,eval s ex=Some v/\FLOOKUP(globals t)key=Some v) /\(forall k,k<>key ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
Proof.
intros Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s ex)as[v|]eqn:V in Run;[|discriminate].
destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate].
split;[exists v;split;[exact V|cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|contradiction]]|].
intros k N;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[subst;contradiction|reflexivity].
Qed.
Definition Yfs5 {F}(ds u:state 64 F):= (exists a b c,evaluate(Yiw,ds)=(None,a) /\evaluate(YWO,a)=(None,b) /\ evaluate(Yqz,b)=(None,c) /\evaluate(YpF,c)=(None,u)) \/ (exists a,evaluate(Ydm,ds)=(None,a) /\evaluate(YpF,a)=(None,u)).
Lemma Yfs6 {F}(e u:state 64 F)q args:lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "stack_push")args -> (exists ds w,lreach(Yh guestFn_finish_child)e Yeo ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/exists ds,lreach(Yh guestFn_finish_child)e Yeo ds/\memory ds=memory e/\ (forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\ (forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) /\ Yfs5 ds u.
Proof.
intros R Here.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Yf2 _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
destruct(negb(bool_decide(gwz=n2w 0)))eqn:Message.
{ left;lazymatch type of P with lreach _ _ _ ?ds=>exists ds,gwz;split;[exact P|split;[exact Test|exact Message]]end. }
right.
destruct(tseq _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|[Rl2|(w3z&Arm&P3&R3)]];[notsite Here| |].
2:{ exfalso;pose proof(Yf2 _ _ _ _ _ _ R3 Here)as I;vm_compute in I;exact I. }
destruct(Y1H _ _ _ _ SetRec)as(Mrec&Lrec).
destruct(Y1H _ _ _ _ SetEv)as(Mev&Lev).
pose proof(Ymy(strlit "kind")YcE eq_refl _ _ None Create Logic.I)as K.
cbn[eval]in Test;rewrite Lrec,Lev,K in Test.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>pose proof(Yfry sn mid gwz Test Message Create)as Same end.
destruct(Yfs4 _ _ _ _ SetRec)as(_&Krec).
destruct(Yfs4 _ _ _ _ SetEv)as(_&Kev).
lazymatch type of P with lreach _ _ _ ?ds=>exists ds end.
split;[exact P|split;[now rewrite Mrec,Mev,Same|split;[|split]]].
- intros rec parent Cur Word;rewrite Same in SetEv.
refine(Yfs0 _ _ _ _ parent _ SetEv SetRec).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(Yfrz e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1),Same;reflexivity.
- pose proof(lrs _ _ _ _ _ _ Pb(l_seql _ _ _))as Pi2.
destruct(tif _ _ _ _ _ _ _ _ Pi2 Rl2)as[(-> &_)|(aw&ATest&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed;unfold Yfs5.
+left.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(Yf2 _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> &_)|[Rx|(b&Eb&Pa2&Ra2)]];[notsite Here|exfalso;pose proof(Yf2 _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa2 Ra2)as[(-> &_)|[Rx|(c&Ec&Pa3&Ra3)]];[notsite Here|exfalso;pose proof(Yf2 _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa3 Ra3)as[(-> &_)|[Rx|(x&Ex&Pa4&Ra4)]];[notsite Here|exfalso;pose proof(Yf2 _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(call_leaf _ _ _ _ _ _ Ra4 Logic.I)as(_& ->).
exists a,b,c;split;[exact Ea|split;[exact Eb|split;[exact Ec|exact Ex]]].
+right.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(Yf2 _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> &_)|[Rx|(x&Ex&Pa2&Ra2)]];[notsite Here|exfalso;pose proof(Yf2 _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(call_leaf _ _ _ _ _ _ Ra2 Logic.I)as(_& ->).
exists a;split;[exact Ea|exact Ex].
Qed.
Import Qac.
Lemma Yfs7 {F}(s t:state 64 F)ev:memory t=memory s ->FLOOKUP(globals t)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr") ->FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr") ->Yg8 s ev ->Yg8 t ev.
Proof.
intros Mem Fp Sp(base&sp&cap&fp&top&C8&C16&C232&Rest).
exists base,sp,cap,fp,top;unfold Yl in*;rewrite Mem,Fp,Sp;auto.
Qed.
  Theorem Yfs8 {F}(e u:state 64 F)q args(rec parent prev hp ew:word 64):mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->YH parent ->Yg8 e parent ->YrW e parent prev ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->Yn e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) -> (forall ds a,lreach(Yh guestFn_finish_child)e Yeo ds ->memory ds=memory e ->evaluate(Yiw,ds)=(None,a) ->parent_fields ds a parent) -> (forall ds a,lreach(Yh guestFn_finish_child)e Yeo ds ->memory ds=memory e ->evaluate(Ydm,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart) ->lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "stack_push")args -> (exists ds w,lreach(Yh guestFn_finish_child)e Yeo ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/YF u parent/\Yg8 u parent/\Yd8s u parent.
Proof.
intros M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge Site Here.
destruct(Yfs6 e u q args Site Here)as[Creation|(ds&Pds&Mem&EvF&Keys&Prefix)];[left;exact Creation|right].
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Pds))as Ms.
pose proof(EvF rec parent Cur Word)as Evds.
assert(Kf:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k)by exact Keys.
assert(Pds':Yg8 ds parent)by(apply(Yfs7 e ds parent Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(Roomd:YrW ds parent prev)by exact(YfSF e ds parent prev Mem Room).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a&b&c&Ea&Eb&Ec&Ex)|(a&Ea&Ex)].
- assert(Acc:evaluate(YoR,a)=(None,c)).
{ unfold YoR;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
assert(Hpd:Yn ds hp)by(unfold Yn;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct(YfSB ds a c u parent prev hp ew Ms Evds Fr Roomd Hpd Hpl Low Gap Empd Ea(Roll ds a Pds Mem Ea)Acc Ex)as(W&K).
destruct(YfS8 ds u parent Pds' W K)as(Pu&Wu).
exact(conj(YJj _ _ _ K Evds)(conj Pu Wu)).
- destruct(Merge ds a Pds Mem Ea)as(Pa&hp' &Hp' &Hpl').
destruct(YfSC ds a u parent prev hp' ew Ms Evds Fr Roomd Low Gap Empd Ea Pa Hp' Hpl' Ex)as(W&K).
destruct(YfS8 ds u parent Pds' W K)as(Pu&Wu).
exact(conj(YJj _ _ _ K Evds)(conj Pu Wu)).
Qed.
Theorem Yfs9 {F}(e u:state 64 F)q args(rec parent prev hp ew:word 64):mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->YH parent ->Yg8 e parent ->YrW e parent prev ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->Yn e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) -> (forall ds a,lreach(Yh guestFn_finish_child)e Yeo ds ->memory ds=memory e ->YF ds parent ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) ->evaluate(Yiw,ds)=(None,a) ->parent_fields ds a parent) -> (forall ds a,lreach(Yh guestFn_finish_child)e Yeo ds ->memory ds=memory e ->YF ds parent ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) ->evaluate(Ydm,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart) ->lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "stack_push")args -> (exists ds w,lreach(Yh guestFn_finish_child)e Yeo ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/YF u parent/\Yg8 u parent/\Yd8s u parent.
Proof.
intros M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge Site Here.
destruct(Yfs6 e u q args Site Here)as[Creation|(ds&Pds&Mem&EvF&Keys&Prefix)];[left;exact Creation|right].
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Pds))as Ms.
pose proof(EvF rec parent Cur Word)as Evds.
assert(Kf:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k)by exact Keys.
assert(Pds':Yg8 ds parent)by(apply(Yfs7 e ds parent Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(Roomd:YrW ds parent prev)by exact(YfSF e ds parent prev Mem Room).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a&b&c&Ea&Eb&Ec&Ex)|(a&Ea&Ex)].
- assert(Acc:evaluate(YoR,a)=(None,c)).
{ unfold YoR;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
assert(Hpd:Yn ds hp)by(unfold Yn;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct(YfSB ds a c u parent prev hp ew Ms Evds Fr Roomd Hpd Hpl Low Gap Empd Ea(Roll ds a Pds Mem Evds Kf Ea)Acc Ex)as(W&K).
destruct(YfS8 ds u parent Pds' W K)as(Pu&Wu).
exact(conj(YJj _ _ _ K Evds)(conj Pu Wu)).
- destruct(Merge ds a Pds Mem Evds Kf Ea)as(Pa&hp' &Hp' &Hpl').
destruct(YfSC ds a u parent prev hp' ew Ms Evds Fr Roomd Low Gap Empd Ea Pa Hp' Hpl' Ex)as(W&K).
destruct(YfS8 ds u parent Pds' W K)as(Pu&Wu).
exact(conj(YJj _ _ _ K Evds)(conj Pu Wu)).
Qed.
End QSi.
Module QR5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QRU Q2I QQ2 QN QT QJ ProtectedGlobal QcF Qaq Qas Qab Qao.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb5d Q9P QaP Q9F Qb5e Qb5f QaM Qcf QcF Q2I QJ.
  Import SiteTracker QsL QCJ.
Import lemmas.
  Import Qaq.
  Fixpoint lsub(p:prog 64):list(prog 64):=p::match p with|Dec _ _ _ b|While _ b|DecCall _ _ _ _ b=>lsub b|Seq a b|If _ a b=>lsub a++lsub b|panLang.Call(Some(_,Some(_,(_,h))))_ _=>lsub h|_=>[]end.
Lemma YfsA:forall root p,List.In p(lsub root) ->forall r,List.In r(lsub p) ->List.In r(lsub root).
Proof.
fix IH 1;intros root p I r J.
destruct root as[|x sh e b|vk x e|x pop es|ea eb|ea eb|ea eb|a b|e a b|e b| | |o f l|x sh f l b|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];cbn[lsub]in I|-*;destruct I as[<-|I];try exact J;right;try contradiction.
- exact(IH b p I r J).
- apply in_or_app;apply in_app_or in I as[I|I];[left;exact(IH a p I r J)|right;exact(IH b p I r J)].
- apply in_or_app;apply in_app_or in I as[I|I];[left;exact(IH a p I r J)|right;exact(IH b p I r J)].
- exact(IH b p I r J).
- destruct o as[[d[[t[k h]]|]]|];try contradiction;exact(IH h p I r J).
- exact(IH b p I r J).
Qed.
Lemma YfsB p:List.In p(lsub p).
Proof. destruct p;left;reflexivity. Qed.
Lemma lchild_sub {F} p(s:state 64 F)q u:lchild p s q u ->List.In q(lsub p).
Proof.
intros L;destruct L;cbn[lsub];first[left;reflexivity|right;first[exact(YfsB _)|apply in_or_app;left;exact(YfsB _)|apply in_or_app;right;exact(YfsB _) |destruct(negb _);apply in_or_app;[left|right];exact(YfsB _)]].
Qed.
Lemma lreach_sub {F} root(start u:state 64 F)q:lreach root start q u ->List.In q(lsub root).
Proof.
intros R;induction R as[|p s q u R IH L];[destruct root;left;reflexivity|].
exact(YfsA root p IH q(lchild_sub p s q u L)).
Qed.
Definition YfsC(p:prog 64):bool:=match p with|panLang.Call _ g _|DecCall _ _ g _ _=>bool_decide(g=strlit "frame_exception") |_=>false end.
Example finish_no_exception_call:forallb(fun p=>negb(YfsC p))(lsub(Yh guestFn_finish_child))=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfsD {F}(fin u:state 64 F)q args:lreach(Yh guestFn_finish_child)fin q u ->YN q(strlit "frame_exception")args ->False.
Proof.
intros R H;pose proof(lreach_sub _ _ _ _ R)as I.
pose proof finish_no_exception_call as All;rewrite forallb_forall in All;specialize(All q I).
destruct q;cbn[YN]in H;try contradiction;destruct H as[->_];cbn[YfsC]in All;rewrite(proj2(bool_decide_spec _)eq_refl)in All;discriminate All.
Qed.
End QR5.
Module QTK.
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
Import QPP QtH QSi QR5 SiteTracker QFg QeL QEO Qey QsL QjD Qyh QuO QzF Qmo QZ Qta Qao QaG Qaq Qej QQ Qcn Qae QN QT QJ Qsy QU Qac Qdb Qbu QdS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Fixpoint psize(p:prog 64):N:=match p with|Dec _ _ _ b|While _ b|DecCall _ _ _ _ b=>1+psize b|Seq a b|If _ a b=>1+psize a+psize b|panLang.Call(Some(_,Some(_,(_,h))))_ _=>1+psize h|_=>1 end.
Lemma YfsE:forall p r,List.In r(lsub p) ->psize r<=psize p.
Proof.
fix IH 1;intros p r I.
destruct p as[|x sh e b|vk x e|x pop es|ea eb|ea eb|ea eb|a b|e a b|e b| | |o f l|x sh f l b|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];cbn[lsub]in I;destruct I as[<-|I];try lia;try contradiction.
- pose proof(IH b r I);cbn[psize];lia.
- apply in_app_or in I as[I|I];[pose proof(IH a r I)|pose proof(IH b r I)];cbn[psize];lia.
- apply in_app_or in I as[I|I];[pose proof(IH a r I)|pose proof(IH b r I)];cbn[psize];lia.
- pose proof(IH b r I);cbn[psize];lia.
- destruct o as[[d[[t[k h]]|]]|];try contradiction;pose proof(IH h r I);cbn[psize];lia.
- pose proof(IH b r I);cbn[psize];lia.
Qed.
Lemma YfsF {F} X(s u:state 64 F)q:N.ltb(psize X)(psize q)=true ->~lreach X s q u.
Proof. intros L R;apply N.ltb_lt in L;pose proof(YfsE X q(lreach_sub X s u q R));lia. Qed.
Ltac szdiff E:=apply(f_equal psize)in E;vm_compute in E;discriminate E.
Ltac dstep P R1 R2:=let P1:=fresh "P" in let Ra:=fresh "R" in let Rb:=fresh "R" in let v:=fresh "v" in let v':=fresh "v" in let E:=fresh "E" in let E':=fresh "E" in let Hv:=fresh "Hv" in destruct(tdecl _ _ _ _ _ _ _ _ _ P R1)as[(E&_)|(v&E&P1&Ra)];[exfalso;szdiff E|];destruct(tdecl _ _ _ _ _ _ _ _ _ P R2)as[(E' &_)|(v' &E' &_&Rb)];[exfalso;szdiff E'|];rewrite E in E';injection E' as Hv;subst v';clear P R1 R2;rename P1 into P;rename Ra into R1;rename Rb into R2.
Ltac sstep P R1 R2:=let P1:=fresh "P" in let Ra:=fresh "R" in let Rb:=fresh "R" in let w:=fresh "w" in let w':=fresh "w" in let E:=fresh "E" in let E':=fresh "E" in let Rl:=fresh "Rl" in let Hw:=fresh "Hw" in destruct(tseq _ _ _ _ _ _ _ P R1)as[(E&_)|[Rl|(w&E&P1&Ra)]]; [exfalso;szdiff E|exfalso;refine(YfsF _ _ _ _ _ Rl);vm_compute;reflexivity|];destruct(tseq _ _ _ _ _ _ _ P R2)as[(E' &_)|[Rl|(w' &E' &_&Rb)]]; [exfalso;szdiff E'|exfalso;refine(YfsF _ _ _ _ _ Rl);vm_compute;reflexivity|];rewrite E in E';injection E' as Hw;subst w';clear P R1 R2;rename P1 into P;rename Ra into R1;rename Rb into R2.
Theorem YfsG {F}(e d1 d2:state 64 F):lreach(Yh guestFn_finish_child)e Yeo d1 ->lreach(Yh guestFn_finish_child)e Yeo d2 ->d1=d2.
Proof.
intros R1 R2.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R1,R2;cbn[guestFn_finish_child body]in R1,R2.
match type of R1 with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 dstep P R1 R2.
do 3 sstep P R1 R2.
destruct(tseq _ _ _ _ _ _ _ P R1)as[(_& ->)|[Rl|(wz&_&_&Rr)]]; [|exfalso;refine(YfsF _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(YfsF _ _ _ _ _ Rr);vm_compute;reflexivity].
destruct(tseq _ _ _ _ _ _ _ P R2)as[(_& ->)|[Rl|(wz&_&_&Rr)]]; [reflexivity|exfalso;refine(YfsF _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(YfsF _ _ _ _ _ Rr);vm_compute;reflexivity].
Qed.
  Lemma YfsH {F}(e s:state 64 F)q args:lreach(Yh guestFn_finish_child)e q s ->YN q(strlit "min")args ->exists ds,lreach(Yh guestFn_finish_child)e Yeo ds/\memory ds=memory e/\ (forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\ (forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) /\ exists w,FLOOKUP(globals ds)(strlit "cur_cont")=Some(ValWord w).
Proof.
intros R Here.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Yf2 _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
destruct(negb(bool_decide(gwz=n2w 0)))eqn:Message.
{ exfalso;pose proof(Yf2 _ _ _ _ _ _ Rb Here)as I;vm_compute in I;exact I. }
destruct(Y1H _ _ _ _ SetRec)as(Mrec&Lrec).
destruct(Y1H _ _ _ _ SetEv)as(Mev&Lev).
pose proof(Ymy(strlit "kind")YcE eq_refl _ _ None Create Logic.I)as K.
cbn[eval]in Test;rewrite Lrec,Lev,K in Test.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>pose proof(Yfry sn mid gwz Test Message Create)as Same end.
destruct(Yfs4 _ _ _ _ SetRec)as((cv&Cv&Cc) &Krec).
destruct(Yfs4 _ _ _ _ SetEv)as(_&Kev).
lazymatch type of P with lreach _ _ _ ?ds=>exists ds end.
split;[exact P|split;[now rewrite Mrec,Mev,Same|split;[|split]]].
- intros rec parent Cur Word;rewrite Same in SetEv.
refine(Yfs0 _ _ _ _ parent _ SetEv SetRec).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(Yfrz e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1),Same;reflexivity.
- destruct(Yg4 _ _ _ Cv)as(cw& ->);exists cw;exact Cc.
Qed.
Corollary YfsI {F}(e s:state 64 F):lreach(Yh guestFn_finish_child)e Ytj s ->exists ds,lreach(Yh guestFn_finish_child)e Yeo ds/\memory ds=memory e/\ (forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\ (forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) /\ exists w,FLOOKUP(globals ds)(strlit "cur_cont")=Some(ValWord w).
Proof. intros R;refine(YfsH e s _ _ R _);rewrite cc_eq;split;reflexivity. Qed.
  Theorem YfsJ {F}(fin:state 64 F)(rec0 parent0 prev hp ew:word 64):mapped fin ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec0) ->Yl fin rec0 0=panSem.Word parent0 ->YH parent0 ->Yg8 fin parent0 ->YrW fin parent0 prev ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent0 ->Yn fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) -> (forall ds a,lreach(Yh guestFn_finish_child)fin Yeo ds ->memory ds=memory fin ->evaluate(Yiw,ds)=(None,a) ->parent_fields ds a parent0) -> (forall ds a,lreach(Yh guestFn_finish_child)fin Yeo ds ->memory ds=memory fin ->evaluate(Ydm,ds)=(None,a) ->parent_fields ds a parent0/\exists hp',Yn a hp' /\w2n hp'<=scratchStart) ->forall ds arm s len parent rec,lreach(Yh guestFn_finish_child)fin Yeo ds ->memory ds=memory fin ->YF ds parent -> (arm=Ykj \/arm=YlU) ->evaluate(arm,ds)=(None,s) ->lreach(Yh guestFn_finish_child)fin Ytj s ->eval s(YlD 128)=Some(ValWord len) ->0<w2n len ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->0<w2n(Y8(memory fin)rec 80) ->Yl s parent 24=Yl ds parent 24.
Proof.
intros M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge ds arm s len parent rec Dispatch Mem A Which Run Scope _ _ _ _.
destruct(YfsI fin s Scope)as(d&Pd&_&EvF&Kf&cw&Cw).
pose proof(YfsG fin ds d Dispatch Pd)as Same;subst d.
pose proof(EvF rec0 parent0 Cur Word)as Ev0.
unfold YF in A;rewrite Ev0 in A;injection A as<-.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Dispatch))as Ms.
assert(Pds:Yg8 ds parent0)by(apply(Yfs7 fin ds parent0 Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
assert(Hpd:Yn ds hp)by(unfold Yn;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
assert(Roomd:YrW ds parent0 prev)by exact(YfSF fin ds parent0 prev Mem Room).
assert(St:Ya7 ds parent0 cw)by exact(conj Ev0(conj Cw(conj(ex_intro _ ew Empd)Pds))).
destruct Which as[->| ->].
- exact(YfSD ds s parent0 cw prev hp Ms Fr St Roomd Hpd Hpl Low Gap(fun a Ra=>Roll ds a Dispatch Mem Ra)Run 24 ltac:(unfold YnG;auto)).
- exact(YfSE ds s parent0 cw prev Ms Fr St Roomd Low Gap(fun a Ra=>Merge ds a Dispatch Mem Ra)Run 24 ltac:(unfold YnG;auto)).
Qed.
Theorem YfsK {F}(fin:state 64 F)(rec0 parent0 prev hp ew:word 64):mapped fin ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec0) ->Yl fin rec0 0=panSem.Word parent0 ->YH parent0 ->Yg8 fin parent0 ->YrW fin parent0 prev ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent0 ->Yn fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) -> (forall ds a,lreach(Yh guestFn_finish_child)fin Yeo ds ->memory ds=memory fin ->YF ds parent0 ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals fin)k) ->evaluate(Yiw,ds)=(None,a) ->parent_fields ds a parent0) -> (forall ds a,lreach(Yh guestFn_finish_child)fin Yeo ds ->memory ds=memory fin ->YF ds parent0 ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals fin)k) ->evaluate(Ydm,ds)=(None,a) ->parent_fields ds a parent0/\exists hp',Yn a hp' /\w2n hp'<=scratchStart) ->forall ds arm s len parent rec,lreach(Yh guestFn_finish_child)fin Yeo ds ->memory ds=memory fin ->YF ds parent -> (arm=Ykj \/arm=YlU) ->evaluate(arm,ds)=(None,s) ->lreach(Yh guestFn_finish_child)fin Ytj s ->eval s(YlD 128)=Some(ValWord len) ->0<w2n len ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->0<w2n(Y8(memory fin)rec 80) ->Yl s parent 24=Yl ds parent 24.
Proof.
intros M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge ds arm s len parent rec Dispatch Mem A Which Run Scope _ _ _ _.
destruct(YfsI fin s Scope)as(d&Pd&_&EvF&Kf&cw&Cw).
pose proof(YfsG fin ds d Dispatch Pd)as Same;subst d.
pose proof(EvF rec0 parent0 Cur Word)as Ev0.
unfold YF in A;rewrite Ev0 in A;injection A as<-.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Dispatch))as Ms.
assert(Pds:Yg8 ds parent0)by(apply(Yfs7 fin ds parent0 Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
assert(Hpd:Yn ds hp)by(unfold Yn;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
assert(Roomd:YrW ds parent0 prev)by exact(YfSF fin ds parent0 prev Mem Room).
assert(St:Ya7 ds parent0 cw)by exact(conj Ev0(conj Cw(conj(ex_intro _ ew Empd)Pds))).
destruct Which as[->| ->].
- exact(YfSD ds s parent0 cw prev hp Ms Fr St Roomd Hpd Hpl Low Gap(fun a Ra=>Roll ds a Dispatch Mem Ev0 Kf Ra)Run 24 ltac:(unfold YnG;auto)).
- exact(YfSE ds s parent0 cw prev Ms Fr St Roomd Low Gap(fun a Ra=>Merge ds a Dispatch Mem Ev0 Kf Ra)Run 24 ltac:(unfold YnG;auto)).
Qed.
End QTK.
Module Qh8.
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
Import QPP QtH QR5 SiteTracker QFg QeL QEO QsL QjD QuO QzF QZ Qao QaG QQ QN QT QJ Qsy QU Qac.
Open Scope N_scope.
Import QTK Qjm QCc QFv Qap Qaz Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Ltac d1 P R:=let P1:=fresh "P" in let R1:=fresh "R" in let v:=fresh "v" in let E:=fresh "Ev" in let E0:=fresh "E" in destruct(tdecl _ _ _ _ _ _ _ _ _ P R)as[(E0&_)|(v&E&P1&R1)];[exfalso;szdiff E0|];clear P R;rename P1 into P;rename R1 into R.
Ltac s1 P R E:=let P1:=fresh "P" in let R1:=fresh "R" in let w:=fresh "w" in let E0:=fresh "E" in let Rl:=fresh "Rl" in destruct(tseq _ _ _ _ _ _ _ P R)as[(E0&_)|[Rl|(w&E&P1&R1)]]; [exfalso;szdiff E0|exfalso;refine(YfsF _ _ _ _ _ Rl);vm_compute;reflexivity|];clear P R;rename P1 into P;rename R1 into R.
Lemma YVn {F}(e ds:state 64 F):lreach(Yh guestFn_finish_child)e Yeo ds ->FLOOKUP(locals ds)(strlit "child")=FLOOKUP(globals e)(strlit "ev").
Proof.
intros R.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
s1 P R Create. s1 P R SetEv. s1 P R SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(_& ->)|[Rl|(wz&_&_&Rr)]]; [|exfalso;refine(YfsF _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(YfsF _ _ _ _ _ Rr);vm_compute;reflexivity].
destruct(Y1H _ _ _ _ SetRec)as(_&Lrec);destruct(Y1H _ _ _ _ SetEv)as(_&Lev).
rewrite Lrec,Lev,(Ymy(strlit "child")YcE eq_refl _ _ None Create Logic.I).
cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
Qed.
  Definition YqK {F}(s:state 64 F)(child:word 64):= (YJx(memory s)child 168 264/\YJx(memory s)child 176 272) \/exists hp a b,Yfs s hp child a b/\w2n hp<=w2n child.
Lemma YfsL {F}(s t:state 64 F)(child parent:word 64):mapped s ->Ya s(strlit "child")child ->YH child ->YH parent ->w2n child<=w2n parent ->YqK s child ->evaluate(Yiw,s)=(None,t) ->parent_fields s t parent.
Proof.
intros M Ch Fc Fp Le[(A&B)|(hp&a&b& (Ac&St&A20&S52&AR&SR&Away&_) &Floor)]E.
- destruct(YaB YE Yiw s)as(k&W).
destruct(YeWh s t child k M Ch A B E W)as(_&Mem&_).
intros i _;unfold Yl;apply Mem.
- exact(YfRp s t child hp a b parent M Ch Floor Fc Fp Le Ac St A20 S52 AR SR Away E).
Qed.
Lemma YfsM {F}(s t:state 64 F)child:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->YqK s child ->YqK t child.
Proof.
intros Mem Dom Byte[(A&B)|(hp&a&b&R&Floor)];[left;rewrite Mem;exact(conj A B)|right].
exists hp,a,b;exact(conj(YdDI s t hp child a b Mem Dom Byte R)Floor).
Qed.
  Import SourceSemantics.
Import Quz Qab Qy9.
  Lemma YfsN {F}(fin:state 64 F)(ev parent:word 64):mapped fin ->YF fin ev ->YH ev ->YH parent ->w2n ev<=w2n parent ->YqK fin ev ->forall ds a,lreach(Yh guestFn_finish_child)fin Yeo ds ->memory ds=memory fin ->YF ds parent ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals fin)k) ->evaluate(Yiw,ds)=(None,a) ->parent_fields ds a parent.
Proof.
intros M Ev Fc Fp Le Ready ds a D Mem _ _ Run.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ D))as Md.
assert(Ch:Ya ds(strlit "child")ev)by(unfold Ya;rewrite(YVn fin ds D);exact Ev).
assert(Rd:YqK ds ev).
{ apply(YfsM fin ds ev Mem);[exact(eq_trans(proj2 Md)(eq_sym(proj2 M)))|exact(reached_byte_order _ _ _ _(Yaa _ _ _ _ D))|exact Ready]. }
exact(YfsL ds a ev parent Md Ch Fc Fp Le Rd Run).
Qed.
  Definition YNy:=match drop_declarations 11(Yh guestFn_finish_child)with Seq _ r=>r|_=>panLang.Skip end.
Lemma YfsO {F} X(s u:state 64 F)q:existsb(fun r=>N.eqb(psize r)(psize q))(lsub X)=false ->~lreach X s q u.
Proof.
intros H R;pose proof(lreach_sub X s u q R)as I.
assert(T:existsb(fun r=>N.eqb(psize r)(psize q))(lsub X)=true)by(apply existsb_exists;exists q;split;[exact I|apply N.eqb_refl]).
congruence.
Qed.
Lemma YfsP {F} p(s:state 64 F)r w:lchild p s r w ->(exists g b,p=While g b) \/psize r<psize p.
Proof. intros L;destruct L;first[left;do 2 eexists;reflexivity|right;cbn[psize];try destruct(negb _);lia]. Qed.
Lemma YfsQ {F} p(s u:state 64 F):(forall g b,p<>While g b) ->lreach p s p u ->u=s.
Proof.
intros NW R;destruct(lreach_first _ _ _ _ R)as[(_& ->)|(r&w&L&R')];[reflexivity|exfalso].
destruct(YfsP _ _ _ _ L)as[(g&b&E)|Lt];[exact(NW g b E)|].
pose proof(YfsE r p(lreach_sub r w u p R'));lia.
Qed.
Lemma YfsR {F}(e sn mid:state 64 F):lreach(Yh guestFn_finish_child)e YcE sn ->evaluate(YcE,sn)=(None,mid) ->lreach(Yh guestFn_finish_child)e YNy mid.
Proof.
intros R Run.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(E&_)|[Rl|(w&_&_&Rr)]].
- exfalso;szdiff E.
- assert(NW:forall g b,YcE<>While g b)by(intros g b X;vm_compute in X;discriminate X).
pose proof(YfsQ _ _ _ NW Rl)as ->.
exact(lrs _ _ _ _ _ _ P(l_seqr _ _ _ _ Run)).
- exfalso;refine(YfsO _ _ _ _ _ Rr);vm_compute;reflexivity.
Qed.
  Lemma YfsS {F}(e ds:state 64 F):lreach(Yh guestFn_finish_child)e Yeo ds ->exists sn mid,lreach(Yh guestFn_finish_child)e YcE sn/\Yj sn=Yj e/\ FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(YcE,sn)=(None,mid) /\ memory ds=memory mid/\locals ds=locals mid/\ (forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)).
Proof.
intros R.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pcr.
s1 P R Create. s1 P R SetEv. s1 P R SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(_& ->)|[Rl|(wz&_&_&Rr)]]; [|exfalso;refine(YfsF _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(YfsF _ _ _ _ _ Rr);vm_compute;reflexivity].
destruct(Y1H _ _ _ _ SetRec)as(Mrec&Lrec);destruct(Y1H _ _ _ _ SetEv)as(Mev&Lev).
pose proof(Ymy(strlit "parent")YcE eq_refl _ _ None Create Logic.I)as Kp.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid)=>exists sn,mid end.
split;[exact Pcr|split;[reflexivity|split;[|split;[exact Create|split;[now rewrite Mrec,Mev|split;[now rewrite Lrec,Lev|]]]]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- intros rec parent Cur Word.
refine(Yfs0 _ _ _ _ parent _ SetEv SetRec).
unfold Ya;rewrite Kp;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(Yfrz e v v0 v1 rec parent Ev Cur Word Ev1).
Qed.
  Lemma YfsT {F}(fin:state 64 F)(rec ev parent:word 64):mapped fin ->YF fin ev ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->Yl fin rec 0=panSem.Word parent ->YH ev ->YH parent ->w2n ev<=w2n parent -> (forall sn mid,lreach(Yh guestFn_finish_child)fin YcE sn ->Yj sn=Yj fin ->evaluate(YcE,sn)=(None,mid) ->YqK mid ev) ->forall ds v a,lreach(Yh guestFn_finish_child)fin Yeo ds ->evaluate(Yiw,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent.
Proof.
intros M Ev Cur Word Fc Fp Le Ready ds v a D Run.
destruct(YfsS fin ds D)as(sn&mid&Lsn&Frame&Ch&Cr&Mem&Loc&_).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ D))as Md.
assert(Mx:mapped(set_var(strlit "empty")v ds))by exact(conj(proj1 Md)(proj2 Md)).
assert(Chx:Ya(set_var(strlit "empty")v ds)(strlit "child")ev).
{ unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|].
rewrite(YVn fin ds D);exact Ev. }
assert(Csn:code sn=Yi)by(change(code(Yj sn)=Yi);rewrite Frame;exact(proj1 M)).
assert(Rx:YqK(set_var(strlit "empty")v ds)ev).
{ apply(YfsM mid _ ev).
- exact Mem.
- assert(Msn:mapped sn)by(split;[exact Csn|change(memaddrs(Yj sn)=ordinaryDomain);rewrite Frame;exact(proj2 M)]).
change(memaddrs ds=memaddrs mid);rewrite(proj2 Md),(proj2(YI _ _ _ _ Cr Msn));reflexivity.
- change(be ds=be mid);rewrite(reached_byte_order _ _ _ _(Yaa _ _ _ _ D)),(evaluated_byte_order _ _ _ _ Cr).
change(be fin=be(Yj sn));rewrite Frame;reflexivity.
- exact(Ready sn mid Lsn Frame Cr). }
exact(YfsL _ a ev parent Mx Chx Fc Fp Le Rx Run).
Qed.
End Qh8.
Module QbMD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbIf QbIK Q2v QbIg QbIJ QxB Qce QbIi Qbc Qae QnJ QG QY QJ SiteTracker QeL QU QFg QEO Q8c QQ QT Qac Qaw Qah.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QbIn QaEf Qh8 QZ Qaa Qab QRt QkC.
Definition YfsU {F}(en:state 64 F):=exists msg key hp,eval en Y9z=Some(ValWord msg) /\Yn en hp/\w2n msg+176<=w2n hp/\ sourceBase<=w2n key/\w2n key+27<=w2n hp/\Yl en msg 32=Word key.
Lemma YfsV {F}(s:state 64 F)msg key value:Ya s(strlit "msg")msg ->Yl s msg 32=Word key ->eval s Yfhj=Some value ->value=ValWord key.
Proof.
intros M Cell E.
change(match eval s(increment(strlit "msg")(n2w 32))with|Some(Val(Word a))=>mem_load One a(memaddrs s)(memory s)(structs s)|_=>None end=Some value)in E.
rewrite(Ybg _ _ _ _ M)in E;cbn[ValWord mem_load mem_load_f]in E.
destruct(classical_dec _)in E;try discriminate E.
change(memory s(msg+n2w 32)%w=Word key)in Cell;rewrite Cell in E;injection E as<-;reflexivity.
Qed.
Theorem YfsW input ctxt s0 k en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YcA en ->YfsU en ->Yfht en.
Proof.
intros D start Root(msg&key&hp&Read&Hp&Room&Low&High&Slot)u tab value R Named Actual.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(lr0 YcA en)as P.
rewrite written_prefix_shape in R.
change(lreach YcA en(Dec(strlit "msg")One Y9z(Dec(strlit "te")One(YfhY 8)(Dec(strlit "benv")One(YfhY 0) (DecCall(strlit "written")One(strlit "htab_new")YfgV YfhX))))en)in P.
destruct(tdecl _ _ _ _ _ _ _ _ _ P R)as[(Bad&_)|(v&V&P1&R1)];[discriminate Bad|rewrite Read in V;injection V as<-].
destruct(tdecl _ _ _ _ _ _ _ _ _ P1 R1)as[(Bad&_)|(te&T&P2&R2)];[discriminate Bad|].
destruct(tdecl _ _ _ _ _ _ _ _ _ P2 R2)as[(Bad&_)|(ben&Bn&P3&R3)];[discriminate Bad|].
set(caller:=set_var(strlit "benv")ben(set_var(strlit "te")te(set_var(strlit "msg")(ValWord msg)en)))in*.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P3 R3)as[(Bad&_)|(body&ls&rt&rv&fin&Enter&Run&_&P4&R4)];[discriminate Bad|].
pose proof(reached_trans _ _ _ _ _ _ Root(Yaa _ _ _ _ P3))as At.
destruct constructor_heap_checks as(W&I&F).
destruct(Ydb2 start caller YfhT(DecCall(strlit "written")One(strlit "htab_new")YfgV YfhX)M(Yac _ _ _ D)W I eq_refl eq_refl F eq_refl At)as(h&Ptr&Base&Limit&Align).
change(Yn en h)in Ptr;unfold Yn in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
destruct(YfgW caller body ls rt(proj1 Me)Enter)as(-> &KL&Cap).
destruct(Y4J(set_locals ls(dec_clock caller))fin hp 20 24 4 rv Me Hp Base Limit Align ltac:(vm_compute;reflexivity)KL Cap Run)as(-> &stop&New).
set(gate:=set_var(strlit "written")(ValWord hp)(set_locals(locals caller)fin))in*.
assert(Cell:w2n(msg+n2w 32)%w+8<=w2n hp)by(rewrite Yo by(pose proof(w2n_lt hp);lia);lia).
pose proof(Ybnd(set_locals ls(dec_clock caller))fin hp _ Me Hp Limit Run _ Cell)as Kept.
assert(Written:Ya gate(strlit "written")hp)by apply YqD.
rewrite written_first_site in P4,R4.
destruct(tseq _ _ _ _ _ _ _ P4 R4)as[(Bad&_)|[Inside|(z&Insert&P5&R5)]].
- discriminate Bad.
- destruct(lreach_first _ _ _ _ Inside)as[(Bad&_)|(? & ? &L&_)];[discriminate Bad|inversion L].
- destruct(YfgT _ _ _ _ _(path_mapped _ _ _ _ Me(Yaa _ _ _ _ P4))Written New Insert)as(_&Loc&_&_&Old).
rewrite recipient_prefix_shape in P5,R5.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P5 R5)as[(Bad&_)|(rd&rl&rr&val&mid&Call&Zero&_&P6&R6)];[discriminate Bad|].
pose proof(YfsQ(Seq Yfhk Yfhl)_ _ ltac:(intros;discriminate)R6)as ->.
destruct Call as(vs&Args&Look&_);rewrite(Ydb _ _ _ _(proj1 Me)P5)in Look.
pose proof(Yb3 2(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs rd rl rr Look(set_locals rl(dec_clock z))mid _(Ydb _ _ _ _(proj1 Me)P5)Zero)as Data.
set(cond:=set_var(strlit "vz")val(set_locals(locals z)mid))in*.
assert(Names:forall n,n<>strlit "vz" ->FLOOKUP(locals cond)n=FLOOKUP(locals gate)n).
{ intros n Ne;unfold cond;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;destruct(decide _);congruence. }
unfold Ya in Named;rewrite Names in Named by discriminate;rewrite Written in Named;injection Named as<-.
assert(Msg:Ya cond(strlit "msg")msg).
{ unfold Ya;rewrite Names by discriminate;unfold gate,caller;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Mem:Yl cond msg 32=Yl z msg 32)by exact(f_equal(fun m=>m(msg+n2w 32)%w)(f_equal fst Data)).
assert(GateCell:Yl gate msg 32=Yl en msg 32)by exact Kept.
assert(Final:Yl cond msg 32=Word key)by(exact(eq_trans Mem(eq_trans(Old _(or_introl Cell))(eq_trans GateCell Slot)))).
exists key;exact(conj(YfsV cond msg key value Msg Final Actual)(conj Low High)).
Qed.
End QbMD.
Module QbME.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbJ0 QbIh QxB QbIp QcF QpC SiteEm SiteTracker Qcf QJ Qaf QT QN QnJ.
Open Scope N_scope.
Local Opaque evaluate.
Import QbJ2 Qaxb QcC Qak Qh1.
Definition delete_call(p:prog 64):=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "jdel") |_=>false end.
Example delegated_destroy_check:forallb(fun p=>negb(delete_call p))(subs YcA)=true/\ forallb(fun g=>bool_decide(g=strlit "destroy_storage") ||forallb(fun p=>negb(delete_call p))(subs(bodyof g)))YQ9=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YfsX {F} mark(en s:state 64 F)site:forallb(fun p=>negb(mark p))(subs YcA)=true ->forallb(fun g=>bool_decide(g=strlit "destroy_storage") ||forallb(fun p=>negb(mark p))(subs(bodyof g)))YQ9=true ->code en=Yi ->reached YcA en site s ->mark site=true ->exists u,reached YcA en(Yh guestFn_destroy_storage)u/\ lreach(Yh guestFn_destroy_storage)u site s.
Proof.
intros No Class C Visit Mark;destruct delegation_update_scope as(A&B&_).
pose(Yfim:=fun f I=>Yso f YQ9(proj1(forallb_forall _ _)A f I)).
pose(child_member:=fun g f Ig I=>Yso f YQ9(proj1(forallb_forall _ _) (proj1(forallb_forall _ _)B g Ig)f I)).
destruct(YPl _ _ _ _ Visit)as[L|(p&u&g&xs&b&ls&sh&Prior&Here&Enter&L)].
- pose proof(proj1(forallb_forall _ _)No _(lreach_sub _ _ _ _ L))as Bad;change(negb(mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
- assert(Ig:In g YQ9).
{ destruct(YdiB YcA en YQ9 C Yfim child_member _ _ Prior)as[P|(f&If&Ip)].
- exact(Yfim g(YKG _ _ _ _(lreach_sub _ _ _ _ P)Here)).
- exact(child_member f g If(YKG _ _ _ _ Ip Here)). }
pose proof(YbD _ _ _ _ _ _ _ _ _ Prior Here Enter)as Inside.
pose proof(entry_body _ _ _ _ _ _(YJ _ _ C _ _ Prior)Enter)as Body.
pose proof(proj1(forallb_forall _ _)Class _ Ig)as K;apply orb_true_iff in K as[K|K].
+apply bool_decide_spec in K;subst g;exists(set_locals ls(dec_clock u));subst b;exact(conj Inside L).
+subst b;pose proof(proj1(forallb_forall _ _)K _(lreach_sub _ _ _ _ L))as Bad;change(negb(mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
Qed.
Theorem YfsY {F}(en s:state 64 F)site:code en=Yi ->reached YcA en site s ->delete_call site=true ->exists u,reached YcA en(Yh guestFn_destroy_storage)u/\ lreach(Yh guestFn_destroy_storage)u site s.
Proof. exact(YfsX delete_call en s site(proj1 delegated_destroy_check)(proj2 delegated_destroy_check)). Qed.
Theorem YfsZ {F}(en z:state 64 F):code en=Yi ->reached YcA en(YMJ true)z ->exists writer,reached YcA en(Yh guestFn_destroy_storage)writer/\ reached(Yh guestFn_destroy_storage)writer(YMJ true)z.
Proof.
intros C At;destruct journal_origin_checks as(Names&Parents&_).
destruct(Ygi YeJt(fun _=>false)Qaxb.journal_name Names Parents YcA en z(YMJ true)C eq_refl eq_refl At eq_refl)as(p&s&Prior&_& [Bad|(f&xs&ls&rt&N&Here&Enter& ->)]);[discriminate Bad|].
assert(Name:f=strlit "jdel").
{ unfold Qaxb.journal_name in N;apply orb_true_iff in N as[N|N];apply bool_decide_spec in N;subst f;[|reflexivity].
pose proof Enter as(vs&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(YJ _ _ C _ _ Prior)(jname_declaration false)Look)as Bad;discriminate Bad. }
subst f;assert(D:delete_call p=true)by(destruct p;try contradiction;destruct Here as[-> ->];reflexivity).
destruct(YfsY en s p C Prior D)as(w&W&L).
exists w;split;[exact W|exact(YeX _ w p s _ xs _ ls rt(Yaa _ _ _ _ L)Here Enter)].
Qed.
End QbME.
Module QbMF.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QT QU QaP QJ QmE Qbi QaK QN Qau Qa8 Qad.
Open Scope N_scope.
Local Opaque evaluate.
Theorem Yfsa {F}(s t:state 64 F)hp row ret a:Ybi s hp row ->w2n hp<=w2n Yy ->code s=Yi ->Ya s(strlit "t")(Yq row) ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros Ready Hi Code Tab Run Above.
apply(YwH s t row hp ret Ready Code Tab Run a).
destruct Ready as(Base&Width&Stride&Arrays).
intros(b&n&Segment&Cell&CellEnd).
destruct(YcI s hp _ _ _ _ Arrays Base Stride b n Segment)as(_&_&End).
change scratchStart with(w2n Yy)in Above;lia.
Qed.
End QbMF.
Module QbMG.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QZ QT QUl Qb0a QaE QQ Qac Qab QJ QDq Qb0R QaK QbMF QVo Qau QaT Qa0.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation table_set:= (Yh guestFn_htab_set).
Local Abbreviation table_del:= (Yh guestFn_htab_del).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.
Theorem Yfsb {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret a:mapped en ->Yam s bs pl rows n bo arr tx log builder msg fence first ->reached clear_storage en table_set s ->evaluate(table_set,s)=(Some(panSem.Return ret),t) ->scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros Map Layout Visit Run High.
pose proof Layout as(h&past&fresh&warm&Ptr&Al&Fit&Bs&Tx&Fence&Msg&First&Block&Ts&_).
destruct(Y3k en s tx(proj1 Map)Visit Ts)as(tab&key&_&Field&T&K&V).
destruct(Yz4 s bs pl rows n bo arr tx log builder msg fence first storage_mark_row tab Layout ltac:(unfold storage_mark_row;cbn[tx_rows List.In];tauto)Field)as(hp&row&Hp&Hi&Address&_&Ready&Apart).
subst tab;exact(YM3 s t hp row key(n2w 1)ret Ready Hp Hi(path_mapped _ _ _ _ Map Visit)T K V Run a High).
Qed.
Theorem Yfsc {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret a:mapped en ->Yam s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->Yl s tx 32=Yl en tx 32 ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->reached clear_storage en journal_del s ->evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros Map Layout Ts Outer Before After Log Cap Visit Run High.
destruct(YZv en s tx(proj1 Map)Visit Ts)as(tab&key&_&Slot&T&K).
destruct(Yeav clear_storage en s t bs pl rows n bo arr tx log builder msg fence first tab key ret Map Layout Before After Log Cap T K Visit Run)as[Early|(inside&last&v&Seen&Eval&End&Live&Table&Key&Fields&Keep)].
- exact(f_equal(fun data=>fst data a)Early).
- assert(AtField:Yl inside tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Slot).
destruct(Yz4 inside bs pl rows n bo arr tx log builder msg fence first storage_outer_row tab Live ltac:(unfold storage_outer_row;cbn[tx_rows List.In];tauto)AtField)as(hp&row&Hp&Hi&Address&_&Ready&Apart).
subst tab;change(memory(Yj t)a=memory s a);rewrite End.
change(memory last a=memory s a).
rewrite(Yfsa inside last hp row v a Ready Hi(proj1(path_mapped _ _ _ _ Map Seen))Table Eval High).
exact(Keep a High).
Qed.
End QbMG.
Module QbMH.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QaC QZ QT QUl Qb0a QaE QQ Qac Qab QJ QmE QsM Qb0R QaK QHl QVo Qat Qau QaT Qae Qa0.
Open Scope N_scope.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation table_set:=(Yh guestFn_htab_set).
Local Abbreviation journal_del:=(Yh guestFn_jdel).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.
Local Lemma Yfsd(msg fence first a:word 64):w2n fence<=w2n msg ->w2n msg+176<=w2n first ->YC msg 176 a ->YC fence(w2n first-w2n fence)a.
Proof. unfold YC;lia. Qed.
Theorem Yfse {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret a:mapped en ->Yam s bs pl rows n bo arr tx log builder msg fence first ->reached clear_storage en table_set s ->evaluate(table_set,s)=(Some(panSem.Return ret),t) ->YC msg 176 a ->memory t a=memory s a.
Proof.
intros Map Layout Visit Run Cell.
pose proof Layout as(h&past&fresh&warm&Ptr&Al&Fit&Bs&Tx&Fence&Msg&First&Block&Ts&BlockRows&TxRows&WarmRows&Group&Distinct&Bounds).
destruct(Y3k en s tx(proj1 Map)Visit Ts)as(tab&key&_&Field&T&K&V).
destruct(Yz4 s bs pl rows n bo arr tx log builder msg fence first storage_mark_row tab Layout ltac:(unfold storage_mark_row;cbn[tx_rows List.In];tauto)Field)as(hp&row&Hp&Hi&Address&_&Ready&Apart).
unfold Yn in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-;subst tab.
assert(Own:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;split;reflexivity).
assert(Low:88<=w2n fence)by(exact(proj1(Bounds _ _ Own))).
exact(Yla s t h row key(n2w 1)ret Ready Ptr Hi(path_mapped _ _ _ _ Map Visit)T K V Run fence(w2n first-w2n fence)a Low ltac:(lia)ltac:(lia)((proj1(YfK _ _))Apart _ _ Own) (Yfsd msg fence first a Fence Msg Cell)).
Qed.
Theorem Yfsf {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret a:mapped en ->Yam s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->Yl s tx 32=Yl en tx 32 ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->reached clear_storage en journal_del s ->evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->YC msg 176 a ->memory t a=memory s a.
Proof.
intros Map Layout Ts Outer Before After Log Cap Visit Run Cell.
pose proof Layout as(h&past&fresh&warm&Ptr&Al&Fit&Bs&Tx&Fence&Msg&First&_).
destruct(YZv en s tx(proj1 Map)Visit Ts)as(tab&key&_&Slot&T&K).
destruct(Yeau clear_storage en s t bs pl rows n bo arr tx log builder msg fence first tab key ret Map Layout Before After Log Cap T K Visit Run)as[Early|(inside&last&v&Seen&Eval&End&Live&Table&Key&Fields&Keep&hp&stop&Heap&Stop&Align&Span&BsG&TxG&Domain&Byte&Writes)].
- exact(f_equal(fun data=>fst data a)Early).
- unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
assert(AtField:Yl inside tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Slot).
destruct(Yz4 inside bs pl rows n bo arr tx log builder msg fence first storage_outer_row tab Live ltac:(unfold storage_outer_row;cbn[tx_rows List.In];tauto)AtField)as(next&row&Next&Hi&Address&_&Ready&Apart).
subst tab.
assert(Own:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;split;reflexivity).
assert(Disjoint:Yav(fun b len=>b=fence/\len=w2n first-w2n fence)row).
{ intros b len b' len' [-> ->]Segment;exact(Apart _ _ _ _ Own Segment). }
change(memory(Yj t)a=memory s a);rewrite End.
change(memory last a=memory s a).
rewrite(YwH inside last row next v Ready(proj1(path_mapped _ _ _ _ Map Seen))Table Eval a(Yd3U row fence(w2n first-w2n fence)a Disjoint(Yfsd msg fence first a Fence Msg Cell))).
unfold YC in Cell;apply Writes;[left;lia|lia].
Qed.
End QbMH.
Module QbMI.
Import Base.
Import words alignment.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC QZ QT QU Qaa QaL QQ Qg7 Qeh Qab QsM Qbi QaK QOk Qat Qau QaT Qx7 Qae Qa8 QcN Qad.
Open Scope N_scope.
Theorem Yfsg {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first owner spec selected hp key value ret:let owns:=YS bs pl rows n bo arr tx log builder fence first in Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In spec(owner_rows owner) ->Yl s(owner_record owner bs tx msg)(record_offset spec)=Word(Yq selected) ->YaS s hp selected ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YOW s hp selected key ->Yb2 s bs tx -> (forall base off row,(base=bs/\off=72 \/base=tx/\off=8) ->Yao s base off(Yq row) ->YaS s hp row ->Yav owns row ->Yav(YV row)selected) ->mapped s ->Ya s(strlit "t")(Yq selected) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yam t bs pl rows n bo arr tx log builder msg fence first/\Yb2 t bs tx.
Proof.
intros owns R Member Field Selected Heap Al Limit Key Indexes Apart Map Tab K V Run.
destruct(YeWV s t bs pl rows n bo arr tx log builder msg fence first owner spec selected hp key value ret R Member Field Selected Heap Al Limit Key Map Tab K V Run)as(stop&target&Next&Span&Addr&Width&Done&Tables&Keep).
split;[exact Tables|].
pose proof R as(h&past&fresh&warm&Ptr&_&_&BsTx&TxFence&Fence&Msg&First&_).
unfold Yn in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as<-.
pose proof(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
refine(Yda3 s t bs pl rows n bo arr tx log builder msg fence first hp stop R Indexes Heap Next(proj1 Span)Domain Byte _ _ _).
- unfold Yl;apply(Keep tx 72);[unfold owns;left;right;auto|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- unfold Yl;apply(Keep bs 80);[unfold owns;left;left;left;auto|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros base off row Which Slot Ready Own b len cell Seg Cell.
destruct(proj1 Ready)as(B&W&Wide&Contents).
destruct(YcI s hp _ _ _ _ Contents B Wide b len Seg)as(Low&Len&Top).
exact(Yla s t hp selected key value ret(proj1 Selected)Heap Limit Map Tab K V Run b len cell Low Len Top((proj1(YfK _ _))(Apart base off row Which Slot Ready Own)b len Seg)Cell).
Qed.
Theorem Yfsh {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first owner spec selected hp key value ret:let owns:=YS bs pl rows n bo arr tx log builder fence first in Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In spec(owner_rows owner) ->Yl s(owner_record owner bs tx msg)(record_offset spec)=Word(Yq selected) ->YaS s hp selected ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YLp(Yq selected)(array_order(table_arrays_at selected)) (Yc5(table_arrays_at selected))key hp(Yau selected) ->Yb2 s bs tx -> (forall base off row,(base=bs/\off=72 \/base=tx/\off=8) ->Yao s base off(Yq row) ->YaS s hp row ->Yav owns row ->Yav(YV row)selected) ->mapped s ->Ya s(strlit "t")(Yq selected) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yam t bs pl rows n bo arr tx log builder msg fence first/\Yb2 t bs tx.
Proof.
intros owns R Member Field Selected Heap Al Limit Key Indexes Apart Map Tab K V Run.
exact(Yfsg s t bs pl rows n bo arr tx log builder msg fence first owner spec selected hp key value ret R Member Field Selected Heap Al Limit(or_introl Key)Indexes Apart Map Tab K V Run).
Qed.
End QbMI.
