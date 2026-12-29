From Candidate Require Import ProofBatch0087 ProofBatch0003 ProofBatch0000 ProofBatch0001 ProofBatch0021 ProofBatch0006 ProofBatch0026 ProofBatch0002 ProofBatch0038 ProofBatch0013 ProofBatch0036 ProofBatch0007 ProofBatch0041 ProofBatch0011 ProofBatch0010 ProofBatch0012 ProofBatch0035 ProofBatch0009 ProofBatch0029 ProofBatch0028 ProofBatch0018 ProofBatch0022 ProofBatch0014 ProofBatch0052 ProofBatch0024 ProofBatch0025 ProofBatch0117 ProofBatch0051 ProofBatch0054 ProofBatch0004 ProofBatch0005 ProofBatch0050 ProofBatch0043 ProofBatch0034 ProofBatch0078 ProofBatch0069 ProofBatch0047 ProofBatch0039 ProofBatch0075 ProofBatch0076 ProofBatch0074 ProofBatch0053 ProofBatch0032 ProofBatch0049 ProofBatch0037 ProofBatch0095 ProofBatch0020 ProofBatch0061 ProofBatch0077 ProofBatch0064 ProofBatch0063 ProofBatch0084 ProofBatch0045 ProofBatch0055 ProofBatch0073 ProofBatch0070 ProofBatch0056 ProofBatch0068 ProofBatch0040 ProofBatch0044 ProofBatch0046 ProofBatch0059 ProofBatch0067 ProofBatch0060 ProofBatch0023 ProofBatch0065 ProofBatch0072 ProofBatch0008 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0057 ProofBatch0042 ProofBatch0091 ProofBatch0081 ProofBatch0106 ProofBatch0066 ProofBatch0058 ProofBatch0090 ProofBatch0082 ProofBatch0089 ProofBatch0080 ProofBatch0062 ProofBatch0083 ProofBatch0017 ProofBatch0019 ProofBatch0092 ProofBatch0088 ProofBatch0071 ProofBatch0079 ProofBatch0086 ProofBatch0085 ProofBatch0116 ProofBatch0101 ProofBatch0093.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast GasLimit HostMemory.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From InitE.InitE Require Parameters SourceSemantics SubmissionModel NatE Challenge Observations SourceAllocation.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.list.src Require list rich_list.
From Stdlib Require List Relations ZArith.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.

Module QcEx.
Import Qav.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT Qak Qhm QcX QY QpJ QaG QaP QqZ QvE QyH Qaa QN QlR Qay QJ QU.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Q3o QZ QvH Qa6 QaK Qaw Qxq Q38 QaD Qa0 QbL Qe5 Qbf QaN QdY Qds Qam QcS.
Import panProps.
Import Ast.
Import Qa0a Q8K Qwl QQ QdU QcK QaZ QbIc QbId QV1 Qa7h Qbr Qch QbIm Qc5 QaB Qa7 Qbi QbIn QbIq QaXP QmJ Qab Qe6 QdN Qbv QaO Qa3K.
Import alignment.
Local Opaque evaluate Yi guestAst YflY.
Import QcEw Qdd.
Local Example returns_tx:YbQB(strlit "tx")YflY=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yhmb {F}(s t:state 64 F):
evaluate(Y6U,s)=(None,t) ->exists tag,Ya s(strlit "t")tag.
Proof.
unfold Y6U;rewrite evaluate_eqn;cbn[evaluate_body].
change(recipient_guard)with(Cmp NotLower(loc "t")(panLang.Const(n2w 3))).
cbn[eval loc];destruct(FLOOKUP(locals s)(strlit "t"))as[[[w]| |]|]eqn:E;try discriminate.
intros _;exists w;exact E.
Qed.
Theorem Yhmc {F}(b fin:state 64 F)ret tx arr j count lo hi(tab hp fp sp:word 64):
mapped b ->evaluate(Seq Y6U(Seq YflX YflY),b)=(Some(panSem.Return ret),fin) ->
Ya b(strlit "tx")tx ->Ya b(strlit "arr")arr ->Ya b(strlit "k")(n2w j) ->
YuF b arr count lo hi ->j<count ->hi+7<=w2n tab ->aligned 3 tx ->
YaL b hp fp sp ->YbI hp fp sp ->w2n tx+400<=w2n hp ->
(exists tag,Ya b(strlit "t")tag) /\Yj fin tx 0=Yj b tx 0/\
(Ya b(strlit "t")(n2w 4) ->exists key,ret=ValWord tx/\Yj fin tx 152=panSem.Word key/\lo<=w2n key/\w2n key+27<=w2n tab).
Proof.
intros Mb Exec Tx A K Rows J End Al P O Fit.
destruct(YaD Y6U _ b fin ret eq_refl Exec)as(c&Read&Rest).
destruct(YaD YflX _ c fin ret eq_refl Rest)as(after&Put&Tail).
assert(Choice:@Yfln 8 F Y6U).
{ unfold Y6U;apply ProofBatch0087.QbIq.prefix_if;unfold YflW,YMX;
apply ProofBatch0087.QbIq.prefix_framed_call;try lia;[apply YbBQ|apply YcrX]. }
destruct(Choice b c tx hp fp sp Mb P O Tx Al Fit Read)as(Pc&Prev).
assert(T:Ya c(strlit "tx")tx)by(unfold Ya;rewrite(QaP.Ybk(strlit "tx")Y6U eq_refl _ _ _ Read Logic.I);exact Tx).
assert(Ta:Ya after(strlit "tx")tx)by(unfold Ya;rewrite(proj1(Ybj _ _ _ _ Put));exact T).
assert(Pa:YaL after hp fp sp)by(unfold YaL;rewrite(proj2(Ybj _ _ _ _ Put));exact Pc).
pose proof(Yflp after fin tx hp fp sp ret(YQ _ _ _ _ Put(YQ _ _ _ _ Read Mb))
Ta Al Pa O Fit Tail)as Keep.
assert(F152:w2n(tx+n2w 152)%w=w2n tx+152)by(apply Yq;pose proof(w2n_lt hp);lia).
assert(F0:w2n(tx+n2w 0)%w=w2n tx)by(rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
split;[exact(Yhmb _ _ Read)|split].
- unfold Yj;rewrite Keep by lia.
rewrite(YrW c after _ _(tx+n2w 152)%w(w2n tx+8)(YQ _ _ _ _ Read Mb)(Ybd c _ tx(n2w 152)T)ltac:(lia)Put)by lia.
apply Prev;lia.
- intros Tag;destruct(Yhma b c tx arr j count lo hi tab Mb Tx A K Tag Rows J End Read)as(_&key&W&Bounds).
destruct(YbH c after _(loc "w")_ key(Ybd c _ tx(n2w 152)T)W Put)as(_&Cell&_).
exists key;split;[eapply(YbQC _ _ returns_tx);[exact Ta|exact Tail]|split;[|exact Bounds]].
unfold Yj;rewrite Keep by lia;exact Cell.
Qed.
End QcEx.

Module QcEy.
Import Qad QbIt QaWG QbIp QbIs Qbf Qdi.
Import alignment.
Import QuJ Qbx QaY.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP QbIn QbIr QbId Qwl.
Local Example read_path:prefix_target Y1L[strlit "tx";strlit "lst"]YL1=
Some(Seq Y6U(Seq YflX YflY)).
Proof. reflexivity. Qed.
Local Example read_checks:arena_check decoder_arenas(before_mark Y1L YL1)=true/\
call_global_check heap_key(enabled YbCx)(before_mark Y1L YL1)=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Definition after_arr:=match YL1 with Dec _ _ _ q=>q|_=>Skip end.
Local Definition at_recipient:=Seq Y6U(Seq YflX YflY).
Local Example arr_path:unique_route(spine_route Y1L after_arr)Y1L after_arr at_recipient.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma slice_binding_array {F}(s t:state 64 F)arr count:
code s=Yi ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord count]) ->
caller_path Y1L at_recipient t YL1 s ->Ya t(strlit "arr")arr.
Proof.
intros C L P;pose proof(Y4E _ _ _ _ _ P)as Path.
change(follows_route(declaration_tail::spine_route Y1L after_arr)YL1 s at_recipient t)in Path.
destruct Path as(q&u& [= <-] &Edge&Tail).
assert(A:Ya u(strlit "arr")arr).
{ inversion Edge;subst;match goal with H:eval s _=Some _|-_=>cbn[eval]in H;rewrite L in H;injection H as<- end;apply YaS. }
unfold Ya;rewrite(Yl6 _ _ _ _(strlit "arr")u t arr_path eq_refl(Yfb _ _ _ _ C Edge)Tail);exact A.
Qed.
Lemma slice_binding_count {F}(s t:state 64 F)arr count fields:
FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord count]) ->
Ya s(strlit "nfields")fields ->caller_path Y1L at_recipient t YL1 s ->count=fields.
Proof.
intros L N P;pose proof(Y4E _ _ _ _ _ P)as Path.
destruct Path as(q&u& [= <-] &Edge&q' &v& [= <-] &Check&Tail).
assert(Names:forall name,name<>strlit "arr" ->FLOOKUP(locals u)name=FLOOKUP(locals s)name).
{ inversion Edge;subst;intros name Ne;cbn[set_var set_locals locals]. rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
inversion Check;subst;match goal with H:evaluate(If _ _ _,_)=(None,_)|-_=>rename H into Test end.
rewrite evaluate_eqn in Test;cbn[evaluate_body eval]in Test.
rewrite(Names(strlit "lst")ltac:(discriminate)),(Names(strlit "nfields")ltac:(discriminate)),L,N in Test.
destruct(classical_dec(count=fields))as[Eq|Ne];[exact Eq|].
change((if negb(bool_decide((if negb(bool_decide(count=fields))then n2w 1 else n2w 0)= (n2w 0:word 64)))then evaluate(Raise(strlit "TxErr")(Const(n2w 4)),u)else evaluate(Skip,u))=(None,v))in Test.
destruct(bool_decide(count=fields))eqn:C in Test;[apply bool_decide_spec in C;contradiction|].
change(evaluate(Raise(strlit "TxErr")(Const(n2w 4)),u)=(None,v))in Test;rewrite evaluate_eqn in Test;cbn[evaluate_body eval]in Test;repeat match type of Test with context[match ?x with _=>_ end]=>destruct x in Test end;discriminate.
Qed.
Local Lemma materialized_args {F}(en:state 64 F)name body pc params sh(p rem:word 64):
FLOOKUP Yi name=Some([(strlit "p",One);(strlit "len",One)],(body,Comb[One;One])) ->
lookup_code Yi name[ValWord p;ValWord rem]=Some(pc,(params,sh)) ->
Ya(set_locals params en)(strlit "p")p/\Ya(set_locals params en)(strlit "len")rem.
Proof. intros Fn;unfold lookup_code;rewrite Fn;destruct(_&&_)%bool;[intros[= <- <- <-];split;reflexivity|discriminate]. Qed.
Local Lemma materialized_slices {F}(en mid:state 64 F)args params sh h f sp p rem out:
mapped en ->YaL en h f sp ->YbI h f sp ->w2n p+w2n rem<=w2n h ->
args=[ValWord p;ValWord rem] ->
lookup_code Yi YbAz args=Some(Yh guestFn_rlp_list_to_slices,(params,sh)) ->
evaluate(Yh guestFn_rlp_list_to_slices,set_locals params(dec_clock en))=(Some(panSem.Return out),mid) ->
exists count,out=panSem.RStruct[ValWord h;ValWord count] /\YuF mid h(w2n count)(w2n p)(w2n p+w2n rem).
Proof.
intros M P O Bound ->Look Run.
assert(Fn:FLOOKUP Yi YbAz=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
destruct(materialized_args(dec_clock en)_ _ _ _ _ p rem Fn Look)as(Par&Length).
exact(Ycng(set_locals params(dec_clock en))mid h f sp p rem out M P O Par Length Bound Run).
Qed.
Local Example tx_outer_slots:prefix_target(Yfe "tx")[strlit "p";strlit "len"]YAp=Some YbCz.
Proof. reflexivity. Qed.
Local Example tx_before_heap:call_global_check heap_key(enabled YbCx)(before_mark(Yfe "tx")YAp)=true.
Proof. vm_compute;reflexivity. Qed.
Import QcEu QcEv QcEx.
Theorem Yhmd {F}(s t:state 64 F)ret:
mapped s ->Y8 s ->evaluate(YAp,s)=(Some(panSem.Return ret),t) ->
exists b pre tx arr count j,reached YAp s YbD0 b/\reached YAp s Y6U pre/\Ya pre(strlit "tx")tx/\
FLOOKUP(locals pre)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord count]) /\
Ya pre(strlit "arr")arr/\Ya pre(strlit "k")(n2w j) /\3<=j<=5/\j<w2n count/\(forall p len base,Ya s(strlit "p")p ->Ya s(strlit "len")len ->Yo s base ->0<w2n len ->w2n p+w2n len<dimword 64 ->base=tx/\w2n tx+400<=w2n arr/\YfmA b(w2n p)(w2n p+w2n len)) /\(forall p rem,eval b(RField 1(Var Local(strlit "top")))=Some(ValWord p) ->eval b(RField 2(Var Local(strlit "top")))=Some(ValWord rem) ->w2n p+w2n rem<=w2n arr ->YuF pre arr(w2n count)(w2n p)(w2n p+w2n rem)) /\forall lo hi(tab:word 64),
YuF pre arr(w2n count)lo hi ->hi+7<=w2n tab ->
exists key,ret=ValWord tx/\Yj t tx 152=panSem.Word key/\(key=n2w 0 \/lo<=w2n key/\w2n key+27<=w2n tab) /\
(Yj t tx 0=Word(n2w 4) ->lo<=w2n key/\w2n key+27<=w2n tab).
Proof.
intros M Arenas E;destruct decoder_prefix_checks as(First&Second&_&Heap2&_);destruct read_checks as(Third&Heap3).
destruct(YgF _ _ _ _ tx_alloc_path _ _ _ _ _(reached_root _ s)E)as(a&z&Path1&R1&_&Bind1).
destruct(Yrs _ _ _ _ _ Path1 _ _ Bind1)as(end1&End1&Mem1);rewrite E in End1;injection End1 as<-.
destruct(YbCb _ _ _ _ _ _(@YbCw F)Path1 First M Arenas)as(tx&fp&sp&P&O).
assert(Ma:mapped a)by(split;[rewrite(Yll _ _ _ _ R1);apply M|rewrite(YbD _ _ _ _ R1);apply M]).
destruct(Yyr _ _ _ _ _ _ _ _ _ _ R1 Bind1)as(vs&pc&ls&rt&v&allocated&z1&Args&L&_&Alloc&R2&Tail).
cbn[OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 Ma)in L.
destruct(YAw _ _ _ _(dec_clock a)allocated tx fp sp v(proj1 Ma)P O L Alloc)as(-> &Room&P1&O1&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st)in*end.
assert(M1:mapped first)by exact(YQ _(set_locals ls(dec_clock a))_ _ Alloc Ma).
assert(T1:Ya first(strlit "tx")tx)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YgF _ _ _ _ slices_decoder_path _ _ _ _ _ R2 Tail)as(b&z2&Path2&Rb&Slots&Bind2).
assert(Mb:mapped b)by(split;[rewrite(Yll _ _ _ _ Rb);apply M|rewrite(YbD _ _ _ _ Rb);apply M]).
destruct(YbCb _ _ _ _ _ _(@YbCw F)Path2 Second M1(ex_intro _ _(ex_intro _ _(ex_intro _ _(conj P1 O1)))))as(h&f&sp' &Pb&Ob).
pose proof(YbD1 _ _ _ _ _ Path2(proj1 M1)Heap2)as H1.
assert(Hh:h=Yab tx(n2w 400)).
{ pose proof(proj1 Pb)as H;change(FLOOKUP(globals b)heap_key=Some(ValWord h))in H;rewrite H1 in H;change(FLOOKUP(globals allocated)(strlit "heap_ptr")=Some(ValWord h))in H;rewrite(proj1 P1)in H;injection H;auto. }
assert(Tb:Ya b(strlit "tx")tx)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact T1).
destruct(Yyr _ _ _ _ _ _ _ _ _ _ Rb Bind2)as(args&fn&params&sh&out&mid&z3&SliceArgs&Look&_&Slices&R3&Body).
assert(Fn:FLOOKUP Yi YbAz=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
destruct(YbBF(set_locals params(dec_clock b))mid h f sp' out Mb Pb Ob Slices)as(n& -> &_&SliceRoom&P2&O2& (_&_&BelowSlice) &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(second:=st)in*end.
assert(M2:mapped second)by exact(YQ _(set_locals params(dec_clock b))_ _ Slices Mb).
destruct(YgF _ _ _ _ read_path _ _ _ _ _ R3 Body)as(pre&last&Path3&R&Slots3&End).
destruct(YbCb _ _ _ _ _ _(@YbCw F)Path3 Third M2(ex_intro _ _(ex_intro _ _(ex_intro _ _(conj P2 O2)))))as(hp&ff&ss&P3&O3).
pose proof(YbD1 _ _ _ _ _ Path3(proj1 M2)Heap3)as H2.
assert(Hp:hp=Yab h(n2w(w2n n*16)))by(pose proof(proj1 P3)as H;change(FLOOKUP(globals pre)heap_key=Some(ValWord hp))in H;rewrite H2 in H;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord hp))in H;rewrite(proj1 P2)in H;injection H;auto).
assert(Tp:Ya pre(strlit "tx")tx)by(unfold Ya;rewrite(Slots3 _(or_introl eq_refl));unfold second;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb).
assert(Mp:mapped pre)by(split;[rewrite(Yll _ _ _ _ R);apply M|rewrite(YbD _ _ _ _ R);apply M]).
assert(Before:w2n tx+400<=w2n hp)by(change(w2n(n2w 400:word 64))with 400 in Room;subst h hp;lia).
destruct(Yrs _ _ _ _ _ Path2 _ _ Bind2)as(e2&E2&MG2);rewrite Tail in E2;injection E2 as<-.
destruct(Yrs _ _ _ _ _ Path3 _ _ End)as(e3&E3&MG3);rewrite Body in E3;injection E3 as<-.
 
destruct(Ya8 _ _ _ _ _ _ _ _ Bind1)as(vs' &pc' &ls' &rt' &v' &mid' &z' &A' &L' &Call' &Tail' & ->).
cbn[OPT_MMAP eval]in A';injection A' as<-;rewrite(proj1 Ma),L in L';injection L' as<- <- <-;rewrite Alloc in Call';injection Call' as<- <-;fold first in Tail';rewrite Tail in Tail';injection Tail' as<-.
destruct(Ya8 _ _ _ _ _ _ _ _ Bind2)as(args' &fn' &params' &sh' &out' &mid' &z' &A' &L' &Call' &End' & ->).
lazymatch type of Look with lookup_code _ _ ?args=_=>assert(Eq:args'=args)by congruence end;subst args'.
assert(FnEq:fn'=Yh guestFn_rlp_list_to_slices)by congruence;assert(ParamEq:params'=params)by congruence;subst fn' params';rewrite Slices in Call';injection Call' as<- <-;fold second in End';rewrite Body in End';injection End' as<-.
destruct Yfm8 as(_b&Fields& ->).
destruct(Fields F first b Logic.I Path2)as(nf&Name&NF).
assert(NF2:Ya second(strlit "nfields")nf)by(unfold second,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Name).
assert(Lst:FLOOKUP(locals second)(strlit "lst")=Some(panSem.RStruct[ValWord h;ValWord n]))by(unfold second;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(slice_binding_count second pre h n nf Lst NF2 Path3)as CountEq.
destruct Yfm7 as(_b&Index& ->).
destruct(Index F second pre Logic.I Path3)as(i&Ki&IB).
assert(J:w2n i<w2n n)by(rewrite CountEq;change(9<=w2n nf<=14)in NF;change(3<=w2n i<=5)in IB;lia).
exists b,pre,tx,h,n,(w2n i);split;[exact Rb|];split;[eapply reached_child;[exact R|apply seq_left_run]|split;[exact Tp|split]].
- rewrite(Slots3 _(or_intror(or_introl eq_refl)));unfold second;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- assert(A:Ya pre(strlit "arr")h).
{ apply(slice_binding_array second pre h n(proj1 M2));[unfold second;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Path3]. }
split;[exact A|split;[rewrite n2w_w2n;exact Ki|split;[exact IB|split;[exact J|split;[|split]]]]].
+intros src bytes base PS LS Base Pos Bound.
pose proof(YfmF _ _ _ _ _ _ Path1 tx_outer_slots)as Inputs.
assert(PF:Ya first(strlit "p")src)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Inputs(strlit "p")(or_introl eq_refl));exact PS).
assert(LF:Ya first(strlit "len")bytes)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Inputs(strlit "len")(or_intror(or_introl eq_refl)));exact LS).
pose proof(YbD1 _ _ _ _ _ Path1(proj1 M)tx_before_heap)as Heap.
pose proof(proj1 P)as Cur;change(FLOOKUP(globals a)heap_key=Some(ValWord tx))in Cur;rewrite Heap in Cur;unfold heap_key in Cur;rewrite Base in Cur;injection Cur as Eq.
split;[congruence|split;[rewrite Hh;exact Room|exact(YfmJ F first b src bytes M1 PF LF Pos Bound Path2)]].
+intros p rem V1 V2 Range;cbn[extra.OPT_MMAP]in SliceArgs;rewrite V1,V2 in SliceArgs;injection SliceArgs as Arg.
pose proof Look as Known;rewrite(proj1 Mb)in Known.
destruct(materialized_slices b mid args params sh h f sp' p rem _ Mb Pb Ob Range ltac:(congruence)Known Slices)as(num&Num&Rows);injection Num as<-.
apply(Yflm second pre tx h(w2n n) (Yab h(n2w(w2n n*16)))f sp' _ _ M2 P2 O2);[unfold second,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb|rewrite Hh;exact Room|exact SliceRoom|exact Rows|exact Path3].
+intros lo hi tab Rows Limit.
assert(Al:aligned 3 tx)by exact(proj1(proj2(proj2(proj2(proj2(proj2 O)))))).
destruct(Yflr pre last ret tx h(w2n i) (w2n n)lo hi tab hp ff ss Mp End Tp A ltac:(rewrite n2w_w2n;exact Ki)Rows J Limit Al P3 O3 Before)as(key&Ret&W&Bounds).
pose proof(f_equal fst(eq_trans Mem1(eq_trans MG2 MG3)):memory t=memory last)as EndMem.
exists key;split;[exact Ret|split;[unfold Yj;now rewrite EndMem|split;[exact Bounds|]]].
intros Is4.
destruct(Yhmc pre last ret tx h(w2n i) (w2n n)lo hi tab hp ff ss Mp End Tp A ltac:(rewrite n2w_w2n;exact Ki)Rows J Limit Al P3 O3 Before)
as((tag&NameTag) &Field&Fixed).
assert(Tsecond:Ya second(strlit "tx")tx)by(unfold second,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb).
destruct(YhmZ second pre tx _ _ _ M2 Tsecond Al P2 O2 ltac:(now rewrite<-Hp)Path3)as(Header&Local).
assert(TagB:Ya b(strlit "t")tag).
{ unfold Ya in NameTag|-*;rewrite Local in NameTag;unfold second in NameTag;cbn[set_var set_locals locals]in NameTag;now rewrite FLOOKUP_UPDATE in NameTag. }
pose proof(YhmX first b tx tag(proj1 M1)Path2 Tb TagB)as Published.
assert(Eq:tag=n2w 4).
{ unfold Yj in Is4;rewrite EndMem in Is4.
change(Yj last tx 0=Word(n2w 4))in Is4;rewrite Field,Header in Is4.
change(memory mid(tx+n2w 0)%w=Word(n2w 4))in Is4.
rewrite BelowSlice in Is4 by(rewrite Yq by(pose proof(w2n_lt hp);lia);rewrite Hh;change(w2n(n2w 400:word 64))with 400 in Room;lia).
change(Yj b tx 0=Word(n2w 4))in Is4;rewrite Published in Is4;now injection Is4. }
subst tag;destruct(Fixed NameTag)as(key' &_&W' &Lower&Upper);rewrite W in W';injection W' as<-;auto.
Qed.






Theorem Yhme {F}(s t:state 64 F)ret src bytes base:
mapped s ->Y8 s ->Ya s(strlit "p")src ->Ya s(strlit "len")bytes ->
Yo s base ->0<w2n bytes ->w2n src+w2n bytes<=w2n base ->
evaluate(YAp,s)=(Some(panSem.Return ret),t) ->
exists key,ret=ValWord base/\Yj t base 152=panSem.Word key/\
(key=n2w 0 \/w2n src<=w2n key/\w2n key+27<=w2n src+w2n bytes+7) /\
(Yj t base 0=Word(n2w 4) ->w2n src<=w2n key).
Proof.
intros M A P L H Pos Fit Run;destruct(Yhmd s t ret M A Run)as(b&pre&tx&arr&n&j&_&_&_&_&_&_&_&_&Origin&Cells&Read).
destruct(Origin src bytes base P L H Pos ltac:(pose proof(w2n_lt base);lia))as(-> &Room&flag&data&sz&tail&Top&Lower&End).
assert(V1:eval b(RField 1(Var Local(strlit "top")))=Some(ValWord data))by(cbn[eval];rewrite Top;reflexivity).
assert(V2:eval b(RField 2(Var Local(strlit "top")))=Some(ValWord sz))by(cbn[eval];rewrite Top;reflexivity).
set(limit:=w2n src+w2n bytes+7).
assert(Small:limit<dimword 64)by(unfold limit;pose proof(w2n_lt arr);lia).
assert(Cast:w2n(n2w limit:word 64)=limit)by(rewrite w2n_n2w,N.mod_small;auto).
destruct(Read _ _(n2w limit)(Cells data sz V1 V2 ltac:(lia))ltac:(rewrite End,Cast;reflexivity||lia))as(key&Ret&W&Bounds&Typed).
exists key;split;[exact Ret|split;[exact W|split;[|intro Tag;destruct(Typed Tag);lia]]];destruct Bounds as[Z|(D&E)];[left;exact Z|right;rewrite Cast in E;split;[lia|exact E]].
Qed.
End QcEy.

Module QcEz.
Import Qad QbIt QaWG QbIp QbIs Qbf Qdi.
Import alignment.
Import QuJ Qbx QaY.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP QbIn QbIr QbId Qwl QcEy.
Local Lemma Yhmf {F}(en:state 64 F)name body pc params sh(p len:word 64):
FLOOKUP Yi name=Some([(strlit "p",One);(strlit "len",One)],(body,One)) ->
lookup_code Yi name[ValWord p;ValWord len]=Some(pc,(params,sh)) ->
Ya(set_locals params en)(strlit "p")p/\Ya(set_locals params en)(strlit "len")len.
Proof. intros Fn;unfold lookup_code;rewrite Fn;destruct(_&&_)%bool;[intros[= <- <- <-];split;reflexivity|discriminate]. Qed.
Lemma Yhmg {F}(s t:state 64 F)len rv:
Ya s(strlit "len")len ->evaluate(YAp,s)=(Some(panSem.Return rv),t) ->0<w2n len.
Proof.
intros Len Run;destruct(N.eq_dec(w2n len)0)as[Zero|Pos];[|lia].
assert(Eq:len=n2w 0)by(rewrite<-(n2w_w2n len),Zero;reflexivity);subst len.
lazymatch eval hnf in YAp with Seq ?p ?q=>destruct(Ydq p q s t rv(Qhu.YL3(fun _=>false)(fun _=>False)ltac:(intros;discriminate)p eq_refl)Run)as(u&Guard&_)end.
rewrite evaluate_eqn in Guard;cbn[evaluate_body eval]in Guard;rewrite Len in Guard.
change(evaluate(Raise(strlit "TxErr")(Const(n2w 1)),s)=(None,u))in Guard;rewrite evaluate_eqn in Guard;cbn[evaluate_body eval]in Guard;
repeat match type of Guard with context[match ?x with _=>_ end]=>destruct x in Guard end;discriminate.
Qed.
Theorem Yhmh {F}(s t:state 64 F)rv p len base:
mapped s ->Y8 s ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->
Yo s base ->w2n p+w2n len<=w2n base ->evaluate(Ynk,s)=(Some(panSem.Return rv),t) ->
exists key,rv=ValWord base/\Yj t base 152=panSem.Word key/\
(key=n2w 0 \/w2n p<=w2n key/\w2n key+27<=w2n p+w2n len+7) /\
(Yj t base 0=Word(n2w 4) ->w2n p<=w2n key).
Proof.
intros M Aren P Len H Fit Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(tx0&u&_&R& ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(rc&z&_&T& ->).
lazymatch type of T with evaluate(_,?st)=_=>set(caller:=st)in*end.
rewrite evaluate_eqn in T;cbn[evaluate_body]in T;rewrite fix_clock_evaluate in T.
rewrite(evaluate_eqn(panLang.Call _ _ _))in T;cbn[evaluate_body]in T.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate T].
assert(C:code caller=Yi)by apply M.
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate T].
destruct(clock caller=?0);[discriminate T|];rewrite fix_clock_evaluate in T.
assert(Fn:FLOOKUP Yi(strlit "decode_transaction_rlp")=Some([(strlit "p",One);(strlit "len",One)],(YAp,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(evaluate(YAp,set_locals ls(dec_clock caller)))as[[res|]child]eqn:Call;[destruct res|];try discriminate T.
- destruct(negb _)in T;[discriminate T|];destruct(is_valid_value _ _ _ _)in T;[|discriminate T].
rewrite evaluate_eqn in T;cbn[evaluate_body eval set_kvar set_var set_locals locals]in T;rewrite FLOOKUP_UPDATE in T;destruct(decide(strlit "tx"=strlit "tx"));[|congruence].
destruct(_<=? _)in T;[injection T as<- <-|discriminate T].
assert(Vs:vs=[ValWord p;ValWord len]).
{ cbn[extra.OPT_MMAP eval caller set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE,P,Len in Args;injection Args;auto. }
subst vs;rewrite C in L.
destruct(Yhmf(dec_clock caller)_ _ _ _ _ p len Fn L)as(Pin&Lin).
destruct(Aren)as(hp&fp&sp&Ptr&Ord).
assert(Ain:Y8(set_locals ls(dec_clock caller)))by(exists hp,fp,sp;exact(conj Ptr Ord)).
exact(Yhme(set_locals ls(dec_clock caller))child _ p len base M Ain Pin Lin H(Yhmg _ _ _ _ Lin Call)Fit Call).
- destruct(bool_decide _)in T;[destruct(FLOOKUP _ _)in T|];try discriminate T;destruct(_&&_)%bool in T;[|discriminate T].
rewrite(evaluate_eqn(Raise _ _))in T;cbn[evaluate_body]in T;destruct(FLOOKUP _ _)in T;[|discriminate T];destruct(eval _ _)in T;[|discriminate T];destruct(_&&_)%bool in T;discriminate T.
Qed.
Theorem Yhmi {F}(s t:state 64 F)rv p len base:
mapped s ->Y8 s ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->
Yo s base ->w2n p+w2n len<=w2n base ->evaluate(Ynk,s)=(Some(panSem.Return rv),t) ->
exists key,rv=ValWord base/\Yj t base 152=panSem.Word key/\
(key=n2w 0 \/w2n p<=w2n key/\w2n key+27<=w2n p+w2n len+7).
Proof.
intros M Aren P Len H Fit Run;destruct(Yhmh s t rv p len base M Aren P Len H Fit Run)as(key&V&W&B&_);exists key;auto.
Qed.
End QcEz.

Module QcF0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qb0 QmP QaY Qbx.
Import extra.
Import QaV3 QaTg QfS Qhm Qc5.
Import asm.
Import lemmas.
Definition Yhmj:exp 64:=Op Add[loc "ptxs";scaled_index].
Definition Yhmk:exp 64:=Op Add[loc "ptxs";scaled_index;panLang.Const(n2w 8)].
Lemma Yhml {F}(s:state 64 F)arr n j pl vs:
Ya s(strlit "ptxs")arr ->Ya s(strlit "i")(n2w j) ->j<n ->
YcjP s arr n pl ->extra.OPT_MMAP(eval s)decode_args=Some vs ->
exists p len,vs=[ValWord p;ValWord len] /\w2n p+w2n len+8<=w2n pl.
Proof.
intros Arr I J Rows Args;destruct(Rows j J)as(p&len&P&L&_&Range).
assert(Pa:eval s Yhmj=Some(ValWord(arr+n2w(16*j))%w)).
{ change(eval s(indexed_address(strlit "ptxs")(strlit "i")16)=Some(ValWord(arr+n2w(16*j))%w));rewrite(Yus s _ _ arr(n2w j)16 Arr I);unfold Ygp;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
assert(La:eval s Yhmk=Some(ValWord(Yqj arr j))).
{ cbn[Yhmk scaled_index loc eval extra.OPT_MMAP];rewrite Arr,I;
change(Some(ValWord(arr+(n2w j*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord(Yqj arr j))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;unfold Yqj;rewrite N.mul_comm;reflexivity. }
change(extra.OPT_MMAP(eval s)[panLang.Load One Yhmj;panLang.Load One Yhmk]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One Yhmj))as[a|]eqn:A;[|discriminate];destruct(eval s(panLang.Load One Yhmk))as[b|]eqn:B;[|discriminate].
pose proof(Ycg9 s _ _ _ _ Pa P A)as ->;pose proof(Ycg9 s _ _ _ _ La L B)as ->;injection Args as<-;exists p,len;auto.
Qed.
End QcF0.

Module QcF1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qb0 QmP QaY Qbx QLK.
Theorem Yhmm {F}(start u:state 64 F):mapped start ->reached QG.entry_call start YJH u ->
exists iter ls rv last,reached QG.entry_call start Ydv iter/\reached Ydv iter YJH u/\
QJ.entry_call iter(strlit "decode_transaction")decode_args Ynk ls One/\
evaluate(Ynk,set_locals ls(dec_clock iter))=(Some(panSem.Return rv),last) /\
FLOOKUP(locals u)(strlit "tx")=Some rv/\ globals u=globals last/\memory u=memory last/\memaddrs u=memaddrs last/\
FLOOKUP(locals u)(strlit "i")=FLOOKUP(locals iter)(strlit "i").
Proof.
intros M Site;destruct(YeF _ _ _ _ start u iteration_dispatch_route(proj1 M)Site)
as(iter&At&p&cont& [= <-] &Bind&q&mid& [= <-] &Sk&q2&z& [= <-] &Left&_& <-).
assert(Run:evaluate(panLang.Skip,cont)=(None,mid))by(inversion Sk;subst;assumption).
rewrite evaluate_eqn in Run;injection Run as<-.
assert(Eq:z=cont)by(inversion Left;subst;reflexivity).
subst z;pose proof(path_mapped _ _ _ _ M At)as Mi.
destruct(Yl4[seq_second;seq_first]YcqT _ _ _ _ _ YJH iter cont iteration_dispatch_route(proj1 Mi)Bind)
as(pc&ls&rt&rv&last&Enter&Eval& ->).
destruct Enter as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Ynk,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Mi),Fn in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
exists iter,ls,rv,last;split;[exact At|split;[|split;[exists vs;auto|split;[exact Eval|]]]].
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Bind]|exact Sk]|exact Left]. }
repeat split;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QcF1.

Module QcF2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qb0 QmP QaY Qbx.
Import extra.
Import Qan QF7 QcEz QLK QcF0 QaV3 QPB QcF1.
Theorem Yhmn {F}(start u:state 64 F):
mapped start ->reached QG.entry_call start YJH u ->
(forall iter,reached QG.entry_call start Ydv iter ->reached Ydv iter YJH u ->YyJ iter) ->
exists iter p len base key,reached Ydv iter YJH u/\reached QG.entry_call start Ydv iter/\
extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] /\Yo iter base/\
Ya u(strlit "tx")base/\Yj u base 152=panSem.Word key/\
(key=n2w 0 \/w2n p<=w2n key/\w2n key+27<=w2n base/\w2n key+20<=w2n p+w2n len) /\
(Yj u base 0=Word(n2w 4) ->w2n p<=w2n key) /\w2n YG<=w2n base/\exists next fp sp,YaL u next fp sp/\YbI next fp sp/\w2n base+400<=w2n next.
Proof.
intros M R Bounds;destruct(QcF1.Yhmm start u M R)as(iter&ls&rv&last&At&Path&Enter&Run&Tx&G&Mem&Dom&I).
destruct(Bounds iter At Path)as(arr&n&j&pl&base&Arr&Ord&J&Rows&Aren&Hp&Fit).
pose proof(path_mapped _ _ _ _ M At)as Mi.
destruct Enter as(vs&Args&L&Tick);destruct(Yhml iter arr n j pl vs Arr Ord J Rows Args)as(p&len& -> &End).
assert(Fn:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Ynk,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mi)in L.
destruct(QcEz.Yhmf(dec_clock iter)_ _ _ _ _ p len Fn L)as(P&Len).
assert(Ain:Y8(set_locals ls(dec_clock iter)))by(destruct Aren as(h&f&sp&Gs&Regions);exists h,f,sp;exact(conj Gs Regions)).
destruct(Yhmh(set_locals ls(dec_clock iter))last rv p len base Mi Ain P Len Hp ltac:(lia)Run)as(key& -> &Cell&Safe&Typed).
destruct Aren as(old&fp&sp&Ptr&OrdA);unfold Yo in Hp;rewrite(proj1 Ptr)in Hp;injection Hp as<-.
destruct(Rows j J)as(q&bytes&_&_&Low&High).
destruct(Ycrf(set_locals ls(dec_clock iter))last old fp sp _(n2w 0)Mi Ptr OrdA ltac:(change(0+8<=w2n old);lia)Run)
as(next&Last&OrdN&Room&_).
exists iter,p,len,old,key;split;[exact Path|];split;[exact At|split;[exact Args|split;[apply Ptr|split;[exact Tx|split;[unfold Yj in*;rewrite Mem;exact Cell|]]]]].
split;[destruct Safe as[Zero|Range];[left;exact Zero|right;split;[lia|split;lia]]|split;[unfold Yj;rewrite Mem;exact Typed|split;[lia|]]].
exists next,fp,sp;split;[unfold YaL;rewrite G;exact Last|auto].
Qed.

Theorem Yhmo {F}(start u:state 64 F):
mapped start ->reached QG.entry_call start YJH u ->
(forall iter,reached QG.entry_call start Ydv iter ->reached Ydv iter YJH u ->YyJ iter) ->
exists iter p len base key,reached Ydv iter YJH u/\reached QG.entry_call start Ydv iter/\
extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] /\Yo iter base/\
Ya u(strlit "tx")base/\Yj u base 152=panSem.Word key/\
(key=n2w 0 \/w2n p<=w2n key/\w2n key+27<=w2n base/\w2n key+20<=w2n p+w2n len) /\
w2n YG<=w2n base/\exists next fp sp,YaL u next fp sp/\YbI next fp sp/\w2n base+400<=w2n next.
Proof.
intros M R Bounds;destruct(Yhmn start u M R Bounds)
as(iter&p&len&base&key&Path&At&Args&Hp&Tx&Cell&K&_&Rest).
exists iter,p,len,base,key;exact(conj Path(conj At(conj Args(conj Hp(conj Tx(conj Cell(conj K Rest))))))).
Qed.

Theorem Yhmp {F}(start u:state 64 F):
mapped start ->reached QG.entry_call start YJH u ->
(forall iter,reached QG.entry_call start Ydv iter ->reached Ydv iter YJH u ->YyJ iter) ->
exists iter p len base key,reached Ydv iter YJH u/\reached QG.entry_call start Ydv iter/\
extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] /\Yo iter base/\
Ya u(strlit "tx")base/\Yj u base 152=panSem.Word key/\
(key=n2w 0 \/w2n p<=w2n key/\w2n key+27<=w2n base) /\
w2n YG<=w2n base/\exists next fp sp,YaL u next fp sp/\YbI next fp sp/\w2n base+400<=w2n next.
Proof.
intros M R Bounds;destruct(Yhmo start u M R Bounds)
as(iter&p&len&base&key&Path&At&Args&Hp&Tx&Cell&K&Rest).
exists iter,p,len,base,key;split;[exact Path|split;[exact At|split;[exact Args|split;[exact Hp|split;[exact Tx|split;[exact Cell|]]]]]].
split;[destruct K as[Zero|(Low&High&_)];auto|exact Rest].
Qed.
End QcF2.

Module QcF3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qb0 QmP QaY Qbx.
Import extra.
Import QYb Qc5 QmJ Qan Qad QZ.
Definition Yhmq {F}(s:state 64 F)tx key:=
Ya s(strlit "tx")tx/\Yj s tx 152=panSem.Word key/\
(key=n2w 0 \/w2n key+27<=w2n tx) /\w2n YG<=w2n tx/\
exists hp fp sp,YaL s hp fp sp/\YbI hp fp sp/\w2n tx+400<=w2n hp.
End QcF3.

Module QcF4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qb0 QmP QaY Qbx.
Import extra.
Import QYb Qc5.
Lemma Yhmr {F}(s en:state 64 F)tx:
code s=Yi ->Ya s(strlit "tx")tx ->child_run YJH s Yal en ->Ya en(strlit "tx")tx.
Proof.
intros C Tx Edge;unfold YJH in Edge;inversion Edge;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&A&L&_)end.
cbn[extra.OPT_MMAP loc eval]in A;rewrite Tx in A;destruct(FLOOKUP(locals s)(strlit "i"))as[i|]in A;[injection A as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "process_transaction")=Some([(strlit "tx",One);(strlit "index",One)],(Yal,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <-|discriminate L].
reflexivity.
Qed.
End QcF4.

Module QcF5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qb0 QmP QaY Qbx.
Import extra.
Import QaV3 QaTg QfS Qhm Qc5.
Import asm.
Import lemmas.
Import QaM QcF2 QcF0 QPB QYb QcF3 QcF4 Qan.

Lemma Yhms {F}(s:state 64 F)p len:
YyJ s ->extra.OPT_MMAP(eval s)decode_args=Some[ValWord p;ValWord len] ->
w2n YG<=w2n p.
Proof.
intros(arr&n&j&pl&base&Arr&I&J&Rows&_)Args.
destruct(Rows j J)as(ptr&size&P&L&Floor&Range).
assert(Pa:eval s Yhmj=Some(ValWord(arr+n2w(16*j))%w)).
{ change(eval s(indexed_address(strlit "ptxs")(strlit "i")16)=Some(ValWord(arr+n2w(16*j))%w));rewrite(Yus s _ _ arr(n2w j)16 Arr I);unfold Ygp;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
change(extra.OPT_MMAP(eval s)[panLang.Load One Yhmj;panLang.Load One Yhmk]=Some[ValWord p;ValWord len])in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One Yhmj))as[a|]eqn:A;[|discriminate].
destruct(eval s(panLang.Load One Yhmk))as[b|];[|discriminate].
rewrite(Ycg9 s _ _ _ _ Pa P A)in Args;injection Args as ->_;exact Floor.
Qed.

Theorem Yhmt {F}(start en:state 64 F)lower(floor:N):
mapped start ->reached QG.entry_call start Yal en ->
lower<=clock en ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Ydv iter ->YyJ iter/\forall hp,Yo iter hp ->floor<=w2n hp) ->
exists tx key,floor<=w2n tx/\Yhmq en tx key/\aligned 3 tx/\(key=n2w 0 \/w2n YG<=w2n key).
Proof.
intros M R Cut Bounds;destruct(Ycqa start en M R)as(u&At&Edge&G&Mem&Dom&I).
pose proof(YaE _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge))as Tu.
assert(OnPath:forall iter,reached QG.entry_call start Ydv iter ->reached Ydv iter YJH u ->
YyJ iter/\forall hp,Yo iter hp ->floor<=w2n hp).
{ intros iter Site To;apply Bounds;[pose proof(YaE _ _ _ _ To);lia|exact Site]. }
destruct(Yhmp start u M At(fun iter Site To=>proj1(OnPath iter Site To)))
as(iter&p&len&tx&key&To&Site&Args&Hp&Tx&Cell&K&Low&hp&fp&sp&Ptr&Ord&Fit).
destruct(OnPath iter Site To)as(Bd&Size).
pose proof(Yhms iter p len Bd Args)as Floor.
assert(Al:aligned 3 tx).
{ destruct Bd as(arr&n&j&pl&base&_&_&_&_& (h&f&sp0&P&O) &_).
unfold Yo in Hp;rewrite(proj1 P)in Hp;injection Hp as<-;exact(proj1(proj2(proj2(proj2(proj2(proj2 O)))))). }
exists tx,key;split;[exact(Size tx Hp)|];split;[|split;[exact Al|]];[|destruct K as[Zero|Range];[left;exact Zero|right;lia]].
split;[exact(Yhmr u en tx(proj1(path_mapped _ _ _ _ M At))Tx Edge)|].
split;[unfold Yj in*;rewrite Mem;exact Cell|split;[destruct K;[now left|right;lia]|split;[exact Low|]]].
exists hp,fp,sp;split;[unfold YaL;rewrite G;exact Ptr|auto].
Qed.



Theorem Yhmu {F}(start en:state 64 F)lower tx:
mapped start ->reached QG.entry_call start Yal en ->lower<=clock en ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Ydv iter ->YyJ iter) ->
Ya en(strlit "tx")tx ->Yj en tx 152=panSem.Word(n2w 0) ->Yj en tx 0<>panSem.Word(n2w 4).
Proof.
intros M R Cut Input Name Zero Is4.
destruct(Ycqa start en M R)as(u&At&Edge&G&Mem&Dom&I).
pose proof(YaE _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge))as Tu.
assert(Bounds:forall iter,reached QG.entry_call start Ydv iter ->reached Ydv iter YJH u ->YyJ iter).
{ intros iter Site To;apply Input;[pose proof(YaE _ _ _ _ To);lia|exact Site]. }
destruct(Yhmn start u M At Bounds)as(iter&p&len&base&key&To&Site&Args&Hp&Tx&Cell&_&Typed&_).
pose proof(Yhmr u en base(proj1(path_mapped _ _ _ _ M At))Tx Edge)as Bound.
unfold Ya in Name,Bound;rewrite Name in Bound;injection Bound as<-.
unfold Yj in Zero,Is4,Cell,Typed;rewrite Mem in Zero,Is4.
rewrite Zero in Cell;injection Cell as<-.
specialize(Typed Is4);pose proof(Yhms iter p len(Bounds iter Site To)Args)as Floor.
change(w2n p<=0)in Typed;change(w2n YG)with 2701132496 in Floor;lia.
Qed.
End QcF5.

Module QcF6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qb0 QmP QaY Qbx QLK Qpp QZm QYb QIM Qaa Qa4 QbE QaV Qac QaM Qai QMx Qlz Qxr QiK QoG QUV Qcc.
Import alignment.
Import QpR Qou Qd6 QaS QcF5 QcF3 QPB Qan.
Section Guarded.
Context {F:Type}(start first:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64).
Local Abbreviation guard:=(Yf3 first bo arr pl rows n bs ws).
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w sourceBase.
Hypothesis U:YD QG.entry_call start lower.
Hypothesis P:YC QG.entry_call start lower.
Hypothesis Seed:forall init,reached QG.entry_call start(Seq Yek Yfp)init ->guard init.
Hypothesis Body:forall u v rv,reached QG.entry_call start Yal u ->evaluate(Yal,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guard u ->guard v.

Lemma Yhmv iter:reached QG.entry_call start Ydv iter ->lower<=clock iter ->guard iter.
Proof.
intros At Cut;destruct(Yki _ _ _ _ _(proj1 transaction_loop_origins)(proj1 M)At eq_refl)as(head&Loop&Edge).
inversion Edge;subst.
destruct(YcqS start head M Loop)as(init&j&R&Hist).
apply(Yexe first bo arr pl rows n bs ws head(dec_clock head)eq_refl).
refine(Yeh9 start lower guard(Yexe first bo arr pl rows n bs ws)_ Body init head j M R Hist _(Seed init R)).
- intros u v rv Site Run T(Mu& [Out Cat] &Word&Rows).
pose proof(evaluate_clock _ _ _ _ Run)as Time.
destruct(YekV start u v lower bs pl rows n bo arr ws rv M B U P T Site Run(Cat ws eq_refl)Rows)as(E&End).
split;[exact(YQ _ _ _ _ Run Mu)|split;[split|exact(conj(eq_trans E Word)End)]].
+exact(YeaO start u v lower rv bo arr(n2w 0)M B U P ltac:(lia)Site Run Out).
+intros c C;exact(YeCQ start u v lower rv bo arr pl rows n bs c M B U P T Site Run(Cat c C)).
- change(lower<=clock head-1)in Cut;lia.
Qed.

Theorem Yhmw en:
reached QG.entry_call start Yal en ->lower<=clock en ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Ydv iter ->YyJ iter) ->
exists tx key,w2n arr+128<=w2n tx/\Yhmq en tx key/\aligned 3 tx/\
(key=n2w 0 \/w2n YG<=w2n key).
Proof.
intros At Cut Input;apply(Yhmt start en lower _ M At Cut).
intros iter Time Site;split;[exact(Input iter Time Site)|].
destruct(Yhmv iter Site Time)as(_& [Out _] &_).
destruct Out as(h&buf&block&tab&_&_&_&_& (_&_& (top&Ptr&Bound) &_) &_).
intros hp H;unfold Yo in H;rewrite Ptr in H;injection H as<-;lia.
Qed.
End Guarded.
End QcF6.

Module QcF7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qb0 QmP QaY Qbx QLK Qpp QZm QYb QIM Qaa Qa4 QbE QaV Qac QaM Qai QMx Qlz Qxr QiK QoG QUV Qcc.
Import alignment.
Import QpR Qou Qd6 QaS QcF5 QcF3 QPB Qan QcF6 QpN QRY Qka Qea Qri QbX4.
Section Guarded.
Context {F:Type}(start first:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64).
Local Abbreviation guard:=(Yf3 first bo arr pl rows n bs ws).
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w sourceBase.
Hypothesis U:YD QG.entry_call start lower.
Hypothesis P:YC QG.entry_call start lower.
Hypothesis Seed:forall init,reached QG.entry_call start(Seq Yek Yfp)init ->guard init.
Hypothesis Body:forall u v rv,reached QG.entry_call start Yal u ->evaluate(Yal,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guard u ->guard v.



End Guarded.
End QcF7.

Module QcF8.
Import QbX Qab.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP QdN Qa1C Qiw Qch QQt Qa5o Qdd Qfu QaP.
Import alignment.
Import QaXP QbIn QbIo Qagx Qe6 QaY Qbx Qka Qb3B QiA Qoa Qa7k QbIp Qb3A Qdt Qa5n.
Definition Yhmx:=Call(Some(None,None))(strlit "memzero")[Var Local tx_key;Const(n2w 400)]:prog 64.
Definition Yhmy off k:=Store(increment tx_key(n2w off))(Var Local k):prog 64.
Example clear_to_extent:Y0v=Seq Yhmx(Seq(Yhmy 384(strlit "p"))(Seq(Yhmy 392(strlit "len"))Yflk)).
Proof. reflexivity. Qed.

Theorem Yhmz {F}(s t:state 64 F)tx hp fp sp:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->Ya s tx_key tx ->aligned 3 tx ->
w2n tx+400<=w2n hp ->evaluate(Yhmx,s)=(None,t) ->
globals t=globals s/\locals t=locals s/\YauV t tx 50.
Proof.
intros M A O T Al Fit E.
destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&v&mid&Args&Look&Run&_& ->).
cbn[OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
destruct(Y4L s mid 400 tx pc ls sh v ltac:(vm_compute;reflexivity)eq_refl(proj1 M)Look Al ltac:(pose proof(w2n_lt hp);lia)Run)as(G&_).
split;[exact G|split;[reflexivity|]].
unfold lookup_code in Look;rewrite(proj1 M),YWj in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
refine(Yaug 400(set_locals(FEMPTY|++ [(strlit "dst",ValWord tx);(strlit "n",ValWord(n2w 400))])(dec_clock s))mid tx v ltac:(vm_compute;reflexivity)eq_refl _ _ Al ltac:(pose proof(w2n_lt hp);lia)Run).
Unshelve. all:unfold Ya;change(locals(set_locals _ _))with(FEMPTY|+ (strlit "dst",ValWord tx) |+ (strlit "n",ValWord(n2w 400)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem Yhn0 {F}(s b:state 64 F)tx hp fp sp ptr len:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->Ya s tx_key tx ->aligned 3 tx ->
w2n tx+400<=w2n hp ->Ya s(strlit "p")ptr ->Ya s(strlit "len")len ->
caller_path(Yfe "lst")YbD0 b Y0v s ->
forall off,off=208 \/off=216 ->Yj b tx off=panSem.Word(n2w 0).
Proof.
intros M A O T Al Fit Ptr Len Path off Which;rewrite clear_to_extent in Path.
destruct(path_seq _ _ _ _ _ _ Path eq_refl)as(u&Clear&Q).
destruct(path_seq _ _ _ _ _ _ Q eq_refl)as(v&PutP&Q1).
destruct(path_seq _ _ _ _ _ _ Q1 eq_refl)as(w&PutN&Tail).
destruct(Yhmz s u tx hp fp sp M A O T Al Fit Clear)as(Gu&Lu&Zero).
assert(Tu:Ya u tx_key tx)by(unfold Ya;rewrite Lu;exact T).
assert(Pu:Ya u(strlit "p")ptr)by(unfold Ya;rewrite Lu;exact Ptr).
destruct(YbH u v _(Var Local(strlit "p"))_ ptr(Ybd _ _ _(n2w 384)Tu)Pu PutP)as(_&_&Kp).
destruct(Ybj _ _ _ _ PutP)as(Lv&Gv).
assert(Tv:Ya v tx_key tx)by(unfold Ya;rewrite Lv;exact Tu).
assert(Nv:Ya v(strlit "len")len)by(unfold Ya;rewrite Lv,Lu;exact Len).
destruct(YbH v w _(Var Local(strlit "len"))_ len(Ybd _ _ _(n2w 392)Tv)Nv PutN)as(_&_&Kn).
destruct(Ybj _ _ _ _ PutN)as(Lw&Gw).
assert(Tw:Ya w tx_key tx)by(unfold Ya;rewrite Lw;exact Tv).
assert(Aw:YaL w hp fp sp)by(unfold YaL;rewrite Gw,Gv,Gu;exact A).
assert(Mw:mapped w)by exact(YQ _ _ _ _ PutN(YQ _ _ _ _ PutP(YQ _ _ _ _ Clear M))).
destruct(YfH _ _ _ _ _ Tail)as(z&Run&Same).
destruct(Yfll w z tx hp fp sp Mw Aw O Tw ltac:(intros x sh Bad;discriminate)Fit Run)as(_&Keep).
assert(Off:w2n(tx+n2w off)%w=w2n tx+off)by(apply Yq;pose proof(w2n_lt hp);lia).
unfold Yj;rewrite<-(f_equal fst Same:memory z=memory b),(Keep(tx+n2w off)%w ltac:(lia)ltac:(lia)),Kn,Kp.
- destruct Which as[->| ->];[exact(Zero 26 ltac:(lia))|exact(Zero 27 ltac:(lia))].
- intro E;apply(f_equal w2n)in E;rewrite Off,Yq in E by(pose proof(w2n_lt hp);lia);lia.
- intro E;apply(f_equal w2n)in E;rewrite Off,Yq in E by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcF8.

Module QcF9.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qa0b Qwl QaWG QlW QaP Qb3A Q2y.
Example nfields_range:pvrange(strlit "nfields")(Yfe "lst")Y0v 0 18446744073709551615=Some(9,14).
Proof. vm_compute;reflexivity. Qed.

Import QcF8.
Theorem Yhn1 {F}(s t:state 64 F)rv hp0 fp0 sp0 src n:
mapped s ->YaL s hp0 fp0 sp0 ->YbI hp0 fp0 sp0 ->
Ya s(strlit "p")src ->Ya s(strlit "len")n ->w2n src+w2n n<=w2n hp0 ->
evaluate(YAp,s)=(Some(panSem.Return rv),t) ->
exists(second last:state 64 F)tx h cnt fp sp,(forall off,off=208 \/off=216 ->Yj second tx off=panSem.Word(n2w 0)) /\reached YAp s YL1 second/\
evaluate(YL1,second)=(Some(panSem.Return rv),last) /\Yy t=Yy last/\mapped second/\
Ya second(strlit "tx")tx/\w2n tx+400<=w2n h/\
FLOOKUP(locals second)(strlit "lst")=Some(panSem.RStruct[ValWord h;ValWord cnt]) /\
YuF second h(w2n cnt)(w2n src)(w2n src+w2n n) /\w2n src+w2n n<=w2n h/\
YaL second(Yab h(n2w(w2n cnt*16)))fp sp/\YbI(Yab h(n2w(w2n cnt*16)))fp sp/\
w2n h+w2n cnt*16<=w2n(Yab h(n2w(w2n cnt*16))) /\
(forall w,Ya second(strlit "nfields")w ->9<=w2n w<=14).
Proof.
intros M P0 O0 Ps Ls Room E.
assert(Arenas:Y8 s)by(exists hp0,fp0,sp0;split;[exact P0|exact O0]).
assert(Nz:n<>n2w 0).
{ destruct rlp_decoder_shape as(er&ea&shb&eb&Sh);pose proof E as E0;rewrite Sh in E0.
destruct(YLZ _ _ _ _ _ _ _ E0)as(G0&_);intro Z;subst n.
cbn[eval]in G0;unfold Ya in Ls;rewrite Ls in G0;cbn[ValWord asm.word_cmp]in G0.
rewrite bool_decide_eq_true_2 in G0 by reflexivity;injection G0 as G0;vm_compute in G0;discriminate G0. }
destruct decoder_prefix_checks as(First&Second&Third&Heap2&Heap3).
destruct(YgF _ _ _ _ tx_alloc_keys _ _ _ _ _(reached_root _ s)E)as(a&z&Path1&R1&Slots1&Bind1).
destruct(Yrs _ _ _ _ _ Path1 _ _ Bind1)as(end1&End1&Mem1);rewrite E in End1;injection End1 as<-.
destruct(YbCb _ _ _ _ _ _(@YbCw F)Path1 First M Arenas)as(tx&fp&sp&P&O).
pose proof(YbD1 _ _ _ _ _ Path1(proj1 M)tx_alloc_heap)as H0.
assert(Htx:tx=hp0).
{ pose proof(proj1 P)as H;change(FLOOKUP(globals a)heap_key=Some(ValWord tx))in H;rewrite H0 in H;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord tx))in H;rewrite(proj1 P0)in H;injection H;auto. }
subst tx.
assert(Ma:mapped a)by(split;[rewrite(Yll _ _ _ _ R1);apply M|rewrite(YbD _ _ _ _ R1);apply M]).
assert(Pa:Ya a(strlit "p")src)by(unfold Ya;rewrite(Slots1 _(or_introl eq_refl));exact Ps).
assert(La:Ya a(strlit "len")n)by(unfold Ya;rewrite(Slots1 _(or_intror(or_introl eq_refl)));exact Ls).
destruct(Yyr _ _ _ _ _ _ _ _ _ _ R1 Bind1)as(vs&pc&ls&rt&v&allocated&z1&Args&L&_&Alloc&R2&Tail).
cbn[OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 Ma)in L.
destruct(YAw _ _ _ _(dec_clock a)allocated hp0 fp sp v(proj1 Ma)P O L Alloc)as(-> &RoomT&P1&O1&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st)in*end.
assert(M1:mapped first)by exact(YQ _(set_locals ls(dec_clock a))_ _ Alloc Ma).
assert(T1:Ya first(strlit "tx")hp0)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(P1p:Ya first(strlit "p")src)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pa).
assert(L1p:Ya first(strlit "len")n)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact La).
destruct(YgF _ _ _ _ slices_decoder_path _ _ _ _ _ R2 Tail)as(b&z2&Path2&Rb&Slots&Bind2).
assert(Zero:forall off,off=208 \/off=216 ->Yj b hp0 off=panSem.Word(n2w 0)).
{ refine(Yhn0 first b hp0(Yab hp0(n2w 400))fp sp src n M1 P1 O1 T1
(proj1(proj2(proj2(proj2(proj2(proj2 O))))))_ P1p L1p Path2).
exact RoomT. }
assert(Mb:mapped b)by(split;[rewrite(Yll _ _ _ _ Rb);apply M|rewrite(YbD _ _ _ _ Rb);apply M]).
destruct(YbCb _ _ _ _ _ _(@YbCw F)Path2 Second M1(ex_intro _ _(ex_intro _ _(ex_intro _ _(conj P1 O1)))))as(h&f&sp' &Pb&Ob).
pose proof(YbD1 _ _ _ _ _ Path2(proj1 M1)Heap2)as H1.
assert(Hh:h=Yab hp0(n2w 400)).
{ pose proof(proj1 Pb)as H;change(FLOOKUP(globals b)heap_key=Some(ValWord h))in H;rewrite H1 in H;change(FLOOKUP(globals allocated)(strlit "heap_ptr")=Some(ValWord h))in H;rewrite(proj1 P1)in H;injection H;auto. }
assert(Tb:Ya b(strlit "tx")hp0)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact T1).
pose proof(YfZI(strlit "nfields")_ _ _ _ _ Path2 0 18446744073709551615 9 14 nfields_range
ltac:(intros w _;pose proof(w2n_lt w);change(dimword 64)with 18446744073709551616 in*;lia))as NFb.
 
destruct after_tx_alloc_shape as(mr&ma&s1a&s1b&s2a&s2b&e1&sh1&sh2&e2&sh3&e3&g1&rest1&g2&er&ea&st3a&st3b&eg&ega&Sh2&Fp&Fl&Fr&_).
pose proof Path2 as Q;rewrite Sh2 in Q.
destruct(path_seq _ _ _ _ _ _ Q eq_refl)as(u1&Mz&Q1).
destruct(path_seq _ _ _ _ _ _ Q1 eq_refl)as(u2&St1&Q2).
destruct(path_seq _ _ _ _ _ _ Q2 eq_refl)as(u3&St2&Q3).
destruct(path_dec _ _ _ _ _ _ _ _ Q3 eq_refl)as(v1&_&Q4).
destruct(path_dec _ _ _ _ _ _ _ _ Q4 eq_refl)as(v2&_&Q5).
destruct(path_dec _ _ _ _ _ _ _ _ Q5 eq_refl)as(v3&_&Q6).
destruct(path_seq _ _ _ _ _ _ Q6 eq_refl)as(y&Disp&Q7).
destruct(path_seq _ _ _ _ _ _ Q7 eq_refl)as(y2&St3&Q8).
destruct(path_seq _ _ _ _ _ _ Q8 eq_refl)as(y3&Gd&Q9).
pose proof(YUS _ _ _ _ Q9 slices_marked)as ->.
pose proof(guard_skip _ _ _ _ _ Gd)as ->.
assert(Pu1:Ya u1(strlit "p")src)by(unfold Ya;rewrite(QaP.Ybk _ _ Fp _ _ _ Mz Logic.I);exact P1p).
assert(Lu1:Ya u1(strlit "len")n)by(unfold Ya;rewrite(QaP.Ybk _ _ Fl _ _ _ Mz Logic.I);exact L1p).
destruct(Ybj _ _ _ _ St1)as(K1&_);destruct(Ybj _ _ _ _ St2)as(K2&_).
destruct(Ybj _ _ _ _ St3)as(K3&_).
assert(Mu3:mapped u3)by exact(YQ _ _ _ _ St2(YQ _ _ _ _ St1(YQ _ _ _ _ Mz M1))).
lazymatch type of Disp with evaluate(_,?st)=_=>set(x:=st)in Disp end.
assert(Px:Ya x(strlit "p")src)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,K2,K1;exact Pu1).
assert(Lx:Ya x(strlit "len")n)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,K2,K1;exact Lu1).
destruct(YepF x y src n g1 rest1 g2 er ea Mu3 Px Lx Fr Disp)as(st&rm&tv&Ty&Fs&Cases).
assert(Tb2:FLOOKUP(locals y2)(strlit "top")=Some tv)by(rewrite K3;exact Ty).
pose proof(w2n_lt hp0)as Hfit.
assert(Ends:w2n st+w2n rm=w2n src+w2n n/\w2n src<=w2n st).
{ assert(N1:1<=w2n n)by(destruct(N.eq_dec(w2n n)0)as[Z|];[exfalso;apply Nz;rewrite<-(n2w_w2n n),Z;reflexivity|lia]).
destruct Cases as[(-> & ->)|(-> & ->)];[|split;lia].
rewrite Yq by lia.
rewrite word_sub_w2n by(apply WORD_LS;change(w2n(n2w 1:word 64))with 1;lia);change(w2n(n2w 1:word 64))with 1;split;lia. }
destruct(YaAu st rm tv Fs ltac:(lia))as(flag&ta&tm& -> &Lo&Sum).
 
destruct(Yyr _ _ _ _ _ _ _ _ _ _ Rb Bind2)as(args&fn&params&sh&out&mid&z3&SliceArgs&Look&_&Slices&R3&Body).
cbn[extra.OPT_MMAP eval]in SliceArgs;rewrite Tb2 in SliceArgs;cbn in SliceArgs;injection SliceArgs as<-.
pose proof Look as Look';change YbAz with(strlit "rlp_list_to_slices")in Look';unfold lookup_code in Look';rewrite(proj1 Mb),slices_lookup in Look'.
destruct(_&&_)%bool in Look';[injection Look' as<- <- <-|discriminate Look'].
lazymatch type of Slices with evaluate(_,?st)=_=>set(c:=st)in Slices end.
assert(Pc:Ya c(strlit "p")ta)by(unfold c,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Lc:Ya c(strlit "len")tm)by(unfold c,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
subst h;change(w2n(n2w 400:word 64))with 400 in RoomT.
destruct(Ycng c mid _ f sp' ta tm out Mb Pb Ob Pc Lc ltac:(lia)Slices)as(cnt& -> &D).
destruct(YbBF c mid _ f sp' _ Mb Pb Ob Slices)as(cnt' &Eq&_&SliceRoom&P2&O2& (_&_&Old) &_).
injection Eq as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(second:=st)in*end.
assert(M2:mapped second)by exact(YQ _ c _ _ Slices Mb).
destruct(Yrs _ _ _ _ _ Path2 _ _ Bind2)as(ex2&E2&MG2);rewrite Tail in E2;injection E2 as<-.
destruct(Ya8 _ _ _ _ _ _ _ _ Bind1)as(vs' &pc' &ls' &rt' &v' &mid' &z' &A' &L' &Call' &Tail' & ->).
cbn[OPT_MMAP eval]in A';injection A' as<-;rewrite(proj1 Ma),L in L';injection L' as<- <- <-;rewrite Alloc in Call';injection Call' as<- <-;fold first in Tail';rewrite Tail in Tail';injection Tail' as<-.
destruct(Ya8 _ _ _ _ _ _ _ _ Bind2)as(args' &fn' &params' &sh' &out' &mid' &z' &A' &L' &Call' &End' & ->).
cbn[extra.OPT_MMAP eval]in A';rewrite Tb2 in A';cbn in A';injection A' as<-.
rewrite(proj1 Mb)in L',Look;rewrite Look in L';injection L' as<- <- <-.
pose proof(eq_trans(eq_sym Call')Slices)as Same;injection Same as -> ->;fold second in End';rewrite Body in End';injection End' as<-.
exists second,z3,hp0,(Yab hp0(n2w 400)),cnt,f,sp';split.
{ intros off Qoff;change(memory mid(hp0+n2w off)%w=panSem.Word(n2w 0)).
rewrite Old;[exact(Zero off Qoff)|rewrite Yq by(pose proof(w2n_lt(Yab hp0(n2w 400)));lia);lia]. }
split;[exact R3|split;[exact Body|split;[exact(eq_trans Mem1 MG2)|split;[exact M2|]]]].
split;[unfold second,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb|].
split;[lia|split;[unfold second;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|]].
assert(W1:w2n src<=w2n ta)by lia;assert(W2:w2n ta+w2n tm<=w2n src+w2n n)by lia.
split;[exact(YepG second _ _ _ _ _ _ D W1 W2)|split;[lia|split;[exact P2|split;[exact O2|split;[exact SliceRoom|]]]]].
intros w W;apply NFb;unfold second,Ya in W;cbn[set_var set_locals locals]in W;rewrite FLOOKUP_UPDATE in W;exact W.
Qed.
End QcF9.

Module QcFA.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Q8y QmJ Qa7i.

Lemma Yhn2 p i:w2n p+w2n i*24+24<=dimword 64 ->
(Ygp p i 24+n2w 8)%w<>(Ygp p i 24+n2w 0)%w/\(Ygp p i 24+n2w 16)%w<>(Ygp p i 24+n2w 0)%w.
Proof.
intros Room;pose proof(YbBc p i 0 Room ltac:(lia))as A0;pose proof(YbBc p i 8 Room ltac:(lia))as A8;
pose proof(YbBc p i 16 Room ltac:(lia))as A16.
split;intro Eq;[rewrite Eq in A8|rewrite Eq in A16];lia.
Qed.

 
Lemma Yhn3 {F} (s t:state 64 F)p i addr keys count:
Ya s(strlit "recs")p ->Ya s(strlit "i")i ->Ya s(strlit "addr")addr ->
Ya s(strlit "keys")keys ->eval s YVh=Some(ValWord count) ->w2n p+w2n i*24+24<=dimword 64 ->
evaluate(YbAX,s)=(None,t) ->memory t(Ygp p i 24+n2w 0)%w=panSem.Word addr.
Proof.
intros P I Address Keys Count Room E;destruct(YdU _ _ _ _ _ _ E)as(base&last&A&Rest& ->).
change(eval s(indexed_address(strlit "recs")(strlit "i")24)=Some base)in A;rewrite(Yus _ _ _ _ _ _ P I)in A;injection A as<-.
lazymatch type of Rest with evaluate(_,?st)=_=>set(start:=st)in*end.
destruct(Ya4 _ _ _ _ Rest)as(u&First&T);destruct(Ya4 _ _ _ _ T)as(v&Second&Remaining).
destruct(Ya4 _ _ _ _ Remaining)as(z&Third&End).
assert(R:Ya start(strlit "rec")(Ygp p i 24))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Addr:Ya start(strlit "addr")addr)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Address).
pose proof(proj1(Ybj _ _ _ _ First))as Lu;pose proof(proj1(Ybj _ _ _ _ Second))as Lv.
assert(Ru:Ya u(strlit "rec")(Ygp p i 24))by(unfold Ya;rewrite Lu;exact R).
assert(Rv:Ya v(strlit "rec")(Ygp p i 24))by(unfold Ya;rewrite Lv;exact Ru).
assert(K:Ya u(strlit "keys")keys)by(unfold Ya;rewrite Lu;unfold start;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Keys).
assert(Ct:eval v YVh=Some(ValWord count))by(rewrite(YbAd v s ltac:(rewrite Lv,Lu;unfold start;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity));exact Count).
destruct(YbH _ _ _(loc "addr")_ addr(Ybd _ _ _(n2w 0)R)Addr First)as(_&W0&_).
destruct(YbH _ _ _(loc "keys")_ keys(Ybd _ _ _(n2w 8)Ru)K Second)as(_&_&F8).
destruct(YbH _ _ _ _ _ _(Ybd _ _ _(n2w 16)Rv)Ct Third)as(_&_&F16).
destruct(YcX _ _ _ _ End)as(new&_& ->).
destruct(Yhn2 p i Room)as(D8&D16).
change(memory z(Ygp p i 24+n2w 0)%w=panSem.Word addr).
rewrite F16 by(intro Eq;apply D16;symmetry;exact Eq);rewrite F8 by(intro Eq;apply D8;symmetry;exact Eq);exact W0.
Qed.

Theorem Yhn4 {F} (s t:state 64 F)p i addr:
mapped s ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->Ya s(strlit "addr")addr ->
w2n p+w2n i*24+24<=dimword 64 ->
evaluate(YbAW,s)=(None,t) ->memory t(Ygp p i 24+n2w 0)%w=panSem.Word addr.
Proof.
intros M P I Address Room E.
destruct(Yhk _ _ _ _ _ _ _ E)as(args&pc&ls&sh&val&mid&last&Args&Look&Call&Body& ->).
change(OPT_MMAP(eval s)[Panop Mul[YVh;Const(n2w 32)]]=Some args)in Args;cbn[OPT_MMAP eval]in Args.
destruct(eval s YVh)as[[[count]| |]|]eqn:Count;try discriminate Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(child:=st)in*end.
assert(Size:Ya child(strlit "n")(count*n2w 32)%w)by(unfold child,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdT child mid _ _(proj1 M)Size Call)as(base&_&_&_& -> &_&_).
rewrite keys_shape in Body;destruct(YdU _ _ _ _ _ _ Body)as(v&u& [= <-] &Both& ->).
lazymatch type of Both with evaluate(_,?st)=_=>set(start:=st)in*end.
destruct(Ya4 _ _ _ _ Both)as(z&Loop&Finish).
assert(K:Ya start(strlit "keys")base)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Ns:eval start YVh=Some(ValWord count))by(rewrite(YbAd start s ltac:(unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity));exact Count).
assert(Kept:forall k,QaP.framed k copy_keys=true ->FLOOKUP(locals z)k=FLOOKUP(locals start)k)by(intros k Ok;exact(QaP.Ybk k copy_keys Ok _ _ _ Loop Logic.I)).
change(memory u(Ygp p i 24+n2w 0)%w=panSem.Word addr);apply(Yhn3 z u p i addr base count);try assumption.
- unfold Ya;rewrite(Kept(strlit "recs")eq_refl);unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P.
- unfold Ya;rewrite(Kept(strlit "i")eq_refl);unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact I.
- unfold Ya;rewrite(Kept(strlit "addr")eq_refl);unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Address.
- unfold Ya;rewrite(Kept(strlit "keys")eq_refl);exact K.
- rewrite(YbAd z start(Kept YbAU eq_refl));exact Ns.
Qed.

Import Qa0a Qwl QaWG QbIc Qav.

Lemma Yhn5 {F} g eid arg tail(s t:state 64 F):
evaluate(Seq(If g(Raise eid arg)panLang.Skip)tail,s)=(None,t) ->
eval s g=Some(ValWord(n2w 0)) /\ evaluate(tail,s)=(None,t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|fs|nm fs]|]eqn:G;try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
- apply bool_decide_spec in Z;subst w;rewrite(evaluate_eqn panLang.Skip)in E;auto.
- rewrite(evaluate_eqn(Raise _ _))in E;cbn[evaluate_body]in E.
destruct(FLOOKUP _ _),(eval s arg);try discriminate E;destruct(_&&_)%bool;discriminate E.
Qed.

Definition Yhn6(off:N):exp 64:=
if off=?0 then Op asm.Add[RField 0(Var Local(strlit "lst"));Panop Mul[Var Local(strlit "i");panLang.Const(n2w 16)]]
else Op asm.Add[RField 0(Var Local(strlit "lst"));Panop Mul[Var Local(strlit "i");panLang.Const(n2w 16)];panLang.Const(n2w off)].
Definition Yhn7:list(exp 64):=[panLang.Load One(Yhn6 0);panLang.Load One(Yhn6 8)].
Example outer_shape:exists sh1 e1 a1 sh2 e2 a2 sh4 sla sh5 soa,YOV=
DecCall(strlit "it")sh1(strlit "rlp_item")Yhn7
(Seq(If(Cmp asm.NotEqual(RField 0(Var Local(strlit "it")))(panLang.Const(n2w 1)))(Raise e1 a1)panLang.Skip)
(DecCall(strlit "ent")sh2(strlit "rlp_list_to_slices")[RField 1(Var Local(strlit "it"));RField 2(Var Local(strlit "it"))]
(Seq(If(Cmp asm.NotEqual(RField 1(Var Local(strlit "ent")))(panLang.Const(n2w 2)))(Raise e2 a2)panLang.Skip)
(DecCall(strlit "addr")One(strlit "tx_fixed_bytes")[RField 0(Var Local(strlit "ent"));panLang.Const(n2w 0);panLang.Const(n2w 20)]
(DecCall(strlit "sl")sh4(strlit "tx_list_item")sla
(DecCall(strlit "slots")sh5(strlit "rlp_list_to_slices")soa YbAW)))))).
Proof. do 10 eexists;reflexivity. Qed.

Lemma slices_lookup:FLOOKUP Yi(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.

 
Theorem Yhn8 {F}(s t:state 64 F)hp fp sp p i arr cnt lo hi:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s(strlit "recs")p ->Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->
YuF s arr(w2n cnt)lo hi ->w2n i<w2n cnt ->hi<=w2n hp ->w2n p+w2n i*24+24<=dimword 64 ->
evaluate(YOV,s)=(None,t) ->
exists k,memory t(Ygp p i 24+n2w 0)%w=panSem.Word k/\lo<=w2n k/\w2n k+20<=hi.
Proof.
intros M Ptr O P I Lst Desc Ic Hi Room E.
destruct outer_shape as(sh1&e1&a1&sh2&e2&a2&sh4&sla&sh5&soa&Shape);rewrite Shape in E.
pose proof(w2n_lt hp)as Hfit.
destruct(Yhk _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&u&Args&Look&Call&Body& ->).
destruct(Desc(w2n i)Ic)as(src&bytes& (Ps&Ls) &Low&_&Span);rewrite n2w_w2n in Ps,Ls.
assert(E0:eval s(Yhn6 0)=Some(ValWord(Yoc arr i))).
{ cbn[Yhn6 N.eqb eval extra.OPT_MMAP];rewrite Lst,I;unfold Yoc,Ygp.
change(Some(ValWord(arr+(i*n2w 16+n2w 0))%w)=Some(ValWord(arr+i*n2w 16)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(E8:eval s(Yhn6 8)=Some(ValWord(Yoc arr i+n2w 8)%w)).
{ cbn[Yhn6 N.eqb eval extra.OPT_MMAP];rewrite Lst,I;unfold Yoc,Ygp.
change(Some(ValWord(arr+(i*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord((arr+i*n2w 16)+n2w 8)%w));rewrite(proj1 WORD_ADD_0),WORD_ADD_ASSOC;reflexivity. }
unfold Yhn7 in Args;cbn[extra.OPT_MMAP]in Args.
destruct(eval s(panLang.Load One(Yhn6 0)))as[va|]eqn:R in Args;[|discriminate].
destruct(eval s(panLang.Load One(Yhn6 8)))as[vb|]eqn:S in Args;[injection Args as<-|discriminate].
destruct(Yg0 _ _ _ R)as(a0& ->);destruct(Yg0 _ _ _ S)as(b0& ->).
pose proof(Ymk _ _ _ _ E0 R)as W;rewrite Ps in W;injection W as<-.
pose proof(Ymk _ _ _ _ E8 S)as W;rewrite Ls in W;injection W as<-.
rewrite(proj1 M)in Look.
destruct(YaAp src bytes val hi(YaAo src bytes pc ls rt(dec_clock s)z val M Look Call)Span ltac:(lia))
as(tag&payload&size&total& -> &Above&_&_&_&Fit).
assert(Low0:w2n(n2w 0:word 64)+8<=w2n hp)by(change(8<=w2n hp);pose proof(proj1 O)as H;unfold sourceBase in H;lia).
destruct(YbBR(strlit "rlp_item")_ pc ls rt(set_locals ls(dec_clock s))z _(n2w 0)ltac:(vm_compute;reflexivity)Look M Call _ _ _ Ptr O Low0)as(n1&P1&O1&G1&_).
pose proof(YQ _ _ _ _ Call M)as M1.
lazymatch type of Body with evaluate(_,?st)=_=>set(st1:=st)in Body end.
destruct(Yhn5 _ _ _ _ _ _ Body)as(_&Body1).
destruct(Yhk _ _ _ _ _ _ _ Body1)as(vs2&pc2&ls2&rt2&val2&z2&u2&Args2&Look2&Call2&Body2& ->).
assert(Ia:FLOOKUP(locals st1)(strlit "it")=Some(panSem.RStruct[ValWord tag;ValWord payload;ValWord size;ValWord total]))
by(unfold st1;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[extra.OPT_MMAP eval]in Args2;rewrite Ia in Args2;cbn in Args2;injection Args2 as<-.
assert(C1:code st1=Yi)by exact(proj1 M1).
unfold lookup_code in Look2;rewrite C1,slices_lookup in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- <-|discriminate Look2].
lazymatch type of Call2 with evaluate(_,?st)=_=>set(c2:=st)in Call2 end.
assert(Pp:Ya c2(strlit "p")payload)by(unfold c2,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Pl:Ya c2(strlit "len")size)by(unfold c2,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ycng c2 z2 n1 fp sp payload size val2 M1 P1 O1 Pp Pl ltac:(lia)Call2)as(cnt2& -> &D2).
pose proof(YQ _ _ _ _ Call2 M1)as M2.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(st2:=st)in Body2 end.
destruct(Yhn5 _ _ _ _ _ _ Body2)as(G2&Body3).
assert(Ea:FLOOKUP(locals st2)(strlit "ent")=Some(panSem.RStruct[ValWord n1;ValWord cnt2]))
by(unfold st2;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Two:cnt2=n2w 2).
{ cbn[eval]in G2;rewrite Ea in G2;cbn[ValWord asm.word_cmp]in G2;destruct(decide(cnt2=n2w 2))as[Eq|Ne];[exact Eq|].
change(Some(ValWord(if negb(bool_decide(cnt2=n2w 2))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G2.
destruct(bool_decide(cnt2=n2w 2))eqn:Z in G2;[apply bool_decide_spec in Z;contradiction|discriminate G2]. }
subst cnt2.
destruct(D2 0 ltac:(change(w2n(n2w 2:word 64))with 2;lia))as(p0&n0&Dz&L0&_&S0).
destruct(Yhk _ _ _ _ _ _ _ Body3)as(vs3&pc3&ls3&rt3&val3&z3&u3&Args3&Look3&Call3&Body4& ->).
cbn[extra.OPT_MMAP eval]in Args3;rewrite Ea in Args3;cbn in Args3;injection Args3 as<-.
assert(C2:code st2=Yi)by exact(proj1 M2).
unfold lookup_code in Look3;rewrite C2,Yacv in Look3;destruct(_&&_)%bool in Look3;[injection Look3 as<- <- <-|discriminate Look3].
lazymatch type of Call3 with evaluate(_,?st)=_=>set(c3:=st)in Call3 end.
assert(Ar:Ya c3(strlit "arr")n1)by(unfold c3,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ix:Ya c3(strlit "i")(n2w 0))by(unfold c3,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Wd:Ya c3(strlit "width")(n2w 20))by(unfold c3,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Dc:descriptor c3 n1(n2w 0)p0 n0)by exact Dz.
destruct(YflJ c3 z3 n1(n2w 0)p0 n0(n2w 20)(w2n payload+w2n size)val3 M2 Ar Ix Wd Dc S0 ltac:(lia)Call3)as(key& -> &K0&K20).
pose proof(YQ _ _ _ _ Call3 M2)as M3.
lazymatch type of Body4 with evaluate(_,?st)=_=>set(st3:=st)in Body4 end.
destruct(Yhk _ _ _ _ _ _ _ Body4)as(vs4&pc4&ls4&rt4&val4&z4&u4&_&Look4&Call4&Body5& ->).
assert(M4:mapped z4).
{ rewrite(proj1 M3:code st3=Yi)in Look4;unfold lookup_code in Look4;destruct(FLOOKUP Yi _)as[[? [? ?]]|]in Look4;[|discriminate].
destruct(_&&_)%bool in Look4;[injection Look4 as<- _ _|discriminate];exact(YQ _ _ _ _ Call4 M3). }
lazymatch type of Body5 with evaluate(_,?st)=_=>set(st4:=st)in Body5 end.
destruct(Yhk _ _ _ _ _ _ _ Body5)as(vs5&pc5&ls5&rt5&val5&z5&u5&_&Look5&Call5&Keys& ->).
assert(M5:mapped z5).
{ rewrite(proj1 M4:code st4=Yi)in Look5;unfold lookup_code in Look5;destruct(FLOOKUP Yi _)as[[? [? ?]]|]in Look5;[|discriminate].
destruct(_&&_)%bool in Look5;[injection Look5 as<- _ _|discriminate];exact(YQ _ _ _ _ Call5 M4). }
lazymatch type of Keys with evaluate(_,?st)=_=>set(st5:=st)in Keys end.
assert(P5:Ya st5(strlit "recs")p)by(unfold st5,st4,st3,st2,st1,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
assert(I5:Ya st5(strlit "i")i)by(unfold st5,st4,st3,st2,st1,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact I).
assert(A5:Ya st5(strlit "addr")key)by(unfold st5,st4,st3,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(Yhn4 st5 u5 p i key M5 P5 I5 A5 Room Keys)as Wk.
change(w2n(n2w 20:word 64))with 20 in K20;exists key;split;[exact Wk|split;lia].
Qed.
End QcFA.

Module QcFB.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Q8y QmJ Qa7i Qa0a Qwl QaWG QbIc Qav QcFA.

Lemma descriptors_frame {F}(s t:state 64 F)arr cnt lo hi:
YuF s arr cnt lo hi ->w2n arr+cnt*16<dimword 64 ->
(forall a,w2n arr<=w2n a ->w2n a+8<=w2n arr+cnt*16 ->memory t a=memory s a) ->YuF t arr cnt lo hi.
Proof.
intros D Fit Keep j J;destruct(D j J)as(p0&n0& (Pd&Nd) &R);exists p0,n0;split;[|exact R].
destruct(Yzs arr j 8)as(A0&A8).
assert(W0:w2n(Yoc arr(n2w j))=w2n arr+j*16)by(rewrite A0;apply Yq;lia).
assert(W8:w2n(Yoc arr(n2w j)+n2w 8)%w=w2n arr+(j*16+8))by(rewrite A8;apply Yq;lia).
split;[rewrite Keep by lia;exact Pd|rewrite Keep by lia;exact Nd].
Qed.

Lemma row_cell_number p j:w2n p+j*24+24<=dimword 64 ->w2n(Ygp p(n2w j)24+n2w 0)%w=w2n p+j*24.
Proof.
intro Room;assert(Jw:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w;apply N.mod_small;lia).
pose proof(YbBc p(n2w j)0 ltac:(rewrite Jw;lia)ltac:(lia))as B;rewrite Jw in B;lia.
Qed.

Theorem decoded_rows_keys {F} p(s t:state 64 F)i ws:
decoded_rows p s i ws t ->forall hp fp sp arr cnt lo hi limit,
mapped s ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->
FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->
YaL s hp fp sp ->YbI hp fp sp ->
YuF s arr(w2n cnt)lo hi ->hi<=w2n hp ->
w2n i+list.LENGTH ws<=limit ->limit<=w2n cnt ->limit<=Yjo 16 ->w2n p+limit*24<=w2n hp ->
w2n arr+w2n cnt*16<=w2n p ->
(forall j,w2n i<=j ->j<w2n i+list.LENGTH ws ->exists k,memory t(Ygp p(n2w j)24+n2w 0)%w=panSem.Word k/\lo<=w2n k/\w2n k+20<=hi) /\
(forall j,j<w2n i ->memory t(Ygp p(n2w j)24+n2w 0)%w=memory s(Ygp p(n2w j)24+n2w 0)%w).
Proof.
intro History;induction History;intros hp fp sp arr cnt lo hi limit M P I Lst Ptr O Desc Hi Size Lc Cap Region Below.
- split;[cbn[list.LENGTH];intros j A B;lia|reflexivity].
- cbn[list.LENGTH]in Size;pose proof(w2n_lt hp)as Fit.
assert(Small:Yjo 16<dimword 64)by(vm_compute;reflexivity).
assert(Inc:w2n(i+n2w 1)%w=w2n i+1)by(apply Yq;lia).
assert(RoomI:w2n p+w2n i*24+24<=dimword 64)by lia.
destruct(Yhn8(dec_clock s)u hp fp sp p i arr cnt lo hi M Ptr O P I Lst Desc ltac:(lia)Hi RoomI H)as(key&Wk&Kl&Kh).
destruct(YbBa(dec_clock s)_ _ _ _ M Ptr O H)as(next&At&Ord&Grow).
assert(Pu:Ya u(strlit "recs")p)by(unfold Ya;rewrite(QaP.Ybk(strlit "recs")YOV eq_refl _ _ _ H Logic.I);exact P).
assert(Lu:FLOOKUP(locals u)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]))
by(rewrite(QaP.Ybk(strlit "lst")YOV eq_refl _ _ _ H Logic.I);exact Lst).
pose proof(YhS(strlit "i")YOV 1 eq_refl(dec_clock s)i I)as Next;rewrite H in Next.
assert(Sep:forall cell,w2n cell<w2n p+w2n i*24 ->forall off,In off[0;8;16] ->cell<>(Ygp p i 24+n2w off)%w).
{ intros cell L off Off Eq;assert(Sm:off<24)by(destruct Off as[<-|[<-|[<-|[]]]];lia).
pose proof(YbBc p i off RoomI Sm)as B;rewrite<-Eq in B;lia. }
assert(Du:YuF u arr(w2n cnt)lo hi).
{ apply(descriptors_frame(dec_clock s)u arr(w2n cnt)lo hi Desc ltac:(lia)).
intros a A B;apply(YbBU(dec_clock s)u hp fp sp p i a M Ptr O P I);[apply Sep;lia|lia|exact H]. }
destruct(IHHistory next fp sp arr cnt lo hi limit(YQ _(dec_clock s)_ _ H M)Pu Next Lu At Ord Du ltac:(lia)ltac:(lia)Lc Cap ltac:(lia)Below)
as(Tail&Earlier).
rewrite Inc in Tail,Earlier;split.
+intros j A B;cbn[list.LENGTH]in B;destruct(N.eq_dec j(w2n i))as[->|Ne];[|apply Tail;lia].
pose proof(Earlier(w2n i)ltac:(lia))as Ei;rewrite n2w_w2n in Ei.
exists key;rewrite n2w_w2n,Ei;exact(conj Wk(conj Kl Kh)).
+intros j J;rewrite(Earlier j ltac:(lia)).
apply(YbBU(dec_clock s)u hp fp sp p i _ M Ptr O P I);[|rewrite row_cell_number by lia;lia|exact H].
apply Sep;rewrite row_cell_number by lia;lia.
Qed.

Import QbWq Qa7g Qhq Qgs Q3M QfU QU5 QTv Qay QKJ QrC QbD.

 
Theorem Yhn9 {F} (s t:state 64 F)ret hp fp sp src len:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s(strlit "p")src ->Ya s(strlit "len")len ->w2n src+w2n len<=w2n hp ->
evaluate(YbB3,s)=(Some(panSem.Return ret),t) ->
exists p count,ret=panSem.RStruct[ValWord p;ValWord count] /\
YgPu t p(w2n count)(fun k=>w2n src<=w2n k/\w2n k+20<=w2n src+w2n len).
Proof.
intros M P0 O0 Ps Ls Lim E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&slices&mid&last&A&L&Call&Body& ->).
assert(Fn:FLOOKUP Yi YbAz=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in A;unfold Ya in Ps,Ls;rewrite Ps,Ls in A;injection A as<-.
pose proof L as L';unfold lookup_code in L';rewrite(proj1 M),slices_lookup in L';destruct(_&&_)%bool in L';[injection L' as<- <- <-|discriminate L'].
lazymatch type of Call with evaluate(_,?st)=_=>set(c0:=st)in Call end.
assert(Pc:Ya c0(strlit "p")src)by(unfold c0,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Lc:Ya c0(strlit "len")len)by(unfold c0,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ycng c0 mid hp fp sp src len slices M P0 O0 Pc Lc Lim Call)as(n' &Sl&D0).
destruct(YbBF c0 mid _ _ _ _ M P0 O0 Call)as(n& -> &Bnd&Start&At&Ord& (_&_&SlicesLow) &_).
injection Sl as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(C:code bound=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(args&pc' &ls' &sh&array&allocated&last' &Args&Look&Alloc&Tail& ->).
change(extra.OPT_MMAP(eval bound)[Panop Mul[YJ1;panLang.Const(n2w 24)]]=Some args)in Args;cbn[extra.OPT_MMAP eval]in Args;destruct(eval bound YJ1)as[[[count]| |]|]eqn:Cnt;try discriminate Args;injection Args as<-.
assert(Eq:eval bound YJ1=Some(ValWord n))by(unfold bound,YJ1;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Cnt in Eq;injection Eq as<-.
rewrite C in Look;set(p:=Yab hp(n2w(w2n count*16)))in*.
destruct(YAw _ _ _ _(dec_clock bound)allocated p fp sp array C At Ord Look Alloc)as(-> &Room&Ptr&Ok&AllocMem).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&end_& [= <-] &B& ->).
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(Seq access_loop Yb9G,entry)=(Some(panSem.Return ret),end_))in B.
assert(No:@YaMi F(fun _=>False)access_loop)by(intros st fin val Q;exact(YuI access_loop eq_refl _ _ _ Q)).
destruct(Ydq access_loop Yb9G entry end_ ret No B)as(finish&Loop&Done).
assert(P:Ya entry(strlit "recs")p)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Lst:FLOOKUP(locals entry)(strlit "lst")=Some(panSem.RStruct[ValWord hp;ValWord count]))
by(unfold entry,bound;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Hp:heap_at entry(Yab p(count*n2w 24)%w))by(split;[apply Ptr|apply Ok]).
assert(MapB:mapped bound)by exact(YQ _ c0 _ _ Call M).
assert(Map:mapped entry)by exact(YQ _(set_locals ls'(dec_clock bound))_ _ Alloc MapB).
assert(Ne:eval entry YJ1=Some(ValWord count))by(unfold YJ1 in*;unfold entry;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cnt).
destruct(YbB2 entry finish _ _ _ Map P I Hp count Ne(N.le_0_l _)Loop)as(ws&q&Rows&_&_&Length).
assert(Size:w2n(count*n2w 24)%w=w2n count*24).
{ unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(w2n count*24<18446744073709551616);change(w2n count<=1944059872)in Bnd;lia. }
rewrite Size in Room.
assert(De:YuF entry hp(w2n count)(w2n src)(w2n src+w2n len)).
{ unfold YuF,descriptor in*;change(memory entry)with(memory allocated);rewrite AllocMem;exact D0. }
pose proof(w2n_lt(Yab p(count*n2w 24)%w))as Fit.
destruct(decoded_rows_keys _ _ _ _ _ Rows _ _ _ hp count(w2n src)(w2n src+w2n len)(w2n count)Map P I Lst Ptr Ok De ltac:(lia)
ltac:(rewrite Length;cbn;lia)ltac:(lia)Bnd ltac:(lia)ltac:(lia))as(Keys&_).
assert(Mem:Yy end_=Yy finish).
{ rewrite evaluate_eqn in Done;cbn[Yb9G evaluate_body]in Done;destruct(eval finish _)in Done;[|discriminate Done];destruct(_<=? _)in Done;[injection Done as _<-;reflexivity|discriminate Done]. }
pose proof(YtR _ _ _ _ Done)as V.
assert(Pf:Ya finish(strlit "recs")p)by(unfold Ya;rewrite(QaP.Ybk(strlit "recs")access_loop eq_refl _ _ _ Loop Logic.I);exact P).
assert(Nf:eval finish YJ1=Some(ValWord count)).
{ unfold YJ1 in*;cbn[eval]in Cnt|- *;rewrite(QaP.Ybk(strlit "lst")access_loop eq_refl _ _ _ Loop Logic.I);unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cnt. }
cbn[Yb9G eval extra.OPT_MMAP]in V;fold(eval finish YJ1)in V;rewrite Pf,Nf in V;injection V as<-.
exists p,count;split;[reflexivity|].
change(w2n(n2w 0:word 64))with 0 in Keys,Length.
intros j J;destruct(Keys j ltac:(lia)ltac:(lia))as(k&W&K).
exists k;split;[|exact K].
change(memory end_(Ygp p(n2w j)24)=panSem.Word k);rewrite(f_equal fst Mem:memory end_=memory finish).
rewrite<-(proj1 WORD_ADD_0(Ygp p(n2w j)24));exact W.
Qed.
End QcFB.

Module QcFC.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Q8y QmJ Qa7i Qa0a Qwl QaWG QbIc Qav QcFA.

Lemma descriptors_frame {F}(s t:state 64 F)arr cnt lo hi:
YuF s arr cnt lo hi ->w2n arr+cnt*16<dimword 64 ->
(forall a,w2n arr<=w2n a ->w2n a+8<=w2n arr+cnt*16 ->memory t a=memory s a) ->YuF t arr cnt lo hi.
Proof.
intros D Fit Keep j J;destruct(D j J)as(p0&n0& (Pd&Nd) &R);exists p0,n0;split;[|exact R].
destruct(Yzs arr j 8)as(A0&A8).
assert(W0:w2n(Yoc arr(n2w j))=w2n arr+j*16)by(rewrite A0;apply Yq;lia).
assert(W8:w2n(Yoc arr(n2w j)+n2w 8)%w=w2n arr+(j*16+8))by(rewrite A8;apply Yq;lia).
split;[rewrite Keep by lia;exact Pd|rewrite Keep by lia;exact Nd].
Qed.

Lemma row_cell_number p j:w2n p+j*24+24<=dimword 64 ->w2n(Ygp p(n2w j)24+n2w 0)%w=w2n p+j*24.
Proof.
intro Room;assert(Jw:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w;apply N.mod_small;lia).
pose proof(YbBc p(n2w j)0 ltac:(rewrite Jw;lia)ltac:(lia))as B;rewrite Jw in B;lia.
Qed.

Theorem decoded_rows_keys {F} p(s t:state 64 F)i ws:
decoded_rows p s i ws t ->forall hp fp sp arr cnt lo hi limit,
mapped s ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->
FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->
YaL s hp fp sp ->YbI hp fp sp ->
YuF s arr(w2n cnt)lo hi ->hi<=w2n hp ->
w2n i+list.LENGTH ws<=limit ->limit<=w2n cnt ->limit<=Yjo 16 ->w2n p+limit*24<=w2n hp ->
w2n arr+w2n cnt*16<=w2n p ->
(forall j,w2n i<=j ->j<w2n i+list.LENGTH ws ->exists k,memory t(Ygp p(n2w j)24+n2w 0)%w=panSem.Word k/\lo<=w2n k/\w2n k+20<=hi) /\
(forall j,j<w2n i ->memory t(Ygp p(n2w j)24+n2w 0)%w=memory s(Ygp p(n2w j)24+n2w 0)%w).
Proof.
intro History;induction History;intros hp fp sp arr cnt lo hi limit M P I Lst Ptr O Desc Hi Size Lc Cap Region Below.
- split;[cbn[list.LENGTH];intros j A B;lia|reflexivity].
- cbn[list.LENGTH]in Size;pose proof(w2n_lt hp)as Fit.
assert(Small:Yjo 16<dimword 64)by(vm_compute;reflexivity).
assert(Inc:w2n(i+n2w 1)%w=w2n i+1)by(apply Yq;lia).
assert(RoomI:w2n p+w2n i*24+24<=dimword 64)by lia.
destruct(Yhn8(dec_clock s)u hp fp sp p i arr cnt lo hi M Ptr O P I Lst Desc ltac:(lia)Hi RoomI H)as(key&Wk&Kl&Kh).
destruct(YbBa(dec_clock s)_ _ _ _ M Ptr O H)as(next&At&Ord&Grow).
assert(Pu:Ya u(strlit "recs")p)by(unfold Ya;rewrite(QaP.Ybk(strlit "recs")YOV eq_refl _ _ _ H Logic.I);exact P).
assert(Lu:FLOOKUP(locals u)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]))
by(rewrite(QaP.Ybk(strlit "lst")YOV eq_refl _ _ _ H Logic.I);exact Lst).
pose proof(YhS(strlit "i")YOV 1 eq_refl(dec_clock s)i I)as Next;rewrite H in Next.
assert(Sep:forall cell,w2n cell<w2n p+w2n i*24 ->forall off,In off[0;8;16] ->cell<>(Ygp p i 24+n2w off)%w).
{ intros cell L off Off Eq;assert(Sm:off<24)by(destruct Off as[<-|[<-|[<-|[]]]];lia).
pose proof(YbBc p i off RoomI Sm)as B;rewrite<-Eq in B;lia. }
assert(Du:YuF u arr(w2n cnt)lo hi).
{ apply(descriptors_frame(dec_clock s)u arr(w2n cnt)lo hi Desc ltac:(lia)).
intros a A B;apply(YbBU(dec_clock s)u hp fp sp p i a M Ptr O P I);[apply Sep;lia|lia|exact H]. }
destruct(IHHistory next fp sp arr cnt lo hi limit(YQ _(dec_clock s)_ _ H M)Pu Next Lu At Ord Du ltac:(lia)ltac:(lia)Lc Cap ltac:(lia)Below)
as(Tail&Earlier).
rewrite Inc in Tail,Earlier;split.
+intros j A B;cbn[list.LENGTH]in B;destruct(N.eq_dec j(w2n i))as[->|Ne];[|apply Tail;lia].
pose proof(Earlier(w2n i)ltac:(lia))as Ei;rewrite n2w_w2n in Ei.
exists key;rewrite n2w_w2n,Ei;exact(conj Wk(conj Kl Kh)).
+intros j J;rewrite(Earlier j ltac:(lia)).
apply(YbBU(dec_clock s)u hp fp sp p i _ M Ptr O P I);[|rewrite row_cell_number by lia;lia|exact H].
apply Sep;rewrite row_cell_number by lia;lia.
Qed.

Import QbWq Qa7g Qhq Qgs Q3M QfU QU5 QTv Qay QKJ QrC QbD QcFB QbIc Q71 QbWz.

 
Lemma YhnA {F}(s t:state 64 F)arr idx p n hi ret:
mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")idx ->
descriptor s arr idx p n ->w2n p+w2n n<=hi ->hi<dimword 64 ->
evaluate(Yh guestFn_tx_list_item,s)=(Some(panSem.Return ret),t) ->
exists a m,ret=panSem.RStruct[ValWord a;ValWord m] /\w2n p<=w2n a/\w2n a+w2n m<=hi.
Proof.
intros M A I(P&N)Fit High Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&fin&Args&Look&Call&Body& ->).
change(extra.OPT_MMAP(eval s)[panLang.Load One(indexed_address(strlit "arr")(strlit "i")16);panLang.Load One YflH]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(indexed_address(strlit "arr")(strlit "i")16)))as[v|]eqn:R in Args;[|discriminate Args].
destruct(eval s(panLang.Load One YflH))as[w|]eqn:S in Args;[injection Args as<-|discriminate Args].
destruct(Yg0 _ _ _ R)as(a& ->);destruct(Yg0 _ _ _ S)as(b& ->).
pose proof(Ymk _ _ _ _(Yus s _ _ _ _ 16 A I)R)as W;change(memory s(Yoc arr idx)=panSem.Word a)in W;rewrite P in W;injection W as<-.
pose proof(Ymk _ _ _ _(YflI s arr idx A I)S)as W;rewrite N in W;injection W as<-.
rewrite(proj1 M)in Look;destruct(YaAp p n val hi(YaAo p n pc ls rt(dec_clock s)z val M Look Call)Fit High)
as(flag&addr&size&total& -> &Low&Size&Pos&End&Range).
destruct(YLZ _ _ _ _ _ _ _ Body)as(_&Done).
lazymatch type of Done with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(It:FLOOKUP(locals en)(strlit "it")=Some(panSem.RStruct[ValWord flag;ValWord addr;ValWord size;ValWord total]))
by(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YtR _ _ _ _ Done)as V;cbn[eval extra.OPT_MMAP]in V;rewrite It in V;cbn in V;injection V as<-.
exists addr,size;split;[reflexivity|split;lia].
Qed.

Lemma YhnB:FLOOKUP Yi(strlit "tx_list_item")=Some([(strlit "arr",One);(strlit "i",One)],(Yh guestFn_tx_list_item,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma YhnC:FLOOKUP Yi(strlit "decode_access_list")=Some([(strlit "p",One);(strlit "len",One)],(YbB3,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.

 
Theorem YhnD {F}(s t:state 64 F)hp fp sp tx arr kk cnt lo hi:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->Ya s(strlit "tx")tx ->w2n tx+400<=w2n hp ->
Ya s(strlit "arr")arr ->Ya s(strlit "k")kk ->YuF s arr cnt lo hi ->w2n kk<cnt ->hi<=w2n hp ->
evaluate(YbCA,s)=(None,t) ->
exists p count,Yj t tx 208=panSem.Word p/\Yj t tx 216=panSem.Word count/\
YgPu t p(w2n count)(fun k=>lo<=w2n k/\w2n k+20<=hi).
Proof.
intros M Ptr O Tx Before A K Desc Kc Hi E.
pose proof(w2n_lt hp)as Hfit.
destruct(Yhk _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&ret&mid&last&Args&L&Call&Body& ->).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A,K;rewrite A,K in Args;injection Args as<-.
rewrite(proj1 M)in L;pose proof L as L';unfold lookup_code in L';rewrite YhnB in L';destruct(_&&_)%bool in L';[injection L' as<- <- <-|discriminate L'].
lazymatch type of Call with evaluate(_,?st)=_=>set(c1:=st)in Call end.
assert(Ac:Ya c1(strlit "arr")arr)by(unfold c1,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ic:Ya c1(strlit "i")kk)by(unfold c1,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Desc(w2n kk)Kc)as(p0&n0&Dd&L0&_&S0);rewrite n2w_w2n in Dd.
destruct(YhnA c1 mid arr kk p0 n0 hi ret M Ac Ic Dd S0 ltac:(lia)Call)as(a&m& -> &Pa&Am).
assert(Low0:w2n(n2w 0:word 64)+8<=w2n hp)by(change(8<=w2n hp);pose proof(proj1 O)as H;unfold sourceBase in H;lia).
destruct(YbBR(strlit "tx_list_item")_ _ _ _ c1 mid _(n2w 0)ltac:(vm_compute;reflexivity)L M Call _ _ _ Ptr O Low0)as(n1&P1&O1&G1&_).
pose proof(YQ _ _ _ _ Call M)as M1.
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in Body end.
destruct(Yhk _ _ _ _ _ _ _ Body)as(vs2&pc2&ls2&sh2&ret2&mid2&last2&Args2&L2&Call2&Body2& ->).
assert(Al:FLOOKUP(locals bound)(strlit "al")=Some(panSem.RStruct[ValWord a;ValWord m]))
by(unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[extra.OPT_MMAP eval]in Args2;rewrite Al in Args2;cbn in Args2;injection Args2 as<-.
rewrite(proj1 M1:code bound=Yi)in L2;pose proof L2 as L2';unfold lookup_code in L2';rewrite YhnC in L2';destruct(_&&_)%bool in L2';[injection L2' as<- <- <-|discriminate L2'].
lazymatch type of Call2 with evaluate(_,?st)=_=>set(c2:=st)in Call2 end.
assert(Pc:Ya c2(strlit "p")a)by(unfold c2,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Lc:Ya c2(strlit "len")m)by(unfold c2,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Yhn9 c2 mid2 ret2 n1 fp sp a m M1 P1 O1 Pc Lc ltac:(lia)Call2)as(p&count& -> &Keys).
destruct(YbBs c2 mid2 _ n1 fp sp M1 P1 O1 Call2)as(p' &count' &ws&Eq&_&_&_& (next&_&_& (Hp1&_) &Rows)).
injection Eq as<- <-.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(bound2:=st)in Body2 end.
assert(Tb:Ya bound2(strlit "tx")tx)by(unfold bound2,bound,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tx).
assert(Pair:FLOOKUP(locals bound2)(strlit "acc")=Some(panSem.RStruct[ValWord p;ValWord count]))
by(unfold bound2;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbCD bound2 last2 tx p count Tb Pair Body2)as(Base&Count&_&Clean).
exists p,count;split;[exact Base|split;[exact Count|]].
intros j J;destruct(Keys j J)as(k&W&Kb);exists k;split;[|lia].
assert(Jw:w2n(n2w j:word 64)<w2n count)by(rewrite w2n_n2w,N.mod_small;[exact J|pose proof(w2n_lt count);lia]).
destruct(Rows _ Jw)as(Rl&Rh).
pose proof(YgQP p(n2w j)ltac:(pose proof(proj1 O1)as H;unfold sourceBase in H;lia))as RS.
assert(T208:w2n(tx+n2w 208)%w=w2n tx+208)by(apply Yq;lia).
assert(T216:w2n(tx+n2w 216)%w=w2n tx+216)by(apply Yq;lia).
change(memory last2(Ygp p(n2w j)24)=panSem.Word k).
rewrite Clean;[exact W|intro X;rewrite X in RS;lia|intro X;rewrite X in RS;lia].
Qed.
End QcFC.

Module QcFD.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 Qae Qaw QcS Qg7 Qa3 QbK Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Q71.
Import Qa3B QdI Qgv Qo0 Qbc Qhm ProtectedGlobal QaP QU QdY.
Import QaXK Q6s Qa7k QbX QaXM QaXL QaXN QbWq QbX0 QcFC QbWz Qwl.

 
Lemma YhnE {F}(post last:state 64 F)ret tx tag next fp sp cell:
mapped post ->Ya post(strlit "tx")tx ->Ya post(strlit "t")tag ->YaL post next fp sp ->YbI next fp sp ->
w2n cell+8<=w2n next ->(forall d,224<=d<384 ->cell<>(tx+n2w d)%w) ->
evaluate(after_access,post)=(Some(panSem.Return ret),last) ->memory last cell=memory post cell.
Proof.
intros M Tx Tag Ptr O Low Out Run.
rewrite following_access in Run;destruct(YaD Y0A _ _ _ _ eq_refl Run)as(b&Blob&Tail).
assert(Tb:Ya b(strlit "tx")tx)by(unfold Ya;rewrite(QaP.Ybk(strlit "tx")Y0A eq_refl _ _ _ Blob Logic.I);exact Tx).
assert(Tagb:Ya b(strlit "t")tag)by(unfold Ya;rewrite(QaP.Ybk(strlit "t")Y0A eq_refl _ _ _ Blob Logic.I);exact Tag).
assert(Kb:exists q,YaL b q fp sp/\YbI q fp sp/\w2n next<=w2n q/\memory b cell=memory post cell).
{ destruct(classical_dec(tag=n2w 3))as[->|Other].
- exact(YcrL post b cell tx M Tx Tag ltac:(intros d D;apply Out;lia)Blob next fp sp Ptr O Low).
- assert(SkipB:evaluate(Y0A,post)=(None,post))by(apply(YcrI post tag(n2w 3));assumption);rewrite SkipB in Blob;injection Blob as<-.
exists next;split;[exact Ptr|split;[exact O|split;[lia|reflexivity]]]. }
destruct Kb as(q&Q&Oq&Gq&Mb).
pose proof(YQ _ _ _ _ Blob M)as Mb'.
destruct(YaD Y15 _ _ _ _ eq_refl Tail)as(z&Auth&Done).
assert(Tz:Ya z(strlit "tx")tx)by(unfold Ya;rewrite(QaP.Ybk(strlit "tx")Y15 eq_refl _ _ _ Auth Logic.I);exact Tb).
assert(Mz:memory z cell=memory b cell).
{ destruct(classical_dec(tag=n2w 4))as[->|Other].
- destruct(YbCW b z cell tx Mb' Tb Tagb ltac:(apply Out;lia)ltac:(apply Out;lia)Auth q fp sp Q Oq ltac:(lia))as(_&_&_&_&E);exact E.
- assert(SkipA:evaluate(Y15,b)=(None,b))by(apply(YcrI b tag(n2w 4));assumption);rewrite SkipA in Auth;injection Auth as<-;reflexivity. }
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Auth)(proj1 Mb'))as Cz.
destruct(YbC5 z last tx ret cell ltac:(intros d D;apply Out;lia)Cz Tz Done)as(_&Ml).
rewrite Ml,Mz,Mb;reflexivity.
Qed.

 
Theorem YhnF {F}(pre post last:state 64 F)ret hp fp sp tx tag arr kk cnt lo hi:
mapped pre ->YaL pre hp fp sp ->YbI hp fp sp ->
Ya pre(strlit "tx")tx ->Ya pre(strlit "t")tag ->tag<>n2w 0 ->w2n tx+400<=w2n hp ->
Ya pre(strlit "arr")arr ->Ya pre(strlit "k")kk ->YuF pre arr cnt lo hi ->w2n kk<cnt ->hi<=w2n hp ->
evaluate(YJn,pre)=(None,post) ->evaluate(after_access,post)=(Some(panSem.Return ret),last) ->
ret=ValWord tx/\YgQR last tx(fun k=>lo<=w2n k/\w2n k+20<=hi).
Proof.
intros M P O Tx Tag Typed Size A K Desc Kc Hi Arm Run.
destruct(YcrO pre post last ret hp fp sp tx tag M P O Tx Tag Typed Size Arm Run)as(Val&Widths).
split;[exact Val|split;[exact Widths|]].
pose proof(YcrH _ _ _ _ _ _ _ M P O Tx Tag Typed Size Arm)as Table.
pose proof Arm as Arm';unfold YJn in Arm';rewrite evaluate_eqn in Arm';cbn[evaluate_body eval]in Arm';rewrite Tag in Arm'.
cbn[ValWord asm.word_cmp]in Arm';rewrite(bool_decide_eq_false_2 _ Typed)in Arm'.
change(evaluate(YbCA,pre)=(None,post))in Arm'.
destruct(YhnD pre post hp fp sp tx arr kk cnt lo hi M P O Tx Size A K Desc Kc Hi Arm')as(p&count&B&C&Keys).
destruct Table as(p0&n0&ws0&B0&N0&_&_&_& (next&Ptr&Ord& (Start&Pn) &Region)).
rewrite B in B0;injection B0 as<-;rewrite C in N0;injection N0 as<-.
pose proof(YQ _ _ _ _ Arm M)as Mp.
assert(Tp:Ya post(strlit "tx")tx)by(unfold Ya;rewrite(QaP.Ybk(strlit "tx")YJn eq_refl _ _ _ Arm Logic.I);exact Tx).
assert(Tagp:Ya post(strlit "t")tag)by(unfold Ya;rewrite(QaP.Ybk(strlit "t")YJn eq_refl _ _ _ Arm Logic.I);exact Tag).
pose proof(w2n_lt next)as Nfit;pose proof(w2n_lt hp)as Hfit.
assert(Keep:forall cell,w2n tx+384<=w2n cell ->w2n cell+8<=w2n next ->memory last cell=memory post cell).
{ intros cell L1 L2;apply(YhnE post last ret tx tag next fp sp cell Mp Tp Tagp Ptr Ord L2);[|exact Run].
intros d D Eq;rewrite Eq in L1;rewrite Yq in L1 by lia;lia. }
assert(Hd:forall d,d=208 \/d=216 ->Yj last tx d=Yj post tx d).
{ intros d D;unfold Yj;assert(Dd:d<224)by lia.
apply(YhnE post last ret tx tag next fp sp _ Mp Tp Tagp Ptr Ord);[rewrite Yq by lia;lia| |exact Run].
intros d' D' Eq;assert(X:w2n(tx+n2w d)%w=w2n(tx+n2w d')%w)by(rewrite Eq;reflexivity).
rewrite !Yq in X by lia;lia. }
intros p' n' Bp Bn;rewrite Hd in Bp,Bn by auto;rewrite B in Bp;injection Bp as<-;rewrite C in Bn;injection Bn as<-.
intros j J;destruct(Keys j J)as(k&W&Kb);exists k;split;[|exact Kb].
assert(Jw:w2n(n2w j:word 64)<w2n count)by(rewrite w2n_n2w,N.mod_small;[exact J|pose proof(w2n_lt count);lia]).
destruct(Region _ Jw)as(Rl&Rh).
pose proof(YgQP p(n2w j)ltac:(pose proof(proj1 O)as H;unfold sourceBase in H;lia))as RS.
rewrite Keep by lia;exact W.
Qed.
End QcFD.

Module QcFE.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 Qae Qaw QcS Qg7 Qa3 QbK Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Q71.
Import Qa3B QdI Qgv Qo0 Qbc Qhm ProtectedGlobal QaP QU QdY.
Import QaXK Q6s Qa7k QbX QaXM QaXL QaXN QmP QaXO.

Import QbX0 QPk Qmo QaY QkH Qpl Qri Qwl.
Local Opaque Yi.

Import QbWq QaXK.
Theorem YhnG {F}(pre post last:state 64 F)rv tx hp fp sp(P:word 64->Prop):
mapped pre ->YaL pre hp fp sp ->YbI hp fp sp ->w2n tx+400<=w2n hp ->
Ya pre(strlit "tx")tx ->Ya pre(strlit "t")(n2w 0) ->
Yj pre tx 208=panSem.Word(n2w 0) ->Yj pre tx 216=panSem.Word(n2w 0) ->
evaluate(YJn,pre)=(None,post) ->evaluate(after_access,post)=(Some(panSem.Return rv),last) ->
rv=ValWord tx/\YgQR last tx P.
Proof.
intros M A O Room Tx Tag Base Count Arm Run.
assert(Skip:evaluate(YJn,pre)=(None,pre)).
{ unfold YJn;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite Tag.
change(evaluate(panLang.Skip,pre)=(None,pre));rewrite evaluate_eqn;reflexivity. }
rewrite Skip in Arm;injection Arm as<-;rewrite following_access in Run.
destruct(YaD Y0A _ _ _ _ eq_refl Run)as(b&Blob&Tail).
assert(S3:evaluate(Y0A,pre)=(None,pre))by(apply(YcrI pre(n2w 0)(n2w 3));[exact Tag|discriminate]);rewrite S3 in Blob;injection Blob as<-.
destruct(YaD Y15 _ _ _ _ eq_refl Tail)as(z&Auth&Done).
assert(S4:evaluate(Y15,pre)=(None,pre))by(apply(YcrI pre(n2w 0)(n2w 4));[exact Tag|discriminate]);rewrite S4 in Auth;injection Auth as<-.
assert(Keep:forall k,k<288 ->rv=ValWord tx/\Yj last tx k=Yj pre tx k).
{ intros k K;refine(YbC5 pre last tx rv(tx+n2w k)%w _(proj1 M)Tx Done).
Unshelve. intros d D E;apply(proj1(Ydn tx k d ltac:(change(k<18446744073709551616);lia)ltac:(change(d<18446744073709551616);lia)))in E;lia. }
destruct(Keep 208 ltac:(lia))as(R&B);destruct(Keep 216 ltac:(lia))as(_&Nn);rewrite Base in B;rewrite Count in Nn.
split;[exact R|split].
- exists(n2w 0),(n2w 0),[];split;[exact B|split;[exact Nn|split;[reflexivity|split;[exact(N.le_0_l _)|split;[exact Logic.I|]]]]].
split;[|intros j J;change(w2n j<0)in J;lia].
exists hp,fp,sp;split;[unfold YaL;rewrite(YbCY _ _ _ _(proj1 M)Tx Done);exact A|].
split;[exact O|split;[exact Room|intros j J;change(w2n j<0)in J;lia]].
- intros p n _ C;rewrite Nn in C;injection C as<-;intros j J;change(j<0)in J;lia.
Qed.
End QcFE.

Module QcFF.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qa0b Qwl QaWG QlW QaP Qb3A Q2y QcF9 Qb3B QcFB QcFD QbX0 QcFC QoO Qch QaXL QaXN QaXO.

Example after_slices_shape:exists sh er ea rest2,YL1=
Dec(strlit "arr")sh(RField 0(Var Local(strlit "lst")))
(Seq(If(Cmp asm.NotEqual(RField 1(Var Local(strlit "lst")))(Var Local(strlit "nfields")))(Raise er ea)panLang.Skip)rest2) /\
spine_framed(strlit "arr")YbCB(Seq(If(Cmp asm.NotEqual(RField 1(Var Local(strlit "lst")))(Var Local(strlit "nfields")))(Raise er ea)panLang.Skip)rest2)=true.
Proof. do 4 eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Example k_range:pvrange(strlit "k")YbCB YL1 0 18446744073709551615=Some(6,8).
Proof. vm_compute;reflexivity. Qed.
Example after_slices_keys:prefix_target YbCB[strlit "tx"]YL1=Some(Seq YJn after_access).
Proof. reflexivity. Qed.
Example decoder_small:decls_good small YAp=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YhnH {F} g eid arg(s t:state 64 F):evaluate(If g(Raise eid arg)panLang.Skip,s)=(None,t) ->eval s g=Some(ValWord(n2w 0)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|fs|nm fs]|];try discriminate E;destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
- apply bool_decide_spec in Z;subst;reflexivity.
- rewrite(evaluate_eqn(Raise _ _))in E;cbn[evaluate_body]in E.
destruct(FLOOKUP _ _),(eval s arg);try discriminate E;destruct(_&&_)%bool;discriminate E.
Qed.

 
Lemma YhnI {F}(pre post:state 64 F)tag:mapped pre ->Ya pre(strlit "t")tag ->tag<>n2w 0 ->
evaluate(YJn,pre)=(None,post) ->exists kk,Ya pre(strlit "k")kk.
Proof.
intros M Tag Nz Arm;unfold YJn in Arm;rewrite evaluate_eqn in Arm;cbn[evaluate_body eval]in Arm;rewrite Tag in Arm.
cbn[ValWord asm.word_cmp]in Arm;rewrite(bool_decide_eq_false_2 _ Nz)in Arm.
change(evaluate(YbCA,pre)=(None,post))in Arm.
destruct(Yhk _ _ _ _ _ _ _ Arm)as(vs&pc&ls&sh&ret&mid&last&Args&L&_).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals pre)(strlit "arr"))as[va|];[|discriminate Args].
destruct(FLOOKUP(locals pre)(strlit "k"))as[vk|]eqn:K;[|discriminate Args];injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),YhnB in L.
destruct(_&&_)%bool eqn:B in L;[|discriminate L].
apply andb_true_iff in B as(_&B);apply bool_decide_spec in B.
inversion B as[|? ? ? ? _ R1];subst;inversion R1 as[|? ? ? ? Sk _];subst.
cbn in Sk;destruct(Ye9 vk(eq_sym Sk))as(kk& ->);exists kk;exact K.
Qed.

 
Import QcFE QbIp.
Theorem YhnJ {F}(s t:state 64 F)rv hp0 fp0 sp0 src n:
mapped s ->YaL s hp0 fp0 sp0 ->YbI hp0 fp0 sp0 ->YtJ small s ->
Ya s(strlit "p")src ->Ya s(strlit "len")n ->w2n src+w2n n<=w2n hp0 ->
evaluate(YAp,s)=(Some(panSem.Return rv),t) ->
exists(pre post last:state 64 F)tx hp fp sp,(forall off,off=208 \/off=216 ->Yj pre tx off=panSem.Word(n2w 0)) /\reached YAp s YJn pre/\mapped pre/\
Ya pre(strlit "tx")tx/\YaL pre hp fp sp/\YbI hp fp sp/\w2n tx+400<=w2n hp/\
evaluate(YJn,pre)=(None,post) /\evaluate(after_access,post)=(Some(panSem.Return rv),last) /\
Yy t=Yy last/\
exists arr(cnt:word 64),Ya pre(strlit "arr")arr/\YuF pre arr(w2n cnt)(w2n src)(w2n src+w2n n) /\
w2n src+w2n n<=w2n hp/\9<=w2n cnt/\(forall kk,Ya pre(strlit "k")kk ->w2n kk<w2n cnt).
Proof.
intros M P0 O0 W0 Ps Ls Room E.
destruct(Yhn1 s t rv hp0 fp0 sp0 src n M P0 O0 Ps Ls Room E)
as(second&last&tx&h&cnt&fp&sp&Zero&R3&Body&Mem&M2&Tx&TxRoom&Lst&D&SrcH&P2&O2&SliceRoom&NF).
set(hp:=Yab h(n2w(w2n cnt*16)))in*.
pose proof(w2n_lt hp)as Hfit.
destruct(YgF _ _ _ _ after_slices_keys _ _ _ _ _ R3 Body)as(pre&last' &Path3&R&Slots3&End).
destruct(YcM2 small YepH YAp s YL1 second(proj1 M)decoder_small W0 R3)as(W2&_).
destruct(YfH _ _ _ _ _ Path3)as(z&Run&Same).
destruct(YepX second z tx hp fp sp M2 W2 P2 O2 Tx ltac:(lia)Run)as(Pz&Keep).
assert(Pp:YaL pre hp fp sp)by(unfold YaL in*;rewrite<-(f_equal snd Same:globals z=globals pre);exact Pz).
assert(Kp:forall a,w2n tx+400<=w2n a ->w2n a+8<=w2n hp ->memory pre a=memory second a)
by(intros a L1 L2;rewrite<-(f_equal fst Same:memory z=memory pre);exact(Keep a L1 L2)).
assert(Mp:mapped pre)by(split;[rewrite(Yll _ _ _ _ R);apply M|rewrite(YbD _ _ _ _ R);apply M]).
assert(Tp:Ya pre(strlit "tx")tx)by(unfold Ya;rewrite(Slots3 _(or_introl eq_refl));exact Tx).
 
destruct after_slices_shape as(sh&er&ea&rest2&Sh&Fa).
pose proof Path3 as Q;rewrite Sh in Q.
destruct(path_dec _ _ _ _ _ _ _ _ Q eq_refl)as(va&Eva&Q1).
cbn[eval]in Eva;rewrite Lst in Eva;cbn in Eva;injection Eva as<-.
pose proof(YfZJ _ _ _ _ _ _ Q1 Fa)as Ap.
assert(Arr:Ya pre(strlit "arr")h)by(unfold Ya;rewrite Ap;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(path_seq _ _ _ _ _ _ Q1 eq_refl)as(x2&G&_).
pose proof(YhnH _ _ _ _ _ G)as G0.
cbn[eval]in G0;cbn[set_var set_locals locals]in G0;rewrite !FLOOKUP_UPDATE in G0;cbn in G0;rewrite Lst in G0;cbn in G0.
destruct(FLOOKUP(locals second)(strlit "nfields"))as[[[nf]| |]|]eqn:Nf in G0;try discriminate G0.
cbn[ValWord asm.word_cmp]in G0.
assert(Cn:cnt=nf).
{ destruct(decide(cnt=nf))as[Eq|Ne];[exact Eq|].
change(Some(ValWord(if negb(bool_decide(cnt=nf))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G0.
destruct(bool_decide(cnt=nf))eqn:Z in G0;[apply bool_decide_spec in Z;contradiction|injection G0 as G0;vm_compute in G0;discriminate G0]. }
subst nf;pose proof(NF cnt Nf)as Cr.
pose proof(YfZI(strlit "k")_ _ _ _ _ Path3 0 18446744073709551615 6 8 k_range
ltac:(intros w _;pose proof(w2n_lt w);change(dimword 64)with 18446744073709551616 in*;lia))as Kr.
 
assert(Dp:YuF pre h(w2n cnt)(w2n src)(w2n src+w2n n)).
{ apply(descriptors_frame second pre h(w2n cnt)_ _ D ltac:(lia)).
intros a A1 A2;apply Kp;lia. }
destruct(Yrs _ _ _ _ _ Path3 _ _ End)as(e3&E3&MG3);rewrite Body in E3;injection E3 as<-.
destruct(YaD YJn after_access pre last' rv eq_refl End)as(post&Arm&Rest).
exists pre,post,last',tx,hp,fp,sp;split.
{ intros off Qoff;unfold Yj;rewrite<-(f_equal fst Same:memory z=memory pre).
destruct(Yflj second z tx hp fp sp M2 P2 O2 Tx ltac:(intros xx shape0 Bad;discriminate)ltac:(lia)Run)as(_&W).
rewrite(W(tx+n2w off)%w);[exact(Zero off Qoff)| |];rewrite Yq by lia;lia. }
split;[eapply reached_child;[exact R|apply seq_left_run]|].
split;[exact Mp|split;[exact Tp|split;[exact Pp|split;[exact O2|split;[lia|split;[exact Arm|split;[exact Rest|split;[exact(eq_trans Mem MG3)|]]]]]]]].
exists h,cnt;split;[exact Arr|split;[exact Dp|split;[lia|split;[lia|]]]].
intros kk K;pose proof(Kr kk K);lia.
Qed.




 


Theorem YhnK {F}(s t:state 64 F)rv hp0 fp0 sp0 src n:
mapped s ->YaL s hp0 fp0 sp0 ->YbI hp0 fp0 sp0 ->YtJ small s ->
Ya s(strlit "p")src ->Ya s(strlit "len")n ->w2n src+w2n n<=w2n hp0 ->
evaluate(YAp,s)=(Some(panSem.Return rv),t) ->
exists tx,rv=ValWord tx/\YgQR t tx(fun k=>w2n src<=w2n k/\w2n k+20<=w2n src+w2n n).
Proof.
intros M P0 O0 W0 Ps Ls Room E.
destruct(YhnJ s t rv hp0 fp0 sp0 src n M P0 O0 W0 Ps Ls Room E)
as(pre&post&last&tx&hp&fp&sp&Zero&R&Mp&Tx&P&O&Before&Arm&Tail&Mem&arr&cnt&Ar&D&Hi&_&Kc).
destruct(YcrP _ _ Arm)as(tag&Tag);exists tx.
assert(K:rv=ValWord tx/\YgQR last tx(fun k=>w2n src<=w2n k/\w2n k+20<=w2n src+w2n n)).
{ destruct(classical_dec(tag=n2w 0))as[->|Nonzero].
- exact(YhnG pre post last rv tx hp fp sp _ Mp P O Before Tx Tag(Zero 208(or_introl eq_refl))(Zero 216(or_intror eq_refl))Arm Tail).
- destruct(YhnI pre post tag Mp Tag Nonzero Arm)as(kk&Id).
exact(YhnF pre post last rv hp fp sp tx tag arr kk(w2n cnt)(w2n src)(w2n src+w2n n)Mp P O Tx Tag Nonzero Before Ar Id D(Kc kk Id)Hi Arm Tail). }
split;[exact(proj1 K)|exact(YgQT _ _ _ _ Mem(proj2 K))].
Qed.
End QcFF.

Module QcFG.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qa0b Qwl QaWG QlW QaP Qb3A Q2y QcF9 Qb3B QcFB QcFD QbX0 QcFC QoO Qch QaXL QaXN QaXO QcFF Qb0.

 
Theorem YhnL {F}(s t:state 64 F)rv src n:
mapped s ->Ya s(strlit "p")src ->Ya s(strlit "len")n ->evaluate(Ynk,s)=(Some(panSem.Return rv),t) ->
exists(entry finish:state 64 F),evaluate(YAp,entry)=(Some(panSem.Return rv),finish) /\
mapped entry/\Yy entry=Yy s/\Yy t=Yy finish/\
Ya entry(strlit "p")src/\Ya entry(strlit "len")n/\YtJ small entry.
Proof.
intros M Ps Ls Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(tx0&u&_&R& ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(rc&z&_&T& ->).
lazymatch type of T with evaluate(_,?st)=_=>set(caller:=st)in*end.
rewrite evaluate_eqn in T;cbn[evaluate_body]in T;rewrite fix_clock_evaluate in T.
rewrite(evaluate_eqn(panLang.Call _ _ _))in T;cbn[evaluate_body]in T.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate T].
assert(C:code caller=Yi)by apply M.
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate T].
destruct(clock caller=?0);[discriminate T|];rewrite fix_clock_evaluate in T.
assert(Fn:FLOOKUP Yi(strlit "decode_transaction_rlp")=Some([(strlit "p",One);(strlit "len",One)],(YAp,One)))by(vm_compute;reflexivity).
pose proof L as L';unfold lookup_code in L';rewrite C,Fn in L';destruct(_&&_)%bool in L';[injection L' as<- <- <-|discriminate L'].
pose proof(YcLz small YepH caller _ _ _ _ _ C L)as(Gl&_).
assert(Av:vs=[ValWord src;ValWord n]).
{ cbn[OPT_MMAP eval]in Args;unfold caller,Ya in*;cbn[set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE in Args;cbn in Args;rewrite Ps,Ls in Args;injection Args as<-;reflexivity. }
subst vs.
destruct(evaluate(YAp,set_locals _(dec_clock caller)))as[[res|]child]eqn:Call;[destruct res|];try discriminate T.
- destruct(negb _)in T;[discriminate T|];destruct(is_valid_value _ _ _ _)in T;[|discriminate T].
rewrite evaluate_eqn in T;cbn[evaluate_body eval set_kvar set_var set_locals locals]in T;rewrite FLOOKUP_UPDATE in T;destruct(decide(strlit "tx"=strlit "tx"));[|congruence].
destruct(_<=? _)in T;[injection T as<- <-|discriminate T].
eexists _,child;split;[exact Call|split;[exact M|split;[reflexivity|split;[reflexivity|]]]].
split;[unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|].
split;[unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Gl].
- destruct(bool_decide _)in T;[destruct(FLOOKUP _ _)in T|];try discriminate T;destruct(_&&_)%bool in T;[|discriminate T].
rewrite(evaluate_eqn(Raise _ _))in T;cbn[evaluate_body]in T;destruct(FLOOKUP _ _)in T;[|discriminate T];destruct(eval _ _)in T;[|discriminate T];destruct(_&&_)%bool in T;discriminate T.
Qed.

 



 
End QcFG.

Module QcFH.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qb0 QmP QaY Qbx.
Import extra.
Import QaV3 QaTg QfS Qhm Qc5.
Import asm.
Import lemmas.
Import QaM QcF2 QcF0 QYb QcF3 QcF4 Qan.

Import QcF5 QcF1 QcEz QcFG QcFF QbX0 QbWq QPB Qag QmJ QoG Qcc QF7 Qbh.
Theorem YhnM {F}(start en:state 64 F)lower tx:
mapped start ->reached QG.entry_call start Yal en ->lower<=clock en ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Ydv iter ->YyJ iter) ->
Ya en(strlit "tx")tx ->
(exists iter,reached QG.entry_call start Ydv iter/\lower<=clock iter/\
forall bo arr pl rows n bs c,YbP iter bo arr pl rows n bs c ->Yui en bs(YekT tx)) /\
YgQR en tx(fun key=>w2n YG<=w2n key/\w2n key+20<=w2n tx).
Proof.
intros M R Cut Input Name.
destruct(Ycqa start en M R)as(u&At&Edge&G&Mem&Dom&I).
destruct(Yhmm start u M At)as(iter&ls&rv&last&Site&Path&Enter&Run&Tx&Gu&Mu&_).
assert(Time:lower<=clock iter)by(pose proof(YaE _ _ _ _ Path);pose proof(YAD _ _ _ _ Edge);lia).
pose proof(Input iter Time Site)as Bd;pose proof Bd as(arr&n&j&pl&hp&Arr&Id&J&Rows& (old&fp&sp&Ap&O) &H&Fit).
pose proof(proj1 Ap)as Hp;unfold Yo in H;rewrite Hp in H;injection H as<-.
pose proof(path_mapped _ _ _ _ M Site)as Mi.
destruct Enter as(vs&Args&Look&Tick);destruct(Yhml iter arr n j pl vs Arr Id J Rows Args)as(src&len& -> &End).
pose proof(Yhms iter src len Bd Args)as Floor.
assert(Fn:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Ynk,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mi)in Look.
destruct(QcEz.Yhmf(dec_clock iter)_ _ _ _ _ src len Fn Look)as(Ps&Ls).
destruct(YhnL(set_locals ls(dec_clock iter))last rv src len Mi Ps Ls Run)
as(rlp&finish&Dec&Mr&MG0&MG1&P&L&Good).
assert(A:YaL rlp old fp sp)by(unfold YaL;rewrite(f_equal snd MG0:globals rlp=globals iter);exact Ap).
destruct(YhnK rlp finish rv old fp sp src len Mr A O Good P L ltac:(lia)Dec)as(out& -> &K).
pose proof(Yhmr u en out(proj1(path_mapped _ _ _ _ M At))Tx Edge)as Etx.
unfold Ya in Name,Etx;rewrite Etx in Name;injection Name as<-.
assert(EndMG:Yy en=Yy last)by(unfold Yy;rewrite G,Mem,Gu,Mu;reflexivity).
destruct(YgQT finish en out _(eq_trans EndMG MG1)K)as(Widths&Keys).
assert(Ar:Y8(set_locals ls(dec_clock iter)))by(exists old,fp,sp;exact(conj Ap O)).
destruct(Yhmi(set_locals ls(dec_clock iter))last(ValWord out)src len old Mi Ar Ps Ls(proj1 Ap)ltac:(lia)Run)
as(_&Eq&_);injection Eq as ->.
split.
{ exists iter;split;[exact Site|split;[exact Time|]];intros bo array payload rows count bs c Catalog.
apply(YekU iter en bs payload rows count bo array c old Catalog(proj1 Ap)).
- rewrite(proj2(path_mapped _ _ _ _ M R)),(proj2 Mi);reflexivity.
- rewrite(reached_byte_order _ _ _ _ R),(reached_byte_order _ _ _ _ Site);reflexivity.
- intros a Lo Hi;rewrite Mem,Mu.
destruct(Ycrf(set_locals ls(dec_clock iter))last old fp sp(ValWord old)a Mi Ap O Hi Run)
as(next&_&_&_&Keep);exact Keep. }
split;[exact Widths|intros p count Pn Cn i Bound].
destruct(Keys p count Pn Cn i Bound)as(key&Word&Bnd);exists key;split;[exact Word|split;lia].
Qed.
End QcFH.

Module QcFI.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qb0 QmP QaY Qbx.
Import extra.
Import QaV3 QaTg QfS Qhm Qc5.
Import asm.
Import lemmas.
Import QaM QcF2 QcF0 QYb QcF3 QcF4 Qan.

Import QcF5 QcF1 QcEz QcFG QcFF QbX0 QbWq QPB Qag QmJ QoG Qcc QF7 Qbh QcFH.
Theorem YhnN {F}(start en:state 64 F)lower tx:
mapped start ->reached QG.entry_call start Yal en ->lower<=clock en ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Ydv iter ->YyJ iter) ->
Ya en(strlit "tx")tx ->
(exists iter,reached QG.entry_call start Ydv iter/\lower<=clock iter/\
forall bo arr pl rows n bs c,YbP iter bo arr pl rows n bs c ->Yui en bs(YekT tx)) /\
YgQR en tx(fun key=>w2n YG<=w2n key).
Proof.
intros M R Cut Input Name.
destruct(YhnM start en lower tx M R Cut Input Name)as(Origin&Width&Keys).
split;[exact Origin|split;[exact Width|]];intros p n Pn Cn j Bound.
destruct(Keys p n Pn Cn j Bound)as(key&Word&Low&High);exists key;auto.
Qed.
Theorem YhnO {F}(start en:state 64 F)lower tx:
mapped start ->reached QG.entry_call start Yal en ->lower<=clock en ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Ydv iter ->YyJ iter) ->
Ya en(strlit "tx")tx ->YgQR en tx(fun key=>w2n YG<=w2n key).
Proof.
intros M R Cut Input Name;exact(proj2(YhnN start en lower tx M R Cut Input Name)).
Qed.
End QcFI.

Module QcFJ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.

Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka Qch QcP.
Local Abbreviation mark:=(Yfe "sender").
Import Q66 Q67 QJQ QiK QpN Qd6 Qou QjY QdS QIk Qic Qnl Qcc Qc1 Qlz QoG.
Definition YhnP(base top b:word 64)(bytes:N):=b=base/\bytes=w2n top-w2n base.
Theorem YhnQ {F}(start pre m:state 64 F)lower bs pl rows n bo arr c base tx log buf:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->lower<=clock pre ->
reached QG.entry_call start Qc1.fresh_tx_call pre ->
evaluate(Qc1.fresh_tx_call,pre)=(None,m) ->
YbP pre bo arr pl rows n bs c ->Yui pre bs(YekT base) ->
88<=w2n base ->(forall hp,Yo pre hp ->w2n base+400<=w2n hp) ->
YaZ m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
Ycx bs pl rows n bo arr tx log buf(YhnP base tx)m.
Proof.
intros M B U P Cut At Run C Sep Floor Room Group.
destruct(YekP start pre m lower bs pl rows n bo arr c M B U P Cut At Run C)as(_&Part).
pose proof Group as(h&os&fs&Hp&_&_&_&TxEnd&_&_&Bl&Tr&_&G&_).
destruct(Part tx log buf Group h os fs Bl Tr G)as(Old&_&_);pose proof(Room tx Old)as Fit.
split;[exact Group|split].
- intros hp H b bytes[-> ->];unfold Yo in H,Hp;rewrite Hp in H;injection H as<-;lia.
- intros hp old fresh H Bl' Tr' G' r I b bytes addr len[-> ->]Seg.
destruct(Part tx log buf Group hp old fresh Bl' Tr' G')as(_&_&Bind&Ready&New).
apply in_app_or in I as[I|I];unfold YU.
+right;exact(Sep tx old Bind Ready r I addr len Seg).
+left;pose proof(New r I addr len Seg);lia.
Qed.
End QcFJ.

Module QcFK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qb0 QmP QaY Qbx QLK Qpp QZm QYb QIM Qaa Qa4 QbE QaV Qac QaM Qai QMx Qlz Qxr QiK QoG QUV Qcc.
Import alignment.
Import QpR Qou Qd6 QaS QcF5 QcF3 QPB Qan QcF6 QpN QRY Qka Qea Qri QbX4 QcF7 QcFI QbX0 QCl Q4j Qpl QcFJ Qc1 QEU Qb1 Qar QmJ.
Section Guarded.
Context {F:Type}(start first:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64).
Local Abbreviation guard:=(Yf3 first bo arr pl rows n bs ws).
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w sourceBase.
Hypothesis U:YD QG.entry_call start lower.
Hypothesis P:YC QG.entry_call start lower.
Hypothesis Seed:forall init,reached QG.entry_call start(Seq Yek Yfp)init ->guard init.
Hypothesis Body:forall u v rv,reached QG.entry_call start Yal u ->evaluate(Yal,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guard u ->guard v.


Theorem YhnR en m decoded ts log buf:
(forall iter,lower<=clock iter ->reached QG.entry_call start Ydv iter ->YyJ iter) ->
reached QG.entry_call start Yal en ->lower<=clock en ->Ya en(strlit "tx")decoded ->
evaluate(Qc1.fresh_tx_call,en)=(None,m) ->
YaZ m bs pl rows n bo arr ts log(BuilderKeyBuffer buf) ->
Ycx bs pl rows n bo arr ts log buf(YhnP decoded ts)m.
Proof.
intros Input At Cut Name Fresh Group.
destruct(Yhmw start first lower bo arr pl rows n bs ws M B U P Seed Body en At Cut Input)
as(obj&key&End& (Tx&Cell&K&Floor&h&fp&sp&Ap&Ord&Room) &_).
unfold Ya in Name,Tx;rewrite Name in Tx;injection Tx as<-.
destruct(YhnN start en lower decoded M At Cut Input Name)as((it&Seen&Time&Blocks) &_).
destruct(Yhmv start first lower bo arr pl rows n bs ws M B U P Seed Body it Seen Time)as(_& [_ Catalog] &_).
destruct(Yexf start first lower bo arr pl rows n bs ws en M B U P Seed Body At Cut)as(_& [_ Current] &_).
assert(Site:reached QG.entry_call start Qc1.fresh_tx_call en)
by(eapply reached_child;[exact At|apply seq_left_run]).
apply(YhnQ start en m lower bs pl rows n bo arr ws decoded ts log buf M B U P Cut Site Fresh(Current ws eq_refl)
(Blocks bo arr pl rows n bs ws(Catalog ws eq_refl))).
- change(2701132496<=w2n decoded)in Floor;lia.
- intros hp H;unfold Yo in H;rewrite(proj1 Ap)in H;injection H as<-;exact Room.
- exact Group.
Qed.
End Guarded.
End QcFK.

Module QcFL.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.

Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka Qch QcP.
Local Abbreviation mark:=(Yfe "sender").
Import Q66 Q67 QJQ QiK QpN Qd6 Qou QjY QdS QIk Qic Qnl Qcc Qc1 Qlz QXf.
Lemma YhnS {F}(s:state 64 F)bs pl rows n bo arr tx log builder:
YaZ s bs pl rows n bo arr tx log builder ->
YGq s bs pl rows n bo arr tx log builder ->YoV s bs bo arr.
Proof.
intros(top&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&ND&Gr&Range)Sep h items Bind Ready.
assert(Eq:items=old).
{ apply(YuE s h top bs _ items old Bind Bl Ready).
intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))). }
subst items;intros item I b len Seg;exact(Sep top old fresh Bl Tr Gr item(in_or_app _ _ _(or_introl I))b len Seg).
Qed.
Definition YhnT(extra:word 64->N->Prop) (bo arr b:word 64)(len:N):=
extra b len \/ (b=bo/\len=Yc6 bo arr).
Lemma YhnU {F}(s:state 64 F)bs pl rows n bo arr tx log buf extra:
Ycx bs pl rows n bo arr tx log buf extra s ->
w2n bo<=w2n arr ->YGq s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
Ycx bs pl rows n bo arr tx log buf(YhnT extra bo arr)s.
Proof.
intros(G&Bounds&Apart)Order Gap.
destruct(receipt_gap_layout s bs pl rows n bo arr tx log buf G Order Gap)as(_&Fits&Sep).
split;[exact G|split].
- intros h H b len[I|I];[exact(Bounds h H b len I)|exact(Fits h H b len I)].
- intros h old fresh H Bl Tr Gr item I b len c k[Q|Q]Seg;
[exact(Apart h old fresh H Bl Tr Gr item I b len c k Q Seg)|exact(Sep h old fresh H Bl Tr Gr item I b len c k Q Seg)].
Qed.
End QcFL.

Module QcFM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.

Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka Qch QcP.
Local Abbreviation mark:=(Yfe "sender").
Import Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 QRY Qch Q7d Qbr.
Local Abbreviation price:= (Yfe "price").

Import Q46 QcFK QcFJ QpR Qlz Qc1 QPB Qb0 QmP QLK Qcc QRF.
Definition YhnV bs pl rows n bo arr ts log buf decoded b len:=
Yo5 bs pl rows n bo arr ts log buf b len \/YhnP decoded ts b len.

Lemma YhnW {F}(s:state 64 F)bs pl rows n bo arr ts log buf decoded:
Ycx bs pl rows n bo arr ts log buf(YhnP decoded ts)s ->
Ycx bs pl rows n bo arr ts log buf(YhnV bs pl rows n bo arr ts log buf decoded)s.
Proof.
intros(G&Range&Sep).
destruct(Yemi s bs pl rows n bo arr ts log buf G)as(_&RangeH&SepH).
split;[exact G|split].
- intros h H b len[I|I];[exact(RangeH h H b len I)|exact(Range h H b len I)].
- intros h os fs H Bl Tr Gr item I b len x k[A|A];
[exact(SepH h os fs H Bl Tr Gr item I b len x k A)|exact(Sep h os fs H Bl Tr Gr item I b len x k A)].
Qed.

Import Q8o QSM Qgx Qah QeE Qa9 QjY QcF6 QcF3 Qcf QcFL.
Definition YhnX bs pl rows n bo arr ts log buf decoded:=
YhnT(YhnV bs pl rows n bo arr ts log buf decoded)bo arr.
End QcFM.

Module QcFN.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.

Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 QRY Qch Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV.
Import extra.
Import Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QaB QbV Qb2a Qb2L QEH Qc5 Q9d Quw Qb2d QbX7 QSM QcEF QcEt QcFM QcFJ QcE8 QcFL QgE.
Theorem YhnY input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf c dir floor key decoded storage:
let reg:=YmN(YhnX bs pl rows n bo arr ts log buf decoded)key in
let small:=YmN(Yo5 bs pl rows n bo arr ts log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yas out ->reached Yas out YfP p ->
caller_path YeB Yd9 e YfP p ->lower<=clock e ->
FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) ->
w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=w2n decoded ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n ts ->
w2n c+8<=w2n bs ->w2n buf+64<=w2n ts ->w2n bs+80<=w2n key ->Ya p(strlit "sender")key ->
query_owned reg key ->Ycx bs pl rows n bo arr ts log buf reg p ->
query_owned small key ->Ycx bs pl rows n bo arr ts log buf small p ->
withdrawal_scan_catalog p bs pl rows n bo arr ts log buf c dir floor ->
w2n ts+72<=w2n storage ->YhC ts storage p ->
Ycx bs pl rows n bo arr ts log buf reg e/\
forall b len a,reg b len ->YB b len a ->w2n bo<=w2n a ->
w2n(YE bs)+52<=w2n a ->memory e a=memory p a.
Proof.
intros reg small D start U P Out Site Path Cut Bo J SB Bs Arr Dec Code Fl Ts Low Buf Fit Sender Q L Qs Ls C Order Empty.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(High:forall b len,reg b len ->w2n bs<=w2n b)by(intros b len[[[[_ H]|[->_]]|[->_]]|[->_]];lia).
assert(Own:w2n bs<=w2n(YE bs) ->reg(YE bs)64).
{ intro H;left;left;left;split;[apply QgG.active_key_region|exact H]. }
destruct(YenY input ctxt s0 k out p e lower D Out Site Path Cut)
as(bound&en&z&rv&Edge&Tail&Visit&Run&Time&InFrame&OutFrame&Name&BoundName).
assert(Se:Ya en(strlit "sender")key)by(unfold Ya;rewrite Name;exact Sender).
assert(Le:Ycx bs pl rows n bo arr ts log buf reg en)
by(change(Ycx bs pl rows n bo arr ts log buf reg(Yl en));rewrite InFrame;exact L).
assert(Lse:Ycx bs pl rows n bo arr ts log buf small en)
by(change(Ycx bs pl rows n bo arr ts log buf small(Yl en));rewrite InFrame;exact Ls).
pose proof(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ InFrame C)as Ce.
destruct(YhmU input ctxt s0 k out en z lower key rv bs pl rows n bo arr ts log buf c dir floor reg D U P Out Visit Run Time Se SB
ltac:(lia)Low Buf Code Ts High Own Q Le Ce)as(Lz&Cz&CheckWords).
assert(Ee:YhC ts storage en)by(change(YhC ts storage(Yl en));rewrite InFrame;exact Empty).
destruct(ordinary_check_storage input ctxt s0 k out en z lower bs pl rows n bo arr ts log buf c dir floor key storage rv D U P Out Visit Run Time SB
ltac:(lia)Code Fl Ts Buf Low Fit Qs Se Lse Ce Order Ee)as(_&_&Ez).
assert(Lb:Ycx bs pl rows n bo arr ts log buf reg bound)
by(change(Ycx bs pl rows n bo arr ts log buf reg(Yl bound));rewrite OutFrame;exact Lz).
assert(Eb:YhC ts storage bound)by(change(YhC ts storage(Yl bound));rewrite OutFrame;exact Ez).
pose proof(withdrawal_scan_catalog_frame z bound _ _ _ _ _ _ _ _ _ _ _ _ OutFrame Cz)as Cb.
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Rb.
assert(Sb:Ya bound(strlit "sender")key)by(unfold Ya;rewrite BoundName;exact Sender).
destruct(YenZ input ctxt s0 k out bound e lower key D U P Out Rb Tail Cut Sb)
as(q&Seen&End&Sq&Second).
destruct(Second bs pl rows n bo arr ts log buf c dir floor reg SB ltac:(lia)Low Buf ltac:(lia)High Q Lb Cb)as(Lq&Cq&LookupWords&Saved).
pose proof(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root YfP p)Edge)Seen)as Rq.
destruct(YWr start p lower bo M(Yae _ _ _ D)U P(Yn _ _ _ _ _ _ Out Site)
ltac:(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia)Bo)as(sk&log0&_&_&Names).
destruct(Names _ _(reached_root YfP p))as(J0&_);rewrite J in J0;injection J0 as<-.
destruct(ordinary_edits_preserve_region input ctxt s0 k out p q e lower bs pl rows n bo arr ts log buf c dir floor key storage reg
D U P Out Site Rq End Cut Bo(proj1(Names _ _ Rq))SB ltac:(lia)Arr Fl Ts Low Buf ltac:(lia)Fit Q Sq Order High
(conj Lq(conj Cq(Saved storage ltac:(lia)Order Eb))))as((LeNd&_&_) &EditWords).
split;[exact LeNd|].
intros b len a R A Lo Hi.
rewrite(EditWords _ _ a R A ltac:(lia)),(LookupWords _ _ a R A).
change(memory(Yl bound)a=memory p a);rewrite OutFrame;change(memory z a=memory p a).
rewrite(CheckWords _ _ a R A ltac:(lia)ltac:(lia));exact(f_equal(fun st=>memory st a)InFrame).
Qed.
End QcFN.

Module QcFO.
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
Import QG QJ Qn1 Qaa QU Qam Qu2 QRY QNy Qka QaN QaY Qea QCl Qri QbWn QhQ Qan QaM Qai Qav QaXN QbWq QbX0 Qhm QQ QN QT Qau QY Q6s Qaj Qab Qad QZ QPk Qpl.
Open Scope N_scope.
Local Opaque guestAst Yi.


 
Definition YhnZ {F}(s:state 64 F) (tx top:word 64) :=
w2n tx+400<=w2n top/\
forall p n,Yj s tx 208=panSem.Word p ->Yj s tx 216=panSem.Word n ->
forall j,j<w2n n ->w2n(Ygp p(n2w j)24)+8<=w2n top.

Lemma Yhna {F}(s:state 64 F)tx top P:
Yo s top ->w2n tx+400<=w2n top ->YgQR s tx P ->YhnZ s tx top.
Proof.
intros Hp Fit(L&_);split;[exact Fit|].
intros p n B C j J;destruct(YgQS s tx p n j L B C J)as(h&fp&sp& (H&_) &_&_&End).
unfold Yo in Hp;rewrite Hp in H;injection H as<-;exact End.
Qed.

Lemma Yhnb {F}(s t:state 64 F)tx top:
YhnZ s tx top ->
(forall d,d=208 \/d=216 ->Yj t tx d=Yj s tx d) ->YhnZ t tx top.
Proof.
intros(Fit&Bound)Same;split;[exact Fit|].
intros p n B C;rewrite(Same 208(or_introl eq_refl))in B;rewrite(Same 216(or_intror eq_refl))in C;exact(Bound p n B C).
Qed.
End QcFO.

Module QcFP.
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
Import QG QJ Qn1 Qaa QU Qam Qu2 QRY QNy Qka QaN QaY Qea QCl Qri QbWn QhQ Qan QaM Qai Qav QaXN QbWq QbX0 Qhm QQ QN QT Qau QY Q6s Qaj Qab Qad QZ QPk Qpl.
Open Scope N_scope.
Local Opaque guestAst Yi.



Import QcFO Q71 Q8y Q2N.
Lemma Yhnc {F}(s t:state 64 F)decoded top next fp sp P:
YgQR s decoded P ->Yo s top ->YaL t next fp sp ->YbI next fp sp ->
w2n top<=w2n next ->(forall a,w2n decoded<=w2n a ->w2n a+8<=w2n top ->memory t a=memory s a) ->
YgQR t decoded P/\YhnZ t decoded top.
Proof.
intros(L&Keys)Hp At Ord Grow Words.
pose proof L as(p&n&widths&B&Count&Len&Sum&Stored& (h&f&st&Ap&_&Fit&Bound) &Above).
unfold Yo in Hp;rewrite(proj1 Ap)in Hp;injection Hp as<-.
assert(Header:forall d,d<=216 ->Yj t decoded d=Yj s decoded d).
{ intros d H;apply Words;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
assert(Width:forall j,j<w2n n ->memory t(Yk1 p(n2w j))=memory s(Yk1 p(n2w j))).
{ intros j J;assert(N:w2n(n2w j:word 64)<w2n n)by(rewrite w2n_n2w,N.mod_small;[exact J|pose proof(w2n_lt n);lia]).
apply Words;[specialize(Above _ N);lia|exact(Bound _ N)]. }
split;[split|].
- exists p,n,widths;split;[rewrite Header by lia;exact B|split;[rewrite Header by lia;exact Count|]].
split;[exact Len|split;[exact Sum|split]].
+eapply YbCC;[exact Stored|intros j J;apply Width;lia].
+split;[|exact Above];exists next,fp,sp;split;[exact At|split;[exact Ord|split;[lia|intros j J;specialize(Bound j J);lia]]].
- intros q count Q N j J;rewrite Header in Q,N by lia.
destruct(Keys q count Q N j J)as(key&Cell&K);exists key;split;[|exact K].
destruct(YgQS s decoded q count j L Q N J)as(h' &_&_& (H&_) &_&Lo&Hi).
rewrite(proj1 Ap)in H;injection H as<-;rewrite Words by lia;exact Cell.
- apply(Yhnb s t decoded h(Yhna s decoded h P(proj1 Ap)Fit(conj L Keys))).
intros d[->| ->];apply Header;lia.
Qed.
End QcFP.

Module QcFQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg ProtectedGlobal QmB Qfw.
Import Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qax Qbl Qan Qj2 Qcb QjX QmN QG QcT Qaj Qau QbN Qla Qlm QiY Qao Qcv Qcs Qaa QfQ QrR Qkh Qiq QpJ QyX Qph QjW QbJ Qr4 Qah QrV Qw0 QxT QkS QaM QfM Qaf QaX Qbe Qyu Qai QxD QbH Qcz Qde Qcn Qam Qad QbV QmY Qb0 QaXF Qab QaY Qbx QDh QaG QaK QU Qak Qa3 QY Qc5 Qhq QLU Qn1 Qmo QEH.
Local Example transaction_environment_observer:
forallb(YaG YeB YlV)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yhnd {F}(start e:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->reached QG.entry_call start Yd9 e ->
lower<=clock e ->Y8 e.
Proof.
intros M B U P At Cut.
refine(YkR YeB start e Yd9 lower transaction_environment_observer env_init_exclusion
eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End QcFQ.

Module QcFR.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.

Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 QRY Qch Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV.
Import extra.
Import Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QaB QbV Qb2a Qb2L QEH Qc5 Q9d Quw Qb2d QbX7 QSM QcEF QcEt QcFM QcFJ QcE8 QcFN QcF6 QcF3 QpR Qb0 QmP QLK QPB Qc1 Qb2s Qay QcDz Qgx QaT Qax Qkd Qbk QcFP QcFQ QcFI QbX0 QcFO.

Local Example environment_path_slots:
first_before(Yfe "price")YeB(Yde false)=Some YfP/\
spine_slot YeB(strlit "tx")(Yde false)=true.
Proof. vm_compute;split;reflexivity. Qed.

Import Qcf QcFL QgE Qlz QXf QPn QQK Qcj.
Definition Yhne {F}(s:state 64 F)bs pl rows n bo arr:=
forall tx log buf,YaZ s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YGq s bs pl rows n bo arr tx log(BuilderKeyBuffer buf).

Lemma Yhnf {F}(s:state 64 F)bs pl rows n bo arr tx log buf:
YaZ s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YGq s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
Yhne s bs pl rows n bo arr.
Proof.
intros(h&old&fresh&_&_&_&_&_&_&Ts&Bl&Tr&_&Gr&_)Gap
tx' log' buf' (h' &os&fs&_&_&_&_&_&_&Ts' &_)top xs ys B T G.
rewrite Ts in Ts';injection Ts' as<-.
destruct(YpQ s h top bs tx _ _ old fresh xs ys _ _ Bl Tr Gr B T G)as(<- & <-).
exact(Gap h old fresh Bl Tr Gr).
Qed.
End QcFR.

Module QcFS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl Qb0 QmP QaY Qbx QLK Qpp QZm QYb QIM Qaa Qa4 QbE QaV Qac QaM Qai QMx Qlz Qxr QiK QoG QUV Qcc QEH Qb0b Qjd Qb0f Qaf Qb0e Qb0s Qch Qao Qb0c QB4 Qb1r Qbw Qbg QaN Qkd Qka Qb0t Qbh Qsk Qbr.
Import alignment.
Import Qb1s QZ Qa2 QcH QcY Qdx Qeq Qax Qdd Qow Qae Qaw QbJ QDZ Qw5 Qbw QAv QdP Qah QagK Qasn QaO Qex QfE QyZ Qcb Qb0q Qo0 Qbc Qan Qa1 Q1P Qb1t QyI Qcc Qb1w Qb1u Qb1v Qag Qbh Qb0e Qka Qb0b Qb1r Qbg Qbr QB4 Qb0c Qb0f Qb0t Qb0s Qch QaN QcU QcG QEH.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qay QcN Qgf Qqr QBa QeT QfK Qg0 Qlt Qdj Qys Qxy Qsp QaH QsS Qah QbU QfB Qwd Qdl QqZ QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL Q9t Qxd QaD QS5 Q0F Q4v Q5E Qa2 Qds QtA Qel Qoo QaT QGR Q1P Qb0f Qkd Qb0r QFz QAV QaP Qbf Qn1 Qa7 Qb0s QB4 QG Qcc QcU Qad QtS QmY Qb0t Qbw Qb0u Qb1s Qb1t Qb1u Qb1v Qjd QEH QyI QJQ QiK Qb0b Qb0e Qka Qbh.
Import extra.
Import QG QJ Qax Qbl QQ Qql QcT QjX QmN QCl Qu2 QFv QaY Qbx QU QN QT Qaw Qae QbJ Qay Qab Qa1 QdJ Qjp QdE QbV QrZ QaS QfO Qao Ql3 QcY QbN Qaj Qau Qaf Qaa Qag Qbv QaM Qn1 QFf Qan Qcb Qj2 QEH Qb1y Qb27 Qb26 Qjd Qb2E Qad Qaq Qb2G Q3S QiK Qbh Qa7 Qb0t QB4 QNy QaN Qbr Qbf Qb1x Qav Qai QEU QQK Qb2W Qb2X Qb2U Qvp QRY Qb2R Qb2d Qah Qka Qam Qb2f Qb2k QaNb Qb2g Qb0c Qb0e QBa QbQ Qal4 QZ Qb2I Qb1u Qb1w Qb1t Qb1s Qb2r QQS Qa2 QYM QdZ QcH QoO QaG Qb3B.

 
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Definition Y29:=Eval vm_compute in before_mark Ylc YuR.
Definition Yhng:=Eval vm_compute in YefM prefix_leaf Ylc Y29.
Definition word_local(x:varname):bool:=existsb(fun n=>bool_decide(n=x))(map strlit["al_addrs";"nal";"al_keys";"nkeys";"index";"txh"]).
Definition is_one(sh:shape):bool:=match sh with One=>true|_=>false end.
Definition Yhnh(sh:shape):bool:=match sh with Comb(One::One::_)=>true|_=>false end.
Definition Yhni(x:varname)(sh:shape):bool:=(negb(word_local x) ||is_one sh) && (negb(bool_decide(x=strlit "intrinsic")) ||Yhnh sh).
Example guest_store_good:forallb(YcLt Yhni)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yhnj(v:exp 64):bool:=match v with
|Var Local x=>word_local x
|Op _ _|panLang.Const _=>true
|panLang.Load One _=>true
|RField i(Var Local x)=>bool_decide(x=strlit "intrinsic") &&(i<?2)
|_=>false end.
Definition Yhnk(q:prog 64):=match q with
|panLang.Store(Op asm.Add[Var Local k;panLang.Const c])v=>bool_decide(k=strlit "te") &&(w2n c<?193) &&Yhnj v
|_=>false end.
Example listed_checks:
forallb(YefK prefix_leaf(fun f=>YefG f||Yell f))(spine_pieces Ylc Y29)=true/\
forallb(fun q=>negb(YefJ q) ||Yhnk q)Yhng=true/\
forallb Yegm Yhng=true/\
excludes_site no_mark Y4D Y29=true/\fw[]Y29=true/\YCI Y29=true/\
excludes_site no_mark clean Y29=true/\
forallb(YaG Yhnk clean)(functions guestAst)=true/\
forallb(fun k=>forallb(Qah.entry_ok k Yegd)(functions guestAst) &&
keeps_key k Yegd Y29)(map strlit["keccak_st";"keccak_pad"])=true/\
keeps_local(strlit "te")Y29&&nobind(strlit "te")Y29=true/\
filter Yeh6 Yhng=[copy_site false;copy_site true] /\
first_mark Ylc YuR=Some Yjz/\
forallb Yemd Yhng=true/\decls_good Yhni Y29=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example listed_binding:exists args,Y29=DecCall(strlit "al_keys")One(strlit "alloc")args cut_key_tail.
Proof. eexists;vm_compute;reflexivity. Qed.

Lemma one_val(v:panSem.v 64):is_one(shape_of v)=true ->exists w,v=Val w.
Proof. destruct v;cbn;[eauto|discriminate|discriminate]. Qed.

Lemma Yhnl(vs:list(panSem.v 64)):Yhnh(shape_of(RStruct vs))=true ->exists w0 w1 rest,vs=Val w0::Val w1::rest.
Proof.
destruct vs as[|v0[|v1 rest]];cbn;try discriminate.
- destruct v0;cbn;discriminate.
- destruct v0,v1;cbn;try discriminate;eauto.
Qed.

Lemma Yhnm {F}(u:state 64 F)v val:YtJ Yhni u ->Yhnj v=true ->eval u v=Some val ->list.LENGTH(flatten val)<=1.
Proof.
intros G Vo E.
destruct v as[w|k x|es|i e|nm fl|fld e|sh ad|ad|ad|op es|op es|cmp e1 e2|sh e1 e2| | |];cbn[Yhnj]in Vo;try discriminate Vo.
- cbn[eval]in E;injection E as<-;cbn;lia.
- destruct k;[|discriminate Vo].
cbn[eval]in E;pose proof(G _ _ E)as Gx;unfold Yhni in Gx;rewrite Vo in Gx;cbn[negb orb andb]in Gx.
apply andb_true_iff in Gx as(One&_);destruct(one_val _ One)as(w& ->);cbn;lia.
- destruct e as[w|k y|es|j e'|nm fl|fld e'|sh' ad|ad|ad|op es|op es|cmp e1 e2|sh' e1 e2| | |];try discriminate Vo.
destruct k;[|discriminate Vo].
apply andb_true_iff in Vo as(Nm&Lt);apply bool_decide_spec in Nm;subst y;apply N.ltb_lt in Lt.
cbn[eval]in E;destruct(FLOOKUP(locals u)(strlit "intrinsic"))as[val0|]eqn:L;[|discriminate E].
pose proof(G _ _ L)as Gx;unfold Yhni in Gx;rewrite(proj2(bool_decide_spec _)eq_refl)in Gx.
apply andb_true_iff in Gx as(_&Ph);cbn[negb orb]in Ph.
destruct val0 as[w|vs|nm fl];try discriminate E.
destruct(Yhnl vs Ph)as(w0&w1&rest& ->).
destruct(_<? _)%N in E;[|discriminate E];injection E as<-.
assert(I:i=0 \/i=1)by lia;destruct I as[->| ->];cbn;lia.
- destruct sh;try discriminate Vo;cbn[eval]in E.
destruct(is_wf_shape _ _);[|discriminate E];destruct(eval u ad)as[vv|];[|discriminate E];destruct vv as[wl| |];try discriminate E;destruct wl;try discriminate E.
unfold mem_load in E;cbn[mem_load_f]in E;destruct(classical_dec _);[injection E as<-;cbn;lia|discriminate E].
- cbn[eval]in E;destruct(extra.OPT_MMAP _ _);[|discriminate E];match type of E with context[if ?c then _ else _]=>destruct c end;[|discriminate E].
destruct(wordLang.word_op _ _);cbn in E;[injection E as<-;cbn;lia|discriminate E].
Qed.

Lemma Yhnn q:Yhnk q=true ->exists c v,q=panLang.Store(Op asm.Add[Var Local(strlit "te");panLang.Const c])v/\w2n c<193/\Yhnj v=true.
Proof.
intros T;unfold Yhnk in T.
repeat match type of T with context[match ?z with _=>_ end]=>destruct z;try discriminate T end.
repeat rewrite andb_true_iff in T;destruct T as((Nm&Lt) &Vo).
apply bool_decide_spec in Nm;subst;apply N.ltb_lt in Lt;eexists _,_;split;[reflexivity|auto].
Qed.

Import Qb1o.
Section Slots.
Context {F:Type}(t:state 64 F)(h te0 st pad x:word 64).
Hypothesis Mt:mapped t.
Hypothesis Ht:Yo t h.
Hypothesis Lt:w2n h<=w2n Yz.
Hypothesis Layout:Yb4 t st pad YG.
Hypothesis Te:Ya t(strlit "te")te0.
Hypothesis Above:w2n YG<=w2n x.
Hypothesis TeBelow:w2n te0+200<=w2n x.
Hypothesis Below:w2n x+8<=w2n h.
Hypothesis Good:YtJ Yhni t.
Local Abbreviation body:=Y29.
Local Abbreviation P:=(fun u:state 64 F=>memory u x=memory t x).

Lemma slot_same(u v:state 64 F):Yy v=Yy u ->P u ->P v.
Proof. clear TeBelow. intros E;cbv beta;rewrite(f_equal fst E:memory v=memory u);auto. Qed.

Lemma listed_call_in_root q u:reached body t q u ->call_mark q=true ->lreach body t q u.
Proof. clear TeBelow.
destruct listed_checks as(_&_&_&Root&_).
intros R Mk;destruct(YM2 _ _ _ _ R)as[Lr|(p&s&f&args&b&ls&rt&Rp&Here&Enter&Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark Y4D p=true).
{ clear -Rp Mt Root;induction Rp;[exact Root|].
exact(YC7 no_mark Y4D call_clean_calls _ _ _ _(YP _ _(proj1 Mt)_ _ Rp)H IHRp). }
assert(Cl:Y4D f=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[excludes_site no_mark negb andb]in Cp;
try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst[[tag[k hh]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(YP _ _(proj1 Mt)_ _ Rp)as Cs.
pose proof(Yeq call_mark Y4D call_clean_marks s f args b ls rt Cs Enter Cl)as Eb.
pose proof(YaT call_mark Y4D call_clean_marks b(set_locals ls(dec_clock s))_ _ Cs Eb(Yac _ _ _ _ Lb))as Mk'.
congruence.
Qed.

Lemma listed_dest_fresh q f args u y:reached body t q u ->YN q f args ->Y6Y f args=Some y ->memb y call_names=true ->
exists p,FLOOKUP(locals u)y=Some(ValWord p) /\w2n h<=w2n p<=w2n Yz.
Proof. clear TeBelow.
destruct listed_checks as(_&_&_&_&Fw&Fl&_).
intros R Here Db My.
assert(Mk:call_mark q=true)by(destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[call_mark];rewrite Db;exact My).
pose proof(listed_call_in_root q u R Mk)as Lr.
assert(HA:forall z sh f args tl(s:state 64 F),lreach body t(DecCall z sh f args tl)s ->Yefz f=true ->
exists hp,Yo s hp/\w2n h<=w2n hp<=w2n Yz).
{ intros z sh f0 args0 tl s Ls Tf.
destruct(Yo9 Yeg9 body t s(DecCall z sh f0 args0 tl)(w2n h)tracked_observer_checked(proj1 Mt)
Fl ltac:(exists h;split;[exact Ht|split;[lia|exact Lt]])(Yac _ _ _ _ Ls)Tf)as(hp&Hp&Span).
exists hp;split;[exact Hp|exact Span]. }
destruct(Yegj body t(w2n h)(proj1 Mt)HA[]q u Fw(fun z I=>match I with end)Lr)as(env&Fq&Ok).
assert(D:dest_ok env f args=true).
{ destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[fw]in Fq;apply andb_true_iff in Fq;tauto. }
unfold dest_ok in D;rewrite Db,My in D;cbn[negb orb]in D.
unfold memb in D;apply existsb_exists in D as(k&In&E);apply bool_decide_spec in E;subst k.
exact(Ok y In).
Qed.

Lemma listed_sponge q u:reached body t q u ->Yb4 u st pad YG.
Proof. clear TeBelow.
destruct listed_checks as(_&_&_&_&_&_&_&_&K&_).
intros At;cbn[map forallb]in K;repeat rewrite Bool.andb_true_iff in K.
destruct K as((Cs&Bs) & (Cp&Bp) &_).
destruct(Yak _ _ Cs body t q u(proj1 Mt)Bs At)as(_&Gs).
destruct(Yak _ _ Cp body t q u(proj1 Mt)Bp At)as(_&Gp).
destruct Layout as(Ks&Kp&Rest);split;[rewrite Gs;exact Ks|split;[rewrite Gp;exact Kp|exact Rest]].
Qed.

 
Lemma listed_copy_cursor u high:reached body t(copy_site high)u ->
exists keys k,Ya u(strlit "al_keys")keys/\Ya u(strlit "k")(n2w k) /\YbwW keys k.
Proof. clear TeBelow.
intros At.
assert(Mark:call_mark(copy_site high)=true)by(destruct high;reflexivity).
pose proof(listed_call_in_root _ u At Mark)as Lex.
destruct listed_binding as(args&B).
rewrite B in Lex.
destruct(YmY _ _ _ _ _ _ _ _ Lex)as[(Bad&_)|(pc&ls&rt&val&last&Enter&Run&_&Tail)];[destruct high;discriminate Bad|].
pose proof(tracked_return t last(strlit "alloc")args pc ls rt val h(proj1 Mt)eq_refl Enter Run Ht)as ->.
exists h;apply(installed_copy_site(set_var(strlit "al_keys")(ValWord h)(set_locals(locals t)last))u h high);
[exact(YQ _ _ _ _ Run Mt)|apply YaS|exact Lt|exact Tail].
Qed.

Lemma slot_te_in_root a v u:reached body t(panLang.Store a v)u ->Yhnk(panLang.Store a v)=true ->lreach body t(panLang.Store a v)u.
Proof. clear TeBelow.
destruct listed_checks as(_&_&_&_&_&_&Root&TeClean&_).
intros R Ft;destruct(YM2 _ _ _ _ R)as[Lr|(p&s&f&args&b&ls&rt&Rp&Here&Enter&Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark clean p=true).
{ clear -Rp Mt Root;induction Rp;[exact Root|].
exact(YC7 no_mark clean clean_calls _ _ _ _(YP _ _(proj1 Mt)_ _ Rp)H IHRp). }
assert(Cl:clean f=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[excludes_site no_mark negb andb]in Cp;
try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst[[tag[k hh]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(YP _ _(proj1 Mt)_ _ Rp)as Cs.
pose proof(Yeq Yhnk clean TeClean s f args b ls rt Cs Enter Cl)as Eb.
pose proof(YaT Yhnk clean TeClean b(set_locals ls(dec_clock s))_ _ Cs Eb(Yac _ _ _ _ Lb))as Mk.
congruence.
Qed.

Lemma Yhno q:Yhnk q=true ->
(forall c v,q=panLang.Store(Op asm.Add[Var Local(strlit "te");panLang.Const c])v ->
w2n c<193 ->w2n te0+w2n c<dimword 64/\
(w2n te0+w2n c+8<=w2n x \/w2n x<w2n te0+w2n c)) ->
YdW body t P q.
Proof. clear Ht Lt Layout Above Below TeBelow.
destruct listed_checks as(_&_&_&_&_&_&_&_&_&Keep&_&_&_&Decls).
intros Ts Apart;destruct(Yhnn q Ts)as(c&v& -> &Lc&Vo).
destruct(Apart c v eq_refl Lc)as(Fit&Where).
intros u r w At Pu Run _.
pose proof(path_mapped _ _ _ _ Mt At)as Mu.
pose proof(slot_te_in_root _ _ u At Ts)as Lr.
pose proof(YiH _ _ _ _ _ Keep Lr)as Lte.
assert(Tu:Ya u(strlit "te")te0)by(unfold Ya in*;rewrite Lte;exact Te).
assert(Off:Yyi(strlit "te")(Op asm.Add[Var Local(strlit "te");panLang.Const c])=Some(w2n c))
by(cbn[Yyi];destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity]).
pose proof(Yae5 _ _ _ u te0 Off Tu)as A.
destruct(YcM2 Yhni guest_store_good body t _ u(proj1 Mt)Decls Good At)as(Gu&_).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A in Run.
destruct(eval u v)as[val|]eqn:V;[|injection Run as _<-;exact Pu].
pose proof(Yhnm u v val Gu Vo V)as Len.
cbn[ValWord]in Run;rewrite(proj2 Mu)in Run.
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;injection Run as _<-;[|exact Pu].
assert(Ad:w2n(te0+n2w(w2n c))%w=w2n te0+w2n c).
{ rewrite n2w_w2n;unfold word_add;rewrite w2n_n2w,N.mod_small;[reflexivity|exact Fit]. }
cbn[memory set_memory];destruct Where as[Left|Right].
- rewrite(YepK _ _ _ _ W x ltac:(rewrite Ad;lia));exact Pu.
- rewrite(YelY _ _ _ _ x W ltac:(rewrite Ad;lia));exact Pu.
Qed.

Lemma Yhnp q:Yhnk q=true ->YdW body t P q.
Proof.
intros Site;apply(Yhno q Site);intros c v Eq LtC.
pose proof(w2n_lt x);split;[lia|left;lia].
Qed.

Lemma slot_memcpy q args:List.In q Yhng ->Yegm q=true ->YN q(strlit "memcpy")args ->
YcE body t P q(strlit "memcpy")args.
Proof. clear TeBelow.
destruct listed_checks as(_&_&_&_&_&_&_&_&_&_&Copies&_).
intros Member In Here u b ls rt r v At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mt At)as Mu.
assert(On:Yeh6 q=true)by(destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
assert(E:List.In q(filter Yeh6 Yhng))by(apply filter_In;auto).
rewrite Copies in E;assert(Hq:exists high,q=copy_site high)by(destruct E as[<-|[<-|[]]];[exists false|exists true];reflexivity).
destruct Hq as(high& ->).
assert(Ea:args=Qb0u.copy_args high)by(destruct high;exact(eq_sym(proj2 Here))).
destruct(Yege u v(strlit "memcpy")args b ls rt r(proj1 Mu)ltac:(cbn[YegY map List.In];tauto)Enter Run Flow)as(ret& ->).
destruct(listed_copy_cursor u high At)as(keys&k&Keys&K&Room).
pose proof(proj1(Yegp _ _ args In Here)eq_refl)as Sh.
destruct args as[|d rest];[discriminate Sh|];unfold Yegk in Sh;destruct(YegW d)as[y|]eqn:Ex;[|discriminate Sh].
assert(Db:Y6Y(strlit "memcpy")(d::rest)=Some y)by(unfold Y6Y;rewrite(proj2(bool_decide_spec _)eq_refl);exact Ex).
destruct(listed_dest_fresh _ _ _ u y At Here Db Sh)as(p&Ly&Lo&Hi).
pose proof(Yegf u v(d::rest)b ls rt ret(w2n h)(proj1 Mu)Enter
ltac:(intros vs dv nv Av D0 N2;rewrite Ea in Av;destruct(Yeh7 u keys k high vs dv nv Keys K Room Av D0 N2)as(Base&Room' &Fit);
split;[pose proof(Base d rest y p(eq_sym Ea)Ex Ly);lia|exact(conj Room' Fit)])Run)as Keep.
cbv beta;rewrite(Keep x Below);exact Pu.
Qed.

Lemma slot_keccak q args:Yegm q=true ->YN q(strlit "keccak256")args ->
YcE body t P q(strlit "keccak256")args.
Proof. clear TeBelow.
intros In Here u b ls rt r v At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mt At)as Mu.
destruct(Yege u v(strlit "keccak256")args b ls rt r(proj1 Mu)ltac:(cbn[YegY map List.In];tauto)Enter Run Flow)as(ret& ->).
pose proof(proj2(Yegp q _ args In Here)(or_introl eq_refl))as Sh.
destruct args as[|a1[|a2[|a3[|a4 rest]]]];try discriminate Sh;destruct a3 as[|[]y| | | | | | | | | | | | | |];try discriminate Sh.
assert(Db:Y6Y(strlit "keccak256")[a1;a2;Var Local y]=Some y)by(vm_compute;reflexivity).
destruct(listed_dest_fresh q _ _ u y At Here Db Sh)as(p&Ly&Lo&Hi).
pose proof(listed_sponge q u At)as(Ks&Kp&As&Ap&Sp1&Sp2).
change(w2n YG)with 2701132496 in Sp2.
pose proof(Yegg u v _ b ls rt ret st pad(fun a=>a=x)(proj1 Mu)Enter Ks Kp As Ap
ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)
ltac:(intros a ->;change(w2n YG)with 2701132496 in Above;lia)
ltac:(intros vs o Av N2;rewrite(Yegq u y a1 a2 p vs o Ly Av N2);
split;[change(w2n Yz)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia|intros a ->;lia])
Run)as Keep.
cbv beta;rewrite(Keep x eq_refl);exact Pu.
Qed.

Theorem Yhnq:
(forall q,List.In q Yhng ->Yhnk q=true ->YdW body t P q) ->
spine_ok body t P Ylc body.
Proof. clear TeBelow.
intros Stores.
destruct listed_checks as(Check&Only&Shapes&_&_&Fl&_&_&_&_&_&_&Tracked&_).
apply(YefN body t P slot_same prefix_leaf _ Ylc _ Check).
- intros q In Leaf;unfold prefix_leaf in Leaf;destruct(arithmetic_read_only YefG q)eqn:Ro.
+intros u r v A Pu E _;apply(slot_same u v);[|exact Pu].
exact(Ydk YefG YefH q Ro u v r(YP _ _(proj1 Mt)_ _ A)E).
+apply(Stores q In);apply List.forallb_forall with(x:=q)in Only;[|exact In];cbn beta in Only;cbn[orb]in Leaf;rewrite Leaf in Only;exact Only.
- intros q f args In Cal Here;cbn beta in Cal;destruct(YefG f)eqn:Rd.
+intros u b ls rt r v A Pu(vs&Args&Look&Tick)E _.
pose proof(YP _ _(proj1 Mt)_ _ A)as Cu;rewrite Cu in Look.
apply(slot_same u v);[|exact Pu].
exact(YefH f Rd vs b ls rt Look(set_locals ls(dec_clock u))v r Cu E).
+unfold Yell in Cal;destruct(Yefc f)eqn:Alloc.
*intros u b ls rt r v Rloc Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mt Rloc)as Mu.
assert(Family:List.In f YefT).
{ unfold Yefc in Alloc;repeat rewrite Bool.orb_true_iff in Alloc;rewrite !bool_decide_spec in Alloc.
destruct Alloc as[[[->| ->]| ->]| ->];cbn[YefT map List.In];tauto. }
destruct(Yefb u v f args b ls rt r(proj1 Mu)Family Enter Run Flow)as(ret& ->).
assert(Tr:Yeg9 q=true).
{ apply List.forallb_forall with(x:=q)in Tracked;[|exact In].
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];
cbn[Yemd]in Tracked;rewrite Alloc in Tracked;exact Tracked. }
destruct(Yo9 Yeg9 body t u q(w2n h)tracked_observer_checked(proj1 Mt)
Fl ltac:(exists h;split;[exact Ht|lia])Rloc Tr)as(hu&Hu&Low&High).
destruct(Yefy u v f args b ls rt ret hu Alloc Mu Enter Run Hu High)as(_&Keep&_).
cbv beta;rewrite(Keep x ltac:(lia));exact Pu.
*pose proof Shapes as Shq;apply List.forallb_forall with(x:=q)in Shq;[|exact In].
cbn in Cal;apply Bool.orb_true_iff in Cal;rewrite !bool_decide_spec in Cal;destruct Cal as[->| ->].
-- exact(slot_memcpy q args In Shq Here).
-- exact(slot_keccak q args Shq Here).
Qed.
Theorem Yhnr a:
(forall q,List.In q Yhng ->Yhnk q=true ->YdW body t P q) ->
caller_path Ylc Yjz a YuR t ->memory a x=memory t x.
Proof.
intros Stores Path;pose proof(Yhnq Stores)as Ok.
apply(Yegv body t P Ylc
ltac:(intros s0 t0 E;cbv beta;rewrite(f_equal(@memory _ _)E:memory t0=memory s0);auto)
(fun _ _ _ _ _=>eq_refl)(fun _ _ _=>eq_refl)(fun _ _ _ _ _ _=>eq_refl)Yjz a _ t Path(reached_root _ _)Ok);reflexivity.
Qed.
Theorem Yhns a:caller_path Ylc Yjz a YuR t ->memory a x=memory t x.
Proof. apply Yhnr;intros q _;apply Yhnp. Qed.
End Slots.
End QcFS.

Module QcFT.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import Qa7X QcX Qdl Qa7Y QcS QaG QY QhP QaB QcK Qaw Qhm Qit Qbi.
Definition copy_count:prog 64:=Store(increment(strlit "te")(n2w 152))(YvX 280).
Definition Yhnt:prog 64:=Store(increment(strlit "te")(n2w 144))(YvX 272).
Definition Yhnu:exp 64:=Cmp asm.NotEqual(Var Local(strlit "issc"))(Const(n2w 0)).
Definition Yhnv:=If Yhnu(Seq Yhnt copy_count)Skip.
Definition Yhnw:=match find_binding(strlit "issc")Yal with Some(DecCall _ _ _ _(Seq _ q))=>q|_=>Skip end.




Local Opaque Yi evaluate Yhnw.
Lemma Yhnx {F} (s t:state 64 F)ret:
evaluate(Yh guestFn_tx_is_setcode,s)=(Some(panSem.Return ret),t) ->
exists tag,eval s(YvX 0)=Some(ValWord tag) /\ret=ValWord(if decide(tag=n2w 4)then n2w 1 else n2w 0).
Proof.
intro E;
change(evaluate(Seq(If(Cmp asm.Equal(YvX 0)(Const(n2w 4))) (panLang.Return(Const(n2w 1)))Skip)(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
fold(eval s(YvX 0))in E;destruct(eval s(YvX 0))as[[[tag]| |]|]eqn:Tag;try discriminate E.
exists tag;split;[reflexivity|];cbn[asm.word_cmp ValWord]in E;destruct(decide(tag=n2w 4))as[->|Neq].
- change(evaluate(panLang.Return(Const(n2w 1)),s))with(evaluate(panLang.Return(Const(n2w 1)),s))in E.
rewrite(evaluate_eqn(panLang.Return _))in E;injection E as<- _;reflexivity.
- assert(Off:bool_decide(tag=n2w 4)=false)by(destruct(bool_decide(tag=n2w 4))eqn:O;[apply bool_decide_spec in O;contradiction|reflexivity]).
rewrite Off in E;rewrite(evaluate_eqn Skip)in E;cbn[evaluate_body]in E;rewrite(evaluate_eqn(panLang.Return _))in E;injection E as<- _;reflexivity.
Qed.

Import Qa0 QdU.
Lemma Yhny {F} (s t:state 64 F):
evaluate(copy_count,s)=(None,t) ->
exists te count,Ya s(strlit "te")te/\eval s(YvX 280)=Some(ValWord count) /\Yj t te 152=panSem.Word count.
Proof.
intro E;destruct(YtD _ _ _ _ E)as(v&V).
destruct(Yg0 _ _ _ V)as(count& ->).
destruct(FLOOKUP(locals s)(strlit "te"))as[[[te]| |]|]eqn:Te.
- pose proof(YbH _ _ _ _ _ _(Ybd s _ te(n2w 152)Te)V E)as(_&Store&_).
exists te,count;auto.
- unfold copy_count in E;rewrite evaluate_eqn in E;cbn[evaluate_body increment eval OPT_MMAP option.OPTION_BIND]in E;rewrite Te in E;discriminate E.
- unfold copy_count in E;rewrite evaluate_eqn in E;cbn[evaluate_body increment eval OPT_MMAP option.OPTION_BIND]in E;rewrite Te in E;discriminate E.
- unfold copy_count in E;rewrite evaluate_eqn in E;cbn[evaluate_body increment eval OPT_MMAP option.OPTION_BIND]in E;rewrite Te in E;discriminate E.
Qed.
End QcFT.

Module QcFU.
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
Import QJ QG QN QT Qaf Qbr QaD QU.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QNy Qb1o QQ QZ Qa0 QaN Qaa.
Import alist.
Import QcFT Qa7Y QY Qag Qa0 Qafw Q6s.

Lemma Yhnz {F}(s t:state 64 F)tx pc ls rt v:
code s=Yi ->Ya s(strlit "tx")tx ->Yj s tx 0<>panSem.Word(n2w 4) ->
QJ.entry_call s(strlit "tx_is_setcode")[Var Local(strlit "tx")]pc ls rt ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
v=ValWord(n2w 0) /\memory t=memory s.
Proof.
intros C Tx Diff(vs&Args&L&_)Run.
cbn[extra.OPT_MMAP eval]in Args;rewrite Tx in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "tx_is_setcode")=Some([(strlit "tx",One)],(Yh guestFn_tx_is_setcode,One)))by(vm_compute;reflexivity).
destruct(YdU4 s _ _ _ _ _ _ _ _ C Fn L)as(-> & -> & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(T:Ya en(strlit "tx")tx)by(unfold Ya,en;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Yhnx en t v Run)as(tag&Read& ->).
assert(Tag:Yj s tx 0=panSem.Word tag)by(exact(YbCa en tx 0 tag T Read)).
split;[destruct(decide(tag=n2w 4))as[->|];[contradiction|reflexivity]|].
exact(f_equal fst(Yf5(fun _=>false)ltac:(intros f Bad;discriminate Bad)
(Yh guestFn_tx_is_setcode)eq_refl en t _ C Run)).
Qed.
End QcFU.

Module QcFV.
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
Import QU QcFS QcFT QcFU Qci Qbr Qam QGR Qa2 Qel Qka QaN QQ Qaa QJ Qaf QY QN Qow Qjd.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yho0:=before_mark Ylc Yhnw.
Definition Yho1:=DecCall(strlit "issc")One(strlit "tx_is_setcode")[Var Local(strlit "tx")]
(Seq Yhnv Yho0).
Definition Yho2(q:prog 64):bool:=match q with
|panLang.Store dst _=>match Yyi(strlit "te")dst with Some n=>n=?152|None=>false end
|_=>false end.
Example listed_guard_sites:
binding_before_sites(Yfe "issc")Yho2 Y29=Some Yho1/\
forallb(fun q=>negb(Yho2 q))(subs Yho0)=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem Yho3 {F}(t:state 64 F):
mapped t ->
(forall s,caller_path(Yfe "issc")Yho1 s Y29 t ->
exists tx,Ya s(strlit "tx")tx/\Yj s tx 0<>panSem.Word(n2w 4)) ->
forall u,~reached Y29 t copy_count u.
Proof.
intros M NonType u At.
assert(Lex:lreach Y29 t copy_count u)by(exact(slot_te_in_root t M _ _ u At eq_refl)).
destruct listed_guard_sites as(Find&NoLater).
destruct(YeaI _ _ _ _ t u _ Find Lex eq_refl)as(s&Path&Tail).
destruct(NonType s Path)as(tx&Name&Diff).
destruct(YmY _ _ _ _ _ _ _ _ Tail)as[(Bad&_)|(pc&ls&rt&val&z&Ent&Run&_&Way)];[discriminate Bad|].
pose proof(YP _ _(proj1 M)_ _(cut_path_reaches _ _ _ _ _ Path))as C.
destruct(Yhnz s z tx pc ls rt val C Name Diff Ent Run)as(-> &_).
destruct(lreach_seq _ _ _ _ _ Way)as[(Bad&_)|[Inside|(last&_&Later)]];[discriminate Bad| |].
- destruct(YdOL _ _ _ _ _ _ Inside)as[(Bad&_)|(w&Guard&Child)];[discriminate Bad|].
assert(Off:w=n2w 0).
{ unfold Yhnu in Guard;cbn[eval set_var set_locals locals]in Guard;rewrite FLOOKUP_UPDATE in Guard;injection Guard;auto. }
subst w;change(lreach panLang.Skip(set_var(strlit "issc")(ValWord(n2w 0))(set_locals(locals s)z))copy_count u)in Child.
pose proof(lreach_sub _ _ _ _ Child)as Bad;destruct Bad as[Bad|[]];discriminate Bad.
- pose proof(lreach_sub _ _ _ _ Later)as Member.
apply List.forallb_forall with(x:=copy_count)in NoLater;[discriminate NoLater|exact Member].
Qed.
End QcFV.

Module QcFW.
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
Import QU QcFS QcFT QaN Qan Qcb QQ Qad Qae QZ QYM Qjd QoO QY QJ Qaf QN Qow.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yho4 q:=match q with
|panLang.Store dst _=>match Yyi(strlit "te")dst with
|Some off=> (off+8<=?152) || (152<?off)|None=>true end
|_=>true end.
Example listed_count_writers:filter(fun q=>Yhnk q&&negb(Yho4 q))Yhng=[copy_count].
Proof. vm_compute;reflexivity. Qed.

Theorem Yho5 {F}(t a:state 64 F)h te st pad:
mapped t ->Yo t h ->w2n h<=w2n Yz ->Yb4 t st pad YG ->
Ya t(strlit "te")te ->w2n YG<=w2n te ->w2n te+200<=w2n h ->
YtJ Yhni t ->(forall u,~reached Y29 t copy_count u) ->
caller_path Ylc Yjz a YuR t ->Yj a te 152=Yj t te 152.
Proof.
intros M H Lim Layout Te Low Room Good No Path;set(x:=(te+n2w 152)%w).
assert(Pos:w2n x=w2n te+152)by(unfold x;apply Yq;pose proof(w2n_lt h);lia).
change(memory a x=memory t x).
apply(Yhnr t h st pad x M H Lim Layout ltac:(lia)ltac:(lia)a);[|exact Path].
intros q InQ Site;destruct(Yho4 q)eqn:Other.
- apply(Yhno t te x M Te Good q Site);intros c v ->Size.
cbn[Yho4 Yyi]in Other;destruct(decide _)in Other;[|contradiction].
apply Bool.orb_true_iff in Other as[A|B];[apply N.leb_le in A|apply N.ltb_lt in B];
pose proof(w2n_lt h);split;[lia|left;lia|lia|right;lia].
- assert(InBad:List.In q(filter(fun q=>Yhnk q&&negb(Yho4 q))Yhng)).
{ apply filter_In;split;[exact InQ|rewrite Site,Other;reflexivity]. }
rewrite listed_count_writers in InBad;destruct InBad as[<-|[]].
intros u r z At _ _ _;exact(False_rect _(No u At)).
Qed.
End QcFW.

Module QcFX.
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
Import QB4 QNy Qbw Qan Qcb Qad Qae QZ QoO QRY QU QcFS QcFT QcFU Qci Qbr Qam QGR Qa2 Qel Qka QaN QQ Qaa QJ Qaf QY QN Qow Qjd.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcFV QcFW QYM.
Lemma Yho6 {F} root(start:state 64 F)P early late p q:
first_before early late p=Some q ->spine_ok root start P late p ->spine_ok root start P early p.
Proof.
induction p;cbn[first_before spine_ok];intros Found Ok;
lazymatch type of Found with context[if early ?node then _ else _]=>destruct(early node)eqn:Hit end;try exact I;
lazymatch type of Found with context[if late ?node then _ else _]=>destruct(late node)eqn:Stop end;try discriminate Found.
all:try solve[apply IHp;assumption].
all:destruct Ok as[Head Tail];split;[exact Head|first[eapply IHp2|eapply IHp];eassumption].
Qed.
Example listed_tag_prefix:
first_before(Yfe "issc")Ylc Y29=Some Yho1/\
spine_slot(Yfe "issc")(strlit "tx")Y29=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem Yho7 {F}(t s:state 64 F)h te tx st pad:
mapped t ->Yo t h ->w2n h<=w2n Yz ->Yb4 t st pad YG ->
YtJ Yhni t ->Ya t(strlit "te")te ->Ya t(strlit "tx")tx ->
w2n YG<=w2n tx ->w2n tx+8<=w2n te ->w2n te+200<=w2n h ->
caller_path(Yfe "issc")Yho1 s Y29 t ->
Ya s(strlit "tx")tx/\Yj s tx 0=Yj t tx 0.
Proof.
intros M H Lim Lay Good Te Tx Low Older Room Path.
destruct listed_tag_prefix as(Find&Slots).
split;[unfold Ya;rewrite(Yxv _ _ _ _ _ _ Path Slots);exact Tx|].
unfold Yj;rewrite(proj1 WORD_ADD_0).
set(P:=fun u:state 64 F=>memory u tx=memory t tx).
assert(Ok:spine_ok Y29 t P Ylc Y29).
{ apply(Yhnq t h st pad tx M H Lim Lay Low ltac:(lia)).
intros q Member Site;apply(Yhno t te tx M Te Good q Site);intros c v Eq Size.
pose proof(w2n_lt h);split;[lia|right;lia]. }
apply(YeaR Y29 t P ltac:(intros u v Eq Pu;unfold P in*;rewrite(f_equal(@memory _ _)Eq:memory v=memory u);exact Pu)
_ _ _ _ _ Path(reached_root _ _)(Yho6 _ _ P _ _ _ _ Find Ok));reflexivity.
Qed.
Theorem Yho8 {F}(t a:state 64 F)h te tx st pad:
mapped t ->Yo t h ->w2n h<=w2n Yz ->Yb4 t st pad YG ->
YtJ Yhni t ->Ya t(strlit "te")te ->Ya t(strlit "tx")tx ->
w2n YG<=w2n tx ->w2n tx+8<=w2n te ->w2n te+200<=w2n h ->
Yj t tx 0<>panSem.Word(n2w 4) ->Yj t te 152=panSem.Word(n2w 0) ->
caller_path Ylc Yjz a YuR t ->Yj a te 152=panSem.Word(n2w 0).
Proof.
intros M H Lim Lay Good Te Tx Low Older Room Different Zero Path.
transitivity(Yj t te 152);[apply(Yho5 t a h te st pad M H Lim Lay Te ltac:(lia)Room Good);[|exact Path]|exact Zero].
apply(Yho3 t M);intros s Way.
destruct(Yho7 t s h te tx st pad M H Lim Lay Good Te Tx Low Older Room Way)as(Name&Same).
exists tx;rewrite Same;auto.
Qed.
End QcFX.

Module QcFY.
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
Import QJ QG QN QT Qaf Qbr QaD QU.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QNy Qb1o QQ QZ Qa0 QaN Qaa Qb2g QiA Qox Qb3B QoO QaK QbX3 QEH Qam QbX5 Q0b Qb2i Qch QbWg QfF QvJ Qah Qag.
Definition Yho9(e:exp 64):option N:=
match vsize[]e with Some n=>Some n|None=>value_bound e end.
Lemma YhoA {F}(s:state 64 F)e v n:YtJ YnU s ->
Yho9 e=Some n ->eval s e=Some v ->list.LENGTH(flatten v)<=n.
Proof.
intros Good Bound E;unfold Yho9 in Bound;destruct(vsize[]e)eqn:Static.
- injection Bound as<-;rewrite(Ydj3[]s e v n0 ltac:(intros x sh Bad;discriminate Bad)E Static);lia.
- rewrite Qox.LENGTH_length;exact(YdB2 s e n v Good Bound E).
Qed.
Fixpoint bounded_record_prefix(n:nat)(key:mlstring)(limit:N)(mark:prog 64->bool)(p:prog 64)
:option(prog 64):=match n with O=>Some p|S rest=>match p with Seq put tail=>
if mark p then None else match Yene key put with Some(off,e)=>
match Yho9 e with Some count=>if w2n off+8*count<=?limit then bounded_record_prefix rest key limit mark tail else None
|None=>None end|None=>None end|_=>None end end.
Theorem YhoB {F} n key limit mark p tail:
bounded_record_prefix n key limit mark p=Some tail ->forall(s cut:state 64 F)base a,
mapped s ->YtJ YnU s ->Ya s key base ->
w2n base+limit<=w2n a ->evaluate(before_mark mark p,s)=(None,cut) ->
exists u,reached p s tail u/\evaluate(before_mark mark tail,u)=(None,cut) /\
locals u=locals s/\globals u=globals s/\memory u a=memory s a.
Proof.
revert p;induction n as[|n IH];intros p;cbn[bounded_record_prefix];intros Found s cut base a M Good K High Run.
- injection Found as ->;exists s;repeat split;try assumption;apply reached_root.
- destruct p;try discriminate Found;destruct(mark(Seq p1 p2))eqn:Off in Found;[discriminate Found|].
destruct(Yene key p1)as[[w rhs]|]eqn:Id in Found;[|discriminate Found].
destruct(Yho9 rhs)as[count|]eqn:Width in Found;[|discriminate Found].
destruct(w2n w+8*count<=?limit)eqn:Bound in Found;[apply N.leb_le in Bound|discriminate Found].
cbn[before_mark]in Run;rewrite Off in Run;destruct(Ya4 _ _ _ _ Run)as(mid&Put&Rest).
pose proof(Yenf _ _ _ _ Id)as ->.
destruct(Y0g _ _ _ _ Put)as(v&Val).
pose proof(YhoA s rhs v count Good Width Val)as Len.
destruct(YepL s mid _ rhs(base+w)%w v M(Ybd s _ _ w K)Val Put)as(G&W).
assert(D:w2n(base+w)%w=w2n base+w2n w)by(rewrite<-(n2w_w2n w)at 1;apply Yq;pose proof(w2n_lt a);lia).
specialize(W a ltac:(rewrite D;lia)).
pose proof(proj1(Ybj _ _ _ _ Put))as L.
assert(Km:Ya mid key base)by(unfold Ya;rewrite L;exact K).
assert(Gm:YtJ YnU mid)by(unfold YtJ;rewrite L;exact Good).
destruct(IH _ Found mid cut base a(YQ _ _ _ _ Put M)Gm Km High Rest)as(u&Site&E&Lu&Gu&Wu).
exists u;split;[eapply Yn;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Put]|exact Site]|].
split;[exact E|];rewrite Lu,Gu,Wu;auto.
Qed.
Example environment_authorization_fields:
bounded_record_prefix 6(strlit "te")152 YCZ Ybx8=Some YgQX.
Proof. vm_compute;reflexivity. Qed.
Theorem YhoC {F}(s u:state 64 F)te:
mapped s ->YtJ YnU s ->Ya s(strlit "te")te ->w2n te+152<dimword 64 ->
caller_path YCZ Yng u Ybx8 s ->
memory u(te+n2w 152)%w=memory s(te+n2w 152)%w.
Proof.
intros M Good Te Fit Path;set(a:=(te+n2w 152)%w).
assert(Pos:w2n a=w2n te+152)by(unfold a;apply Yq;lia).
destruct(YfH _ _ _ _ _ Path)as(cut&Run&Same).
destruct(YhoB _ _ _ _ _ _ environment_authorization_fields s cut te a M Good Te ltac:(lia)Run)
as(mid&Visit&Tail&_&_&Words).
destruct array_cut_shapes as(_&_&_&Find&_&_&Mark).
destruct(Yenh _ _ _ _ Find mid cut Tail)as(at_array&last&Way&Rem&Mem&_).
rewrite(before_target _ _ Mark),evaluate_eqn in Rem;injection Rem as<-.
assert(C:code mid=Yi)by(exact(YP _ _(proj1 M)_ _ Visit)).
destruct environment_count_cut as(_&_&Check).
assert(No:YbkB YgQX mid a(fun _=>false))by(intros f vs pc ls rt Bad;discriminate Bad).
pose proof(YgPW _ _ _ mid a _ _ _ _ C(YcSp _ _ mid a C No 8)Way(reached_root _ _)Check)as Word.
change(memory u a=memory s a);rewrite<-(f_equal fst Same:memory cut=memory u),Mem,Word;exact Words.
Qed.
Import Qb1p QYM QaY Qab Qka Qad Qae.
Theorem YhoD {F}(s u t:state 64 F)te array n:
mapped s ->YtJ YnU s ->Ya s(strlit "te")te ->
w2n te+200<=w2n array ->
caller_path YCZ Yng u Ybx8 s ->
Yo u array ->w2n array<=w2n Yz ->Ya u(strlit "nal")(n2w n) ->
(n+1)*8<dimword 64 ->
follows_route(binding_tail::Ybw8)Yng u YuR t ->
memory t(te+n2w 152)%w=memory s(te+n2w 152)%w.
Proof.
intros M Good Te Gap Path Hu Limit Nal Fit(q&b& [= <-] &Edge&Build).
pose proof(path_mapped _ _ _ _ M(cut_path_reaches _ _ _ _ _ Path))as Mu.
destruct(Ybwj u b array n(proj1 Mu)Hu Limit Nal Fit Edge)as(Arr&_&_&Mem&_).
assert(Off:w2n(te+n2w 152)%w=w2n te+152)by(apply Yq;pose proof(w2n_lt array);lia).
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _(reached_root _ _)Edge))).
rewrite(Yeld b t array(te+n2w 152)%w Mb Arr ltac:(lia)Build),Mem.
exact(YhoC s u te M Good Te ltac:(pose proof(w2n_lt array);lia)Path).
Qed.
Import QaNT QY.
Example environment_allocation_sizes:decls_good YnU Yd9=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YhoE {F}(e u t:state 64 F)te array n:
mapped e ->YtJ YnU e ->Yo e te ->aligned 3 te ->
w2n te+200<=w2n array ->
caller_path YCZ Yng u Yd9 e ->
Yo u array ->w2n array<=w2n Yz ->Ya u(strlit "nal")(n2w n) ->
(n+1)*8<dimword 64 ->
follows_route(binding_tail::Ybw8)Yng u YuR t ->
Yj t te 152=Word(n2w 0).
Proof.
intros M Good Hp Al Room Path Hu Limit Nal Fit Route.
pose proof(proj2 after_edit_shape)as Shape;rewrite Shape in Path.
destruct(YO7 YCZ Yng u e(strlit "te")One(strlit "te_new") []Ybx8 eq_refl Path)as(pc&ls&rt&val&z&Ent&Run&Edge&Tail).
destruct Ent as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "te_new")=Some([],(Yh guestFn_te_new,One)))by(vm_compute;reflexivity).
pose proof(Yai e _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
destruct(YcRa(set_locals ls(dec_clock e))z te val(proj1 M)Hp Al
ltac:(pose proof(w2n_lt array);lia)Run)as(-> &Zero).
lazymatch type of Tail with caller_path _ _ _ _ ?state=>set(b:=state)in*end.
rewrite<-Shape in Edge.
pose proof(reached_child _ _ _ _ _ _(reached_root _ _)Edge)as At.
pose proof(proj1(YcM2 YnU guest_sizes_good _ _ _ _(proj1 M)environment_allocation_sizes Good At))as Gb.
assert(Tb:Ya b(strlit "te")te)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold Yj;rewrite(YhoD b u t te array n(path_mapped _ _ _ _ M At)Gb Tb Room Tail Hu Limit Nal Fit Route);exact Zero.
Qed.
End QcFY.

Module QcFZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl Qb0 QmP QaY Qbx QLK Qpp QZm QYb QIM Qaa Qa4 QbE QaV Qac QaM Qai QMx Qlz Qxr QiK QoG QUV Qcc QEH Qb0b Qjd Qb0f Qaf Qb0e Qb0s Qch Qao Qb0c QB4 Qb1r Qbw Qbg QaN Qkd Qka Qb0t Qbh Qsk Qbr.
Import alignment.
Import Qb1s QZ Qa2 QcH QcY Qdx Qeq Qax Qdd Qow Qae Qaw QbJ QDZ Qw5 Qbw QAv QdP Qah QagK Qasn QaO Qex QfE QyZ Qcb Qb0q Qo0 Qbc Qan Qa1 Q1P Qb1t QyI Qcc Qb1w Qb1u Qb1v Qag Qbh Qb0e Qka Qb0b Qb1r Qbg Qbr QB4 Qb0c Qb0f Qb0t Qb0s Qch QaN QcU QcG QEH.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qay QcN Qgf Qqr QBa QeT QfK Qg0 Qlt Qdj Qys Qxy Qsp QaH QsS Qah QbU QfB Qwd Qdl QqZ QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL Q9t Qxd QaD QS5 Q0F Q4v Q5E Qa2 Qds QtA Qel Qoo QaT QGR Q1P Qb0f Qkd Qb0r QFz QAV QaP Qbf Qn1 Qa7 Qb0s QB4 QG Qcc QcU Qad QtS QmY Qb0t Qbw Qb0u Qb1s Qb1t Qb1u Qb1v Qjd QEH QyI QJQ QiK Qb0b Qb0e Qka Qbh.
Import extra.
Import QG QJ Qbl QQ Qql QcT QmN QCl Qu2 QFv Qbx QU QN QT Qaw Qae QbJ Qay Qab Qa1 QdJ Qjp QdE QbV QrZ QaS Qao QcY Qaj Qau Qaf Qaa Qag Qbv QaM Qn1 QFf Qan Qcb Qj2 Qb27 Qb26 Qad Qb2G Q3S QiK Qbh Qa7 Qb0t QB4 QaN Qbr Qbf Qb1x Qai QEU QQK Qb2W Qb2X Qb2U Qvp Qb2R Qb2d Qka Qb2k QaNb Qb2g Qb0c Qb0e QBa QbQ Qb2I Qb1u Qb1w Qb1t Qb1s QQS Qa2 QdZ QcH QaG Qb3B.

Import Qb2C Qb29 QcFS QbX5 QbX4 QbX6 QbWq Q38 Q3o Qb2E QbWp QbWo Qb1y Qft Qq2 QbN Qcs Ql3 Qah Q0b QYM QEH QaY QNy QRY Qax QcG QoO Qam Qjd Qhm Qb2r Qb2f Qcz Qal4 QfO Qaq QRd Q33 Qiq QfM QxD QbH QjX Qcn QbX0 QaXN Q6s Qav QY QZ.
Open Scope N_scope.
Fixpoint route_marks_off(ds:list lexical_edge)(mark:prog 64->bool)(p:prog 64):bool:=match ds with
|[]=>true
|d::rest=>negb(mark p) &&(match d with seq_second|binding_tail|declaration_tail=>true|_=>false end) &&
match descend d p with Some q=>route_marks_off rest mark q|None=>false end end.
Example lr_checks:
first_before YCZ Ylc Yd9=Some Yng/\
first_before(Yfe "al_keys")Ylc Yng=Some YuR/\
route_marks_off(binding_tail::Ybw8)(Yfe "al_keys")Yng=true/\
spine_slot Ylc(strlit "al_addrs")YuR=true/\spine_slot Ylc(strlit "nal")YuR=true/\
spine_slot(Yfe "al_keys")(strlit "te")Yng=true/\
YjS[]YuR=true/\YhI YuR=true/\
excludes_site YlQ YDY YuR=true/\
forallb(YaG(Yfe "m")QcG.writer_family)(functions guestAst)=true/\
Yfe "m" Yjz=true/\
keeps_key(strlit "heap_ptr")(fun _=>false)YTe=true/\
decls_good Yhni QG.entry_call=true/\
spine_slot Ylc(strlit "nkeys")YuR=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma YhoF {F} mark target(u s:state 64 F)k sh e b:mark(Dec k sh e b)=false ->
caller_path mark target u(Dec k sh e b)s ->exists v,eval s e=Some v/\sh=shape_of v/\caller_path mark target u b(set_var k v s).
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.

Lemma YhoG {F} ds mark goal(t:state 64 F):forall p s,route_marks_off ds mark p=true ->unique_route ds mark p goal ->
caller_path mark goal t p s ->follows_route ds p s goal t.
Proof.
induction ds as[|d rest IH];intros p s Off U Path.
- cbn[unique_route]in U;destruct U as[->Mk].
inversion Path;subst;first[split;reflexivity|congruence].
- cbn[route_marks_off]in Off;repeat rewrite andb_true_iff in Off;destruct Off as((Nm&Kd) &Rest).
apply negb_true_iff in Nm.
cbn[unique_route]in U;destruct(descend d p)as[q|]eqn:D;[|contradiction].
destruct d;try discriminate Kd;destruct p;try discriminate D;cbn[descend]in D;injection D as<-.
+destruct(YxO _ _ _ _ _ _ Nm Path)as(mid&E&P').
exists p2,mid;split;[reflexivity|split;[exact(seq_right_run _ _ _ _ E)|exact(IH _ _ Rest(proj2 U)P')]].
+destruct(YhoF _ _ _ _ _ _ _ _ Nm Path)as(v&Ev&Sh&P').
eexists _,_;split;[reflexivity|split;[exact(dec_run _ _ _ _ _ _ Ev Sh)|exact(IH _ _ Rest(proj2 U)P')]].
+destruct(YO7 _ _ _ _ _ _ _ _ _ Nm Path)as(pc&ls&rt&val&z&_&_&Edge&P').
eexists _,_;split;[reflexivity|split;[exact Edge|exact(IH _ _ Rest(proj2 U)P')]].
Qed.

Definition YhoH(p:prog 64):=match p with
|DecCall k One f _ _=>bool_decide(k=strlit "al_addrs") &&bool_decide(f=strlit "alloc")
|_=>false end.
Example array_alloc_closed:
forallb(YaG YhoH YlV)(functions guestAst)=true/\
forallb(YaG YhoH Yje)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YhoI {F}(start u:state 64 F)lower hp:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->reached QG.entry_call start Yng u ->
lower<=clock u ->Yo u hp ->aligned 3 hp/\w2n hp<=w2n Yz.
Proof.
intros M B U P At Cut Ptr.
destruct array_alloc_closed as(C&I).
assert(A:Y8 u).
{ refine(YkR YhoH start u Yng lower C I eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct A as(h&fp&sp& (H&_) &_&Lim&_&_&_&Al&_).
unfold Yo in Ptr;rewrite Ptr in H;injection H as<-;exact(conj Al Lim).
Qed.

Lemma YhoJ {F}(a sn s1:state 64 F)mv tab:
mapped a ->Yo a mv ->w2n mv<=w2n Yz ->reached Yjz a Yto sn ->
child_run Yto sn YKq s1 ->Yo sn tab ->
(forall k,k<>strlit "aa" ->k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals a)k) /\w2n mv+176<=w2n tab<=w2n Yz/\
forall x,w2n x+8<=w2n mv ->memory s1 x=memory a x.
Proof.
intros M H Lim At Edge Htab.
destruct(Yend a sn(proj1 M)At)as(cont&bound& [= <-] &Binds&Tail).
change(follows_route(List.repeat seq_second 7)YZv bound Yto sn)in Tail.
change(child_run(DecCall(strlit "m")One(strlit "msg_new")[]YZv)a YZv bound)in Binds.
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
assert(Diff:forall ls rt,~QJ.entry_call a(strlit "msg_new")[]YZv ls rt).
{ intros ls rt(vs&_&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as E;vm_compute in E;discriminate. }
destruct(Yenz a bound(strlit "m")(strlit "msg_new")[]YZv mv M H Lim eq_refl Diff Binds)
as(pc&ls&rt&ret&z& (vs&Args&Look&Tick) &Run& -> &Older&top&Top&Grow&Max).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(msg_new_heap(set_locals ls(dec_clock a))z ret mv(proj1 M)H Run)as(Nxt& ->).
set(b:=set_var(strlit "m")(ValWord mv)(set_locals(locals a)z))in*.
assert(Mb:mapped b)by(exact(YQ _ _ _ _ Run M)).
destruct(Yenj 7(strlit "m")176(fun _=>false)YZv Yto message_stores_checked b sn mv Tail Mb
ltac:(apply YaS)ltac:(change(w2n Yz)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia))
as(Lsn&Gsn&_&_&Low).
unfold Yo in Htab;rewrite Gsn in Htab;change(Yo z tab)in Htab.
unfold Yo in Nxt,Htab;rewrite Htab in Nxt;injection Nxt as Eq.
assert(Room:w2n mv+176<=w2n tab).
{ rewrite Eq;apply(YelJ mv(n2w 176));change(w2n(n2w 176:word 64))with 176;
change(w2n Yz)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia. }
change(Yo z top)in Top;unfold Yo in Top;rewrite Htab in Top;injection Top as<-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Faa:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
assert(Daa:forall ls rt,~QJ.entry_call sn(strlit "htab_new")(YGv 20 32)YKq ls rt).
{ intros ll rr(vv&_&L&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Faa L)as E;vm_compute in E;discriminate. }
rewrite aa_node_shape in Edge.
destruct(Yenz sn s1(strlit "aa")(strlit "htab_new")(YGv 20 32)YKq tab Ms ltac:(unfold Yo;rewrite Gsn;exact Htab)Max eq_refl Daa Edge)
as(pc2&ls2&rt2&ret2&z2&_&_&E2&Old2&_).
split;[intros k Ka Km;rewrite E2,Ygt by(intro Q;apply Ka;exact(eq_sym Q));change(FLOOKUP(locals sn)k=FLOOKUP(locals a)k);rewrite Lsn;unfold b;rewrite Ygt by(intro Q;apply Km;exact(eq_sym Q));reflexivity|].
split;[lia|intros x X;rewrite(Old2 x ltac:(lia)),(Low x ltac:(lia));exact(Older x X)].
Qed.

Example loop_keeps:
QcH.keeps_local(strlit "al_addrs")YTe=true/\QcH.keeps_local(strlit "nal")YTe=true/\
forallb(Qah.entry_ok(strlit "heap_ptr")(fun _=>false))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

 
Lemma YhoK {F}(u t:state 64 F)array n:
code u=Yi ->Yo u array ->w2n array<=w2n Yz ->Ya u(strlit "nal")(n2w n) ->(n+1)*8<dimword 64 ->
follows_route(binding_tail::Ybw8)Yng u YuR t ->
Yo t(Yab array(n2w((n+1)*8))) /\Ya t(strlit "al_addrs")array/\Ya t(strlit "nal")(n2w n) /\
w2n array+(n+1)*8<=w2n(Yab array(n2w((n+1)*8))) /\w2n(Yab array(n2w((n+1)*8)))<=w2n Yz.
Proof.
intros C H Fit Nl Small(q&u1& [= <-] &Edge&Path).
destruct(Ybwj u u1 array n C H Fit Nl Small Edge)as(A&Room&Limit&_&G&L).
destruct loop_keeps as(Ka&Kn&Closed).
assert(Kloop:Qah.keeps_key(strlit "heap_ptr")(fun _=>false)YTe=true)by(vm_compute;reflexivity).
rewrite address_builder_code in Path.
destruct Path as(q2&w1& [= <-] &E1&q3&w2& [= <-] &E2&q4&w3& [= <-] &E3&q5&w4& [= <-] &E4&_& ->).
inversion E1;subst;match goal with S:?l=(None,_)|- _=>lazymatch l with context[Ybva]=>
destruct(Ybj _ _ _ _ S)as(L1&G1)end end.
inversion E2;subst;inversion E3;subst.
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root Yng u)Edge)E1)E2)E3)as Rst.
pose proof(YP _ _ C _ _ Rst)as Cst.
inversion E4;subst;match goal with R:?f(YTe,?st)=(None,?fin)|- _=>
pose proof(Yap(strlit "heap_ptr")(fun _=>false)Closed(YTe,st)Cst Kloop _ _ R)as Kh;
pose proof(YeG(strlit "al_addrs")(YTe,st)Ka _ _ R(or_introl eq_refl))as La;
pose proof(YeG(strlit "nal")(YTe,st)Kn _ _ R(or_introl eq_refl))as Ln end.
cbn[snd]in Kh,La,Ln.
split;[|split;[|split;[|split;[exact Room|exact Limit]]]].
- unfold Yo;rewrite Kh;change(FLOOKUP(globals w1)(strlit "heap_ptr")=Some(ValWord(Yab array(n2w((n+1)*8)))));
rewrite G1,G,FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|contradiction No;reflexivity].
- unfold Ya;rewrite La,!Ygt by(unfold YuQ;discriminate);rewrite L1,L,FLOOKUP_UPDATE.
destruct(decide _)as[_|No];[reflexivity|contradiction No;reflexivity].
- unfold Ya;rewrite Ln,!Ygt by(unfold YuQ;discriminate);rewrite L1,L,FLOOKUP_UPDATE.
destruct(decide _)as[Q|_];[discriminate Q|exact Nl].
Qed.


Lemma YhoL(array:word 64)j:w2n array+8*j+8<dimword 64 ->w2n(Ygp array(n2w j)8)=w2n array+8*j.
Proof. intros B;unfold Ygp;rewrite word_mul_n2w,Yq;lia. Qed.

 
Definition YhoM {F}(u:state 64 F)(array:word 64):=exists n be key,
Ya u(strlit "nal")(n2w n) /\(n+1)*8<dimword 64/\
FLOOKUP(globals u)(strlit "be")=Some(ValWord be) /\memory u(be+n2w 32)%w=panSem.Word key/\
w2n key+27<=w2n array/\w2n YG<=w2n key/\
(0<n ->exists tx records,Ya u(strlit "tx")tx/\YRB u tx records array array n/\
Yj u tx 216=panSem.Word(n2w n) /\Y9J u tx).

 
Theorem YhoN {F}(start e a:state 64 F)lower mv tx:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YtJ Yhni start ->
reached QG.entry_call start Yd9 e ->
caller_path Ylc Yjz a Yd9 e ->lower<=clock a ->
Yo a mv ->w2n mv<=w2n Yz ->
Ya e(strlit "tx")tx ->YgQR e tx(fun k=>w2n YG<=w2n k) ->
(forall u array,caller_path YCZ Yng u Yd9 e ->Yo u array ->
YhoM u array) ->
warming_listed_rows a/\exists k,Ya a(strlit "nkeys")(n2w k) /\k<=92274688.
Proof.
intros M B U Sv Gs Re Path Ta Ha Hl Tx K Inputs.
set(P0:=fun k:word 64=>w2n YG<=w2n k).
destruct lr_checks as(F1&F2&Off&SlA&SlN&SlTe&Marks&Pure&NoMem&ExM&ObsM&_&Decls&SlK).
destruct output_floor_checks as(_&Closed&_).
destruct(Ywy _ _ _ _ _ _ _ Path F1)as(u&PE&PU).
pose proof(Yn _ _ _ _ _ _ Re(cut_path_reaches _ _ _ _ _ PE))as Ru.
pose proof(YP _ _(proj1 M)_ _ Ru)as Cu.
assert(Tu:lower<=clock u)by(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ PU));lia).
destruct(Ybwm start u Yng M B eq_refl Ru)as(array&H&ArrLo&_).
assert(Hu:Yo u array)by exact H.
destruct(YhoI start u lower array M B U Sv Ru Tu Hu)as(Al&Lim).
destruct(Inputs u array PE Hu)as(n&be&key&Nl&Small&Be&Cell&Low&BeneK&Rows).
 
pose proof K as(L&_).
pose proof L as(p' &n' &ws&_&_&_&_&_& (hp&fp&sp&Ptr&Ok&Room&Region) &_).
assert(Band:YgQZ e tx hp).
{ split;[exact Room|].
intros q nn Bq Bn j J;destruct(YgQS e tx q nn j L Bq Bn J)as(hp' &fp' &sp' &Ptr' &_&_&Hi).
destruct Ptr as(Hp&_);destruct Ptr' as(Hp' &_);rewrite Hp in Hp';injection Hp' as<-;exact Hi. }
assert(He:exists h,Yo e h/\w2n hp<=w2n h/\w2n h<=w2n Yz).
{ exists hp;split;[exact(proj1 Ptr)|split;[lia|destruct Ok as(_&Up&_);change(w2n hp<=2952790016)in Up;change(w2n hp<=2952790016);lia]]. }
destruct(YgQb start e u tx hp P0 M Re PE Tx(proj2 K)Band He)as(Txu&Ku).
set(stop:=Yab array(n2w((n+1)*8))).
 
destruct(Ywy _ _ _ _ _ _ _ PU F2)as(t&PUT&PTA).
pose proof(YhoG _ _ _ t Yng u Off address_array_route PUT)as Route.
destruct(YhoK u t array n Cu Hu Lim Nl Small Route)as(Ht&Aat&Nat&RoomS&LimS).
fold stop in Ht,RoomS,LimS.
assert(ArrStop:w2n array<=w2n stop)by lia.
assert(Rows':n=0 \/exists records,Ya u(strlit "tx")tx/\YRB u tx records array stop n/\YgPu u records n P0).
{ destruct(N.eq_dec n 0)as[Z|NZ];[left;exact Z|right].
destruct(Rows ltac:(lia))as(tx' &records&Tx' &Ins&G216&_).
unfold Ya in Tx',Txu;rewrite Txu in Tx';injection Tx' as<-.
exists records;split;[exact Txu|split;[exact(YgQ2 u tx records array array stop n Ins ArrStop)|]].
destruct Ins as(B208&_&_).
pose proof(Ku records(n2w n)B208 G216)as Kr.
rewrite w2n_n2w,N.mod_small in Kr by(change(dimword 64)with 18446744073709551616 in*;lia);exact Kr. }
assert(KeyStop:w2n key+27<=w2n stop)by lia.
assert(Ss:w2n(Yab array(n2w((n+1)*8)))<=w2n stop)by(unfold stop;lia).
assert(Arr:YM7 t stop array(n+1) /\YgPv t array(n+1)P0).
{ destruct Rows' as[Z|(records&Txr&Ins&Kr)].
- exact(YgQ1 u t tx(n2w 0)array stop n be key P0 Cu Hu Lim Small Nl Be Cell KeyStop BeneK Ss(or_introl Z)Route).
- exact(YgQ1 u t tx records array stop n be key P0 Cu Hu Lim Small Nl Be Cell KeyStop BeneK Ss(or_intror(conj Txr(conj Ins Kr)))Route). }
destruct Arr as(Bounded&Keyed).
 
destruct(YgPr start u array M B Ru Hu)as(te0&Teu&TeR).
assert(Tet:Ya t(strlit "te")te0)by(unfold Ya in*;rewrite(Yxv _ _ _ _ _ _ PUT SlTe);exact Teu).
pose proof(Yn _ _ _ _ _ _ Ru(cut_path_reaches _ _ _ _ _ PUT))as Rt.
pose proof(path_mapped _ _ _ _ M Rt)as Mt.
pose proof(Yels start e YuR t M B Re
(Yn _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ PE)(cut_path_reaches _ _ _ _ _ PUT)))as Lay.
destruct(YcM2 Yhni guest_store_good QG.entry_call start YuR t(proj1 M)Decls Gs Rt)as(Gt&_).
 
assert(NoInit:forall q st args,reached YuR t q st ->YN q(strlit "mem_init")args ->False).
{ intros q st args R Here;pose proof(YaT _ _ Closed _ _ _ _(proj1 Mt)NoMem R)as Absent.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Absent. }
assert(Ft:YjA(Yks(w2n stop))t)by(exists stop;split;[exact Ht|lia]).
destruct(Ym9 YuR t(w2n stop)(proj1 Mt)NoInit(Yfe "m")ExM Marks Pure Ft Yjz a
(cut_path_reaches _ _ _ _ _ PTA)ObsM)as(ha&Hha&Lha&_).
unfold Yo in Ha;rewrite Ha in Hha;injection Hha as<-.
pose proof(path_mapped _ _ _ _ Mt(cut_path_reaches _ _ _ _ _ PTA))as Ma.
assert(Aa:Ya a(strlit "al_addrs")array)by(unfold Ya in*;rewrite(Yxv _ _ _ _ _ _ PTA SlA);exact Aat).
assert(Na:Ya a(strlit "nal")(n2w n))by(unfold Ya in*;rewrite(Yxv _ _ _ _ _ _ PTA SlN);exact Nat).
 
assert(Nk:exists k,Ya t(strlit "nkeys")(n2w k) /\k<=92274688).
{ destruct(N.eq_dec n 0)as[Z|NZ].
- subst n;exists 0;split;[exact(YemI u t array Cu Hu Lim Nl Route)|lia].
- destruct(Rows ltac:(lia))as(tx' &records&Tx' &Ins&G216&Lw).
exact(YemM u t tx' records array n be key Cu Hu Lim Small Tx' Nl Be Cell Low Ins(or_intror(conj Lw G216))Route). }
split;[|destruct Nk as(k&Nkt&Kb);exists k;split;[unfold Ya in*;rewrite(Yxv _ _ _ _ _ _ PTA SlK);exact Nkt|exact Kb]].
 
intros sn s1 tab Rsn Edge Htab.
destruct(YhoJ a sn s1 mv tab Ma Ha Hl Rsn Edge Htab)as(Loc&Room2&Older).
pose proof(path_mapped _ _ _ _ Ma(reached_child _ _ _ _ _ _ Rsn Edge))as M1.
exists(n2w n);split;[rewrite Loc by discriminate;exact Na|].
split;[rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616 in*;lia);change(dimword 64)with 18446744073709551616 in Small;lia|].
intros s j Ls Ms Ds Is J.
rewrite w2n_n2w,N.mod_small in J by(change(dimword 64)with 18446744073709551616 in*;lia).
destruct(Bounded j J)as(SlotRoom&key0&Mt0&K27).
destruct(Keyed j J)as(k0&Mk&Pk).
rewrite Mt0 in Mk;injection Mk as<-.
set(slot:=Ygp array(n2w j)8)in*.
assert(SlotOff:w2n slot=w2n array+8*j).
{ apply YhoL;change(dimword 64)with 18446744073709551616;change(w2n Yz)with 2952790016 in LimS;lia. }
assert(As:Ya s(strlit "al_addrs")array).
{ unfold Ya;rewrite(Ls(strlit "al_addrs")ltac:(discriminate)),Loc by discriminate;exact Aa. }
unfold P0 in Pk;change(w2n YG)with 2701132496 in Pk.
exists key0;split;[|split;[change(w2n(n2w 88:word 64))with 88;lia|lia]].
change(eval s(panLang.Load One(indexed_address(strlit "al_addrs")(strlit "i")8))=Some(ValWord key0)).
cbn[eval];rewrite(Yus s _ _ array(n2w j)8 As Is).
unfold mem_load;cbn[mem_load_f].
assert(Dom:pred_set.IN slot(memaddrs s)).
{ rewrite Ds,(proj2 M1).
unfold slot,Ygp;rewrite word_mul_n2w.
apply(Ydk3 array(j*8));[change(w2n YG)with 2701132496 in ArrLo;unfold sourceBase;lia|apply N.mod_mul;discriminate|
change scratchStart with 2952790016;change(w2n Yz)with 2952790016 in LimS;lia|exact Al]. }
assert(Wf:is_wf_shape(structs s)One=true)by reflexivity.
rewrite Wf;cbn[ValWord];fold slot.
destruct(classical_dec(pred_set.IN slot(memaddrs s)))as[_|No];[|contradiction].
assert(Mid:memory s slot=memory s1 slot).
{ apply Ms;unfold YB;change(w2n(n2w 88:word 64))with 88;change(w2n YG)with 2701132496 in ArrLo;lia. }
assert(Fr:memory a slot=memory t slot).
{ apply(Yhns t stop te0 Yc8 Yc7 slot Mt Ht LimS Lay Tet ltac:(lia)ltac:(lia)ltac:(lia)Gt a PTA). }
rewrite Mid,(Older slot ltac:(lia)),Fr,Mt0;reflexivity.
Qed.
End QcFZ.

Module QcFa.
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
Import QB4 QNy Qbw Qan Qcb Qad Qae QZ QoO QRY QU QcFS QcFT QcFU Qci Qbr Qam QGR Qa2 Qel Qka QaN QQ Qaa QJ Qaf QY QN Qow Qjd.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcFX QcFY QEH QcFZ QbX6 QbX5 Qb1p Q0b QaY QbWo QNK Qb1y QfO QG Qai Qab Qjd QYM Qox Qao Ql3 QcY Qa2 Qax Qdx Qft QbWq QcG QaM QT Qcv Qdy QDZ.
Example count_pointer_slots:
spine_slot YCZ(strlit "te")Ybx8=true/\
spine_slot(Yfe "al_keys")(strlit "tx")Yng=true/\
spine_slot Ylc(strlit "te")YuR=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma YhoO {F}(e u:state 64 F)te:
mapped e ->Yo e te ->
caller_path YCZ Yng u Yd9 e ->Ya u(strlit "te")te.
Proof.
intros M H Path;rewrite(proj2 after_edit_shape)in Path.
destruct(YO7 YCZ Yng u e(strlit "te")One(strlit "te_new") []Ybx8 eq_refl Path)
as(pc&ls&rt&val&z& (vs&_&L&_) &Run&_&Tail).
assert(Fn:FLOOKUP Yi(strlit "te_new")=Some([],(Yh guestFn_te_new,One)))by(vm_compute;reflexivity).
pose proof(Yai e _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
destruct(QDZ.new_environment_heap_prefix(set_locals ls(dec_clock e))z val(proj1 M)Run)as(h&Name& -> &_).
change(Yo e h)in Name;unfold Yo in H,Name;rewrite H in Name;injection Name as<-.
unfold Ya;rewrite(Yxv _ _ _ _ _ _ Tail(proj1 count_pointer_slots)).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem YhoP {F}(start e a:state 64 F)lower tx te:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YtJ YnU e ->YtJ Yhni start ->
reached QG.entry_call start Yd9 e ->caller_path Ylc Yjz a Yd9 e ->
lower<=clock a ->Ya e(strlit "tx")tx ->Yo e te ->w2n YG<=w2n tx ->
w2n tx+8<=w2n te ->Yj e tx 0<>panSem.Word(n2w 4) ->
(forall u array,caller_path YCZ Yng u Yd9 e ->Yo u array ->
exists n,Ya u(strlit "nal")(n2w n) /\(n+1)*8<dimword 64) ->
Ya a(strlit "te")te/\(forall mv,Yo a mv ->w2n te+200<=w2n mv) /\Yj a te 152=panSem.Word(n2w 0).
Proof.
intros M Base U P Ge Gs Re Path Time Tx Hte Low Old Tag Count.
pose proof(path_mapped _ _ _ _ M Re)as Me.
destruct lr_checks as(F1&F2&Off&_&_&SlTe&Marks&Pure&NoMem&ExM&ObsM&_&Decls&_).
destruct(Ywy _ _ _ _ _ _ _ Path F1)as(u&PE&PU).
destruct(Ywy _ _ _ _ _ _ _ PU F2)as(t&PT&PA).
pose proof(Yn _ _ _ _ _ _ Re(cut_path_reaches _ _ _ _ _ PE))as Ru.
pose proof(Yn _ _ _ _ _ _ Ru(cut_path_reaches _ _ _ _ _ PT))as Rt.
pose proof(path_mapped _ _ _ _ M Ru)as Mu.
pose proof(path_mapped _ _ _ _ M Rt)as Mt.
pose proof(YhoG _ _ _ t Yng u Off address_array_route PT)as Route.
destruct(Ybwm start u Yng M Base eq_refl Ru)as(array&Hu&_).
assert(Tu:lower<=clock u)by(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ PU));lia).
destruct(YhoI start u lower array M Base U P Ru Tu Hu)as(_&Limit).
destruct(Count u array PE Hu)as(n&Nal&Fit).
pose proof(YhoO e u te Me Hte PE)as Teu.
destruct(YgPr start u array M Base Ru Hu)as(te' &Te' &Room).
unfold Ya in Te';rewrite Teu in Te';injection Te' as<-.
destruct(Ybx7 start e Yd9 M Base eq_refl Re)as(h0&H0&_&Limit0&Al).
unfold Yo in Hte;rewrite Hte in H0;injection H0 as<-.
assert(Hlim:w2n te<=w2n Yz)by exact Limit0.
pose proof(YhoE e u t te array n Me Ge Hte Al Room PE Hu Limit Nal Fit Route)as Zero.
destruct(YhoK u t array n(proj1 Mu)Hu Limit Nal Fit Route)as(Ht&_&_&End&EndLim).
assert(Tet:Ya t(strlit "te")te)by(unfold Ya;rewrite(Yxv _ _ _ _ _ _ PT SlTe);exact Teu).
destruct count_pointer_slots as(_&TxS&TeS).
assert(Txt:Ya t(strlit "tx")tx).
{ unfold Ya;rewrite(Yxv _ _ _ _ _ _ PT TxS),(Yxv _ _ _ _ _ _ PE QbX6.environment_tx_slot);exact Tx. }
assert(Head:Yj t tx 0=Yj e tx 0).
{ unfold Yj;rewrite(proj1 WORD_ADD_0).
destruct Route as(q&b& [= <-] &Edge&Build).
destruct(Ybwj u b array n(proj1 Mu)Hu Limit Nal Fit Edge)as(Arr&_&_&Mem&_).
pose proof(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _(reached_root _ _)Edge))as Mb.
rewrite(Yeld b t array tx Mb Arr ltac:(lia)Build),Mem.
exact(YgQa start e u tx te M Re PE Hte Old Hlim). }
pose proof(Yels start e YuR t M Base Re
(Yn _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ PE)(cut_path_reaches _ _ _ _ _ PT)))as Lay.
pose proof(proj1(YcM2 Yhni guest_store_good _ _ _ _(proj1 M)Decls Gs Rt))as Gt.
split;[unfold Ya;rewrite(Yxv _ _ _ _ _ _ PA TeS);exact Tet|].
split.
{ intros mv Ha.
destruct output_floor_checks as(_&Closed&_).
assert(NoInit:forall q st args,reached YuR t q st ->YN q(strlit "mem_init")args ->False).
{ intros q st args R Here;pose proof(YaT _ _ Closed _ _ _ _(proj1 Mt)NoMem R)as Absent.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Absent. }
set(stop:=Yab array(n2w((n+1)*8)))in*.
assert(Ft:YjA(Yks(w2n stop))t)by(exists stop;split;[exact Ht|lia]).
destruct(Ym9 YuR t(w2n stop)(proj1 Mt)NoInit(Yfe "m")ExM Marks Pure Ft Yjz a
(cut_path_reaches _ _ _ _ _ PA)ObsM)as(h&Hha&Lha&_).
unfold Yo in Ha;rewrite Ha in Hha;injection Hha as<-;lia. }
exact(Yho8 t a _ te tx _ _ Mt Ht EndLim Lay Gt Tet Txt Low Old ltac:(lia)ltac:(rewrite Head;exact Tag)Zero PA).
Qed.
End QcFa.

Module QcFb.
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
Import QG QJ Qn1 Qaa QU Qam Qu2 QRY QNy Qka QaN QaY Qea QCl Qri QbWn QhQ Qan QaM Qai Qav QaXN QbWq QbX0 Qhm QQ QN QT Qau QY Q6s Qaj Qab Qad QZ QPk Qpl.
Open Scope N_scope.
Local Opaque guestAst Yi.



Import QcFO Q71 Q8y Q2N QcFP QbX6 QcFH QbWy QbWz Q0F Q0b QEH QbWo QbX5 QNK QFN QbWq QbX4 QcFQ Qcz Qax Qa7 QaM QPB Qb0 QcFF Qc5 Qiq QfM Qbf Qaf Qae.
Local Example array_arena_exclusions:
forallb(YaG YCZ YlV)(functions guestAst)=true/\
forallb(YaG YCZ Yje)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma YhoQ {F}(start e u:state 64 F)hp array:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yd9 e ->
caller_path YCZ Yng u Yd9 e ->
Yo e hp ->Yo u array ->w2n hp+200<=w2n array.
Proof.
intros M B Re Path H A.
pose proof(Yn _ _ _ _ _ _ Re(cut_path_reaches _ _ _ _ _ Path))as Ru.
destruct(YgPr start u array M B Ru A)as(te&Named&Order).
pose proof(YP _ _(proj1 M)_ _ Re)as Ce.
rewrite(proj2 after_edit_shape)in Path.
destruct(YO7 YCZ _ u e(strlit "te")One(strlit "te_new") []Ybx8 eq_refl Path)as(pc&ls&rt&rv&z&Ent&Run&Edge&Tail).
destruct Ent as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "te_new")=Some([],(Yh guestFn_te_new,One)))by(vm_compute;reflexivity).
pose proof(Yai e _ _ _ _ _ _ _ _ Ce Fn Look)as ->.
destruct(YbxA(set_locals ls(dec_clock e))z rv Ce Run)as(ptr&G& -> &_).
change(Yo e ptr)in G;unfold Yo in G;rewrite H in G;injection G as<-.
assert(Keep:spine_slot YCZ(strlit "te")Ybx8=true)by(vm_compute;reflexivity).
unfold Ya in Named;rewrite(Yxv _ _ _ _ _ _ Tail Keep)in Named.
rewrite(YaS _ _ _)in Named;injection Named as<-;exact Order.
Qed.

Lemma YhoR {F}(start u:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->reached QG.entry_call start Yng u ->
lower<=clock u ->Y8 u.
Proof.
intros M B U P At Cut;destruct array_arena_exclusions as(A&I).
refine(YkR YCZ start u Yng lower A I eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.

Theorem YhoS {F}(start pre e u:state 64 F)lower tx ts array:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Ydv iter ->YyJ iter) ->
reached QG.entry_call start Yal pre ->lower<=clock pre ->Ya pre(strlit "tx")tx ->Yo pre ts ->
reached QG.entry_call start Yd9 e ->Ya e(strlit "tx")tx ->
Y9J e tx ->YhnZ e tx ts ->
(forall a,w2n tx<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory pre a) ->
caller_path YCZ Yng u Yd9 e ->lower<=clock u ->Yo u array ->
Ya u(strlit "tx")tx/\YgQR u tx(fun key=>w2n YG<=w2n key/\w2n key+20<=w2n tx) /\
exists n,Ya u(strlit "nal")(n2w n) /\(n+1)*8<dimword 64/\
(0<n ->exists records,Yj u tx 216=Word(n2w n) /\YRB u tx records array array n).
Proof.
intros M B U P Input R Cut Named H Re Te Width Band Words Path Time A.
destruct(YhnM start pre lower tx M R Cut Input Named)as(_&Pre&Keys).
assert(Header:forall off,off<=216 ->Yj e tx off=Yj pre tx off).
{ intros off Bound;pose proof(proj1 Band)as High;unfold Yj;apply Words;rewrite Yq by(pose proof(w2n_lt ts);lia);lia. }
assert(Ke:YgQR e tx(fun key=>w2n YG<=w2n key/\w2n key+20<=w2n tx)).
{ split;[exact Width|];intros q n Q N j J;rewrite Header in Q,N by lia.
destruct(Keys q n Q N j J)as(key&K&Span);exists key;split;[|exact Span].
destruct(YgQS pre tx q n j Pre Q N J)as(h&f&st& (Hh&_) &_&Lo&Hi).
unfold Yo in Hh;rewrite H in Hh;injection Hh as<-;rewrite Words by lia;exact K. }
pose proof(Yn _ _ _ _ _ _ Re(cut_path_reaches _ _ _ _ _ Path))as Ru.
destruct(YhoR start u lower M B U P Ru Time)as(h&fp&sp&Ap&Ord).
unfold Yo in A;rewrite(proj1 Ap)in A;injection A as<-.
pose proof Width as(q&count&widths&_&_&_&_&_& (old&f&stack&Ptr&OrdE&Fit&_) &_).
assert(Old:w2n old<=w2n Yz)by exact(proj1(proj2 OrdE)).
pose proof(YhoQ start e u old h M B Re Path(proj1 Ptr)(proj1 Ap))as Before.
destruct(Yhnc e u tx old h fp sp _ Ke(proj1 Ptr)Ap Ord ltac:(lia)
(fun a _ End=>YgQa start e u a old M Re Path(proj1 Ptr)End Old))as(Ku&_).
assert(Tu:Ya u(strlit "tx")tx)by(unfold Ya;rewrite(Yxv _ _ _ _ _ _ Path environment_tx_slot);exact Te).
split;[exact Tu|split;[exact Ku|]].
destruct(YgQO start u(proj1 M)Ru)as[Zero|(other&n&Name&Nal&Field)].
- exists 0;split;[exact Zero|split;[vm_compute;reflexivity|intros;lia]].
- unfold Ya in Name;rewrite Tu in Name;injection Name as<-.
exists(w2n n);rewrite n2w_w2n;split;[exact Nal|].
destruct(N.eq_dec(w2n n)0)as[->|Nonzero];[split;[vm_compute;reflexivity|intros;lia]|].
destruct(YgQQ u tx n h(proj1 Ku)(proj1 Ap)Field ltac:(lia))as(records&Rows&Addr&Max&Bounds).
split;[change(dimword 64)with 18446744073709551616;lia|].
intros Pos;exists records;split;[exact Field|split;[exact Rows|split;[exact Addr|]]].
intros j J;assert(Cast:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w,N.mod_small;[reflexivity|pose proof(w2n_lt n);lia]).
split;[apply Bounds;lia|].
destruct(proj2 Ku records n Rows Field j J)as(key&K&Low&High).
exists key;split;[exact K|lia].
Qed.
End QcFb.

Module QcFc.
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
Import QG QJ Qn1 Qaa QU Qam Qu2 QRY QNy Qka QaN QaY Qea QCl Qri QbWn QhQ Qan QaM Qai Qav QaXN QbWq QbX0 Qhm QQ QN QT Qau QY Q6s Qaj Qab Qad QZ QPk Qpl.
Open Scope N_scope.
Local Opaque guestAst Yi.



Import QcFO Q71 Q8y Q2N QcFP QbX6 QcFH QbWy QbWz Q0F Q0b QEH QbWo QbX5 QNK QFN QbWq QbX4 QcFQ Qcz Qax Qa7 QaM QPB Qb0 QcFF Qc5 Qiq QfM Qbf Qaf Qae QcFb QcFZ QcFS QQS Qjd Qaw1 QoO Qbu.

Lemma YhoT {F} ds(s t:state 64 F):
evaluate_decls s ds=Some t ->locals t=locals s.
Proof.
revert s t;induction ds as[|d ds IH];intros s t E;[injection E as<-;reflexivity|].
destruct d;rewrite evaluate_decls_cons_cases in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:?;cbn beta iota zeta in E end;
try discriminate E;apply IH in E;exact E.
Qed.
Lemma YhoU input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->YtJ Yhni(set_clock k s0).
Proof.
intros D;change(gl_map Yhni(locals s0));rewrite(YhoT _ _ _ D);apply YcLv.
Qed.

Definition YhoV {F}(s:state 64 F)(array:word 64):=exists be key,
FLOOKUP(globals s)(strlit "be")=Some(ValWord be) /\memory s(be+n2w 32)%w=Word key/\
w2n YG<=w2n key/\w2n key+27<=w2n array.

Theorem YhoW {F}(start pre e a:state 64 F)lower tx ts:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Ydv iter ->YyJ iter) ->
reached QG.entry_call start Yal pre ->lower<=clock pre ->Ya pre(strlit "tx")tx ->Yo pre ts ->
reached QG.entry_call start Yd9 e ->Ya e(strlit "tx")tx ->
Y9J e tx ->YhnZ e tx ts ->
(forall x,w2n tx<=w2n x ->w2n x+8<=w2n ts ->memory e x=memory pre x) ->
caller_path Ylc Yjz a Yd9 e ->lower<=clock a ->
forall u array,caller_path YCZ Yng u Yd9 e ->Yo u array ->
YhoV u array ->YhoM u array/\Y9J u tx/\Ya u(strlit "tx")tx.
Proof.
intros M B U P Input At Cut Named H Re Te Width Band Words Path Time u array Ou Hp(be&key&Be&Key&Low&High).
destruct(Ywy _ _ _ _ _ _ _ Path(proj1 lr_checks))as(other&Early&Tail).
pose proof(YYB _ _ other u _ _ Early Ou)as ->.
assert(Tu:lower<=clock u)by(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Tail));lia).
destruct(YhoS start pre e u lower tx ts array M B U P Input At Cut Named H Re Te Width Band Words Ou Tu Hp)
as(Name&K&n&Nal&Size&Rows).
split;[|exact(conj(proj1 K)Name)].
exists n,be,key;split;[exact Nal|split;[exact Size|split;[exact Be|split;[exact Key|split;[exact High|split;[exact Low|]]]]]].
intros Pos;destruct(Rows Pos)as(records&Field&Data);exists tx,records;exact(conj Name(conj Data(conj Field(proj1 K)))).
Qed.

Theorem YhoX input ctxt s0 k pre e a lower tx ts mv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Ydv iter ->YyJ iter) ->
reached QG.entry_call start Yal pre ->lower<=clock pre ->Ya pre(strlit "tx")tx ->Yo pre ts ->
reached QG.entry_call start Yd9 e ->Ya e(strlit "tx")tx ->
YgQR e tx(fun key=>w2n YG<=w2n key) ->YhnZ e tx ts ->
(forall x,w2n tx<=w2n x ->w2n x+8<=w2n ts ->memory e x=memory pre x) ->
caller_path Ylc Yjz a Yd9 e ->lower<=clock a ->Yo a mv ->w2n mv<=w2n Yz ->
(forall u array,caller_path YCZ Yng u Yd9 e ->
Yo u array ->YhoV u array) ->warming_anchor_inputs a.
Proof.
intros D start U P Input At Cut Named H Re Te Keys Band Words Path Time Ha Limit Beneficiary.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as B.
assert(Inputs:forall u array,caller_path YCZ Yng u Yd9 e ->
Yo u array ->YhoM u array).
{ intros u array Ou Hp;exact(proj1(YhoW start pre e a lower tx ts M B U P Input
At Cut Named H Re Te(proj1 Keys)Band Words Path Time u array Ou Hp(Beneficiary u array Ou Hp))). }
destruct(YhoN start e a lower mv tx M B U P(YhoU input ctxt s0 k D)
Re Path Time Ha Limit Te Keys Inputs)as(Rows&Count);exact(conj Count Rows).
Qed.
End QcFc.

Module QcFd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.
Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 QRY Qch Q7d Qbr QcFK QcFJ QpR Qlz Qc1 QPB Qb0 QmP QLK Qcc QRF Q8o QSM Qgx Qah QeE Qa9 QjY QcF6 QcF3 Qcf QcFL Q46 QVR Qfd Q76 QOd QbJ QjP QaV.
Import extra.
Import Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QbV Qb2a QEH Q9d Quw Qb2d Qgx Qbk QaT Qkd QWP QcDz QcEJ Q8o QSM Qah QeE Qa9 QNy Qb2L QJQ QcEB QbWn Qd0 QhQ QnS Qca QbX7 QRY QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax QmP Qac QIM QUV QH8 Qn1 QiK QRF Qb1 Qar Qez QaN QeJ Qa7 QjP Qbo Qaw Q22 Qc5 Qbv QaB QaV QbO.
Import Parameters.
Import QLG Qez Qb1 Qar QG QN QT QJ Qaf QQ Qab Qaa QaV QbL Qad.

Import QcEL QJQ Qam Qn1 Qcc Qc1 QaB Qay Qdb Qai QcFM QcEV QcEU Qcf.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation mark:=(Yfe "sender").
Local Abbreviation price:= (Yfe "price").

 
Lemma YhoY {F}(en mid:state 64 F):
evaluate(Qc1.fresh_tx_call,en)=(None,mid) ->clock mid<clock en.
Proof.
intros Fresh.
pose proof(YkC _ _ _ _ Fresh)as Positive.
destruct(YbC _ _ _ _ _ Fresh Logic.I)as(vs&pc&ls&rt&val&z&_&_&Body&_& ->).
pose proof(evaluate_clock _ _ _ _ Body)as T;change(clock z<=clock en-1)in T;change(clock z<clock en);lia.
Qed.

 
Theorem YhoZ input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=Yf3 first bo arr pl rows n bs ws in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall init,reached QG.entry_call start(Seq Yek Yfp)init ->guard init) ->
(forall u v r,reached QG.entry_call start Yal u ->evaluate(Yal,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Ydv iter ->YyJ iter) ->
reached QG.entry_call start Yal en ->Ya en(strlit "tx")decoded ->
evaluate(Qc1.fresh_tx_call,en)=(None,m) ->
caller_path price YfP p(Yde false)m ->lower<=clock p ->
mapped first ->Yn4 start first bo arr ->w2n ws+8<=w2n bs ->
w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bs<=w2n arr ->
exists key ts log buf dir floor,
let regions:=YmN(YhnX bs pl rows n bo arr ts log buf decoded)key in
Ya p(strlit "sender")key/\w2n bs+80<=w2n key/\query_owned regions key/\
w2n arr+128<=floor/\w2n arr+128<=w2n buf/\w2n buf+64<=w2n ts/\
Ycx bs pl rows n bo arr ts log buf regions p/\withdrawal_scan_catalog p bs pl rows n bo arr ts log buf ws dir floor/\
FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) /\FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) /\
query_owned(YmN(Yo5 bs pl rows n bo arr ts log buf)key)key/\
Ycx bs pl rows n bo arr ts log buf(YmN(Yo5 bs pl rows n bo arr ts log buf)key)p/\
Yo en ts/\(forall a,w2n bs<=w2n a ->(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->w2n a+8<=w2n ts ->memory p a=memory en a) /\
exists storage,w2n ts+72<=w2n storage/\YhC ts storage p.
Proof.
intros D start guard U P Seed Body Input At Name Fresh Path Time Mf Output Low Sponge Bo Arr.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
assert(Tm:lower<=clock m)by(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
assert(Te:lower<=clock en)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(Ycu _ _ _ U P)as(Up&Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(YhoY _ _ Fresh);lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached QG.entry_call start Ydv iter ->YyJ iter)
by(intros iter T R;exact(Input iter ltac:(lia)R)).
destruct(Yexf start first(lower+1)bo arr pl rows n bs ws en M B Up Spair Seed Body At Earlier)
as(_&Inv&Word&Rows).
set(cells:=fun c:word 64=>c=ws).
destruct(YUO start lower bo arr pl rows n bs cells en m M B U P At Fresh Tm
ltac:(exists ws;reflexivity)ltac:(intros c ->;exact Low)Inv)as(Im&Tabs).
assert(Seen:reached Yal en(Yde false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(Yn _ _ _ _ _ _ At Seen)as Mid.
assert(Site:reached QG.entry_call start Qc1.fresh_tx_call en)
by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(YekQ start en m lower bs pl rows n bo arr ws M B U P Te Site Fresh(proj2 Inv ws eq_refl)Rows)as(Old&Gap).
destruct(Y2V start en m false lower bo arr pl rows n bs ws
M B U P At Fresh Tm(proj2 Inv ws eq_refl)Low)as(ts&log&buf&dir&floor&J&_&_&Fl&Buf&Al&Size&G&Cat&_).
pose proof(YhnR start first(lower+1)bo arr pl rows n bs ws M B Up Spair Seed Body en m decoded ts log buf Ip At Earlier Name Fresh G)as Region.
destruct(ordinary_admission_route_layout input ctxt s0 k m p lower D U P Mid Time Path)as(alloc&key&Head&Heap&Sender&Lift).
destruct(ordinary_sender_allocation_layout start first m alloc lower bs pl rows n bo arr cells ts log buf ws dir floor
M B U P Mid Head ltac:(pose proof Tm;lia)Mf Output Im Fl Buf Size G Cat Bo(eq_trans Old Word)Gap)as(Ga&Ca&Words&La).
destruct(Lift bs pl rows n bo arr ts log buf ws dir floor _ Sponge ltac:(lia)
(La _(YhnU m bs pl rows n bo arr ts log buf _(YhnW m bs pl rows n bo arr ts log buf decoded Region)ltac:(pose proof(proj1 Im)as(_&_&_&_&_&_&_&Span&_);lia) (Gap ts log buf G)))Ca)as(Fit&Q&L&C&RecoverWords).
destruct(ordinary_admission_storage input ctxt s0 k first en m p lower bs pl rows n bo arr cells ts log buf ws dir floor
D U P Mid Time Path Mf Output Im Fl Buf Size G Cat Sponge Bo(eq_trans Old Word)Gap Site Fresh)
as(other&storage&Sender2&_&Qsmall&Lsmall&_&Sl&Rt&Order).
unfold Ya in Sender,Sender2;rewrite Sender in Sender2;injection Sender2 as<-.
pose proof(cut_path_reaches _ _ _ _ _ Path)as R;pose proof(Yn _ _ _ _ _ _ Seen R)as FromPre.
pose proof(YP _ _(proj1 M)_ _ At)as Code.
destruct(Yhmw start first(lower+1)bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)
as(obj&recip&Dlo& (Obj&_) &_).
unfold Ya in Name,Obj;rewrite Name in Obj;injection Obj as<-.
destruct(YtI start en m lower M B Site U P Te Fresh)as(top&Htop&Tsm&_&_&_&FreshWords).
pose proof G as(h&_&_&H&_&_&_&Th&_&Gt&_);rewrite Tsm in Gt;injection Gt as ->.
pose proof Ga as(ah&_&_&Ha&_&_&_&AF&_).
unfold Yo in Heap,Ha;rewrite Heap in Ha;injection Ha as<-.
destruct Inv as((oh&sk&block&ref&_&_&_&_& (Ob&_) &_) &_).
exists key,ts,log,buf,dir,floor;do 8(split;[assumption|]).
split;[rewrite(proj2(Yak _ _(proj1 block_output_name_checked)_ _ _ _ Code
(eq_refl:keeps_key(strlit "bo")Ynq Yal=true)FromPre));exact Ob|].
split;[rewrite(proj2(Yak _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ Code
(eq_refl:keeps_key(strlit "journal")Ydj Yal=true)FromPre));exact J|].
split;[exact Qsmall|split;[exact Lsmall|split;[exact Htop|split]]].
- intros a Lo Side Hi;rewrite(RecoverWords a Lo ltac:(lia)),(Words h a H Side ltac:(lia)).
apply FreshWords;unfold sourceBase;change(2701132496<=w2n bs)in Sponge;lia.
- exists storage;exact(conj Order(conj Sl Rt)).
Qed.
End QcFd.

Module QcFe.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.
Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 QRY Qch Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV.
Import extra.
Import Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QbV Qb2a QEH Q9d Quw.

Import QcEF QcEt QcFM QcE8 QcFN Qb2s Qay QcFP QcFQ QcFI QbX0 QcFO QgE QXf QPn QQK Qcj Q46 QcFK QcFJ QpR Qlz QPB QLK QjY QcF6 QcF3 Qcf QcFL Qb2d Qgx Qbk QaT Qkd QWP QcDz QcEJ Q8o QSM Qah QeE Qa9 QNy Qb2L QJQ QcEB QbWn Qd0 QhQ QnS Qca QbX7 QRY QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax QmP Qac QIM QUV QH8 Qn1 QiK QRF Qb1 Qar Qez QaN QeJ Qa7 QjP Qbo Qaw Q22 Qc5 Qbv QaB QaV QbO.
Import Parameters.
Import QLG Qez Qb1 Qar QG QN QT QJ Qaf QQ Qab Qaa QaV QbL Qad.

Import QcEL QJQ Qam Qn1 Qcc Qc1 QaB Qay Qdb Qai QcFM QcEV QcEU Qcf QcFR QcFd.
Open Scope N_scope.
Local Opaque guestAst Yi.

Local Example environment_path_slots:
first_before(Yfe "price")YeB(Yde false)=Some YfP/\
spine_slot YeB(strlit "tx")(Yde false)=true.
Proof. vm_compute;split;reflexivity. Qed.

 
Theorem Yhoa input ctxt s0 k first en m e lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=Yf3 first bo arr pl rows n bs ws in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall init,reached QG.entry_call start(Seq Yek Yfp)init ->guard init) ->
(forall u v r,reached QG.entry_call start Yal u ->evaluate(Yal,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Ydv iter ->YyJ iter) ->
reached QG.entry_call start Yal en ->
evaluate(Qc1.fresh_tx_call,en)=(None,m) ->
caller_path YeB Yd9 e(Yde false)m ->lower<=clock e ->
mapped first ->Yn4 start first bo arr ->w2n ws+8<=w2n bs ->
w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->
Yhne e bs pl rows n bo arr/\YoV e bs bo arr/\
(forall a,w2n bo<=w2n a ->w2n a<w2n bo+88 ->w2n a+8<=w2n arr+128 ->
w2n(YE bs)+52<=w2n a ->memory e a=memory en a) /\
YSZ e/\exists decoded ts,Ya en(strlit "tx")decoded/\Ya e(strlit "tx")decoded/\
Yo en ts/\FLOOKUP(globals e)(strlit "ts")=Some(ValWord ts) /\
(forall a,w2n decoded<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory en a) /\
YgQR e decoded(fun key=>w2n YG<=w2n key) /\YhnZ e decoded ts.
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
assert(Te:lower<=clock en)by(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(Ycu _ _ _ U P)as(Up&Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(YhoY _ _ Fresh);pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached QG.entry_call start Ydv iter ->YyJ iter)
by(intros iter T R;exact(Input iter ltac:(lia)R)).
destruct(Yhmw start first(lower+1)bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)
as(decoded&recipient&Dec& (Named&Rc&Rng&RF&hp&fp&sp&Ap&_&Room) &Al&KR).
destruct(Ywy(Yfe "price")YeB _ _ _ _ _ Path(proj1 environment_path_slots))as(p&Head&Tail).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct(YhoZ input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded
D U P Seed Body Input At Named Fresh Head ltac:(lia)Mf Output Low Sponge Bo ltac:(lia))
as(key&ts&log&buf&dir&floor&Sender&Fit&Q&Fl&Buf&Size&L&C&BoP&J&Qs&Ls&Hts&PriceWords&storage&Above&Empty).
assert(Rm:reached QG.entry_call start(Yde false)m)
by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(Yn _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ Head))as Rp.
destruct ProofBatch0117.QcDz.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&Site).
pose proof(Yc5 YhT _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
destruct(YhnY input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf ws dir floor key decoded storage
D U P Ro Site Tail Time BoP J Sponge Bo Arr Dec Code Fl ltac:(lia)Low Size Fit Sender Q L Qs Ls C Above Empty)
as(Layout&Words).
pose proof(proj1 Layout)as Group.
pose proof Group as(h&_&_&H&_&_&_&Hroom&_&Ts&_).
assert(Range:forall b len,(b=bo/\len=Yc6 bo arr) ->
YmN(YhnX bs pl rows n bo arr ts log buf decoded)key b len)
by(intros b len I;left;right;exact I).
assert(Gap:YGq e bs pl rows n bo arr ts log(BuilderKeyBuffer buf)).
{ apply layout_receipt_gap;split;[exact Group|split].
- intros hh Ph b0 len I;exact(proj1(proj2 Layout)hh Ph b0 len(Range _ _ I)).
- intros hh old fresh Ph Bl Tr Gr item I b0 len x l Own Sg;
exact(proj2(proj2 Layout)hh old fresh Ph Bl Tr Gr item I b0 len x l(Range _ _ Own)Sg). }
split;[exact(Yhnf e bs pl rows n bo arr ts log buf Group Gap)|].
split;[exact(YhnS e bs pl rows n bo arr ts log _ Group Gap)|split].
{ intros a Lo Side Hi After.
rewrite(Words bo(Yc6 bo arr)a(Range _ _(conj eq_refl eq_refl))
ltac:(unfold YB,Yc6;lia)Lo After).
apply PriceWords;lia. }
unfold Yo in Hts;rewrite(proj1 Ap)in Hts;injection Hts as<-.
assert(Et:Ya e(strlit "tx")decoded).
{ unfold Ya;rewrite(Yxv _ _ _ _ _ _ Path(proj2 environment_path_slots)).
destruct(YbC _ _ _ _ _ Fresh Logic.I)as(vs&pc&ls&rt&v&post&_&_&_&_& ->);exact Named. }
assert(Keep:forall a,w2n decoded<=w2n a ->w2n a+8<=w2n hp ->memory e a=memory en a)
by(intros a Lo Hi;exact(eq_trans(Words decoded(w2n hp-w2n decoded)a(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))
ltac:(unfold YB;lia)ltac:(lia)ltac:(lia))(PriceWords a ltac:(lia)ltac:(right;lia)Hi))).
split.
- exists decoded,recipient,h;split;[exact Et|split;[exact Al|split;[exact RF|split;[exact H|split;[lia|split]]]]].
+unfold Yj;rewrite Keep;[exact Rc| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+destruct KR as[Z|Lo];[now left|destruct Rng as[Z|Hi];[now left|right;lia]].
- exists decoded,hp;split;[exact Named|split;[exact Et|split;[exact(proj1 Ap)|split;[exact Ts|split;[exact Keep|]]]]].
destruct(Yhnd start e lower M B U P(Yn _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ Path))Time)
as(next&ef&esp&Ep&Eo).
unfold Yo in H;rewrite(proj1 Ep)in H;injection H as<-.
exact(Yhnc en e decoded hp next ef esp _(YhnO start en lower decoded M At Te Input Named)
(proj1 Ap)Ep Eo ltac:(lia)Keep).
Qed.

Theorem Yhob input ctxt s0 k first en m e lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=Yf3 first bo arr pl rows n bs ws in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall init,reached QG.entry_call start(Seq Yek Yfp)init ->guard init) ->
(forall u v r,reached QG.entry_call start Yal u ->evaluate(Yal,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Ydv iter ->YyJ iter) ->
reached QG.entry_call start Yal en ->
evaluate(Qc1.fresh_tx_call,en)=(None,m) ->
caller_path YeB Yd9 e(Yde false)m ->lower<=clock e ->
mapped first ->Yn4 start first bo arr ->w2n ws+8<=w2n bs ->
w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->
YSZ e/\exists decoded ts,Ya en(strlit "tx")decoded/\Ya e(strlit "tx")decoded/\
Yo en ts/\FLOOKUP(globals e)(strlit "ts")=Some(ValWord ts) /\
(forall a,w2n decoded<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory en a) /\
YgQR e decoded(fun key=>w2n YG<=w2n key) /\YhnZ e decoded ts.
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code.
exact(proj2(proj2(proj2(Yhoa input ctxt s0 k first en m e lower bs pl rows n bo arr ws
D U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code)))).
Qed.
End QcFe.

Module QcFf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yh1:=(Yh guestFn_process_general_purpose_requests).
Import QZ0 QjN QeJ Qah ProtectedGlobal Qbu Qv9 QiK Qek Qaw.
Import extra.
Import Qko QH8 Q1J Qag QQ Qao Qbg QcD QG QLm QAv Qbw Qbq QagI.

Import Qqe QvF Qcs QbN Qft QfO QaS QaU QZ Qb1g QT6 Qcb Qan QzU Qagc QOV Qxr Q0J QJQ Qa7 QEb QdN Qbv QeJ QbO QaB QXe Qb1h.
Section Pipeline.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(YkF bo arr pl rows n bs cells).


End Pipeline.
End QcFf.

Module QcFg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yh1:=(Yh guestFn_process_general_purpose_requests).
Import QZ0 QjN QeJ Qah ProtectedGlobal Qbu Qv9 QiK Qek Qaw.
Import extra.
Import Qko QH8 Q1J Qag QQ Qao Qbg QcD QG QLm QAv Qbw Qbq QagI.

Import Qqe QvF Qcs QbN Qft QfO QaS QaU QZ Qb1g QT6 Qcb Qan QzU Qagc QOV Qxr Q0J QJQ Qa7 QEb QdN Qbv QeJ QbO QaB QXe Qb1i Qb1h.
Section Pipeline.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(YkF bo arr pl rows n bs cells).




End Pipeline.
End QcFg.

Module QcFh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yh1:=(Yh guestFn_process_general_purpose_requests).
Import QZ0 QjN QeJ Qah ProtectedGlobal Qbu Qv9 QiK Qek Qaw.
Import extra.
Import Qko QH8 Q1J Qag QQ Qao Qbg QcD QG QLm QAv Qbw Qbq QagI.

Import Qqe QvF Qcs QbN Qft QfO QaS QaU QZ Qb1g QT6 Qcb Qan QzU Qagc QOV Qxr Q0J QJQ Qa7 QEb QdN Qbv QeJ QbO QaB QXe Qb1h QcFg QWP QFz QBL QR0 Qb1i Qb1j.
Section Pipeline.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(YkF bo arr pl rows n bs cells).




End Pipeline.
End QcFh.

Module QcFi.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yh1:=(Yh guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=YbP.
Local Abbreviation heap_bound s:=(forall hp,Yo s hp ->w2n hp<=w2n Yz).

Import QmP Qac QIM QUV QH8 Qn1 QiK QRF Qb1 Qar Qez QaN QeJ Qa7 Qbo Qaw Q22 Qc5 Qbv QaB QaV QbO QJQ QjP Qch Qbr Qdu Qxr Qlz Qb36 QSE.






Section Stages.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs:word 64) (cells:word 64->Prop).
Local Abbreviation inv:=(YkF bo arr pl rows n bs cells).
Local Abbreviation tables:=(YeaP bo arr pl rows n bs cells).
Local Abbreviation layout:=(fun s:state 64 F=>inv s/\YoV s bs bo arr).

Variables guard Yhoc entry_interval:state 64 F->Prop.
Local Abbreviation cell s:=(Yj s bo 24).










End Stages.
End QcFi.

Module QcFj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qb0 QmP QaY Qbx.
Import extra.
Import QaV3 QaTg QfS Qhm Qc5.
Import asm.
Import lemmas.
Import Qa4 QbE Qpp QZm QaXE QaXI QdY Qaa QF7 QfS QaV3 QZ.
Theorem Yhod {F}(s t:state 64 F)arr n pl hp fp sp rv:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
w2n arr+16*n<=w2n hp ->YcjP s arr n pl ->
evaluate(Ynk,s)=(Some(panSem.Return rv),t) ->
YcjP t arr n pl/\exists next,YaL t next fp sp/\YbI next fp sp/\w2n hp+400<=w2n next.
Proof.
intros M Ptr Ord Extent Rows Run;pose proof(w2n_lt hp)as Dim.
assert(Keep:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Low;destruct(Ycrf s t hp fp sp rv a M Ptr Ord Low Run)as(endp&_&_&_&Cell);exact Cell. }
split.
- intros j J;destruct(Rows j J)as(p&l&P&L&R);exists p,l;unfold Yqj in*;
rewrite !Keep by(rewrite Yq by lia;lia);auto.
- pose proof(proj1 Ord)as Lower;unfold sourceBase in Lower.
destruct(Ycrf s t hp fp sp rv(n2w 0)M Ptr Ord ltac:(change(8<=w2n hp);lia)Run)
as(next&P&O&Fit&_);exists next;auto.
Qed.
End QcFj.

Module QcFk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qb0 QmP QaY Qbx.
Import extra.
Import QaV3 QaTg QfS Qhm Qc5.
Import asm.
Import lemmas.
Import Qa4 QbE Qpp QZm QaXE QaXI QdY Qaa QF7 QfS QaV3 QZ QcFj QPB Qag QaE Qat.
Lemma Yhoe {F}(s t:state 64 F)arr n pl:Yy t=Yy s ->
Yewj s arr n pl ->Yewj t arr n pl.
Proof.
intros E(Rows&hp&H& (h&fp&sp&Ptr&Ord) &Pl&Size).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
split;[unfold YcjP in*;rewrite Mem;exact Rows|exists hp;split;[unfold Yo;rewrite Gl;exact H|]].
split;[exists h,fp,sp;split;[unfold YaL;rewrite Gl;exact Ptr|exact Ord]|auto].
Qed.
End QcFk.

Module QcFl.
Import Qan Qbx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZm QLK QYb Qb0 Qbi QmY QaY QbE QdY QaM Qa4 QDh Qdl QmP.
Open Scope N_scope.
Import Qpp Qdi Qbx QaXE QLU Qcn QaO QaS QZ Qwl Qae QbV QdR QcX QaB QgU QaXG QaXH Qch Qea Qbr QgR QaXS QaXI QaIv Qa0 QcS QaN Qe6 Qag QcD QaY Qa7 QU Qc5 Qa3 Qa1 Q7I QaXU Qcb QaXT Qhq QbJ Qab QbK.
Import extra.
Import Qah Qa9 Qnd Qaa ProtectedGlobal Qg3 QcE.
Import Qai Qaj Qb1R QaV3.
Import SourceSemantics.
Import Qb1W QaXH QaG QgY QaX3 Qb1X QLU Qai Qyu Qkh Qph QjW QaXF QaZ6 Qau QhM Qhk QaXx QaO Qgt QaK Qdd Qbf QjY QdS QmK Qb5Z Qc1 Qaf Qfg Qaa QkH Qgx Qdw Qb5 Qev Qdq QbC QZm Qtf Qagh Qcz Qbk Qax QcG QcY QbN Qky Qbl QaV.
Local Example loop_after_output:
(forallb(cut_entry YhT Y7l Yu5)(functions guestAst)=true/\
Ye7 YhT Y7l Yu5 QG.entry_call=true/\
Ye7 YhT Y7l Yu5 Yek=false/\
forallb(YaG Y7l QcG.writer_family)(functions guestAst)=true/\
excludes_site Y7l QcG.writer_family Ytp=true/\
forallb(YaG Y7l YN9)(functions guestAst)=true/\excludes_site Y7l YN9 YpW=true/\
Y7l Yas=false/\Y7l(Seq YpW Yr4)=false/\Y7l Yek=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yhof input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yek head ->lower<=clock head ->
exists bs bo hp,FLOOKUP(globals head)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals head)(strlit "bo")=Some(ValWord bo) /\
w2n bs+80<=w2n bo/\w2n bo+88<=w2n hp/\Yo head hp/\Y8 head.
Proof.
intros D start U P At Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as B.
destruct(YR0 _ _ start head lower loop_after_output M B U P At Cut)as(bo&out&Bo&Out&H&Path).
destruct(YdXG input ctxt s0 k out bo D M Out H)as(bs&Before&Stable).
destruct(YdK7 _ _ start head lower loop_after_output M B U P At Cut)as(bo' &hp&E&Hp&Gap&Limit).
rewrite Bo in E;injection E as<-.
exists bs,bo,hp;split;[exact(Stable _ _ Path)|split;[exact Bo|split;[exact Before|split;[exact Gap|split;[exact Hp|]]]]].
eapply(YkR Y7l start head Yek lower);try eassumption;try reflexivity.
Qed.
End QcFl.

Module QcFm.
Import Qan Qbx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZm QLK QYb Qb0 Qbi QmY QaY QbE QdY QaM Qa4 QDh Qdl QmP.
Open Scope N_scope.
Import Qpp Qdi Qbx QaXE QLU Qcn QaO QaS QZ Qwl Qae QbV QdR QcX QaB QgU QaXG QaXH Qch Qea Qbr QgR QaXS QaXI QaIv Qa0 QcS QaN Qe6 Qag QcD QaY Qa7 QU Qc5 Qa3 Qa1 Q7I QaXU Qcb QaXT Qhq QbJ Qab QbK.
Import extra.
Import Qah Qa9 Qnd Qaa ProtectedGlobal Qg3 QcE.
Import Qai Qaj Qb1R QaV3.
Import SourceSemantics.
Import Qb1W QaXH QaG QgY QaX3 Qb1X QLU Qcz Qai Qyu Qkh Qph QjW QaXF QaZ6 Qau QhM Qhk QaXx QaO Qgt QaK Qdd Qbf QbC QjY QdS QmK Qb5Z Qdq Qc1 Qaf Qfg Qaa QkH Qb5a QCA Qb5b Qdw Qb5 Qev Qfr QeR Qb5d QPB Qb5e Qb5f.
Theorem Yhog input ctxt s0 k t lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->
reached QG.entry_call start Yewk t ->Yewe start lower ->
exists pl arr count bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\w2n pl+136<=w2n bs/\w2n arr+16*w2n count<=w2n bs/\(0<w2n count ->w2n pl+136<=w2n arr) /\Yewp start arr(w2n count)pl/\Ya t(strlit "pl")pl/\
Yj t pl 32=Word arr/\Ya t(strlit "ntx")count/\Yewj t arr(w2n count)pl.
Proof.
intros D start Prior Saved Cut Root Calls.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as Base.
destruct(YeF _ _ _ _ _ _ transaction_pointer_from_history(proj1 M)Root)as(s&Visit&Path).
destruct(Yewi input ctxt s0 k s lower D Prior Saved ltac:(pose proof(YaE _ _ _ _(YdO _ _ _ _ _ Path));lia)Visit Calls)as(pl&bs&n&Pl&Ntx&Front&Small&Block&Floor&Count&Rows).
destruct(Yewa start s t pl bs n lower M Base Prior Saved Visit Path Cut Block Front Floor Pl Ntx Count Rows)as(Pl' &N' &C' &R&hp&Ptr&Low&High).
pose proof R as(Room&arr&cnt&A&L&Bound&Order&Size&Values);rewrite C' in L;injection L as E;change(dimword 64)with 18446744073709551616 in E;rewrite !N.mod_small in E by lia;subst cnt.
exists pl,arr,(n2w n),bs;rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
split;[rewrite(proj2(Yak _ _(proj1 Qnd.block_pointer_after_init)YhJ s _ t(YP _ _(proj1 M)_ _ Visit)eq_refl(YdO _ _ _ _ _ Path)));exact Block|].
split;[exact Room|split;[exact Size|split;[exact Order|]]].
split;[exists t,bs;exact(conj Root(conj Pl'(conj N'(conj A(conj Small(conj Front(conj Room(conj Size R))))))))|split;[exact Pl'|split;[exact A|split;[exact N'|]]]].
split;[exact Values|exists hp;split;[exact Ptr|split;[exact(ProofBatch0078.Qb5f.Yewo start t lower M Base Prior Saved Root Cut)|lia]]].
Qed.
End QcFm.

Module QcFn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qb0 QmP QaY Qbx.
Import extra.
Import QaV3 QaTg QfS Qhm Qc5.
Import asm.
Import lemmas.
Import Qa4 QbE Qpp QZm QaXE QaXI QdY Qaa QF7 QfS QaV3 QZ QcFj QPB Qag QaE Qat QcFk.
Theorem Yhoh {F}(start s t:state 64 F)arr n pl:
mapped start ->reached QG.entry_call start Ydv s ->evaluate(Ydv,s)=(None,t) ->
Yewj s arr n pl ->
(forall en z ret,reached Ydv s Yal en ->evaluate(Yal,en)=(Some(panSem.Return ret),z) ->
Yewj en arr n pl ->YcjP z arr n pl) ->YcjP t arr n pl.
Proof.
intros M At Run Inp Process;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YaN YI Ydv s)as(k&Work).
destruct(Yahe s t k(proj1 Ms)Run Work)as(d&dz&en&z&tx&ret&dc&pc&D&_&_&Dom&Code&Begin&Mid&End&Exec&_&_&Visit&_).
pose proof(f_equal fst End:memory t=memory z)as Same.
unfold YcjP;rewrite Same;fold(YcjP z arr n pl).
apply(Process en z ret Visit Exec), (Yhoe dz en _ _ _ Mid).
destruct(Yhoe s d arr n pl Begin Inp)as(Rows&h&Hp& (hp&fp&sp&Ptr&Ord) &Below&Fit).
unfold Yo in Hp;rewrite(proj1 Ptr)in Hp;injection Hp as<-.
assert(Md:mapped d)by(split;[rewrite Code;apply Ms|rewrite Dom;apply Ms]).
destruct(Yhod d dz arr n pl hp fp sp tx Md Ptr Ord Fit Rows D)as(After&next&P&O&Room).
split;[exact After|exists next;split;[apply P|split;[exists next,fp,sp;auto|split;lia]]].
Qed.
End QcFn.

Module QcFo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qb0 QmP QaY Qbx.
Import extra.
Import QaV3 QaTg QfS Qhm Qc5.
Import asm.
Import lemmas.
Import Qa4 QbE Qpp QZm QaXE QaXI QdY Qaa QPB QaM Qb5f Qb5d QcFk QaV Qb5e QbC Qau Qai Qaj QaTg.
Import SourceSemantics.
Import QcFl QcFm QcFn Qah Qnd ProtectedGlobal.
Import Qb5a QbV QZ QaO Qan Qgx Qb5h QhQ Qd0.
Local Lemma timed_pointer_block input ctxt s0 k init lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start(Seq Yek Yfp)init ->lower<=clock init ->Yewe start lower ->
exists arr count pl bs,FLOOKUP(globals init)(strlit "bs")=Some(ValWord bs) /\w2n pl+136<=w2n bs/\w2n arr+16*w2n count<=w2n bs/\(0<w2n count ->w2n pl+136<=w2n arr) /\YhA start pl/\Ybc start pl/\Yewp start arr(w2n count)pl/\Ya init(strlit "ptxs")arr/\Ya init(strlit "ntx")count/\Yewj init arr(w2n count)pl.
Proof.
intros D start Prior Saved Visit Cut Calls.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeF _ _ _ _ _ _ transaction_pointer_path C Visit)as(s&At&Path).
destruct(Yhog input ctxt s0 k s lower D Prior Saved ltac:(pose proof(YaE _ _ _ _(YdO _ _ _ _ _ Path));lia)At Calls)as(pl&arr&count&bs&Bs&PlFit&Size&Order&Track&Pl&Cell&Num&Table).
assert(Time:lower<=clock s)by(pose proof(YaE _ _ _ _(YdO _ _ _ _ _ Path));lia).
pose proof(Yewt input ctxt s0 k s pl lower D Prior Saved At Time Pl)as Digit.
pose proof(Yewu input ctxt s0 k s pl lower D Prior Saved At Time Pl)as Nibble.
destruct Path as(p&mid& [= <-] &E1&q&last& [= <-] &E2&_& <-);inversion E1;subst;inversion E2;subst.
lazymatch goal with Read:eval s _=Some ?v|- _=>
assert(Addr:eval s(Op Add[loc "pl";panLang.Const(n2w 32)])=Some(ValWord(pl+n2w 32)%w))by(cbn[eval loc extra.OPT_MMAP];rewrite Pl;reflexivity);
pose proof(Ycg9 s _ _ _ _ Addr Cell Read)as ->end.
exists arr,count,pl,bs;split;[exact Bs|split;[exact PlFit|split;[exact Size|split;[exact Order|split;[exact Digit|split;[exact Nibble|]]]]]];split;[exact Track|];unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|exact(conj Num Table)].
Qed.
Import QcF0.
Definition iteration_descriptor_ceiling {F}(iter:state 64 F):Prop:=
forall bs p len,FLOOKUP(globals iter)(strlit "bs")=Some(ValWord bs) ->
extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] ->
w2n p+w2n len+8<=w2n bs.
End QcFo.

Module QcFp.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qb0 QmP QaY Qbx.
Import extra.
Import QaV3 QaTg QfS Qhm Qc5.
Import asm.
Import lemmas.
Import QaM QcF2 QcF0 QPB QYb QcF3 QcF4 Qan.

Import QcF5.

Theorem Yhoi {F}(start en:state 64 F)lower(bs tx:word 64):
mapped start ->reached QG.entry_call start Yal en ->lower<=clock en ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Ydv iter ->
YyJ iter/\
forall p len,extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] ->
w2n p+w2n len<=w2n bs) ->
Ya en(strlit "tx")tx ->
exists key,Yj en tx 152=panSem.Word key/\
(key=n2w 0 \/w2n YG<=w2n key/\w2n key+20<=w2n bs) /\
forall hp,Yo en hp ->w2n tx+400<=w2n hp.
Proof.
intros M R Cut Input Named.
destruct(Ycqa start en M R)as(u&At&Edge&G&Mem&_).
pose proof(YaE _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge))as Tu.
destruct(Yhmo start u M At
(fun iter Site To=>proj1(Input iter ltac:(pose proof(YaE _ _ _ _ To);lia)Site)))
as(iter&p&len&base&key&To&Site&Args&Hp&Tx&Cell&K&Low&top&fp&sp&Ptr&Ord&Fit).
pose proof(Yhmr u en base(proj1(path_mapped _ _ _ _ M At))Tx Edge)as Local.
unfold Ya in Named,Local;rewrite Named in Local;injection Local as<-.
destruct(Input iter ltac:(pose proof(YaE _ _ _ _ To);lia)Site)as(Bd&Hi).
pose proof(Yhms iter p len Bd Args)as Floor.
specialize(Hi p len Args).
exists key;split;[unfold Yj in*;rewrite Mem;exact Cell|split].
- destruct K as[Zero|Range];[now left|right;lia].
- intros hp H;unfold Yo in H;rewrite G,(proj1 Ptr)in H;injection H as<-;exact Fit.
Qed.
End QcFp.

Module QcFq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qb0 QmP QaY Qbx QLK Qpp QZm QYb QIM Qaa Qa4 QbE QaV Qac QaM Qai QMx Qlz Qxr QiK QoG QUV Qcc.
Import alignment.
Import QpR Qou Qd6 QaS QcF5 QcF3 QPB Qan QcF6 QcFo QcFp QcF0 QaV3 QZ.
Import extra.
Section Guarded.
Context {F:Type}(start first:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64).
Local Abbreviation guard:=(Yf3 first bo arr pl rows n bs ws).
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w sourceBase.
Hypothesis U:YD QG.entry_call start lower.
Hypothesis P:YC QG.entry_call start lower.
Hypothesis Seed:forall init,reached QG.entry_call start(Seq Yek Yfp)init ->guard init.
Hypothesis Body:forall u v rv,reached QG.entry_call start Yal u ->evaluate(Yal,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guard u ->guard v.


Theorem Yhoj en(e:state 64 F)tx ts:
(forall iter,lower<=clock iter ->reached QG.entry_call start Ydv iter ->
YyJ iter/\iteration_descriptor_ceiling iter) ->
reached QG.entry_call start Yal en ->lower<=clock en ->
Ya en(strlit "tx")tx ->Yo en ts ->
(forall a,w2n tx<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory en a) ->
exists key,Yj e tx 152=panSem.Word key/\
(key=n2w 0 \/w2n YG<=w2n key/\w2n key+20<=w2n bs).
Proof.
intros Input At Cut Named Hp Keep.
assert(Span:forall iter,lower<=clock iter ->reached QG.entry_call start Ydv iter ->
YyJ iter/\forall p len,extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] ->
w2n p+w2n len<=w2n bs).
{ intros iter Time Site;destruct(Input iter Time Site)as(Bd&Ceiling);split;[exact Bd|].
destruct(Yhmv start first lower bo arr pl rows n bs ws M B U P Seed Body iter Site Time)as(_& [_ Catalog] &_).
pose proof(proj1(proj1(Catalog ws eq_refl)))as Bs.
intros p len Args;pose proof(Ceiling bs p len Bs Args);lia. }
destruct(Yhoi start en lower bs tx M At Cut Span Named)as(key&Cell&Range&Fit).
specialize(Fit ts Hp);exists key;split;[|exact Range].
unfold Yj in*;rewrite Keep;[exact Cell| |];rewrite Yq by(pose proof(w2n_lt ts);lia);lia.
Qed.
End Guarded.
End QcFq.

Module QcFr.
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
Import QaB QbXC QbWY Qgx Qah QbC Qau QIZ QFP QbWf Qan Qaj QaM Qa9 QaC QbXA QQ Qab Qai QJ QqU Qaa QG Qby Qad Qam.
Open Scope N_scope.
Import QN.
Local Opaque evaluate Yi guestAst.

Import Qpp QIb.
Theorem Yhok input ctxt s0 k lower en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yal en ->lower<=clock en ->
exists be bo key,(Yey3 start lower ->YgQh start lower ->memory en(be+n2w 32)%w=Word key) /\w2n YG<=w2n key/\w2n key+27<=w2n bo/\
w2n(be+n2w 32)%w+8<=w2n bo/\forall q t,reached Yal en q t ->
FLOOKUP(globals t)(strlit "be")=Some(ValWord be) /\FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\
(forall bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->w2n bs+72<=w2n(be+n2w 32)%w) /\
(forall sk,FLOOKUP(globals t)sk_key=Some(ValWord sk) ->w2n sk+64<=w2n(be+n2w 32)%w) /\
(forall log,FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) ->w2n log+YJ<=w2n(be+n2w 32)%w).
Proof.
intros D start U Pv En Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
destruct(YJu start en M En)as(initial&head&ordinal&ls&rv&last&Init&ToEn&_).
pose proof(YaE _ _ _ _ ToEn)as Te.
destruct(YgQg input ctxt s0 k initial lower D M Base U Pv Init ltac:(lia))as(b&Rb&Route&Loop).
pose proof(YdO _ _ _ _ _ Route)as ToInit;pose proof(YaE _ _ _ _ ToInit)as Ti.
destruct(YW1 start b lower M Base U Pv Rb ltac:(lia))as(before&Rbefore&ToB&BeB&Entry).
pose proof(YaE _ _ _ _ ToB)as Tb.
destruct(YXh input ctxt s0 k lower D U Pv before Rbefore ltac:(lia))as(be&hp&Be&Hp&Room&Digit&Loc).
pose proof(proj1 Loc)as Sponge.
destruct location_keys_checked as(CSk&CJ&CBs&CNib&CWs).
assert(KeepAt:forall key allowed q t,forallb(Qah.entry_ok key allowed)(functions guestAst)=true ->
keeps_key key allowed Yn5=true ->reached YkH b q t ->FLOOKUP(globals t)key=FLOOKUP(globals before)key).
{ intros key allowed q t Cl K R;exact(proj2(Yak _ _ Cl _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))K(Yn _ _ _ _ _ _ ToB R))). }
pose proof(path_mapped _ _ _ _ M Rbefore)as Mb;pose proof(path_mapped _ _ _ _ M Rb)as Mfs.
assert(KeepBe:forall q t,reached YkH b q t ->FLOOKUP(globals t)(strlit "be")=Some(ValWord be)).
{ intros q t R;rewrite(proj2(Yak _ _ environment_name_checked _ _ _ _(proj1 Mfs) (eq_refl:keeps_key(strlit "be")Ynq YkH=true)R)),BeB;exact Be. }
destruct(Entry(be+n2w 32)%w hp Hp Room)as(Mfirst&BoB).
assert(KeepBo:forall q t,reached YkH b q t ->FLOOKUP(globals t)(strlit "bo")=Some(ValWord hp)).
{ intros q t R;rewrite(proj2(Yak _ _(proj1 block_output_name_checked)_ _ _ _(proj1 Mfs) (eq_refl:keeps_key(strlit "bo")Ynq YkH=true)R));exact BoB. }
assert(ToEnF:reached YkH b Yal en)by exact(Yn _ _ _ _ _ _ ToInit ToEn).

destruct(YgPV input ctxt s0 k before lower D U Pv ltac:(lia)Rbefore)
as(st&raw&env&hdr&_&_&_&_&EnvName&RawKey&Floor&KeyEnd&cap&Top&Limit&_).
rewrite Be in EnvName;injection EnvName as<-. unfold Yo in Hp;rewrite Hp in Top;injection Top as<-.
exists be,hp,(raw+n2w 32)%w;split.
{ intros Ret Sys.
destruct(Yey6 input ctxt s0 k en lower D M Base U Pv Ret En Cut)as(earlier&Init2&_&_&Words).
assert(earlier=initial)by(exact(Yext start earlier initial M Init2 Init));subst earlier.
 
assert(Kloop:memory initial(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ apply(Loop(be+n2w 32)%w hp);[|intros q bs R Bs|exact BoB|exact Room].
- intros p u v E R Ru Run Cv;exact(Sys p u v be E Ru(KeepBe _ _ R)Run Cv).
- rewrite(KeepAt _ _ _ _ CBs(eq_refl:keeps_key(strlit "bs")Ydj Yn5=true)R)in Bs.
exact(proj2(proj2(proj2(proj2(proj2 Loc))))bs Bs). }
assert(Kentry:memory en(be+n2w 32)%w=memory initial(be+n2w 32)%w).
{ apply(Words hp be(KeepBo _ _ ToInit)(KeepBe _ _ ToInit)Room). }

now rewrite Kentry,Kloop,Mfirst. }
split;[exact Floor|split;[lia|split;[exact Room|]]].
intros q t Rt;pose proof(Yn _ _ _ _ _ _ ToEnF Rt)as R.
split;[exact(KeepBe _ _ R)|split;[exact(KeepBo _ _ R)|]].
destruct Loc as(_&_&_&Skey&Jr&Bslot).
split;[intros bs N|split;[intros sk N|intros log N]].
- rewrite(KeepAt _ _ _ _ CBs(eq_refl:keeps_key(strlit "bs")Ydj Yn5=true)R)in N;exact(Bslot bs N).
- rewrite(KeepAt _ _ _ _ CSk(eq_refl:keeps_key sk_key Ydj Yn5=true)R)in N;exact(Skey sk N).
- rewrite(KeepAt _ _ _ _ CJ(eq_refl:keeps_key(strlit "journal")Ydj Yn5=true)R)in N;exact(Jr log N).
Qed.
End QcFr.

Module QcFs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qauv Qez Qtc QaA QcW Qas Qeb Qno Qbt Qcl Qbs Qbb QaQ Qbd Qaz QY QU Qac QaH QN QT QJ Qaf QQ QG Qad Qb2 Qaq Qav7 Qcw QiL QaB QcF QoK Qd2 Qwm Qcj QfZ Qgm QiM QaW QaO QEY QCQ Qb1 Qdc Qa5 QbA Qae QZ Qar.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import lemmas.
Import Qb1 Qbs Qcl Qbt Qas QaI QaW Qbb Qbd Qad Qfi Qa5 Qaq Qdc Qgj Qc6 Qf3 Qcr QT QU QJ Qoh QQ QY QaQ Qaj Qab Qa7 Qak Qae QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qfe Qca QeR Qes Qf3 QaC QFL Qar Qbs Qbb Qas Qaz QaI Qfj QhZ Qaq Qb2 Qae.
Import alignment.
Import QEU Qb5y QbIh Qc6 QaI Qb1.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Definition Yhol {F}(s:state 64 F)bs pl rows count bo arr tx log buf:=
forall hp old fresh,Yo s hp ->
List.Forall2(YaR s bs)(block_rows++[YaF])old ->
List.Forall2(YaR s tx)tx_rows fresh ->
YdP s hp(Ydi(Ybq bs pl rows count log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh) ->
forall item,List.In item(old++fresh) ->Yav(Yexg bs bo)item.

 
Theorem Yhom {F}(s:state 64 F)bs pl rows count bo arr tx log buf(regions:word 64->N->Prop):
Ycx bs pl rows count bo arr tx log buf regions s ->Yhol s bs pl rows count bo arr tx log buf ->
88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n bo ->
Ycx bs pl rows count bo arr tx log buf(fun b n=>regions b n \/Yexg bs bo b n)s.
Proof.
intros(Active&Ext&Apart)Gap Lo Room.
pose proof Active as(hp&old&fresh&H&_&_&_&_&_&_&_&_&_&_&Bounds).
assert(BoTop:w2n bo+72<=w2n hp).
{ assert(Owned:Ydi(Ybq bs pl rows count log bo arr(BuilderKeyBuffer buf)tx)tx bo 72)
by(unfold Ydi,Ybq,journal_output_regions,YKd;tauto).
destruct(Bounds _ _ Owned);lia. }
split;[exact Active|split].
- intros h Hh b n[R|(-> & ->)];[exact(Ext h Hh b n R)|].
unfold Yo in H,Hh;rewrite H in Hh;injection Hh as<-;lia.
- intros h o f Hh Bl Tr Gr item In b n c k[R|G]S;[exact(Apart h o f Hh Bl Tr Gr item In b n c k R S)|exact(Gap h o f Hh Bl Tr Gr item In b n c k G S)].
Qed.

 
End QcFs.

Module QcFt.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.
Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 QRY Qch Q7d Qbr Q46 QcFK QcFJ QpR Qlz Qc1 QPB Qb0 QmP QLK Qcc QRF Q8o QSM Qgx Qah QeE Qa9 QjY QcF6 QcF3 Qcf QcFL.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpR QmP Qb5y QoG QMx Qcc Qn1 Qaq Qas QY Qad QJ Qaf QQ Qab Qaa Qai Qam QLK Qb0 Qac Qae QUV QiK QIW Qdw Qfe Qb5 Qlz Qaz Qfx QgE Qa7 Q6V QN QT QxN QqU Qvb QRF QjY Qc1 QEV QmK Qv9 Qea QaY Qlr Qdb Qxr QG Qbr QaM Qay Qbo QeD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qauv Qez Qtc QaA QcW Qas Qeb Qno Qbt Qcl Qbs Qbb QaQ Qbd Qaz QY QU Qac QaH QN QT QJ Qaf QQ QG Qad Qb2 Qaq Qav7 Qcw QiL QaB QcF QoK Qd2 Qwm Qcj QfZ Qgm QiM QaW QaO QEY QCQ Qb1 Qdc Qa5 QbA Qae QZ Qar.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import lemmas.
Import Qb1 Qbs Qcl Qbt Qas QaI QaW Qbb Qbd Qad Qfi Qa5 Qaq Qdc Qgj Qc6 Qf3 Qcr QT QU QJ Qoh QQ QY QaQ Qaj Qab Qa7 Qak Qae QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qfe Qca QeR Qes Qf3 QaC QFL Qar Qbs Qbb Qas Qaz QaI Qfj QhZ Qaq Qb2 Qae.
Import alignment.
Import QEU QbIh Qc6 QaI Qb1 QcFM QSE QcFs Qb5y Qlz QoG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation mark:=(Yfe "sender").
Local Abbreviation price:= (Yfe "price").

 
Theorem Yhon {F}(start pre m:state 64 F)lower bs pl rows n bo arr c:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->lower<=clock pre ->
reached QG.entry_call start Qc1.fresh_tx_call pre ->
evaluate(Qc1.fresh_tx_call,pre)=(None,m) ->
YbP pre bo arr pl rows n bs c ->YjN pre bs bo ->
w2n(YE bs)<=w2n bo ->w2n bo<=w2n arr ->
forall tx log buf,YaZ m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
Yhol m bs pl rows n bo arr tx log buf.
Proof.
intros M B U P Cut At Run C Rows KeyBo Order tx log buf Group h os fs _ Bl Tr G item In.
destruct(YekP start pre m lower bs pl rows n bo arr c M B U P Cut At Run C)as(_&Part).
destruct(Part tx log buf Group h os fs Bl Tr G)as(Ptr&Bound&Bind&Ready&Fresh).
apply List.in_app_or in In;destruct In as[Io|If].
- exact(Rows tx os Bind Ready item Io).
- intros b k x len(-> & ->)Seg;pose proof(Fresh item If x len Seg);unfold YU;left;lia.
Qed.

 
End QcFt.

Module QcFu.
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
Import QbV Qka Qez QU Qau QEH Qan Qaj QaM QaC QaN QQ QEU Q9d QcEF QcE8 Q28 QQK Qb2d QSM QEY Qai QJ Qac QcEt Qaa Qaq QbX7 QG Qaz Qam.
Open Scope N_scope.
Import QN.
Local Opaque evaluate Yi guestAst.

Theorem Yhoo input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf c dir floor key storage(reg:word 64->N->Prop):
let small:=YmN(Yo5 bs pl rows n bo arr ts log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yas out ->reached Yas out YfP p ->
caller_path YeB Yd9 e YfP p ->lower<=clock e ->
FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) ->
w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n ts ->
w2n c+8<=w2n bs ->w2n buf+64<=w2n ts ->w2n bs+80<=w2n key ->Ya p(strlit "sender")key ->
(forall b len,reg b len ->w2n bs<=w2n b) ->
(w2n bs<=w2n(YE bs) ->reg(YE bs)64) ->
query_owned reg key ->Ycx bs pl rows n bo arr ts log buf reg p ->
query_owned small key ->Ycx bs pl rows n bo arr ts log buf small p ->
withdrawal_scan_catalog p bs pl rows n bo arr ts log buf c dir floor ->
w2n ts+72<=w2n storage ->YhC ts storage p ->
Ycx bs pl rows n bo arr ts log buf reg e/\
forall b len a,reg b len ->YB b len a ->w2n bs<=w2n a ->(w2n bo<=w2n a \/w2n log+YJ<=w2n a) ->
w2n(YE bs)+52<=w2n a ->memory e a=memory p a.
Proof.
intros small D start U P Out Site Path Cut Bo J SB Bs Arr Code Fl Ts Low Buf Fit Sender High Own Q L Qs Ls C Order Empty.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YenY input ctxt s0 k out p e lower D Out Site Path Cut)
as(bound&en&z&rv&Edge&Tail&Visit&Run&Time&InFrame&OutFrame&Name&BoundName).
assert(Se:Ya en(strlit "sender")key)by(unfold Ya;rewrite Name;exact Sender).
assert(Le:Ycx bs pl rows n bo arr ts log buf reg en)
by(change(Ycx bs pl rows n bo arr ts log buf reg(Yl en));rewrite InFrame;exact L).
assert(Lse:Ycx bs pl rows n bo arr ts log buf small en)
by(change(Ycx bs pl rows n bo arr ts log buf small(Yl en));rewrite InFrame;exact Ls).
pose proof(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ InFrame C)as Ce.
destruct(YhmU input ctxt s0 k out en z lower key rv bs pl rows n bo arr ts log buf c dir floor reg D U P Out Visit Run Time Se SB
ltac:(lia)Low Buf Code Ts High Own Q Le Ce)as(Lz&Cz&CheckWords).
assert(Ee:YhC ts storage en)by(change(YhC ts storage(Yl en));rewrite InFrame;exact Empty).
destruct(ordinary_check_storage input ctxt s0 k out en z lower bs pl rows n bo arr ts log buf c dir floor key storage rv D U P Out Visit Run Time SB
ltac:(lia)Code Fl Ts Buf Low Fit Qs Se Lse Ce Order Ee)as(_&_&Ez).
assert(Lb:Ycx bs pl rows n bo arr ts log buf reg bound)
by(change(Ycx bs pl rows n bo arr ts log buf reg(Yl bound));rewrite OutFrame;exact Lz).
assert(Eb:YhC ts storage bound)by(change(YhC ts storage(Yl bound));rewrite OutFrame;exact Ez).
pose proof(withdrawal_scan_catalog_frame z bound _ _ _ _ _ _ _ _ _ _ _ _ OutFrame Cz)as Cb.
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Rb.
assert(Sb:Ya bound(strlit "sender")key)by(unfold Ya;rewrite BoundName;exact Sender).
destruct(YenZ input ctxt s0 k out bound e lower key D U P Out Rb Tail Cut Sb)
as(q&Seen&End&Sq&Second).
destruct(Second bs pl rows n bo arr ts log buf c dir floor reg SB ltac:(lia)Low Buf ltac:(lia)High Q Lb Cb)as(Lq&Cq&LookupWords&Saved).
pose proof(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root YfP p)Edge)Seen)as Rq.
destruct(YWr start p lower bo M(Yae _ _ _ D)U P(Yn _ _ _ _ _ _ Out Site)
ltac:(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia)Bo)as(sk&log0&_&_&Names).
destruct(Names _ _(reached_root YfP p))as(J0&_);rewrite J in J0;injection J0 as<-.
set(watch:=fun v:state 64 HostMemory.HostMemory=>forall b len a,reg b len ->YB b len a ->
w2n bs<=w2n a ->(w2n bo<=w2n a \/w2n log+YJ<=w2n a) ->memory v a=memory q a).
destruct(ordinary_edits_regions watch input ctxt s0 k out p q e lower bs pl rows n bo arr ts log buf c dir floor key storage reg
D U P Out Site Rq End Cut Bo(proj1(Names _ _ Rq))SB ltac:(lia)Arr Fl Ts Low Buf ltac:(lia)Fit Q Sq Order High
ltac:(intros u v Eq W b len a R A Lo Outside;rewrite Eq;exact(W _ _ _ R A Lo Outside))
ltac:(intros balance u v r R Jv Name0 Live RunE TimeE Journal Keep W b len a Reg A Lo Outside;
rewrite(Keep _ _ a Reg A ltac:(destruct Outside;lia));exact(W _ _ _ Reg A Lo Outside))
ltac:(intros u v r R RunE Keep W b len a Reg A Lo Outside;rewrite(Keep a Lo);exact(W _ _ _ Reg A Lo Outside))
(conj Lq(conj Cq(Saved storage ltac:(lia)Order Eb)))ltac:(intros ? ? ? ? ? ? ?;reflexivity))as((LeNd&_&_) &EditWords).
split;[exact LeNd|].
intros b len a R A Lo Outside Hi.
rewrite(EditWords _ _ a R A Lo Outside),(LookupWords _ _ a R A).
change(memory(Yl bound)a=memory p a);rewrite OutFrame;change(memory z a=memory p a).
rewrite(CheckWords _ _ a R A ltac:(lia)ltac:(lia));exact(f_equal(fun st=>memory st a)InFrame).
Qed.
End QcFu.

Module QRk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QpR QcFr QcFt QcFu QcFc QFP QbXC QSE QpN Qa7 QbX6 QQK QcFM QcF6 QcFR Q28 Qb5y Qc1 QcDz QJ Qaf QG QU QN QT Qcf QQ Qab Qaa Qaj Qau QEH QNy QaN Qka Qgx Qaz QgG Qaq QnS Q0b QrZ QbX9 Qao Qae Qad Qn1 Qam Qai Qan QaF Qb0 QbX5 QcFq Qca QaC Qb1 QaM QPB QbXB QcP Qbk QbV QaT Q46.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Example price_before_environment:first_before(Yfe "price")YeB(Yde false)=Some YfP.
Proof. vm_compute;reflexivity. Qed.

Import QcEQ QgE Qas QEU Qcj QoG.
Import List.

Lemma Yhop {F}(s:state 64 F)bs pl rows n bo arr ts log buf reg:
Ycx bs pl rows n bo arr ts log buf reg s ->
Yui s bs(fun xs=>forall r,List.In r xs ->Yav reg r).
Proof.
intros((h&old&fresh&Ptr&A&Cap&Bs&Ts&B&T&Bl&Tr&ND&Gr&Bounds) &Fit&Apart)hp xs Bind Ready.
assert(Eq:xs=old).
{ apply(YuE s hp h bs _ xs old Bind Bl Ready).
intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))). }
subst xs;intros r I;exact(Apart h old fresh Ptr Bl Tr Gr r(in_or_app _ _ _(or_introl I))).
Qed.

Definition Yhoq {F}(s:state 64 F)(bs bo:word 64):=
forall env,FLOOKUP(globals s)(strlit "be")=Some(ValWord env) ->
let a:=(env+n2w 32)%w in w2n a+8<=w2n bo/\w2n(YE bs)+64<=w2n a/\
forall log,FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n log+YJ<=w2n a.
End QRk.

Module QcFv.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.
Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 QRY Qch Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV.
Import extra.
Import Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QbV Qb2a QEH Q9d Quw.

Import QcEF QcEt QcFM QcE8 QcFN Qb2s Qay QcFP QcFQ QcFI QbX0 QcFO QcFR QcF5 QcFa QcFc QcFZ QcFb QcFS QbX5 Qox QoO Qjd Qaw1 QgE QXf QPn QQK Qcj Q46 QcFK QcFJ QpR Qlz QPB QLK QjY QcF6 QcF3 Qcf QcFL Qb2d Qgx Qbk QaT Qkd QWP QcDz QcEJ Q8o QSM Qah QeE Qa9 QNy Qb2L QJQ QcEB QbWn Qd0 QhQ QnS Qca QbX7 QRY QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax QmP Qac QIM QUV QH8 Qn1 QiK QRF Qb1 Qar Qez QaN QeJ Qa7 QjP Qbo Qaw Q22 Qc5 Qbv QaB QaV QbO.
Import Parameters.
Import QLG Qez Qb1 Qar QG QN QT QJ Qaf QQ Qab Qaa QaV QbL Qad.

Import QcEL QJQ Qam Qn1 Qcc Qc1 QaB Qay Qdb Qai QcFM QcEV QcEU Qcf QcFR QcFd QcFe.
Open Scope N_scope.
Local Opaque guestAst Yi.

 
Theorem Yhor input ctxt s0 k first en m e lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=Yf3 first bo arr pl rows n bs ws in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall init,reached QG.entry_call start(Seq Yek Yfp)init ->guard init) ->
(forall u v r,reached QG.entry_call start Yal u ->evaluate(Yal,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Ydv iter ->YyJ iter) ->
reached QG.entry_call start Yal en ->
evaluate(Qc1.fresh_tx_call,en)=(None,m) ->
caller_path YeB Yd9 e(Yde false)m ->lower<=clock e ->
mapped first ->Yn4 start first bo arr ->w2n ws+8<=w2n bs ->
w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->
forall decoded,Ya e(strlit "tx")decoded ->Yj e decoded 152=Word(n2w 0) ->Yj e decoded 0<>Word(n2w 4).
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code decoded Name Zero Tag.
destruct(Yhob input ctxt s0 k first en m e lower bs pl rows n bo arr ws
D U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code)
as(_&tx&top&FirstName&Local&_&_&Keep&_&Size&_).
unfold Ya in Name,Local;rewrite Name in Local;injection Local as<-.
assert(F0:w2n(decoded+n2w 0)%w=w2n decoded+0)by(apply Yq;pose proof(w2n_lt top);lia).
assert(F152:w2n(decoded+n2w 152)%w=w2n decoded+152)by(apply Yq;pose proof(w2n_lt top);lia).
unfold Yj in Zero,Tag;rewrite Keep in Zero,Tag by lia.
refine(Yhmu start en lower decoded _ At _ Input FirstName Zero Tag).
- exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
- pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia.
Qed.

Theorem Yhos input ctxt s0 k first en m e a lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=Yf3 first bo arr pl rows n bs ws in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall init,reached QG.entry_call start(Seq Yek Yfp)init ->guard init) ->
(forall u v r,reached QG.entry_call start Yal u ->evaluate(Yal,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Ydv iter ->YyJ iter) ->
reached QG.entry_call start Yal en ->
evaluate(Qc1.fresh_tx_call,en)=(None,m) ->
caller_path YeB Yd9 e(Yde false)m ->lower<=clock e ->
mapped first ->Yn4 start first bo arr ->w2n ws+8<=w2n bs ->
w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->
caller_path Ylc Yjz a Yd9 e ->lower<=clock a ->
(forall decoded,Ya e(strlit "tx")decoded ->Yj e decoded 152=Word(n2w 0)) ->
exists te,Yo e te/\w2n YG<=w2n te/\Ya a(strlit "te")te/\(forall mv,Yo a mv ->w2n te+200<=w2n mv) /\Yj a te 152=Word(n2w 0).
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code Way Ta Null.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as B.
assert(Rm:reached QG.entry_call start(Yde false)m)
by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(Yn _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ Path))as Re.
destruct(Yhob input ctxt s0 k first en m e lower bs pl rows n bo arr ws
D U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code)
as((tx&key&te&Tx&_&Floor&Hp&Room&_)&decoded&top&Named&Te&Htop&_&Words&Keys&Band).
unfold Ya in Te;rewrite Tx in Te;injection Te as<-.
assert(Different:Yj e tx 0<>panSem.Word(n2w 4)).
{ exact(Yhor input ctxt s0 k first en m e lower bs pl rows n bo arr ws
D U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code tx Tx(Null tx Tx)). }
assert(Gs:YtJ YnU start)by(change(gl_map YnU(locals s0));rewrite(YhoT _ _ _ D);apply YcLv).
pose proof(proj1(YcM2 YnU guest_sizes_good QG.entry_call start Yd9 e(proj1 M)eq_refl Gs Re))as Ge.
exists te;split;[exact Hp|split;[lia|]].
apply(YhoP start e a lower tx te M B U P Ge(YhoU input ctxt s0 k D)Re Way Ta Tx Hp Floor ltac:(lia)Different).
intros u array Ou H;destruct(Ywy _ _ _ _ _ _ _ Way(proj1 lr_checks))as(u' &First&Rest).
pose proof(YYB _ _ u' u _ _ First Ou)as ->.
assert(Tu:lower<=clock u)by(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Rest));lia).
destruct(YhoS start en e u lower tx top array M B U P Input At ltac:(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia)Named Htop Re Tx(proj1 Keys)Band Words Ou Tu H)
as(_&_&naddr&Naddr&Size&_);exists naddr;auto.
Qed.
End QcFv.

Module QSz.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.

Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 QRY Qch Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV.
Import extra.
Import Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QaB QbV Qb2a QEH Qc5 Q9d Quw Qb2d Qgx Qbk QaT Qax Qkd Qcc Qa7 QcDz QcEJ Q8o QSM Qah QeE Qa9 Qc1 Qn1 QNy Qb2L QiK QcEL QcEM QnS Qca QcEN Qxr QJQ Qbv QeJ QCM QCA Qfe Qdq Qb5 Qlz QQS Qjd Qb26 Qb27 Qb1x Qb2E Qb2e Qb2U QQK QRY QcEO Qb2s QcFR QpR QcF6 QcFI QPB QLK QmP Qb0 QbX0 QcFO.

Import QIb QcFf QcFh QcFg QWP Qcf Qb36 QcFi QHa QcFo QcFq QcEQ QoG QSE QRk QcER.
Definition Yhot {F}(start site:state 64 F)bo arr pl rows n bs c:=
YMW start site bo arr pl rows n bs c(YE bs) /\Yhoq site bs bo.
End QSz.

Module QcFw.
Import QsI.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QPQ QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.
Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 QRY Qch Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV.
Import extra.
Import Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QbV Qb2a QEH Q9d Quw Qb2d Qgx Qbk QaT Qkd QWP QcDz QcEJ Q8o QSM Qah QeE Qa9 QNy Qb2L QcEL QcEM QcEN Qxr QJQ QCM QCA Qfe Qb5 Qlz QQS Qjd Qb26 Qb27 Qb1x Qb2E Qb2e Qb2U QQK QcEO Qb2s QPn QE5 QHa QeG QaC QcEP QoG QcEQ QcER Qmb QcET QMD QaR QEU QEY Qsd Qsr Qd7 Qdf Qe9 QnR Qgg Qf7 QcB Qan QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz QZ QaH Qcw QaO.

Import QcEB QbWn Qd0 QhQ QnS Qca QbX7 QRY QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax QmP Qac QIM QUV QH8 Qn1 QiK QRF Qb1 Qar Qez QaN QeJ Qa7 QjP Qbo Qaw Q22 Qc5 Qbv QaB QaV QbO.
Import Parameters.
Import QLG Qc1 Qam QaV QbL QaB Qn1 QcEL QJQ.

Import Qb2P QcEb QcEc Qb2R QcEm Qb2U QcE8 QcEV QcEU QQS Q27 Qtc QgK Qb1 Qar Qez Qan Qad Qdu QG QJ Qa7 Qbv QeJ Qaa Qav QaM Qai QbR QU QN QT QQ Qaj Qaf Qab QeG QPQ QEH Qjd Qb2s Qae QsI QgE QcW QaA Qmb QY QMD QHa QE5 QcEn QcEo QcEp QcEq QiE QiK Qcc Qcr.
Import words.
Import asm.
Import QT QN QJ QF7 Qb0 QaE Qat Qag Qgx Qax Qab QQ Qav Qcz Qai QcG QbV QZ Qbk Qam Qaa QG.
Import alignment.
Import Qb5z Qpp QZm QaV QZQ Qa4 QaM Qah QLK QYb QaY QbE QmP Qbr QaT QNH Qb1J Qb1I Qch QeJ Qao QJQ Qn1 Qc1 Qa7 QaN Qdi Qam.

Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl Qb0 QmP QaY Qbx QLK Qpp QZm QYb QIM Qaa Qa4 QbE QaV Qac QaM Qai QMx Qlz Qxr QiK QoG QUV Qcc QcEr QcEs Q9A QpR QcEV.
Open Scope N_scope.

 
Theorem guarded_invocation_site input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=YkF bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YaV b ->lower<=clock b ->Ya b(strlit "pl")pl ->
mapped first ->YbP first bo arr pl rows n bs ws ->Y72 start first bs pl rows n bo arr ->
Yn4 start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->
(forall init,reached QG.entry_call start(Seq Yek Yfp)init ->Yf3 first bo arr pl rows n bs ws init) ->
(forall u v rv,reached QG.entry_call start Yal u ->evaluate(Yal,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->Yf3 first bo arr pl rows n bs ws u ->Yf3 first bo arr pl rows n bs ws v) ->
(forall pre mid e a mv,reached QG.entry_call start Yal pre ->inv pre ->evaluate(Qc1.fresh_tx_call,pre)=(None,mid) ->
caller_path YeB Yd9 e(Yde false)mid ->lower<=clock e ->
caller_path Ylc Yjz a Yd9 e ->caller_path Ylc Yjz a(Yde false)mid ->
lower<=clock a ->Yo a mv ->w2n mv<=w2n Yz ->warming_anchor_inputs a/\YSZ e) ->
(forall pre mid e,reached QG.entry_call start Yal pre ->inv pre ->evaluate(Qc1.fresh_tx_call,pre)=(None,mid) ->
caller_path YeB Yd9 e(Yde false)mid ->lower<=clock e ->
Yhlo e bs pl rows n bo arr bo/\YSZ e/\Yg5M e bs/\Yhlq e lower) ->
forall sc,reached QG.entry_call start YcS sc ->lower<=clock sc ->
YMW start sc bo arr pl rows n bs ws bo/\
(forall log,FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log) ->w2n log+YJ<=w2n arr+128) /\
(forall msg,Ya sc(strlit "m")msg ->YbT sc msg 152/\YbT sc msg 160).
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Init Body Warm EnvS sc Site TimeS.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
destruct(Yh9b start sc M Site)as(en&mid&Ren&Fresh&Path).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tsm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tme.
destruct(Yexf start first lower bo arr pl rows n bs ws en M B U P Init Body Ren ltac:(lia))as(Men&Ien&Word&Rows).
destruct(YUO start lower bo arr pl rows n bs(fun c=>c=ws)en mid M B U P Ren Fresh ltac:(lia)
(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Ien)as(Im&Tables).
destruct(ordinary_prefix_layout_links_reach input ctxt s0 k b first lower bs pl rows n bo arr ws(fun c=>c=ws)D U P Beacon TimeB Name
Mf Catalog Receipt Seed(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Warm en mid sc Ren Ien(conj Word Rows)Fresh Path TimeS Im Tables)
as(Lk&_&_&e&PathE&TimeE&_&_&_&_&Cat).
destruct(EnvS en mid e Ren Ien Fresh PathE TimeE)as(Prot&RS&IR&Cnt).
split;[exact(Cat bo BoLo BoArr(conj Prot(conj RS IR))Cnt ws eq_refl)|split;[|exact Lk]].
intros log Js;exact(YhmT en mid sc bo arr pl rows n bs(fun c=>c=ws)ws log(proj1 Men)Ien eq_refl Fresh Path Js).
Qed.
End QcFw.

Module QcFx.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.
Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 QRY Qch Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV.
Import extra.
Import Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QbV Qb2a QEH Q9d Quw.

Import QcEF QcEt QcFM QcE8 QcFN Qb2s Qay QcFP QcFQ QcFI QbX0 QcFO QcFR QcF5 QcFa QcFc QcFZ QcFb QcFS QbX5 Qox QoO Qjd Qaw1 QgE QXf QPn QQK Qcj Q46 QcFK QcFJ QpR Qlz QPB QLK QjY QcF6 QcF3 Qcf QcFL Qb2d Qgx Qbk QaT Qkd QWP QcDz QcEJ Q8o QSM Qah QeE Qa9 QNy Qb2L QJQ QcEB QbWn Qd0 QhQ QnS Qca QbX7 QRY QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax QmP Qac QIM QUV QH8 Qn1 QiK QRF Qb1 Qar Qez QaN QeJ Qa7 QjP Qbo Qaw Q22 Qc5 Qbv QaB QaV QbO.
Import Parameters.
Import QLG Qez Qb1 Qar QG QN QT QJ Qaf QQ Qab Qaa QaV QbL Qad.


Import Qam Qn1 Qcc Qc1 QaB Qay Qdb Qai QcFM QcEV QcEU.


Import QcEL QcEM QnS Qca QcEN Qxr QJQ Qbv QeJ QCM QCA Qfe Qdq Qb5 Qlz QQS Qjd Qb26 Qb27 Qb1x Qb2E Qb2e Qb2U QQK QRY QcEO Qb2s QcFR QpR QcF6 QcFI QPB QLK QmP Qb0 QbX0 QcFO QIb QcFf QcFh QcFg QWP Qcf Qb36 QcFi QHa QcFo QcFq QcEQ QoG QSE QRk QcER QcFv QcFe QSz QcFd.
Open Scope N_scope.
Local Opaque guestAst Yi.

 
Theorem Yhou input ctxt s0 k(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=Yf3 first bo arr pl rows n bs ws in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall init,reached QG.entry_call start(Seq Yek Yfp)init ->guard init) ->
(forall u v r,reached QG.entry_call start Yal u ->evaluate(Yal,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Ydv iter ->YyJ iter/\iteration_descriptor_ceiling iter) ->
mapped first ->Yn4 start first bo arr ->w2n ws+8<=w2n bs ->
w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->
forall en m e,reached QG.entry_call start Yal en ->
evaluate(Qc1.fresh_tx_call,en)=(None,m) ->
caller_path YeB Yd9 e(Yde false)m ->lower<=clock e ->
Yhne e bs pl rows n bo arr/\YSZ e/\Yg5M e bs/\Yhlq e lower.
Proof.
intros D start guard U P Init Body Spans Mf Output Low Sponge Bo Arr Code en m e At Fresh Path Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
assert(Input:forall iter,lower<=clock iter ->reached QG.entry_call start Ydv iter ->YyJ iter)
by(intros iter T0 R0;exact(proj1(Spans iter T0 R0))).
destruct(Yhoa input ctxt s0 k first en m e lower bs pl rows n bo arr ws
D U P Init Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code)
as(Gap&RowsE&Kept&RecipientSeed&tx&ts&Name&Ne&H&Ts&Keep&_).
destruct(Ycu _ _ _ U P)as(Up&Spair).
assert(Earlier:lower+1<=clock en)
by(pose proof(YhoY _ _ Fresh);pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
destruct(Yhoj start first(lower+1)bo arr pl rows n bs ws M B Up Spair Init Body en e tx ts
(fun iter Time0 At0=>Spans iter ltac:(lia)At0)At Earlier Name H Keep)as(key&Cell&Range).
split;[exact Gap|split;[exact RecipientSeed|split;[exists tx,key;auto|]]].
intro a;exact(Yhos input ctxt s0 k first en m e a lower bs pl rows n bo arr ws
D U P Init Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code).
Qed.
End QcFx.

Module QL2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q6V Qcc Qcr QeQ QG Qdw Qb5 Qa7 Qdq Qahk QqF QpM QF0 Qca QrW Qa9 Qah QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qau Qai Qan Qaz QaC QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qlr Qanu Qana QuS.
Theorem Yhov input ctxt s0 k b sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->reached YaV b(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
exists bo arr pl rows n bs cell,FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) /\Ya b(strlit "pl")pl/\
w2n YG<=w2n cell/\w2n cell+8<=w2n bs/\YbP b bo arr pl rows n bs cell.
Proof.
intros D start At Body Cut U P;pose proof(Yn _ _ _ _ _ _ At Body)as Sys.
destruct(YeHB input ctxt s0 k sys lower D Sys Cut U P)
as(b' &first&bo&arr&pl&rows&n&bs&At' &FirstBody&Same&Which&J&W&Index&
hp&directory&parts&keybuf&Dir&Floor&Range&Key&Views&Block&Buffer&KeyReg&Cell).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(YfG start b b'(proj1 M)At At')as<-.
destruct(Yduy input ctxt s0 k sys lower D Sys Cut U P)
as(b0&top&ws&lo&hi&base0&r&Site&_&H&Layout&O).
pose proof(YfG start b b0(proj1 M)At Site)as<-.
pose proof Layout as(_&_&Front&Early&_&Ws&_&Base&_).
destruct W as(Pl&B&Lo&PlEnd&Rlo&Rend&Row&Count).
rewrite B in Base;injection Base as<-.
pose proof O as(Before&_).
pose proof(Yn _ _ _ _ _ _ At FirstBody)as First.
assert(Bfirst:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs))
by(change(FLOOKUP(globals(Yl first))(strlit "bs")=Some(ValWord bs));rewrite Same;exact B).
destruct(Ymz input ctxt s0 k first _ first D First(reached_root _ _))as(owner&Owner&Sk).
rewrite Bfirst in Owner;injection Owner as<-.
assert(KeyEnd:w2n(YE bs)+64<=w2n arr+128).
{ pose proof J as(h0&key&log&_&tab&_&K&_&_&_&LoLog&JEnd&OEnd&_).
rewrite Sk in K;injection K as<-;lia. }
exists bo,arr,pl,rows,n,bs,ws;split;[exact Ws|split;[exact Pl|split;[lia|split;[exact Before|]]]].
apply(YyP first b bo arr pl rows n bs ws(path_mapped _ _ _ _ M First)(eq_sym Same)).
split.
- split;[exact Bfirst|split;[exact Lo|split;[exact PlEnd|split;[exact Rlo|split;[exact Rend|]]]]].
change(Yj(Yl first)pl 48=Word rows/\Yj(Yl first)pl 56=Word n).
rewrite Same;exact(conj Row Count).
- split;[exists(n2w 0);exact J|split;[exact Index|]].
exists hp,directory,parts,(fun _=>False),(fun _ _ _ _=>False),keybuf,(w2n arr+128).
split;[exact Dir|split;[exact Views|split;[exact Floor|split;[lia|split;[exact Key|]]]]].
exact(conj KeyEnd(conj Block(conj(Cell ws ltac:(lia)Before)(conj Buffer KeyReg)))).
Qed.
End QL2.

Module QTM.
Import Qac Qbr QaN.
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
Import Parameters SourceSemantics.
Import QbC QxN QbX8 Qb2K Qea Qah Qpp QqU Qb0 QaY QG QQ QN QT QJ QaM Qai Qab Qgx Qaa Qag Qa7.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdw Qdq Qev QRd Qaf QcD.
Definition Yhow(p:prog 64):=Yexn p&&negb(Yexm p).
Fixpoint history_tail_check(p:prog 64):bool:=if YlG p then true else match p with
|Dec _ _ _ q=>history_tail_check q
|Seq a b=>(Ylx no_reads a||Yhow a) &&history_tail_check b
|_=>false end.
Example history_tail_checked:history_tail_check YhJ=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yhox {F} root(start fin:state 64 F)target p s(P:state 64 F->Prop):
(forall a b,Yy a=Yy b ->P a ->P b) ->
(forall a u v,Yhow a=true ->reached root start a u ->evaluate(a,u)=(None,v) ->clock fin<=clock v ->P u ->P v) ->
caller_path YlG target fin p s ->history_tail_check p=true ->code s=Yi ->
reached root start p s ->clock fin<=clock s/\(P s ->P fin).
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
+eapply Same;[symmetry;exact(Yf5 _(@Yg5 F)_ Read _ _ _ Code H0)|exact Init].
+eapply Effect;[exact Allowed|eapply reached_child;[exact Root|apply seq_left_run]|exact H0|exact Time|exact Init].
- cbn[history_tail_check]in Check;rewrite H in Check;discriminate Check.
Qed.

Local Lemma open_declaration {F} mark target(u s:state 64 F)k sh e q:
mark(Dec k sh e q)=false ->caller_path mark target u(Dec k sh e q)s ->
exists v,eval s e=Some v/\sh=shape_of v/\caller_path mark target u q(set_var k v s).
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.
Theorem Yhoy input ctxt s0 k initial lower bo off:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->reached QG.entry_call start(Seq Yek Yfp)initial ->
lower<=clock initial ->off+8<=88 ->
exists b bret h hret,reached QG.entry_call start YkH b/\
follows_route Yexj YkH b(Seq Yek Yfp)initial/\
evaluate(Yj2,b)=(None,bret) /\reached YkH b Yjl h/\
Yl h=Yl bret/\clock h<=clock bret/\evaluate(Ygr,h)=(None,hret) /\clock initial<=clock hret/\
(FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) ->memory initial(bo+n2w off)%w=memory hret(bo+n2w off)%w).
Proof.
intros D start M B U P Site Time Small.
destruct(YMP start initial M Site)as(b&At&Path);pose proof(proj1(path_mapped _ _ _ _ M At))as C.
pose proof(Ytx _ _ _ _ _ b initial systems_loop_route(proj1 system_effects_checked)C Path)as Way.
change(caller_path YlG(Seq Yek Yfp)initial(Seq Yj2 YoU)b)in Way.
destruct(YxO YlG _ initial b Yj2 YoU eq_refl Way)as(bret&Beacon&Next).
pose proof(proj1 history_prefix_shape)as Shape;rewrite Shape in Next.
destruct(open_declaration YlG _ initial bret(strlit "lasth")One YcvK(Seq YC4 Yjl)eq_refl Next)as(val&Arg&Valid&More).
destruct(YxO YlG _ initial _ YC4 Yjl eq_refl More)as(h&Hash&History).
change(caller_path YlG(Seq Yek Yfp)initial(Seq Ygr YhJ)h)in History.
destruct(YxO YlG _ initial h Ygr YhJ eq_refl History)as(hret&Run&Tail).
assert(Rb:reached YkH b YoU bret)by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Beacon)]).
assert(Rh:reached YkH b Yjl h).
{ rewrite Shape in Rb;eapply reached_child;[eapply reached_child;[exact Rb|apply dec_run;eassumption]|apply seq_right_run;exact Hash]. }
assert(Rt:reached YkH b YhJ hret)by(eapply reached_child;[exact Rh|apply seq_right_run;exact Run]).
assert(Cut:clock initial<=clock hret)by(exact(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))).
exists b,bret,h,hret;split;[exact At|split;[exact Path|split;[exact Beacon|split;[exact Rh|split;[|split;[|split;[exact Run|split;[exact Cut|]]]]]]]].
- exact(YB9(fun x:state 64 HostMemory.HostMemory=>x)no_reads ltac:(intros f Bad;discriminate Bad)_(proj2(proj2 history_prefix_shape)) (set_var(strlit "lasth")val bret)h None(eq_trans(evaluate_code_invariant _ _ _ _ Beacon)C)Hash).
- exact(evaluate_clock _ _ _ _ Hash).
- intros Bo;set(addr:=(bo+n2w off)%w).
assert(Same:forall(s t:state 64 HostMemory.HostMemory),Yy s=Yy t ->memory s addr=memory hret addr ->memory t addr=memory hret addr).
{ intros s t E Old;rewrite<-(f_equal fst E:memory s=memory t);exact Old. }
refine(proj2(Yhox _ b initial _ _ _(fun s=>memory s addr=memory hret addr)Same _ Tail history_tail_checked(YP _ _ C _ _ Rt)Rt)eq_refl).
intros p s t Mark R Step ClockBound Old;rewrite<-Old;apply andb_true_iff in Mark as[Class No];apply negb_true_iff in No.
assert(Name:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo))by(rewrite(proj2(Yak _ _(proj1 block_output_name_checked)_ _ _ _ C(eq_refl:keeps_key(strlit "bo")Ynq YkH=true)R));exact Bo).
pose proof(Yn _ _ _ _ _ _ At R)as Visit;pose proof(evaluate_clock _ _ _ _ Step)as T.
destruct(Yexo p Class)as[->|[->|Bad]];[| |congruence].
+eapply Yemw;[exact M|exact B|exact U|exact P|exact Visit|lia|exact Name|exact Small|exact Step].
+exact(YgQd input ctxt s0 k s t lower bo off D M B U P Visit ltac:(lia)Name Small Step).
Qed.
End QTM.

Module QcFy.
Import QY.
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
Import Qiy Ql9 Qcm QbI Qau QdO QaL Qbe QaX Qro Qh9 Qa4 QbB QKL QkA QL9 Qk1 QN6 Qqm Qcg Qcz Qav Quj Qnc QcO QwM Qg7 QgH Qd4 Qbn QPK QbE QaK QNg Qat QaE QnO Qgy Qt7 Qag Qeh Qay QI2 QwJ QdP Qbq Qbg QcD Q1l QaM Qbw Qiu QbNp QU Qp3 Qgu Qmi QaG QZ QaU QbF QaF Qa2 QbT Qaa QLE Quh QcZ Qxm QR2 QLR QgI Qah Qce QbX Qci QlL QgN Qam Q1g QzM Qd3 QQN QY QT Qd9 Qap Qak Qns Qai QdG QpQ Qew Qaf QJ Qac Qb7 QqR QN QG Qjy QXw QjH Q9U QbM0 QXp Q6a Qcy QnP Qdk QbZ Qjt QjU QiW QdK QZL Qf8 QQ Qaj Qab Qao Qxv QkT Qj3 QoB Qj4 Qda.
Import Base.
Import SourceSemantics.
Import QPD QT QCB QU Qan Qaj Q7e Q9T Qm5 QaC QQ QbT Qa8 Qe8 Qab Qai QdW Q45 Qaf Qao QJ Qbw Qaa QN QdF QG Qaz Qby Qam Q1R QnT Q98 QY Qap Qbn QaF QdG QzM Qj4 Qdh QcR Qda QAU Qcw Qag.
Import Parameters.
Import extra.
Import QQx Q4y Qbh Qew QdK Qxv QZb Q2z QWM QNJ QNs QcR QbX Qtm Qqv QCk QJJ Qa6 Qau.

Import QmU Qer QXw Qq0 QdW QbDU QbAT QbAQ QxC Qd9 QjH Qvq Qe8 QmZ Qdv Qax Qjy QbAS Qai Qde Qb7 QqR Qda Qcy Qac QbT Qjt Qa2 Q6b Q1g QX7 QwJ QjU QZ Qj4 QaF QQ QlL Qd3 QbF QcH QaG QaV Qat QdP Qbw Qag QdG QV8 QG QJ Qaf QN QT Qao Qaa QaU Qbq QgI QR2 Qns Qap Qah Qce Qak Qj3 QY Q81 Qpo QbPu QLR.
Import list.
Import Q8m QgI QgC QzC QvP QYD Q79 QbAy QbAz QbB1 Q96 QbBB QxC Qvq Qos QiA Qci QmZ SiteEm.
Import QR2 Qpo QbPp QbPq QbPr QbPs QbPt Qns QpQ Qp3 Qq5 QqQ Qj4 QmU Qjy QjU QNg QlN Q6b Qd8 Qiy QqT.

Import Qe3 Qr6 Qb7 Qi2 QGe QaB Qay.

Import Qps Qjo QaD QIC QIK QoR QdH QdX QIf Qwb Qtn QaI Qk3 QDx Qpm QRR QGt Q2u Q2I QVk.

Import Q0x QbT Qh9 QbDl QUf QCZ QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QaF Qjq QaL QaX QJ Qac.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV QBo QGQ Qnr Qzm Qrb QwR QwY QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav QHT QO6 QuA Q4T QAf Qkn QKL Qbe Qcy QkN Qxv QWo Qcz QbY Qep QBR Q9s QCm QyA Qju QUl Qdh Qgn QiN Qcn Qde QCp QbDc Qjv Qqi QFh Qi8 QEm Q4W QnY QbI QbDd QbDe QbDf QRi QbDg QbDj QLn QxX QtZ Qj8 Q2p QN3 QbM Qr7 QaM QbPO QoH Qx9 Q3r QU3 QH5 QrL Qwo QbPd Q7f QeC QbPv QdK Qai QmD QVo QCi.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qxl QvQ QAC Qro Qde Qh9 QyA QmU Qew Q2z QbPT QbPU Qcy QbPV QwL QkA QkN QbPS Qis QjC QjJ Qnh QjS QsH QeA Qb5 Qcn QbPw Qer QoF QuT.

Import QZb Qe3 QXp Q0x QWM QcR QdK QG QQ QT QN QJ QZ Qau Qaj QU QY Qaa Qac QdG QnP Qf8 QJJ QCk Qu9 Qtm Qt1 QXB Q97 QI9 QAN QI3 Qao QQj Qmp QmD QU3 Qxv QCZ Qai Qdk QbX Qaf Qqv QNs QNJ Qah Qce QVo QCi QaF Qag Q89 QoH Qi5 Qak QaX Qb4 Qep QaJ Qc4 Qj8 QgA Qb3 QaL Qat QaE Qap Qd9 Qav Qbm QnX QAu QeC.

Import Relations.
Import QoS QP7 QbB QAu Qai Qde QaM QcO Qr7 Qbe QaX QU QaF QZ Qbz QiN Qep Qba Qaa Qab Q3r QY Qa4 Qcm QbI QnX QCC Qvf QaL Qwo QFh QAf Qcy Qh9 QAC Qy3 QuA QbY.
Import panSem.
Import QMS Qbz QuA Qy3 QbP Qav Qnc Qda Qd4 Qqm Qap QZ QY Qba QaG Qac QJp Qcg.
Import lemmas.
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import QLz QnN QfG Qzn QpB Qqb QtC QbK Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK QpO.

Import QhR QY QZ Qim Qav Qhq Qig QaP QfU.
Import alignment.


Import Qpt Qce QCI QjB Qph QbX Qrg Qcx.

Import QOb QO5 Qd4 Qlc Qfv QaF QdB QJN QVw QBo Q9Z QUy QoR QhB QiN QaX Qc4 QvX Qd1 QeF QcK Qe2 Qeo Qbq QaD Qbf Qn5 QDT QRa QTp QyU Qxx Qrj QakS Qpe QQu Qbu Qm0 Q7n Qb9Y QRh Qb9W QU2 QRK QBj QS2 Qb9X QAs Qy8 QqE Qd8 QWx Qpd QUD Qb9d Qhz Q7p.

Import QJB Qpm Qai Qat QaE QT QN QpC Qgl Qak Qa1 QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay Qe5 Qx7 Qkl Qq7 Qch QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3 Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw QAh QFc QLf QHR QM7 Qh2 Q39.

Import QOU QAf QbM Qdg QU3 QbB Qj8 QkN QFh Qh7.
Import finite_map alist.
Import QN QT QJ Qaf QU Qvg QaP QbN Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QaD QY QdU Qap QxI Qam QxO Qgu Qag QbI QQ QEW QOa QbF Qcx Qpt QcZ Qbu QbX Qrg QDk Qji Qkn QSx QjB QCI QdO Qbl Qaa Qbe QaX QqN QnV Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qnh QG Qav Q09 Qsj QsL Qob QzQ Qwc QmV Qb0 QLj QzE Q3N Qyz Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU Q5z Q6D QQi QTQ Qam QcV Q4h Q7k QUJ Qvl Qbe QaX Qta Qwr QY QbS Qa4 QfU Qye QiN Qba Qfa QjQ QCC QQa QbY Qc9 QtP Qyo QpD QDY QnV Q6r Qcy QgA QVo QoI.
Import Qao Qaf Qcs Qkh QrR QaF4 QjD Qdk Qr4 ProtectedGlobal Qor Qda QkS QxT QlN Qax.
Import Qbu Qaa QaM QVF QiY Qiq Qdv Q8r Qae Qaw QN QU QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW Qip Qay QeJ QdU Qhu Qm3.
Import alist.
Import panProps.
Import Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 Qj9 QdY Ql8 Qjm.

Import Qfu Qo5 QoZ Qn3 Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm.

Import QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr.



Import QjK Qt6 Qe5 QiS Qzt Qvk.
Import MessageFields Qim.
Import QNk Qll QFo.


Import QV7.


Import QJb QJU QOG Qdk QVA QcP QzH QaD QaG QaK Qqn QEG QEL Qx0 QeX QmG Qc7 Qae0 Q0f Qwj Qdh Qb4 Qx4 QnV.



Import QoI Q5g Qjo QGt QkN QSN QSk QKI QIi QwH QnH QTL QN3 QbM QDe QP7 Qff QN4 Qym Qkw QqE QJg QbPx QxX QLn QU3 QVo.

Import QbPy Qps QnY Q9R Q9S QMU Q92 QRR QVC Qu5 Qb3t Qb3u.

Import Qcu QeN Qu1 QbCX QR3 Qet QgA QfN QoN QbP QwG Qfb Qb3 Qkm Qnr QJa QJe QII QK3 QqB QKy QlJ QXS Q0Q Q1a Qacr QQ8 QAt Qzm Qtn Qj8 QUf QCi Qcz QcO QrY QbPz QtZ.
Import BBJump QbQ0 QCs.
Import BBSwap QbQ1.
Import Qr8 QbQ2 QAu Qi5 Qsa QbQ3.
Import Qsb BBPc.
Import Qrv QbQ4 QiR Qqk QbQ5 QbQ6 QbQ7 QUM Qlx QCZ QE0 QTj.
Import BBCopy QoC.
Import QeA Qeu QvN.

Import QOQ Q75 QdP QpP Qxw QRM QQz QGX QEz Qoy QkU QP6 Qb5C Q94 QOX QgM QX4 Q5c Q9J Qb5D Qb5E QbDB Qci Q6n Q8R Q5R QzP.



Import QIe Qd1 Qwb QoR QhB QmT Qa0 Qh0 QLZ Qpk QwR Q74 Qrb Qe6 Qcx QAM QmO QcJ QiI QaR Qb5A Q7s Q0K QcR Q5Z Q9o QP1 QoA Qk1 QOz QbAW QbQR Q7T Q7y QAs QdW QbAX Q78 Q9e Qh7 QMu QhT QRb Qqx.

Import QbQS QQF Qzj QPh Qxp QAA.


Import QOe QSR QC0 QDz Qpt QjB Qrj Qxx Qm0 QyU QBj QpO Qcg Qpe QcX Qd8 Qqg QcD QbK QQ5 Q29 QwB QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.

Import QAE QjV.

Import Qcb Qpc QrX QEy QKZ Qbd QGW QGa QAT Qb8 Qbv QIz Qa8 Qby QaC QJI QBM QFG QKp QFg QBn QuD Qte Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qar QgD.
Import QNp QIV QMO QHy Qds QKh QJ2 QKz QiH QIN Qw2 QEE QaA QbG Qcl Qbs Qbj QaR Qb9 QLV QJG Qbo QfV QaI QiX QFk QGV QD0 QeE Qa9 QAS QMw QwK QC6 QMK QzW QHk Qyw Qnw QMX QGp QOi Qbb QeP QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QIE QzD QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth QOH QlP QoX QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF Qd5 QQr QCF QED QDy QQy Qjh QNw QkU Qxw QRM Q7x QSD QQz Qe2 QOQ Qbp Qhz QkD Q5G Qkr QGX.



Import Qll Qc7 Q9H Qog QD1 Q8f Qx0 QakU QmG QaDM.

Import Q6I QTG QbE5 QbQV Qo2.
Import SiteEm QrI Qsq Qiq Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 Qbx Qs4 QoS QnL Qr1 Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qrc Qig QeY QrF QsU QlI QnA Qoo Qki QtA Qsw QfE Qex QoL Qti Ql4 QhP Qs8 QsE Qs0 QmZ CoreSites3 QaB QqL Qsc QlW QyN QyS QcH QoO Qoa QiA Qxu QCw QqO QgC.
Import QvP QFd Qt9 QBe QDH QET LinDom LinRel QEc Qfo QzZ QFe.
Import QbQU QA8 QP6 QbQD.


Import QbQW QbQX QbQY QbQZ QbQG QbQa QbQb QAA QbQc QbQd QFZ QbJ QbQe QbQg QPV QbQh QbQT Qck QaT Qr7 QQe QQI QAR.

Import Qeu QfF QdT.

Import QrV.



Import Q8g QRn Qbh QOt QHJ Q5u Q6J QbLy QbK4 QbQi QbQk QbQl QbQn Q29 QuU QpG Qqc QQa QaJs.


Import QadJ QbL Qjo Qc4 Qps Qy8.

Import QNZ QmT QIe QY6 QlH QqE Qwe Qkw QBF QaMd QbQo QN5 QWN QqA Qci Qzu QHh QwW QtB Qa1 Q0m QaV.

Import Qkh QkS Qmr Qdv Qan QKL QdP QagK Qbq QcR QaqN Quh QhB QaqP QadP QadO QvN QLZ Qa9R QkB.


Import QxW QV9 QdL Qgl QVu QIu QGi QBl QpC QPs QI8 Qwf Qxq.

Import QOe QwB QQ5 QQF Qa2 QC0 Qel QDz QdZ Qpt QjB QvX Qrj Qxx Qm0 QyU QBj QpO Qeo Qpe QcX Qd8 QhE QAs Q93 QDO QS2 QLD Qcp Qas Qkk Qsk Qwk QIg QbM QNf Qcv QiY Qax QjX QfM QcT Qbl Qk8 QSR QWp QbRD QCt QbRE Qcn Qai QBK QyA Qh9 Qde Qaa QbB Qix Qnm Qd1 QlQ Qwb QoR Qdn QbC QbH QmA QaY QaM QDk QaF QEW QaK8 QjW QEX QXJ QfW Quj Qiy Ql9 Qky QNo Qjy QnO Qyn QkN Qd4 QX0 Qk4 QQt QFo Qgp.

Import Q1G Qnc.

Import Q3j Q0P QQk Q2W QOF Q3G Q2a QbK QYn QX3.


Import QBu QbU Qwr Qsg QxS Qb4 Qbm QGE Qvf QaX Qep Qfa Qta Qc0 QBW QBX QFt QGd QjQ Qye QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 QbY QGx QIs QzB Qxi QdG QeZ QaJ Qag Qt7 QqN QaL Qb7 QdO Qbi Qaf QG Qaj Qah Qce Qbu QbX Qbw Qao QaU Qcy QwJ QqR QcP QDY QnV QjH Q0s QMH QhR QbZ QbF QbI Q2P Q3q QTe Qnu Q4a Qav QYO Q3T QEk QAw QZ4 Qbz Q4l Q2e QYC QLE QTJ QDa Qy0 QLI QaO Qf0 QsJ Q2f QiP.

Import QdH QQC QSo Qmw QdX QwY QUU QU7 QSy QVb QSp QAC QA5 QtM Qi8 Qjv Qqi Qd9 QBk Qbe QoN QgA Qqx QAY Qda QuA Qy3 Q8x QbD Qam Qcx Qh0 QwT Qma Qj6 Qji QcO Qcm QcA Qro Qbn Qdg QW4 QYE QAf Qh7 Qba Qkn QbP Qqm Qcg Qb3 QKE Qrv Qau Qzj QqV QdU Qdt Qaw QfG QgM QaP Qeg QcK QPF Qt6 QjK QP3 Qhm.


Import QRI QHD QbW Qa4 Qat QaE QfU QsB QJ QQB.

Import QcZ Q4S Q5j Qjc Qad QaCn Qae QeX Qlw Qgv Qbc QaG QaK Qak QU Qay Qap QdI QiZ QaH Qaq QY Qa6 QZ Qn8 QaZ QaD QN QT QB7 Qmy Qb9U QgP Qej Qnv Ql6 QaDr Qm4 Qa0 QaMy QaDs QNA QaCO QaAk QRq Q5e Q5s QayL QuW Qw4 Qb9P QxG Qbf QLe QdM QQ Qec QaCG QaC3 QLY QIH Qwd QN0 Qac Qb9V QQM Qoe Quy Qb9T Q1A QVT QlA QaS Q58 QcN QzA Q59 QyE Qku QOI Qab QJA Qyy QKS.
Import SourceAllocation.
Import Qb9s Qb9v Q68 Q1A QbA6 Qib.



Import QPs Qoy Qkf.

Import Qmw Qae6 QSp QAC QSy Qkr QBl Qad4 QGi Qgl QkD QpU QeV QjR.


Import QVx Qd5 QR3.

Import QbCw Qiw QbD7 QbCy QEo QbJ Qjd QbD6 QbCx QbAJ Qhw Qm6 QDe QlH QD8 QUX QbDA Qu1 QbDF QbDJ.

Import Qe2 QbDI QqM Q0Z.


Import Qyx Qon QhY Qkd Qx6 QeF QhP Qo2 Qh2 QDW QbDM.


Import QbDN Qjs QbDO.

Import QJs QbHD QbCN QtZ Q6j.

Import Qad5 QqT QRR QDx QAM QdQ QbRF QfA QbRG Qqk QqV QyK Qe8 Qel QaKt Q2y Qa7b.

Import QI8 QjK Qig QIu QaK QdH Qacq Qn5 Qlc Q0y QFZ Qa62 QbZ QiW QbDQ QaiI QBc QdX Qfv Qb3z QdB QbDC QbDS QiU QMT QoU QO1 QadS QDa QEk QoA.

Import QN6 QW4 QDk.

Import QNg QmD Qda Qmr Qkh QkS QNf Qb7 QbAw QbAv QOa Qgu.

Import QlL QoQ QiT Qgp Qkg Qqi QaO Qa6 QbF QBk Qj7 QcA.

Import Qeh QAe Qyl Qdt QkY QaZ.

Import QQN Qwg.

Import Qq7 Ql5 QxO QEW QxI MessageFields.


Import QbDT Qxm QjU Qmi QsJ Q48 Qjt QbDV Qj4 QdG QbBO Qsk QBp Qkl Qk4 QaF.

Import QzA QWH Qyy QAw QVT QRq QkM QbA9 QN4 QHT Q5f QGK Qd4 QdL QPM QbAA Qaql QCs QeZ Qf4 Qgy Qd3 Qaqc QHS QwY Qqm QtM Qro Qbz.

Import QN2 QU8 Qfb QjZ QfN QwG QiP Qkm QRN QbP QbDW QbEN QoB QLR Qj3 Qk1.




Import QRT Qkw QqE Qwe Qa9c QC2 QlW QjP QbDL QpW QbDK Qog Qa0 Qqx QbB QeN QqG QbEM QWI QbT Qzg.

Import QbEQ QbEP Qiu QjE Qbw Qy3 Qcm Q3k QcZ Qc4 Qpd Qb8 QIg QUL QkN QYE QJN Qb3 QoN QAt Qh7 QFh Qet Qj8 QgF QxX QSN QAf QbDP QgA QbDX QPb QKI QnH Qbe QbDa Q4m QwH QaR QmS QIi Q5m QTS QbDb QSk Qnt QTL QCi Qcz Qnz QE0 QCZ Qi7 QiR Qng QTj QpA QbEL Qpz QUM QbD8 Q50 Q5t QbCv Qa2 QxQ.

Import Qd1 Qb4 QNZ Qps Qjo QhB QaD.

Import QaU Qbu Qrg QbX Qkn Qa9S QnV QaX Qbm QaJ Qa9T QDS.

Import Qbq QDT Qa9V Qa9W Qa9X QXd Qf5 Qa9Y Qba QiN Qgn QbU QpO Qc0 Qjv Qd9 Qbn Qap QLD QhR Q57 Qy8 QvX Qm0 QCI QJB Qrj QUs Qce Qt7 Qa3 QQu Q2t QBX Qa61 Q5L QBW QbY QBu.


Import QbEO QqH Q7S QcK QbI Qbh Q3O Qd8 Qcg Qx7 Qa56 QNd Qa55 Qa53 Qat QaE Qc7 QcV QbS Qqt QQi Qk5 Qbi.

Import QD5 QCd QaER.

Import QbNF Qkb Qpm QyR QQ1 QbES QT3 QJd QbET Qke QVy QbEU QXU QbEV Qsu QbEW Qeb QeT QfK Qgf Qg0 Qi9 QBI QdM Qgj QaG Qqr QpF Qdj QfB Qbo Qfl QvH Qlt Qno Qfj Qb2 Qve Qfk QiB QzI Qdn Qgb Qbf Q0d QLu Qbg QdI Qu0 QcI QbD QgB QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e QAI QbM QlN QaAE Qgr QS6 QgD QcN QzR.

Import QuD Qcp Q25 Q7w Qr2 QjI Qb9 Qoh Qnw QSK QzW QeP Qg6 QM8 Qait Qar QaA Qbj Qcv Qdy Qais QfQ QMI QdF Qgm Qkc Qf7 Qgg.

Import QQl Qcw Qj0 QcB Qdv Qjb Qnd Qh8 QVR QcF Qbs Qgo Qai QfD Qg5 QgX.
Import QN QT QJ Qaf QaN Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qf2 QbH QfC Qa1 QQ Qaa Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QFL Qcl Qbt QCb QbG Qbb Qb1 QcW Qaq QaI Qfi QlS Qbp.
Import Ast HostMemory.
Import Qb1z Qu4 Qfd QdF QEN QbU Qpa QEa QDq QRZ QS6 QeP QbG QbZ Qadb Qb9 QUT Qfi QpK Qadc QjI QHk QzW Qacx Qte Qacy QuD.




Import QnT Qno QfL QhZ Qcl Qbs QfZ Qeb Qb1 Qgm QiM QgD Qbt.

Import Qaam Qacu.

Import Qoh QPZ Qkc Qdy Qcw Qj0 QgK QFb Qsm QiL QYc QAn Qa8 Qxj QBs Qca Qx1 QgG.

Import QSJ Q7m Q5P QYN QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun Qaz Q1c QMe.

Import QOs Q8I Q7L Q8N Q8Y Q9c QXy QgL QaiZ Qaj3 QCJ QlS QP1 QoA Qbb QaA QaW Qmy Qas Qa5 QiH Qaib Qaid Qaic Qaih Qcp QO4 Qail Q25 Q9Q Qaij Qaii QmS Qb9F Qb9G QSK.

Import QcD QaP QaO QgT Qfl QdT Qdd Qbi QcU Qlf QbO QgV Qai QbH QgS QfW Qco QlC Qml Qmm Qi9 Qdz QcN Qdj QdM QlE Qih Qjn Qdp Qgf QhN QfK QfB Qmj QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qb2 Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QcC Qn9 QpT Qnq Qmn Qv6 Qbo QlA Qvy Qlb QbQ QaH QaQ Qd2 QAK QfV Qub QcF QDp Qib Qbd QrM QDD QDE QDL Qbr Qch QDc Qe6 QDd Qc8 Qa9 Qdi Qdm QaVe QaY8 QqF Qq2 QpH QwX Qxt Qjb QcB QaY9 Qh8.


Import QQl QMI QajB Qb9H QVn QwZ Q47 QR1 QsN QPD Qbj QUm QWF.

Import QOg QIl Qf7 Qgg QacH QiW Qf8 Qaq QMy QaI Qg6 QwP Qr2 Qgr QM8 QeI Qaiu Qaix Qb9I Qb9E Qb9J Qnw QZA Qbf QBb QsS Qfo Qxo QzF Qc5 QbL QaB QHj Q2Q Q1w Qfg Qvp QG QacR QaN Qac Qb9L Qb9K QOh QgB Qqd QOd QbT.

Import Qa3 Qdk QaL Qag Qat QaE QbK Qyp Qaj8 Qdo QJ8 QfQ QfM Qsh Qbv QbX Qcv Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qad QvE QMm QiO Qft QyH QqZ Qql Qan Qj2 QcT QFN Qam QaS Qcb Ql3 QcY QfO Qey Qgc QdR Qow QcG Qdx QiY Qgi QR3 QPM Qet Q0Z Qu1 QeN QoN QEk QaR Qbp Qae QbJ Qjd QCd Qel Qng QUX Qh2 Qx6 Qi7 Qaa QlH.

Import Qah Qaqc QHS Qaqd QGQ Qzm Qc4 QbEV QbEW Qke Qyx Qfb QwG QqH Qg7 QQ4 Qcq QFs.

Import Qwk QadF Qxa Q7F Qau Qaj QdJ Qjp Qrs QbCQ Qbg QRl Qa0 Ql5 Qqn QbCS QbCR QLg QeF Qe2 QbCV QwH QbCW Qu5 QDS Qbw QKI QbCO.
Import QBl Qgl Qbu ProtectedGlobal.
Import QbCP QVd QjR Qkw Qak Qgw QaFW QxS QaX Qb4 Qep Qdt QRi Qaw QD8 QQ8 Qsg QaD Qyg Qa8v QCY QeV QbCM QadE QN3 QbCN QJs QdP QPb QbCf QbCg QbCe QbCb QbCd QkM QgF QtM QEo Qoy QMU QtZ QBo Qnt QDe QbCp QE0 QyK QN QT QU Qc2 Q7E QZ QY Qap QQ QGw QnL QbM Qd4 Qbz Qgn Qav Qcg QbF QaZ Qa6 Qii QaG QaF Qj8 QgA Qh7 Qqx Qro Qb3 Qqm Qd9 Qd8 Qbc Qba Qar0 Q4w Q6l Q5Q QJ Qaf Qab QcA QaK Qbn QhR Qc0 QP7 QbCk QbCl Qo2 QQx.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import QjC QjJ Qis QqN QYa Q8X Q9P Qof Q3w Q2m Qnh Qod Q19 Qn0 QaqM QjS QsH QeA QbBT.




Import QTS.

Import QbBx QbBz QbC1 Qh2 QOU QbC0 QbC2 QiR QbC4 QbC5 QbBs QbC6 QlJ Qkf QiV QkW QhP QbC7 QbC8 QbC3 QyK QDx Qpm QbC9 Ql4 QhL QeY QbCA QbCD Qu5 QXd QJg Q4w Q6l QM7 Qff Qel Qnz QbCq QbCF QQO Qx6 QUX QDe QlH QbCI.

Import QkZ QqP QbBo Qnt Q5m Qi7 QbCr QqB QbCs QbCt QbCu QTj.

Import QAt Qcu.


Import Qb9y QYC Qy0 Qgh QbA1 Q68 QzA Qmy QjK Qsx QKD QPe Qb9h Qll QbA2 Q2f.

Import QgO QiX.



Import QbA8 QRG QAw QWH Qpt QEk QDa.

Import QmS.


Import Qmi Qsk QbAB QlL QkT Qu1 QbAO QbAN QbA6 QOK QeX Qmk QgT Qgv Qn8 QiZ Ql6 Qnv Qlw.

Import Qm4 QuW Qej Qw4 QoT QyD.

Import QO0 QKT Quy.

Import Qxy QaCj Qec Q5s QRq Q58 Q5e QaBh QSs Qyy QR4 QRt QSd QSe Qys QLq Qsp QPj QgP QRX QxG QSI QSf QTf QlP QJn QTb QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 QHQ Qjx QVG QVH QTE QV2 QWm QWb.

Import QW9 QV3 QW0 QabT QXI Q3h QabZ Qabd Qaba Qib Qdo QbEV QbEW QadB QadC QadD QaAD Q6j Qaqx QtM QgA Qro QbBw QbBb Q7F Qrs QaMi.

Import QbDa QbCU QgF QkM QbCO QUy QDS QwH QbP QIi QuC Qxa QdE QhQ QMU QEo QVC Qeo Qoy Qb49 Qj7 Qo2 Qb4A QPb QPM QoN QN2 QGK Qkm QVx Q1X Qb7X QbEu QQT.




Import Q1W QaZX Qcz.

Import QLE QTJ Qjt QjU QaqR.

Import QbEw QbBO QfN QsJ QbDT QRN QiP Qj4 QU8 QwG Qet Qb3 Qh9 QkA QFh QWI QeN Qzg Q2G Qgo QfD Qg5 QgX.





Import QeK Qek.

Import Qhe QfX Qhg QgW Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg Qhk Qgt QbV QhW QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qfe QeR Qes Qf3 Qgm QiM QFb Qsm QiL.

Import Q8k QYU Q7K Q1c QXy QwP QWF QUm Q8I Q7L Q8N Q8Y Q9c QpC QBz Qmd QiG Qog QqM Qe5 Qx7 Qkl Qq7 QBN Qk4 QkQ Qs3 Qup QCK QC4 QCg Qqa QtD QEr QDF QCq QDB QDw QFS QBc QGB QG2 Qmw QGS QBp QGT.

Import QYd Qadq QajI QajN QVk QajR Q8Z.


Import Q8D QajE.


Import QadX QaMh QadY.


Import QEs Q2H Q5l Qadp Q8j QajX Qiz Qajn QajW.

Import QbF1 QAX.

Import QZA.

Import Qrb QbF2 QbGi QbEP QbGj QbGk QbGn QbGo QbGp QbGg QoU QbGq QbGu QbGx QajV QbGX QbH2 Qus Qjv QkN QbH3 QbH4 QGt.

Import QbH5 QbH6 Qps Qcm Qjo QbHI.

Import QGL QbEt QbEv.

Import QV7.

Import QM8 Qg6 QbEX QPD Qxe Qgw QD8.

Import QVw QbEr.

Import QakH QbEs Qn5 Q0R QqH Qke QIK QIf Qb9a QO5 Qqj Qfv QakQ QoR Qwb Qpd Qfb Qyr QR1 QS6.

Import QadZ QDr Qadj Qadk Qada Q9G QOs QO4 QgL QG8 QVB Qr2 QeI QajT QajU QmG QSK QWc QFs Qj8 Qd8 QbM Qh7 Qqx.


Import Qoe QB1 Qkk QUT QDq QRZ Qacp QaxW QDy QtN QaxV QED QCF QHy Qawe QHZ Qb08 QaxO Qax2.




Import Q0s QaMR QdW QfW Qsu QbHJ QKp QbNG Qjl Qmc Qkd Qor Qa9O Qr4 Qiq.

Import Qw0 QxD QaCz QaCx QaDH QaDK Qxp QaDJ QaDG QbK Qiw Qyi Qp8 Qk2 Qvt Qmg Qa3K Qkh.

Import QacL QDT.

Import QacM QEN.
Import ReachReturning QXn.


Import Qrn QVe Qsz QkE Qadl Qhz QadW QOQ Qe2.

Import QjP QhY QnE QQC QQH.

Import QWE Qgs QvX Qwr.
Import ReachKey QHR QLf QFc QEa QbU.
Import Qql Qu9 QqD QuX QeS QiY QfM QxK QAq Qo9 QAO QaCv Qyp QaMl QaMo QFJ.

Import QaMp Qgl Qxx QwW QeV QaMS QeJ Qf5 QQZ QjE Qk5.


Import QwI QbS QbRJ QSW Qqn QAh.


Import QCJ QaAm Qaco QZe QAR.


Import QbRK QEw QbRI QbRH Qiu QpW Qpa QbB Qa4 QCD Q8H QeF QkB.

Import QbBV QbBY QbBZ QbBX Qd1 QlQ Qcx.

Import Q4m Qmz QbBk QwN QayU QEe.



Import Quq QbRP QbRO QtI BBCall QbRM QbRL QbRQ QbBa QbBy QbBt QbBr QbBn QbBe QbBq QbBW Ql9.


























Import QcC4.




Import Qfh Qdu QdN Qco Qbk Qf2 QfC Qa1 Qfs Qf1 QeB QcT Qey Qd2 Qdp Qc6 Qdm QcE Qfz QeL Qfq Qf6 QdR Qf9 QeD Qg8 Qgi Qg2 QgQ Qgc Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qea QhJ Qb0 Qfx.



Import Q5V Q5O.


Import Qac0.




Import Qc7 Ql5.

Import Qauw Q90 Qfd Qtc QrN Q6H Qayz QazF QazG QazH Qi3 Qan8 QcL Qci Qgy.





Import Q6t Qv2 QQd Qabn Qxz QbO Qe0.

Import Qyh QvT.






Import Qahk Qh8 Qq2 QVW Qac4 QBJ Qabz.

Import Qgr Qad1 Q6i.



Import QCr Qac8 QaiU QaiT QwC QacA QaiV QaiW QaiX QaiY QacV QacU QacX QacZ QaiL QES Qaan.


Import Qkc QfQ Qcs Qf7 Qgg QcB Qj0.

Import QfK Qgf Qg0 Qi9 QBI QdM QpF QfB Qfl QvH Qve QzI QLu Q8e.

Import QIl QPZ QacH.

Import Q7m Q5P QacS.

Import QgD Qno.

Import QOg Qa8 QMe QgG Qac9 Q5q QacC QacE QZX QmA QYB QgV QjW Qde QNo QgS QdT QY8 Qjw Qjn QZl Qi2 QvJ QmW Qzo QfF Q0t Qr6 Qvn Q0e Q5p QnO QaX Q41 QSU QPJ QTh QTk Q15 Qfu.

Import QaZ QgB QO8 Qo0 QdI Qabv Qii QeT Qqr Qlt Q63 Qac5 Qac7 Qsg QxS Qb4 QaJ Qep Qbm Qat QGE QiN QcZ Qta Qbe QFt QGd QjQ Qye QF9 QFR Qgn Qf4 Qd3 Qi8 QGx QIs Qxi QqR.

Import Qcy QwJ QDY QnV QI2 QMH.




Import Qow.




Import Qt1.

Import QNs QNJ.






Import QacB.



Import Qdj Qft QfO Qcq QaS Qb0K Qb0M Q5X QBA QKg Q8W Qun.



Import QaiC QYc Qac3 QacF QSJ Q7J QYN Qajs Qaca Qacb QaiM QacW QacG QaiP Qb0L Q6m QacT QaiN QaiQ Qacc Q8E QcC6 QcC5.



Import Qjy Qcn.






















Import Q8P Q5r.



Import QbC.

Import QdS.



Import Qb5.

Import Qca.



Import QLA Qn4 QpH QpM QF0 Qbo Qu0 Qxj QgK Qx1 QKQ QOf QPd QAI Q7P Q6U.


Import QCb.




Import QaNZ Qb0O QrW QZn.

Import Qc1.

Import QBs QFL.





Import QjY.


Import QIk Qic QKd QNF.


Import Qa9.

Import Qc8 Qdw Qdq Qev QiB.

Import Qb0V Qb0U.


Import Qck QdO QcP QgN QaT Qc5 QcI QcS QlR QbN Qla Qlm Qcv Qb0Y Qb0Z QcC2.

Import QbRR Qjj QbPg QiU Qfa Qb0T Qpx QJ7 QvI QHa QcW QPQ Qb31 QYe.


Import QbPh.

Import QbPk QbPm Qer QcC9 QbI6 QbLT Q6a Qud QbPl QbPj Qac1 Q6k QiD QgM.

Import QuT Qk3 QwO.


Import QcCB QcCA Q8M Qd9 QaqS Qacl QdL Q0x QbAI QXp Qak2 QdK QZL QJJ QaEr Qack QVz QaA7 Q8L QaA5 QaG QhR QjD Qmp QaAB Q0D.

Import QQj Qby QwF Qy9 QbI Qjp QaEu Qjq QaMt Qabu QT1 QWM QaEw QaEx QaEy QaEv QaF3 Qnc QaF6 QaAc Qa5u Qdy QacI QNE QSH QA4 QPK QaYS QacJ Qch QAn QwM QVa QCW QgH QoQ QcA QiT Qkg Qqm Qk1 QaiO QU6 QVF Qda QrR QkS QmD QNg QnX QoF QL9 QN6 QaE.

Import QhE Qb5x Qb9b Qad3 QFG Qcg QFn Qd4 Qb0N Qayn QdH Qgp Qnu Qgu QVi QdG Qdh Qt7 QbY QaAI QV8 QUJ QeZ QaAJ Qach QaRJ Qacg Qj3 Qaci QadV QkG QzB QcC3 Qxk QdX Qid Qbu QAv.



Import Q91 Qv7 QnP QyC Qqv QPY Qce QbX QI7 QOD Qts QbZ Qbn Qau QoA QBD QcJ QiI QIp QbJh Qh4 QgE Qe3 QdQ Qks Qbp QWn QDQ Qg7 Qabt Qeh Qb7 Qdk QaL Qfc Qaj Qai Qcf Qb3E QbJp QEp QbJo QbJr Qb3O Qd0 QgZ Qcw QDn Qaz QS7 QbJs QacD QQE QGY QiW Qrq QAN QI3 QI9 QbJt QXC QbK9 QbHx QbK0 QbK2 QbJy QacN QQv QLw QbJv QbJu QbJx QK0 QtT Qb3F.

Import QXx Qbw QdP QNR QgI QcD QcR.


Import QAz Qcl Qbs QaW QcF QaQ Qbd Qwm Qb1 QoK Qh5 Qe9 QkX.

Import QawA QawC Qaw6 QVl QUi QfP QaEo Qaw5 QfV QbHe QawF QbHg Qwe Qkw Qjs Qtm QUE QbHf QqE QbI1 Qbi Qbg QbI4 Q9x QaV QOj QbNq QbT QazL.

Import Qdn QaY Qba Qa6 Qfk Qav Qhq Qm2 Qoz QoJ QmI Qdi Qhu Qe6 QrA Qdv QE8 QFE QqJ QbF Qao Qak Qe8 Qbq Qdb.
Import Qgj QxU Q0d QMt Qeb QbE QbH QaNb Q5k ProtectedGlobal Qa3.
Import Qbl QbD Qbv Qc0 QzG Qf8 QL8 Qaab QAo QwX QaAA QUx QaP Qbx QaK QjH QE7 QaF QAW QbPn QcC7 QFy QuJ QEg Qky Qi1 Qmb QNU QCk QbKl QbIa QbIb Q1B QbKA QGO Q8S QbIV Qbh QpP Qa2 QbKC QcCC QbIU Qbc Q6c Q6y Qar QcCD QcCF QbKB QMo QBw Qdc QF1 QaU Qnk QZz Qag QQm Qm6 QaB Qhw Qly QjI QbJ1 QOC QAZ Qxw QazN QOX Qw2 QzD QrX QkU QaC Qbt QiH Qb8 Qbz Qap QbA QbJ QcX Qdt Qka QyI Qcc Qbf QcC Qax Qb0c Qb0f Qb0e Qb0t Q1P Qan QZ QcH QdU QcY Qdx QcG QaM Qds Qcb QaN Qaw Q4L Qbb Qeq QaD QvE Qn1 Qa0 QbL QbQ Qgb Qa7 Qdd QcU Qam QiK QqZ Qb1m QE5 QiS Qamn Qjd Qay Qio QcN QarV QiE QbKD QazO QXD QbKE Qd5 QeP QHu QzR QbR QawB QwK QaR QaA QCE Q2v QbG QGu Qez.

Import QZa QeH Qb3g Qty Qem Q9I QPU QfH Qb34 QbKF QiC QbKG QbKH QbKI Qaw7 QfZ Qje QdV QkI Qdf QqK QYV Qhv QnQ QA2 QC9 Qah Qaf Qab Q2c QVD Qaw8 QAy Qb4E Qas QaI QlS Qa5 Qato QhZ Qcj Qbj QfL Qaq Qad QJ QY Qae QaH Qaa Qac QQ QG QN QT QU QaO QFp QpK Qoh QIw QHI QJC Qfj Qdz Qfi Qnw Qb2t Qb4F.

Import QCS Q42 Qb2 QdA QRS Qn6 QbKJ Qb4G Qcp Ql2 QoX QbKK QbKL QLv Qjz Qj5 Q6o QbKM Q1O Qb9 QnK QYQ.
Import pan_commonProps.
Import Qaz Qcc Qcr QeQ Qb1 Qar Qe9 Qh5 Qmt Qic Qes Qcl Qnl QkX QeR Qyk Qkk QB1 QlP QNM Qje QaC QgO QmQ Qj5 QCE QPU QlS.




Import Qn6 Qb78 Qb77 Qay6 QBf Qec QCX Q8l Qty Qez QkI Qem Qbs QGO Qd2.


Import QbIb QbIZ QbKB Q6y QbIa QbIY QOj Qve Qqr Qlt Qit Qb8L Qih Q3h QV4 Qb9 QSj.


Import Qfi QcW QbKD Qjz.

Import Q6o QbKb QbM9 Qks QhE QbKW QbMD QbME QbMC QbNq QazL QcCE QcCH QbMJ QGR Q0L QcCF.

Import QcCJ Q0n QcCI.


Import Qb8 Qbz Q91 QNR QnK QeH Qh4 QfP Qf8 QAN QUx Qb3B QcR QdW Qb0F QbR Qg7 QI3 QI9 QtT Qb3C Qb3D Qb3E Qb3G QiD QbG Qhu QaN QbEI.
Import QmP ProtectedGlobal Qbv Qbr Qyg QjP.
Import Qa3 QaeU QGY Qsx QLF Qbc Qo0 QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QvF Qbo QgS Qgv QUq Qdu QT2 QVq.

Import QarK Quz QXo Qzz QR6 QRL QA2 Q1d Qn9 Q5H QarP QnQ QarQ Q6u.

Import QatE Qasn QatF Qat1 QatG QatH QatJ QatI QatP QatU QatX Qata Qath QAy QeG Qati Qat5 QatA Qsk Qat9 Qkp QatV Qatm Qatn QdI Qww Qdf Qhv QyQ Qb59 QLv QfH Qb3I QdV QbKA Qcj QbMA QbKX Qd7 QaA Qbd QcF Qbb QaI Qbt QaW Qd5 Qbj QaR QXD QRc QqP QiE QQL Qek Qno Qgb Ql2 QcE Q7D Q8B QHj Qb2 QfL Q73 Q4K Q8C QaNj Qlb QdM QcN Qfj Qdj QaH.

Import QhZ QkZ QaQ QcC.

Import Q9y QbMB QMo QbI0 QbHg QUE QbI1 QbHf Qtm QbQ QbI2 Q6c QF1 Qbg Qmy Q1P Qau QbI3 QbI5 QBw Q9x QbI6 QbIQ Qjd QbA Qas Qaq Qio Qa5 QbIS QbIT QbIU Q8S QbIV QcD QgI Qac Qbh QbIW Qqv Qrq QCk Qah Qce Qdz QbU Q0D QbIX QHu Qcp QQm Qdc Q88 QbIv QbIw QbIx QbJ3 QbJY QbJR QbJS QbJU Qft QbJW Qay Qdy Qfo QbJ Qa1 Qbx Qb11 QahE QaY QayJ Qb17 QSr QE4 QbE Qck QaT QzZ QcS QFl QaKg QayG Qb1A QFq Qb1C Qb1D Ql4 Qb1E Qb1F Qb18 Qb19 QbJZ QbJa Qb1G QFO QFw Qb1B QdJ Qjp QdT QayF QBT Qyq Qm6 Qo2 Qkw Qwe QNf QN QT QJ Qaf Qao Qaa Qae QbX Qab QvB QbE7 QaCv Qa2 Quu Qam QbED QXB QbEE Qad QZ Qci QU QY QC0 QDz Qhw Qel Qm3 QA8 QQ QjV Qap QEI Qay8 QbEH QbE0 QaP QaK QbN QgC QdZ Qaw QcU QcH Qdx Qeq QcG QcY QaS Qalc Qax Qbl Q1B QjX Qql QG QcT Qan Qaj Qj2 Qcb Ql3 QfO QdP QhT QpP Qag QaU Qbq QbJN QbJO QbJ4 QbJ5 QAm Qbu QbJc QbJb QbJP QbJQ.

Import QbJF Qyq QbJJ QbJM QbJI QPr QbJB QbJD QbEF QbDx QbDw QbEC QQm Qhw Qcp QZz Qoh Qib Qly QlS Qfi Qb70 Qbt QaH Qax6 Qnk Qbl QhT.

Import QbV Qa9 Qby QcU QbJW QbI0 QUE QMo QbKb QbKa QBw QbIw Qtm QEh QgG QaC QeE Qau Qaz Qca QcG Qa8 Qar QbKg Qx8 Qjp Qdm QeL QbE QaJ Qoo Qalc QcH Qel Qa2 QdZ QOj QtS QbIt QpP QbIu QaD QUw Qp4 QtB QbH Q9x QbIz Qck QaT QGR QbIy Qm6 QbMD QbJ0 QHu QV4 QSj QaI QaA QaW QaQ Qcl Qbs QbG QbMG QcQ QcE Qc8 QdJ Qbk Qs5 QbMI QbMF QbJN Q88 QRx Qci QQL Qb8 Qbz Qjz QF1 QbQ Qas Qdc Qa5 Qdz QfZ Q9y Qbj QtT Qjd QbR Q1P QdI QaN Qyg Qds Qip QfU Qhu QaP QayI QjP QaB QbJ QiS Qb2 QbiN QbEI Q1B QbKW QbKL QbME QcCK QcCL QbIY QRc QaEv Qc6 Qve QaMo Qa7 Qbi QaMl Qva QaMs QiW QaMm QaYP QacP QacO QacN QacQ QeJ Qqd Qbo QgB QGY Qav Qa5u QaAc QaEx Qkw Qwe QqE Qaw QQ QdP QaR Qh4 QfP Qaq QnK QeH QfH QbA Qbb QZ QbX Qab Qaj QQv Qrq Q8Q Qbg Qac QNR Qbh Qb3e Qxo Qb0F Qam Qcw Qbq Qgj QxU Qb3f QjH QqR Qcy QwJ Qbw QaU QJ Qaf Qao Qah Qce QaO QdG Qe8 QN QU Qim Qag QcD QT.
Import ProtectedGlobal.
Import Qa0 QcZ Qap QaZ QaK QY QcCM QS7 QbMH QdW Qa3 Qcs Qqe QbN Ql3 QfO Qft QcY QaS Qdx QaM QG QuX QiY QfM Qdy Qcv Qax QcR QaV Qaa Qae Qad QbMJ Q0L.
Import HostMemory.
Import QbCK QbCJ QbCH Qbe Qcm Qr7 Qon Qe8 QqL QbCL Qbq Qd4 QQ9 QsP QIT Qa0 QaP QaG Qgs QfU QaD QbL QaZ Qdt QcK QaB Qa8g QFQ Qip QtG Qa8h Qo0 Qow QcX QQt Qa5o Qa5n Qa3 QzH Qak QaK.

Import Qa8i Qsw QBT QFA Qul QPr Qhq QdI.


Import QbCM QRl Qfo Qdy QbJ QlJ Qr5 QFU Qel QbCG.


Import Qhw.

Import QbK QnG Qgl Qeo Qd8 QUX QJs QyK Qng Qj8 Qb3 Qh2 QbM Qx6 QeF Qi7 QD8 QDe QlH Qgr QaiZ Qr2 Qa9c QuC.

Import Qb3H QiC QbKM QbMC QLv.

Import QVL QbJm Qh4 QfP QfH QcCO QcCN QbJn Qoh QbKb Qn6 QRS QkX Qjz QSj QBw QMo Qjd QaR QJn Qfi QsT QaZs QaZe QHQ QaI QoX Qcp QCJ QlS QWa QaJo Qabg QB1 Qkk Qbj QcCP QeP Qb8 Qbz QiE Q1X QiD Qap.

Import QEU Qsd Qsr Qdf Qez Qe9 QnR QbA Qbb Qbt QcF Qbs QaQ Qcl Qdc Qas Qaq Qaz Qar Qb1 QaH Qac Qje QdV QauA Qhv QbR Qh5 Qs7 QPn QgE Qmt Qa5 QGJ Qau3 QnS Qu3 QavB Q0d QLu Qu0 QEY Qno Qb2 Q2d QSM Qb2J QcN Qb2T Qb2S Qb2R QfZ Qnw Qcj Qd2 QaW Qio QWO QWl Ql2 QJC Q3p.

Import Qlb QeT QcC.


Import QoK Qbo QbKX QQL Qd7 QNG Qb9 QbMB QbMA QbMI Q9y QbHJ Q25 Qaia QkZ QXD QcCQ QbHL Q7w QgG QcCR QcCS Qeb QXy QdJ Q88 QbIv QbIw QbIx QbJ3 QbKY Qb3e Qxo Qo2 Qyq Qcs QbKZ QrV Qbc.
Import QDs QOV QAV ProtectedGlobal Qe0.
Import QbJX QbJW Qnk QZz Qay QfF QbJ5 QbJc QbI1 QUE Q1B Qa2 Qtm Q9x.


Import Qvn QD4 Qcb QgV QC5 QagR Qko Qj2 QdN QmY QIU QEb QagS QahC.


Import QbMH QGY Qxt QwX QpM QqF Qq2 Qfs Qnd Qjb Qj0 QbMJ QQl QbMK QuX Qwz Qql Q3F QyZ Qex QfE Qa1 QqE Qwe.


Import QiW Qi1 QaYS Qf8 QZ Qy9 Qb7 Qrq QaEx Qkw.

Import QbE QaT Qck Qbv Qsh Qaw QU Qbk QbO QbHh Qagd QC8 QC3 QbI Qeu Q2X Qwn Qa7 QaeI Qyp QDV Qch.


Import QbJd Qkh QVF Qda Qr4 Qdk QiY Qiq QkS QU6 Qnc QaF3 Qe3 QbHx QS7 QbHy Qzs QCL Qzo QcY Qdx.

Import QcU Qeq Qcz QgI QcD Qbg QbX QdP Qbw Qag Qbu QjD Qjp QaCw QrR Qbd QgN QbD QaEp QaEt QAN QY QcG Qby QaL QaYP QT1 QeL Qa9 Qh8 Qt1 QQj QwF Qdn QeK QzI QlK QNQ Qcd QcL Qm1 Qcq QaM QaS Qfz QT Qbl Qab Qan QdE QaWu QCr QaEu QbH QfX QaN QaYT Qax Qb3M QxK Qcw Qah QaMl Qu9 Qau Qaj QaO QQ QQv QcB Qai QaqX Qaf QfW Qao QJ Qaa QN Qad QaU QG Qam Qf7 QaYV QaqY Qae Qgg QbJe QZA QaMm QaMs Qva Qav QbJf.

Import Qap QcCT Qva QbJg QbML Q1e QVL Qb3i QRS QdA QaA QbG Qar Qvn Qbb QaQ Qbd QaW QZ Qaq QaH Qb3F QxU Qih Qck QwF Qdh QdG Q4T QiG.

Import QcCR Qb3j Qc6 Qgj.
Import Qb3O Qcw QdP Qbw Qbg QcD Qac Qbq QaU QgI QQ QG Qaf Qab Qbp Qad QcJ QaR QbR QU QN QT Qaw QS7 Qb3e Qxo QGY QdW Qa3 ProtectedGlobal Qwe QcR.
Import QcCV QcCU QcCW Q8Q QNR QbKh Q8r Qae QAH Qak Qbl QoV QaZ QvU Qax QAO QAm QJ Qaa Qao Qdv Qah QY QaP Qbu Qam QbJ QbX QcCX QcCY Q0L QCd Qhw Qag QaD Qa0 Qp4 Qjd QaV Qm6.
Import Classical_Prop FunctionalExtensionality PropExtensionality.

Import QcCZ QcCc Qwe QbMC QbHp QcCX Qam Qm6.


Import Qc6 Qgj QpF QfK Qdz QfB Qlt Qdj Qqr QXv QBa Qax QZz QjD Qdh Qag QbX QaU QcCd QcCR Qnw Qve QiE QcCP Qtm QQx Qo2 Qabw Qa2 QnK QeH QfH QcCF Q9y QRc Q8S Q0L QcCE QbIu QbE QcCe QbIV QbIU QNR QaV.

Import QbiN QN5 QBF QjB QRn Qbh Qbi.
Import QbU QQu Qbu ProtectedGlobal Qa3 Qak.
Import QOt Qbo QhE QYU Qo0 Qbc QDO QaH QaK Qa1 QfE Qex Q3F Qcb QyZ Qsw QaO Qb04 Qas Qa5 Qbj Qcp QeP Qbz Qqg QbR QbiO Q6z Qjd QG QT QN QJ Qaf Qaa QQ Qap QkB QbL9 QHJ QcH QbL Qay Qyg Qeu Q7R Q5u Q6J QbLB Qbp Qac QY Qpe QU Qab Qae Qad QZ QbLA.
Import Parameters.

Import QgK QAn QcCf QbLC QfW QcCW QcCV QiC Qb2w QcJ Qb2y QCR QTd QZa Qb3l QVL QiI Qb3m QFr QEP QsI QdA QYg Qeu QB9 QVj Qbp QbKv Qb4F QaxV Qb8O QcCN QGN Qcj QbR QkX Qh5 QBV Qb3H QeH QaR QaA QaI Qar QbG Qsd Qsr Qty Qbj Qbt Qau9 Qxb Q1x Qab Qd5 Qn6 QfH QRc Qb35 Qb34 QlS Qb3I QbJl QRS Qoh QcCP QcCg QbJm Qnw QcCR QcCQ QaZV QcCh QcCd QQ QaH QcN QXl Qaf QfI QT QN QF2 Qbf QU QY QJ QG Qaa Qxd Qds Qbw Qac QaP Qay QaZW Qbo QcK QKg QaN QaY QrM QaC QZ QaK QlH QAE Qth QaD Qfd Qgv Qo0 Qaaf Qad QiZ QdI Qaac.

Import QgO Qaag QbD Qaah Qdb QdC QiD Qb8N QeP Qcp QIw QiX QbKu QYR QJ5.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu.
Import Qb3j QdP QgI QcCU Q8Q QNR QaV.
Import list rich_list.
Import Qxu QiA QbD QAO Qwz QqB QcCV QcCW QcCU QcCY.

Import Qm6 QbKY QbHh Qb3e Qxo Qnk Qkw Qo2 QaU Qyq Qcs QaS QbE9 QbKo QbKr QjD QZz QbLD QHJ Q6z Qao Q0D Qtm Q8M Qt1 Qo1 QbE0 QFU Qax Qan QG Qbl Qj2 Qcb Qau Qg1 Qql QjX Qiq Qcz Qai Qav QbH QcG QfM QbLE QbE8 Q2g QaB QT QU QZ QaN QaWQ QQ Qaw Qab Qe5 Qac Qaf QJ Qbo Qaa Qad Qam Qay QbX Qae QN Qaip Qa3 QbJ QaP QcCk Qbp QbKs QcCj.

Import QcCl QcCm QcCi Q8S QcCe QdZ QcCE QbIu Qci QcCn QcCo QcCa QcCb QcCc.
Import FunctionalExtensionality PropExtensionality.
Import QcCa.

Import QbPf QbPe QaEz Qdk Q8P Qb0O Qh4 QbI Qfa QwM Q1W QvI Qai Qav QjW QA4 QdQ Qfc QVi QiT QbF QcI QCW QaL QbD QlR QdG Qap Qgp QEj QxE QlK QdE QbPl Qe3 Qj0 QaY7 Qdw Qb5 Qgt Qev Qdq QaNj QrW QaZF Qd6 Qou QaZI Qak Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu Qc5 QbL QLF QaNy QaO1 QaD Qa0 QaZ7 QaS2 QaB Qq4 Q4K QMB QaZ8 QaZB QaYa QaYd QaNR QaYN QaYE Qab QaZE Qdn Qcw QHj Q1w QLu QeK QaYA QiB Qi2 QaYD QkZ Qcr Qf3 Q2G Qbs Qcl QaA QcCp QMo.

Import QbKf Qs5 Qca QeL Qc8 Qao QcY Qdx QbBl QbBm Qau Qaj Qbd Qaz QbV QT Qah QaT Qa9 QaC Qbk QQ Qaf QJ QfC QaS QbH QaZG QbE Qaa QN QG QAx Qby QcU Qdb Qam Qay Qae QbKh QdC QcJ QbLD QbKr QbG QYg Qjz QLv QiC Qb8N QdA QaI QaO QEh QgZ QeE QbMJ.

Import QuT QcCA.

Import QcCD QSM QVj QcN Qb1 QaW QaQ Qd2 Qbt QaH Qas QbA Qbp Qad QZ QcF QY QU Qac QcCI QAW QiU QcC7 QcCJ Q0n QcCq QsI.

Import QcCu QcDw QcD3 Q1L QcCt QcDx QcDy QZr.
Open Scope N_scope.


 
Theorem Yhoz input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
YhlX(strlit "set_delegation")start(lower+1).
Proof.
intros D start U P p s child msg bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Rp Prep Ts Act Fr K Lp Sc Recip en V E site args Here.
intros s1 body ls rt r t1 At P1 Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(AtP:reached QG.entry_call start preparation p)by exact(Yn _ _ _ _ _ _ Rp(Yec0 p)).
pose proof(path_mapped _ _ _ _ M AtP)as Mp.
pose proof(Yn _ _ _ _ _ _ AtP V)as Ren.
pose proof(path_mapped _ _ _ _ M Ren)as Men.
pose proof(path_mapped _ _ _ _ Men At)as Ms1.
assert(Fn:FLOOKUP Yi(strlit "set_delegation")=Some([],(Ycs,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Args&Look&Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms1)Fn Look)as Shape;subst body.
assert(Rcall:reached YaY en Ycs(set_locals ls(dec_clock s1))).
{ eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];eauto using called_run,bound_run. }
set(call:=set_locals ls(dec_clock s1))in*.
assert(Same:Yy call=Yy p)by exact(eq_trans(Yg1M en call(proj1 Men)Rcall)E).
pose proof(path_mapped _ _ _ _ Men Rcall)as Mc.
assert(DomC:memaddrs call=memaddrs p)by(rewrite(proj2 Mc),(proj2 Mp);reflexivity).
assert(BeC:be call=be p)by(rewrite(YGc _ _ _ _(Yn _ _ _ _ _ _ Ren Rcall)),(YGc _ _ _ _ AtP);reflexivity).
destruct Sc as(bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&stop&fence&first&owns&S&Ix&B88&Pk&Cover&Opk&BsA&ArrF&Jp&StP&RdP&JbP).
assert(Own:owns fence(w2n first-w2n fence))by exact(Cover fence(w2n first-w2n fence)(or_intror(conj eq_refl eq_refl))).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
pose proof(Yx6 p call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns Mp(f_equal fst Same)(f_equal snd Same)DomC BeC Own(conj S Ix))as ScanC.
assert(ActC:FLOOKUP(globals call)(strlit "ev")=Some(ValWord child))by(rewrite(f_equal snd Same:globals call=globals p);exact Act).
assert(Rd:eval call Y6C=Some(ValWord msg)).
{ apply(YeI call child 112 msg ActC(Ycf call child 112 Mc Fr ltac:(lia)eq_refl)).
unfold Yj;rewrite(f_equal fst Same:memory call=memory p);exact K. }
pose proof(evaluate_clock _ _ _ _ Prep)as Tps.
assert(RecC:YrF call msg bs).
{ destruct(Recip bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)fence first owns S)as(ptr&L&Hh&A&B).
exists ptr;unfold Yj in*;rewrite(f_equal fst Same:memory call=memory p);auto. }
assert(Kind:exists raised ret,r=Ydt raised ret).
{ destruct r as[[| | | |v|tag v|event]|];try contradiction;[exists false,v;reflexivity|cbn[Yaf]in Flow;subst tag;exists true,v;reflexivity]. }
destruct Kind as(raised&ret& ->).
destruct(Yfky call t1 raised ret bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns
Mc ScanC Own Rd RecC Run)as(written&second&stop2&head&last&te&ben&auths&count&r2&CutBody).
pose proof CutBody as(H&Base&Order&St&New&Sg&Fg&Site&Ev&Good&Clock&End&_&_&_&_&Wh&Sh&_).
assert(Pcall:Yuh call bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child).
{ apply(Yfqf s1 call _ _ _ _ _ _ _ _ _ _ _ _ _ Fr eq_refl eq_refl eq_refl(fun a _ _=>eq_refl)P1). }
pose proof St as(hh&aa&Hh&Alh&Limh&_).
pose proof(Yhim call head bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child written hh Pcall Fg H Hh Alh Limh Fr)as Phead.
assert(T1:clock s<=clock t1)by exact(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ V Rcall)Prep Run).
assert(Rhead:reached QG.entry_call start Ygg head)by exact(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Ren Rcall)Site).
destruct(YfqS call head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first written stop2 owns
Mc(proj1 ScanC)(proj2 ScanC)B88 H Fg(proj1 New)(proj1(proj2 New))(proj2(proj1(proj2(proj2 New)))))as(Directory&_&Lookup&IndexCover).
pose proof(YfqX written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns head stop2 Base
(Y8W head written second stop2 Base Order St New)(proj1 New)Directory Lookup IndexCover)as InitialLayout.
set(watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w).
assert(Outside:forall a,watch a ->w2n a+8<=w2n written \/w2n Yz<=w2n a).
{ pose proof(proj1 Pcall)as(hpR&_&_&_&HR&_&_&_&_&_&MsgR&TopR&_).
assert(Ew:hpR=written)by(pose proof H as Hc;unfold Yo in HR,Hc;rewrite HR in Hc;injection Hc as ->;reflexivity);subst hpR.
pose proof(proj1 Fr)as Lw;change(w2n Yz<=w2n child)in Lw;pose proof(proj1(proj2 Fr))as Up;change(w2n child+280<=2965299200)in Up.
intros a[->|[->|[->|[->| ->]]]].
1-3:right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
all:left;rewrite Yq by(pose proof(w2n_lt written);lia);lia. }
destruct(YfwM input ctxt s0 k call D(Yn _ _ _ _ _ _ Ren Rcall))as(st&bsF&wsF&Vst&FromSt&Room&Sp&Keys).
assert(Pre:owns(n2w 88)(w2n bs+80-88))by exact(Cover _ _(Yka bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)).
assert(BsW:w2n bs<=w2n written).
{ pose proof(proj1(proj1 ScanC))as(hw&_&_&_&Hw&_&_&W1&W2&W3&W4&W5&_).
pose proof(YlE _ hw written Hw H)as Ew;subst hw;lia. }
assert(Jcall:FLOOKUP(globals call)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal snd Same:globals call=globals p);exact Jp).
assert(Scall:storage_before call tx fence).
{ apply(YC3 p call tx fence StP DomC);[rewrite(f_equal snd Same:globals call=globals p);reflexivity|intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst Same))]. }
pose proof JbP as LogArr.
pose proof(proj1(proj1 ScanC))as(hc9&os9&fs9&wr9&Hc9&Alc9&Limc9&BsTx9&TxF9&FM9&MF9&FH9&Gbs9&Gts9&_&_&_&_&_&Bounds9).
destruct(YCd input ctxt s0 k st Ycs call bs tx D Vst FromSt Gbs9 Gts9 BsTx9)as(log0&KL9&LT9&Jst9).
assert(KeepJ:forall key p0 u0,Y46 key ->reached Yem st p0 u0 ->FLOOKUP(globals u0)key=FLOOKUP(globals st)key).
{ intros key0 p0 u0[Stable All]R0;exact(proj2(Yak _ _ All _ _ _ _(YP _ _(proj1 M)_ _ Vst)Stable R0)). }
destruct journal_globals_fixed as(JournalK&CapacityK).
pose proof(KeepJ _ _ _ JournalK FromSt)as Kc9;rewrite Jcall,Jst9 in Kc9;injection Kc9 as E09;subst log0.
assert(BsH9:w2n bs<=w2n Yz)by lia.
pose proof(YlF bs BsH9)as KLo.
destruct(YAH start st M(Yae _ _ _ D)Vst)as(buf09&actual9&stop09& (Gj9&_&Cap9&_) &_).
assert(JNames:forall hs,lreach Ygg head Yiv hs ->forall p0 u,reached Yiv hs p0 u ->Ybt u log).
{ intros hs LexH p0 u R0.
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ FromSt Site)(Yac _ _ _ _ LexH))R0)as Full.
unfold Ybt;rewrite(KeepJ _ _ _ JournalK Full),(KeepJ _ _ _ CapacityK Full);repeat split;auto. }
pose proof(YlE _ hc9 written Hc9 H)as Ehc9;subst hc9.
assert(OwnKb:owns(YE bs)64).
{ apply Cover;unfold YS,Yah,Ydi,Ybq,journal_output_regions,YKd,Ycvk;left;left;right;right;right;left;left;left;split;reflexivity. }
assert(OwnLog:owns log YJ).
{ apply Cover;unfold YS,Yah,Ydi,Ybq,journal_output_regions,YKd,Ycvk;left;left;right;right;right;left;right;split;reflexivity. }
destruct(Bounds9 _ _ OwnKb)as(_&_&KW).
destruct(Bounds9 _ _ OwnLog)as(_&_&JWl).
assert(KHi:w2n(YE bs)+64<=w2n tx)by lia.
assert(KeyArr:w2n(YE bs)+64<=w2n arr+128)by lia.
assert(JLo:w2n bs+80<=w2n log)by lia.
pose proof LT9 as JHi;pose proof LogArr as JArr.
assert(Lay:opened_child_layout p child).
{ destruct(Yg5J start p(proj1 M)AtP)as(o0&ls0&rt0&child0&t0&m0&Ro&Enter0&Run0&Ep&_).
pose proof(evaluate_clock _ _ _ _ Prep)as Cp;change(clock s<=clock p)in Cp.
rewrite Ep in Cp;change(clock s<=clock t0)in Cp.
destruct(Y1p input ctxt s0 k o0 ls0 rt0 t0 child0 lower D U P Ro Enter0 Run0 ltac:(lia))as(_&Lay0).
pose proof Lay0 as(_&Ev0&_).
pose proof Act as Act0;unfold YF in Act0;rewrite Ep in Act0;change(FLOOKUP(globals t0)(strlit "ev")=Some(ValWord child))in Act0.
rewrite Ev0 in Act0;injection Act0 as E0;subst child0;rewrite Ep;exact Lay0. }
destruct(Ycww input ctxt s0 k st D Vst)as(bs0&nib&Gb&Gn&RoomN).
pose proof(path_mapped _ _ _ _ M Vst)as Mst.
assert(Bs0:bs0=bsF).
{ pose proof(proj1(Keys Yem st ltac:(constructor)))as Kb;rewrite Gb in Kb;injection Kb as E0;exact E0. }
subst bs0.
assert(Stable:keeps_key YaH YsP Yem=true)by(vm_compute;reflexivity).
assert(NibK:forall p0 u,reached Yem st p0 u ->FLOOKUP(globals u)YaH=Some(ValWord nib)).
{ intros p0 u R0;rewrite(proj2(Yak _ _(proj1 nibble_key_checked)_ _ _ _(proj1 Mst)Stable R0));exact Gn. }
assert(BsH:w2n bsF<=w2n Yz).
{ pose proof(proj1(Keys _ _(Yn _ _ _ _ _ _ FromSt Site)))as Kh.
pose proof(proj1(proj1 Sg))as(hq&os0&fs0&ws0&Hq&Alq&Limq&BsTx&TxF&FM&MF&FH&Gbs&_).
rewrite Gbs in Kh;injection Kh as Eb;rewrite<-Eb;lia. }
pose proof(path_mapped _ _ _ _ M Rhead)as Mh.
set(J:=fun u:state 64 HostMemory.HostMemory=>(YkT written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u(fun _ _=>False) /\
(registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\Yby u msg) /\
Yig u written second/\forall a,watch a ->memory u a=memory head a) /\
Yuh u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\YcU u tx).
assert(SameJ:forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->J x ->J y).
{ intros x y Mx Eq Dm Bm Jx.
assert(Eo:(fun(b:word 64)(len:N)=>owns b len \/False)=owns).
{ apply functional_extensionality_dep;intro b;apply functional_extensionality_dep;intro len;apply propositional_extensionality;tauto. }
assert(Rx:Y7 x bs tx msg fence first(fun b len=>owns b len \/(fun(_:word 64)(_:N)=>False)b len)).
{ cbv beta;rewrite Eo;exact(proj1(proj1(proj1(proj2(proj1 Jx))))). }
exact(proj1(@Y9F _(fun _ _=>False)head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns(fun _ _=>False)
bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre ltac:(lia)Eq Dm Bm(conj Jx Rx))). }
assert(ActAll:forall q u,reached Ygg head q u ->YF u child).
{ intros q u Rq;pose proof(proj2(Yak _ _(proj1 active_writer_table)_ call _ _(proj1 Mc)delegation_keeps_active(Yn _ _ _ _ _ _ Site Rq)))as G0.
unfold YF;rewrite G0;exact ActC. }
assert(Shead:storage_before head tx fence).
{ apply(YC3 call head tx fence Scall(proj1(proj2 Fg))).
- pose proof(proj1(proj1 Sg))as(hH&_&_&_&_&_&_&_&_&_&_&_&_&GtsH&_);rewrite GtsH,Gts9;reflexivity.
- intros cS LoS HiS;apply(proj2(proj2(proj2(proj2 Fg))));left;lia. }
assert(Rcall2:YcU call tx)by exact(YhlP p call tx RdP(f_equal fst Same)(f_equal snd Same)DomC BeC).
assert(Rhead2:YcU head tx).
{ pose proof Fg as(_&DomH&BeH& (hp0&top0&Hp0&Ht0&Le0) &KeepH).
pose proof(YlE _ hp0 written Hp0 H)as E0;subst hp0.
apply(YE8 call head tx written top0 Rcall2 H Ht0 Le0 DomH BeH ltac:(lia)).
intros a Ha;apply KeepH;left;exact Ha. }
assert(Jhead:J head).
{ exact(conj(conj InitialLayout(conj Sg(conj(Y8W head written second stop2 Base Order St New)(fun _ _=>eq_refl))))(conj Phead(conj Shead Rhead2))). }
pose proof St as(hh0&aa0&Hh0&Alh0&Limh0&_).
assert(SubA:forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len).
{ intros b len[A|(-> & ->)];[exact(Cover b len A)|exact Opk]. }
assert(Jlast:J last).
{ refine(YhjL head last r2 J(lower+1)Mh Ev Good ltac:(lia)SameJ _ Jhead).
intros s2 o2 t2 Lex2 Run2 Flow2 Cut2 Js2.
exact(YhlO input ctxt s0 k head en p call child written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF wsF nib log hh0(lower+1)
D Rhead Vst(Yn _ _ _ _ _ _ FromSt Site)Ren E Lay(Yn _ _ _ _ _ _ Rcall Site)(proj1 Mc)Site U P Room RoomN Sp BsH
(fun p0 u0 R0=>conj(proj1(Keys p0 u0 R0))(conj(proj2(Keys p0 u0 R0))(NibK p0 u0 R0)))ActAll SubA Fr BsO TxO Own Pre BsA ArrF BsW ltac:(lia)
OwnKb KLo KHi KeyArr KW OwnLog JLo JHi JArr JWl JNames Wh Sh ltac:(intros Ews;rewrite Ews in Order;lia)ltac:(lia)Hh0 ltac:(lia)Outside
s2 o2 t2 Lex2 Run2 Flow2 Cut2 Js2). }
destruct Jlast as(_&Plast&_).
exact(Yfqf last t1 _ _ _ _ _ _ _ _ _ _ _ _ _ Fr(f_equal(@globals _ _)End)(f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End)
(fun a _ _=>f_equal(fun m=>m a)(f_equal(@memory _ _)End))Plast).
Qed.
End QcFy.

Module QcFz.
Import QsI.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QPQ QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.
Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 QRY Qch Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV.
Import extra.
Import Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QbV Qb2a QEH Q9d Quw Qb2d Qgx Qbk QaT Qkd QWP QcDz QcEJ Q8o QSM Qah QeE Qa9 QNy Qb2L QcEL QcEM QcEN Qxr QJQ QCM QCA Qfe Qb5 Qlz QQS Qjd Qb26 Qb27 Qb1x Qb2E Qb2e Qb2U QQK QcEO Qb2s QPn QE5 QHa QeG QaC QcEP QoG QcEQ QcER Qmb QcET QMD QaR QEU QEY Qsd Qsr Qd7 Qdf Qe9 QnR Qgg Qf7 QcB Qan QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz QZ QaH Qcw QaO.

Import QcEB QbWn Qd0 QhQ QnS Qca QbX7 QRY QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax QmP Qac QIM QUV QH8 Qn1 QiK QRF Qb1 Qar Qez QaN QeJ Qa7 QjP Qbo Qaw Q22 Qc5 Qbv QaB QaV QbO.
Import Parameters.
Import QLG Qc1 Qam QaV QbL QaB Qn1 QcEL QJQ.

Import Qb2P QcEb QcEc Qb2R QcEm Qb2U QcE8 QcEV QcEU QQS Q27 Qtc QgK Qb1 Qar Qez Qan Qad Qdu QG QJ Qa7 Qbv QeJ Qaa Qav QaM Qai QbR QU QN QT QQ Qaj Qaf Qab QeG QPQ QEH Qjd Qb2s Qae QsI QgE QcW QaA Qmb QY QMD QHa QE5 QcEn QcEo QcEp QcEq QiE QiK Qcc Qcr.
Import words.
Import asm.
Import QT QN QJ QF7 Qb0 QaE Qat Qag Qgx Qax Qab QQ Qav Qcz Qai QcG QbV QZ Qbk Qam Qaa QG.
Import alignment.
Import Qb5z Qpp QZm QaV QZQ Qa4 QaM Qah QLK QYb QaY QbE QmP Qbr QaT QNH Qb1J Qb1I Qch QeJ Qao QJQ Qn1 Qc1 Qa7 QaN Qdi Qam.

Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo QaZ Qav QkH QPk Qwl QaY Qbx Qpp QZm QYb QIM Qaa Qa4 QbE QaV Qac QaM QMx Qxr QiK QUV QcEr QcEs Q9A Qb2d QbX7 QcEF QcEt QcE8 QcFN QcDz QaT Qax Qkd Qbk QcFP QcFQ QcF5 QcFa QcFc QcFZ QcFb QcFS QbX5 Qox QoO Qjd Qaw1 QgE QXf QPn QQK Qcj Q46 QcFK QcFJ Qlz QRF Q8o QSM Qgx Qah QeE Qa9 QjY QcF3.

Import QcFL Qam Qn1 Qcc Qc1 QaB Qay Qdb Qai QcFM QcEV QcEU.


Import Qb2s QcFR QpR QcF6 QcFI QPB QLK QmP Qb0 QbX0 QcFO QIb QcFf QcFh QcFg QWP Qcf Qb36 QcFi QHa QcFo QcFq QcEQ QoG QSE QRk QcER QcFv QcFe QSz QcFd QcFw QcFx.
Open Scope N_scope.
Local Opaque guestAst Yi.

 
Theorem guarded_invocation_site_closed input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=YkF bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YaV b ->lower<=clock b ->Ya b(strlit "pl")pl ->
mapped first ->YbP first bo arr pl rows n bs ws ->Y72 start first bs pl rows n bo arr ->
Yn4 start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->
w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n(YE bs)+64<=w2n arr+128 ->
(forall init,reached QG.entry_call start(Seq Yek Yfp)init ->Yf3 first bo arr pl rows n bs ws init) ->
(forall u v rv,reached QG.entry_call start Yal u ->evaluate(Yal,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->Yf3 first bo arr pl rows n bs ws u ->Yf3 first bo arr pl rows n bs ws v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Ydv iter ->YyJ iter/\iteration_descriptor_ceiling iter) ->
(forall pre mid e a mv,reached QG.entry_call start Yal pre ->inv pre ->evaluate(Qc1.fresh_tx_call,pre)=(None,mid) ->
caller_path YeB Yd9 e(Yde false)mid ->lower<=clock e ->
caller_path Ylc Yjz a Yd9 e ->caller_path Ylc Yjz a(Yde false)mid ->
lower<=clock a ->Yo a mv ->w2n mv<=w2n Yz ->warming_anchor_inputs a/\YSZ e) ->
forall sc,reached QG.entry_call start YcS sc ->lower<=clock sc ->
YMW start sc bo arr pl rows n bs ws bo/\
(forall log,FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log) ->w2n log+YJ<=w2n arr+128) /\
(forall msg,Ya sc(strlit "m")msg ->YbT sc msg 152/\YbT sc msg 160).
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Sponge BsBo Code Init Body Spans Warm.
apply(guarded_invocation_site input ctxt s0 k b first lower bs pl rows n bo arr ws D U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Init Body Warm).
intros pre mid e Rpre _ Fresh Path Time.
exact(Yhou input ctxt s0 k first lower bs pl rows n bo arr ws D U P Init
(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia)Gu)Spans Mf Seed Low Sponge BsBo BoArr Code pre mid e Rpre Fresh Path Time).
Qed.
End QcFz.

Module Qug.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q6V Qcc Qcr QeQ QG Qdw Qb5 Qa7 Qdq Qahk QqF QpM QF0 Qca QrW Qa9 Qah QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qau Qai Qan Qaz QaC QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qlr Qanu Qb1L QCA QaM QZ Qv9 Qd0.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qb1K Qb1d QFz QIU QmY Qd6 Qfx Qfe Qb1f Qb1k Qb1j Qf0 Qfr Qcc QWP.
Definition Yhp0 {F}(first:state 64 F)bs pl rows n bo arr ws:=
exists rcs count logs logdata stable data,
Yn9 first bo(w2n data+128)[(80,count);(72,stable);(56,arr);(40,logs);(32,rcs);(64,n2w 0)] /\
YTc first(w2n data+128) /\w2n bo+88<=w2n rcs/\
w2n rcs+w2n count*16+16<=w2n logs/\w2n logs+24<=w2n logdata/\w2n logdata+128<=w2n arr/\
w2n arr+128<=w2n stable/\w2n stable+24<=w2n data/\
Yfa first logs logdata 0 16/\Yfa first stable data 0 16/\
YekI first logs bs pl rows n bo arr(fun c=>c=ws).
Theorem Yhp1 input ctxt s0 k sys lower b first bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body sys ->lower<=clock sys ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->reached QG.entry_call start YaV b ->
Yl first=Yl b ->YbP first bo arr pl rows n bs ws ->
Yhp0 first bs pl rows n bo arr ws.
Proof.
intros D start Sys Cut U P At Frame C.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yek8 input ctxt s0 k sys lower D Sys Cut U P)
as(b' &out&rcs&req&count&logs&logdata&stable&data&At' &_&Space&Size&
Head&End&Stable&Data&Fields&Installed&Lw&Sw).
assert(b'=b)by(exact(YfG start b' b(proj1 M)At' At));subst b'.
assert(F:Yn9 first out(w2n data+128)[(80,count);(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)]).
{ change(Yn9(Yl first)out(w2n data+128)[(80,count);(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)]);rewrite Frame;exact Fields. }
assert(I:YTc first(w2n data+128)).
{ change(YTc(Yl first)(w2n data+128));rewrite Frame;exact Installed. }
assert(L:Yfa first logs logdata 0 16).
{ change(Yfa(Yl first)logs logdata 0 16);rewrite Frame;exact Lw. }
assert(S:Yfa first stable data 0 16).
{ change(Yfa(Yl first)stable data 0 16);rewrite Frame;exact Sw. }
pose proof C as(_& (idx&h&key&log&hdr&tab&_&_&_&_&_&_&_&_& (Bo&_&_&F0) &_) &_).
rewrite(proj1 F)in Bo;injection Bo as<-.
destruct(F0 56 arr(or_introl eq_refl))as(_&_&Arr).
destruct(proj2(proj2(proj2 F))56 req ltac:(cbn;tauto))as(_&_&Req).
rewrite Req in Arr;injection Arr as<-.
destruct(YekL input ctxt s0 k sys lower b first bs pl rows n out req ws D Sys Cut U P At Frame C)
as(pub&rr&cnt&_&_&_&Bs&_&_&Miss).
destruct(proj1(proj2(proj2 F)))as(hp&H&Fit&Hi).
exists rcs,count,logs,logdata,stable,data.
refine(conj F(conj I(conj Space(conj Size(conj Head(conj End(conj Stable(conj Data(conj L(conj S _)))))))))).
apply(YekK first hp bs pl rows n out req(fun c=>c=ws)logs logdata 0 16 H Hi ltac:(vm_compute;reflexivity)ltac:(lia)L);
try lia;try exact L.
- intros c ->;exact C.
- intros dst Lo _;apply Miss;lia.
Qed.
End Qug.

Module QTT.
Import Base.
Import panSem.
Import QY QMD Qac QKw.
Lemma Yhp2 {F}(s t:state 64 F)bs tx msg fence first:
Yl t=Yl s ->YNy s bs tx msg fence first ->YNy t bs tx msg fence first.
Proof.
intros Frame(sender&regions&Cell&Query&Tables);exists sender,regions;split.
- exact(eq_trans(f_equal(fun z=>Yj z msg 16)Frame)Cell).
- exact(conj Query(YuN s t bs tx msg fence first regions Frame Tables)).
Qed.
End QTT.

Module QTo.
Import Base Classical.
Import words.
Import panSem.
Import Qbp Qmb QY QZ.
Open Scope N_scope.
Definition YQg(msg te a:word 64):=
a=(msg+n2w 8)%w \/a=(te+n2w 152)%w \/a=(msg+n2w 104)%w.

Lemma Yhp3 {F}(s t:state 64 F)msg te:
YgX s msg te ->
(forall a,YQg msg te a ->memory t a=memory s a) ->
YgX t msg te.
Proof.
intros(Cap&Gap&Link&Zero)Keep;split;[exact Cap|split;[exact Gap|split]];
unfold Yj in*;rewrite Keep;auto;unfold YQg;auto.
Qed.

Lemma Yhp4 {F}(site route:state 64 F)ls msg te packet stop:
(Yj site msg 24=Word(n2w 0) ->YgX site msg te) ->
table_heap_frame(set_locals ls(dec_clock site))route packet stop ->w2n msg+176<=w2n packet ->
Yj route msg 24=Word(n2w 0) ->YgX route msg te.
Proof.
intros Source Frame Room Zero.
assert(Older:forall a,w2n a+8<=w2n packet ->memory route a=memory site a)
by(exact(table_older_words _ _ _ _ Frame)).
assert(Bound:w2n msg+176<dimword 64)by(pose proof(w2n_lt packet);lia).
unfold Yj in Zero;rewrite Older in Zero by(rewrite Yq by lia;lia).
pose proof(Source Zero)as E;pose proof E as(_&Gap&_).
apply(Yhp3 site route msg te E);intros a[->|[->| ->]];apply Older;rewrite Yq by lia;lia.
Qed.

Lemma Yhp5 {F}(s:state 64 F)msg te a:
YgX s msg te ->YQg msg te a ->
w2n te<=w2n a/\w2n a+8<=w2n msg+176.
Proof.
intros(Cap&Gap&_) [->|[->| ->]];change(w2n msg+176<=2952790016)in Cap;
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Definition Yhp6 {F}(s:state 64 F)msg te:=
YgX s msg te/\Yj s msg 104=Word(n2w 0).

Lemma Yhp7 {F}(s t:state 64 F)msg te:
Yhp6 s msg te ->
(forall a,YQg msg te a ->memory t a=memory s a) ->Yhp6 t msg te.
Proof.
intros(E&Code)Keep;split;[exact(Yhp3 s t msg te E Keep)|].
unfold Yj;rewrite(Keep _(or_intror(or_intror eq_refl)));exact Code.
Qed.
End QTo.

Module QNS.
Import Base Classical.
Import words alignment.
Import panSem.
Import Qjd QE5 QcW Qcj Qas QbA Qad QY QZ QdA Qaq Qbp QaR QiD QbG QU Qae.
Open Scope N_scope.

Definition Yhp8 {F}(s:state 64 F)bs tx msg fence first owns:=
exists key(extra:word 64->N->Prop),Yj s msg 32=Word key/\
Y7 s bs tx msg fence first(fun b len=>owns b len \/extra b len) /\
Yb5 20(fun b len=>owns b len \/extra b len)key.

Theorem Yhp9 {F}(s t:state 64 F)bs tx msg fence first packet stop owns:
88<=w2n msg ->Y85 s bs tx fence ->YelH s msg msg ->
YaU s bs tx msg fence first owns ->table_heap_frame s t packet stop ->
w2n packet+24<=w2n stop ->Yhp8 t bs tx msg fence first(Yah owns packet stop).
Proof.
intros Low(cold&added&Cb&Ct&Cready) (_&key&lo&hi&hp&warm&Cell&H&_&_&Lo&Size&End&Query&Cw&Separated)
Tables Frame Growth.
destruct Tables as(h&os&fs&ws&P&Al&Max&Bl&Tx&Fence&After&Bound&Bs&Ts&B&T&W&Group&ND&Bounds).
pose proof(eq_trans(eq_sym H)P)as E;injection E as<-.
assert(Cold:os=cold).
{ apply(YuE s hp fence bs _ _ _ B Cb).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- intros r I;exact(Cready r(in_or_app _ _ _(or_introl I))). }
assert(Added:fs=added).
{ apply(YuE s hp fence tx _ _ _ T Ct).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- intros r I;exact(Cready r(in_or_app _ _ _(or_intror I))). }
assert(Warm:ws=warm).
{ apply(YuE s hp hp msg _ _ _ W Cw).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I)))).
- intros r I;exact(proj1(Separated r I)). }
subst cold added warm.
set(extra:=fun(b:word 64)(len:N)=>b=lo/\len=w2n hi-w2n lo).
set(wide:=fun b len=>owns b len \/extra b len).
assert(Full:YaU s bs tx msg fence first wide).
{ exists hp,os,fs,ws;do 13(split;[assumption|]);split;[|split;[exact ND|]].
- split;[|exact(proj2 Group)];intros r I;destruct(proj1 Group r I)as(R&A);split;[exact R|].
intros b len d size[O|(-> & ->)]Seg;[exact(A b len d size O Seg)|].
apply in_app_or in I as[C|G];[pose proof(Yda s fence r d size(Cready r C)Seg);unfold YU;lia|exact(proj2(Separated r G)d size Seg)].
- intros b len[O|(-> & ->)];[exact(Bounds b len O)|];lia. }
destruct Frame as[H0 H1 Al1 Span BG TG Dom Byte Keep].
pose proof(eq_trans(eq_sym P)H0)as E;injection E as<-.
pose proof(Yczv s t bs tx msg fence first hp stop wide Full H0 H1 Al1 ltac:(lia)BG TG Dom Byte Keep)as G.
set(final:=fun b len=>Yah owns hp stop b len \/extra b len).
exists key,extra;split.
- unfold Yj in*;rewrite Keep;[exact Cell|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- split.
+apply(Yd0 t bs tx msg fence first(Yah wide hp stop)final);[unfold final,Yah,wide;tauto|now apply YBM].
+destruct Query as(Fit&Words);split;[exact Fit|intros a Q;destruct(Words a Q)as(b&len&R&C);exists b,len;exact(conj(or_intror R)C)].
Qed.


Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QD9 Qb3j Qky QJ Qaf QT QN QbJ Qu1 Qab.
Definition Y2D {F}(s:state 64 F)bs tx msg fence first owns:=
YerF s bs tx msg fence first owns/\
forall key,Ya s(strlit "addr")key ->Yj s msg 32=Word key.

Lemma YhpA {F}(s:state 64 F)bs tx msg fence first owns ls rt:
code s=Yi ->Ya s(strlit "msg")msg ->Yhp8 s bs tx msg fence first owns ->
QJ.entry_call s(strlit "account_deployable")YD5(Yh guestFn_account_deployable)ls rt ->
Y2D(set_locals ls(dec_clock s))bs tx msg fence first owns.
Proof.
intros C Msg(key&extra&Cell&Rows&Query)(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
rewrite C in Look.
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(w& -> &Local&_).
change(extra.OPT_MMAP(eval s)[panLang.Load One(increment(strlit "msg")(n2w 32))]=Some[ValWord w])in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(increment(strlit "msg")(n2w 32))))as[v|]eqn:Read;
[injection Args as ->|discriminate Args].
destruct(YIq s(strlit "msg")32 w Read)as(ptr&Named&Value).
unfold Ya in Msg,Named;rewrite Msg in Named;injection Named as<-;rewrite Cell in Value;injection Value as<-.
split.
2:{ intros actual K;change(FLOOKUP ls(strlit "addr")=Some(ValWord actual))in K;rewrite Local in K;injection K as<-;exact Cell. }
exists key,extra;split;[exact Local|split;[|exact Query]].
pose proof Rows as(h&os&fs&ws&Hp&Al&Max&_).
exact(YFz s(set_locals ls(dec_clock s))bs tx msg fence first h h _
Rows Hp Hp Al(conj(N.le_refl _)Max)eq_refl eq_refl eq_refl eq_refl(fun a _=>eq_refl)).
Qed.


Theorem YhpB {F}(site route:state 64 F)ls ptr bs tx msg fence first packet stop owns:
code route=Yi ->owns bs 80 ->Y85 site bs tx fence ->
YaU site bs tx msg fence first owns ->
Yj site msg 24=Word ptr ->(ptr=n2w 0 ->YelH site msg msg) ->
table_heap_frame(set_locals ls(dec_clock site))route packet stop ->w2n msg+176<=w2n packet ->
w2n packet+24<=w2n stop ->Ya route(strlit "msg")msg ->Yj route msg 24=Word(n2w 0) ->
forall loc rt,QJ.entry_call route(strlit "account_deployable")YD5(Yh guestFn_account_deployable)loc rt ->
Y2D(set_locals loc(dec_clock route))bs tx msg fence first(Yah owns packet stop).
Proof.
intros C Bs Cold Tables Target Key Frame Room Span Named Zero loc rt Enter.
assert(SiteFrame:table_heap_frame site route packet stop)by(destruct Frame;constructor;assumption).
unfold Yj in Zero;rewrite(table_older_words _ _ _ _ SiteFrame)in Zero by(rewrite Yq by(pose proof(w2n_lt packet);lia);lia).
unfold Yj in Target;rewrite Target in Zero;injection Zero as Eq.
pose proof Tables as(h&os&fs&ws&_&_&_&Bl&Tx&Mt&_&_&_&_&_&_&_&_&_&Fits).
pose proof(Fits bs 80 Bs).
exact(YhpA route bs tx msg fence first _ loc rt C Named
(Yhp9 site route bs tx msg fence first packet stop owns ltac:(lia)Cold(Key Eq)Tables SiteFrame Span)Enter).
Qed.

Import QsI QCR.



Import Qac Qag.
Lemma YhpC {F}(s t:state 64 F)bs tx msg fence first owns:
Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->
Yhp8 s bs tx msg fence first owns ->Yhp8 t bs tx msg fence first owns.
Proof.
intros Data Dom Byte(key&extra&Field&Gr&Query).
pose proof(f_equal fst Data:memory t=memory s)as Mem;pose proof(f_equal snd Data:globals t=globals s)as Gl.
pose proof Gr as(h&os&fs&ws&H&A&Max&_).
exists key,extra;split;[unfold Yj;rewrite Mem;exact Field|split;[|exact Query]].
refine(YFz s t bs tx msg fence first h h _ Gr H _ A(conj(N.le_refl _)Max)_ _ Dom Byte _).
- unfold Yo;now rewrite Gl.
- now rewrite Gl.
- now rewrite Gl.
- intros;now rewrite Mem.
Qed.
Definition YhpD {F}(s:state 64 F)bs tx msg fence first owns:=
Yu6 s tx fence/\Yhp8 s bs tx msg fence first owns.
Lemma YhpE {F}(s t:state 64 F)bs tx msg fence first owns:
Yl t=Yl s ->YhpD s bs tx msg fence first owns ->YhpD t bs tx msg fence first owns.
Proof.
intros E(S&K);split;[change(Yu6(Yl t)tx fence);now rewrite E|].
exact(YhpC s t bs tx msg fence first owns(f_equal(@Yy F)E)
(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)K).
Qed.

Import QTo Qmb.
Lemma YhpF {F}(site route:state 64 F)ls ptr msg te packet stop:
Yj site msg 24=Word ptr ->(ptr=n2w 0 ->YelH site msg msg) ->
(Yj site msg 24=Word(n2w 0) ->YgX site msg te) ->
table_heap_frame(set_locals ls(dec_clock site))route packet stop ->w2n msg+176<=w2n packet ->
Yj route msg 24=Word(n2w 0) ->Yhp6 route msg te.
Proof.
intros Target Range Empty Frame Room Zero;split;[exact(Yhp4 site route ls msg te packet stop Empty Frame Room Zero)|].
assert(Older:forall i,i<=168 ->Yj route msg i=Yj site msg i).
{ intros i Bound;unfold Yj;apply(table_older_words _ _ _ _ Frame);rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
rewrite Older in Zero by lia;rewrite Target in Zero;injection Zero as E.
rewrite Older by lia;exact(proj1(Range E)).
Qed.
End QNS.

Module QQg.
Import Base Classical.
Import words alignment.
Import panSem.
Import Qjd QY QZ Qbp.
Open Scope N_scope.

Definition Yy2 {F}(s:state 64 F)msg:=
forall key,Yj s msg 32=Word key ->aligned 3 key=true/\w2n msg+176<=w2n key.

Lemma YIn {F}(s t:state 64 F)msg:
Yj t msg 32=Yj s msg 32 ->
Yy2 s msg ->Yy2 t msg.
Proof. intros Eq Before key At;apply Before;now rewrite<-Eq. Qed.

Lemma YhpG {F}(site route:state 64 F)ls ptr msg packet stop:
Yj site msg 24=Word ptr ->(ptr=n2w 0 ->YelH site msg msg) ->
table_heap_frame(set_locals ls(dec_clock site))route packet stop ->w2n msg+176<=w2n packet ->
Yj route msg 24=Word(n2w 0) ->Yy2 route msg.
Proof.
intros Target Range Frame Room Zero.
assert(Older:forall i,i<=168 ->Yj route msg i=Yj site msg i).
{ intros i Bound;unfold Yj;apply(table_older_words _ _ _ _ Frame);rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
rewrite Older in Zero by lia;rewrite Target in Zero;injection Zero as E.
destruct(Range E)as(_&k&lo&hi&hp&warm&Cell&H&Al&Floor&_).
apply(YIn site route msg(Older 32 ltac:(lia))).
intros key At;rewrite Cell in At;injection At as<-;auto.
Qed.
End QQg.

Module QcG0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbQN QcI QJ Qbw Qac Qbq QaU Qaf QaF QQ QG Qaa QT QN QU Qab.
Open Scope N_scope.
Definition YhpH:exp 64:=Var Local(strlit "child").
Definition YhpI:=match Yjk with Seq(If g _ _)_=>g|_=>Const(n2w 0)end.
Definition set_ev(e:exp 64):=Assign Global(strlit "ev")e.
Definition YhpJ:=Yts(strlit "state_restore")[Var Local(strlit "snapshot")].
Example deposit_tail_shape:Yjk=
Seq(If YhpI
(Dec(strlit "parent")One(Var Global(strlit "ev"))
(Seq(set_ev YhpH)
(Dec(strlit "err")One(Const(n2w 0))
(Seq YC5(Seq(set_ev(Var Local(strlit "parent")))(panLang.Return YhpH))))))panLang.Skip)
(Seq YhpJ(panLang.Return YhpH)).
Proof. reflexivity. Qed.

Local Opaque evaluate Yjk YC5.
Section Scope.
Context {F:Type}(root:prog 64)(start:state 64 F).
Definition YhpK(before after:state 64 F->Prop)(p:prog 64):=forall s r t,
reached root start p s ->before s ->evaluate(p,s)=(r,t) ->YaW r ->after t.
Lemma scoped_seq A B C p q:YhpK A B p ->(forall s,B s ->C s) ->YhpK B C q ->YhpK A C(Seq p q).
Proof.
intros Left Done Right s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(L:reached root start p s)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(evaluate(p,s))as[[out|]u]eqn:P in E.
- injection E as<- <-;apply Done;exact(Left s _ u L Live P Flow).
- exact(Right u r t(reached_child _ _ _ _ _ _ At(seq_right_run p q s u P))(Left s _ u L Live P I)E Flow).
Qed.
Lemma scoped_decl(A B C:state 64 F->Prop)k sh e q:
(forall s v,A s ->eval s e=Some v ->B(set_var k v s)) ->
(forall s t,Yl t=Yl s ->C s ->C t) ->
YhpK B C q ->YhpK A C(Dec k sh e q).
Proof.
intros Push Pop Run s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;contradiction].
destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|injection E as<- <-;contradiction].
lazymatch type of E with context[evaluate(q,?st)]=>set(en:=st)in E end.
destruct(evaluate(q,en))as[o u]eqn:Q in E;injection E as<- <-.
eapply(Pop u);[reflexivity|];exact(Run _ _ u(reached_child _ _ _ _ _ _ At(dec_run k sh e q s v V Sh))(Push s v Live V)Q Flow).
Qed.
Lemma YhpL A B g p q:YhpK A B p ->YhpK A B q ->YhpK A B(If g p q).
Proof.
intros L R s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|]eqn:G;try solve[injection E as<- <-;contradiction].
pose proof(branch_run g p q s w G)as Path;destruct(negb _)in Path,E;
[exact(L s r t(reached_child _ _ _ _ _ _ At Path)Live E Flow)|exact(R s r t(reached_child _ _ _ _ _ _ At Path)Live E Flow)].
Qed.
Lemma YhpM(A B:state 64 F->Prop)e:
(forall s v,reached root start(set_ev e)s ->A s ->eval s e=Some v ->B(set_global(strlit "ev")v s)) ->
YhpK A B(set_ev e).
Proof.
intros Apply s r t At Live E Flow;unfold set_ev in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as<- <-;[exact(Apply s v At Live V)|contradiction].
Qed.

Context(P:state 64 F->Prop)(frame message:word 64).
Let named(s:state 64 F):=P s/\Ya s(strlit "child")frame/\Ya s(strlit "msg")message.
Let active(s:state 64 F):=P s/\YF s frame.
Hypothesis M:mapped start.
Hypothesis same:forall s t,Yl t=Yl s ->P s ->P t.
Hypothesis ev_write:forall s v,mapped s ->P s ->P(set_global(strlit "ev")v s).
Let before_finish(s:state 64 F):=active s/\Ya s(strlit "msg")message.
Hypothesis catch:forall s r t,reached root start YC5 s ->active s ->Ya s(strlit "msg")message ->
evaluate(YC5,s)=(r,t) ->YaW r ->active t.
Hypothesis restore:YdW root start P YhpJ.

Lemma return_child_keeps_P:YdW root start P(panLang.Return YhpH).
Proof.
intros s r t At Ps E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;injection E as _<-;
match goal with|-P ?st=>exact(same s st eq_refl Ps)end.
Qed.
Theorem YhpN:YhpK named P Yjk.
Proof.
rewrite deposit_tail_shape;apply(scoped_seq named P P);[|auto|apply(scoped_seq P P P);[exact restore|auto|exact return_child_keeps_P]].
apply YhpL.
- apply(scoped_decl named named P);[|exact same|].
+intros s v(Ps&Name&Msg)_;split;[exact(same s(set_var(strlit "parent")v s)eq_refl Ps)|].
split;unfold Ya in*;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;assumption.
+apply(scoped_seq named before_finish P);[|intros s A;exact(proj1(proj1 A))|].
*apply YhpM;intros s v At(Ps&Name&Msg)E;change(FLOOKUP(locals s)(strlit "child")=Some v)in E.
unfold Ya in Name;rewrite Name in E;injection E as<-.
split;[|exact Msg];split;[apply ev_write;[exact(path_mapped _ _ _ _ M At)|exact Ps]|].
unfold YF;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;reflexivity.
*apply(scoped_decl before_finish before_finish P);[|exact same|].
{ intros s v((Ps&Ev) &Msg)_;split;[exact(conj(same s(set_var(strlit "err")v s)eq_refl Ps)Ev)|].
unfold Ya;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;exact Msg. }
apply(scoped_seq before_finish active P);[intros s r t At(A&Msg)E Flow;exact(catch s r t At A Msg E Flow)|intros s A;exact(proj1 A)|].
apply(scoped_seq active P P);[|auto|exact return_child_keeps_P].
apply YhpM;intros s v At(Ps&_)_;exact(ev_write s v(path_mapped _ _ _ _ M At)Ps).
- intros s r t At(Ps&_)E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as _<-;exact Ps.
Qed.
End Scope.
End QcG0.

Module QcG1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbQN QcG0 QB4 QaN QjP QcI Qdn QCW Qfc QaWQ Qdu QNR QdP Qbw Qag Qac Qbg QQ QG Qab Qaa QJ Qaf Qao Qbq QDT QaU Qap QbI Qad Qae Qbp QN QT QU Qam QaV QbD Qo9 QsP Qbv Qaw QaL QVj QsI QjV Qky Qjd Qb3A QbJ QZ QY.

Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YhpO:=Seq(Yts(strlit "mark_account_created")[Var Local(strlit "target")])
(Seq(Yts(strlit "increment_nonce")[Var Local(strlit "target")])Ye1).
Local Abbreviation clear:= (Yts(strlit "destroy_storage")[Var Local(strlit "target")]).
Local Abbreviation target_exp:=(panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 32)])).
Local Abbreviation target_decl:=(Dec(strlit "target")One target_exp(Seq clear YhpO)).
Lemma YhpP {F} mark target(u s:state 64 F)key sh f args b:
mark(DecCall key sh f args b)=false ->caller_path mark target u(DecCall key sh f args b)s ->
exists pc ls rt v mid,QJ.entry_call s f args pc ls rt/\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\
child_run(DecCall key sh f args b)s b(set_var key v(set_locals(locals s)mid)) /\
caller_path mark target u b(set_var key v(set_locals(locals s)mid)).
Proof. intros Off Path;inversion Path;subst;try congruence;eauto 10 using continuation_run. Qed.

Lemma YhpQ {F} mark target(u s:state 64 F)key sh e b:
mark(Dec key sh e b)=false ->caller_path mark target u(Dec key sh e b)s ->
exists v,eval s e=Some v/\sh=shape_of v/\caller_path mark target u b(set_var key v s).
Proof. intros Off Path;inversion Path;subst;try congruence;eauto 6. Qed.

Theorem YhpR {F}(en site:state 64 F)msg tx fence:
mapped en ->Ya en(strlit "msg")msg ->storage_before en tx fence ->
caller_path(Yn0(strlit "process_message"))Ye1 site creation_body en ->
exists z,reached creation_body en YhpO z/\
caller_path(Yn0(strlit "process_message"))Ye1 site YhpO z/\
Yy z=Yy en/\memaddrs z=memaddrs en/\be z=be en/\
forall key,Yj en msg 32=Word key ->Ya z(strlit "target")key.
Proof.
intros M Msg Storage Path;set(mk:=Yn0(strlit "process_message"))in*.
destruct(YhpP mk Ye1 site en(strlit "snapshot")One(strlit "state_snapshot") []target_decl eq_refl Path)
as(p&ls&rt&value&mid& (vs&Args&Look&Tick) &Snap&Step&DecPath).
set(d:=set_var(strlit "snapshot")value(set_locals(locals en)mid))in*.
assert(Rd:reached creation_body en target_decl d)by(exact(reached_child _ _ _ _ _ _(reached_root _ _)Step)).
rewrite(proj1 M)in Look.
pose proof(YbQ 10(strlit "state_snapshot")eq_refl vs p ls rt Look(set_locals ls(dec_clock en))mid _(proj1 M)Snap)as Data.
destruct(evaluate_invariants _ _ _ _ Snap)as(D&_&B&_).
assert(Md:mapped d)by(exact(path_mapped _ _ _ _ M Rd)).
assert(DecStep:exists v,eval d target_exp=Some v/\One=shape_of v/\caller_path mk Ye1 site(Seq clear YhpO)(set_var(strlit "target")v d)).
{ exact(YhpQ _ _ _ _ _ _ _ _ eq_refl DecPath). }
destruct DecStep as(v&Read&Sh&SeqPath).
assert(Word:exists w,v=ValWord w).
{ exact(Ye9 v(eq_sym Sh)). }
destruct Word as(w& ->);set(caller:=set_var(strlit "target")(ValWord w)d)in*.
assert(Rc:reached creation_body en(Seq clear YhpO)caller)
by(eapply reached_child;[exact Rd|eapply dec_run;[exact Read|reflexivity]]).
destruct(Qjd.YvB _ _ mk Ye1 site _ _ caller Rc SeqPath eq_refl)as(z&Clear&Rest&Rz).
destruct(Y5L caller z _ _ Clear)as(pc&env&sh&v&fin& (argv&Actual&Lookup&Ck) &Execute&Shape& ->).
assert(Fn:FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(Yh guestFn_destroy_storage,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Md)Fn Lookup)as ->.
assert(Empty:storage_before(set_locals env(dec_clock caller))tx fence).
{ refine(YC3 en _ tx fence Storage D _ _).
- rewrite(f_equal snd Data:globals mid=globals en);reflexivity.
- intros a _ _;exact(f_equal(fun x=>fst x a)Data). }
pose proof(YO9(set_locals env(dec_clock caller))fin v Md(Y8q _ tx fence Empty)Execute)as Clean.
destruct(evaluate_invariants _ _ _ _ Execute)as(D1&_&B1&_).
exists(set_locals(locals caller)fin);split;[exact Rz|split;[exact Rest|split;[exact(eq_trans Clean Data)|split;[exact(eq_trans D1 D)|split;[exact(eq_trans B1 B)|]]]]].
intros key Cell;assert(Nd:Ya d(strlit "msg")msg)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg).
destruct(YIq d(strlit "msg")32 w Read)as(ptr&Named&ReadCell).
unfold Ya in Nd,Named;rewrite Nd in Named;injection Named as<-.
change(Yj mid msg 32=Word w)in ReadCell;unfold Yj in ReadCell;rewrite(f_equal fst Data:memory mid=memory en)in ReadCell;change(Yj en msg 32=Word w)in ReadCell;rewrite Cell in ReadCell;injection ReadCell as<-.
unfold caller,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QcG1.

Module QcG2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QCR Qb3l Qb33 QTd QVL QcJ QaR QiD QiI QaA Qaq QaW QaQ Qas QcF Qbt Qay Qeb QaB QaH Qaw Qb3j QT QN QG QQ Qab Qac Qaf QU Qar QbG QY QZ Qad.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_mark_account_created).
Local Abbreviation spec:=(Build_record_table 56 20 24 8).
Theorem YhpS {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:
let regular:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
(forall b len,regular b len ->owns b len) ->mapped s ->reg s ->
YerF s bs tx msg fence first owns ->evaluate(body,s)=(Some(panSem.Return ret),t) ->
(Yu6 s tx fence ->Yu6 t tx fence) /\reg t/\forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros regular reg Base M(Tables&Cat)(key&extra&Local&Group&Query)Run.
set(wide:=fun b len=>owns b len \/extra b len).
pose proof Group as(h&old&fresh&warm&Hp&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
assert(Member:List.In spec tx_rows)by(cbn[tx_rows List.In];tauto).
destruct(Ybl s tx _ fresh spec Tx Member)as(pre&stored&post&Rows& (Slot&_)).
change(evaluate(Seq(YdX 56 "addr")(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaD(YdX 56 "addr")(panLang.Return(Const(n2w 0)))s t ret eq_refl Run)as(mid&Mark&Tail);apply Ypb in Tail;subst t.
destruct(Yk9 s mid 56 "addr" tx(Yx stored)key(proj1 M)Ts Slot Local Mark)
as(en&fin&value&Dst&K&V&Entry&E&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Cell:Yj en tx 56=Word(Yx stored)).
{ change(Yj(Yl en)tx 56=Word(Yx stored));rewrite Entry;exact(proj2 Slot). }
destruct(Yer6 false en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop
spec(Yx stored)key(n2w 1)value wide(fun b len R=>or_introl(Base b len R))Me
(Yf9 s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry(conj Group Cat))
Member ltac:(cbn;tauto)Cell(proj1 Query)(proj2 Query)Dst K V E)as((Gr&Catalog) &Words).
split.
{ intro Old.
assert(Seed:Yu6 en tx fence).
{ change(Yu6(Yl en)tx fence);now rewrite Entry. }
assert(G:Y7 en bs tx msg fence first wide).
{ exact(proj1(Yf9 s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry(conj Group Cat))). }
assert(Preserve:forall off,off<=64 ->Yj fin tx off=Yj en tx off).
{ intros off Hi;unfold Yj;apply(Words tx 72);[left;apply Base;left;left;right;auto|].
pose proof G as(h0&os&fs&ws0&_&_&_&_&Fit&_).
unfold YB;rewrite Yq by(pose proof(w2n_lt fence);lia);lia. }
change(Yu6(Yl mid)tx fence);rewrite Exit;split.
- exact(YerJ en fin bs tx msg fence first wide false spec(Yx stored)
key(n2w 1)value G Member ltac:(discriminate)Cell Me Dst K V E(proj1 Seed) (Preserve 32 ltac:(lia))).
-
exact(Yeok en fin bs tx msg fence first wide false spec(Yx stored)
key(n2w 1)value G Member ltac:(discriminate)Cell Me Dst K V E(proj2 Seed) (Preserve 16 ltac:(lia))). }
split.
- apply(Yf9 fin(empty_locals mid)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit).
exact(conj(Yd0 fin bs tx msg fence first wide owns(fun b len R=>or_introl R)Gr)Catalog).
- intros b len a R W.
exact(eq_trans(f_equal(fun z=>memory z a)Exit)(eq_trans(Words b len a(or_introl R)W)(f_equal(fun z=>memory z a)Entry))).
Qed.
End QcG2.

Module QcG3.
Import QY Qjd.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcG1 QsI QbQN QcG0 QB4 QaN QjP QcI Qdn QCW Qfc QaWQ Qdu QNR QdP Qbw Qag Qac Qbg QQ QG Qab Qaa QJ Qaf Qao Qbq QDT QaU Qap QbI Qad Qae Qbp QN QT QU Qam QaV QbD Qo9 QsP Qbv Qaw QaL.
Open Scope N_scope.
Local Example creation_message_site:prefix_target(Yn0(strlit "process_message"))[strlit "msg"]creation_body=
Some(DecCall(strlit "child")One(strlit "process_message")[Var Local(strlit "msg")]Yjk).
Proof. reflexivity. Qed.
Lemma YhpT {F}(s:state 64 F)p ls rt msg:
code s=Yi ->Ya s(strlit "msg")msg ->
QJ.entry_call s(strlit "create_finish")[Var Local(strlit "msg");Var Local(strlit "child")]p ls rt ->
Ya(set_locals ls(dec_clock s))(strlit "msg")msg.
Proof.
intros C Msg(vs&V&L&_).
cbn[extra.OPT_MMAP eval]in V;rewrite Msg in V;destruct(FLOOKUP(locals s)(strlit "child"))as[kid|]in V;[injection V as<-|discriminate V].
assert(Fn:FLOOKUP Yi(strlit "create_finish")=Some([(strlit "msg",One);(strlit "child",One)],(Yh guestFn_create_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-;reflexivity|discriminate L].
Qed.
Section Return.
Context {F:Type}(entry last:state 64 F)(v:panSem.v 64)(P:state 64 F->Prop).
Local Abbreviation root:=creation_body.
Hypotheses(M:mapped entry)(Run:evaluate(root,entry)=(Some(panSem.Return v),last)).
Hypothesis same:forall s t,Yl t=Yl s ->P s ->P t.
Hypothesis move:forall s t,mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Hypothesis ev_write:forall s val,mapped s ->P s ->P(set_global(strlit "ev")val s).
Hypothesis empty:YhL entry(strlit "evm_empty").
Hypothesis heap:forall s,P s ->exists h,Yo s h/\alignment.aligned 3 h/\w2n h<=w2n Yz.
Hypothesis transfer:forall s t h,mapped s ->table_heap_frame s t h h ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->P s ->P t.
Hypothesis restore:forall q args,YN q(strlit "state_restore")args ->YcE root entry P q(strlit "state_restore")args.
Hypothesis finish:forall q args s p ls rt r z child msg,Ya entry(strlit "msg")msg ->Ya(set_locals ls(dec_clock s))(strlit "msg")msg ->YN q(strlit "create_finish")args ->
reached root entry q s ->P s ->QaF.YF s child ->YH child ->
QJ.entry_call s(strlit "create_finish")args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yaf r ->P z.
Hypothesis placed:forall s t fr,reached root entry Ych s ->evaluate(Ych,s)=(Some(panSem.Return(ValWord fr)),t) ->YH fr.
Local Opaque evaluate Yi Yjk YC5.

Lemma YhpU args:YdW root entry P(Yts(strlit "state_restore")args).
Proof.
refine(YZr root entry P(fun _=>false)(fun g=>bool_decide(g=strlit "state_restore"))_ M move _ _ _).
- intros q Bad;discriminate Bad.
- intros q g es H Here;apply bool_decide_spec in H;subst g;exact(restore q es Here).
- cbn[Yts YeR local_destination];apply bool_decide_spec;reflexivity.
Qed.
Local Abbreviation after_mark:=(Seq(Yts(strlit "increment_nonce")[Var Local(strlit "target")])Ye1).
Theorem YhpV msg tx fence(Q:state 64 F->Prop):Ya entry(strlit "msg")msg ->
storage_before entry tx fence ->
(forall s t,mapped s ->Yy s=Yy entry ->memaddrs s=memaddrs entry ->
be s=be entry ->(forall key,Yj entry msg 32=Word key ->Ya s(strlit "target")key) ->
evaluate(Yts(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->P s ->P t/\Q t) ->
(forall s t,reached root entry(Yts(strlit "increment_nonce")[Var Local(strlit "target")])s ->Q s ->P s ->
evaluate(Yts(strlit "increment_nonce")[Var Local(strlit "target")],s)=(None,t) ->P t) ->
(forall s ls rt fr mid,caller_path(Yn0(strlit "process_message"))Ye1 s root entry ->
reached root entry Ye1 s ->QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Ych ls rt ->
Ya(set_locals ls(dec_clock s))(strlit "msg")msg ->P s ->
evaluate(Ych,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord fr)),mid) ->P mid) ->
P entry ->P last.
Proof.
intros Msg Storage Mark Nonce Process Initial.
destruct(YgF _ _ _ _ creation_message_site root entry entry last v(reached_root _ _)Run)as(s&end_&Path&At&Slots&Eval).
destruct(YhpR entry s msg tx fence M Msg Storage Path)as(z&AtZ&Rest&Data&Dom&Byte&Named).
destruct(Qjd.YvB root entry _ Ye1 s _ after_mark z AtZ Rest eq_refl)as(marked&Execute&After&AtMark).
destruct(Mark z marked(path_mapped _ _ _ _ M AtZ)Data Dom Byte Named Execute(move entry z M Data Dom Byte Initial))as(Pm&Key).
destruct(Qjd.YvB root entry _ Ye1 s _ Ye1 marked AtMark After eq_refl)as(charged&Inc&EndPath&_).
pose proof(Qb3A.YUS _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
pose proof(Nonce marked s(reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))Key Pm Inc)as Ps.
destruct(YjO _ _ _ _ _ Path _ _ Eval)as(u&U&Close);rewrite Run in U;injection U as<-.
destruct(YQ1 _ _ _ _ _ root entry s end_ v At Eval)as(vs&p&ls&rt&val&mid&last_&Args&Look&Inside&Child&InTail&Tail&End).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Ms)process_decl Look)as ->.
destruct(Ye9 val(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ Eval Args Look Child))as(fr& ->).
pose proof(YZU _ _ _ _ _ _ _ _ Eval)as Tick.
assert(Enter:QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Ych ls rt)by(exists vs;repeat split;try assumption;lia).
assert(MsgCall:Ya(set_locals ls(dec_clock s))(strlit "msg")msg).
{ assert(Smsg:Ya s(strlit "msg")msg)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Msg).
cbn[extra.OPT_MMAP eval]in Args;rewrite Smsg in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),process_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look];reflexivity. }
pose proof(Process s ls rt fr mid Path At Enter MsgCall Ps Child)as B.
set(en:=set_var(strlit "child")(ValWord fr)(set_locals(locals s)mid))in*.
assert(Name:Ya en(strlit "child")fr)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Message:Ya en(strlit "msg")msg).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Slots(strlit "msg") (or_introl eq_refl));exact Msg. }
assert(Catch:forall x r out,reached root entry YC5 x ->
P x/\QaF.YF x fr ->Ya x(strlit "msg")msg ->
evaluate(YC5,x)=(r,out) ->YaW r ->P out/\QaF.YF out fr).
{ apply Yg8P;[exact M|exact(placed _ _ _ Inside Child)|exact empty|exact same|exact move|exact heap|exact transfer|].
intros q f es[->| ->]Here u p ls0 rt0 r outstate Visit Previous Active Origin Enter0 Exec Flow.
- destruct(Origin eq_refl)as(-> &Bound).
exact(finish q _ u p ls0 rt0 r outstate fr msg Msg(YhpT u p ls0 rt0 msg(YP _ _(proj1 M)_ _ Visit)Bound Enter0)Here Visit Previous Active(placed _ _ _ Inside Child)Enter0 Exec Flow).
- exact(restore q es Here u p ls0 rt0 r outstate Visit Previous Enter0 Exec Flow). }
pose proof(YhpN root entry P fr msg M same ev_write Catch(YhpU[Var Local(strlit "snapshot")])
en _ last_ InTail(conj(same mid en eq_refl B)(conj Name Message))Tail I)as L.
apply(same last_ last);[rewrite Close,End;reflexivity|exact L].
Qed.
End Return.
End QcG3.

Module QcG4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QcJ QaR Qbp Qad QbR Qab QQ QG.
Open Scope N_scope.

 
Theorem YhpW {F}(s:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes v:
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
Ybs(set_global(strlit "ev")v s)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes.
Proof.
intros M Owned Room Reg.
pose proof(proj1 Reg)as(h&old&fresh&warm&Ptr&Al&Max&_).
assert(Names:forall k,k<>strlit "ev" ->
FLOOKUP(globals(set_global(strlit "ev")v s))k=FLOOKUP(globals s)k).
{ intros k K;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ev"=k));congruence. }
apply(YgG s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M Reg Owned Room).
- constructor;[exact Ptr|unfold Yo;rewrite Names by discriminate;exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Names;discriminate|apply Names;discriminate|reflexivity|reflexivity|reflexivity].
- apply Names;discriminate.
- apply Names;discriminate.
Qed.
End QcG4.

Module QcG5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbQN QU QsI QcG3 QcJ QiI QaR QbI Qau Qai QA4 QQ QG QcI Qad QJ Qbw Qag Qac Qab Qaa QaV Qaf Qao QcR QcG4 Qbp QaU QT QN Qap Qae QCR QbE9 Qaq QY.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_increment_nonce).
Section Nonce.
Context {F:Type}(entry last:state 64 F)(ret:panSem.v 64)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition YhpX f:=forall en z v,reached body entry f en ->
(forall key,Ya entry(strlit "addr")key ->Ya en(strlit "addr")key) ->reg en ->Yu6 en tx fence ->
evaluate(f,en)=(Some(panSem.Return v),z) ->reg z/\forall a,watch a ->memory z a=memory en a.
Definition YhpY:=forall en z v,reached body entry(Yh guestFn_get_account)en ->
(forall key,Ya entry(strlit "addr")key ->Ya en(strlit "addr")key) ->reg en ->Yu6 en tx fence ->
evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return v),z) ->Yu6 z tx fence/\ reg z/\forall a,watch a ->memory z a=memory en a.
Definition YhpZ(Q:state 64 F->Prop):=let f:=Yh guestFn_modify_state_commit in forall en z v,reached body entry f en ->
(forall key,Ya entry(strlit "addr")key ->Ya en(strlit "addr")key) ->reg en ->Yu6 en tx fence ->
evaluate(f,en)=(Some(panSem.Return v),z) ->Q z/\reg z/\forall a,watch a ->memory z a=memory en a.
Theorem Yhpa(Q:state 64 F->Prop):
(forall s t,Yl t=Yl s ->Q s ->Q t) ->
mapped entry ->evaluate(body,entry)=(Some(panSem.Return ret),last) ->reg entry ->Yu6 entry tx fence ->
owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
YhpY ->YhpZ Q ->
Q last/\reg last/\forall a,watch a ->memory last a=memory entry a.
Proof.
intros FrameQ M Run Init Cold Owned Room Before Read Commit.
set(P:=fun s:state 64 F=>reg s/\forall a,watch a ->memory s a=memory entry a).
assert(SameP:forall s t,Yl t=Yl s ->P s ->P t).
{ intros s t E(R&W);split;[exact(Yf9 s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)). }
refine(YfX9 entry last ret(fun s=>Yu6 s tx fence/\P s) (fun s=>Q s/\P s)M
(conj Cold(conj Init(fun _ _=>eq_refl)))_ _ _ _ _ _ Run).
- intros s t E(C&R);split;[change(Yu6(Yl t)tx fence);now rewrite E|exact(SameP s t E R)].
- intros s t E(Q0&Ps);exact(conj(FrameQ s t E Q0)(SameP s t E Ps)).
- intros en z v At Arg(C&R&W)Ev;destruct(Read en z v At Arg R C Ev)as(C0&Final&Keep).
exact(conj C0(conj Final(fun a K=>eq_trans(Keep a K)(W a K)))).
- intros pre _(_& (Gr&_) &_);destruct Gr as(h&os&fs&ws0&Ptr&A&Max&_);exists h;auto.
- intros pre updated h top At(C&R&W)Frame Names.
split;[exact(Yeoo pre updated bs tx msg fence first owns h top(proj1 R)C Frame)|].
split;[refine(YgG pre updated _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top
(path_mapped _ _ _ _ M At)R Owned Room Frame _ _);apply Names;cbn;tauto|].
pose proof(proj1 R)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as<-.
intros a K;rewrite(table_older_words _ _ _ _ Frame);[exact(W a K)|pose proof(Before a K);pose proof(Fits packet bytes Owned);lia].
- intros en z v At Arg(C&R&W)Ev;destruct(Commit en z v At Arg R C Ev)as(Qend&Final&Keep).
exact(conj Qend(conj Final(fun a K=>eq_trans(Keep a K)(W a K)))).
Qed.



End Nonce.
End QcG5.

Module QcG6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QVL QcJ QaR QiD QiI QaA Qaq QaW QaQ Qas QcF Qbt Qay Qeb QaB QaH Qaw Qb3j QT QN QG QQ Qab Qac Qaf QU Qar QbG QY QZ Qad QCR QcG1 QNS QjV QbQN QcG2 QbJ Qu1 QJ Qag.
Import extra.
Import QcG5 QbE9 Qaa QJ QdA.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_increment_nonce).
Definition Yhpb {F}(s:state 64 F)bs tx msg fence first owns:=
(exists key,Ya s(strlit "target")key/\Yj s msg 32=Word key) /\
Yhp8 s bs tx msg fence first owns/\Yu6 s tx fence.
Section Nonce.
Context {F:Type}(entry:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s o:=(Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first o packet bytes).
Definition Yhpc:=forall en fin v key(extra:word 64->N->Prop),
let wide:=fun b len=>owns b len \/extra b len in
reached QcI.creation_body entry body en ->evaluate(body,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->
Ya en(strlit "addr")key ->Yb5 20 wide key ->reg en wide ->Yu6 en tx fence ->
YhpY en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch/\
YhpX en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch(Yh guestFn_modify_state_commit).


Definition Yhpd(Q:state 64 F->Prop):=forall en fin v key(extra:word 64->N->Prop),
let wide:=fun b len=>owns b len \/extra b len in
reached QcI.creation_body entry body en ->evaluate(body,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->
Ya en(strlit "addr")key ->Yb5 20 wide key ->reg en wide ->Yu6 en tx fence ->
YhpY en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch/\
YhpZ en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch Q.
Theorem Yhpe(s t:state 64 F)(Q:state 64 F->Prop):
(forall u v,Yl v=Yl u ->Q u ->Q v) ->
let call:=Yts(strlit "increment_nonce")[Var Local(strlit "target")]in
mapped s ->reached QcI.creation_body entry call s ->lower<=clock t ->
Yhpb s bs tx msg fence first owns ->reg s owns ->
owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
Yhpd Q ->evaluate(call,s)=(None,t) ->
Q t/\reg t owns/\forall a,watch a ->memory t a=memory s a.
Proof.
intros FrameQ call M At Time((arg&LocalKey&Cell) & (key&extra&Target&Gr&Operand) &Cold)R Owned Room Before Children Ev.
rewrite Target in Cell;injection Cell as<-.
destruct(Y5L s t _ _ Ev)as(pc&ls&sh&v&fin&Enter&Execute&Shape& ->).
pose proof Enter as(args&Actual&Lookup&Tick).
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(body,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Lookup;destruct(Yd1 _ _ _ _ _ _ _ _ Fn Lookup)as(w& -> &Addr& ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold Ya in LocalKey;rewrite LocalKey in Actual;injection Actual as<-.
set(en:=set_locals ls(dec_clock s))in*;set(wide:=fun b len=>owns b len \/extra b len).
assert(Ren:reg en wide)by(exact(Yf9 s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(conj Gr(proj2 R)))).
assert(Visit:reached QcI.creation_body entry body en)by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
destruct(Children en fin v key extra Visit Execute Time Addr Operand Ren Cold)as(Read&Commit).
destruct(Yhpa en fin v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch Q FrameQ
M Execute Ren Cold(or_introl Owned)Room Before Read Commit)as(Qend&Final&Keep).
pose proof(Yf9 fin(set_locals(locals s)fin)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Final)as(G&C).
split;[exact(FrameQ fin(set_locals(locals s)fin)eq_refl Qend)|split];[exact(conj(Yd0 _ bs tx msg fence first wide owns(fun b len R=>or_introl R)G)C)|exact Keep].
Qed.

Theorem Yhpf(s t:state 64 F):
let call:=Yts(strlit "increment_nonce")[Var Local(strlit "target")]in
mapped s ->reached QcI.creation_body entry call s ->lower<=clock t ->
Yhpb s bs tx msg fence first owns ->reg s owns ->
owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
Yhpc ->evaluate(call,s)=(None,t) ->
reg t owns/\forall a,watch a ->memory t a=memory s a.
Proof.
intros call M At Time Mark R Own Room Before Children Run.
refine(proj2(Yhpe s t(fun _=>True) (fun _ _ _ _=>Logic.I)M At Time Mark R Own Room Before _ Run)).
intros en fin v key extra wide NAt Ev Cut Addr Query R0 Cold.
destruct(Children en fin v key extra NAt Ev Cut Addr Query R0 Cold)as(Read&Commit).
split;[exact Read|intros u z rv Reach Arg Reg Rows Ret;exact(conj Logic.I(Commit u z rv Reach Arg Reg Rows Ret))].
Qed.
End Nonce.
End QcG6.

Module QcG7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaF Qbq QOt QbQI QbQP QbQQ QcG6 QbQN QY QU QsI QcG3 QcJ QiI QaR QbI Qau Qai QA4 QQ QG QcI Qad QJ Qbw Qag Qac Qab Qaa QaV Qaf Qao QcR QcG4 Qbp QaU QT QN Qap Qae.
Open Scope N_scope.

Import Qb8W.
Local Example finish_body:Ynw(strlit "create_finish")=Yh guestFn_create_finish.
Proof. vm_compute;reflexivity. Qed.
Import QaN Qdn QaL.
Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition Yhpg:=forall s ls rt child z,
caller_path(Yn0(strlit "process_message"))Ye1 s creation_body entry ->
reached creation_body entry Ye1 s ->
QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Ych ls rt ->
let call:=set_locals ls(dec_clock s)in Ya call(strlit "msg")msg ->
evaluate(Ych,call)=(Some(panSem.Return(ValWord child)),z) ->lower<=clock z ->
reg call ->(forall a,watch a ->memory call a=memory entry a) ->reg z/\forall a,watch a ->memory z a=memory call a.
Definition Yhph:=forall q args s child ls rt r z,
reached creation_body entry q s ->YN q(strlit "state_restore")args ->
QJ.entry_call s(strlit "state_restore")args child ls rt ->
let call:=set_locals ls(dec_clock s)in evaluate(child,call)=(r,z) ->Yaf r ->lower<=clock z ->
reg call ->reg z/\forall a,watch a ->memory z a=memory call a.
Definition Yhpi:=Yhpg/\Yhph.
Definition Yhpj(call:state 64 F)ptr:=
exists finish install last val,
reached creation_body entry(Yh guestFn_create_finish)finish/\
reached(Yh guestFn_create_finish)finish YDy install/\
evaluate(YDy,install)=(Some(panSem.Return val),last) /\
reached YDy install(Yh guestFn_set_code)call/\
Yo install ptr/\Yf3W install call ptr/\Ya install(strlit "msg")msg/\
w2n msg+176<=w2n ptr/\forall a,watch a ->memory install a=memory entry a.
Definition Yhpk:=Yhpi/\
(forall site fin hp len value,reached creation_body entry(Yh guestFn_set_code)site ->
Yhpj site hp ->Ya site(strlit "code")hp ->Ya site(strlit "code_len")len ->
w2n len<=65536 ->w2n hp+w2n len<=w2n Yz ->
evaluate(Yh guestFn_set_code,site)=(Some(panSem.Return value),fin) ->
lower<=clock fin ->reg site ->reg fin/\forall a,watch a ->memory fin a=memory site a).

Theorem Yhpl last val:mapped entry ->evaluate(creation_body,entry)=(Some(panSem.Return val),last) ->
lower<=clock last ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
YhL entry(strlit "evm_empty") ->
(forall s t fr,reached creation_body entry QaL.Ych s ->
evaluate(QaL.Ych,s)=(Some(panSem.Return(ValWord fr)),t) ->YH fr) ->
Ya entry(strlit "msg")msg ->storage_before entry tx fence ->
(forall(s t:state 64 F),mapped s ->Yy s=Yy entry ->memaddrs s=memaddrs entry ->be s=be entry ->
(forall key,Yj entry msg 32=Word key ->Ya s(strlit "target")key) ->
evaluate(Yts(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->reg s ->
Yhpb t bs tx msg fence first owns/\reg t/\forall a,watch a ->memory t a=memory s a) ->
Yhpc entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch ->Yhpk ->reg entry ->reg last/\forall a,watch a ->memory last a=memory entry a.
Proof.
intros M Run Time Owned Room Before Empty Place Msg Storage Mark Nonce((Process&Restore) &Install)Init.
set(P:=fun s:state 64 F=>reg s/\forall a,watch a ->memory s a=memory entry a).
assert(Same:forall s t,Yl t=Yl s ->P s ->P t).
{ intros s t E(R&W);split;[exact(Yf9 s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)). }
assert(Heap:forall s,P s ->exists h,Yo s h/\alignment.aligned 3 h/\w2n h<=w2n Yz).
{ intros s((G&_) &_);destruct G as(h&old&fresh&warm&Ptr&Al&Max&_);exists h;auto. }
assert(Transfer:forall s t h,mapped s ->table_heap_frame s t h h ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->P s ->P t).
{ intros s t h Ms Fr A I(R&W);split;[exact(YgG s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr A I)|].
pose proof(proj1 R)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(table_heap_before _ _ _ _ Fr)as Eq;pose proof(eq_trans(eq_sym Ptr)Eq)as Ident;injection Ident as<-.
intros a K;rewrite(table_older_words _ _ _ _ Fr);[exact(W a K)|pose proof(Before a K);pose proof(Fits packet bytes Owned);lia]. }
assert(Move:forall s t,mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E D B Ps;destruct(Heap _ Ps)as(h&Ptr&Al&Max).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
apply(Transfer s t h Ms);[constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|
now rewrite Gl|now rewrite Gl|exact D|exact B|intros a _;now rewrite Mem]|now rewrite Gl|now rewrite Gl|exact Ps]. }
refine(YhpV entry last val P M Run Same Move _ Empty Heap Transfer _ _ Place msg tx fence(fun s=>Yhpb s bs tx msg fence first owns)Msg Storage _ _ _(conj Init(fun _ _=>eq_refl))).
- intros s v Ms(R&W);split;[exact(YhpW s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v Ms Owned Room R)|exact W].
- intros q args Here s child ls rt r z At(R&W)Enter E Flow.
pose proof(YbK creation_body entry q s(strlit "state_restore")args child ls rt At Here Enter)as Visit.
pose proof(YaO _ _ _ _ Visit)as T;rewrite Run,E in T;cbn[snd]in T.
destruct(Restore q args s child ls rt r z At Here Enter E Flow ltac:(lia)
(Yf9 s(set_locals ls(dec_clock s))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R))as(Rt&Keep).
exact(conj Rt(fun a K=>eq_trans(Keep a K)(W a K))).
- intros q args s body ls rt r z child message Original BoundMsg Here At Ps Active Fr Enter E Flow.
unfold Ya in Original,Msg;rewrite Msg in Original;injection Original as<-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Fn:body=Yh guestFn_create_finish).
{ rewrite(YDz _ _ _ _ _ _(proj1 Ms)Enter).
exact finish_body. }
subst body;set(call:=set_locals ls(dec_clock s))in*.
pose proof(YbK creation_body entry q s _ args _ ls rt At Here Enter)as Visit.
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
+destruct(Yg8T P child Fr Move Heap Transfer call z ret Ms Active(Same s call eq_refl Ps)E)
as(len&site&done_&Path&Narg&Small&MsgSlot&Act&ExecInit&Exec&Close).
apply Close;pose proof(Yn _ _ _ _ _ _ Visit Path)as To.
assert(R:reg done_/\forall a,watch a ->memory done_ a=memory site a).
{ refine(Yg89 site done_ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch len _(path_mapped _ _ _ _ M To)
Owned Room Before Narg Small _ Exec I(proj1 ExecInit)).
intros x fin hp v Step Code Len Range Ptr Addr Rx Ex.
pose proof(Yn _ _ _ _ _ _ To Step)as AtSet.
pose proof(YaO _ _ _ _ AtSet)as T;rewrite Run,Ex in T;cbn[snd]in T.
refine(Install x fin hp len v AtSet _ Code Len Small Range Ex ltac:(lia)Rx).
exists call,site,done_,ret;refine(conj Visit(conj Path(conj Exec(conj Step(conj Ptr(conj Addr(conj _(conj _(proj2 ExecInit))))))))).
- unfold Ya;rewrite MsgSlot;exact BoundMsg.
- pose proof(proj1(proj1 ExecInit))as(h&os&fs&ws0&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(eq_trans(eq_sym H)Ptr)as Equal;injection Equal as<-;pose proof(Bounds packet bytes Owned);lia. }
exact(conj(proj1 R)(fun a K=>eq_trans(proj2 R a K)(proj2 ExecInit a K))).
+change(tag=strlit "EvmErr")in Flow;subst tag.
exact(Yg8Y P child Fr Move Heap Transfer call z err Ms(conj(Same s call eq_refl Ps)Active)E).
- intros s t Ms Data Dom Byte Named Eval(Rs&Old);destruct(Mark s t Ms Data Dom Byte Named Eval Rs)as(Key&Rt&Keep).
exact(conj(conj Rt(fun a W=>eq_trans(Keep a W)(Old a W)))Key).
- intros s t At Key(Rs&Old)Eval;pose proof(YaO _ _ _ _ At)as T;rewrite Run,Eval in T;cbn[snd]in T.
destruct(Yhpf entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch s t
(path_mapped _ _ _ _ M At)At ltac:(lia)Key Rs Owned Room Before Nonce Eval)as(Rt&Keep).
exact(conj Rt(fun a W=>eq_trans(Keep a W)(Old a W))).
- intros s ls rt fr z Path At Enter Name(R&W)Ev.
pose proof(YbK creation_body entry Ye1 s(strlit "process_message") [Var Local(strlit "msg")]Ych ls rt At ltac:(split;reflexivity)Enter)as Inside.
pose proof(YaO _ _ _ _ Inside)as Cut;rewrite Run,Ev in Cut;cbn[snd]in Cut.
destruct(Process s ls rt fr z Path At Enter Name Ev ltac:(lia)
(Yf9 s(set_locals ls(dec_clock s))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R)W)as(Rt&Cells).
exact(conj Rt(fun a Wa=>eq_trans(Cells a Wa)(W a Wa))).
Qed.
End Registration.
End QcG7.

Module QcG8.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QcG7 QaV QA4 QbI Qau Qb3j Q1e QR7 Qh4 QcJ QT QG QQ QJ Qaf Qab Qad QgE Qaq Qar QaA QbG.
Open Scope N_scope.

Import SourceSemantics.
Import Qb3O Qb3N Qcw Qai Qd0 Qan QaR Qgo QcB Qf7 Qgg Qaa Qao Qbq QU Qae Qb1.
Import panProps.

Import Qb3M Qaj QiD.
Import finite_map.
Import string.
Import mlstring.
Import Qbs QCR Qb3l QdA QsI QcI Qbp.
Import panLang.
Import QgI QS7 Q8Q QNR QdP Qbw.
Theorem creation_read_cold_return(body:prog 64)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val:
YUs body ->YeR Ylh(phrase_tree_check YSA Y6V 7)body=true ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let registered:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->
wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->
evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(exists key,Ya en(strlit "addr")key/\Yb5 20 owns key) ->
Yeqx en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch body ->
registered en ->Yu6 en tx fence ->
Yu6 mid tx fence/\registered mid/\forall a,watch a ->memory mid a=memory en a.
Proof.
intros Source Checked D start registered U P Nib Sponge Pl Root At Run Cut Room Before Sub Key Updates Init Storage.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Protect:owns(n2w 88)(w2n bs+80-88)).
{ apply Sub;left;left;left;unfold Ybq;right;right;right;right;right;auto. }
refine(Yer1 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)owns watch Room(Sub _ _(or_intror(conj eq_refl eq_refl)))Before
body Checked(fun s=>Yu6 s tx fence)mid val _ _ _ Me Run Cut Updates Init Storage).
- intros s z h top Reg Frame Q.
pose proof(proj1 Reg)as(h0&os&fs&ws0&Ptr&_&_&_&_&Fm&Ff&Fh&_).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as<-.
refine(Yeom s z bs tx msg fence first owns(proj1 Reg)Protect Q(table_memory_domain _ _ _ _ Frame)(table_byte_order _ _ _ _ Frame)(table_transaction_pointer _ _ _ _ Frame)_).
intros a L H;apply(table_older_words _ _ _ _ Frame);lia.
- intros site f args x child ls rt r z ->;exact(YerL body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Source Me Sub Key site args x child ls rt r z).
- intros child x z v Kind To Ev End Reg Q.
destruct(proj2 Updates child x z v Kind To Ev End Reg)as(Rz&_).
pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&_&Max&TxLo&_&Fm&Ff&Fh&_&Ts&_).
pose proof(proj1 Rz)as(h0&os0&fs0&ws1&_&_&_&_&_&_&_&_&_&TsZ&_).
pose proof(Yn _ _ _ _ _ _ At To)as Visit.
destruct(wrapper_path_nibble input ctxt s0 k lower body en msg packet child x pl D Root To Nib)as(nib&Bound&Gap).
pose proof(YP _ _(proj1 M)_ _ Visit)as Code.
refine(Yeom x z bs tx msg fence first owns(proj1 Reg)Protect Q(proj1(evaluate_invariants _ _ _ _ Ev))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Ev))))(eq_trans TsZ(eq_sym Ts))_).
intros a L H;destruct Kind as[->| ->].
+apply(YjQ x z a v Code);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia)Bound);try assumption;lia.
+apply(YDq x z a v Code);[|exact Ev].
apply(YDG input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.

Theorem deployable_storage_return input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let body:=Yh guestFn_account_deployable in
let registered:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->
wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->
evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(exists key,Ya en(strlit "addr")key/\Yb5 20 owns key) ->
Yeqz en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch ->
registered en ->Yu6 en tx fence ->
Yu6 mid tx fence/\registered mid/\forall a,watch a ->memory mid a=memory en a.
Proof.
apply(creation_read_cold_return(Yh guestFn_account_deployable)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val(or_introl eq_refl)deployable_body_checked).
Qed.
End QcG8.

Module QcG9.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaV QA4 QbI Qau Qb3j Q1e Qh4 QcJ QT QG QQ QJ Qaf Qab Qad QgE Qaq Qar QaA QbG.
Open Scope N_scope.

Import SourceSemantics.
Import Qb3O Qb3N Qcw Qai Qd0 Qan QaR Qgo QcB Qf7 Qgg Qaa Qao Qbq QU Qae Qb1.
Import panProps.

Import Qb3M Qaj QiD.
Import finite_map.
Import string.
Import mlstring.
Import QCR QcG8 QdA QsI QcI Qbp.
Import panLang.
Import QgI QS7 QdP Q8Q QNR Qag QaH Qbw.
Local Abbreviation getter:=(Yh guestFn_get_account).
Example nonce_getter_checked:YeR Ylh(phrase_tree_check YSA Y6V 7)getter=true.
Proof. vm_compute;reflexivity. Qed.
Theorem nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word 64->Prop)en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let reg:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet) ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len/\YB b len a) ->
Ya en(strlit "addr")key ->Yb5 20 owns key ->reg en ->Yu6 en tx fence ->
Yu6 mid tx fence/\reg mid/\forall a,watch a ->memory mid a=memory en a.
Proof.
intros D start reg U P Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Addr Operand Init Cold.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
refine(creation_read_cold_return getter input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val
(or_intror(or_introl eq_refl))nonce_getter_checked D U P Nib Sponge Bl Origin Root Run Time Room
(fun a W=>proj2(Range a W))Sub(ex_intro _ key(conj Addr Operand))_ Init Cold).
split;[exact(Y6R getter en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch
(or_intror(or_introl eq_refl))Me Sub Covered(ex_intro _ key(conj Addr Operand)))|].
intros body x z v Kind At Ev Cut R.
pose proof(Yn _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet body x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(YP _ _(proj1 M)_ _ To)as C.
split.
- exact(account_witness_mode false body input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind ltac:(apply Sub;left;left;left;right;right;right;right;right;auto)D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P R Ev Cut).
- destruct(proj1 R)as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
intros a W;destruct(Range a W);pose proof(Fits packet(w2n stop-w2n packet)(Sub _ _(or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
+apply(YjQ x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
+apply(YDq x z a v C);[|exact Ev].
apply(YDG input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.
End QcG9.

Module QcGA.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaV QA4 QbI Qau Qb3j Q1e Qh4 QcJ QT QG QQ QJ Qaf Qab Qad QgE Qaq Qar QaA QbG.
Open Scope N_scope.

Import SourceSemantics.
Import Qb3O Qb3N Qcw Qai Qd0 Qan QaR Qgo QcB Qf7 Qgg Qaa Qao Qbq QU Qae Qb1.
Import panProps.

Import Qb3M Qaj QiD.
Import finite_map.
Import string.
Import mlstring.
Import QCR QcG8 QdA QsI QcI Qbp.
Import panLang.
Import QgI QS7 QdP Q8Q QNR Qag QaH Qbw.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import QcG9 Q1e.
Local Abbreviation pre_getter:=(Yh guestFn_get_pre_state_account).
Import QdP QNR Q1e.
Local Example pre_getter_checked:YeR Ylh(phrase_tree_check YSA Y6V 7)pre_getter=true.
Proof. vm_compute;reflexivity. Qed.
Theorem registered_account_read_updates body(reader:body=getter \/body=pre_getter)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word 64->Prop)en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->
evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet) ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len/\YB b len a) ->
Ya en(strlit "addr")key ->Yb5 20 owns key ->
Yeqx en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch body.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Addr Operand.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
split;[exact(Y6R body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch
(or_intror reader)Me Sub Covered(ex_intro _ key(conj Addr Operand)))|].
intros sub x z v Kind At Ev Cut R.
pose proof(Yn _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower body en msg packet sub x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(YP _ _(proj1 M)_ _ To)as C.
split.
- exact(account_witness_mode false sub input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind ltac:(apply Sub;left;left;left;right;right;right;right;right;auto)D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P R Ev Cut).
- destruct(proj1 R)as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
intros a W;destruct(Range a W);pose proof(Fits packet(w2n stop-w2n packet)(Sub _ _(or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
+apply(YjQ x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
+apply(YDq x z a v C);[|exact Ev].
apply(YDG input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.

Theorem Yhpm body(reader:body=getter \/body=pre_getter)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word 64->Prop)en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let reg:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->
evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet) ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len/\YB b len a) ->
Ya en(strlit "addr")key ->Yb5 20 owns key ->reg en ->
reg mid/\forall a,watch a ->memory mid a=memory en a.
Proof.
intros D start reg U P Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Addr Operand Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
refine(proj2(Yer1 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)owns watch Room(Sub _ _(or_intror(conj eq_refl eq_refl)))
(fun a W=>proj2(Range a W))body ltac:(destruct reader as[->| ->];[exact nonce_getter_checked|exact pre_getter_checked]) (fun _=>True)mid val
ltac:(intros;exact I)ltac:(intros;exact I)ltac:(intros;exact I)Me Run Time _ Init I)).
exact(registered_account_read_updates body reader input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val key D U P Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Addr Operand).
Qed.

Theorem Yhpn input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word 64->Prop)en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let reg:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet) ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len/\YB b len a) ->
Ya en(strlit "addr")key ->Yb5 20 owns key ->reg en ->
reg mid/\forall a,watch a ->memory mid a=memory en a.
Proof. apply(Yhpm getter(or_introl eq_refl)). Qed.
End QcGA.

Module QcGB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QOt QcJ QiI QaR QQ QG Qad QJ Qac QU Qbp QaU QT QN Qae.
Open Scope N_scope.


Import QbA4 Qb3H QbG QbR.
Import alignment.
Theorem Yhpo {F}(s t:state 64 F)bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns hp top lo:
let reg:=fun st extra=>Ybs st bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes in
mapped s ->reg s owns ->owns(n2w 88)(w2n bs+80-88) ->Yo s hp ->Yo t top ->
aligned 3 top ->88<=w2n hp ->w2n hp+32<=w2n top<=w2n Yz ->
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
reg t(Yah owns hp top).
Proof.
intros reg M Init Prefix H T Al Base Span L F0 Ix Names Dom Byte Mem.
pose proof(proj1 Init)as(mark&old&fresh&warm&Ptr&A&Max&_).
unfold Yo in Ptr;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp))in H;rewrite H in Ptr;injection Ptr as<-.
 
set(u:=set_memory(fun a=>if w2n a<? lo then memory t a else memory s a)s).
assert(Iu:reg u owns).
{ refine(Yeq1 false s u bs pl rows count bo arr tx log buf ws dir floor packet bytes msg fence first hp hp lo owns Prefix M Init H H A
(conj(N.le_refl _)Max)L F0 Ix(fun _ _=>eq_refl)eq_refl eq_refl _).
intros a Above End;change((if w2n a<? lo then memory t a else memory s a)=memory s a).
destruct(N.ltb_spec(w2n a)lo);[lia|reflexivity]. }
split.
- refine(Y5Y u t bs tx msg fence first hp top owns _ _(proj1 Iu)H T Al ltac:(lia)
(Names _(or_introl eq_refl)) (Names _(or_intror(or_introl eq_refl)))Dom Byte _).
+intros b len[B|[-> ->]];[now left|right;lia].
+intros a End;change(memory t a=(if w2n a<? lo then memory t a else memory s a)).
destruct(N.ltb_spec(w2n a)lo);[reflexivity|now apply Mem].
- exact(proj2(Yeq1 false s t bs pl rows count bo arr tx log buf ws dir floor packet bytes msg fence first hp top lo owns Prefix M Init H T Al
ltac:(lia)L F0 Ix Names Dom Byte Mem)).
Qed.
End QcGB.

Module QcGC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaF Qbq QOt QbQI QbQP QbQQ QcG6 QbQN QY QU QsI QcG3 QcJ QiI QaR QbI Qau Qai QA4 QQ QG QcI Qad QJ Qbw Qag Qac Qab Qaa QaV Qaf Qao QcR QcG4 Qbp QaU QT QN Qap Qae.
Open Scope N_scope.

Import Qjd QcG7 QcGB Q6z QHJ Q2g Qan QiD QbG.
Import alignment.
Section Hash.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s extra:=(Ybs s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Definition Yhpp:=Yhpi entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch/\
forall call site fin hp ptr len value,
reached creation_body entry(Yh guestFn_set_code)call ->
Yhpj entry msg watch call ptr ->reached(Yh guestFn_set_code)call YiD site ->
Yo call hp ->Ya site(strlit "h")hp ->aligned 3 hp ->
Ya site(strlit "code")ptr ->Ya site(strlit "code_len")len ->
FLOOKUP(locals site)(strlit "addr")=FLOOKUP(locals call)(strlit "addr") ->
w2n len<=65536 ->w2n ptr+w2n len<=w2n Yz ->
let top:=Yab hp(n2w 32)in
w2n hp+32<=w2n top ->Yo site top ->
evaluate(YiD,site)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
reg site(Yah owns hp top) ->reg fin(Yah owns hp top) /\forall a,watch a ->memory fin a=memory site a.

Theorem Yhpq start:mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start creation_body entry ->owns(n2w 88)(w2n bs+80-88) ->owns packet bytes ->
w2n YG<=w2n bs ->w2n YG<=floor ->w2n YG<=w2n arr+128 ->
(forall a,watch a ->w2n YG<=w2n a/\w2n a+8<=w2n packet) ->
Yhpp ->Yhpk entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros M Base Root Prefix Owned Bfloor Floor Ifloor Watches(Other&Updates);split;[exact Other|].
intros call fin ptr len value Path Origin Code Len Small Range Run Cut Init.
pose proof(Yn _ _ _ _ _ _ Root Path)as To.
pose proof(path_mapped _ _ _ _ M To)as Mc.
pose proof(proj1 Init)as(hp&os&fs&ws0&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(Fits packet bytes Owned)as Fit.
destruct(Yfsq call fin hp len _ _ _ value Mc Ptr Max Len(Yfst start call M Base To)Run)
as(site&last&Visit&Hash&Size&Names&H&Room&Keys&Dom&Byte&Mem&Exec&Last).
set(top:=Yab hp(n2w 32))in*.
assert(Group:reg site(Yah owns hp top)).
{ refine(Yhpo call site bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns hp top
(w2n YG)Mc Init Prefix Ptr H(Ylo _ _)ltac:(lia)Room Bfloor Floor Ifloor Keys Dom Byte Mem). }
assert(Cut':lower<=clock last)by(pose proof(YaO _ _ _ _ Visit)as T;rewrite Run,Exec in T;cbn[snd]in T;lia).
destruct(Updates call site last hp ptr len value Path Origin Visit Ptr Hash Al
ltac:(unfold Ya;rewrite Names by discriminate;exact Code)Size(Names(strlit "addr")ltac:(discriminate)ltac:(discriminate))
Small Range(proj1 Room)H Exec Cut' Group)as((Gr&Cat) &Keep).
split.
- refine(Yf9 last fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Last(conj _ Cat)).
exact(Yd0 last bs tx msg fence first _ owns(fun b n R=>or_introl R)Gr).
- intros a W;rewrite(f_equal(fun x=>memory x a)Last:memory fin a=memory last a),(Keep a W);apply Mem;pose proof(Watches a W);lia.
Qed.
End Hash.
End QcGC.

Module QcGD.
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
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qar Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 QiC Qb2w QcJ Qb2y QCR QTd Qab Qac QZa Qb3l QVL QiI Qb3m QFr QEP QiX QsI QdA QbG QZ Qae.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Definition commit_rows {F}(s:state 64 F)tx fence:=
storage_before s tx fence/\exists hp,Yo s hp/\YO5 s tx hp.

Import QbKt QdC.
End QcGD.

Module QXM.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qb07 Qeu Qbg Qag QaH Qaa QT Qaf Qab QQ QN QJ Qac.
Local Abbreviation destroy:= (Yh guestFn_destroy_storage).
Local Abbreviation mark:= (Yh guestFn_htab_set).
Local Abbreviation make_key:= (Yh guestFn_sk_make).
Local Abbreviation del:= (Yh guestFn_jdel).

Local Opaque evaluate Yi guestAst arithmetic_reader Yh.
Theorem Yhpr {F}(en t:state 64 F)(P:state 64 F->Prop)ret:
mapped en ->evaluate(destroy,en)=(Some(panSem.Return ret),t) ->
(forall s z,Yl z=Yl s ->P s ->P z) ->
(forall s z,mapped s ->Yy z=Yy s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z) ->
(forall b u v value,(b=mark \/b=make_key \/b=del) ->reached destroy en b u ->
evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v) ->
P en ->P t.
Proof.
intros M Run Lift Same Step Start.
destruct destroy_directory_checks as(Control&Mark&Make&Delete).
assert(Calls:Yxc destroy en P destroy_callee).
{ intros f vs body ls sh Allowed Lookup u v value Visit Eval Inv.
apply(Lift v(Yl v)eq_refl).
pose proof(Lift(Yl u)u eq_refl Inv)as Iu.
unfold destroy_callee in Allowed;repeat rewrite orb_true_iff in Allowed.
destruct Allowed as[[[Pure|W]|W]|W].
- destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_).
exact(Same u v(path_mapped _ _ _ _ M Visit)
(@YbQ F 10 f Pure vs body ls sh Lookup u v _(YP _ _(proj1 M)_ _ Visit)Eval)D B Iu).
- apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup;rewrite Mark in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
exact(Step mark u v value(or_introl eq_refl)Visit Eval Iu).
- apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup;rewrite Make in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
exact(Step make_key u v value(or_intror(or_introl eq_refl))Visit Eval Iu).
- apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup;rewrite Delete in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
exact(Step del u v value(or_intror(or_intror eq_refl))Visit Eval Iu). }
apply(Lift(Yl t)t eq_refl).
exact(YLm destroy en P(proj1 M)(fun _=>false)destroy_callee Calls
ltac:(intros p No;discriminate No)destroy Control en t _(reached_root _ _)Run Logic.I(Lift en(Yl en)eq_refl Start)).
Qed.
End QXM.

Module QcGE.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF Qwm QaA QbG QcW.
Import Qoe QlS QaI Qbj Qfi QbU QgD QqZ ProtectedGlobal Qah.
Import Qar QOK Qyk QaR Qb85 Qb86 Qb87 QB1 Qkk QlP QoX QkI Qez Qtc QkX QbR.
Local Opaque Yi evaluate.
Import QiC QmQ.
Theorem Yhps {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns spec tab ret:
let regular:=Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
Y7 s bs tx msg fence first owns ->Yl8 s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yj s tx(record_offset spec)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
(ret=ValWord(n2w 1) ->forall hp r,Yo s hp ->YaR s tx spec r ->Ybe s hp r ->YCB s r) ->
Y7 t bs tx msg fence first owns/\Yl8 t bs pl rows n bo arr tx log buf cell dir floor packet bytes/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros reg Cover Tables Cat Spec Mut Slot M Arg Run Links.
destruct(Yf2D s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first transaction_fields spec tab ret owns Cover Tables Spec Slot M Arg Run Links)as(After&Words&_).
split;[exact After|split;[|exact Words]].
destruct Tables as(hp&os&fs&ws&Hp&Align&Lim&BsEnd&TxEnd&Fence&Msg&Top&Bs&Ts&Bl&Tr&Warm&Gr&Unique&Bounds).
destruct Cat as(h&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Packet&Gap).
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
assert(OS:os=old).
{ apply(Yvr s hp hp bs _ os old Bl B);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl I)))). }
assert(FS:fs=fresh).
{ apply(Yvr s hp hp tx _ fs fresh Tr T);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))). }
subst os fs;rewrite map_app in Unique;apply NoDup_app_remove_r in Unique.
destruct(Ybl s tx _ _ spec T Spec)as(pre&r&post&Eq&Bind).
assert(R:List.In r fresh)by(rewrite Eq;apply in_or_app;right;now left).
pose proof(in_or_app old fresh r(or_intror R))as I.
pose proof(proj1(proj1 Group r I))as Live.
pose proof Bind as((_&At) &_);rewrite Slot in At;injection At as Addr.
assert(ArgR:Ya s(strlit "t")(Yx r))by(congruence).
destruct(Yf2F s t hp dir parts records zones r index bs tx(old++fresh)(w2n hp)ret M Dir(YeFV _ _ _ _ _ _ _ Dir(N.le_refl _)) (Sep r I)I Name Ready Apart Live ArgR Run)
as(DirT&IxT&NameT&ReadsT).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Fit:w2n tx+72<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(New:YYd t hp(Yx r)(Yau r)(table_stride r)(table_arrays_at r)).
{ destruct(classical_dec(ret=ValWord(n2w 1)))as[Ok|Miss].
- exact(proj1(Yd5u s t hp r ret Live(Links Ok hp r Hp Bind Live)(proj1 M)ArgR Run)).
- pose proof(YaXt s t ret(proj1 M)Run Miss)as E.
destruct Live as(L&W&Wide&Content);apply(Yly s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl Dom Byte).
intros;now rewrite(f_equal(@memory 64 F)E:memory t=memory s). }
assert(GroupT:YcY t hp reg(old++fresh)).
{ assert(E:old++fresh=(old++pre)++r::post)by(rewrite Eq,<-app_assoc;reflexivity).
rewrite E in Unique,Group|-*.
exact(proj1(Yd4v s t hp reg(old++pre)r post Group Unique Dom Byte(YvG s t r hp ret Live(proj1 M)ArgR Run)New)). }
exists hp,parts,records,zones,old,fresh,index.
split;[exact(proj1 DirT)|split;[exact DirT|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply(Words bs 80 a);[apply Cover;left;left;left;auto|exact C]]|exact B].
intros row Irow;apply in_app_or in Irow as[Old|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ Old)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 Fit);[|split;[exact Dom|intros a C;apply(Words tx 72 a);[apply Cover;left;right;auto|exact C]]|exact T].
intros row Irow;unfold tx_rows in Irow;cbn[List.In]in Irow;repeat destruct Irow as[<-|Irow];try contradiction;reflexivity|| (vm_compute;discriminate).
+split;[exact GroupT|split].
*exact(Yf2E s t hp tx old fresh reg r spec ret Group Unique T R Spec Bind Mut Strong(or_intror(conj eq_refl eq_refl))Fit(proj1 M)ArgR Run).
*exact(conj Sep(conj NameT(conj Width(conj Start(conj IxT(conj Apart(conj Scratch(conj Safe(conj Floor(conj Bound(conj Regions(conj Packet Gap)))))))))))).
Qed.
End QcGE.

Module QcGF.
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
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qar Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 QiC Qb2w Qb2y QCR QTd Qab Qac QZa Qb3l QVL QiI Qb3m QFr QEP QiX QsI QdA QbG QZ Qae.

Import QbKt QdC QbKu Qb8N Qb8O QcGE QoX Qazx Qn6 Qbj QcJ Qbp QiD.
Local Abbreviation del:=(Yh guestFn_jdel).
Theorem Yhpt {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec dst key rv:
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
mapped s ->(forall b len,base b len ->owns b len) ->Ybt s log ->YbM bs tx log bo arr floor ->
w2n msg+176<=w2n packet ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->
Yj s tx(record_offset spec)=Word dst ->Yf35 s dst ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->reg s ->
evaluate(del,s)=(Some(panSem.Return rv),t) ->
reg t/\forall b len a,owns b len ->YB b len a ->
~(w2n log<=w2n a<w2n log+YJ) ->memory t a=memory s a.
Proof.
intros base reg M Base(J&Cap) (Before&Bo&Arr&Tx&Floor)Room Spec Mut Slot Linked Tab Key R Run.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Ali&Max&BL&TL&MF&Ff&Fh&_&Ts&_&_&_&_&_&Bounds).
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len B;apply Base;now left).
assert(Tables:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)
by(exact(Yd0 s bs tx msg fence first owns _ Cover(proj1 R))).
destruct(Yecs del s s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first dst key rv M Tables Before ltac:(lia)J Cap Tab Key(reached_root _ _)Run)
as[Early|(en&last&v&At&Del&Frame&_&Arg&_&Fields&_&hp&top&H&Next&Al&Span&Bs&Txs&Acc&Ix&Dom&Byte&Journal)].
- pose proof(f_equal fst Early:memory t=memory s)as Mem;pose proof(f_equal snd Early:globals t=globals s)as Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Fr:table_heap_frame s t h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Ali|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact D|exact B|intros;now rewrite Mem]. }
split;[refine(YgG s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M R(Base _ _(or_intror(conj eq_refl eq_refl)))Room Fr _ _);now rewrite Gl|intros;now rewrite Mem].
- pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as<-.
assert(Older:Yxi s en h log)by(intros a Fit Out;exact(Journal a(or_introl Fit)Out)).
assert(Own:owns log YJ)by(apply Cover;left;left;unfold Ybq;right;right;right;left;right;auto).
assert(Names:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm)by(intros nm[<-|[<-|[<-|[<-|[]]]]];assumption).
pose proof(YerN s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top M R H Next Al Span Before ltac:(lia)ltac:(lia)ltac:(lia)Own Names Dom Byte Older)as Ren.
assert(Fit:record_offset spec+8<=72)by(unfold tx_rows in Spec;cbn[List.In]in Spec;repeat destruct Spec as[<-|Spec];try contradiction;vm_compute;discriminate).
pose proof(eq_trans(Fields _ Fit)Slot)as Field.
pose proof(YfsP s en bs tx msg fence first owns h top spec dst log(proj1 R)H Next(proj1 Span)Own Spec Slot Linked Dom Byte Older)as Link.
destruct(Yhps en last bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns spec dst v Cover(proj1 Ren)(proj2 Ren)
Spec Mut Field(path_mapped _ _ _ _ M At)Arg Del)as(G&C&Words).
+intros _ h0 row H0((_&Sel) &_)Ready;exact(Link _ row H0 ltac:(congruence)Ready).
+split;[exact(Yf9 last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(conj G C))|].
intros b len a O Cell Away;rewrite(f_equal(fun z=>memory z a)Frame:memory t a=memory last a),(Words b len a O Cell).
apply Older;[destruct(Bounds b len O)as(_&_&Hi);destruct Cell;lia|exact Away].
Qed.
End QcGF.

Module Q3x.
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
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcr QZ QaC QgO Qd5 QQ Qab Qbs Qgr Qac QJ QiX QaI QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR Qn6 QkI Qj5 QCE QPU Qhv QyQ QeH Qty QRc Qd5 QlS QcJ.
Theorem Yhpu {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns p len:
mapped s ->Ybs s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes ->
(p=buf/\len=64 \/p=YE bs/\len=52/\w2n p+52<=w2n arr+128) ->
w2n bs+80<=w2n p ->w2n p+len<=w2n tx ->owns p 64 ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n p \/w2n p+len<=w2n a ->memory t a=memory s a) ->
Ybs t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof.
intros M(Tables&hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Packet&IX)Choice Before After Own G Dom Byte Write.
pose proof Tables as(h&os&fs&ws&Ptr&Al&Max&Bl&Tr&Fence&Msg&Top&_).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Stop:Yo t hp)by(unfold Yo;rewrite G;exact H).
assert(Size:len<=64)by(destruct Choice as[[_ ->]|[_[->_]]];lia).
assert(WordFrame:forall b n a,YU b n p len ->YB b n a ->memory t a=memory s a).
{ intros b k a Far[L U];apply Write;destruct Far;[left|right];lia. }
destruct(Yzg s bs tx msg fence first hp owns Tables H)as(os0&fs0&ws0&Block&Tx&Warm&Gr&Recover).
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,YZ r b n ->YB b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;apply(WordFrame b k a);[|exact C].
destruct(proj2(proj1 Gr r I)p 64 b k Own Seg);unfold YU;[right|left];lia. }
assert(BoEq:old=os0).
{ apply(Yhp s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(Yhp s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs/\n=80 \/b=tx/\n=72 \/b=msg/\ n=176) ->YB b n a ->memory t a=memory s a).
{ intros b k a[[-> ->]|[[-> ->]|[-> ->]]] [L U];apply Write;[left|right|right];lia. }
assert(Full:Y7 t bs tx msg fence first owns).
{ apply(Recover t hp Stop Al(conj(N.le_refl _)Max)ltac:(now rewrite G)ltac:(now rewrite G)Dom Byte).
intros a[C|[C|[C|(r&base&k&I&S&C)]]];[apply(FKeep _ _ _(or_introl(conj eq_refl eq_refl))C)|apply(FKeep _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))C)|apply(FKeep _ _ _(or_intror(or_intror(conj eq_refl eq_refl)))C)|exact(RowWords r I base k a S C)]. }
pose proof Regions as(Bs&TxR&Pivot&Buf&Key).
assert(Protected:Ycw parts records zones p len)by(destruct Choice as[(-> & ->)|(-> & -> &_)];assumption).
assert(Dt:YcM t hp dir parts records zones).
{ destruct Protected as(Cover&Rows&Zones);pose proof Dir as(_&_&_&_&_&C).
eapply(Ypj s t hp hp dir parts parts records zones Dir M Dom Byte Stop(N.le_refl _) (or_introl eq_refl)ltac:(now rewrite G)).
intros b k Piece a W;exact(WordFrame b k a(YBW s hp dir parts records zones p len C Cover Rows Zones b k Piece)W). }
assert(Move:forall r,YaB s hp r ->(forall b k a,YZ r b k ->YB b k a ->memory t a=memory s a) ->YaB t hp r).
{ intros r(Base&W&Wide&Live)Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(YfF s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte Kept). }
assert(Ix:YaB t hp index).
{ apply(Move index Ready);intros b k a S W;apply(WordFrame b k a);[|exact W].
destruct Choice as[(-> & ->)|(-> & -> &E)].
- destruct(Scratch buf 64 b k(conj eq_refl eq_refl)S);[right|left];lia.
- right;pose proof(Yda s hp index b k Ready S);lia. }
split;[exact Full|exists hp,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
- eapply YkD;[exact Group|reflexivity|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _(or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _(or_introl I)))].
destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply(FKeep tx 72 _(or_intror(or_introl(conj eq_refl eq_refl)))).
unfold YB;assert(i+8<=72)by(cbn in Off;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- now rewrite G.
Qed.
End Q3x.

Module QXE.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qb06 QbLb Qck QT QU QQ QN QJ Qaa Qaf QbG Qaq Qab QVL QgG Qaz QaA QaR QcJ QiC Qar QaQ QaW QY QaH QZ Qb2 Qa5 QaO QgZ Qae.
Open Scope N_scope.
Local Abbreviation destroy:= (Yh guestFn_destroy_storage).
Local Abbreviation mark:= (Yh guestFn_htab_set).

Lemma reached_mark_key {F}(en s:state 64 F)key:
code en=Yi ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->
w2n key+52<=dimword 64 ->reached destroy en mark s ->Ya s(strlit "key")key.
Proof.
intros M Buf Fit At.
destruct ProofBatch0074.Qb06.storage_clear_set_checked as(Decl&Parents&Root&Off&Mark&_).
destruct(Yf8 ProofBatch0074.Qb06.YedD(fun _=>false)ProofBatch0074.Qb06.is_set
Decl Parents destroy en s mark M Root Off At Mark)
as(p&u&Path&_& [No|(f&args&ls&rt&Tag&Called&Entry& ->)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f.
exact(YfuV en u p args key ls rt M Buf Fit Path Called Entry).
Qed.

Theorem Yhpv {F}(en s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:
let key:=YE bs in
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
mapped en ->(forall b len,base b len ->owns b len) ->
FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->
reached destroy en mark s ->reg s ->evaluate(mark,s)=(Some(panSem.Return ret),t) ->
reg t/\forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros key base reg M Cover Name At Init Run.
assert(Own:owns key 64)by(apply Cover;left;left;apply QgG.active_key_region).
pose proof(proj1 Init)as(h&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&Ts&_&_&_&_&_&Bounds).
destruct(Bounds key 64 Own)as(_&_&Hi).
assert(Fit:w2n key+52<=dimword 64)by(pose proof(w2n_lt h);lia).
destruct(Y0H en s tx(proj1 M)At Ts)as(dst&k&_&Cell&T&K&V).
pose proof(reached_mark_key en s key(proj1 M)Name Fit At)as Key.
set(spec:=Build_record_table 24 52 56 32).
apply(Yer6 false s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop spec dst key(n2w 1)ret owns Cover(path_mapped _ _ _ _ M At)Init).
- unfold tx_rows;cbn[List.In];tauto.
- change(List.In 24[8;24;40;56]);cbn;auto.
- exact Cell.
- exact Fit.
- assert(Al:aligned 3 key)by(apply aligned_align).
apply aligned_iff in Al;change(w2n key mod 8=0)in Al.
intros a(j&J& ->);change(j<52)in J;exists key,64;split;[exact Own|].
unfold YB;rewrite(Yns key 52 j Fit J).
pose proof(N.div_mod(w2n key)8 ltac:(discriminate)).
pose proof(N.div_mod(w2n key+j)8 ltac:(discriminate)).
pose proof(N.mod_lt(w2n key+j)8 ltac:(discriminate));lia.
- exact T.
- exact Key.
- exact V.
- exact Run.
Qed.
End QXE.

Module QcGG.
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
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qar Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 QiC Qb2w QcJ Qb2y QCR QTd Qab Qac QZa Qb3l QVL QiI Qb3m QFr QEP QiX QsI QdA QbG QZ Qae.
Import panLang.
Import QYg Qbg Qeu QB9 QVj Qag Qbp QZ.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import QbKv Qb8N QJ5 QdC QaV.
Open Scope N_scope.

Import QXM QcGF Q3x QXE QgG QgZ QSg QdI Qbc.
Local Abbreviation mark:=(Yh guestFn_htab_set).
Local Abbreviation make_key:=(Yh guestFn_sk_make).
Local Abbreviation del:=(Yh guestFn_jdel).
Theorem Yhpw {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word64->Prop)ret:
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
let key:=YE bs in
mapped en ->(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
(forall a,watch a ->exists b len,owns b len/\YB b len a) ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+YJ)) ->
(forall a,watch a ->w2n a+8<=w2n key \/w2n key+52<=w2n a) ->
Ybt en log ->YbM bs tx log bo arr floor ->
FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->w2n key+52<=w2n arr+128 ->
(forall u v value tab,reached clear_storage en del u ->Yj u tx 32=Word tab ->
reg u ->evaluate(del,u)=(Some(panSem.Return value),v) ->lower<=clock v ->Yf35 u tab) ->
reg en ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
reg t/\forall a,watch a ->memory t a=memory en a.
Proof.
intros base reg key Map Base Room Cover Away Scratch(J&Cap)Geo Buf End Links Init Run Cut.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(OwnTx:owns tx 72)by(apply Base;left;left;right;auto).
assert(OwnKey:owns key 64)by(apply Base;left;left;apply QgG.active_key_region).
pose proof Geo as(Lo&Hi&Arr&Tx&Floor).
pose proof(proj1 Init)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
assert(Fit:w2n(tx+n2w 32)%w=w2n tx+32)by(rewrite Yq by(pose proof(w2n_lt h);lia);reflexivity).
assert(Low:w2n bs+80<=w2n key)by(apply YlF;lia).
set(seen:=fun a=>watch a \/a=(tx+n2w 32)%w).
assert(Saved:forall a,seen a ->exists b len,owns b len/\YB b len a).
{ intros a[W| ->];[exact(Cover a W)|exists tx,72;split;[exact OwnTx|unfold YB;lia]]. }
assert(Outside:forall a,seen a ->~(w2n log<=w2n a<w2n log+YJ))by(intros a[W| ->];[exact(Away a W)|lia]).
set(P:=fun s:state 64 F=>reg s/\forall a,seen a ->memory s a=memory en a).
enough(Result:P t)by(exact(conj(proj1 Result)(fun a W=>proj2 Result a(or_introl W)))).
refine(Yhpr en t P ret Map Run _ _ _(conj Init(fun _ _=>eq_refl))).
- intros s z E(R&W);split;[exact(Yf9 s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun st=>memory st a)E)(W a A)).
- intros s z Ms Data Dom Byte(R&W).
clear h os fs ws0 Ptr Max BL TL MF Ff Fh.
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(YgG s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
intros a Wa;rewrite Mem;exact(W a Wa).
- intros b u v value Kind At Eval(R&W).
pose proof(path_mapped _ _ _ _ Map At)as Mu.
pose proof(Ym3 en u clear_storage b(or_intror(or_introl eq_refl))Code At)as Bind.
destruct Kind as[->|[->| ->]].
+destruct(Yhpv en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval)as(Rt&Cells).
split;[exact Rt|intros a Wa;destruct(Saved a Wa)as(bb&len&O&C);exact(eq_trans(Cells bb len a O C)(W a Wa))].
+assert(KeyName:FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord key))by(rewrite Bind;[exact Buf|cbn[transfer_table_bindings List.map List.In];tauto]).
destruct(Yjp u v key value(proj1 Mu)KeyName ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&Cells).
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);split.
*exact(Yhpu u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns key 52 Mu R
(or_intror(conj eq_refl(conj eq_refl End)))Low ltac:(lia)OwnKey G D B Cells).
*intros a Wa;rewrite(Cells a);[exact(W a Wa)|destruct Wa as[Wa| ->];[exact(Scratch a Wa)|right;lia]].
+destruct(YW7 en u tx Code At Ts)as(tab&arg&_&Slot&Tab&Arg).
assert(Field:Yj u tx 32=Word tab)by(unfold Yj;rewrite(W _(or_intror eq_refl));exact Slot).
assert(Names:Ybt u log)by(split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
pose proof(YaO _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
set(spec:=Build_record_table 32 20 24 8).
destruct(Yhpt u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec tab arg value Mu Base Names Geo Room
ltac:(unfold tx_rows,spec;cbn[List.In];tauto)ltac:(vm_compute;intuition discriminate)Field
(Links u v value tab At Field R Eval ltac:(lia))Tab Arg R Eval)as(Rt&Cells).
split;[exact Rt|intros a Wa;destruct(Saved a Wa)as(bb&len&O&C);exact(eq_trans(Cells bb len a O C(Outside a Wa))(W a Wa))].
Qed.
End QcGG.

Module QcGH.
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
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qar Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 QiC Qb2w QcJ Qb2y QCR QTd Qab Qac QZa Qb3l QVL QiI Qb3m QFr QEP QiX QsI QdA QbG QZ Qae.
Import panLang.
Import QYg Qbg Qeu QB9 QVj Qag Qbp QZ.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import QbKv Qb8N QJ5 QdC QaV.
Open Scope N_scope.

Import QcGE Qb8O QiD QaxY Qaap QdT QfF Qjd.
Local Abbreviation undo:=(Yh guestFn_state_restore).
Local Abbreviation insert:=(Yh guestFn_htab_set).
Local Abbreviation del:=(Yh guestFn_htab_del).
Local Example undo_control:checked_frame_control Yd5S YeMr undo=true.
Proof. reflexivity. Qed.
Local Opaque evaluate Yi guestAst Yh.
Section Replay.
Context {F:Type}(en:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word64)(floor:N)(msg fence first packet stop:word64)
(owns:word64->N->Prop)(watch:word64->Prop).
Let bytes:=w2n stop-w2n packet.
Let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Local Abbreviation reg s:=(Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition Yhpx(body:prog 64)(u:state 64 F):=
exists spec tab,List.In spec tx_rows/\~List.In(record_offset spec)[8;24;40;56] /\
Yj u tx(record_offset spec)=Word tab/\Ya u(strlit "t")tab/\Yf35 u tab/\
(body=insert ->exists key value(wide:word64->N->Prop),Ya u(strlit "key")key/\Ya u(strlit "value")value/\
(forall b len,owns b len ->wide b len) /\Y7 u bs tx msg fence first wide/\Yb5(record_key_size spec)wide key).
Definition Yhpy:=forall body u v val,(body=insert \/body=del) ->reached undo en body u ->
reg u ->evaluate(body,u)=(Some(panSem.Return val),v) ->lower<=clock v ->
Yhpx body u \/ (reg v/\forall a,watch a ->memory v a=memory u a).
Theorem Yhpz t ret:
mapped en ->(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
(forall a,watch a ->exists b len,owns b len/\YB b len a) ->
Yhpy ->reg en ->evaluate(undo,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
reg t/\forall a,watch a ->memory t a=memory en a.
Proof.
intros M Base Room Cover Sites Init Run Cut.
set(P:=fun u:state 64 F=>reg u/\forall a,watch a ->memory u a=memory en a).
assert(Lift:forall s z,Yl z=Yl s ->P s ->P z).
{ intros s z E(R&W);split;[exact(Yf9 s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun st=>memory st a)E)(W a A)). }
assert(Calls:Yxc undo en P YeMr).
{ intros f vs body ls rt Name L u v val At Ev Iu.
assert(Which:body=insert \/body=del).
{ unfold YeMr in Name;apply Bool.orb_true_iff in Name as[N|N];apply bool_decide_spec in N;subst f.
- lookup_merge_table_body L(Yh guestFn_htab_set);auto.
- lookup_merge_table_body L(Yh guestFn_htab_del);auto. }
destruct(Lift(Yl u)u eq_refl Iu)as(R&W).
apply(Lift v(Yl v)eq_refl).
pose proof(YaO _ _ _ _ At)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
destruct(Sites body u v val Which At R Ev ltac:(lia))as[Operand|(Rv&Cells)].
2:{ exact(conj Rv(fun a A=>eq_trans(Cells a A)(W a A))). }
destruct Operand as(spec&tab&S&Mut&Slot&Tab&Links&Values).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct Which as[->| ->].
- destruct(Values eq_refl)as(key&value&wide&K&V&Inc&Group&Fit&Words).
destruct(Yf38 false u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop spec tab key value val wide
(fun b len B=>Inc _ _(Base _ _ B))Mu(conj Group(proj2 R))S Mut Links Slot Fit Words Tab K V Ev)
as(_& (Gw&C) &Cells).
split;[exact(conj(Yd0 v bs tx msg fence first wide owns Inc Gw)C)|].
intros a A;destruct(Cover a A)as(b&len&O&FitW);exact(eq_trans(Cells b len a(Inc _ _ O)FitW)(W a A)).
- destruct(Yhps u v bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns spec tab val
(fun b len B=>Base _ _(or_introl B)) (proj1 R)(proj2 R)S Mut Slot Mu Tab Ev)as(G&C&Cells).
+intros _ h row H((_&Field) &_)Ready;exact(Links _ row H ltac:(congruence)Ready).
+split;[exact(conj G C)|]. intros a A;destruct(Cover a A)as(b&len&O&FitW);exact(eq_trans(Cells b len a O FitW)(W a A)). }
assert(Assign:forall p,Yd5S p=true ->YFp undo en P p).
{ intros p Is;destruct p;try discriminate Is;destruct v;try discriminate Is;apply bool_decide_spec in Is;subst.
intros u v r At Ev Good Iu;destruct(Lift(Yl u)u eq_refl Iu)as(R&W).
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
rewrite evaluate_eqn in Ev;cbn[evaluate_body]in Ev.
destruct(eval u e);try destruct(is_valid_value _ _ _ _);injection Ev as<- <-;try exact Iu.
apply(Lift _(Yl _)eq_refl);split;[|exact W].
eapply YgG with(hp:=h)(top:=h);[exact Mu|exact R|apply Base;right;auto|exact Room| | |].
- constructor;try reflexivity;[exact Ptr|exact Ptr|exact Al|exact(conj(N.le_refl _)Max)].
- reflexivity.
- reflexivity. }
apply(Lift(Yl t)t eq_refl).
exact(YLm undo en P(proj1 M)Yd5S YeMr Calls Assign undo undo_control en t _(reached_root _ _)Run Logic.I(Lift en(Yl en)eq_refl(conj Init(fun _ _=>eq_refl)))).
Qed.
End Replay.
End QcGH.

Module QcGI.
Import QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaF Qbq QOt QbQI QbQP QbQQ QcG6 QbQN QY QU QsI QcG3 QcJ QiI QaR QbI Qau Qai QA4 QQ QG QcI Qad QJ Qbw Qag Qac Qab Qaa QaV Qaf Qao QcR QcG4 Qbp QaU QT QN Qap Qae.
Open Scope N_scope.

Import Qjd QcG7 QcGB Q6z QHJ Q2g Qan QiD QbG.
Import alignment.
Import QYR QaQ QcGC QcGD QbLC QaW Qb8N QbKv QVL Qar QdC QaC QdA Qb2 QaA Qaq Qab QcGG Qaz Qca QcGH QadN QdW QGX Qam.
Section Writers.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop)(watch:word 64->Prop).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation reg s extra:=(Ybs s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Definition Y4N:=Build_record_table 48 32 32 8.
Local Abbreviation undo:=(Yh guestFn_state_restore).
Definition Yhq0:=forall q args s ls rt rv z,
reached creation_body entry q s ->YN q(strlit "state_restore")args ->
QJ.entry_call s(strlit "state_restore")args undo ls rt ->
let call:=set_locals ls(dec_clock s)in evaluate(undo,call)=(Some(panSem.Return rv),z) ->lower<=clock z ->
reg call owns ->FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->
Yhpy call lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch.
Theorem Yhq1:mapped entry ->
(forall b n,Yah(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->
w2n msg+176<=w2n packet ->(forall a,watch a ->exists b n,owns b n/\YB b n a) ->
Yhq0 ->
forall q args s body ls rt r z,reached creation_body entry q s ->YN q(strlit "state_restore")args ->
QJ.entry_call s(strlit "state_restore")args body ls rt ->
let call:=set_locals ls(dec_clock s)in evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
reg call owns ->reg z owns/\forall a,watch a ->memory z a=memory call a.
Proof.
intros M Base Room Covered Replay.
intros q args s body ls rt r z At Here Enter call Ev Flow Time R.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(undo,One)))by(vm_compute;reflexivity).
destruct(YcF s z _ _ _ _ _ _(proj1 Ms)restore_quiet Enter Ev Flow)as(rv& ->).
pose proof Enter as(vs&Args&Lookup&Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lookup)as ->.
destruct(classical_dec(FLOOKUP(locals call)(strlit "snap")=FLOOKUP(globals call)(strlit "journal_n")))as[Eq|Ne].
- pose proof(YdE7 call z rv Eq Ev)as ->.
exact(conj(Yf9 call(empty_locals call)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R)(fun _ _=>eq_refl)).
- exact(Yhpz call lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch z rv
Ms Base Room Covered(Replay q args s ls rt rv z At Here Enter Ev Time R Ne)R Ev Time).
Qed.

Definition Yhq2(process:Prop):=
(process/\Yhq0) /\
forall call site hash ptr len,
reached creation_body entry(Yh guestFn_set_code)call ->
Yhpj entry msg watch call ptr ->reached(Yh guestFn_set_code)call YiD site ->
Yo call hash ->Ya site(strlit "h")hash ->aligned 3 hash ->
Ya site(strlit "code")ptr ->Ya site(strlit "code_len")len ->
FLOOKUP(locals site)(strlit "addr")=FLOOKUP(locals call)(strlit "addr") ->
w2n len<=65536 ->w2n ptr+w2n len<=w2n Yz ->
let top:=Yab hash(n2w 32)in let wide:=Yah owns hash top in
w2n hash+32<=w2n top ->Yo site top ->
(forall x fin v tab desc,reached YiD site(Yh guestFn_jset)x ->
Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->
Yj x tx 48=Word tab ->reg x wide ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),fin) ->
lower<=clock fin ->Yf35 x tab) /\
(forall x fin v key,reached YiD site(Yh guestFn_modify_state_commit)x ->
Ya x(strlit "addr")key ->Yb5 20 wide key ->
reg x wide ->evaluate(Yh guestFn_modify_state_commit,x)=(Some(panSem.Return v),fin) ->lower<=clock fin ->
(forall u z value tab,reached(Yh guestFn_modify_state_commit)x(Yh guestFn_jset)u ->
Yj u tx 16=Word tab ->reg u wide ->evaluate(Yh guestFn_jset,u)=(Some(panSem.Return value),z) ->
lower<=clock z ->Yf35 u tab) /\
(forall u z value,reached(Yh guestFn_modify_state_commit)x(Yh guestFn_destroy_storage)u ->
reg u wide ->evaluate(Yh guestFn_destroy_storage,u)=(Some(panSem.Return value),z) ->
lower<=clock z ->
forall d last rv tab,reached(Yh guestFn_destroy_storage)u(Yh guestFn_jdel)d ->
Yj d tx 32=Word tab ->reg d wide ->evaluate(Yh guestFn_jdel,d)=(Some(panSem.Return rv),last) ->
lower<=clock last ->Yf35 d tab)).

Definition Yhq3:=Yhq2
(Yhpg entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).

Theorem Yhq4:mapped entry ->
(forall b n,Yah(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->
Ybt entry log ->YbM bs tx log bo arr floor ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall a,watch a ->exists b n,owns b n/\YB b n a) ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+YJ)) ->
(forall(extra:word 64->N->Prop)x fin key v,(forall b n,owns b n ->extra b n) ->
reached creation_body entry(Yh guestFn_get_account)x ->Ya x(strlit "addr")key ->
Yb5 20 extra key ->reg x extra ->evaluate(Yh guestFn_get_account,x)=(Some(panSem.Return v),fin) ->
lower<=clock fin ->reg fin extra/\forall a,watch a ->memory fin a=memory x a) ->
(forall u,reached creation_body entry(Yh guestFn_destroy_storage)u ->installed_key_address u) ->
w2n(YE bs)+52<=w2n arr+128 ->
(forall a,watch a ->w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->
watch(msg+n2w 32)%w ->(exists key,Yj entry msg 32=Word key/\Yb5 20 owns key) ->
Yhq3 ->Yhpp entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros M Base J Geo Room Before Covered Away Getter KeyAt KeyEnd Scratch WatchMsg(key&AtEntry&OwnedKey) ((Process&Replay) &Writers);split.
{ split;[exact Process|].
exact(Yhq1 M Base Room Covered Replay). }
intros call site fin hash ptr len value At Origin Path H Hash Al Code Len Addr Small Bound top Fit Hp Exec End Init.
set(wide:=Yah owns hash top).
set(P:=fun x:state 64 F=>reg x wide/\forall a,watch a ->memory x a=memory site a).
assert(Ms:mapped site)by exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At Path)).
assert(Owned:wide packet bytes)by(left;apply Base;right;auto).
destruct(Writers call site hash ptr len At Origin Path H Hash Al Code Len Addr Small Bound Fit Hp)as(Strong&Account).
assert(Address:Ya call(strlit "addr")key).
{ destruct Origin as(finish&install&last&rv&_&_&_&_&_& (m&k&AtInstall&Address&Field) &Message&FloorMsg&Keep).
unfold Ya in AtInstall,Message;rewrite Message in AtInstall;injection AtInstall as<-.
specialize(Field ltac:(rewrite Yq by(pose proof(w2n_lt ptr);lia);lia)).
unfold Yj in AtEntry,Field;rewrite(Keep _ WatchMsg),AtEntry in Field;injection Field as<-;exact Address. }
assert(Query:Yb5 20 wide key).
{ destruct OwnedKey as(BoundKey&Words);split;[exact BoundKey|].
intros a Read;destruct(Words a Read)as(b&n&O&FitW);exists b,n;exact(conj(or_introl O)FitW). }
refine(Yfsm site P tx ptr len hash Ms _ _ _ _ _ fin value _ Hash Code Len Exec(conj Init(fun _ _=>eq_refl))).
- intros x y E(R&W);split;[exact(Yf9 x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)).
- intros x(((hp&os&fs&ws0&Ptr&Ali&Max&_) &_) &_);exists hp;auto.
- intros x y hp next Mx Frame Keys(R&W);split.
+refine(YgG x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next Mx R Owned Room Frame _ _);apply Keys;cbn;tauto.
+pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as Same;injection Same as<-.
intros a K;rewrite(table_older_words _ _ _ _ Frame);[exact(W a K)|pose proof(Fits packet bytes Owned);pose proof(Before a K);lia].
- intros x out v tab desc Visit Tab Key Val Slot(R&Prev)Run.
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Visit))as To.
pose proof(YaO _ _ _ _ Visit)as T;rewrite Exec,Run in T;cbn[snd]in T.
assert(S:Yf35 x tab)by exact(Strong x out v tab desc Visit Tab Key Val Slot R Run ltac:(lia)).
assert(Q:Yb5 32 wide hash).
{ split;[pose proof(w2n_lt top);lia|intros a W;exists hash,(w2n top-w2n hash);split;[right;auto|]].
apply(YXV hash top hash 32 Al(Ylo _ _) (N.le_refl _)Fit a W). }
pose proof(Ymb creation_body entry _ x log(proj1 M)ltac:(split;reflexivity)To J)as Names.
destruct(YfsQ x out bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide Y4N tab hash desc v
(path_mapped _ _ _ _ M To) (fun b n B=>or_introl(Base b n B))Names Geo ltac:(unfold tx_rows,Y4N;cbn[List.In];tauto)
ltac:(unfold Y4N;cbn;lia)Slot ltac:(vm_compute;intuition discriminate)S Q Tab Key Val R Run)as(Rt&Cells).
split;[exact Rt|intros a K;destruct(Covered a K)as(b&n&O&Cell);exact(eq_trans(Cells b n a(or_introl O)Cell(Away a K))(Prev a K))].
- intros b x out v Kind Visit K(R&Prev)Run;pose proof(YaO _ _ _ _ Visit)as T;rewrite Exec,Run in T;cbn[snd]in T.
assert(Name:Ya x(strlit "addr")key)by(apply K;unfold Ya;rewrite Addr;exact Address).
assert(Keep:reg out wide/\forall a,watch a ->memory out a=memory x a).
{ destruct Kind as[->| ->].
- exact(Getter wide x out key v(fun b n O=>or_introl O)
(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Visit))Name Query R Run ltac:(lia)).
- destruct(Account x out v key Visit Name Query R Run ltac:(lia))as(Ln&Clear).
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Visit))as To.
pose proof(Ymb creation_body entry _ x log(proj1 M)ltac:(split;reflexivity)To J)as Names.
refine(YhjY x out lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide watch key v
(path_mapped _ _ _ _ M To)Name Query(fun b n B=>or_introl(Base b n B))Room _ Away Names Geo Ln _ R Run ltac:(lia)).
+intros a W;destruct(Covered a W)as(b&n&O&FitW);exists b,n;exact(conj(or_introl O)FitW).
+intros u z rv ClearAt Ru ClearRun ClearTime.
pose proof(Yn _ _ _ _ _ _ To ClearAt)as AtU.
destruct(KeyAt u AtU)as(bs0&Bs0&Buf0).
pose proof(proj1 Ru)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&Bs&_).
rewrite Bs in Bs0;injection Bs0 as<-.
pose proof(Ymb creation_body entry _ u log(proj1 M)ltac:(split;reflexivity)AtU J)as Ju.
refine(Yhpw u z lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide watch rv
(path_mapped _ _ _ _ M AtU) (fun b n B=>or_introl(Base b n B))Room _ Away Scratch Ju Geo Buf0 KeyEnd
(Clear u z rv ClearAt Ru ClearRun ClearTime)Ru ClearRun ClearTime).
intros a W;destruct(Covered a W)as(b&n&O&FitW);exists b,n;exact(conj(or_introl O)FitW). }
exact(conj(proj1 Keep)(fun a W=>eq_trans(proj2 Keep a W)(Prev a W))).
- destruct(proj1 Init)as(h&os&fs&ws0&_&_&_&_&_&_&_&_&_&Ts&_);exact Ts.
Qed.
End Writers.
End QcGI.

Module QcGJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QcG6 QcJ QaR QY QsI QQ QG QcI Qdn QaN QJ Qag Qac Qab Qaa Qaf Qbp QU Qad QbQN QN QT Qae QcG1 Qjd Qb3A.
Open Scope N_scope.
Section Prefix.
Context {F:Type}(entry:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Theorem Yhq5(s:state 64 F)(Q:state 64 F->Prop):
mapped entry ->Ya entry(strlit "msg")msg ->storage_before entry tx fence ->
caller_path(Yn0(strlit "process_message"))Ye1 s creation_body entry ->
lower<=clock s ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall x y,Yl y=Yl x ->Q x ->Q y) ->
(forall(u z:state 64 F),mapped u ->Yy u=Yy entry ->memaddrs u=memaddrs entry ->be u=be entry ->
(forall key,Yj entry msg 32=Word key ->Ya u(strlit "target")key) ->
evaluate(Yts(strlit "mark_account_created")[Var Local(strlit "target")],u)=(None,z) ->
reg u ->Yhpb z bs tx msg fence first owns/\reg z) ->
Yhpd entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch Q ->
reg entry ->Q s.
Proof.
intros M Msg Storage Path Time Owned Room Before Frame Mark Nonce Init.
destruct(YhpR entry s msg tx fence M Msg Storage Path)as(z&AtZ&Rest&Data&Dom&Byte&Named).
destruct(Qjd.YvB creation_body entry _ Ye1 s _ _ z AtZ Rest eq_refl)as(marked&Execute&After&AtMark).
pose proof(proj1 Init)as(h&os&fs&ws0&Ptr&Al&Max&_).
pose proof(f_equal fst Data:memory z=memory entry)as Mem.
pose proof(f_equal snd Data:globals z=globals entry)as Gl.
assert(Fr:table_heap_frame entry z h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|
now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a _;now rewrite Mem]. }
pose proof(YgG entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M Init Owned Room Fr
ltac:(now rewrite Gl)ltac:(now rewrite Gl))as Rz.
destruct(Mark z marked(path_mapped _ _ _ _ M AtZ)Data Dom Byte Named Execute Rz)as(Key&Reg).
destruct(Qjd.YvB creation_body entry _ Ye1 s _ Ye1 marked AtMark After eq_refl)as(charged&Inc&EndPath&_).
pose proof(Qb3A.YUS _ _ _ _ EndPath eq_refl)as Same;subst charged.
pose proof(reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))as AtNonce.
exact(proj1(Yhpe entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
marked s Q Frame(path_mapped _ _ _ _ M AtMark)AtNonce Time Key Reg Owned Room Before Nonce Inc)).
Qed.
Lemma Yhq6(Q:state 64 F->Prop):
Yhpd entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch Q ->
Yhpc entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros Calls en fin v key extra wide NAt Ev Cut Addr Query R Cold.
destruct(Calls en fin v key extra NAt Ev Cut Addr Query R Cold)as(Read&Commit).
split;[exact Read|intros u z rv Reach Arg Reg Rows Ret;exact(proj2(Commit u z rv Reach Arg Reg Rows Ret))].
Qed.
End Prefix.
End QcGJ.

Module QcGK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QsI QCR Qb33 QTd QVL QcJ QaR QiD QiI QaA Qaq QaW QaQ Qas QcF Qbt Qay Qeb QaB QaH Qaw Qb3j QT QN QG QQ Qab Qac Qaf QU Qar QbG QY QZ Qad QcG1 QNS QjV QbQN QcG2 QbJ Qu1 QJ Qag.
Import extra.
Open Scope N_scope.
Theorem Yhq7 {F}(en s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns:
let regular:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun u=>Ybs u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
(forall b len,regular b len ->owns b len) ->mapped s ->reg s ->
Yhp8 en bs tx msg fence first owns ->Yy s=Yy en ->memaddrs s=memaddrs en ->be s=be en ->
(forall key,Yj en msg 32=Word key ->Ya s(strlit "target")key) ->
evaluate(Yts(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->
(Yu6 en tx fence ->Yu6 t tx fence) /\
(exists key,Ya t(strlit "target")key/\Yj t msg 32=Word key) /\Yhp8 t bs tx msg fence first owns/\reg t/\forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros regular reg Base M R Key Data Dom Byte Named Ev.
pose proof(YhpC en s bs tx msg fence first owns Data Dom Byte Key)as K.
destruct K as(key&extra&Field&Gr&Operand).
assert(LocalKey:Ya s(strlit "target")key).
{ apply Named;unfold Yj in*;now rewrite(f_equal fst Data:memory s=memory en)in Field. }
destruct(Y5L s t _ _ Ev)as(pc&ls&sh&v&fin& (args&Actual&Lookup&Tick) &Execute&Shape& ->).
assert(Fn:FLOOKUP Yi(strlit "mark_account_created")=Some([(strlit "addr",One)],(Yh guestFn_mark_account_created,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Lookup;destruct(Yd1 _ _ _ _ _ _ _ _ Fn Lookup)as(w& -> &Addr& ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold Ya in LocalKey;rewrite LocalKey in Actual;injection Actual as<-.
set(call:=set_locals ls(dec_clock s))in*.
assert(Reg:reg call)by(exact(Yf9 s call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R)).
set(wide:=fun b len=>owns b len \/extra b len).
assert(Group:Y7 call bs tx msg fence first wide).
{ pose proof Gr as(h&os&fs&ws0&Ptr&A&Max&_).
exact(YFz s call bs tx msg fence first h h _ Gr Ptr Ptr A
(conj(N.le_refl _)Max)eq_refl eq_refl eq_refl eq_refl(fun a _=>eq_refl)). }
assert(KR:YerF call bs tx msg fence first wide).
{ exists key,(fun _ _=>False);split;[exact Addr|split].
- exact(Yd0 call bs tx msg fence first wide(fun b len=>wide b len \/False)ltac:(intros b len[B|[]];exact B)Group).
- destruct Operand as(Fit&Words);split;[exact Fit|intros a W;destruct(Words a W)as(b&len&O&C);exists b,len;exact(conj(or_introl O)C)]. }
destruct(YhpS call fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide v
(fun b len O=>or_introl(Base b len O))M(conj Group(proj2 Reg))KR Execute)as(Account&Final&Keep).
set(out:=set_locals(locals s)fin).
pose proof(Yf9 fin out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Final)as(G&C).
pose proof Group as(h&os&fs&ws0&Ptr&_&_&_&_&Fm&Mf&_).
assert(FinalCell:Yj out msg 32=Word key).
{ unfold Yj;change(memory fin(msg+n2w 32)%w=Word key);rewrite(Keep fence(w2n first-w2n fence));[exact Field|left;apply Base;left;right;auto|].
unfold YB;rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
split.
{ intro Old;change(Yu6 fin tx fence);apply Account.
pose proof(f_equal fst Data:memory s=memory en)as Mem.
pose proof(f_equal snd Data:globals s=globals en)as Globals.
change(Yu6 s tx fence);destruct Old as(Storage&Row);split.
- apply(YC3 en s tx fence Storage Dom);[now rewrite Globals|intros;now rewrite Mem].
- apply(YUo en s tx fence Row Dom Byte);[unfold Yj;now rewrite Mem|intros;now rewrite Mem]. }
split;[exists key;exact(conj LocalKey FinalCell)|split;[exists key,extra;exact(conj FinalCell(conj G Operand))|]].
split;[exact(conj(Yd0 out bs tx msg fence first wide owns(fun b len R=>or_introl R)G)C)|].
intros b len a O H;exact(Keep b len a(or_introl O)H).
Qed.
End QcGK.

Module QcGL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIe Qd1 Qwb QoR Qaa QhB QmT Qa0 Qh0 Qep QLZ Qpk QwR Qak Q74 Qrb Qah Qe6 QaZ Qcx QaU QAM QmO QcJ QiI QaR Qbp Qad Qae QaV Q5Z Qb5Q Qb5o Qye Qb5n Qc4 Qdh QaD Qb5p Qb5u Qb5r Qb4B Qoy Qf4.
Theorem Yhq8 {F}(s t:state 64 F)rv k
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes
(owns:word 64->N->Prop)(watch:word 64->Prop):
mapped s ->YAj s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->
source_work YI driver s=Some k ->
Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
k<=99+YexS/\Ybs t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\forall a,watch a ->memory t a=memory s a.
Proof.
intros M Ready Owned Room Before Run Work R.
set(P:=fun x:state 64 F=>Ybs x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\forall a,watch a ->memory x a=memory s a).
change(k<=99+YexS/\P t).
apply(Yexa s t rv k P M Ready Run Work).
- intros x y E(Rx&W);split;[exact(Yf9 x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Rx)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)).
- intros x y Mx Root(Rx&W).
destruct(Yesu bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch x y Mx Owned Room Root Rx)as(Ry&Words).
exact(conj Ry(fun a A=>eq_trans(Words a A)(W a A))).
- intros en last err v Eq Arg Body(Re&W).
destruct Ready as(ev&rec&w&Ev&Fr&Low&Emp&Cur&Gap&Rest).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Eq;exact M).
assert(A:YF en ev)by(change(YF(Yl en)ev);rewrite Eq;exact Ev).
assert(Em:Ybh en)by(change(Ybh(Yl en));rewrite Eq;exact Emp).
assert(Cr:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal(@globals _ _)Eq:globals en=globals s);exact Cur).
destruct(Ytt en last ev rec err v Me Em A Fr Cr Low Gap Arg Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
pose proof(proj1 Re)as(hp&os&fs&warm&Ptr&Al&Max&_);change(w2n hp<=scratchStart)in Max.
destruct(YetC en last hp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
Me Ptr Owned Room Before Dom Byte Keys(fun p B=>Words p ltac:(lia))Re)as(Rz&Keep).
exact(conj Rz(fun a A0=>eq_trans(Keep a A0)(W a A0))).
- exact(conj R(fun _ _=>eq_refl)).
Qed.
End QcGL.

Module QcGM.
Import QN Qam QZ QY.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaV QA4 QbI Qau Qb3j Q1e Qh4 QcJ QT QG QQ QJ Qaf Qab Qad QgE Qaq Qar QaA QbG.
Open Scope N_scope.

Import SourceSemantics.
Import Qb3O Qb3N Qcw Qai Qd0 Qan QaR Qgo QcB Qf7 Qgg Qaa Qao Qbq QU Qae Qb1.
Import panProps.

Import Qb3M Qaj QiD.
Import finite_map.
Import string.
Import mlstring.
Import QCR QcG8 QdA QsI QcI Qbp.
Import panLang.
Import QgI QS7 QdP Q8Q QNR Qag QaH Qbw.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import QcG9 Q1e.
Local Abbreviation pre_getter:=(Yh guestFn_get_pre_state_account).
Import QdP QNR Qdk QcGA Qb3j Q1e Qax QjD QaU Qaq QaH QZL QzR QaQ Qas Qbt Qbb QaI QaW Qbd Qbs Qgj Qc6 Qwe QcR QZA QbHx QaF3 Qda QbK4 Qnc QbF.
Import Parameters.
Local Definition pre_read_family:=Eval vm_compute in grow_preparation 16[strlit "get_pre_state_account"].
Local Definition pre_member f:=existsb(fun k=>bool_decide(f=k))pre_read_family.
Local Definition root_read_marker(p:prog 64):=match p with
|DecCall _ _ f _(Seq(If _(panLang.Return(Var Global k))_)_)=>bool_decide(f=strlit "ws_get_account_optional") &&bool_decide(k=strlit "empty_trie_root")
|_=>false end.
Local Example pre_read_excludes_storage:forallb(YaG root_read_marker pre_member)(functions guestAst)=true/\
excludes_site root_read_marker pre_member pre_getter=true/\root_read_marker(Yh guestFn_ws_storage_root_of)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma Yhq9 {F}(en x z:state 64 F)root site args body ls rt r bs tx msg fence first owns a:
YUs root ->mapped en ->reached root en site x ->YN site(strlit "htab_set")args ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->let call:=set_locals ls(dec_clock x)in
Y7 call bs tx msg fence first owns ->scratchStart<=w2n a ->
evaluate(body,call)=(r,z) ->Yaf r ->memory z a=memory x a.
Proof.
intros Source M At Here Enter call(hp&old&fresh&warm&Ptr&Al&Max&_&_&_&_&_&Bs&Ts&Bl&Tx&W&Group&_)High Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(YbK root en site x _ args body ls rt At Here Enter)as Inside.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(YerE root en call Source(proj1 M)Inside)as(field&holder&dst&key&Choice&Fields).
refine(Yd7F call z field holder dst key a r Mx Fields _ High Run Flow).
destruct Choice as[->| ->];cbn[YDA YTW]in Fields;destruct Fields as(G&_&Slot&_).
- rewrite Ts in G;injection G as<-.
destruct(Ybl call tx tx_rows fresh(Build_record_table 8 20 24 32)Tx(or_introl eq_refl))as(pre&it&post&Eq& (_&Field) &_).
change(Yj call tx 8=Word(Yx it))in Field;rewrite Slot in Field;injection Field as EqDst.
exists hp,it;split;[exact Ptr|split;[exact Max|split;[exact(eq_sym EqDst)|]]].
enough(I:List.In it((old++fresh)++warm))by(exact(proj1(proj1 Group it I)));apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt.
- rewrite Bs in G;injection G as<-.
destruct(Ybl call bs _ old YaF Bl ltac:(apply in_or_app;right;left;reflexivity))as(pre&it&post&Eq& (_&Field) &_).
change(Yj call bs 72=Word(Yx it))in Field;rewrite Slot in Field;injection Field as EqDst.
exists hp,it;split;[exact Ptr|split;[exact Max|split;[exact(eq_sym EqDst)|]]].
enough(I:List.In it((old++fresh)++warm))by(exact(proj1(proj1 Group it I)));apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt.
Qed.

Local Example pre_read_plan:YeR Ylh(phrase_tree_check YSA Y6V 7)pre_getter=true.
Proof. vm_compute;reflexivity. Qed.

Theorem creation_pre_read_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns depth en mid val key a cap:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower pre_getter en msg packet ->reached QG.entry_call start YaY depth ->
reached YaY depth pre_getter en ->Yd7 cap(globals depth) ->cap<=w2n a ->scratchStart<=w2n a ->
evaluate(pre_getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
Ya en(strlit "addr")key ->Yb5 20 owns key ->
Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
memory mid a=memory en a.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Depth Read Order Cap High Run Time Room Sub Addr Operand Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Depth Read)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me.
set(watch:=fun _:word 64=>False).
pose proof(registered_account_read_updates pre_getter(or_intror eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val key D U P Nib Sponge Bl Arr Floor Origin Root Run Time Room ltac:(intros x[])Sub ltac:(intros x[])Addr Operand)as Updates.
set(Q:=fun x:state 64 HostMemory.HostMemory=>memory x a=memory en a).
refine(proj1(Yer0 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)owns watch Room(Sub _ _(or_intror(conj eq_refl eq_refl))) (fun x(bad:watch x)=>False_rect _ bad)
pre_getter pre_read_plan Q mid val _ _ _ Me Run Time Updates Init eq_refl)).
- intros x z h top Reg Heap[Mem|(Site&v&Empty)]Prior;unfold Q in*;[now rewrite Mem|].
rewrite(YfqC input ctxt s0 k x z v a D(Yn _ _ _ _ _ _ Root Site)High Empty);exact Prior.
- intros site f args x body ls rt r z ->Visit Here Enter call Ev Flow Cut Reg Prior;unfold Q in*.
rewrite(Yhq9 en x z pre_getter site args body ls rt r bs tx msg fence first owns a(or_intror(or_intror eq_refl))Me Visit Here Enter(proj1 Reg)High Ev Flow);exact Prior.
- intros body x z v[->| ->]Site Ev Cut Reg Prior;unfold Q in*.
+pose proof(Yn _ _ _ _ _ _ Read Site)as Rw;destruct(Y2H depth x cap(YP _ _(proj1 M)_ _ Depth)Order Rw)as(fp&sp&Fp&Sp&Lim).
destruct(proj1 Reg)as(h&os&fs&warm&Ptr&_&Max&_).
destruct(wrapper_path_nibble input ctxt s0 k lower pre_getter en msg packet after_block_read x pl D Origin Site Nib)as(nib&Bound&Gap).
enough(Above:w2n nib+64<=w2n a)by(rewrite(Ye0Z input ctxt s0 k x z v nib a h sp lower D(Yn _ _ _ _ _ _ Root Site)High Ptr Max Sp ltac:(lia)U P Cut Bound Above Ev);exact Prior).
change(w2n Yz<=w2n a)in High;pose proof(proj1 Init)as(top&_&_&_&_&_&HMax&Bst&Txf&Fenc&Msf&E&_);lia.
+destruct pre_read_excludes_storage as(Closed&Base&Mark);pose proof(YaT _ _ Closed _ _ _ _(proj1 Me)Base Site)as Off;congruence.
Qed.
End QcGM.

Module QcGN.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbHx Qmr Qiq Qda Qkh QiY QkS QS7 QJ QN QT Qax Qcw Qdv Qcs Qah QjD.
Open Scope N_scope.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Example getter_scratch_checker:excludes_site YCT neutral getter=true/\check_live false getter=true/\Yqc getter.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YhqA {F}(en st:state 64 F)cap:
code en=Yi ->Yd7 cap(globals en) ->reached getter en after_block_read st ->Yd7 cap(globals st).
Proof.
intros C Order At;destruct getter_scratch_checker as(Stable&Live&Safe).
exact(YdBM getter en st cap after_block_read YSA witness_outside_arena_writers
C Stable Live Safe Order At eq_refl).
Qed.

Theorem YhqB {F}(en st:state 64 F)cap rv:
code en=Yi ->Yd7 cap(globals en) ->evaluate(getter,en)=(Some(panSem.Return rv),st) ->Yd7 cap(globals st).
Proof.
intros C Order Run;destruct getter_scratch_checker as(Stable&Live&Safe).
exact(YYC getter en st cap _ C Stable Live Safe Order Run Logic.I).
Qed.
Local Definition YhqC:=Eval vm_compute in grow_preparation 16[strlit "get_account"].
Local Definition getter_member name:=existsb(fun k=>bool_decide(k=name))YhqC.
Definition YhqD:=map strlit["ev";"cur_cont";"evm_empty";"frame_mem_ptr"].
Local Example getter_keys_checked:forallb(fun key=>forallb(entry_ok key getter_member)(functions guestAst) &&
keeps_key key getter_member getter)YhqD=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YhqE {F}(en st:state 64 F)r key:
code en=Yi ->List.In key YhqD ->evaluate(getter,en)=(r,st) ->
FLOOKUP(globals st)key=FLOOKUP(globals en)key.
Proof.
intros C I Run;pose proof(proj1(forallb_forall _ _)getter_keys_checked key I)as Check.
apply andb_true_iff in Check as(Closed&Base).
exact(Yap key getter_member Closed(getter,en)C Base _ _ Run).
Qed.
End QcGN.

Module QcGO.
Import QN Qam QZ QY.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaV QA4 QbI Qau Qb3j Q1e Qh4 QcJ QT QG QQ QJ Qaf Qab Qad QgE Qaq Qar QaA QbG.
Open Scope N_scope.

Import SourceSemantics.
Import Qb3O Qb3N Qcw Qai Qd0 Qan QaR Qgo QcB Qf7 Qgg Qaa Qao Qbq QU Qae Qb1.
Import panProps.

Import Qb3M Qaj QiD.
Import finite_map.
Import string.
Import mlstring.
Import QCR QcG8 QdA QsI QcI Qbp.
Import panLang.
Import QgI QS7 QdP Q8Q QNR Qag QaH Qbw.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import QcG9 Q1e.
Local Abbreviation pre_getter:=(Yh guestFn_get_pre_state_account).
Import QdP QNR Qdk QcGA Qb3j Q1e Qax QjD QaU Qaq QaH QZL QzR QaQ Qas Qbt Qbb QaI QaW Qbd Qbs Qgj Qc6 Qwe QcR QZA QbHx QaF3 Qda QbK4 Qnc QbF.
Import Parameters.
Import QcGM QAU QdG.
Local Definition pre_read_family:=Eval vm_compute in grow_preparation 16[strlit "get_account"].
Local Definition pre_member f:=existsb(fun k=>bool_decide(f=k))pre_read_family.
Local Definition root_read_marker(p:prog 64):=match p with
|DecCall _ _ f _(Seq(If _(panLang.Return(Var Global k))_)_)=>bool_decide(f=strlit "ws_get_account_optional") &&bool_decide(k=strlit "empty_trie_root")
|_=>false end.
Local Example pre_read_excludes_storage:forallb(YaG root_read_marker pre_member)(functions guestAst)=true/\
excludes_site root_read_marker pre_member getter=true/\root_read_marker(Yh guestFn_ws_storage_root_of)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QaqZ.
Theorem YhqF input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->
(forall x,reached getter en after_block_read x ->Yd7(w2n a)(globals x)) ->scratchStart<=w2n a ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
Ya en(strlit "addr")key ->Yb5 20 owns key ->
Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
memory mid a=memory en a.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Order High Run Time Room Sub Addr Operand Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
set(watch:=fun _:word 64=>False).
pose proof(registered_account_read_updates getter(or_introl eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val key D U P Nib Sponge Bl Arr Floor Origin Root Run Time Room ltac:(intros x[])Sub ltac:(intros x[])Addr Operand)as Updates.
set(Q:=fun x:state 64 HostMemory.HostMemory=>memory x a=memory en a).
refine(proj1(Yer0 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)owns watch Room(Sub _ _(or_intror(conj eq_refl eq_refl))) (fun x(bad:watch x)=>False_rect _ bad)
getter nonce_getter_checked Q mid val _ _ _ Me Run Time Updates Init eq_refl)).
- intros x z h top Reg Heap[Mem|(Site&v&Empty)]Prior;unfold Q in*;[now rewrite Mem|].
rewrite(YfqC input ctxt s0 k x z v a D(Yn _ _ _ _ _ _ Root Site)High Empty);exact Prior.
- intros site f args x body ls rt r z ->Visit Here Enter call Ev Flow Cut Reg Prior;unfold Q in*.
rewrite(Yhq9 en x z getter site args body ls rt r bs tx msg fence first owns a(or_intror(or_introl eq_refl))Me Visit Here Enter(proj1 Reg)High Ev Flow);exact Prior.
- intros body x z v[->| ->]Site Ev Cut Reg Prior;unfold Q in*.
+destruct(Order x Site)as(fp&sp&Fp&Sp&Range).
destruct(proj1 Reg)as(h&os&fs&warm&Ptr&_&Max&BL&TL&MF&Fst&Limit&_).
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet after_block_read x pl D Origin Site Nib)as(nib&Bound&Gap).
enough(Above:w2n nib+64<=w2n a)by(rewrite(Ye0Z input ctxt s0 k x z v nib a h sp lower D(Yn _ _ _ _ _ _ Root Site)
High Ptr Max Sp(proj2 Range)U P Cut Bound Above Ev);exact Prior).
change(w2n Yz<=w2n a)in High;lia.
+destruct pre_read_excludes_storage as(Closed&Base&Mark);pose proof(YaT _ _ Closed _ _ _ _(proj1 Me)Base Site)as Off;congruence.
Qed.

Theorem YhqG input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns parent en mid val key a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start prologue parent ->
reached prologue parent getter en ->Yd7(w2n a)(globals parent) ->scratchStart<=w2n a ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
Ya en(strlit "addr")key ->Yb5 20 owns key ->
Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
memory mid a=memory en a.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Depth Read Order High Run Time Room Sub Addr Operand Init.
exact(YhqF input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a
D U P Nib Sponge Bl Arr Floor Origin(Yn _ _ _ _ _ _ Depth Read)
(fun x At=>Ye0a parent x(w2n a)(YP _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Depth)
Order(Yn _ _ _ _ _ _ Read At))High Run Time Room Sub Addr Operand Init).
Qed.
End QcGO.

Module Q3t.
Import QN Qam QZ QY.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaV QA4 QbI Qau Qb3j Q1e Qh4 QcJ QT QG QQ QJ Qaf Qab Qad QgE Qaq Qar QaA QbG.
Open Scope N_scope.

Import SourceSemantics.
Import Qb3O Qb3N Qcw Qai Qd0 Qan QaR Qgo QcB Qf7 Qgg Qaa Qao Qbq QU Qae Qb1.
Import panProps.

Import Qb3M Qaj QiD.
Import finite_map.
Import string.
Import mlstring.
Import QCR QcG8 QdA QsI QcI Qbp.
Import panLang.
Import QgI QS7 QdP Q8Q QNR Qag QaH Qbw.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import QcG9 Q1e.
Local Abbreviation pre_getter:=(Yh guestFn_get_pre_state_account).
Import QdP QNR Qdk QcGA Qb3j Q1e Qax QjD QaU Qaq QaH QZL QzR QaQ Qas Qbt Qbb QaI QaW Qbd Qbs Qgj Qc6 Qwe QcR QZA QbHx QaF3 Qda QbK4 Qnc QbF.
Import Parameters.
Import QcGM QAU QdG QcGN QcGO QN6 Qk1 Qcg Qd4 QaF Qac Qap.
Theorem YhqH input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->
YH ev ->w2n rec+104<=w2n ev ->Ya3 en ev rec ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
Ya en(strlit "addr")key ->Yb5 20 owns key ->
Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
Ya3 mid ev rec.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Fr Gap St Run Time Room Sub Addr Operand Init.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ C _ _ Root)as Ce.
pose proof St as(Ev&Cur&Empty&Stack).
pose proof Stack as(b&h&c&fp&top&_&_&_&_&_&_&_&Top&Fp&Lo&Ord&Hi).
assert(Ord0:Yd7(w2n ev)(globals en))by(exists fp,top;auto).
assert(Keys:=fun key I=>YhqE en mid _ key Ce I Run).
split;[unfold YF in*;rewrite Keys by(now left);exact Ev|split;[rewrite Keys by(right;now left);exact Cur|split]].
- destruct Empty as(w&E);exists w;rewrite Keys by(right;right;now left);exact E.
- apply(YfBL en mid ev Stack).
+intros a Field;pose proof(proj2(Yevd ev rec a Fr Gap Field))as Above.
assert(Order:Yd7(w2n a)(globals en))by(exists fp,top;split;[exact Fp|split;[exact Top|lia]]).
refine(YhqF input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a
D U P Nib Sponge Bl Arr Floor Origin Root(fun x At=>YhqA en x _ Ce Order At)_ Run Time Room Sub Addr Operand Init).
exact(N.le_trans _ _ _(proj1 Fr)Above).
+destruct(YhqB en mid _ val Ce Ord0 Run)as(fp1&sp1&Fp1&Sp1&Range).
rewrite Keys in Fp1 by(right;right;right;now left);rewrite Fp in Fp1;injection Fp1 as<-.
exists fp,sp1;split;[rewrite Keys by(right;right;right;now left);exact Fp|auto].
Qed.
End Q3t.

Module QcGP.
Import QN Qam QZ QY.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaV QA4 QbI Qau Qb3j Q1e Qh4 QcJ QT QG QQ QJ Qaf Qab Qad QgE Qaq Qar QaA QbG.
Open Scope N_scope.

Import SourceSemantics.
Import Qb3O Qb3N Qcw Qai Qd0 Qan QaR Qgo QcB Qf7 Qgg Qaa Qao Qbq QU Qae Qb1.
Import panProps.

Import Qb3M Qaj QiD.
Import finite_map.
Import string.
Import mlstring.
Import QCR QcG8 QdA QsI QcI Qbp.
Import panLang.
Import QgI QS7 QdP Q8Q QNR Qag QaH Qbw.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import QcG9 Q1e.
Local Abbreviation pre_getter:=(Yh guestFn_get_pre_state_account).
Import QdP QNR Qdk QcGA Qb3j Q1e Qax QjD QaU Qaq QaH QZL QzR QaQ Qas Qbt Qbb QaI QaW Qbd Qbs Qgj Qc6 Qwe QcR QZA QbHx QaF3 Qda QbK4 Qnc QbF.
Import Parameters.
Import QcGM QAU QdG QcGN QcGO QN6 Qk1 Qcg Qd4 QaF Qac Qap.
Import Q3t RegisteredStackPhrase.
Theorem YhqI input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word 64->Prop)root site:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower root site msg packet ->reached QG.entry_call start root site ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet) ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len/\YB b len a) ->
forall en mid val key ev rec origin,reached root site getter en ->YH ev ->w2n rec+104<=w2n ev ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
Ya en(strlit "addr")key ->Yb5 20 owns key ->
let observed:=YetE origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch in
observed en ->observed mid.
Proof.
intros D start U P Nib Sponge Bl Arr Floor O Root Room Bounds Includes Cover en mid val key ev rec origin Site Fr Gap Body Time Addr Query observed(R&St&W).
assert(Origin:wrapper_packet_origin start lower getter en msg packet).
{ destruct O as(x&ls&ret&V&E&Ex&C&N&Hp&Earlier);exists x,ls,ret.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier Site))))))). }
pose proof(Yn _ _ _ _ _ _ Root Site)as At.
destruct(Yhpn input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val key
D U P Nib Sponge Bl Arr Floor Origin At Body Time Room Bounds Includes Cover Addr Query R)as(R1&W1).
pose proof(YhqH input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key ev rec
D U P Nib Sponge Bl Arr Floor Origin At Fr Gap St Body Time Room Includes Addr Query R)as St1.
exact(conj R1(conj St1(fun a A=>eq_trans(W1 a A)(W a A)))).
Qed.
End QcGP.

Module QcGQ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QG QL9 QPK QxW QbI QU QJ QQ Qat QaX QaL QZ Qap Qcg Qaa Qbw QaM Qcz QY Qfa QWn QaJ QaF Qac QN QT Qab Qaj QcP Qam.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YhqJ input ctxt s0 k s child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start preparation s ->YF s child ->
Yj s child 16=panSem.Word(n2w 0).
Proof.
intros D start Site Active.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yd9A start s(proj1 M)Site)as(op&z&msg&ret&Open&Arg&K&Msg&Run&End&Clock).
pose proof(YeE input ctxt s0 k _ _ op(strlit "cur_cont")D Open ltac:(cbn;auto))as Cur.
destruct(YeE input ctxt s0 k _ _ op(strlit "ev")D Open ltac:(cbn;auto))as(parent&Ev).
pose proof(YeE input ctxt s0 k _ _ op(strlit "evm_empty")D Open ltac:(cbn;auto))as Em.
destruct(YbV1 op z parent(n2w 0)msg ret(path_mapped _ _ _ _ M Open)Em Ev Cur K Arg Run)
as(fp&sp&fr&rec&base&_&_&_&Named&_&_&_&_&_&_&Height&_).
unfold YF in Active;rewrite(f_equal(@globals _ _)End:globals s=globals z),Named in Active.
injection Active as<-;change(Yj(Yl s)fr 16=panSem.Word(n2w 0));now rewrite End.
Qed.
End QcGQ.

Module RegisteredDispatchFrame.
Import QaU Qbm Qsg QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qcu QcJ Q5Z QaJ QaX Qap QQ Qcg Qoy Q9R Q9S QMU QtZ Q92 Qae Qad Qbp Qaa Qao QaA QY Qac Qb48 Qb4A QG QJ Qab QaR QiI QaI QbR.
Open Scope N_scope.
Import Qb4B QEo QeF Qe2 Qeo QZ Qbq Qag.
Import RegisteredStackPhrase Qat QaE QBo QeZ Q8H QdL QaJ Qdh Qwe.
Section RegisteredDispatchFrame.
Context {F:Type}(origin:state 64 F)(ev rec bs pl rows n bo arr tx log buf ws dir:word 64)
(floor:N)(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation observe:= (YetE origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Theorem YhqK s t op:
eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->owns packet bytes ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall z r,evaluate(dispatcher,Ya0 s op)=(r,z) ->Yaf r ->observe z) ->
evaluate(YA,s)=(None,t) ->observe t.
Proof.
intros Fetch M Fr Low Gap Owned Room Before Transfer Call;set(en:=Ya0 s op)in*.
destruct(YaN YI YA s)as(k&W).
destruct(Yhj s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- eapply registered_stack_frame with(s:=z);[reflexivity|exact(Transfer z _ Run Logic.I)].
- destruct(Transfer z _ Run eq_refl)as(R& (Ez&Cz&Bz&Sz) &Words).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof(YVY entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(Ytt entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Keys&Wu).
pose proof(proj1 R)as(hp&os&fs&warm&Ptr&Al&Max&_).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
destruct(YetC z u hp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
Mz Ptr Owned Room Before Dom Byte Keys(fun p B=>Wu p ltac:(lia))R)as(R1&W1).
eapply registered_stack_frame with(s:=u);[exact End|].
exact(conj R1(conj Su(fun a A=>eq_trans(W1 a A)(Words a A)))).
Qed.
End RegisteredDispatchFrame.
End RegisteredDispatchFrame.

Module QcGR.
Import panLang.
Import QU QN QT Qiu Qam QaU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qcu QcJ Q5Z QaJ QaX Qap QQ Qcg Qoy Q9R Q9S QMU QtZ Q92 Qae Qad Qbp Qaa Qao QaA QY Qac Qb48 Qb4A QG QJ Qab QaR QiI QaI QbR.
Open Scope N_scope.
Import Qb4B QEo QeF Qe2 Qeo QZ Qbq Qag.
Import RegisteredStackPhrase Qat QaE QBo QeZ Q8H QdL QaJ Qdh Qwe.
Import RegisteredDispatchFrame QbSM QJg QbEs Qacj Qbm QJ Qaf.
Import Ast.
Section RegisteredBalance.
Context {F:Type}(origin:state 64 F)(ev rec bs pl rows n bo arr tx log buf ws dir:word 64)
(floor:N)(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation observe:= (YetE origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Theorem YhqL s t current target:
mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->owns packet bytes ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
eval s Yaq=Some(ValWord(n2w 71)) ->
w2n current+40<=scratchStart ->Yj s ev 112=Word current ->Yj s current 32=Word target ->
(forall x u v,reached YA s(Yh guestFn_get_account)x ->
Ya x(strlit "addr")target ->observe x ->evaluate(Yh guestFn_get_account,x)=(Some(panSem.Return v),u) ->observe u) ->
observe s ->evaluate(YA,s)=(None,t) ->observe t.
Proof.
intros M Fr Low Gap Owned Room Before Fetch Fit Ptr Target Getter Live Call.
pose proof(YiO YA s s t(n2w 71) (proj1 M) (reached_root _ _)Fetch Call)as At.
set(en:=Ya0 s(n2w 71))in*.
eapply YhqK;[exact Fetch|exact M|exact Fr|exact Low|exact Gap|exact Owned|exact Room|exact Before| |exact Call].
intros fin r Run Flow;change(evaluate(dispatcher,en)=(r,fin))in Run.
destruct YahO as(cost&Route).
pose proof(YdAF YA s en(n2w 71)eq_refl dispatcher cost _ Route At)as Leaf.
eapply(Ye3m en fin(n2w 71)YgFn(Yh guestFn_op_selfbalance)r observe
(registered_stack_frame origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch)
(ex_intro _ cost Route)balance_lookup eq_refl M);[|exact Run|exact Flow].
intros last o Tick Body Good.
assert(Look:lookup_code(code en)YgFn(@nil(panSem.v 64))=Some(Yh guestFn_op_selfbalance,(FEMPTY,One)))by(change(code en)with(code s);rewrite(proj1 M);exact balance_lookup).
assert(Inner:reached YA s(Yh guestFn_op_selfbalance)(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|].
apply(called_run _ _ _ _ _ _ One);exists[];auto. }
eapply(Yfav _ _ _ _ ev current target _ observe);[exact Inner|exact M|exact Fr|exact Fit|exact Ptr|exact Target| | | |exact Getter| |exact Body|exact Good].
- intros x(_&St&_);exact(proj1 St).
- intros x y E;now apply registered_stack_frame.
- intros;eapply YetF;eassumption.
- eapply registered_stack_frame with(s:=s);[reflexivity|exact Live].
Qed.
End RegisteredBalance.
End QcGR.

Module QcGS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qcu QcJ Q5Z QaJ QaX Qap QQ Qcg Qoy Q9R Q9S QMU QtZ Q92 Qae Qad Qbp Qaa Qao QaA QY Qac Qb48 Qb4A QG QJ Qab QaR QiI QaI QbR.
Open Scope N_scope.
Theorem YhqM {F}(initial a b:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes
(owns:word 64->N->Prop)(watch:word 64->Prop):
mapped initial ->reached QG.entry_call initial YA a ->
YetA initial(w2n pl) ->owns(n2w 88)(w2n bs+80-88) ->owns packet bytes ->
w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x,watch x ->w2n pl<=w2n x/\w2n x+8<=w2n packet) ->
eval a Yaq=Some(ValWord(n2w 74)) ->Ycj a ->
evaluate(YA,a)=(None,b) ->
Ybs a bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
Ybs b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\
(forall x,watch x ->memory b x=memory a x) /\Ycj b.
Proof.
intros M Site Words Prefix Packet Low Floor Arr Watch Fetch(ev&rec&Fr&Small&Gap&Stack)Call Reg.
pose proof(proj1 Reg)as(hp&os&fs&warm&H&Al&Max&BL&TL&MF&Fst&Limit&BG&TG&Block&Tx&Warm&Gr&ND&Bounds).
change(w2n hp<=scratchStart)in Max.
destruct(YetB initial a b ev rec(w2n pl)M Site Words ltac:(lia)Fetch Fr Small Gap Stack Call)
as(St&Keys&W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
split.
- refine(Yet5 a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes(w2n pl)
(path_mapped _ _ _ _ M Site)Reg Prefix Low Floor Arr _ Dom Byte W).
intros k I;apply Keys;exact I.
- split;[|exists ev,rec;auto].
intros x X;destruct(Watch x X)as(L&Top);pose proof(Bounds _ _ Packet);apply W;lia.
Qed.
End QcGS.

Module QcGT.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QhB Qb55 QUy Q9o Q5Z QQ QY Qac Qap QP1.

Open Scope N_scope.

Theorem YhqN {F}(s t:state 64 F)exn
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes
(owns:word 64->N->Prop)(watch:word 64->Prop):
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->Yev6 s ->
FLOOKUP(locals s)(strlit "err2")=Some exn ->evaluate(Yw5,s)=(None,t) ->
Yest bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch s t.
Proof.
intros M Owned Room Before(ev&rec&Empty&Ev&Cur&Fr&Low&Gap)Err Call.
destruct(Ydgf s t exn(proj1 M)Err Call)as(err&ls&u&rv&_&Arg&Body&End).
destruct(YevF(set_locals ls(dec_clock s))u ev rec err rv M Empty Ev Cur Fr Low Gap Arg Body)as(Keys&Words).
refine(YevG Yw5 s t None bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch M Owned Room Before _ Call).
split.
- intros k In;rewrite(f_equal(@globals 64 F)End:globals t=globals u);exact(Keys k In).
- intros a Bound;rewrite(f_equal(@memory 64 F)End:memory t=memory u);exact(Words a Bound).
Qed.
End QcGT.

Module QcGU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIe Qd1 Qwb QoR Qaa QhB QmT Qa0 Qh0 Qep QLZ Qpk QwR Qak Q74 Qrb Qah Qe6 QaZ Qcx QaU QAM QmO QcJ QiI QaR Qbp Qad Qae QaV QbI Qb5A Q7s Q0K QPh QbU QbX Qhz Qnf QlW QcR QMu Q5Z Q9o QP1 QoA Qab Qao Qbw Qbq Qk1 Qbh.

Import QOz QbAW QbQR Q7T Q7y QAs QdW.
Import extra.
Import QbAX Q78.
Local Definition YhqO f:=bool_decide(f=strlit "set_retdata") ||bool_decide(f=strlit "state_restore") ||
bool_decide(f=strlit "create_finish") ||bool_decide(f=strlit "rollback_child_access") ||
bool_decide(f=strlit "incorporate_child_on_success").
Local Example other_names_checked:forallb(fun f=>match YzN f with finish_other=>YhqO f|_=>true end)finish_names=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma YhqP f:finish_allow f=true ->YzN f=finish_other ->YhqO f=true.
Proof.
intros P C;unfold finish_allow in P;apply existsb_exists in P as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
pose proof(proj1(forallb_forall _ _)other_names_checked f In)as Name;change(match YzN f with finish_other=>YhqO f|_=>true end=true)in Name;now rewrite C in Name.
Qed.
Section ChildEffects.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@Ybs F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).

Local Abbreviation step:=(Yest bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).

Definition YhqQ(root:prog 64)(start:state 64 F)lower:=
forall q args s body ls rt r z,reached root start q s ->YN q(strlit "state_restore")args ->
QJ.entry_call s(strlit "state_restore")args body ls rt ->
let call:=set_locals ls(dec_clock s)in evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->step call z.

Definition YhqR(x call:state 64 F)parent:=
exists child hp,Ya call(strlit "child")child/\w2n child+280<=w2n parent/\Yo call hp/\
YfDo x call bs tx msg dir hp parent owns watch.
Definition YhqS(x call z:state 64 F)f(args:list(exp 64))lower(r:option(result 64)) :=
if bool_decide(f=strlit "set_retdata")then
reg call ->exists ev,YF x ev/\YH ev/\
(args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->
Yg86 bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call ev)
else if bool_decide(f=strlit "state_restore")then True
else if bool_decide(f=strlit "create_finish")then reg call ->
(exists child,YF call child/\YH child) /\
(forall ret,r=Some(panSem.Return ret) ->Yg8Z call lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch)
else if bool_decide(f=strlit "rollback_child_access")then
(~exists child,Ya call(strlit "child")child/\YH3(memory call)child 168 264/\YH3(memory call)child 176 272) ->
reg call ->Yg8b call bs tx dir msg fence first owns watch
else if bool_decide(f=strlit "incorporate_child_on_success")then reg call ->
exists parent,YF call parent/\YH parent/\
(~Yeva call parent ->~YhqR x call parent ->YfDf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch call lower)
else True.

Definition YhqT(en:state 64 F)lower:=
(forall site f args x body ls rt r z,finish_allow f=true ->reached Qcx.finish_body en site x ->YN site f args ->
QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->YzN f<>finish_free ->
match YzN f with finish_other=>YhqS x call z f args lower r|_=>reg call ->YOk x f args end) /\
(forall de dv x r z,YedZ(panLang.Store de dv)=true ->reached Qcx.finish_body en(panLang.Store de dv)x ->
evaluate(panLang.Store de dv,x)=(r,z) ->YaW r ->lower<=clock z ->reg x ->
exists ev,YF x ev/\YH ev).

Theorem YhqU(initial en z:state 64 F)r lower:
mapped initial ->reached QG.entry_call initial Qcx.finish_body en ->mapped en ->Ybh en ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->YhqQ Qcx.finish_body en lower ->YhqT en lower ->
evaluate(Qcx.finish_body,en)=(r,z) ->Yaf r ->lower<=clock z ->step en z.
Proof.
intros M0 Root M EmptyAtEntry Owned Room Before Restore(Calls&Stores)Run Flow Cut Init.
set(G:=fun x:state 64 F=>reg x/\forall a,watch a ->memory x a=memory en a).
set(P:=fun x:state 64 F=>exists y,mapped y/\G y/\Yy x=Yy y/\memaddrs x=memaddrs y/\be x=be y).
assert(Intro:forall x,mapped x ->G x ->P x)by(intros x Mx Gx;exists x;auto).
assert(Move:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y A D B(u&Mu&Gu&Ax&Dx&Bx);exists u;exact(conj Mu(conj Gu(conj(eq_trans A Ax)(conj(eq_trans D Dx)(eq_trans B Bx))))). }
assert(Get:forall x,P x ->G x).
{ intros x(y&My& (Ry&W) &E&D&B);injection E as Mem Gl.
pose proof(proj1 Ry)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(H:table_heap_frame y x h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact D|exact B|intros;now rewrite Mem]. }
split;[refine(YgG y x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h My Ry Owned Room H _ _);now rewrite Gl|intros;now rewrite Mem;apply W]. }
assert(Carry:forall x y,mapped y ->step x y ->P x ->P y).
{ intros x y My S Px;destruct(Get x Px)as(Rx&W);destruct(S Rx)as(Ry&Words);apply(Intro y My);split;[exact Ry|intros a A;exact(eq_trans(Words a A)(W a A))]. }
assert(Time:forall p x o y,reached Qcx.finish_body en p x ->evaluate(p,x)=(o,y) ->lower<=clock y).
{ intros p x o y At E;pose proof(YaO _ _ _ _ At)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
assert(Plan:YdW Qcx.finish_body en P Qcx.finish_body).
{ refine(Yede Qcx.finish_body en P M Move _ _ _ _).
- intros x y E;apply(Move x y);[exact(f_equal(@Yy F)E)|exact(f_equal(@memaddrs 64 F)E)|exact(f_equal(@be 64 F)E)].
- intros k e K x o y At Px E Out;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y(YQ _ _ _ _ E Mx));[|exact Px].
refine(YevG _ x y o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before _ E).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[v|];[|injection E as<- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as<- <-;[|contradiction].
split;[|reflexivity]. intros key In;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE.
destruct(decide(k=key));[subst key|reflexivity]. destruct K as[->| ->];cbn in In;
repeat destruct In as[In|In];try contradiction;injection In as In;discriminate In.
- intros de dv H x o y At Px E Out;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y(YQ _ _ _ _ E Mx));[|exact Px].
refine(YevG _ x y o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before _ E).
split.
2:{ destruct(Stores de dv x o y H At E Out(Time _ _ _ _ At E)(proj1(Get x Px)))as(ev&Ev&Fr).
destruct(YqJ _ _ _ _ _ At EmptyAtEntry)as(empty&Name).
intros a Low;cbn[YedZ]in H;destruct(Yjn de)as[k|]eqn:Off in H;[|discriminate H].
destruct(store_step _ _ _ _ _ E)as[(_& ->)|(_&dst&val&m&Dst&Val&Write& ->)];[reflexivity|].
assert(Word:w2n k<280/\exists w,val=ValWord w).
{ destruct dv;cbn[return_value]in H;try discriminate H.
- apply andb_true_iff in H as[O _];apply N.eqb_eq in O;split;[lia|exact(YVr _ _ _ Val)].
- destruct v;cbn in H;try discriminate H;apply andb_true_iff in H as[O K];apply N.eqb_eq in O;apply bool_decide_spec in K;subst.
split;[lia|exact(Ydil _ _ _ Name _ Val)]. }
destruct Word as(Offset&w& ->);refine(YB3 _ _ _ _ _ _ _ Write).
rewrite(YdAg x de k ev dst Off Ev Dst);cbn;split;[apply(Yp5 ev(w2n k)a Fr Offset);lia|exact Logic.I]. }
intros key _;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _<-;reflexivity.
- intros site f args Pick Here x body ls rt o y At Px Enter Body End.
pose proof(YbK _ _ _ _ _ _ _ _ _ At Here Enter)as Inside.
apply(Carry(set_locals ls(dec_clock x))y(YQ _ _ _ _ Body(path_mapped _ _ _ _ M Inside))).
+pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Calls site f args x body ls rt o y Pick At Here Enter Body End(Time _ _ _ _ Inside Body))as Site.
intros R;assert(Choice:YOk x f args \/step(set_locals ls(dec_clock x))y).
{ destruct(YzN f)eqn:Kind.
- left;unfold YOk;rewrite Kind;exact Logic.I.
- left;exact(Site ltac:(discriminate)R).
- left;exact(Site ltac:(discriminate)R).
- left;exact(Site ltac:(discriminate)R).
- left;exact(Site ltac:(discriminate)R).
- right;specialize(Site ltac:(discriminate));unfold YhqS in Site.
destruct(bool_decide(f=strlit "set_retdata"))eqn:Rd.
2:{ destruct(bool_decide(f=strlit "state_restore"))eqn:Undo.
- apply bool_decide_spec in Undo;subst f.
exact(Restore site args x body ls rt o y At Here Enter Body End(Time _ _ _ _ Inside Body)).
- destruct(bool_decide(f=strlit "create_finish"))eqn:Create.
+apply bool_decide_spec in Create;subst f.
destruct(Site R)as((child&Active&Placed) &Publish).
assert(B:body=Yh guestFn_create_finish)by(rewrite(YDz _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body;intros AtCall.
exact(Yg8a(set_locals ls(dec_clock x))lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
y child o Mx Owned Room Before Active Placed Publish Body End(Time _ _ _ _ Inside Body)AtCall).
+destruct(bool_decide(f=strlit "rollback_child_access"))eqn:UndoAccess.
2:{ destruct(bool_decide(f=strlit "incorporate_child_on_success"))eqn:Success.
2:{ pose proof(YhqP f Pick Kind)as Name;unfold YhqO in Name;rewrite Rd,Undo,Create,UndoAccess,Success in Name;discriminate. }
apply bool_decide_spec in Success;subst f;destruct(Site R)as(parent&Active&Placed&Writes).
destruct(classic(Yeva(set_locals ls(dec_clock x))parent))as[Empty|Nonempty].
- destruct(YcF x y(strlit "incorporate_child_on_success")args body ls rt o(proj1 Mx)
ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
assert(B:body=Yh guestFn_incorporate_child_on_success)by(rewrite(YDz _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body;exact(YevG _(set_locals ls(dec_clock x))y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before
(proj1(Yevb(set_locals ls(dec_clock x))y parent rv Mx Active Placed Empty Body))Body).
- assert(B:body=Yh guestFn_incorporate_child_on_success)by(rewrite(YDz _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
pose proof(Yn _ _ _ _ _ _ Root Inside)as Reach;rewrite B in Reach.
destruct(classic(YhqR x(set_locals ls(dec_clock x))parent))as[Live|Remaining].
+destruct Live as(child&hp&Name&Gap&Ptr&Geometry).
destruct(YcF x y(strlit "incorporate_child_on_success")args body ls rt o(proj1 Mx)
ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
pose proof(YfDn initial x site args body ls rt M0(Yn _ _ _ _ _ _ Root At)Here Enter)as Origin.
rewrite B in Origin,Body;intros Present.
destruct(YfDp x(set_locals ls(dec_clock x))bs tx msg dir hp parent owns watch y child rv
pl rows n bo arr log buf ws floor fence first packet bytes Mx Origin Placed Gap Active Active Name
Ptr Ptr Geometry Present Body)as(Post&Words&Capacity);exact(conj Post Words).
+exact(YfDb bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
x y args body ls rt o parent lower Mx Owned Room Before Active Placed Enter
(YfDg bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch initial _ lower M0 Reach(Writes Nonempty Remaining))Body End(Time _ _ _ _ Inside Body)). }
apply bool_decide_spec in UndoAccess;subst f.
destruct(YcF x y(strlit "rollback_child_access")args body ls rt o(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
assert(B:body=Yh guestFn_rollback_child_access)by(rewrite(YDz _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
lazymatch type of Site with(~?P0 ->_)=>destruct(classic P0)as[Matched|Different]end.
*destruct Matched as(child&Ch&Ac&St).
exact(YevG _(set_locals ls(dec_clock x))y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before
(YevR(set_locals ls(dec_clock x))y child rv Mx Ch Ac St Body)Body).
*intros AtCall;exact(Yg8c(set_locals ls(dec_clock x))bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
y rv Mx(Site Different AtCall)Body AtCall). }
apply bool_decide_spec in Rd;subst f.
destruct(Site R)as(ev&Active&Placed&Reuse).
refine(Yg88 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
x y args body ls rt o ev Mx Owned Room Before Active Placed(YqJ _ _ _ _ _ At EmptyAtEntry)Enter _ Body End).
intros len cap Arg Cap NZ Fits.
destruct(decide(args=[Var Local(strlit "empty");panLang.Const(n2w 0)]))as[->|Nonliteral].
+destruct(QarG.Ye4a x _ body ls rt(proj1 Mx)Enter)as(src&size&Args&_&N).
cbn[extra.OPT_MMAP]in Args;destruct(eval x(Var Local(strlit "empty")))in Args;[|discriminate].
injection Args as _ E;subst size;change(FLOOKUP ls(strlit "n")=Some(ValWord len))in Arg.
exfalso;apply NZ;unfold ValWord in N,Arg;congruence.
+exact(Yg87 bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns
(set_locals ls(dec_clock x))ev len cap Mx Active Placed(Reuse Nonliteral)Cap NZ Fits). }
destruct Choice as[Layout|Keep];[|exact(Keep R)].
exact(YevG body(set_locals ls(dec_clock x))y o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before
(YevK x y f args body ls rt o Mx(YqJ _ _ _ _ _ At EmptyAtEntry)Enter Layout Body End)Body R).
+exact(Move x _ eq_refl eq_refl eq_refl Px). }
apply(Get z);refine(Plan _ _ _(reached_root _ _)(Intro en M(conj Init(fun _ _=>eq_refl)))Run _).
destruct r as[[]|];cbn in Flow|-*;auto.
Qed.
End ChildEffects.
End QcGU.

Module QcGV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qb55 Q9o Q5Z QiI QaR QcJ Qaa QaJ QaX Qbm Qat QaE QiV QeZ QJ Qac Qag QaU Qap QQ QG QU.
Open Scope N_scope.

Section Dispatch.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@Ybs F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation step:=(Yest bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Definition YhqV(s:state 64 F)(byte:word 8)lower:=
let entry:=Ya0 s(w2w byte)in
forall steps leaf,Ygc(w2w byte)dispatcher=Some(steps,Some leaf) ->
forall res z,evaluate(leaf,entry)=(res,z) ->Yaf res ->lower<=clock z ->reg entry ->
reg z/\(forall a,watch a ->memory z a=memory entry a) /\
(forall exn,res=Some(Exception(strlit "EvmErr")exn) ->Yev6 z).

Theorem YhqW(s t:state 64 F)(byte:word 8)lower:
eval s Yaq=Some(ValWord(w2w byte)) ->mapped s ->owns packet bytes ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
YhqV s byte lower ->evaluate(YA,s)=(None,t) ->lower<=clock t ->step s t.
Proof.
intros Fetch M Own Room Before Leaf Call Time Reg;set(en:=Ya0 s(w2w byte))in*.
assert(In:List.In(N.to_nat(w2n byte))Yzz)by(apply List.in_seq;pose proof(w2n_lt byte);change(dimword 8)with 256 in*;lia).
pose proof checked_dispatch_routes as Check;apply List.forallb_forall with(x:=N.to_nat(w2n byte))in Check;[|exact In].
unfold YaEZ in Check;rewrite N2Nat.id in Check;change(n2w(w2n byte):word 64)with(w2w byte:word 64)in Check.
destruct(Ygc(w2w byte)dispatcher)as[[cost[p|]]|]eqn:R in Check;try discriminate Check.
pose proof(Yk4 _ _ _ R en(eq_refl:Ya en(strlit "op")(w2w byte)))as(_&Route&_).
assert(Re:reg en)by exact(Yf9 s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Reg).
destruct(YaN YI YA s)as(k&W).
destruct(Yhj s t(w2w byte)k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- fold en in Run;rewrite Route in Run.
destruct(Leaf cost p R _ z Run Logic.I Time Re)as(End&Words&_).
split;[exact(Yf9 z(set_locals(locals s)z)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl End)|exact Words].
- fold en in Run;pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
assert(Cut:lower<=clock z)by(pose proof(evaluate_clock _ _ _ _ Handler)as T;change(clock t<=clock z)in T;lia).
rewrite Route in Run;destruct(Leaf cost p R _ z Run eq_refl Cut Re)as(Rz&Words&Layout).
destruct(Layout exn eq_refl)as(ev&rec&Empty&Ev&Cur&Fr&Low&Gap).
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(e:=set_locals ls(dec_clock caught))in*.
pose proof(YevF e u ev rec err v Mz Empty Ev Cur Fr Low Gap Arg Body)as Foot.
pose proof(Yf9 z e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Rz)as RegE.
destruct(YevG _ e u _ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch Mz Own Room Before Foot Body RegE)as(Ru&Older).
split;[exact(Yf9 u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Ru)|].
intros a A;exact(eq_trans(f_equal(fun st=>memory st a)End)(eq_trans(Older a A)(Words a A))).
Qed.
End Dispatch.
End QcGV.

Module QcGW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QhB Qh0 Qd1 QoR QmT Qa0 QaX QU QaL Qb4 QQ Qpk QT QN Qep QLZ Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma done_finish_branches {F}(s t:state 64 F):
Ya s(strlit "done")(n2w 1) ->evaluate(Ybv,s)=(None,t) ->
exists ep,evaluate(Qd1.epilogue_call,s)=(None,ep) /\
(evaluate(Ypc,ep)=(None,t) \/ (eval ep YkW=Some(ValWord(n2w 0)) /\evaluate(YfL,ep)=(None,t))).
Proof.
intros Done Run;change(evaluate(If YzR YHJ panLang.Skip,s)=(None,t))in Run.
assert(On:eval s YzR=Some(ValWord(n2w 1)))by(cbn[YzR Ybv YV Yh guestFn_run_frames body eval];rewrite Done;reflexivity).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite On in Run;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite choose_child_shape in Run.
destruct(Ya4 _ _ _ _ Run)as(x&Skip&Tail);rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(Ya4 _ _ _ _ Tail)as(ep&Epi&Choose);exists ep;split;[exact Epi|].
unfold YYE in Choose;rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose.
destruct(eval ep YkW)as[[[w]| |]|]eqn:Kind;try discriminate Choose.
destruct(bool_decide(w=n2w 0))eqn:Zero;[right;apply bool_decide_spec in Zero;subst w;auto|left;exact Choose].
Qed.
End QcGW.

Module QkK.
Import RegisteredStackPhrase QcGR QdA Qcg.
Import QcGS Qb4A QoH Qba.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIe Qd1 Qwb QoR Qaa QhB QmT Qa0 Qh0 Qep QLZ Qpk QwR Qak Q74 Qrb Qah Qe6 QaZ Qcx QaU QAM QmO QcJ QiI QaR Qbp Qad Qae QaV Q5Z Q9o QcGT QcGU Qb55 QcGV Qcu Qb4B Qse Qb5Q Qb8j Q0K QbI.
Lemma YhqX {F}(s:state 64 F):
Ya s(strlit "done")(n2w 1) ->reached Ybv s Qd1.epilogue_call s.
Proof.
intros Done.
assert(On:eval s YzR=Some(ValWord(n2w 1)))by(cbn[YzR Ybv YV Yh guestFn_run_frames body eval];rewrite Done;reflexivity).
assert(At:reached Ybv s YHJ s).
{ apply(reached_child _ _ _ _ _ _(reached_root _ _));change(child_run(If YzR YHJ panLang.Skip)s YHJ s);
exact(branch_run _ _ _ _ _ On). }
rewrite choose_child_shape in At.
eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run].
Qed.
Import QcGW.
Lemma done_finish_branches {F}(s t:state 64 F):
Ya s(strlit "done")(n2w 1) ->evaluate(Ybv,s)=(None,t) ->
exists ep,evaluate(Qd1.epilogue_call,s)=(None,ep) /\
(evaluate(Ypc,ep)=(None,t) \/ (eval ep YkW=Some(ValWord(n2w 0)) /\evaluate(YfL,ep)=(None,t))).
Proof. apply QcGW.done_finish_branches. Qed.
Section DriverBranches.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@Ybs F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation step:= (Yest bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Definition YhqY(s:state 64 F)lower:=
(forall en res z,reached Ybv s Qcx.finish_body en ->Yaf res ->
evaluate(Qcx.finish_body,en)=(res,z) ->lower<=clock z ->
YhqT bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch en lower) /\
(forall h last exn,reached Ybv s Yw5 h ->FLOOKUP(locals h)(strlit "err2")=Some exn ->
evaluate(Yw5,h)=(None,last) ->lower<=clock last ->reg h ->YevI h).

Definition Ym5(a:state 64 F):=forall ev,YF a ev ->
exists current target,w2n current+40<=scratchStart/\Yj a ev 112=Word current/\
Yj a current 32=Word target/\Yb5 20 owns target.
Definition YhqZ(s:state 64 F)lower:=forall en mid val key ev rec origin,
reached driver s(Yh guestFn_get_account)en ->YH ev ->w2n rec+104<=w2n ev ->
evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
Ya en(strlit "addr")key ->Yb5 20 owns key ->
let observed:=YetE origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch in
observed en ->observed mid.

Definition Yhqa(s:state 64 F)lower:=
(forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->
evaluate(Ybv,a)=(None,b) ->lower<=clock b ->
forall ep,evaluate(Qd1.epilogue_call,a)=(None,ep) ->eval ep YkW=Some(ValWord(n2w 0)) ->evaluate(YfL,ep)=(None,b) ->reg a ->Ycj a ->YhqY a lower/\
(Ya b(strlit "go")(n2w 0) \/Ycj b)) /\
(forall a b(op:word 8),reached driver s YA a ->
eval a Yaq=Some(ValWord(w2w op)) ->
evaluate(YA,a)=(None,b) ->lower<=clock b ->
~YeJ a op ->w2n op<>74 ->(w2n op=71 ->~Ym5 a) ->Yy a<>Yy s ->(forall ev,YF a ev ->YtP(w2w op)<=Ybi a ev 16/\
(Ybi a ev 16=0 ->w2n op=71)) ->reg a ->Ycj a ->
YhqV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch a op lower/\Ycj b).

Theorem Yhqb(initial s t:state 64 F)rv lower:
mapped initial ->reached QG.entry_call initial driver s ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
YetA initial(w2n pl) ->owns(n2w 88)(w2n bs+80-88) ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall a,watch a ->w2n pl<=w2n a) ->YhqZ s lower ->Ym5 s ->(forall ev,YF s ev ->Ybi s ev 16=0) ->Ycj s ->YhqQ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch driver s lower ->Yhqa s lower ->step s t.
Proof.
intros M0 Root M Owned Room Before Run Cut Blob Prefix PlLow Floor Arr WatchLow Getter TargetAtStart EmptyAtStart Stack Restore(Finish&Dispatch)Init.
set(G:=fun u:state 64 F=>reg u/\forall a,watch a ->memory u a=memory s a).
assert(Pass:forall x y,step x y ->G x ->G y).
{ intros x y Step(R&W);destruct(Step R)as(End&Move);split;[exact End|intros a A;exact(eq_trans(Move a A)(W a A))]. }
change(G t);apply(Yess s t rv lower G);[exact M|exact(conj(conj Init(fun _ _=>eq_refl))Stack)| | | | | |exact Run|exact Cut].
- intros x y E(R&W);split;[exact(Yf9 x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)).
- intros x(((hp&os&fs&warm&H&Al&Max&_) &_) &_);exists hp;auto.
- intros x y hp At Ex H Keys Words;apply(Pass x y).
exact(YetD x y hp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
(path_mapped _ _ _ _ M At)H Owned Room Before Ex Keys Words).
- intros a b At Done E Time(Ga&Sa);pose proof(path_mapped _ _ _ _ M At)as Ma.
assert(Rollback:forall ep,evaluate(Qd1.epilogue_call,a)=(None,ep) ->lower<=clock ep ->step a ep).
{ intros ep Epi TimeEp Ra.
set(Q:=fun y:state 64 F=>reg y/\forall w,watch w ->memory y w=memory a w).
change(Q ep);refine(Yf4D a ep Q lower(proj1 Ma)_ _ Epi TimeEp(conj Ra(fun _ _=>eq_refl))).
+intros x y Same(Rx&W);split;[exact(Yf9 x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Same Rx)|].
intros w Ww;exact(eq_trans(f_equal(fun st=>memory st w)Same)(W w Ww)).
+intros q args x body ls rt v z Visit Here Enter call Eval Tz(Rc&W).
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _(YhqX a Done)Visit))as Hit.
destruct(Restore q args x body ls rt(Some(panSem.Return v))z Hit Here Enter Eval Logic.I Tz Rc)as(Rz&Words).
split;[exact Rz|intros w Ww;exact(eq_trans(Words w Ww)(W w Ww))]. }
destruct(done_finish_branches a b Done E)as(ep&Epi& [Exit|(Kind&Arm)]).
{ split;[|left;exact(YbMM ep b Exit)].
apply(Pass ep b(Yesu bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
ep b(YQ _ _ _ _ Epi Ma)Owned Room Exit)).
apply(Pass a ep);[apply(Rollback ep Epi);pose proof(evaluate_clock _ _ _ _ Exit);lia|exact Ga]. }
destruct(Finish a b At Done E Time ep Epi Kind Arm(proj1 Ga)Sa)as((Child&Handler) &Next).
assert(EmptyA:Ybh a)by(destruct Sa as(ev&rec&Fr&Low&Gap&Ev&Cur&Empty&_);exact Empty).
assert(Gb:G b).
{ apply(Pass a b);[|exact Ga].
refine(Yesw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b lower Ma Owned Room Done E Time(conj(fun ep0 E0 _ _=>Rollback ep0 E0)(conj _ _))).
- intros en r z Here Flow Body TimeZ.
exact(YhqU bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
initial en z r lower M0(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Here)) (path_mapped _ _ _ _ Ma Here) (YqJ _ _ _ _ _ Here EmptyA)Owned Room Before(fun q args x body ls rt out fin Hit=>Restore q args x body ls rt out fin(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Here Hit))) (Child en r z Here Flow Body TimeZ)Body Flow TimeZ).
-
intros h last exn Here Err Call TimeH Rh.
exact(YhqN h last exn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
(path_mapped _ _ _ _ Ma Here)Owned Room Before(YevJ h(YqJ _ _ _ _ _ Here EmptyA)(Handler h last exn Here Err Call TimeH Rh))Err Call Rh). }
split;[exact Gb|destruct Next as[Stop|Next];[now left|right;exact(conj Gb Next)]].
- intros a b op At Fetch No E Time(Ga&Sa).
destruct(N.eq_dec(w2n op)74)as[Fee|Other].
{ change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Fee in Fetch.
destruct(YhqM initial a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
M0(Yn _ _ _ _ _ _ Root At)Blob Prefix Owned PlLow Floor Arr(fun x X=>conj(WatchLow x X)(Before x X))
Fetch Sa E(proj1 Ga))as(Rb&W&Sb).
exact(conj(conj Rb(fun x X=>eq_trans(W x X)(proj2 Ga x X)))Sb). }
destruct(classic(w2n op=71/\Ym5 a))as[(Byte&Identified)|Missing].
{ destruct Sa as(ev&rec&Fr&Small&Gap&St).
destruct(Identified ev(proj1 St))as(current&target&Fit&Link&Field&Query).
change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Byte in Fetch.
destruct(YhqL a ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
a b current target(path_mapped _ _ _ _ M At)Fr Small Gap Owned Room Before Fetch Fit Link Field
(fun x z v Here Addr Obs Body=>Getter x z v target ev rec a(Yn _ _ _ _ _ _ At Here)Fr Gap Body
ltac:(pose proof(YaO _ _ _ _ Here)as T;rewrite E,Body in T;exact(N.le_trans _ _ _ Time T))Addr Query Obs)
(conj(proj1 Ga)(conj St(fun _ _=>eq_refl)))E)as(Rb&Sb&W).
split;[exact(conj Rb(fun x X=>eq_trans(W x X)(proj2 Ga x X)))|exists ev,rec;auto]. }
assert(Operands:forall ev,YF a ev ->YtP(w2w op)<=Ybi a ev 16/\(Ybi a ev 16=0 ->w2n op=71)).
{ intros ev Active;destruct(Yesq a op ev No Active)as(Enough&Empty).
split;[exact Enough|intro Zero;destruct(Empty Zero)as[Same|[Bad|[]]];congruence]. }
assert(Changed:Yy a<>Yy s).
{ intro Same;pose proof(f_equal snd Same:globals a=globals s)as Gl;pose proof(f_equal fst Same:memory a=memory s)as Mem.
assert(Active:forall ev,YF a ev ->YF s ev)by(unfold YF;now rewrite Gl).
destruct Sa as(ev&rec&Fr&Small&Gap&St).
pose proof(proj1 St)as Ev;apply Missing;split.
- apply(proj2(Operands ev Ev)).
unfold Ybi,Yj;rewrite Mem;exact(EmptyAtStart ev(Active ev Ev)).
- intros frame Ef;destruct(TargetAtStart frame(Active frame Ef))as(current&target&Fit&Link&Field&Q).
exists current,target;unfold Yj in*;now rewrite Mem. }
destruct(Dispatch a b op At Fetch E Time No Other ltac:(tauto)Changed Operands(proj1 Ga)Sa)as(Leaf&Sb);split;[|exact Sb].
apply(Pass a b);[|exact Ga].
exact(YhqW bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
a b op lower Fetch(path_mapped _ _ _ _ M At)Owned Room Before Leaf E Time).
Qed.
End DriverBranches.
End QkK.

Module QcGX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qbp Qu1 Q77 QaR QiC Qyk QbR QQ QN QT Qgy QFF QQJ Qeh Qap QZ QbF Qaq.
Open Scope N_scope.

Import QcJ Qag QbLw Qac QaV Qbw Qao QcR QJ Qaf Qaa Qe8 QdW Qam Qab Qad Qae QU.
Import panProps.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Example Yhqc:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",panLang.One)],(getter,panLang.One)) /\YeH(strlit "get_account")=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi.
Theorem Yhqd {F}(en t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes(watch:word 64->Prop) (Q:state 64 F->Prop)lower ret:
let reg:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes in
(forall u v h top,mapped u ->reg u ->table_heap_frame u v h top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->Q u ->Q v) ->
mapped en ->Q en ->reg en ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->
lower<=clock v ->reg u ->Q u ->reg v/\Q v/\forall a,watch a ->memory v a=memory u a) ->
evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
reg t/\Q t/\forall a,watch a ->memory t a=memory en a.
Proof.
intros reg Preserve M InitialQ Init Owned Room Before Sites Run Cut.
set(P:=fun x:state 64 F=>reg x/\Q x/\forall a,watch a ->memory x a=memory en a).
set(R:=fun x:state 64 F=>exists y,mapped y/\P y/\Yy x=Yy y/\memaddrs x=memaddrs y/\be x=be y).
assert(Intro:forall x,mapped x ->P x ->R x)by(intros x Mx Px;exists x;auto).
assert(Heap:forall x,R x ->exists hp,Yo x hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yz).
{ intros x(y&My& ((Group&_) &_) &Data&_);destruct Group as(h&os&fs&ws0&Ptr&Al&Max&_).
exists h;split;[unfold Yo;rewrite(f_equal snd Data:globals x=globals y);exact Ptr|auto]. }
assert(Carry:forall u v hp top,mapped u ->P u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->
FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->
FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->P v).
{ intros u v h top Mu(Ru&Qu&Words)Frame High Names Ix;split;[exact(YgG u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mu Ru Owned Room Frame Names Ix)|].
split;[exact(Preserve u v h top Mu Ru Frame High Qu)|].
pose proof(proj1 Ru)as(h0&os&fs&warm&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(table_heap_before _ _ _ _ Frame)as H;pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as<-.
intros a A;rewrite(table_older_words _ _ _ _ Frame);[exact(Words a A)|pose proof(Before a A);pose proof(Fits _ _ Owned);lia]. }
assert(Extract:forall x,R x ->P x).
{ intros x(y&My&Py&Data&Dom&Byte).
destruct(Heap y(Intro y My Py))as(h&Ptr&Al&Max).
pose proof(f_equal snd Data:globals x=globals y)as G;pose proof(f_equal fst Data:memory x=memory y)as Mem.
apply(Carry y x h h My Py);[constructor;[exact Ptr|unfold Yo;now rewrite G|exact Al|lia|now rewrite G|now rewrite G|exact Dom|exact Byte|intros;now rewrite Mem]|intros a _;now rewrite Mem|now rewrite G|now rewrite G]. }
assert(Same:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v).
{ intros u v Data Dom Byte(y&My&Py&D&B&E);exists y;exact(conj My(conj Py(conj(eq_trans Data D)(conj(eq_trans Dom B)(eq_trans Byte E))))). }
assert(Act:forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->R u ->R v).
{ intros b u v value Kind At Ex Ru;destruct(Extract u Ru)as(Reg&Q0&W).
pose proof(YaO _ _ _ _ At)as T;rewrite Run,Ex in T;cbn[snd]in T.
destruct(Sites b u v value Kind At Ex ltac:(lia)Reg Q0)as(End&Qend&Move).
apply(Intro v(YQ _ _ _ _ Ex(path_mapped _ _ _ _ M At)));exact(conj End(conj Qend(fun a A=>eq_trans(Move a A)(W a A)))). }
apply(Extract t);refine(YfvX en t R ret M(Intro en M(conj Init(conj InitialQ(fun _ _=>eq_refl))))Same Heap _ _ _ Run).
- intros u v h top Mu Mv Ru Frame High A I;exact(Intro v Mv(Carry u v h top Mu(Extract u Ru)Frame High A I)).
- intros site args Here x body ls rt r y At Rx Enter Body Flow;pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YcF x y _ args body ls rt r C(proj2 Yhqc)Enter Body Flow)as(value& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yai x _ _ _ _ _ _ _ _ C(proj1 Yhqc)L)as ->.
exact(Act getter _ y value(or_introl eq_refl)(YbK _ _ _ _ _ _ _ _ _ At Here Enter)Body(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)).
- intros u v value At Ru Body;exact(Act commit u v value(or_intror eq_refl)At Body Ru).
Qed.
End QcGX.

Module QcGY.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QY QT QU QQ Qab QdG Q4y Qag Qaf Qao QJ QN.

Import QzM Qm6.
Local Opaque evaluate Yi.
Local Example prologue_move_decl:
exists amount,FLOOKUP Yi(strlit "move_ether")=
Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",amount)],
(Yh guestFn_move_ether,One)).
Proof. eexists;vm_compute;reflexivity. Qed.


Local Lemma Yhqe {F}(s:state 64 F)msg off value:
Ya s(strlit "msg")msg ->eval s(panLang.Load One(increment(strlit "msg")(n2w off)))=Some(ValWord value) ->
memaddrs s(msg+n2w off)%w.
Proof.
intros M E;cbn[eval]in E;rewrite(Ybd _ _ _ _ M)in E;cbn[ValWord mem_load mem_load_f is_wf_shape]in E.
destruct(classical_dec _);[assumption|discriminate].
Qed.

Theorem Yhqf {F}(p x:state 64 F)q args body ls rt ev msg from dst:
mapped p ->reached prologue p q x ->YN q(strlit "move_ether")args ->
FLOOKUP(globals p)(strlit "ev")=Some(ValWord ev) ->memaddrs p(ev+n2w 112)%w ->Yj p ev 112=Word msg ->
Yj p msg 16=Word from ->Yj p msg 32=Word dst ->
entry_call x(strlit "move_ether")args body ls rt ->
body=Yh guestFn_move_ether/\Ya(set_locals ls(dec_clock x))(strlit "sender")from/\
Ya(set_locals ls(dec_clock x))(strlit "recipient")dst.
Proof.
intros M At Here Ev Dom Link Src Dst Enter.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Ydcb p x q _ msg(proj1 M)At Here(YWs _ _ _ Ev Dom Link))as Named.
pose proof(YdcW p x q args(proj1 M)At Here)as Eq;subst args.
destruct prologue_move_decl as(amount&Decl).
destruct(Ydh x _ _ _ _ _ _ _ _ 0%nat _ _(proj1 Mx)Enter Decl eq_refl eq_refl)as(w&_&S&_).
destruct(Ydh x _ _ _ _ _ _ _ _ 1%nat _ _(proj1 Mx)Enter Decl eq_refl eq_refl)as(w' &_&T&_).
assert(D:memaddrs p=memaddrs x)by(now rewrite(proj2 M),(proj2 Mx)).
destruct(Y7U p x q _ body ls rt ev msg from dst M At Here Ev Dom Link
ltac:(rewrite D;exact(Yhqe x msg 16 w Named S))Src
ltac:(rewrite D;exact(Yhqe x msg 32 w' Named T))Dst Enter)as(B&_&H).
exact(conj B H).
Qed.
End QcGY.

Module Q9B.
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QcG7 QaV QA4 QbI Qau Qb3j Q1e QR7 Qh4 QcJ QT QG QQ QJ Qaf Qab Qad QgE Qaq Qar QaA QbG.
Open Scope N_scope.

Import SourceSemantics.
Import Qb3O Qb3N Qcw Qai Qd0 Qan QaR Qgo QcB Qf7 Qgg Qaa Qao Qbq QU Qae Qb1.
Import panProps.

Import Qb3M Qaj QiD.
Import finite_map.
Import string.
Import mlstring.
Import Qbs QCR Qb3l QdA QsI QcI Qbp.
Import panLang.
Import QgI QS7 Q8Q QNR QdP Qbw Qb3k QYg QTd Qas Qa5.
Local Opaque evaluate Yi guestAst.
Lemma YTC {F}(s t:state 64 F)bs tx msg fence first owns h:
Y7 s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->Yo s h ->
commit_rows s tx fence ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a) ->
storage_before t tx fence/\YO5 t tx h.
Proof.
intros R Low Ptr(Storage&bound&Hb&Acct)Dom Byte Ts Keep.
pose proof R as(h0&os&fs&ws&H&_&_&Bt&Tf&Fm&Mf&First&_).
unfold Yo in Ptr,H,Hb;rewrite Ptr in H,Hb;injection H as<-;injection Hb as<-.
split.
- refine(YC3 s t tx fence Storage Dom Ts _);intros;apply Keep;lia.
- exact(YerI s t bs tx msg fence first owns h R Low ltac:(lia)Acct Dom Byte Keep).
Qed.

Lemma Yhqg {F}(s:state 64 F)tx h top:
YO5 s tx h ->w2n h<=w2n top ->YO5 s tx top.
Proof.
intros(r&Slot&L&Wd&Wide&Live)Le;exists r;split;[exact Slot|split;[exact L|split;[exact Wd|split;[exact Wide|]]]].
exact(YfF s s h top _ _ _(table_lanes r)_ Live Le Wd eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
Qed.

Lemma YOb {F}(s z:state 64 F)bs tx msg fence first owns h top:
Y7 s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->
table_heap_frame s z h top ->commit_rows s tx fence ->commit_rows z tx fence.
Proof.
intros R Protect Frame Q.
destruct(YTC s z bs tx msg fence first owns h R Protect(table_heap_before _ _ _ _ Frame)Q
(table_memory_domain _ _ _ _ Frame)(table_byte_order _ _ _ _ Frame)(table_transaction_pointer _ _ _ _ Frame)
(fun a _ H=>table_older_words _ _ _ _ Frame a H))as(Storage0&Acct).
split;[exact Storage0|exists top;split;[exact(table_heap_after _ _ _ _ Frame)|exact(Yhqg z tx h top Acct(proj1(table_heap_span _ _ _ _ Frame)))] ].
Qed.

Theorem regular_account_read(body:prog 64)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val:
YUs body ->YeR Ylh(phrase_tree_check YSA Y6V 7)body=true ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let registered:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->
wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->
evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(exists key,Ya en(strlit "addr")key/\Yb5 20 owns key) ->
Yeqx en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch body ->
registered en ->commit_rows en tx fence ->
commit_rows mid tx fence/\registered mid/\forall a,watch a ->memory mid a=memory en a.
Proof.
intros Source Checked D start registered U P Nib Sponge Pl Root At Run Cut Room Before Sub Key Updates Init Storage.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Protect:owns(n2w 88)(w2n bs+80-88)).
{ apply Sub;left;left;left;unfold Ybq;right;right;right;right;right;auto. }
refine(Yer1 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)owns watch Room(Sub _ _(or_intror(conj eq_refl eq_refl)))Before
body Checked(fun s=>commit_rows s tx fence)mid val _ _ _ Me Run Cut Updates Init Storage).
- intros s z h top Reg Frame Q.
exact(YOb s z bs tx msg fence first owns h top(proj1 Reg)Protect Frame Q).
- intros site f args x child ls rt r z ->Visit Here Enter call Ev Flow Cut0 R(S&h&Ptr&A).
destruct(YerK body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns h Source Me Sub Key site args x child ls rt r z Visit Here Enter Ev Flow Cut0 R(conj S A))as(Sz&Az).
pose proof(proj1(proj1 Updates site _ args x child ls rt r z eq_refl Visit Here Enter Ev Flow Cut0 R))as Rz.
pose proof(proj1 Rz)as(top&_&_&_&H&_).
split;[exact Sz|exists top;exact(conj H(YN2 z bs tx msg fence first owns h top(proj1 Rz)H Az))].
- intros child x z v Kind To Ev End Reg Q.
destruct(proj2 Updates child x z v Kind To Ev End Reg)as(Rz&_).
pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&_&Max&TxLo&_&Fm&Ff&Fh&_&Ts&_).
pose proof(proj1 Rz)as(h0&os0&fs0&ws1&Top&_&_&_&_&_&_&_&_&TsZ&_).
pose proof(Yn _ _ _ _ _ _ At To)as Visit.
destruct(wrapper_path_nibble input ctxt s0 k lower body en msg packet child x pl D Root To Nib)as(nib&Bound&Gap).
pose proof(YP _ _(proj1 M)_ _ Visit)as Code.
enough(Pair:storage_before z tx fence/\YO5 z tx h).
{ split;[exact(proj1 Pair)|exists h0;exact(conj Top(YN2 z bs tx msg fence first owns h h0(proj1 Rz)Top(proj2 Pair)))]. }
refine(YTC x z bs tx msg fence first owns h(proj1 Reg)Protect Ptr Q(proj1(evaluate_invariants _ _ _ _ Ev))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Ev))))(eq_trans TsZ(eq_sym Ts))_).
intros a L H;destruct Kind as[->| ->].
+apply(YjQ x z a v Code);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia)Bound);try assumption;lia.
+apply(YDq x z a v Code);[|exact Ev].
apply(YDG input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.
End Q9B.

Module QcGZ.
Import Qbs.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaV QA4 QbI Qau Qb3j Q1e Qh4 QcJ QT QG QQ QJ Qaf Qab Qad QgE Qaq Qar QaA QbG.
Open Scope N_scope.

Import SourceSemantics Parameters.
Import Qb3O Qb3N Qcw Qai Qd0 Qan QaR Qgo QcB Qf7 Qgg Qaa Qao Qbq QU Qae Qb1.
Import panProps.

Import Qb3M Qaj QiD.
Import finite_map.
Import string.
Import mlstring.
Import QCR QcG8 QdA QsI QcI Qbp.
Import panLang.
Import QgI QS7 QdP Q8Q QNR Qag QaH Qbw.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import QcG9 Q1e Q9B QJ5 QYg QcGA QcGX QYR QcGG Q1R QB9 QbLm QdC QaC Qaz QY Qb8N QgG QN.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Opaque evaluate Yi guestAst.
Theorem Yhqh input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word64->Prop) (high:word64->Prop)en t ret sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower move en msg packet ->reached QG.entry_call start move en ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet) ->
(forall b len,base b len ->owns b len) ->(forall a,watch a ->exists b len,owns b len/\YB b len a) ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Yb5 20 owns sender ->Yb5 20 owns recipient ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+YJ)) ->
Ybt en log ->YbM bs tx log bo arr floor ->
(forall a,high a ->scratchStart<=w2n a) ->
(forall u v value key,reached move en getter u ->wrapper_packet_origin start lower getter u msg packet ->
Ya u(strlit "addr")key ->Yb5 20 owns key ->reg u ->evaluate(getter,u)=(Some(panSem.Return value),v) ->lower<=clock v ->
forall a,high a ->memory v a=memory u a) ->
commit_rows en tx fence ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
reg t/\(commit_rows t tx fence/\forall a,high a ->memory t a=memory en a) /\forall a,watch a ->memory t a=memory en a.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor Origin Root Room Range Sub Covered Sender Recipient QS QR Away Names Geo High ReadHigh InitialRows Init Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Globals:forall b u,reached move en b u ->forall key,List.In key transfer_table_bindings ->FLOOKUP(globals u)key=FLOOKUP(globals en)key).
{ intros b u At;exact(Ym3 en u move b(or_intror(or_intror eq_refl))(proj1 Me)At). }
assert(J:forall b u,reached move en b u ->Ybt u log).
{ intros b u At;destruct Names as(A&B);split;rewrite(Globals b u At);try assumption;cbn[transfer_table_bindings List.map List.In];tauto. }
assert(Protect:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;left;unfold Ybq;right;right;right;right;right;auto).
refine(Yhqd en t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _ watch(fun s=>commit_rows s tx fence/\forall a,high a ->memory s a=memory en a)lower ret
ltac:(intros s z h top _ R Frame Upper(C&W);split;[exact(YOb s z bs tx msg fence first owns h top(proj1 R)Protect Frame C)|intros a A;exact(eq_trans(Upper a(High a A))(W a A))])
Me(conj InitialRows(fun _ _=>eq_refl))Init(Sub _ _(or_intror(conj eq_refl eq_refl)))Room(fun a W=>proj2(Range a W))_ Run Cut).
intros b u v value[->| ->]At Body Time Reg(Rows&Held).
- assert(O:wrapper_packet_origin start lower getter u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex&C&N&Hp&Earlier);exists o,ls,ret0.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier At))))))). }
assert(Key:exists key,Ya u(strlit "addr")key/\Yb5 20 owns key).
{ destruct(YQ9 en u sender recipient(proj1 Me)At Sender Recipient)as[A|A];[exists sender|exists recipient];auto. }
destruct Key as(key&Addr&Operand).
pose proof(registered_account_read_updates getter(or_introl eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch u v value key D U P Nib Sponge Bl Arr Floor O(Yn _ _ _ _ _ _ Root At)Body Time Room Range Sub Covered Addr Operand)as Updates.
destruct(regular_account_read getter input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch u v value
(or_intror(or_introl eq_refl))nonce_getter_checked D U P Nib Sponge Bl O(Yn _ _ _ _ _ _ Root At)Body Time Room
(fun a W=>proj2(Range a W))Sub(ex_intro _ key(conj Addr Operand))Updates Reg Rows)as(Next&End&W).
exact(conj End(conj(conj Next(fun a A=>eq_trans(ReadHigh u v value key At O Addr Operand Reg Body Time a A)(Held a A)))W)).
- assert(Key:exists key,Ya u(strlit "addr")key/\Yb5 20 owns key).
{ destruct(YMQ en u sender recipient(proj1 Me)Sender Recipient At)as[A|A];[exists sender|exists recipient];auto. }
destruct Key as(key&Addr&Operand);destruct Geo as(BL&LB&BA&AT&AF);destruct(J _ u At)as(Ju&Cap).
set(keep:=fun a=>watch a \/high a).
assert(Below:w2n tx<=scratchStart).
{ pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&_&Max&Bt&Tf&Fm&Mf&End&_).
change(w2n h<=scratchStart)in Max;lia. }
destruct(YfsH u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns keep key value
(path_mapped _ _ _ _ Me At)Addr Operand Sub Room
(fun a K=>match K with or_introl A=>or_intror(Covered a A)|or_intror A=>or_introl(High a A)end)
ltac:(intros a[W|A];[exact(Away a W)|pose proof(High a A);lia])BL ltac:(lia)ltac:(lia)ltac:(lia)Ju Cap Reg Rows Body)as(Next&End&W).
exact(conj End(conj(conj Next(fun a A=>eq_trans(W a(or_intror A))(Held a A)))(fun a A=>W a(or_introl A)))).
Qed.
End QcGZ.

Module QcGa.
Import Base.
Import words.
Import string.
Import Parameters.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qiq Qgu QT Qax QaT Qck QmN Qbl QcT QQ QaL QfM Qai Qcz Qac Qag Qaf Qao QJ QcP Qb7 QbH QN QG QjX Qav.

Open Scope N_scope.

Local Abbreviation YjW:= (Yh guestFn_frame_start).
Local Definition startup_name(f:funname) :=bool_decide(f=strlit "frame_start").
Local Definition startup_body_mark(p:prog 64) :=
match p with Dec k _ _(Dec d _ _(Seq(Call _ f _)_)) =>
bool_decide(k=strlit "err")&&bool_decide(d=strlit "done")&&bool_decide(f=strlit "frame_prologue")
|_=>false end.
Local Definition startup_call_mark p:=Yb5y(strlit "frame_start")p.
Definition Yhqi(p:prog 64) :=
match p with
|Seq a(panLang.Return(Const w))=>Yb5y(strlit "frame_start")a&&bool_decide(w=n2w 0)
|_=>false end.
Local Definition startup_tail_mark p:=Yb61 p||Yhqi p.

Local Example startup_origins_checked:
YBf startup_body_mark Ymj startup_name/\
YBf startup_call_mark startup_tail_mark Ymj/\
excludes_site(YhU startup_body_mark Ymj)(fun _=>true)QG.entry_call=true/\
excludes_site(YhU startup_call_mark startup_tail_mark)(fun _=>true)QG.entry_call=true/\
startup_body_mark QG.entry_call=false/\startup_call_mark QG.entry_call=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Definition invokes_startup(p:prog 64) :=
match p with Call _ f _|DecCall _ _ f _ _=>startup_name f|_=>false end.

Local Example only_startup_call:
List.forallb startup_call_mark(YeZ invokes_startup QG.entry_call)=true.
Proof. vm_compute;reflexivity. Qed.

Local Example startup_body_checked:startup_body_mark YjW=true.
Proof. reflexivity. Qed.

Local Lemma child_start_tail_exact p:
Yhqi p=true ->p=Qgu.YWI.
Proof.
unfold Yhqi;intro Mark.
repeat match type of Mark with context[match ?q with _=>_ end]=>destruct q;try discriminate Mark end.
apply andb_true_iff in Mark as(Call&Zero).
apply Yb62 in Call;apply bool_decide_spec in Zero.
subst;reflexivity.
Qed.

Local Opaque Yi evaluate.

Theorem Yhqj {F}(start entry:state 64 F):
code start=Yi ->reached QG.entry_call start YjW entry ->
exists caller,Yl entry=Yl caller/\
(reached QG.entry_call start Ycg caller \/
reached QG.entry_call start Qgu.YWI caller).
Proof.
intros Code Visit.
destruct startup_origins_checked as((D0&P0) & (D1&P1) &E0&E1&Off0&Off1).
destruct(Yf8 _ _ _ D0 P0 _ _ _ _ Code E0 Off0 Visit
startup_body_checked)as(p&s&At&Edge& [Impossible|(f&args&ls&rt&Name&Call&Enter& ->)]);
[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
assert(Mark:invokes_startup p=true).
{ destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];reflexivity. }
pose proof(Yc5 invokes_startup _ _ _ _ Code At Mark)as Member.
pose proof(proj1(List.forallb_forall _ _)only_startup_call _ Member)as Exact.
apply Yb62 in Exact.
change(p=start_call)in Exact;subst p.
destruct(Yf8 _ _ _ D1 P1 _ _ _ _ Code E1 Off1 At
eq_refl)as(parent&pre&Path&InTail& [Tail|(g&a&l&r&Bad&_)]);[|discriminate Bad].
unfold startup_tail_mark in Tail;apply orb_true_iff in Tail as[Root|Child].
- apply Yb65 in Root;subst parent.
exists s;split;[reflexivity|left].
change(child_run(Seq start_call Yu8)pre start_call s)in InTail.
inversion InTail;subst;exact Path.
- apply child_start_tail_exact in Child;subst parent.
exists s;split;[reflexivity|right].
unfold Qgu.YWI in InTail.
inversion InTail;subst;exact Path.
Qed.

Local Example startup_arena_observed:
forallb(YaG startup_body_mark YlV)(functions guestAst)=true/\
forallb(YaG startup_body_mark Yje)(functions guestAst)=true/\
excludes_site startup_body_mark Yje YfX=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem Yhqk {F}(start entry:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
reached QG.entry_call start YjW entry ->lower<=clock entry ->Y8 entry.
Proof.
intros Map Base Standalone Saved Visit Low.
destruct startup_arena_observed as(A&I&M).
exact(YkR startup_body_mark start entry YjW lower
A I eq_refl eq_refl M ltac:(intros tag;destruct tag;reflexivity)ltac:(intros;reflexivity)
Map Base Standalone Saved startup_body_checked Visit Low).
Qed.
End QcGa.

Module QcGb.
Import Base.
Import list.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qah Qci Qos Qdv Qaf Qao QJ Qaa QN Qa2 QG.

Open Scope N_scope.

Local Definition mentions mark p:=List.existsb mark(Qci.callees p).






Local Opaque Yi.






Local Definition prologue_name:=strlit "frame_prologue".
Local Definition dispatch_name:=strlit "run_precompile".
Local Definition named(k f:funname):=bool_decide(f=k).
End QcGb.

Module QcGc.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QaNN Qch QkY Qgu QT Qah Qda Qau Qap QcGa Qbr Qaj QaM Qos Qea QaY QQ Qnc QFn Qai QoD QcGb Qaf QfW Qao QJ Qac Qag QqY Qaa QcP Qb7 QN QG Qjy Qam Qay QbX Qav QlX QqS QAD.

Open Scope N_scope.

Local Abbreviation child_body:= (Yh guestFn_start_child).
Local Definition child_start_edges:=
[declaration_tail]++List.repeat seq_second 6++[binding_tail]++List.repeat seq_second 8.

Local Example child_start_route_checked:
unique_route child_start_edges Yhqi child_body Qgu.YWI/\
spine_check child_start_edges Yhqi Y00 child_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Definition Yhql:=before_mark Y00 YmC.
Local Definition Yhqm(f:funname):=bool_decide(f=strlit "state_snapshot").

Local Definition Yhqn:=List.map strlit["cur_cont";"frame_mem_ptr";"scratch_ptr"].

Local Example child_prep_keeps_order_keys:
List.forallb(fun k=>List.forallb(entry_ok k Yhqm)(functions guestAst) &&
keeps_key k Yhqm Yhql)Yhqn=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate Yi.

Local Lemma Yhqo {F}(en caller:state 64 F):
code en=Yi ->YcE8 caller YmC en ->
forall key,List.In key Yhqn ->FLOOKUP(globals caller)key=FLOOKUP(globals en)key.
Proof.
intros Code Path key Member.
destruct(YfH _ _ _ _ _ Path)as(finish&Run&Same).
pose proof(proj1(List.forallb_forall _ _)child_prep_keeps_order_keys key Member)as C.
apply andb_true_iff in C as(Table&Kept).
rewrite<-(f_equal snd Same:globals finish=globals caller).
exact(Yap key Yhqm Table(Yhql,en)Code Kept _ _ Run).
Qed.

Local Lemma Yhqp {F}(start caller:state 64 F):
code start=Yi ->
reached QG.entry_call start Qgu.YWI caller ->
Ybpc(globals caller).
Proof.
intros Code At.
destruct child_start_route_checked as(Route&Stops).
destruct(YeF _ _ _ _ _ _ Route Code At)as(en&Origin&Follow).
pose proof(YP _ _ Code _ _ Origin)as Ce.
pose proof(Ytx _ _ _ _ _ _ _ Route Stops Ce Follow)as Path.
change(YcE8 caller(Dec(strlit "csnap")One(Const(n2w 0))
(Seq Yge YcQm))en)in Path.
pose proof(Y0q Y00 Yap1 caller en(strlit "csnap")One(Const(n2w 0))
(Seq Yge YcQm)(n2w 0)eq_refl eq_refl Path)as Enter.
destruct(Yb4G Y00 Yap1 caller _ Yge YcQm
eq_refl Enter)as(checked&Prefix&Rest).
destruct(Yb4G Y00 Yap1 caller checked YcQk _
eq_refl Rest)as(guarded&Guard&Tail).
pose proof(YcEA caller guarded _ Tail)as Before.
destruct(Yb4G Y00 Yap1 caller guarded YcQl YmC
eq_refl Before)as(setup&Open&After).
assert(Cguard:code guarded=Yi).
{ rewrite(evaluate_code_invariant _ _ _ _ Guard),(evaluate_code_invariant _ _ _ _ Prefix);exact Ce. }
destruct(YbC _ _ guarded setup None Open Logic.I)
as(vs&body&ls&rt&value&out&Args&Lookup&Run&_& ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cguard Yadf Lookup)as ->.
pose proof(Ybpd(set_locals ls(dec_clock guarded))out value Cguard Run)as(_&rec&Current&Order).
set(z:=set_locals(locals guarded)out)in*.
assert(Cz:code z=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)Cguard).
pose proof(Yhqo z caller Cz After)as K.
exists rec;split.
- rewrite K;[exact Current|left;reflexivity].
- destruct Order as(fp&sp&Fp&Sp&Le).
exists fp,sp;split;[rewrite K;[exact Fp|right;left;reflexivity]|split].
+rewrite K;[exact Sp|right;right;left;reflexivity].
+exact Le.
Qed.







Local Transparent Yi.
End QcGc.

Module QcGd.
Import QZ4 Qao Qab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbAO QbAT Qjt Qj4 QdG QG Qaf QJ Qa2 QGR QaT QkT Qah Qaa Qm6 QQ QT QN Qap.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).

Import QbAb Qyg QbAq QafN Qbg QfI Qag QlW Qaw Qac Qay QaB QmG Qat QaE Qb56 QaF Qjt QbAr Qax Ql3 QcG Qcs QbN Qft Qan2 QfO QaS QbAK QbAs.
Local Definition tail_test(p:prog 64):=match p with Seq(Call _ f _)_=>bool_decide(f=strlit "log_append")|_=>false end.
Local Definition log_args:list(exp 64):=[Var Global(strlit "ev");Var Local(strlit "log")].
Local Definition log_site:prog 64:=Call(Some(None,None))(strlit "log_append")log_args.
Local Definition payload:=match emitter with DecCall _ _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Local Definition test:=match emitter with DecCall _ _ _ _(Seq p _)=>p|_=>panLang.Skip end.
Local Example tail_checked:returned_tail tail_test payload=Some(Seq log_site(panLang.Return(Const(n2w 0)))).
Proof. reflexivity. Qed.
Local Opaque evaluate Yi.
Lemma Yhqq {F}(en t:state 64 F)rv:
mapped en ->evaluate(emitter,en)=(Some(panSem.Return rv),t) ->
memory t=memory en \/exists x body ls rt v z,reached emitter en log_site x/\
QJ.entry_call x(strlit "log_append")log_args body ls rt/\
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) /\memory t=memory z.
Proof.
intros M Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _(reached_root emitter en)Run)
as(vs&b&ls&sh&w&z&last&Args&Look&_&Reader&At&Tail& ->).
change(evaluate(Seq test payload,set_var(strlit "z")w(set_locals(locals en)z))=(Some(panSem.Return rv),last))in Tail.
change(lookup_code(code en)(strlit "u256_is_zero")vs=Some(b,(ls,sh)))in Look;rewrite(proj1 M)in Look.
pose proof(@Yta F 2(strlit "u256_is_zero")eq_refl vs b ls sh Look(set_locals ls(dec_clock en))z _(proj1 M)Reader)as Read.
destruct(YK5 _ _ _ _ _ Tail)as[Zero|(u&Gate&Rest)].
- left;unfold test in Zero;cbn[Yh guestFn_emit_transfer_log body]in Zero.
rewrite evaluate_eqn in Zero;cbn[evaluate_body]in Zero.
lazymatch type of Zero with context[match eval ?s ?e with _=>_ end]=>destruct(eval s e)as[[[k]| |]|]eqn:Cond in Zero end;try discriminate Zero.
destruct(negb _)in Zero;rewrite evaluate_eqn in Zero;cbn[evaluate_body eval]in Zero;injection Zero as<- <- ||discriminate Zero.
exact(f_equal(fun o=>fst o)Read).
- right;pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Gate))as Ru.
destruct(YfFd _ _ _ tail_checked _ en u last rv Ru Rest)as(x&fin&Rx&Split&Back).
destruct(YaD log_site _ _ _ _ eq_refl Split)as(done_&Call&End);apply Ypb in End;subst fin.
destruct(YaN YI log_site x)as(cost&Work).
destruct(YCu _ _ _ _ _ Call Work)as(lvs&lb&ll&lr&v&z' &_&A&L&B&_& -> &_).
assert(Tick:clock x<>0).
{ intro C;unfold log_site in Call;rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call;rewrite A,L,C in Call;discriminate. }
exists x,lb,ll,lr,v,z';split;[exact(reached_child _ _ _ _ _ _ Rx(seq_left_run _ _ _))|].
split;[exists lvs;auto|split;[exact B|exact(f_equal memory Back)]].
Qed.

Import QZ QY QU Qad Qae Qce.
Local Example heap_checks:forallb(YaG YfFh writer_family)(functions guestAst)=true/\
YjS[]emitter=true/\YhI emitter=true/\excludes_site YlQ Yl2 emitter=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example ev_check:keeps_key(strlit "ev")YmA emitter=true.
Proof. vm_compute;reflexivity. Qed.
Local Example append_decl:FLOOKUP Yi(strlit "log_append")=
Some([(strlit "e",One);(strlit "log",One)],(Yh guestFn_log_append,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem Yhqr input ctxt s0 k en t parent cursor hp rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start emitter en ->YH parent ->YF en parent ->
Yo en hp ->w2n hp<=w2n Yz ->YgM en parent cursor ->scratchStart<=w2n cursor ->
evaluate(emitter,en)=(Some(panSem.Return rv),t) ->YZ3 t parent(w2n cursor+1).
Proof.
intros D start M Enter Fr Ev H Hi Fresh Lower Run.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(Yhqq en t rv Me Run)as[Same|(x&b&ls&rt&v&z&At&E&Ex&Same)].
- exact(Yf91 en t parent _ Same(YfDq en parent cursor Lower Fresh)).
- pose proof(YP _ _(proj1 Me)_ _ At)as Cx.
destruct(YfFe input ctxt s0 k en x log_site log_args parent cursor D(proj1 M)Enter Fr Fresh Lower At(conj eq_refl eq_refl))
as(l&data&Lo&Bounds&End&Field&Data&Count&Cap).
destruct(heap_checks)as(Table&Marks&Pure&NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)_ _ _ _(proj1 Me)NoInit Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
destruct(Ym9 emitter en(w2n hp)(proj1 Me)NoReset YfFh Table Marks Pure
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))log_site x At eq_refl)as(h&Ptr&Bound).
pose proof(eq_trans(proj2(Yak _ _(proj1 active_writer_table)_ _ _ _(proj1 Me)ev_check At))Ev)as Owner.
destruct(Ydh x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E append_decl eq_refl eq_refl)as(w& -> &Read&Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as<-.
destruct(Ydh x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E append_decl eq_refl eq_refl)as(entry&_&_&Log).
destruct(YfDs(set_locals ls(dec_clock x))z parent l data 0 4 h entry v
(path_mapped _ _ _ _ Me At)Fr Ptr(proj2 Bound)Field(conj Data(conj Count Cap))ltac:(lia)ltac:(lia)Bounds End Name Log Ex)
as(_&Scratch).
apply(Yf91 z t parent _ Same);exact(Yf90 z parent(w2n data) (w2n cursor+1)ltac:(lia)Scratch).
Qed.
End QcGd.

Module QcGe.
Import Qah QcR Qak Qac Qam Qb7 Qae Qap QaB.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaV QA4 QbI Qau Qb3j Q1e Qh4 QcJ QT QG QQ QJ Qaf Qab Qad QgE Qaq Qar QaA QbG.
Open Scope N_scope.

Import SourceSemantics.
Import Qb3O Qb3N Qcw Qai Qd0 Qan QaR Qgo QcB Qf7 Qgg Qaa Qao Qbq QU Qae Qb1.
Import panProps.

Import Qb3M Qaj QiD.
Import finite_map.
Import string.
Import mlstring.
Import QCR QcG8 QdA QsI QcI Qbp.
Import panLang.
Import QgI QS7 QdP Q8Q QNR Qag QaH Qbw.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import QcG9 Q1e QcGA QcGX QYR QcGG Q1R QB9 QbLm QdC QaC Qaz QY Qb8N QgG QN.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import Qbs Q4y Qbh Qu1 QcGY QcGZ Q9B QYg QbAr Qjt Qj4 QbFB QbF8 QzM Qe8 QaG QaU QiI QTo Qap QdG QqR QaL QZ QbF Qad Qbn Q5Z QdW QaF QbAT Q1X QX7 QcGO QcGa QcGc Qda QjU Qnc Qjy.
Import Parameters.
Import QbAb QcGd.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Local Abbreviation startup:=(Yh guestFn_frame_start).
Local Opaque Yi evaluate guestAst.
Local Example emitter_decl:FLOOKUP Yi(strlit "emit_transfer_log")=
Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(emitter,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example transfer_quiet:YeH(strlit "move_ether")=true/\YeH(strlit "emit_transfer_log")=true.
Proof. vm_compute;split;reflexivity. Qed.

Import QMD QKw Q1g.

Theorem Yhqs input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word64->Prop)s child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower startup s msg packet ->reached QG.entry_call start startup s ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet) ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len/\YB b len a) ->
(exists dst,Yj s msg 32=Word dst/\Yb5 20 owns dst) ->
YF s child ->YH child ->Yj s child 112=Word msg ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+YJ)) ->
YbM bs tx log bo arr floor ->
(forall en,reached startup s move en ->Ybt en log) ->
(exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n(rec+n2w 103)%w/\w2n rec+104<=w2n child/\YgM s child(rec+n2w 103)%w) ->
commit_rows s tx fence ->YNy s bs tx msg fence first ->
Yfbc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(fun w=>watch w \/w2n child<=w2n w)s lower.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Room Range Sub Covered(dst&Target&QD)Active Fr Link Away Geo Journal(rec&Cur&Low&Gap&FreshS)RowsStart(from&extra&FromS&FromQuery&GroupS)
p To Frame CutP RegP site f args x body ls rt r z Pick Here Visit Enter Run Flow Cut Reg.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root To)as Rp;pose proof(path_mapped _ _ _ _ M Rp)as Mp.
assert(Ap:YF p child)by(change(YF(Yl p)child);now rewrite Frame).
assert(LinkP:Yj p child 112=Word msg)by(exact(eq_trans(f_equal(fun z=>Yj z child 112)Frame)Link)).
assert(Dp:memaddrs p(child+n2w 112)%w)by(exact(Ycf p child 112 Mp Fr ltac:(lia)eq_refl)).
set(decl:=Dec(strlit "msg")One(Yba(strlit "ev")112)(Seq YuK Ykh):prog 64).
assert(Decl:reached prologue p decl p).
{ change(reached(Seq panLang.Skip decl)p decl p);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue p(Seq YuK Ykh)(YCK p msg)).
{ eapply reached_child;[exact Decl|apply dec_run;[exact(YWs p child msg Ap Dp LinkP)|reflexivity]]. }
assert(Pre:reached prologue p YuK(YCK p msg))by(eapply reached_child;[exact Both|constructor]).
set(wide:=fun b len=>owns b len \/extra b len).
assert(Extra:Y7 p bs tx msg fence first extra)by exact(YuN s p bs tx msg fence first extra Frame GroupS).
pose proof(Yqu p bs tx msg fence first owns extra(proj1 RegP)Extra)as Group.
assert(QF:Yb5 20 wide from).
{ destruct FromQuery as(Fit&Words);split;[exact Fit|intros a W;destruct(Words a W)as(b&len&R&Cell);exists b,len;exact(conj(or_intror R)Cell)]. }
assert(From:Yj p msg 16=Word from)by(exact(eq_trans(f_equal(fun z=>Yj z msg 16)Frame)FromS)).
assert(Order:forall a:word64,w2n(rec+n2w 103)%w<w2n a ->Yd7(w2n a)(globals p)).
{ intros a Later;rewrite(f_equal(@globals _ _)Frame:globals p=globals s).
destruct(Yhqj start s(proj1 M)Root)as(caller&Same&Path).
assert(Ordered:Ybpc(globals s)).
{ change(Ybpc(globals(Yl s)));rewrite Same;destruct Path as[R|Ch].
- exact(Ye0H start caller(proj1 M)R).
- exact(QcGc.Yhqp start caller(proj1 M)Ch). }
destruct Ordered as(ptr&Name&fp&sp&Fp&Sp&RangeO);rewrite Cur in Name;injection Name as<-.
rewrite Yq in Later by(pose proof(w2n_lt child);lia).
exists fp,sp;repeat split;try assumption;lia. }
assert(Move:forall site args x body ls rt r z,YN site(strlit "move_ether")args ->
reached prologue p site x ->QJ.entry_call x(strlit "move_ether")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->lower<=clock z ->
Ybs z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
(forall w,w2n(rec+n2w 103)%w<w2n w ->memory z w=memory x w) /\forall w,watch w ->memory z w=memory x w).
{ clear site f args x body ls rt r z Pick Here Visit Enter Run Flow Cut Reg.
intros site args x body ls rt r z Here Caller Enter Run Flow Cut.
pose proof(YbK _ _ _ _ _ _ _ _ _ Caller Here Enter)as At.
pose proof(Yn _ _ _ _ _ _ To At)as Nested.
pose proof(YP _ _(proj1 Mp)_ _ Caller)as Cx.
set(en:=set_locals ls(dec_clock x)).
assert(Rows:commit_rows p tx fence)by(change(commit_rows(Yl p)tx fence);now rewrite Frame).
assert(Dst:Yj p msg 32=Word dst)by(exact(eq_trans(f_equal(fun z=>Yj z msg 32)Frame)Target)).
destruct(Yhqf p x site args body ls rt child msg from dst Mp Caller Here Ap Dp LinkP From Dst Enter)as(-> &Sender&Recipient).
destruct(YcF x z _ _ _ _ _ r Cx(proj1 transfer_quiet)Enter Run Flow)as(value& ->).
assert(O:wrapper_packet_origin start lower move en msg packet).
{ destruct Origin as(o&ls0&rt0&V&E&Ex&Cl&N&Hp&Earlier);exists o,ls0,rt0.
exact(conj V(conj E(conj Ex(conj Cl(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier Nested))))))). }
pose proof(Journal en Nested)as J.
pose proof Group as(h&old&fresh&warm&Ptr&Al&Max&_).
pose proof(YdcT p x site args(proj1 Mp)Caller Here)as Data.
pose proof(f_equal snd Data:globals en=globals p)as G.
assert(F:table_heap_frame p en h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite G|exact Al|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|
exact(eq_trans(proj2(path_mapped _ _ _ _ Mp At))(eq_sym(proj2 Mp)))|exact(reached_byte_order _ _ _ _ At)|].
intros a _;exact(f_equal(fun m=>m a)(f_equal fst Data:memory en=memory p)). }
assert(Full:Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet)).
{ refine(YgG p en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Mp(conj Group(proj2 RegP))
(or_introl(Sub _ _(or_intror(conj eq_refl eq_refl))))Room F _ _);now rewrite G. }
assert(Protect:wide(n2w 88)(w2n bs+80-88))by(left;apply Sub;left;left;left;unfold Ybq;right;right;right;right;right;auto).
pose proof(YOb p en bs tx msg fence first wide h h Group Protect F Rows)as RowsEn.
assert(Down:forall st:state 64 HostMemory.HostMemory,
Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) ->
Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ intros st(Gr&Cat);split;[exact(Yd0 st bs tx msg fence first wide owns(fun b len O=>or_introl O)Gr)|exact Cat]. }
set(high:=fun w:word64=>w2n(rec+n2w 103)%w<w2n w).
enough(B:Ybs z bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\
(commit_rows z tx fence/\forall w,high w ->memory z w=memory en w) /\forall a,watch a ->memory z a=memory en a)
by(destruct B as(Rz& (_&Hi) &Wa);exact(conj(Down z Rz)(conj Hi Wa))).
refine(Yhqh input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide watch high en z value from dst D U P Nib Sponge Bl Arr Floor O(Yn _ _ _ _ _ _ Root Nested)Room Range
(fun b len B=>or_introl(Sub b len B))_ Sender Recipient QF _ Away J Geo ltac:(unfold high;intros;lia)_ RowsEn Full Run Cut).
+intros a W;destruct(Covered a W)as(b&len&R&Fit);exists b,len;exact(conj(or_introl R)Fit).
+destruct QD as(Fit&Words);split;[exact Fit|intros a W;destruct(Words a W)as(b&len&R&Cell);exists b,len;exact(conj(or_introl R)Cell)].
+intros u v val key Read Ou Addr Operand Ru Body Time a Later.
exact(YhqG input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide p u v val key a D U P Nib Sponge Bl Arr Floor Ou Rp
(Yn _ _ _ _ _ _ At Read)(Order a Later)ltac:(unfold high in Later;lia)Body Time Room(fun b len B=>or_introl(Sub b len B))Addr Operand Ru). }
pose proof(Yn _ _ _ _ _ _ Pre Visit)as Caller;pose proof(YbK _ _ _ _ _ _ _ _ _ Caller Here Enter)as At.
pose proof(Yn _ _ _ _ _ _ To At)as Nested.
pose proof(YP _ _(proj1 Mp)_ _ Caller)as Cx.
set(en:=set_locals ls(dec_clock x)).
assert(Re:Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ exact(Yf9 x en bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns eq_refl Reg). }
unfold YfbT in Pick;apply orb_true_iff in Pick as[Transfer|Emit].
- apply bool_decide_spec in Transfer;subst f;destruct(Move site args x body ls rt r z Here Caller Enter Run Flow Cut)as(Rz&Above&W);split.
+split;[exact Rz|intros w[Old|High];[exact(W w Old)|apply Above;rewrite Yq by(pose proof(w2n_lt child);lia);lia]].
+intros owner actual A Name;rewrite(f_equal(@globals _ _)Frame:globals p=globals s),Cur in Name;injection Name as<-.
replace(w2n rec+104)with(w2n(rec+n2w 103)%w+1)by(rewrite Yq by(pose proof(w2n_lt child);lia);lia).
unfold YF in Ap,A;rewrite Ap in A;injection A as<-.
apply(YfDq z child(rec+n2w 103)%w Low).
apply(Ytv p z child(rec+n2w 103)%w Fr).
*change(YgM(Yl p)child(rec+n2w 103)%w);now rewrite Frame.
*intros w Later;rewrite(Above w Later);exact(f_equal(fun m=>m w)(f_equal fst(YdcT p x site args(proj1 Mp)Caller Here))).
- apply bool_decide_spec in Emit;subst f.
destruct(YcF x z _ _ _ _ _ r Cx(proj2 transfer_quiet)Enter Run Flow)as(value& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yai x _ _ _ _ _ _ _ _ Cx emitter_decl L)as ->.
set(floorA:=(rec+n2w 103)%w).
assert(Fresh:YgM p child floorA)by(change(YgM(Yl p)child floorA);now rewrite Frame).
assert(AtEmitter:forall q u actual,reached prologue p q u ->YN q(strlit "emit_transfer_log")actual ->
YgM u child floorA).
{ intros q u actual Path H;apply(Ytv p u child floorA Fr Fresh);intros w Later.
refine(YWB input ctxt s0 k p u q w lower D Rp CutP _ Path(ex_intro _ actual H)).
intros site0 st moveArgs b ls0 sh o t Path0 H0 E Ex Good Time;exact(proj1(proj2(Move site0 moveArgs st b ls0 sh o t H0 Path0 E Ex Good Time))w Later). }
pose proof(YfFg input ctxt s0 k p en z child floorA bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _ watch value D Rp At Ap Fr(AtEmitter site x args Caller Here)Low Re(Sub _ _(or_intror(conj eq_refl eq_refl)))Room(fun a W=>proj2(Range a W))Run)as(Rz&W).
split.
+split;[exact Rz|intros w[Old|High];[exact(W w Old)|]].
exact(YfTH input ctxt s0 k p site x args _ ls rt child floorA w D(proj1 M)Rp Ap Fr Low High AtEmitter Caller Here Enter _ z Run Logic.I).
+intros owner actual A Name;rewrite(f_equal(@globals _ _)Frame:globals p=globals s),Cur in Name;injection Name as<-.
replace(w2n rec+104)with(w2n(rec+n2w 103)%w+1)by(rewrite Yq by(pose proof(w2n_lt child);lia);lia).
unfold YF in Ap,A;rewrite Ap in A;injection A as<-.
destruct(proj1 Re)as(h&os&fs&warm&Ptr&_&Max&_).
refine(Yhqr input ctxt s0 k en z child floorA h value D M
(Yn _ _ _ _ _ _ Rp At)Fr _ Ptr Max(AtEmitter site x args Caller Here)Low Run).
exact(eq_trans(proj2(Yak _ _(proj1 QkT.closed_active_frame)_ _ _ _(proj1 Mp)
(proj1 QkT.prologue_keeps_active)At))Ap).
Qed.
End QcGe.

Module QcGf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Qbj QaR QeH QfH Qb35 Qas Qaq Qbp Qad QbA Qbb Qty Qdf Qem QdV Qje QRc QlS Qab QZ QQ QG QU QaI Qbt QaH Qae Qa5 Qn6 QkI QbR QY Qb9 QaA QcF Qbs QaW Qdc Qbd QaQ QbQ QaO QmQ Qd7.
Open Scope N_scope.

Theorem Yhqt {F}(s t:state 64 F)bs tx msg fence first owns hp top offset:
offset<=168 ->offset<>152 ->offset<>160 ->
Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
(forall k,k=strlit "bs" \/k=strlit "ts" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w offset)%w ->memory t a=memory s a) ->
Y7 t bs tx msg fence first owns.
Proof.
intros OffBound NotAA NotAK Tables Region H Stop Al Span G Dom Byte Keep.
destruct Tables as(h&old&fresh&ws0&Ptr&A&Max&Bl&Tr&Fence&Msg&Top&Bs&Ts&Block&Tx&Warm&Gr&ND&Fits).
unfold Yo in Ptr;unfold Yo in H;rewrite H in Ptr;injection Ptr as<-.
assert(Off:w2n(msg+n2w offset)%w=w2n msg+offset)by(rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Away:forall b k a,YU b k msg 176 ->YB b k a ->a<>(msg+n2w offset)%w).
{ intros b k a S[L U]E;apply(f_equal w2n)in E;rewrite Off in E;destruct S;lia. }
assert(RowWords:forall r,List.In r((old++fresh)++ws0) ->forall b n a,YZ r b n ->YB b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;destruct(proj1 Gr r I)as((Base&W&Wide&Live) &Avoid).
destruct(YcA s hp _ _ _ _ Live Base Wide b k Seg)as(Low&Len&Hi).
specialize(Avoid _ _ _ _ Region Seg);apply Keep;[destruct C;lia|apply(Away b k a);[destruct Avoid;unfold YU;lia|exact C]]. }
assert(Before:forall a,w2n a+8<=w2n msg ->memory t a=memory s a).
{ intros a End;apply Keep;[lia|intros E;apply(f_equal w2n)in E;lia]. }
assert(Bt:List.Forall2(YaR t bs)(block_rows++[YaF])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Before;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tt:List.Forall2(YaR t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Before;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Wt:List.Forall2(YaR t msg)message_access_rows ws0).
{ assert(Move:forall row item,List.In row message_access_rows ->YaR s msg row item ->YaR t msg row item).
{ intros row item[<-|[<-|[]]] ((D&Word) &Len&Str);split;try exact(conj Len Str);split;try(now rewrite Dom);unfold Yj;rewrite Keep;try exact Word.
all:cbn[record_offset];try(rewrite Yq by(pose proof(w2n_lt hp);lia);lia);intros E;apply(f_equal w2n)in E;rewrite Off,Yq in E by(pose proof(w2n_lt hp);lia);lia. }
clear -Warm Move;induction Warm as[|row item more tail R Rs IH];[constructor|constructor;[apply Move;[now left|exact R]|apply IH;intros;apply Move;[now right|assumption]]]. }
assert(Gt:YcY t top owns((old++fresh)++ws0)).
{ apply(YkD s t hp top _ _ Gr(proj1 Span)Dom Byte);intros r b k a I;exact(RowWords r I b k a). }
exists top,old,fresh,ws0;do 15(split;[shelve|]);intros b k O;specialize(Fits b k O);lia.
Unshelve. all:try assumption;try lia;rewrite G by tauto;assumption.
Qed.
End QcGf.

Module QcGg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ QU Qap QZ QY Qi3 QdQ QaF QadK Qam Qak QaK QaG QaO QaB Qay Qr6 QJ Qaf QfF.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QadM QacB QcW Qae Qad Qab QKQ Qa3 Qd3.
Import QavP QavR QoA QBD Qdk Qabt QadN QadL ProtectedGlobal Qah QcGf QcJ QiC Qai QG Qaa Qac Qbp.
Lemma Yhqu {F}(s t:state 64 F)child msg bank err rv a:
mapped s ->YH child ->YF s child ->Ya s(strlit "msg")msg ->Ya s(strlit "prep_reservoir")bank ->Ya s(strlit "perr")err ->
w2n a<scratchStart ->(a=(msg+n2w 48)%w ->memory s a=Word bank) ->evaluate(YxC,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M Fr Ev Msg Bank Err Low Same Run.
change(evaluate(Seq(Store(increment(strlit "msg")(n2w 48))(Var Local(strlit "prep_reservoir")))
(Seq(Store(Yfn(strlit "ev")200)(Const(n2w 0)))(Seq YdE1(Seq YdE2 YdE5))),s)=
(Some(panSem.Return rv),t))in Run.
lazymatch type of Run with evaluate(Seq ?a ?b,?st)=_=>destruct(YaD a b st t rv eq_refl Run)as(u&First&Next)end.
lazymatch type of Next with evaluate(Seq ?a ?b,?st)=_=>destruct(YaD a b st t rv eq_refl Next)as(y&Second&Rest)end.
lazymatch type of Rest with evaluate(Seq ?a ?b,?st)=_=>destruct(YaD a b st t rv eq_refl Rest)as(z&Refill&End)end.
lazymatch type of End with evaluate(Seq ?a ?b,?st)=_=>destruct(YaD a b st t rv eq_refl End)as(last&Halt&Restore)end.
destruct(Ybj _ _ _ _ First)as(Lu&Gu),(Ybj _ _ _ _ Second)as(Ly&Gy).
assert(Eu:YF u child)by(unfold YF;rewrite Gu;exact Ev).
assert(Ey:YF y child)by(unfold YF;rewrite Gy;exact Eu).
destruct(YbH _ _ _ _ _ _(Ybd s _ msg(n2w 48)Msg) (Bank:eval s(Var Local(strlit "prep_reservoir"))=Some(ValWord bank))First)as(_&Written&Wu).
destruct(YbH _ _ _ _ _ _(Ydx u _ child 200 Eu) (eq_refl:eval u(Const(n2w 0))=Some(ValWord(n2w 0)))Second)as(_&_&Wy).
pose proof(YQ _ _ _ _ First M)as Mu;pose proof(YQ _ _ _ _ Second Mu)as My.
destruct(YeGp y z child a My Fr Ey Low Refill)as(Lz&Ez&Wz).
assert(Er:Ya z(strlit "perr")err)by(unfold Ya;rewrite Lz,Ly,Lu;exact Err).
pose proof(YeGq z last child err a(YQ _ _ _ _ Refill My)Fr Ez Er Low Halt)as H.
rewrite(YbkD YdE5 last a(proj1(YQ _ _ _ _ Halt(YQ _ _ _ _ Refill My)))
(fun _=>false)(fun _ _=>false)(fun _=>false)ltac:(intros f vs b ls rt Bad;discriminate Bad)
ltac:(intros p Bad;discriminate Bad)ltac:(intros x e Bad;discriminate Bad)YdE5 eq_refl _ _ _(reached_root _ _)Restore Logic.I).
rewrite H,Wz,Wy by(apply(heap_away_child child a Fr Low);lia).
destruct(classic(a=(msg+n2w 48)%w))as[->|Diff];[rewrite Written;now rewrite Same|apply Wu;exact Diff].
Qed.

Theorem Yhqv {F}(start h t:state 64 F)lower child msg bank rv:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start(lower+1) ->
YC QG.entry_call start(lower+1) ->
reached QG.entry_call start Yj0 h ->lower<=clock h ->
YH child ->YF h child ->Ya h(strlit "msg")msg ->Yz0 h ->
Ya h(strlit "prep_reservoir")bank ->Yj h msg 48=Word bank ->
evaluate(Yj0,h)=(Some(panSem.Return rv),t) ->
(forall k,List.In k Yx5 ->FLOOKUP(globals t)k=FLOOKUP(globals h)k) /\
forall a,w2n a<scratchStart ->memory t a=memory h a.
Proof.
intros M B U P At Time Fr Ev Msg Snap Bank Cell Run.
split;[exact(proj1(YeGu start h t lower child msg rv Yx5 registered_handler_keys_checked M B U P At Time Fr Ev Msg Snap Run))|].
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(YdDz h t _ Run)as(err&Err).
destruct(YdDy h t _ Run)as(Site&End);rewrite(proj2 cleanup_order)in End.
destruct(YaD journal_call YxC h t _ eq_refl End)as(u&Call&Rest).
destruct(YdE8 h u(proj1 Mh)Snap Call)as(Frame&Names).
pose proof(f_equal(@memory _ _)Frame:memory u=memory h)as Mem.
intros a Low;rewrite<-Mem;apply(Yhqu u t child msg bank err rv a(YQ _ _ _ _ Call Mh)Fr).
- change(YF(Yl u)child);now rewrite Frame.
- unfold Ya;now rewrite Names.
- unfold Ya;now rewrite Names.
- unfold Ya;now rewrite Names.
- exact Low.
- intros ->;now rewrite Mem.
- exact Rest.
Qed.

Import QaR QaA QbR.
Theorem Yhqw {F}(start h t:state 64 F)lower child msg bank rv bs pl rows n bo arr tx log buf ws dir floor fence first owns packet bytes:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start(lower+1) ->
YC QG.entry_call start(lower+1) ->
reached QG.entry_call start Yj0 h ->lower<=clock h ->
YH child ->YF h child ->Ya h(strlit "msg")msg ->Yz0 h ->
Ya h(strlit "prep_reservoir")bank ->Yj h msg 48=Word bank ->
evaluate(Yj0,h)=(Some(panSem.Return rv),t) ->
owns packet bytes ->w2n msg+176<=w2n packet ->
Ybs h bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
Ybs t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\
forall a,w2n a+8<=w2n packet ->memory t a=memory h a.
Proof.
intros M B U P At Time Fr Ev Msg Snap Bank Cell Run O Room Reg.
destruct(Yhqv start h t lower child msg bank rv M B U P At Time Fr Ev Msg Snap Bank Cell Run)as(Keys&Words).
pose proof(proj1 Reg)as(hp&os&fs&ws0&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(Fits _ _ O)as Bound.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Heap:table_heap_frame h t hp hp).
{ constructor;[exact Ptr|unfold Yo;rewrite Keys by(now left);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros a End;apply Words;change(w2n hp<=scratchStart)in Max;lia. }
split;[apply(YgG h t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp(path_mapped _ _ _ _ M At)Reg O Room Heap);apply Keys;cbn;tauto|].
intros a End;apply Words;change(w2n hp<=scratchStart)in Max;lia.
Qed.
End QcGg.

Module QcGh.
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
Import QG QJ Qaf QQ Qao Qak Qab QT QN Qay Qe8 QaU Qbq Qdb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qgj QxU Q0d QMt Qeb QbE QbH QaNb Q5k Qaa QU Qam Qah ProtectedGlobal Qa3 Qbf.
Import Qbl Qky QbD QEg Qbv Qc0 QzG Qf8 QL8 Qaab QAo QwX QaAA Qax QUx QaP Qbx QZ QaK QY QjH QE7 QaF Qb3E QaH Qac QHl Qjs.
Local Example create_arm_exits:never_normal Yd42=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yhqx {F} raised root(start en t:state 64 F)child msg ret:
reached root start YaI en ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yan en child 112 msg ->
Yj en msg 24=Word(n2w 0) ->
evaluate(YaI,en)=(Ydt raised ret,t) ->
exists s last,reached root start Yd42 s/\Ya s(strlit "msg")msg/\
Yl s=Yl en/\Yl t=Yl last/\
evaluate(Yd42,s)=(Ydt raised ret,last).
Proof.
intros At Ev(Dom&Link)Zero Run.
rewrite dispatch_reads_message in At,Run.
destruct(Yd7x raised _ _ _ _ _ _ _ Run)as(v&last&Read&Tail&Exit).
rewrite(YeI en child 112 msg Ev Dom Link)in Read;injection Read as<-.
set(s:=set_var(strlit "msg")(ValWord msg)en)in*.
assert(M:Ya s(strlit "msg")msg)by(unfold s;apply YaS).
assert(R:reached root start YbR7 s).
{ eapply reached_child;[exact At|apply dec_run;[exact(YeI en child 112 msg Ev Dom Link)|reflexivity]]. }
rewrite recipient_prefix in Tail,R.
assert(One:forall w,eval s YK3=Some(ValWord w) ->w=n2w 1).
{ intros w G;change(eval s(Cmp Equal YZt(panLang.Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval s YZt)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(YIq s _ 24 v V)as(m&Ptr&T);unfold Ya in Ptr,M;rewrite M in Ptr;injection Ptr as<-.
change(Yj en msg 24=Word v)in T;rewrite Zero in T;injection T as<-.
change(Some(ValWord(n2w 1))=Some(ValWord w))in G;now injection G. }
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval s YK3)as[[[w]| |]|]eqn:G;try(destruct raised;discriminate Tail).
specialize(One w eq_refl);subst w.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Tail.
exists s,last;split.
- eapply reached_child;[eapply reached_child;[exact R|apply seq_left_run]|].
exact(branch_run YK3 Yd42 panLang.Skip s(n2w 1)G).
- split;[exact M|split;[reflexivity|split;[subst t;reflexivity|]]].
destruct(evaluate(Yd42,s))as[[res|]z]eqn:E.
+now inversion Tail.
+exact(False_rect _(YdzT _ create_arm_exits _ _ E)).
Qed.

Import Qnk QbJ.
Import extra.
Definition Y0t:=match Yd42 with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Local Example read_binding:Yd42=DecCall(strlit "pre")One(strlit "get_pre_state_account")[Yd41]Y0t.
Proof. reflexivity. Qed.
Local Example pre_lookup:FLOOKUP Yi(strlit "get_pre_state_account")=Some([(strlit "addr",One)],(Yh guestFn_get_pre_state_account,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yd42 Y0t Yh.
Theorem Yhqy {F} raised root(start s t:state 64 F)msg key ret:
reached root start Yd42 s ->code s=Yi ->Ya s(strlit "msg")msg ->
Yj s msg 32=Word key ->evaluate(Yd42,s)=(Ydt raised ret,t) ->
exists en fin v post last,reached root start(Yh guestFn_get_pre_state_account)en/\
Ya en(strlit "addr")key/\Yl en=Yl s/\
evaluate(Yh guestFn_get_pre_state_account,en)=(Some(panSem.Return v),fin) /\
reached root start Y0t post/\Yl post=Yl fin/\
evaluate(Y0t,post)=(Ydt raised ret,last) /\Yl t=Yl last.
Proof.
rewrite read_binding;intros At C M K Run.
destruct(Yd7w raised _ _ _ _ _ _ _ _ _ _ C(YhN(strlit "get_pre_state_account")eq_refl)At Run)
as(vs&b&ls&rt&v&fin&last&Args&Lookup&In&Read&Post&Tail&Exit).
rewrite C in Lookup;destruct(Yd1 _ _ _ _ _ _ _ _ pre_lookup Lookup)as(w& -> &Addr& ->).
change(match eval s Yd41 with Some a=>Some[a]|None=>None end=Some[ValWord w])in Args.
destruct(eval s Yd41)as[a|]eqn:E;[injection Args as ->|discriminate].
destruct(YIq s _ 32 w E)as(m&L&Cell).
unfold Ya in M,L;rewrite M in L;injection L as<-;rewrite K in Cell;injection Cell as<-.
do 5 eexists;split;[exact In|split;[exact Addr|split;[reflexivity|split;[exact Read|split;[exact Post|split;[reflexivity|split;[exact Tail|exact Exit]]]]]]].
Qed.
End QcGh.

Module QcGi.
Import QY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaF QZ Qap Qae Qbp Qad QJ QQ QG QN QT Qbu QCk Qrq QGY.
Import QbQK QbQN QOt QNR Qbw Qag Qbg QaU QbQO Qab Qaa QbU Qbq QQu ProtectedGlobal Qg7 Qa3 QcR.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_create_finish).
Import Qb8V QU QdP Qao.
Import extra.
Local Opaque evaluate Yi.
Import QcGh Qjs Qnk QbQQ.
Section Caught.
Context {F:Type}(P:state 64 F->Prop)(child:word 64).
Hypothesis Fr:YH child.
Hypothesis Move:forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,Yo x hp/\aligned 3 hp/\w2n hp<=w2n Yz.
Hypothesis Transfer:forall x y hp,mapped x ->table_heap_frame x y hp hp ->
FLOOKUP(globals y)(strlit "bal_accounts")=FLOOKUP(globals x)(strlit "bal_accounts") ->
FLOOKUP(globals y)(strlit "bal_idx_accts")=FLOOKUP(globals x)(strlit "bal_idx_accts") ->(forall a,Yg8U child a ->memory y a=memory x a) ->P x ->P y.
Let live(x:state 64 F):=P x/\YF x child.

Definition Yhqz:=match Y0t with DecCall _ _ _ _ tail=>tail|_=>panLang.Skip end.
Local Example emptiness_binding:Y0t=DecCall(strlit "e")One(strlit "acct_is_empty")[Var Local(strlit "pre")]Yhqz.
Proof. reflexivity. Qed.

Local Example fee_tail_checked:YeR(arithmetic_read_only(arithmetic_reader 5))YoY Yhqz=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yhr0 raised(s t:state 64 F)ret:
mapped s ->live s ->evaluate(Y0t,s)=(Ydt raised ret,t) ->P t.
Proof.
rewrite emptiness_binding;intros M(Ps&Ev)E.
destruct(Yd7w raised _ _ _ _ _ _ _ _ _ _(proj1 M)
(YhN(strlit "acct_is_empty")eq_refl) (reached_root _ _)E)
as(vs&b&ls&rt&v&fin&last&Args&Lookup&In&Read&Post&Tail&Exit).
rewrite(proj1 M)in Lookup.
pose proof(YbQ 5(strlit "acct_is_empty")eq_refl _ _ _ _ Lookup(set_locals ls(dec_clock s))_ _(proj1 M)Read)as Same.
destruct(evaluate_invariants _ _ _ _ Read)as(D&_&Bt&_).
assert(Flow:YaW(Ydt raised ret))by(destruct raised;[reflexivity|exact I]).
lazymatch type of Tail with evaluate(_,?post)=_=>set(u:=post)in*end.
assert(U:mapped u)by exact(YQ _ _ _ _ Read M).
assert(L:live u).
{ split;[apply(Move s u M Same D Bt Ps)|unfold YF;rewrite(f_equal snd Same:globals u=globals s);exact Ev]. }
destruct(Yg8V P child Fr Move Heap Transfer _ fee_tail_checked u _ last U L Tail Flow)as(Pl&_).
assert(Ml:mapped last)by exact(YQ _ _ _ _ Tail U).
apply(Move last t Ml);[exact(f_equal(@Yy F)Exit)|exact(f_equal(@memaddrs 64 F)Exit)|exact(f_equal(@be 64 F)Exit)|exact Pl].
Qed.

Import QaH Qac Qf8 QY Qdk.
Local Example pre_read_active:call_global_check(strlit "ev")(enabled(YFd(strlit "ev")))(Yh guestFn_get_pre_state_account)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yhr1 raised(s t:state 64 F)msg key ret:
mapped s ->YF s child ->Yan s child 112 msg ->
Yj s msg 24=Word(n2w 0) ->Yj s msg 32=Word key ->
evaluate(YaI,s)=(Ydt raised ret,t) ->P s ->
(forall en fin v,reached YaI s(Yh guestFn_get_pre_state_account)en ->
Ya en(strlit "addr")key ->evaluate(Yh guestFn_get_pre_state_account,en)=(Some(panSem.Return v),fin) ->P en ->P fin) ->P t.
Proof.
intros M Ev Link Zero Key Run Ps Read.
assert(Frame:forall u v:state 64 F,mapped u ->Yl v=Yl u ->P u ->P v).
{ intros u v Mu E;exact(Move u v Mu(f_equal(@Yy F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)). }
destruct(Yhqx raised _ _ s t child msg ret(reached_root _ _)Ev Link Zero Run)
as(arm&end1&To&Name&Fa&Fend&Body).
pose proof(path_mapped _ _ _ _ M To)as Ma.
assert(Ka:Yj arm msg 32=Word key)by(exact(eq_trans(f_equal(fun x=>Yj x msg 32)Fa)Key)).
destruct(Yhqy raised _ _ arm end1 msg key ret To(proj1 Ma)Name Ka Body)
as(en&fin&v&post&last&At&Addr&EnFrame&Ex&Post&Pf&Tail&Last).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(YQ _ _ _ _ Ex Me)as Mf.
pose proof(path_mapped _ _ _ _ M Post)as Mp;pose proof(YQ _ _ _ _ Tail Mp)as Ml.
assert(Active:YF post child).
{ unfold YF in*.
etransitivity;[exact(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))Pf)|].
etransitivity;[exact(YbG _ _(@YmP F _)_ pre_read_active en fin _(proj1 Me)Ex)|].
exact(eq_trans(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))(eq_trans EnFrame Fa))Ev). }
assert(Ppost:P post)by(exact(Frame fin post Mf Pf(Read en fin v At Addr Ex(Frame s en M(eq_trans EnFrame Fa)Ps)))).
exact(Frame last t Ml(eq_trans Fend Last)(Yhr0 raised post last ret Mp(conj Ppost Active)Tail)).
Qed.
End Caught.
End QcGi.

Module QcGj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaF Qbq QOt QbQI QbQP QbQQ QcG6 QbQN QY QU QsI QcG3 QcJ QiI QaR QbI Qau Qai QA4 QQ QG QcI Qad QJ Qbw Qag Qac Qab Qaa QaV Qaf Qao QcR QcG4 Qbp QaU QT QN Qap Qae.
Open Scope N_scope.

Import QaV QA4 QbI Qau Qb3j Q1e Qh4 QcJ QT QG QQ QJ Qaf Qab Qad QgE Qaq Qar QaA QbG.
Open Scope N_scope.

Import SourceSemantics.
Import Qb3O Qb3N Qcw Qai Qd0 Qan QaR Qgo QcB Qf7 Qgg Qaa Qao Qbq QU Qae Qb1.
Import panProps.

Import Qb3M Qaj QiD.
Import finite_map.
Import string.
Import mlstring.
Import QCR QcG8 QdA QsI QcI Qbp.
Import panLang.
Import QgI QS7 QdP Q8Q QNR Qag QaH Qbw.

Import QcG9 Q1e.
Local Abbreviation pre_getter:=(Yh guestFn_get_pre_state_account).

Import QcGM Qda QZ QcGA QcGi QaH Qjs Qf8 QvT Qdk Q9B QYg Qbs QjU Qjt QbQQ Qk1 Qa6.
Local Opaque evaluate Yi guestAst Yh.
Theorem Yhr2 input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word 64->Prop)en mid val key raised fr te cursor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let reg:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower YaY en msg packet ->reached QG.entry_call start YaY en ->
evaluate(YaY,en)=(Ydt raised val,mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet) ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len/\YB b len a) ->
YH fr ->scratchStart<=w2n cursor<w2n fr ->YgM en fr cursor ->Yd7(w2n cursor)(globals en) ->YF en fr ->Yan en fr 112 msg ->Yj en msg 8=Word te ->Yj en te 152=Word(n2w 0) ->Yj en msg 24=Word(n2w 0) ->Yj en msg 32=Word key ->Yb5 20 owns key ->reg en ->commit_rows en tx fence ->
reg mid/\(forall a,watch a ->memory mid a=memory en a) /\Yj mid fr 112=Word msg/\commit_rows mid tx fence/\YgM mid fr cursor/\forall a,Yevc fr a ->memory mid a=memory en a.
Proof.
intros D start reg U Pa Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Record Span Logs Order Ev Link Env NoAuth Zero Key Query Init Rows.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
pose proof(Sub _ _(or_intror(conj eq_refl eq_refl)))as Owned.
set(high:=fun a:word 64=>a=(fr+n2w 112)%w \/(w2n cursor<w2n a/\Ye08 fr a) \/Yevc fr a).
assert(Fit:w2n fr+280<=dimword 64).
{ destruct Record as(_&Top&_);change(w2n fr+280<=2965299200)in Top;change(dimword 64)with 18446744073709551616;lia. }
assert(HighRange:forall a,high a ->w2n cursor<=w2n a).
{ intros a[->|[[A _]|(i&In& ->)]];[rewrite Yq by lia;lia|lia|].
assert(i<=232)by(destruct In as[<-|[<-|[<-|[]]]];lia);rewrite Yq by lia;lia. }
assert(Apart:forall a,high a ->Yg8U fr a).
{ intros a[->|[[_ Loc]|(j&J& ->)]];[exact(YXE fr Record)| |].
2:{ intros i I E;destruct J as[<-|[<-|[<-|[]]]],I as[<-|[<-|[<-|[<-|[]]]]];
apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia. }
intros i I E;subst a;destruct Loc as[L|E].
- destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in L by lia;lia.
- apply(f_equal w2n)in E;destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yq in E by lia;lia. }
set(P:=fun s=>reg s/\(forall a,watch a ->memory s a=memory en a) /\(forall a,high a ->memory s a=memory en a) /\commit_rows s tx fence).
assert(Before:forall a,watch a ->w2n a+8<=w2n packet)by(exact(fun a W=>proj2(Range a W))).
assert(Same:forall s t,Yl t=Yl s ->P s ->P t).
{ intros s t E(R&W&L&Rows0);split;[exact(Yf9 s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
split;[intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A))|split;[intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(L a A))|change(commit_rows(Yl t)tx fence);now rewrite E]]. }
assert(Heap:forall s,P s ->exists h,Yo s h/\alignment.aligned 3 h/\w2n h<=w2n Yz).
{ intros s((G&_) &_);destruct G as(h&old&fresh&warm&Ptr&Al&Max&_);exists h;auto. }
assert(Transfer:forall s t h,mapped s ->table_heap_frame s t h h ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->(forall a,Yg8U fr a ->memory t a=memory s a) ->P s ->P t).
{ intros s t h Ms Fr A I Cell(R&W&L&Rows0);split;[exact(YgG s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr A I)|].
split;[|split;[intros a Ha;exact(eq_trans(Cell a(Apart a Ha))(L a Ha))|]].
2:{ refine(YOb s t bs tx msg fence first owns h h(proj1 R)_ Fr Rows0).
apply Sub;left;left;left;unfold Ybq;right;right;right;right;right;auto. }
pose proof(proj1 R)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(table_heap_before _ _ _ _ Fr)as Eq;pose proof(eq_trans(eq_sym Ptr)Eq)as Ident;injection Ident as<-.
intros a K;rewrite(table_older_words _ _ _ _ Fr);[exact(W a K)|pose proof(Before a K);pose proof(Fits packet(w2n stop-w2n packet)Owned);lia]. }
assert(Move:forall s t,mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E Dom B Ps;destruct(Heap _ Ps)as(h&Ptr&Al&Max).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
apply(Transfer s t h Ms);[constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|
now rewrite Gl|now rewrite Gl|exact Dom|exact B|intros a _;now rewrite Mem]|now rewrite Gl|now rewrite Gl|intros a _;now rewrite Mem|exact Ps]. }

destruct(YPf raised en mid fr msg te val(proj1 M)Ev(proj1 Link)(proj2 Link)Env NoAuth Run)
as(site&last&v&To&Frame&Body&Exit).
pose proof(path_mapped _ _ _ _ M To)as Ms;pose proof(YQ _ _ _ _ Body Ms)as Ml.
enough(Pmid:P mid).
{ destruct Pmid as(R&W&H&C);split;[exact R|split;[exact W|split;[|split;[exact C|split]]]].
- exact(eq_trans(H _(or_introl eq_refl))(proj2 Link)).
- apply(Ye09 en mid fr cursor Record Logs);intros a A Loc;exact(H a(or_intror(or_introl(conj A Loc)))).
- intros a A;exact(H a(or_intror(or_intror A))). }
apply(Same last mid Exit).
refine(Yhr1 P fr Record Move Heap Transfer raised site last msg key v Ms
(eq_trans(f_equal(fun z=>FLOOKUP(globals z)(strlit "ev"))Frame)Ev)_
(eq_trans(f_equal(fun z=>Yj z msg 24)Frame)Zero)(eq_trans(f_equal(fun z=>Yj z msg 32)Frame)Key)
Body(Same en site Frame(conj Init(conj(fun _ _=>eq_refl)(conj(fun _ _=>eq_refl)Rows))))_).
- destruct Link as(Dom&L);split;[rewrite(proj2 Ms);now rewrite<-(proj2 M)|exact(eq_trans(f_equal(fun z=>Yj z fr 112)Frame)L)].
- intros x fin v0 Earlier Addr Read(Rx&W&Cellx&RowsX).
pose proof(Yn _ _ _ _ _ _ To Earlier)as Nested.
assert(O:wrapper_packet_origin start lower pre_getter x msg packet).
{ destruct Origin as(o&ls&ret&V&E&Ex&C&N&Hp&Earlier0);exists o,ls,ret.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier0 Nested))))))). }
pose proof(YaO _ _ _ _ Nested)as T;rewrite Run,Read in T;cbn[snd]in T.
pose proof(registered_account_read_updates pre_getter(or_intror eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch x fin v0 key D U Pa Nib Sponge Bl Arr Floor O(Yn _ _ _ _ _ _ Root Nested)Read ltac:(lia)Room Range Sub Covered Addr Query)as Updates.
destruct(regular_account_read pre_getter input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch x fin v0
(or_intror(or_intror eq_refl))QcGA.pre_getter_checked D U Pa Nib Sponge Bl O
(Yn _ _ _ _ _ _ Root Nested)Read ltac:(lia)Room Before Sub(ex_intro _ key(conj Addr Query))Updates Rx RowsX)as(RowsF&Rf&Keep).
split;[exact Rf|split;[exact(fun a A=>eq_trans(Keep a A)(W a A))|split;[|exact RowsF]]].
intros a A;transitivity(memory x a);[|exact(Cellx a A)].
pose proof(HighRange a A)as High.
exact(creation_pre_read_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en x fin v0 key a(w2n cursor)D U Pa Nib Sponge Bl Arr Floor O Root Nested Order High ltac:(lia)Read ltac:(lia)Room Sub Addr Query Rx).
Qed.
End QcGj.

Module QcGk.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qak Qaf QU QgN QaT Qfa QbD Qc5 QaN Qag.
Import SourceSemantics Parameters.
Import Qe3 QLE Qfc Qjt Qap QbI QG QQ Qab Qa7 Qaj QbE QZ QCW.
Import extra.
Theorem Yhr3 input ctxt s0 k after child rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yax after ->opened_child_layout after child ->
FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) ->
YgM after child(rec+n2w 103)%w.
Proof.
intros D start At(Record&Active&other&Current&Gap)Cur.
rewrite Cur in Current;injection Current as<-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(Yki _ _ _ _ _(proj2(proj2 preparation_origins)) (proj1 M)At eq_refl)as(x&Open&Call).
pose proof(YP _ _(proj1 M)_ _ Open)as Cx.
change(child_run root_open x YPG after)in Call.
unfold root_open in Call;inversion Call;subst.
- exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);
pose proof(Yai _ _ _ _ _ _ _ _ _ Cx Y9X L)as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _,Run:evaluate(_,?en)=(Some(panSem.Return _),?z) |- _=>
set(entry:=en)in*;rename E into Enter;rename Run into Body end.
pose proof Enter as(vs&Args&Lookup&_).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cx Y9X Lookup)as ->.
assert(Visit:reached QG.entry_call start Yfs entry)by(eapply reached_child;[exact Open|unfold root_open;eapply bound_run;exact Enter]).
destruct(YeE input ctxt s0 k _ _ entry(strlit "ev")D Visit ltac:(cbn;auto))as(parent&Parent).
pose proof(YeE input ctxt s0 k _ _ entry(strlit "cur_cont")D Visit ltac:(cbn;auto))as Cont.
cbn[extra.OPT_MMAP eval loc]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[msg|]eqn:Arg in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Lookup;rewrite Cx,Y9X in Lookup.
destruct(_&&_)%bool eqn:Sh in Lookup;[injection Lookup as L _|discriminate Lookup].
apply andb_true_iff in Sh as(_&S);apply bool_decide_spec in S;inversion S as[|a a' b b' Shape Rest];subst.
destruct(Ye9 msg(eq_sym Shape))as[m ->].
assert(Kind:Ya entry(strlit "kind")(n2w 0))by(reflexivity).
assert(Msg:Ya entry(strlit "msg")m)by(reflexivity).
destruct(YcNF entry _ parent(n2w 0)m _(path_mapped _ _ _ _ M Visit)Parent Cont Kind Msg Body)
as(c&r&Ret&Ac&Cr&Bound&Cells&Fresh&Order).
cbn[set_var set_locals globals]in Active,Cur;rewrite Active in Ac;injection Ac as<-;rewrite Cur in Cr;injection Cr as<-.
apply Ye06;[exact Fresh|].
intros l data H B;pose proof(Order l data H B);rewrite Yq by(pose proof(w2n_lt child);lia);lia.
Qed.
End QcGk.
