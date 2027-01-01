From Candidate Require Import ProofBatch0000 ProofBatch0007 ProofBatch0012 ProofBatch0023 ProofBatch0025 ProofBatch0021 ProofBatch0026 ProofBatch0013 ProofBatch0002 ProofBatch0035 ProofBatch0003 ProofBatch0022 ProofBatch0036 ProofBatch0001 ProofBatch0006 ProofBatch0005 ProofBatch0029 ProofBatch0011 ProofBatch0044 ProofBatch0020 ProofBatch0028 ProofBatch0024 ProofBatch0046 ProofBatch0039 ProofBatch0037 ProofBatch0041 ProofBatch0034 ProofBatch0009 ProofBatch0040 ProofBatch0038 ProofBatch0014 ProofBatch0032 ProofBatch0004 ProofBatch0018 ProofBatch0008 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0045 ProofBatch0010 ProofBatch0017 ProofBatch0042 ProofBatch0027 ProofBatch0043.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
Module QaNi.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX Qa2 Qax Qa7 Qad Qbe QbX.
Import Parameters.
Import lemmas.
Import Qlg QeM Qae Qa9z QdS Qad.
Local Opaque evaluate Yi.
Import alignment.
Import QaKZ Qa5k.
Theorem YcT5 {F}(s t:state 64 F)m ret:code s=Yi ->Yn s m ->aligned 3 m ->w2n m+176<=dimword 64 ->evaluate(Yh guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->ret=ValWord m/\Yauz t m 22.
Proof.
intros C Hp Al Room E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&u&last&A&L&B&Body& ->).
injection A as<-;unfold lookup_code in L;rewrite C,Yey in L;destruct(_&&_)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(Yd8 st u(n2w 176)val C eq_refl B)as(base&At&Space&Lim& -> &Mem&G)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "m")base)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YrT _ _ _ _ _ _ Body)as(args&p&ls2&rt2&val&z&A&L2&Clear&End).
cbn[extra.OPT_MMAP eval]in A;rewrite M in A;injection A as<-.
pose proof(Yvs _ _ _ _ End)as V;change(FLOOKUP(locals entry)(strlit "m")=Some ret)in V;rewrite M in V;injection V as<-.
apply YOg in End;subst last.
unfold Yn in Hp;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in At;rewrite Hp in At;injection At as<-.
split;[reflexivity|].
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
exact(YcEQ entry z m p ls2 rt2 val Ce L2 Al Room Clear).
Qed.
End QaNi.
Module QaNj.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM Qd7 QaX QZ Qa2 Qa7 Qaa Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaO Qkf QdV QmJ QtN QdT.
Definition YcT6:list(exp 64):=[Var Global(strlit "be");Var Local(strlit "te");Var Global(strlit "vm_system_address");Var Local(strlit "target");Var Local(strlit "data");Var Local(strlit "data_n");RField 0(Var Local(strlit "code"));RField 1(Var Local(strlit "code"));Const(n2w 30000000);Panop Mul[Const(n2w 97920);Const(n2w 16)]].
Section Flag.
Context {F:Type}(entry:state 64 F)(msg:word 64).
Definition scalar_inputs:=forall(s:state 64 F),locals s=locals entry ->globals s=globals entry ->forall e,List.In e YcT6 ->forall v,eval s e=Some v ->N.of_nat(List.length(flatten v))<=1.
Definition YcT7(early:bool)(s:state 64 F):=mapped s/\Ya s(strlit "m")msg/\Yqk s msg/\ Yl s msg 136=Yl entry msg 136/\(early=true ->locals s=locals entry/\globals s=globals entry).
Definition YcT8 early ds p:=forall s last,YcT7 early s ->follows_route ds p s Yh5 last ->Yl last msg 136=Yl entry msg 136.
Lemma YcT9 early off e ds b: (early=true/\ off+8<=136/\List.In e YcT6 \/136<off<176) ->Store(increment(strlit "m")(n2w off))e<>b ->scalar_inputs ->YcT8 early ds b ->YcT8 early(seq_second::ds)(Seq(Store(increment(strlit "m")(n2w off))e)b).
Proof.
intros Bound Dist Width More s last(Map&M&Region&Old&Eq) (q&u& [= <-] &Edge&Tail).
inversion Edge;subst;[congruence|].
match goal with W:evaluate(Store _ _,s)=(None,u) |- _=>pose proof(Ybr _ _ _ _ W)as(L&G);rename W into Run end.
apply(More u last);[|exact Tail];split;[eapply YI;eassumption|split;[unfold Ya;now rewrite L|split;[eapply Y38;eassumption|split]]].
- destruct Region as(hp&fp&sp&Ptr&Ord&End);pose proof(w2n_lt hp)as Top;rewrite<-Old;unfold Yl.
destruct Bound as[(-> &Small&Member)|Large].
+destruct(Eq eq_refl)as(Le&Ge).
destruct(YMV _ _ s u None _ 8(Ybj s _ msg(n2w off)M)ltac:(rewrite Yq by lia;lia)ltac:(intros v E;pose proof(Width s Le Ge e Member v E);lia)Run)as(_&Keep).
apply Keep;right;rewrite !Yq by lia;lia.
+apply(YtE s u _ _(msg+n2w off)%w(w2n msg+off)Map(Ybj _ _ _ _ M)ltac:(rewrite Yq by lia;lia)Run);rewrite Yq by lia;lia.
- intro Paid;rewrite L,G;exact(Eq Paid).
Qed.
Lemma YcTA early key args b ds:key<>strlit "m" ->b<>Yh guestFn_htab_new ->YcT8 false ds b ->YcT8 early(binding_tail::ds)(DecCall key One(strlit "htab_new")args b).
Proof.
intros Ne Dist More s last(Map&M& (hp&fp&sp&Ptr&Ord&End) &Old&Eq) (q&u& [= <-] &Edge&Tail).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);exfalso;apply Dist;exact(Yal _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)end.
- match goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>destruct E as(vs&_&L&_);pose proof(proj1(YbDo _ _ _ _ _ _ _(msg+n2w 136)%w L Map B))as Frame;pose proof(YI _ _ _ _ B Map)as Mt end.
destruct(Frame _ _ _ Ptr Ord ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia))as(next&P&O&Grow&Clean).
eapply More;[|exact Tail];split;[exact Mt|split].
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact M].
+split;[exists next,fp,sp;split;[exact P|split;[exact O|lia]]|split;[unfold Yl;cbn[set_var set_locals memory];rewrite Clean;exact Old|discriminate]].
Qed.
Lemma YcTB early ds b:Skip<>b ->YcT8 early ds b ->YcT8 early(seq_second::ds)(Seq Skip b).
Proof.
intros Dist More s last H(q&u& [= <-] &Edge&Tail);inversion Edge;subst;[congruence|].
match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end;eapply More;eassumption.
Qed.
Theorem YcTC:scalar_inputs ->YcT8 true system_field_steps system_fields.
Proof.
intro Width;repeat first[apply YcT9;[first[right;split;reflexivity|left;split;[reflexivity|split;[apply N.leb_le;reflexivity|cbn[YcT6 List.In];tauto]]]|discriminate|exact Width|]|apply YcTA;[discriminate|discriminate|]|apply YcTB;[discriminate|]].
intros s last(_&_&_&Old&_) (_& <-);exact Old.
Qed.
End Flag.
Theorem YcTD {F}(entry last:state 64 F)msg te target data len be sender c n:mapped entry ->Ya entry(strlit "m")msg ->Yqk entry msg ->Ya entry(strlit "te")te ->Ya entry(strlit "target")target ->Ya entry(strlit "data")data ->Ya entry(strlit "data_n")len ->FLOOKUP(globals entry)(strlit "be")=Some(ValWord be) ->FLOOKUP(globals entry)(strlit "vm_system_address")=Some(ValWord sender) ->FLOOKUP(locals entry)(strlit "code")=Some(panSem.RStruct[ValWord c;ValWord n]) ->follows_route system_field_steps system_fields entry Yh5 last ->Yl last msg 136=Yl entry msg 136.
Proof.
intros Map M Region T Target Data Len Be Sender Code Route.
refine(YcTC entry msg _ entry last _ _);[|split;[exact Map|split;[exact M|split;[exact Region|split;[reflexivity|auto]]]]|exact Route].
intros s L G e Member v V;unfold Ya in*;cbn[YcT6 List.In]in Member.
repeat destruct Member as[<-|Member];try contradiction;cbn[eval extra.OPT_MMAP]in V;rewrite ?L,?G,?T,?Target,?Data,?Len,?Be,?Sender,?Code in V;injection V as<-;reflexivity.
Qed.
End QaNj.
Module QaNk.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX QZ Qa2 Qa7 Qar Qbe QbX.
Import Parameters.
Import lemmas.
Import Qkf Qae QAU.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QaNi.
Lemma YcTE {F}(s t:state 64 F)ret:code s=Yi ->YZ s ->evaluate(Yh guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->exists m,ret=ValWord m/\Yqk t m/\Yl t m 136=panSem.Word(n2w 0).
Proof.
intros C Arena Run;destruct(YbSn s t ret C Arena Run)as(m& -> &R).
destruct(Ybwl s t _ C Run)as(p&Hp&V&_);injection V as<-.
destruct Arena as(hp&fp&sp& (H&_) &Ord);unfold Yn in Hp;rewrite H in Hp;injection Hp as<-.
assert(Fit:w2n hp+176<=dimword 64)by(destruct R as(h&f&a&_&_&Bound);pose proof(w2n_lt h);lia).
destruct(YcT5 s t hp _ C H ltac:(unfold YbD in Ord;tauto)Fit Run)as(_&Zero).
exists hp;split;[reflexivity|split;[exact R|exact(Zero 17 eq_refl)]].
Qed.
End QaNk.
Module Q5q.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM Qd7 QaX QZ Qa2 Qa7 Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qdy QaI QtN QbN Qzr Qai Qac Qbw QaNg QbP Qaw Qah.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QaNj Qhy QaNk.
Local Abbreviation fields:=QtN.system_fields.
Local Abbreviation steps:=QtN.system_field_steps.
Example message_flag_route:unique_route steps YPe fields Yh5.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcTF input ctxt s0 k last msg lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yh5 last ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock last ->Ya last(strlit "m")msg ->Yl last msg 136=panSem.Word(n2w 0).
Proof.
intros D start Site U P Time M.
assert(Map0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as B;pose proof(proj1 Map0)as C.
destruct(YeX _ _ _ _ _ _ system_constructor_route C Site)as(en&At&Steps).
pose proof(Yas _ _ _ _(YdD _ _ _ _ _ Steps))as Order.
pose proof(YNg start lower Map0 B U P _ en(or_introl eq_refl)At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
destruct(YcSj _ _ C At)as(ptr&d&n&c&len&T&Data&Len&Code).
destruct(YcSh input ctxt s0 k en ptr D At T)as(te&Te&_).
rewrite(proj1 YbT9),(proj2 YbT9)in Steps.
destruct Steps as(q&u& [= <-] &New&Rest).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
assert(Ru:reached QG.entry_call start fields u)by(eapply reached_child;[exact At|exact New]).
assert(Glob:forall key,YiN s0 key ->YiN u key).
{ intros key H;apply(Yse _ _ _ _ _ Ru);exact H. }
assert(Be:YiN u(strlit "be"))by(apply Glob;eapply(Y5x _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]).
assert(Send:YiN u(strlit "vm_system_address"))by(apply Glob;eapply(Y5x _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]).
destruct Be as(be&Be);destruct Send as(sender&Send).
inversion New;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>destruct E as(vs&_&L&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Eq;rewrite Eq in B;pose proof(YI _ _ _ _ B Map)as Mu;destruct(YcTE st _ _(proj1 Map)Arena B)as(m& -> &Region&Zero)end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st)in*end.
assert(W:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold Ya in M;rewrite(YnB _ _ _ _(strlit "m")entry last message_flag_route ltac:(vm_compute;reflexivity) (proj1 Mu)Rest)in M.
unfold Ya in W;rewrite W in M;injection M as<-.
rewrite(YcTD entry last m te ptr d n be sender c len Mu W Region);try exact Rest;try exact Be;try exact Send;try exact Zero;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption.
Qed.
End Q5q.
Module Qkd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qf0 QgI Qa7 QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnL Qk8 QbB QaM QaH QJ QgM.
Local Opaque Ybk Yd9 Ylp evaluate Yi guestAst.
Import QC3 QHu.
Local Opaque create_branch YDO Yt7 evaluate Yi.
Import Qad QaQ Qhk Qha QgV.
Import SourceSemantics Parameters.
Import alignment.
Import Qab QaQ.
Import ffi.
Definition YcTG {F}(t:state 64 F)out:=exists sp fp,holds(Y2l out sp fp)(memory t) /\ (sp=n2w 0 \/ (w2n sp<=scratchEnd/\ aligned 3 sp/\Y0K sp fp)).
Definition returned_frame_marks {F}(mid:state 64 F)frame:=w2n Yy<=w2n frame/\w2n frame+280<=dimword 64/\ exists sp fp,Yl mid frame 208=panSem.Word sp/\Yl mid frame 224=panSem.Word fp/\ w2n sp<=scratchEnd/\aligned 3 sp/\Y0K sp fp.
Lemma YDr {F} root(s:state 64 F)p u:reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro R;induction R;[reflexivity|eapply N.le_trans;[exact IHR|eapply YF5;eassumption]]. Qed.
End Qkd.
Module QaNl.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QbX QaM QaX QaN QbN QcZ Qg6.
Fixpoint route_keeps_local key ds(p:prog 64):bool:=match ds,p with|[],_=>true|seq_first::rest,Seq a _=>framed key a&&route_keeps_local key rest a|seq_second::rest,Seq a b=>framed key a&&route_keeps_local key rest b|conditional_yes::rest,If _ a _=>route_keeps_local key rest a|conditional_no::rest,If _ _ b=>route_keeps_local key rest b|declaration_tail::rest,Dec k _ _ b|binding_tail::rest,DecCall k _ _ _ b=>negb(bool_decide(key=k)) &&route_keeps_local key rest b|_,_=>false end.
Theorem YcTH {F} ds mark p goal key(s t:state 64 F):unique_route ds mark p goal ->route_keeps_local key ds p=true ->code s=Yi ->follows_route ds p s goal t ->FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
revert p s;induction ds as[|d rest IH];intros p s Unique Frame C Path.
- destruct Path as(_& <-);reflexivity.
- destruct Path as(b&u&Child&Edge&Steps).
assert(Tail:unique_route rest mark b goal)by(cbn[unique_route]in Unique;rewrite Child in Unique;exact(proj2 Unique)).
assert(Cu:code u=Yi)by(exact(YfE _ _ _ _ C Edge)).
destruct d,p;try discriminate Frame;injection Child as<-;try apply andb_true_iff in Frame as(Safe&Next).
all:rewrite(IH _ _ Tail ltac:(eassumption)Cu Steps).
1,2:inversion Edge;subst;[reflexivity|];eapply(Ybg _ _ Safe);[eassumption|exact Logic.I].
1,2:inversion Edge;subst;reflexivity.
+inversion Edge;subst;cbn[set_var set_locals locals];apply Y4u;exact Safe.
+destruct(Ymq _ _ _ _ _ _ _ _ _ _ Unique C Edge)as(pc&ls&rt&val&z&_&_& ->).
cbn[set_var set_locals locals];apply Y4u;exact Safe.
Qed.
Example msg_routes_keep_pointer:route_keeps_local(strlit "msg")Y2B YhO=true/\ route_keeps_local(strlit "msg")YbSX YhO=true/\route_keeps_local(strlit "msg")YbSY creation_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QaNl.
Module Q33.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QU QiB QaM QcZ Qd7 QaX Qa2 Qa7 Qg6 Qar Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qdy.
Import Qg2 QtU Qbb Qg6 Qpy QcZ Qzg.
Local Opaque Yi guestAst evaluate YhO creation_body YfG.
Import QaNl Qxu.
Lemma YcTI {F} ds mark body goal(start last:state 64 F)msg:unique_route ds mark body goal ->route_keeps_local(strlit "msg")ds body=true ->code start=Yi ->reached QG.entry_call start goal last ->Ya last(strlit "msg")msg ->exists en,clock last<=clock en/\ reached QG.entry_call start body en/\Ya en(strlit "msg")msg.
Proof.
intros U K C At Msg;destruct(YeX _ _ _ _ _ _ U C At)as(en&R&Steps).
exists en;split;[exact(YPO _ _ _ _ _ Steps)|split;[exact R|]].
unfold Ya in*;rewrite<-(YcTH _ _ _ _ _ en last U K(YN _ _ C _ _ R)Steps);exact Msg.
Qed.
Theorem YcTJ {F}(start s:state 64 F)ptr lower:mapped start ->Ybef start lower ->lower<=clock s ->reached QG.entry_call start YhO s ->Ya s(strlit "msg")ptr ->w2n ptr+176<=scratchStart.
Proof.
intros Map Constructors Low Site Msg.
destruct(YbeN _ _ _ _ _ _ _ _ route_callers(proj1 Map)Site Msg)as(p&u&Time&Calls&At&Arg&Same).
destruct Calls as[<-|[<-|[]]].
- assert(Env:forall x,reached QG.entry_call start YbSx x ->clock u<=clock x ->mapped x/\YZ x).
{ intros x Rx Earlier;split;[split;[exact(YN _ _(proj1 Map)_ _ Rx)|rewrite(YbH _ _ _ _ Rx);exact(proj2 Map)]|exact(Constructors _ x(or_introl eq_refl)Rx ltac:(lia))]. }
destruct(proj1(Ybec start u ptr(proj1 Map)At Arg Env))as(hp&fp&sp&_&Ord&End&_);unfold YbD in Ord;lia.
- destruct(Ybed start u ptr Map ltac:(intros x Rx Earlier;exact(Constructors _ x(or_intror eq_refl)Rx ltac:(lia)))At Arg)as(hp&fp&sp&_&Ord&End);unfold YbD in Ord;lia.
Qed.
Theorem YcTK {F}(start s:state 64 F)msg lower:mapped start ->Ybef start lower ->lower<=clock s ->reached QG.entry_call start Ycq s ->Ya s(strlit "msg")msg ->w2n msg+176<=scratchStart.
Proof.
intros Map Constructors Low Site Msg.
destruct(YbeN _ _ _ _ _ _ _ _ process_callers(proj1 Map)Site Msg)as(p&u&Time&Calls&At&Arg&Same).
destruct msg_routes_keep_pointer as(Ord&Cre&Child);destruct Calls as[<-|[<-|[]]].
- destruct(YcTI _ _ _ _ start u msg child_route_checked Child(proj1 Map)At Arg)as(en&Before&Entry&Ptr).
destruct(YbeN _ _ _ _ _ _ _ _ creation_callers(proj1 Map)Entry Ptr)as(q&z&Early& [<-|[]] &Visit&Z&_).
destruct(YcTI _ _ _ _ start z msg create_route_checked Cre(proj1 Map)Visit Z)as(rt&Earlier&Rt&Word).
exact(YcTJ start rt msg lower Map Constructors ltac:(lia)Rt Word).
- destruct(YcTI _ _ _ _ start u msg ordinary_route_checked Ord(proj1 Map)At Arg)as(rt&Earlier&Rt&Word).
exact(YcTJ start rt msg lower Map Constructors ltac:(lia)Rt Word).
Qed.
End Q33.
Module QzZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import Qa1 QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM Qar Qwt Qav QG Qlc QY QiZ QCF Quj QAR Qf7.
Import Qaf FrameIterationWork Qa3.
Import QCl Qai Qcc Qow.
Import alignment.
Import QdR QfF Qap QBz QaH Qkd Qab QcZ.
Definition YcTL(p:prog 64):=match p with|Dec _ _ _(DecCall k One f _ _) =>bool_decide(k=strlit "child") &&bool_decide(f=strlit "frame_new") |_=>false end.
Example opening_entry_excludes_writers:forallb(YaD YcTL Ynx)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example opening_entry_excludes_setup:forallb(YaD YcTL Ykd)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Y8d {F}(start s:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yf3 s ->lower<=clock s ->YZ s.
Proof.
intros M B U P At Bound.
refine(Yld YcTL start s Yf3 lower opening_entry_excludes_writers opening_entry_excludes_setup eq_refl eq_refl _ _ _ M B U P eq_refl At Bound).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
Lemma YY6 {F}(s t:state 64 F)v:evaluate(Yf3,s)=(Some(panSem.Return v),t) ->clock t<clock s.
Proof.
intro E;destruct(returned_decl _ _ _ _ _ _ _ E)as(val&z&_&Bind& ->).
exact(Y2h _ _ _ _ _ _ _ _ Bind).
Qed.
Theorem YcTM {F}(start s t:state 64 F)body frame lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) -> (body=Ycq \/body=creation_body) ->reached QG.entry_call start body s ->evaluate(body,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->YH frame.
Proof.
intros M B U P Kind At Run Time.
assert(Origin:exists en opened,reached body s Yf3 en/\ evaluate(Yf3,en)=(Some(panSem.Return(ValWord frame)),opened)).
{ destruct Kind as[->| ->].
- destruct(Ybqs _ s s t frame(YN _ _(proj1 M)_ _ At) (reached_root _ _)Run)as(en&opened&Reach&Call&_);exists en,opened;auto.
- destruct(Ybqt _ s s t frame(YN _ _(proj1 M)_ _ At) (reached_root _ _)Run)as(mid& (en&opened&Reach&Call&_) &_);exists en,opened;auto. }
destruct Origin as(en&opened&Reach&Call).
pose proof(YDr _ _ _ _ Reach)as Bound;rewrite Run,Call in Bound;cbn[snd]in Bound.
pose proof(YY6 _ _ _ Call)as Strict.
pose proof(reached_trans _ _ _ _ _ _ At Reach)as Site.
destruct(Y8d start en(lower+1)M B U P Site ltac:(lia))as(hp&fp&sp& (_&Fp&Sp) &_&_&Low&Ord&End&_).
assert(Arena:YbQu en)by(exists fp,sp;auto).
destruct(YbQv _ _ _(YN _ _(proj1 M)_ _ Site)Arena Call)as(ptr&R&Record).
injection R as ->;exact Record.
Qed.
End QzZ.
Module QOD.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QaN.
Import asm.
Import QPP QG QBE QQh Qow Quj QlD QbX QQc QZ.
Definition YcTN:=strlit "system_mark".
Definition output_scratch:=panLang.Load One(Op Add[Var Local(strlit "out");panLang.Const(n2w 80)]):exp 64.
Definition YcTO k sh e:=match sh with One=>bool_decide(k=YcTN) &&Yb5w e output_scratch|_=>false end.
Definition YcTP(e:exp 64):=match e with Cmp NotEqual(Var Local k)(panLang.Const w)=>bool_decide(k=YcTN) &&bool_decide(w=n2w 0)|_=>false end.
Lemma YcTQ e:YcTP e=true ->e=Ya6j YcTN.
Proof.
unfold YcTP;repeat match goal with|- context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro H;apply andb_true_iff in H as(A&B);apply bool_decide_spec in A,B;subst;reflexivity.
Qed.
Inductive system_phase:=unseen|captured|guarded.
Definition YcTR phase k:=if bool_decide(k<>YcTN/\k<>strlit "out")then phase else unseen.
Definition YcTS phase p:=if framed YcTN p&&framed(strlit "out")p then phase else unseen.
Definition capture_phase phase k sh e:=if YcTO k sh e then captured else YcTR phase k.
Definition guard_phase phase e:=match phase with captured=>if YcTP e then guarded else unseen|_=>unseen end.
Definition YcTT phase f(args:list(exp 64)):=match args with[Var Local k]=>if bool_decide(f=strlit "scratch_release" /\k=YcTN)then match phase with guarded=>true|_=>false end else true|_=>true end.
Fixpoint YcTU phase(p:prog 64):=match p with|Dec k sh e q=>YcTU(capture_phase phase k sh e)q|If g a b=>YcTU(guard_phase phase g)a&&YcTU unseen b|Seq a b=>YcTU phase a&&YcTU(YcTS phase a)b|While _ q=>YcTU unseen q|DecCall _ _ f args q=>YcTT phase f args&&YcTU unseen q|panLang.Call(Some(_,Some(_,(_,q))))f args=>YcTT phase f args&&YcTU unseen q|panLang.Call _ f args=>YcTT phase f args|_=>true end.
Definition system_entry(d:funname*(list(varname*shape)*(prog 64*shape))):=YcTU unseen(fst(snd(snd d))).
Example all_system_releases_guarded:forallb system_entry(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst.
Lemma YcTV {F} (s:state 64 F)f args b ls sh:code s=Yi ->QJ.entry_call s f args b ls sh ->YcTU unseen b=true.
Proof.
intros C(vs&A&L&T);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[q rt]]|]eqn:D;[|discriminate L];destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst))f=Some(ps,(q,rt)))in D.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[value|]eqn:Found;[|discriminate D].
injection D as ->;apply ALOOKUP_In in Found;apply List.in_rev in Found;pose proof all_system_releases_guarded as Check.
apply forallb_forall with(x:=(f,(ps,(q,rt))))in Check;[exact Check|exact Found].
Qed.
Local Opaque Yi evaluate.
Section Observed.
Context {F:Type} (start:state 64 F).
Let root:=QG.entry_call.
Definition observed phase(s:state 64 F):=match phase with unseen=>True|_=>exists out w capture sh q,reached root start(Dec YcTN sh output_scratch q)capture/\ Ya capture(strlit "out")out/\Yl capture out 80=panSem.Word w/\Ya s(strlit "out")out/\Ya s YcTN w/\(phase=guarded ->w<>n2w 0)end.
Lemma YcTW phase(s u:state 64 F):FLOOKUP(locals u)YcTN=FLOOKUP(locals s)YcTN ->FLOOKUP(locals u)(strlit "out")=FLOOKUP(locals s)(strlit "out") ->observed phase s ->observed phase u.
Proof.
destruct phase;try exact(fun _ _ _=>I);intros L O(out&w&st&sh&q&At&K&Cell&Out&M&N);exists out,w,st,sh,q;unfold Ya in*;rewrite L,O;auto 8.
Qed.
Lemma YcTX phase k sh e q(s:state 64 F)v:reached root start(Dec k sh e q)s ->eval s e=Some v ->sh=shape_of v ->observed phase s ->observed(capture_phase phase k sh e)(set_var k v s).
Proof.
intros R V Sh Old;unfold capture_phase;destruct(YcTO k sh e)eqn:Q.
- destruct sh;try discriminate Q;apply andb_true_iff in Q as(Key&ReadExpr);apply bool_decide_spec in Key;apply Yb5x in ReadExpr;subst k e.
destruct(YfI v(eq_sym Sh))as(w& ->);destruct(YKx _ _ _ _ V)as(out&O&Cell).
exists out,w,s,One,q;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;discriminate.
- unfold YcTR;destruct(bool_decide _)eqn:Good;[apply bool_decide_spec in Good|exact I].
apply(YcTW phase s _);try exact Old;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);intuition congruence.
Qed.
Lemma YcTY phase g(s:state 64 F)w:eval s g=Some(ValWord w) ->negb(bool_decide(w=n2w 0))=true ->observed phase s ->observed(guard_phase phase g)s.
Proof.
destruct phase;try exact(fun _ _ _=>I);intros G On(out&mark&capture&sh&q&R&K&Cell&O&M&_).
unfold guard_phase;destruct(YcTP g)eqn:Q;[|exact I];apply YcTQ in Q;subst g.
exists out,mark,capture,sh,q;split;[exact R|split;[exact K|split;[exact Cell|split;[exact O|split;[exact M|intros _ Z;subst mark]]]]].
cbn[Ya6j eval]in G;rewrite M in G;injection G as<-;discriminate On.
Qed.
Theorem YcTZ p s:code start=Yi ->reached root start p s ->exists phase,YcTU phase p=true/\observed phase s.
Proof.
intros C Site;induction Site.
- exists unseen;split;reflexivity.
- destruct IHSite as(phase&Check&Ob);pose proof(YN _ _ C _ _ Site)as Code;destruct H;cbn[YcTU]in Check.
+exists(capture_phase phase x sh e);split;[exact Check|eapply YcTX;eassumption].
+exists phase;apply andb_true_iff in Check;tauto.
+exists(YcTS phase p);apply andb_true_iff in Check;split;[tauto|].
unfold YcTS;destruct(_&&_)%bool eqn:Kept;[apply andb_true_iff in Kept as(K&O)|exact I].
apply(YcTW phase s u);[exact(Ybg _ _ K _ _ _ H I)|exact(Ybg _ _ O _ _ _ H I)|exact Ob].
+apply andb_true_iff in Check as(A&B);destruct(negb _)eqn:On.
*exists(guard_phase phase g);split;[exact A|exact(YcTY _ _ _ _ H On Ob)].
*exists unseen;exact(conj B I).
+exists unseen;split;[exact(YcTV s _ _ _ _ _ Code H)|exact I].
+exists unseen;split;[exact(YcTV s _ _ _ _ _ Code H)|exact I].
+exists unseen;split;[exact Check|exact I].
+exists unseen;split;[exact Check|exact I].
+exists unseen;apply andb_true_iff in Check;split;[tauto|exact I].
+exists unseen;apply andb_true_iff in Check;split;[tauto|exact I].
Qed.
End Observed.
Theorem YcTa {F} (start s:state 64 F)scratch frame:code start=Yi ->reached QG.entry_call start(Y6p(strlit "scratch_release")(Yb5u system_pair))s ->pair_words system_pair s scratch frame ->scratch<>n2w 0/\ exists out capture sh q,reached QG.entry_call start(Dec YcTN sh output_scratch q)capture/\ Ya capture(strlit "out")out/\Yl capture out 80=panSem.Word scratch/\Ya s(strlit "out")out/\Yl s out 88=panSem.Word frame.
Proof.
intros C Site(M&out&O&Fm);destruct(YcTZ start _ s C Site)as(phase&Q&Ob).
destruct phase;try discriminate Q;destruct Ob as(p&mark&st&sh&q&At&K&Cell&P&Local&NZ).
unfold Ya in M,O,P,Local;change(FLOOKUP(locals s)YcTN=Some(ValWord scratch))in M;rewrite M in Local;injection Local as<-.
rewrite O in P;injection P as<-;split;[exact(NZ eq_refl)|exists out,st,sh,q;auto 7].
Qed.
End QOD.
Module QaNm.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QJ Qow QHW QaCw QOD QIg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Example system_mark_definition:Yn5=Dec(strlit "system_mark")One output_scratch Ybg6.
Proof. vm_compute;reflexivity. Qed.
Example system_len_definition:Ybg4=Dec(strlit "system_ret_n")One(panLang.Load One(YbjL 48))Ybfy.
Proof. vm_compute;reflexivity. Qed.
Example system_guard_definition:exists g,Ybg5=If g Ybg4 panLang.Skip.
Proof. eexists;vm_compute;reflexivity. Qed.
Example system_guard_sequence:exists q,Ybg6=Seq Ybg5(panLang.Return q).
Proof. eexists;vm_compute;reflexivity. Qed.
Lemma YcTb {F} key sh e p(s t:state 64 F):child_run(Dec key sh e p)s p t ->exists value,eval s e=Some value/\t=set_var key value s.
Proof. intro Edge;inversion Edge;subst;eauto. Qed.
Lemma YcTc {F} g l r p(s t:state 64 F):child_run(If g l r)s p t ->t=s.
Proof. intro Edge;inversion Edge;reflexivity. Qed.
Local Opaque Yn5 Ybg6 Ybg5 Ybg4 Ybfy.
End QaNm.
Module QaNn.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QJ QG Qow QaCw QOD.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbU QbB.
Local Opaque Yn5 Yec Ybg9 YbgA Ybk.
Lemma YcTd {F} key shape f args tail(s t:state 64 F)p:child_run(DecCall key shape f args tail)s p t -> (exists ls rt,QJ.entry_call s f args p ls rt/\t=set_locals ls(dec_clock s)) \/ (exists body ls rt value returned,QJ.entry_call s f args body ls rt/\ evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return value),returned) /\ p=tail/\ t=set_var key value(set_locals(locals s)returned)).
Proof.
intro Step;inversion Step;subst;[left;do 2 eexists;split;[eassumption|reflexivity]|right;do 5 eexists;repeat split;try eassumption;reflexivity].
Qed.
Example system_tail_distinct_from_wrapper:Ybg9<>Ybk.
Proof. vm_compute;discriminate. Qed.
End QaNn.
Module QaNo.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QJ QHW Qow.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN.
Example retention_keeps_scratch_mark:framed(strlit "system_mark")Ybfz=true.
Proof. vm_compute;reflexivity. Qed.
End QaNo.
Module QOX.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QU QJ Qaf QG QbW Qow QbG QHW QaCw QOD QlD QZ QaNm QbU Qgi QbB QaN Qak.
Import Parameters.
Import QN QQ QU QJ Qaf Qgi QbB QHW Qow QbG Qai QG QZ QaDg QbU QaCw QlD QaN QaNm QaNo QaNn.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YcTe {F} (start before:state 64 F)out scratch:code start=Yi ->reached QG.entry_call start Ybfy before ->Ya before(strlit "out")out ->Ya before(strlit "system_mark")scratch ->exists captured,reached QG.entry_call start Yn5 captured/\ clock before=clock captured/\ memory before=memory captured/\Ya captured(strlit "out")out/\Yl captured out 80=panSem.Word scratch.
Proof.
intros Code At O S;destruct system_mark_ancestry as(Len&Guard&SeqC&Declaration).
destruct(YkM _ _ _ _ _ Len Code At eq_refl)as(a&PA&XA).
destruct(YkM _ _ _ _ _ Guard Code PA eq_refl)as(b&PB&XB).
destruct(YkM _ _ _ _ _ SeqC Code PB eq_refl)as(c&PC&XC).
destruct(YkM _ _ _ _ _ Declaration Code PC eq_refl)as(d&PD&XD).
rewrite system_len_definition in XA.
rewrite system_mark_definition in XD.
destruct system_guard_definition as(g&B);rewrite B in XB.
destruct system_guard_sequence as(q&D);rewrite D in XC.
destruct(YcTb _ _ _ _ _ _ XA)as(len&_& ->).
pose proof(YcTc _ _ _ _ _ _ XB)as Same;subst a.
destruct(seq_child_cases _ _ _ _ _ XC)as[[_ ->]|[Impossible _]].
2:{ rewrite B in Impossible;discriminate. }
destruct(YcTb _ _ _ _ _ _ XD)as(mark&Read& ->).
unfold Ya in O,S;cbn[set_var set_locals locals]in O,S;rewrite !FLOOKUP_UPDATE in O,S;injection S as Mark;subst mark.
destruct(YKx _ _ _ _ Read)as(ptr&Ptr&Field).
change(FLOOKUP(locals d)(strlit "out")=Some(ValWord out))in O.
unfold Ya in Ptr;rewrite O in Ptr;injection Ptr as Eq;subst ptr.
exists d;split;[exact PD|split;[reflexivity|split;[reflexivity|split;[exact O|exact Field]]]].
Qed.
Theorem YcTf {F} (start mark:state 64 F)out:code start=Yi ->reached QG.entry_call start Yn5 mark ->Ya mark(strlit "out")out ->exists entry returned before,reached QG.entry_call start Ybk entry/\ evaluate(Ybk,entry)=(Some(panSem.Return(ValWord out)),returned) /\ reached QG.entry_call start Yec before/\ Ya before(strlit "out")out/\ clock before=clock returned/\ evaluate(YaY,before)=(None,mark) /\memory before=memory returned/\globals before=globals returned.
Proof.
intros C At Out;destruct system_output_ancestry as(Inc&SeqC&Bind).
destruct(YkM _ _ _ _ _ Inc C At eq_refl)as(before&P0&X0).
destruct(YkM _ _ _ _ _ SeqC C P0 eq_refl)as(cont&P1&X1).
destruct(YkM _ _ _ _ _ Bind C P1 eq_refl)as(call&P2&X2).
rewrite system_incorporate_shape in X0;destruct(seq_child_cases _ _ _ _ _ X0)as[[Bad _]|[_ Incorporated]].
{ unfold YaY in Bad;rewrite system_mark_definition in Bad;discriminate Bad. }
assert(IncAt:reached QG.entry_call start YaY before).
{ rewrite system_incorporate_shape in P0;eapply reached_child;[exact P0|apply seq_left_run]. }
rewrite system_tail_shape in X1;destruct(seq_child_cases _ _ _ _ _ X1)as[[Bad _]|[_ Skip]].
{ rewrite system_incorporate_shape in Bad;discriminate Bad. }
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct system_binding_shape as(args&Shape);rewrite Shape in X2.
pose proof(YN _ _ C _ _ P2)as CallCode.
destruct(YcTd _ _ _ _ _ _ _ _ X2)as[(ls&rt&Entry&_)|(body&ls&rt&value&returned&Entry&Exec&_& ->)].
{ destruct Entry as(vs&_&L&_).
pose proof(Yal _ _ _ _ _ _ _ _ _ CallCode output_wrapper_decl L)as Eq.
exact(False_rect _(system_tail_distinct_from_wrapper Eq)). }
pose proof Entry as(vs&Args&Look&Tick).
pose proof(Yal _ _ _ _ _ _ _ _ _ CallCode output_wrapper_decl Look)as ->.
unfold Ya in Out;rewrite(Ybg(strlit "out")YaY eq_refl _ _ _ Incorporated Logic.I)in Out.
cbn[set_var set_locals locals]in Out;rewrite FLOOKUP_UPDATE in Out;injection Out as Eq;subst value.
exists(set_locals ls(dec_clock call)),returned,(set_var(strlit "out")(ValWord out)(set_locals(locals call)returned)).
repeat split;try assumption;try reflexivity.
rewrite Shape in P2;eapply reached_child;[exact P2|eapply bound_run;exact Entry].
Qed.
Theorem YcTg {F} (start s:state 64 F)scratch frame:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Ybfp system_pair)s ->YC QG.entry_call start(clock s+1) ->YB QG.entry_call start(clock s+1) ->eval s(Yb5u system_pair)=Some(ValWord scratch) ->eval s(Yb5v system_pair)=Some(ValWord frame) ->exists out entry returned incorporated finish,reached QG.entry_call start Ybk entry/\ evaluate(Ybk,entry)=(Some(panSem.Return(ValWord out)),returned) /\ reached QG.entry_call start Yec incorporated/\ Ya incorporated(strlit "out")out/\clock s<=clock finish/\clock incorporated=clock returned/\ evaluate(YaY,incorporated)=(None,finish) /\ memory incorporated=memory returned/\globals incorporated=globals returned/\ Yl finish out 80=panSem.Word scratch/\Yl finish out 88=panSem.Word frame.
Proof.
intros M B At Prior Saved S Fm.
destruct(Ybjp start s M B At Prior Saved)as(before&out&entry&returned&Entry&Run&Time&Parent&CopySite&Copy&Out&OutS&Keep).
destruct(Yb63 system_pair s scratch frame S Fm)as(Mark&p&P&Cell).
unfold Ya in P,OutS;rewrite OutS in P;injection P as Eq;subst p.
assert(SavedMark:Ya before(strlit "system_mark")scratch).
{ unfold Ya in Mark|-*;rewrite<-(Ybg _ _ retention_keeps_scratch_mark _ _ _ Copy Logic.I);exact Mark. }
pose proof(evaluate_clock _ _ _ _ Copy)as CopyClock.
destruct(YcTe start before out scratch(proj1 M)Parent Out SavedMark)as(finish&Cap&Tm&Mem&OutFinish&Field).
destruct(YcTf start finish out(proj1 M)Cap OutFinish)as(en&ret&inc&En&Body&IncAt&BoundOut&SameClock&IncRun&Memory&Globals).
exists out,en,ret,inc,finish;repeat split;try assumption;try lia.
unfold Yl in*;rewrite<-Mem,<-(Keep 88(or_intror eq_refl));exact Cell.
Qed.
End QOX.
Module Qki.
Import Base Classical.
Import list.
Import extra.
Import string.
Import mlstring.
Import words alignment.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaQ Qu5 Qap.
Import Qef.
Local Opaque evaluate Yi.
Local Abbreviation Yid:= (Yh guestFn_merge_tx_into_block).
Local Abbreviation YcTh:= (Yh guestFn_update_builder_from_tx).
Definition YcTi:=map strlit["htab_item";"memeq";"u256_eq"].
Definition Ysy(names:list mlstring)f:=existsb(fun name=>bool_decide(f=name))names.
Example builder_decl:FLOOKUP Yi(strlit "update_builder_from_tx")=Some([],(YcTh,One)).
Proof. vm_compute;reflexivity. Qed.
End Qki.
Module QPb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QJ Ql1 ProtectedGlobal.
Open Scope N_scope.
Definition incorporation_functions:=Eval vm_compute in grow_preparation 24[strlit "incorporate_tx_into_block"].
End QPb.
Module QvQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qab Qgj QJ Qaf QN QT QaQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YcTj(p:prog 64):=match p with panLang.Break|panLang.Continue=>true|_=>false end.
Lemma YcTk {F} root(s:state 64 F)a p:YcTj p=true ->Ybl4 root s a p.
Proof.
destruct p;cbn[YcTj];try discriminate;intros _ u t r At Call _;rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call;injection Call as<- <-;reflexivity.
Qed.
Section FrameChecker.
Variable writer:funname->bool.
Fixpoint returning_tree(depth:nat)(name:funname):bool:=if writer name then true else match depth with|O=>false|S k=>match FLOOKUP Yi name with|Some(_,(body,_))=>effect_body YcTj(fun _ _=>false)(returning_tree k)body|None=>false end end.
Lemma YcTl {F} root(s:state 64 F)a:code s=Yi ->Ybl5 root s a writer ->forall depth,Ybl5 root s a(returning_tree depth).
Proof.
intros C Frontier depth;induction depth as[|d IH];intros f vs body ls rt Allowed Lookup u t ret At Call;cbn[returning_tree]in Allowed;destruct(writer f)eqn:W.
- exact(Frontier _ _ _ _ _ W Lookup _ _ _ At Call).
- discriminate Allowed.
- exact(Frontier _ _ _ _ _ W Lookup _ _ _ At Call).
- destruct(FLOOKUP Yi f)as[[params[p sh]]|]eqn:Decl in Allowed;[|discriminate Allowed].
unfold lookup_code in Lookup;rewrite Decl in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
exact(Ybl7 root s a C YcTj(fun _ _=>false)(returning_tree d)IH(YcTk root s a)ltac:(intros;discriminate)p Allowed u t _ At Call I).
Qed.
End FrameChecker.
Import Qef.
End QvQ.
Module Qez.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ Qow QOD QZ QaQ Qk8 Qha Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import QhA Qkb.
Import SourceSemantics.
Import QzZ QaH Qab Qap.
Definition Ynz {F}(s:state 64 F)frame:=exists sp fp,Yl s frame 208=panSem.Word sp/\Yl s frame 224=panSem.Word fp/\ w2n sp<=scratchEnd/\aligned 3 sp/\Y0K sp fp.
Local Opaque guestAst.
End Qez.
Module Qgk.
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
Import QG QT QN QJ Qaf Qac QQ Qah Qaw QbP QgE Qzg Q33 Qzr Qai Qk8 QzZ Qez QfF QYK QjY QZ QBz QU QaH QbX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qap Qg5.
Definition opened_child_layout {F}(t:state 64 F)child:=YH child/\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\ exists rec,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child.
Theorem Y3K input ctxt s0 k x ls rt t child lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start root_open x ->QJ.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yf3 ls rt ->evaluate(Yf3,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->Ynz t child/\ opened_child_layout t child.
Proof.
intros D start U P Site Enter Run Time.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(Yaa _ _ _ D).
set(en:=set_locals ls(dec_clock x))in*.
assert(Visit:reached QG.entry_call start Yf3 en).
{ eapply reached_child;[exact Site|unfold root_open;apply bound_run with(rt:=rt);exact Enter]. }
assert(Me:=path_mapped _ _ _ _ M Visit).
pose proof(YY6 en t _ Run)as Strict.
pose proof(Y8d start en(lower+1)M B U P Visit ltac:(lia))as Arena.
assert(Binds:Ya en(strlit "kind")(n2w 0) /\exists msg,Ya x(strlit "msg")msg/\Ya en(strlit "msg")msg).
{ destruct Enter as(vs&Args&Lookup&Tick).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[v|]eqn:V in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Lookup;rewrite(YN _ _ C _ _ Site),Ybqp in Lookup.
destruct(_&&_)%bool eqn:Sh in Lookup;[injection Lookup as L _|discriminate Lookup].
apply andb_true_iff in Sh as(_&S);apply bool_decide_spec in S;inversion S as[|a a' b b' Shape Rest];subst.
destruct(YfI v(eq_sym Shape))as[msg ->].
unfold en,Ya;cbn[set_locals locals];split;[vm_compute;reflexivity|exists msg;split;[exact V|vm_compute;reflexivity]]. }
destruct Binds as(Kind&msg&Arg&Msg).
destruct(YbeO start x msg C Site Arg)as(proc&Clock&At&Ptr&_).
assert(Ord:clock en<=clock x)by(unfold en;cbn[clock set_locals dec_clock set_clock];lia).
pose proof(YcTK start proc msg(lower+1)M(YNg start(lower+1)M B U P)ltac:(lia)At Ptr)as Extent.
destruct(Arena)as(hp&fp&sp& (Hp&Fp&Sp) &Lo&Hi&Floor&Order&Top&Ah&Af&As_).
pose proof(Ye8 input ctxt s0 k QG.entry_call Yf3 en(strlit "evm_empty")D Visit ltac:(cbn;auto))as Empty.
pose proof(Ye8 input ctxt s0 k QG.entry_call Yf3 en(strlit "cur_cont")D Visit ltac:(cbn;auto))as Cur.
destruct(Ye8 input ctxt s0 k QG.entry_call Yf3 en(strlit "ev")D Visit ltac:(cbn;auto))as(parent&Ev).
assert(Gap:w2n msg+176<=w2n fp)by lia.
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt fp);lia).
destruct(Yl en msg 120)as[len]eqn:L;destruct(Yl en msg 40)as[g]eqn:G;destruct(Yl en msg 48)as[bank]eqn:Bank.
pose proof(YH7 en t parent msg fp sp len _ Me Ev Msg Fp Sp Order(or_introl Gap)Room L Run)as Length.
destruct(YazH en t parent(n2w 0)msg fp sp len g bank _ Me Empty Ev Cur Kind Msg Fp Sp Order(or_introl Gap)Room L Length G Bank Run)as(rec&E&Active&X&Y).
injection E as<-;split;[exists sp,fp;unfold Y0K;auto 7|].
assert(Arena0:YbQu en)by(exists fp,sp;auto 7).
destruct(YbQv en t _(proj1 Me)Arena0 Run)as(f&Eq&Record);injection Eq as<-.
destruct(YVJ en t parent(n2w 0)msg fp sp len g bank _ Me Ev Cur Kind Msg Fp Sp Order(or_introl Gap)Room L Length G Bank Run)as(f&_&Eq&_&_&_&_&_&Rec).
injection Eq as<-;split;[exact Record|split;assumption].
Qed.
End Qgk.
Module QtA.
Import Base Classical.
Import words.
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
Import Qa5 QnL Qak QbB QfX QY QaM QaH QJ QgM.
Local Opaque Ybk Yd9 Ylp evaluate Yi guestAst.
Import QbX Qap QcZ QBz QdR Qkd Qaf Qgk Qez QY Qai QaH QfF Qab.
Import SourceSemantics.
Local Opaque Yi guestAst evaluate.
Lemma YcTm {F}(s t:state 64 F)p name args ps callee tail child:code s=Yi ->prefix_target(Ypy name)[]p=Some(DecCall(strlit "child")One name args tail) ->FLOOKUP Yi name=Some(ps,(callee,One)) ->checked_return 12(strlit "child")tail=true ->evaluate(p,s)=(Some(panSem.Return(ValWord child)),t) ->exists caller ls rt opened after last,reached p s(DecCall(strlit "child")One name args tail)caller/\ QJ.entry_call caller name args callee ls rt/\ reached p s callee(set_locals ls(dec_clock caller)) /\ evaluate(callee,set_locals ls(dec_clock caller))=(Some(panSem.Return(ValWord child)),opened) /\ reached p s tail after/\Yj after=Yj opened/\Ya after(strlit "child")child/\ evaluate(tail,after)=(Some(panSem.Return(ValWord child)),last) /\memory t=memory last.
Proof.
intros C Prefix D Check Run;destruct(Yhh _ _ _ _ Prefix _ _ _ _ _(reached_root p s)Run)as(b&z&Path&At&_&E).
destruct(YsJ _ _ _ _ _ Path _ _ E)as(post&Same&Data);rewrite Run in Same;injection Same as<-.
destruct(Yz3 _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&sh&v&mid&last&A&L&Reach&Body&TailSite&Exec).
pose proof(eq_trans(YlT _ _ _ _ At)C)as Cb.
pose proof(Yal _ _ _ _ _ _ _ _ _ Cb D L)as ->.
destruct(YfI v(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(rv& ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Ptr:Ya after(strlit "child")rv)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YbQs 12(strlit "child")tail Check after last _ rv Ptr Exec)as Value;injection Value as<-.
assert(Tick:clock b<>0)by(pose proof(Y2h _ _ _ _ _ _ _ _ E);lia).
exists b,ls,sh,mid,after,last;split;[exact At|split;[exists vs;auto|split;[exact Reach|split;[exact Body|split;[exact TailSite|split;[reflexivity|split;[exact Ptr|split;[exact Exec|]]]]]]]].
pose proof(f_equal fst Data)as M;change(memory t=memory z)in M;rewrite M.
exact(YbSM _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body Exec).
Qed.
Definition YcTn {F}(start:state 64 F)lower tail:=forall s t frame,reached QG.entry_call start tail s ->Ya s(strlit "child")frame ->Ynz s frame ->evaluate(tail,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->Ynz t frame.
Lemma YcTo {F}(s t:state 64 F)frame:memory t=memory s ->Ynz s frame ->Ynz t frame.
Proof. intros M(sp&fp&X&Y&Bound&A&O);exists sp,fp;unfold Yl in*;rewrite M;auto. Qed.
Definition YcTp {F}(start:state 64 F)lower:=forall s t frame,reached QG.entry_call start YaA s ->Ya s(strlit "child")frame ->opened_child_layout s frame ->Ynz s frame ->evaluate(YaA,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->Ynz t frame.
Theorem YcTq input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YcTp start lower ->forall s t frame,reached QG.entry_call start Ycq s ->evaluate(Ycq,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->Ynz t frame.
Proof.
intros D start Prior Saved ProcessTail.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
intros s t frame At Run Time.
destruct(YcTm s t _ _ _ _ _ _ frame(YN _ _ C _ _ At)process_open_site Ybqp(proj2 child_return_checks)Run)as(b&ls&rt&mid&after&last&Visit&Enter&Open&Body&Post&M&Ptr&Tail&Last).
pose proof(YDr _ _ _ _ Open)as Before;rewrite Run,Body in Before;cbn[snd]in Before.
pose proof(YDr _ _ _ _ Post)as After;rewrite Run,Tail in After;cbn[snd]in After.
destruct(Y3K input ctxt s0 k b ls rt mid frame lower D Prior Saved(reached_trans _ _ _ _ _ _ At Visit)Enter Body ltac:(lia))as(Packet&Layout).
apply(YcTo last t frame Last).
exact(ProcessTail after last frame(reached_trans _ _ _ _ _ _ At Post)Ptr ltac:(change(opened_child_layout(Yj after)frame);rewrite M;exact Layout) (YcTo mid after frame(f_equal(@memory _ _)M)Packet)Tail ltac:(lia)).
Qed.
End QtA.
Module QfE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qdc QaS ProtectedGlobal Qbz.
Open Scope N_scope.
Import Parameters.
Import Qa6 Qbd QhG QbW QbG Qg8 QaA Qak QQ Qdi QgW QaX QG.
Example system_entry_after_state_init:forallb(cut_entry Yeg YKa YP4)(functions guestAst)=true/\ YfA Yeg YKa YP4 QG.entry_call=true/\ YfA Yeg YKa YP4(Yh guestFn_process_unchecked_system_transaction)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcTr {F}(start st:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yev st ->exists buf,FLOOKUP(globals st)sk_key=Some(ValWord buf) /\YaJ(w2n buf+64)(globals st).
Proof.
intros M Base Site.
destruct(YkM _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yev<>Call(Some(None,None))(strlit "state_init")YFS)by(vm_compute;discriminate);congruence. }
destruct(YbP _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YN _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkD _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
destruct(YcQp start _ last v M Base E Run)as(buf&Key&Floor).
exists buf;auto.
Qed.
Import QaH Qab.
End QfE.
Module Qc1.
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
Import alignment.
Import QT QN Qae Qad QcB QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaKd Qa4.
Import QaKe ProtectedGlobal Qdc QaS.
Definition YaF:=strlit "mpt_nib_scratch".
Definition YcTs:=[(strlit "empty_trie_root",32);(strlit "empty_code_hash",32)].
Definition YcTt:=Seq YcFg(Seq YcFh YcFf).
Theorem YcTu {F}(s t:state 64 F)hp ret:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_mpt_init,s)=(Some(panSem.Return ret),t) ->exists buf,FLOOKUP(globals t)YaF=Some(ValWord buf) /\YaJ(w2n buf+64)(globals t).
Proof.
intros C H Hi E;change(evaluate(allocation_prefix YcTs(Seq(Ymm YaF 64)YcTt),s)=(Some(panSem.Return ret),t))in E.
pose proof(YcFd YcTs _ s t hp ret eq_refl C H Hi E)as First.
destruct(allocation_result YcTs hp(globals s))as[buf gs].
destruct First as(u&Gu&Ptr& (Low&Upper) &Cu&Tail).
destruct(YaG(Ymm YaF 64)YcTt u t ret eq_refl Tail)as(b&Alloc&Rest).
destruct(Ytu u b YaF 64 buf Cu Ptr Upper eq_refl Alloc)as(Room&High&Al&Gb).
set(nh:=Yac buf(n2w 64))in*.
assert(Hb:Yn b nh)by(unfold Yn;rewrite Gb,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cu)as Cb.
destruct(YaG YcFg _ b t ret eq_refl Rest)as(v&Hash&Next).
destruct(Ytu b v _ 40 nh Cb Hb High eq_refl Hash)as(Rh&Vh&_&Gv).
set(kh:=Yac nh(n2w 40))in*.
assert(Hv:Yn v kh)by(unfold Yn;rewrite Gv,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Hash)Cb)as Cv.
destruct(YaG YcFh _ v t ret eq_refl Next)as(z&Key&End).
destruct(Ytu v z _ 16 kh Cv Hv Vh eq_refl Key)as(Rk&Zk&_&Gz).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Key)Cv)as Cz.
assert(G:forall k,call_global_check k(preserves_key k 6)YcFf=true ->FLOOKUP(globals t)k=FLOOKUP(globals z)k)by(intros k Q;exact(YbU k _(YbM k 6)_ Q z t _ Cz End)).
exists buf;split;[rewrite(G _ eq_refl),Gz,Gv,Gb,!FLOOKUP_UPDATE;reflexivity|].
exists(Yac kh(n2w 16));split;[rewrite(G _ eq_refl),Gz,!FLOOKUP_UPDATE;reflexivity|lia].
Qed.
End Qc1.
Module Qg1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import QJ QaNL.
Import alignment.
Import Qab.
Definition Yy7:=YcR8(strlit "hdr").
End Qg1.
Module Qdf.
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
Import Qa6 QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Example block_pointer_after_init:forallb(Qag.entry_ok(strlit "bs")YdE)(functions guestAst)=true/\keeps_key(strlit "bs")YdE Yev=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qab.
Local Abbreviation system_body:=(Yh guestFn_process_unchecked_system_transaction).
End Qdf.
Module Qdn.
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
Import QN QT QQ QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj QG.
Import Qha QgV QY Qkl Qkb Qab.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC Qek Qp4 Qkk Qde QrA Qth QAp QzI Qnl Qcq QaT QaB QeZ Qag Qfn Qy7 Qdq QHZ Qbm QIi QIj QIt QfX QaM QcB.
Import QHR Qdf Qfq Qa6 Qan Qac.
Example initialized_block_key_frame:keeps_key(strlit "bs")YdE YB7=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcTv {F}(start s t:state 64 F)ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_state_init)s ->evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->exists bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\w2n YG<=w2n bs.
Proof.
intros M Base Site Run;set(root:=Yh guestFn_state_init)in*.
destruct(Yhh _ _ _ _ block_factory_position root s s t ret(reached_root _ _)Run)as(u&last&Path&At&_&Whole).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(YcSs start u YRl M Base eq_refl Visit)as(bs&H&Low&Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(YaG(Ymm(strlit "bs")80)YB7 u last ret eq_refl Whole)as(mid&Alloc&Init).
destruct(Ytu u mid _ 80 bs(proj1 Mu)H Hi eq_refl Alloc)as(_&_&_&G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(YsJ _ _ _ _ _ Path _ _ Whole)as(z&All&Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists bs;split;[|exact Low];rewrite Gl,(Yao _ _(proj1 block_pointer_after_init) (YB7,mid) (proj1(YI _ _ _ _ Alloc Mu))initialized_block_key_frame _ _ Init);exact Bs.
Qed.
End Qdn.
Module QaNp.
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
Import QN QT QQ QaQ Qad QiF Qef Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qae Qkl Qkb Qab.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC Qek Qp4 Qkk Qde QrA Qth QAp QzI Qnl Qcq QaT QaB Qam QeZ Qag Qy7 Qdq QHZ Qbm QIi QIj QcB QhG Qbz Qdc.
Lemma YcTw {F}(s t:state 64 F)buf ret:mapped s ->Yn s buf ->w2n buf<=w2n Yy ->evaluate(journal_tail,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)sk_key=Some(ValWord buf).
Proof.
intros M H Hi E;change(evaluate(Seq Ybol YcQn,s)=(Some(panSem.Return ret),t))in E.
destruct(YaG Ybol YcQn s t ret eq_refl E)as(mid&A&Tail).
destruct(Ytu s mid sk_key 64 buf(proj1 M)H Hi eq_refl A)as(_&_&_&G).
rewrite(Yao _ _ sk_alloc_callees(YcQn,mid) (proj1(YI _ _ _ _ A M))eq_refl _ _ Tail).
change(FLOOKUP(globals mid)sk_key=Some(ValWord buf));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YcTx {F}(s t:state 64 F)base hp ret:mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord base) ->Yn s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n base+80<=w2n hp ->w2n hp<=w2n Yy ->evaluate(YboZ,s)=(Some(panSem.Return ret),t) ->exists buf,FLOOKUP(globals t)sk_key=Some(ValWord buf) /\records_in_order t base hp buf[YaL].
Proof.
intros M G Hp Al Low Room Limit Run;destruct(Yc4 _ _ _ _ _ _ Run)as(u&W1&Rest).
destruct(Yc4 _ _ _ _ _ _ Rest)as(v&W2&Last).
destruct(YcSl s u base 56 G W1)as(G1&_).
destruct(YcSl u v base 64 ltac:(rewrite G1;exact G)W2)as(G2&_).
destruct(YboW(strlit "bs")80[YaL]journal_tail v t base hp ret(or_intror eq_refl)eq_refl(YI _ _ _ _ W2(YI _ _ _ _ W1 M))ltac:(rewrite G2,G1;exact G)ltac:(unfold Yn;rewrite G2,G1;exact Hp)Al Low Room Limit Last)as(mid&buf& (Ptr&Abuf&Bounds&Row&_) &Map&_&Bind&Tail).
exists buf;split;[exact(YcTw mid t buf ret Map Ptr(proj2 Bounds)Tail)|].
destruct(Ybob mid t base buf ret Map Bind Ptr Abuf ltac:(lia)ltac:(lia) (proj2 Bounds)Tail)as(stop&H&A&End&Rows&Frame).
apply(YcSn mid t base hp buf[YaL]80(fun _=>True)Row Room(proj1(evaluate_invariants _ _ _ _ Tail))).
- intros r[<-|[]];split;[reflexivity|exact Logic.I].
- intros;exact Logic.I.
- intros a Bound _;apply(Frame a Bound);intros r[].
Qed.
End QaNp.
Module QaNq.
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
Import QN QT QQ QaQ Qad QiF Qef QaO Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qae Qkl Qkb Qab.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC Qek Qp4 Qkk Qde QrA Qth QAp QzI Qnl Qcq QaT QaB Qam QeZ Qag Qfn Qy7 Qdq QHZ Qbm QIi QIj Qac QIt Qbl QcA QHC QfX QaM QcB Qar Qbq Qfq QaNp Qbz Qdn.
Theorem YcTy {F}(s t:state 64 F)ret:mapped s ->YZ s ->evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->exists base lo buf,FLOOKUP(globals t)(strlit "bs")=Some(ValWord base) /\FLOOKUP(globals t)sk_key=Some(ValWord buf) /\ w2n base+80<=w2n lo/\records_in_order t base lo buf[YaL].
Proof.
intros M Arenas Run;set(root:=Yh guestFn_state_init)in*.
destruct(Yhh _ _ _ _ block_factory_position root s s t ret(reached_root _ _)Run)as(u&last&Path&At&_&Whole).
destruct(YfS _ _ _ _ _ Path)as(pre&Cut&Data).
pose proof(YwS _ YcRp(before_mark YKl root)ltac:(vm_compute;reflexivity)s pre _ M Arenas Cut Logic.I)as(base&fp&sp&Ptr&Ord).
pose proof(f_equal snd Data)as G;change(globals pre=globals u)in G;unfold YaH in Ptr;rewrite G in Ptr.
destruct Ord as(Low&Limit&_);pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(YaG(Ymm(strlit "bs")80)YB7 u last ret eq_refl Whole)as(mid&Alloc&Init).
destruct(Ytu u mid _ 80 base(proj1 Mu)(proj1 Ptr)Limit eq_refl Alloc)as(Room&High&Al&Gl).
set(h:=Yac base(n2w 80))in*.
assert(B:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord base))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(H:Yn mid h)by(unfold Yn;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
pose proof(YI _ _ _ _ Alloc Mu)as Mm.
assert(Binding:FLOOKUP(globals last)(strlit "bs")=Some(ValWord base)).
{ rewrite(Yao _ _ block_state_unchanged_by_tables(YB7,mid)(proj1 Mm)initialized_block_key_frame _ _ Init);exact B. }
rewrite block_initializer_shape in Init;destruct(Yc4 _ _ _ _ _ _ Init)as(y&Store&Tail).
destruct(Ybr _ _ _ _ Store)as(_&Gy).
destruct(YboW(strlit "bs")80 block_rows YboZ y last base h ret(or_intror eq_refl)block_rows_checked(YI _ _ _ _ Store Mm)ltac:(rewrite Gy;exact B)ltac:(unfold Yn;rewrite Gy;exact H)Al ltac:(lia)Room High Tail)as(q&lo& (PtrLo&AlLo&Bounds&_) &Mq&_&Gq&Extra).
destruct(YcTx q last base lo ret Mq Gq PtrLo AlLo ltac:(lia)ltac:(lia) (proj2 Bounds)Extra)as(buf&Kbuf&Table).
destruct(YsJ _ _ _ _ _ Path _ _ Whole)as(z&All&Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal fst Keep)as Mem;change(memory t=memory last)in Mem.
pose proof(f_equal snd Keep)as G2;change(globals t=globals last)in G2.
pose proof(YI _ _ _ _ Run M)as Mt;pose proof(YI _ _ _ _ Whole Mu)as Ml.
assert(Dom:memaddrs t=memaddrs last)by(rewrite(proj2 Mt),(proj2 Ml);reflexivity).
exists base,lo,buf;split;[rewrite G2;exact Binding|split;[rewrite G2;exact Kbuf|split;[lia|]]].
apply(YcSn last t base lo buf _ 80(fun _=>True)Table ltac:(lia)Dom).
- intros r[<-|[]];split;[reflexivity|exact Logic.I].
- intros;exact Logic.I.
- intros a _ _;rewrite Mem;reflexivity.
Qed.
End QaNq.
Module QaNr.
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
Import QT QU Qam QaK QaO.
Open Scope N_scope.
Import QiF Qad QN Qa7.
Local Opaque evaluate Yi.
Import Qae.
Import alignment.
Import Ql3 Qeu QaCi.
Theorem YcTz {F} (s t:state 64 F)tab nodes cap ret:code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "ncap") (n2w cap) ->Yn s nodes ->w2n tab+88<=w2n nodes ->w2n nodes<=w2n Yy -> (cap+1)*32<dimword 64 ->evaluate(YaZH,s)=(Some(panSem.Return ret),t) ->Yn t(Yac(Yac nodes(n2w((cap+1)*32))) (n2w((cap+1)*8))).
Proof.
intros C T Cap Hp Beyond Fit Counts E.
destruct(YbdN _ _ _ _ _ _ _ _ C Hp Fit(YaZG _ _ 32 Cap)E)as(u&final&order&OrderExact&Lu&Mu&Cu&Ou&Room&Limit&Run&Out&Gout).
assert(Tu:Ya u(strlit "t")tab/\ Ya u(strlit "nodes")nodes/\ Ya u(strlit "ncap") (n2w cap)).
{ unfold Ya;rewrite Lu,!FLOOKUP_UPDATE;auto. }
destruct Tu as(Tu&Nu&Capu).
destruct(Yc4 _ _ _ _ _ _ Run)as(v&Put&Tail).
destruct(YbT _ _ _(Var Local(strlit "nodes"))_ _(Ybj u _ _(n2w 40)Tu)Nu Put)as(_&Node&Other).
destruct(Ybr _ _ _ _ Put)as[Lv Gv].
assert(Ov:Yn v order)by(unfold Yn;rewrite Gv;exact Ou).
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Put)Cu).
assert(Kv:Ya v(strlit "ncap") (n2w cap))by(unfold Ya;rewrite Lv;exact Capu).
destruct(YbdN _ _ _ _ _ _ _ _ Cv Ov Limit(YaZG v cap 8 Kv)Tail)as(w&z&stop&StopExact&Lw&Mw&Cw&Hstop&OrdRoom&End&Init&Mfinal&Gfinal).
assert(W:Ya w(strlit "t")tab/\ Ya w(strlit "order")order/\ Ya w(strlit "ncap") (n2w cap)).
{ unfold Ya;rewrite Lw,!FLOOKUP_UPDATE,Lv;auto. }
destruct W as(Tw&Ow&Kw).
destruct(YaAQ w w z _ _ _ YaZI ret eq_refl(YaZK _ _ _ _ Tw Ow Kw)Init)as(-> &_&Writes).
assert(G:globals z=globals w)by(exact(globals_check_sound _ YC2 YaZI eq_refl w z _ Cw Init)).
unfold Yn;rewrite<-Gout,<-Gfinal,G;rewrite<-OrderExact,<-StopExact;exact Hstop.
Qed.
End QaNr.
Module QaNs.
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
Import QT QU Qam QaK QaO.
Open Scope N_scope.
Import QiF Qad QN Qa7.
Local Opaque evaluate Yi.
Import Qae QgI Qa1 QaAa QaCi QBi QaNr Qox.
Import alignment.
Definition YcU0 nodes cap:=Yac(Yac nodes(n2w((cap+1)*32))) (n2w((cap+1)*8)).
Definition YcU1 tab len raw:=YcU0(initial_node_array tab len raw) (N.max 2(w2n raw)).
Theorem YcU2 {F} (s t:state 64 F)tab keys len stride raw cap ret:aligned 3 keys ->code s=Yi ->Yn s keys ->w2n tab+88<=w2n keys ->w2n keys<=w2n Yy ->Ya s(strlit "t")tab ->Ya s(strlit "key_len")len ->Ya s(strlit "stride")stride ->Ya s(strlit "cap")raw ->Ya s(strlit "ncap") (n2w cap) -> (cap+1)*32<dimword 64 ->evaluate(YaZT,s)=(Some(panSem.Return ret),t) ->Yn t(YcU0(Yac keys(n2w(cap+1)*stride)%w)cap).
Proof.
intros AK C Hp HFit Fit T L S R K Small Run.
assert(Values:header_values s YaZQ(YaZU len stride raw)).
{ unfold YaZQ,YaZU;cbn[header_values];repeat split;intros u Lu;cbn[eval];rewrite ?Lu;assumption||reflexivity. }
destruct(YaZP s tab _ _ _ Values s t ret eq_refl T Run)as(u&Lu&Gu&Cu&Init&KeyRun).
assert(bytes:eval u YaZR=Some(ValWord((n2w(cap+1))*stride)%w)).
{ cbn[YaZR eval extra.OPT_MMAP];rewrite Lu,K,S;change(Some(ValWord(((n2w cap:word 64)+(n2w 1+n2w 0))*stride)%w)=Some(ValWord(n2w(cap+1)*stride)%w));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
assert(Hu:Yn u keys)by(unfold Yn;rewrite Gu;exact Hp).
destruct(YbdN _ _ _ _ _ _ _ _(eq_trans Cu C)Hu Fit bytes KeyRun)as(v&last&nodes&Exact&Lv&Mv&Cv&Nv&KeyRoom&NodeFit&Stores&End&GE).
assert(Tv:Ya v(strlit "t")tab/\ Ya v(strlit "keys")keys/\ Ya v(strlit "ncap") (n2w cap)).
{ unfold Ya;rewrite Lv,!FLOOKUP_UPDATE,Lu;auto. }
destruct Tv as(Tv&Key&Kv);destruct(Yc4 _ _ _ _ _ _ Stores)as(z&Put&Tail).
destruct(YbT _ _ _(Var Local(strlit "keys"))_ _(Ybj v _ _(n2w 32)Tv)Key Put)as(_&KeySlot&Old).
destruct(Ybr _ _ _ _ Put)as(Lz&Gz).
assert(Tz:Ya z(strlit "t")tab)by(unfold Ya;rewrite Lz;exact Tv).
assert(Kz:Ya z(strlit "ncap") (n2w cap))by(unfold Ya;rewrite Lz;exact Kv).
assert(Nz:Yn z nodes)by(unfold Yn;rewrite Gz;exact Nv).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Put)Cv)as Cz.
pose proof(YcTz z last tab nodes cap ret Cz Tz Kz Nz ltac:(lia)NodeFit Small Tail)as Result.
unfold Yn;rewrite<-GE,<-Exact;exact Result.
Qed.
Theorem YcU3 {F} (s t:state 64 F)tab len raw ret:code s=Yi ->Yn s tab ->w2n tab<=w2n Yy ->Ya s(strlit "key_len")len ->Ya s(strlit "cap")raw -> (N.max 2(w2n raw)+1)*32<dimword 64 ->evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->Yn t(YcU1 tab len raw).
Proof.
intros C Hp Fit Key Cap Small E.
destruct(YbdN _(Const(n2w 88))_ _ _ _(n2w 88)_ C Hp Fit eq_refl E)as(entry&final&keys&Exact&L&M&Cu&Hu&Room&Limit&Tail&End&GE).
change(w2n tab+88<=w2n keys)in Room.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&u&V&T& ->).
assert(Le:Ya entry(strlit "key_len")len)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Key).
cbn[eval extra.OPT_MMAP]in V;rewrite Le in V;change(Some(ValWord(table_stride len))=Some v)in V;injection V as<-.
destruct(returned_decl _ _ _ _ _ _ _ T)as(v&z&Vc&Guard& ->).
cbn[eval set_var set_locals locals]in Vc;rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE,Cap in Vc;injection Vc as<-.
lazymatch type of Guard with evaluate(_,?st)=_=>set(before:=st)in Guard end.
assert(Ncap:Ya before(strlit "ncap")raw)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Guard.
cbn[evaluate_body eval]in Guard;rewrite Ncap in Guard;cbn[ValWord word_cmp]in Guard;rewrite word_lo_w2n in Guard.
change(w2n(n2w 2:word 64))with 2 in Guard.
assert(Result:Yn z(YcU0(Yac keys(n2w(N.max 2(w2n raw)+1)*table_stride len)%w) (N.max 2(w2n raw)))).
{ destruct(N.ltb_spec(w2n raw)2)as[Low|High]in Guard.
- cbn[negb]in Guard.
rewrite(evaluate_eqn(Assign _ _ _))in Guard;cbn[evaluate_body eval]in Guard.
lazymatch type of Guard with context[is_valid_value ?x ?y ?z ?w]=>destruct(is_valid_value x y z w)in Guard end;try discriminate Guard.
eapply(YcU2 _ _ tab keys len(table_stride len)raw);try exact Guard;try solve[rewrite Exact;apply aligned_align];try exact Small;try exact Hu;try exact Cu;try assumption;unfold before,Ya;cbn[set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;try reflexivity;try assumption;rewrite N.max_l by lia;reflexivity.
- rewrite(evaluate_eqn panLang.Skip)in Guard.
eapply(YcU2 before _ tab keys len(table_stride len)raw);try exact Guard;try solve[rewrite Exact;apply aligned_align];try exact Small;try exact Hu;try exact Cu;try assumption;unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;try reflexivity;try assumption;rewrite N.max_r by lia;rewrite n2w_w2n;reflexivity. }
unfold Yn,YcU1,initial_node_array;rewrite<-GE,<-Exact;exact Result.
Qed.
End QaNs.
Module QaNt.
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
Import QN QT QQ QaQ Qad QiF Qef QaO Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qae Qkl Qkb Qab.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC Qek Qp4 Qkk Qde QrA Qth QAp Qbj Qo8 QzI Qnl Qam QaB QaT QeZ Qcq QaNs Qy7 Qdq QHZ.
Definition row_end(hp:word 64)(r:record_table):=YcU1 hp(n2w(record_key_size r)) (n2w(2*record_half r)).
Definition YbAn(rows:list record_table)(hp:word 64):=List.fold_left row_end rows hp.
Lemma YcU4 {F}(s t:state 64 F)hp size half:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->(N.max 2(w2n(n2w(2*half):word 64))+1)*32<dimword 64 ->evaluate(YboE size half,s)=(None,t) ->Yn t(YcU1 hp(n2w size) (n2w(2*half))).
Proof.
intros M Hp Lim Small Run;destruct(Ydh s t(Some(strlit "t"))_ _ Run)as(p&ls&sh&ret&fin& (vs&A&Lookup&Tick) &E&Frame&Loc).
cbn[YI6 extra.OPT_MMAP eval]in A;injection A as<-.
unfold lookup_code in Lookup;rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
change(Yn(Yj t)(YcU1 hp(n2w size)(n2w(2*half))));rewrite Frame;lazymatch type of E with evaluate(_,?en)=_=>exact(YcU3 en fin hp(n2w size)(n2w(2*half))ret(proj1 M)Hp Lim eq_refl eq_refl Small E)end.
Qed.
Theorem YcU5 {F}name rows tail(s t:state 64 F)hp ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy -> (forall r,List.In r rows ->(N.max 2(w2n(n2w(2*record_half r):word 64))+1)*32<dimword 64) ->evaluate(fold_right(YboL name)tail rows,s)=(Some(panSem.Return ret),t) ->exists mid,mapped mid/\Yn mid(YbAn rows hp) /\w2n(YbAn rows hp)<=w2n Yy/\evaluate(tail,mid)=(Some(panSem.Return ret),t).
Proof.
revert s hp;induction rows as[|r more IH];intros s hp M Hp Lim Small E;[exists s;auto|].
change(evaluate(YboL name r(fold_right(YboL name)tail more),s)=(Some(panSem.Return ret),t))in E.
unfold YboL in E;destruct(YaG(YboE _ _)_ s t ret eq_refl E)as(u&A&Rest).
destruct(Yc4 _ _ _ _ _ _ Rest)as(v&Put&Next).
pose proof(YcU4 s u hp _ _ M Hp Lim(Small r(or_introl eq_refl))A)as End.
pose proof(YI _ _ _ _ A M)as Mu;destruct(Ybr _ _ _ _ Put)as(_&G).
assert(Hi:w2n(row_end hp r)<=w2n Yy).
{ destruct(Y4D s u(YboE _ _)None(w2n hp)eq_refl M ltac:(exists hp;split;[exact Hp|lia])A(or_introl eq_refl))as(q&Q&_&Bound).
change(Yn u(row_end hp r))in End;unfold Yn in Q,End;rewrite End in Q;injection Q as<-;exact Bound. }
apply(IH v(row_end hp r) (YI _ _ _ _ Put Mu)ltac:(unfold Yn;rewrite G;exact End)Hi(fun a H=>Small a(or_intror H))Next).
Qed.
End QaNt.
Module Qaz.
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
Import QN QT QQ QaQ Qad QiF Qef QaO Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qae Qkl Qkb Qab.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC Qek Qp4 Qkk Qde QrA Qth QAp QzI Qnl Qcq QaT QaB Qam QeZ Qag Qfn Qy7 Qdq QHZ Qbm QIi QIj Qac QIt Qbl QcA QHC QfX QaM QcB Qar Qbq Qfq QaNp Qbz Qdn QaNt.
Definition YE(base:word 64):=YbAn[YaL] (YbAn block_rows(Yac base(n2w 80))).
Lemma YcU6 r:List.In r(block_rows++[YaL]) -> (N.max 2(w2n(n2w(2*record_half r):word 64))+1)*32<dimword 64.
Proof. cbn[block_rows List.app List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity. Qed.
Theorem YcU7 {F}(s t:state 64 F)ret:mapped s ->YZ s ->evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->exists base,FLOOKUP(globals t)(strlit "bs")=Some(ValWord base) /\FLOOKUP(globals t)sk_key=Some(ValWord(YE base)).
Proof.
intros M Arenas Run;set(root:=Yh guestFn_state_init)in*.
destruct(Yhh _ _ _ _ block_factory_position root s s t ret(reached_root _ _)Run)as(u&last&Path&At&_&Whole).
destruct(YfS _ _ _ _ _ Path)as(pre&Cut&Data).
pose proof(YwS _ YcRp(before_mark YKl root)ltac:(vm_compute;reflexivity)s pre _ M Arenas Cut Logic.I)as(base&fp&sp&Ptr&Ord).
pose proof(f_equal snd Data)as G;change(globals pre=globals u)in G;unfold YaH in Ptr;rewrite G in Ptr.
destruct Ord as(Low&Limit&_);pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(YaG(Ymm(strlit "bs")80)YB7 u last ret eq_refl Whole)as(mid&Alloc&Init).
destruct(Ytu u mid _ 80 base(proj1 Mu)(proj1 Ptr)Limit eq_refl Alloc)as(Room&High&Al&Gl).
set(h:=Yac base(n2w 80))in*.
assert(B:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord base))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(H:Yn mid h)by(unfold Yn;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
pose proof(YI _ _ _ _ Alloc Mu)as Mm.
assert(Binding:FLOOKUP(globals last)(strlit "bs")=Some(ValWord base)).
{ rewrite(Yao _ _ block_state_unchanged_by_tables(YB7,mid)(proj1 Mm)initialized_block_key_frame _ _ Init);exact B. }
rewrite block_initializer_shape in Init;destruct(Yc4 _ _ _ _ _ _ Init)as(y&Store&Tail).
destruct(Ybr _ _ _ _ Store)as(_&Gy).
destruct(YcU5(strlit "bs")block_rows YboZ y last h ret(YI _ _ _ _ Store Mm)ltac:(unfold Yn;rewrite Gy;exact H)High(fun r In=>YcU6 r(List.in_or_app _ _ _(or_introl In)))Tail)as(q&Mq&Hq&Hiq&Extra).
destruct(Yc4 _ _ _ _ _ _ Extra)as(v&Z1&Rest);destruct(Yc4 _ _ _ _ _ _ Rest)as(w&Z2&One).
destruct(Ybr _ _ _ _ Z1)as(_&G1);destruct(Ybr _ _ _ _ Z2)as(_&G2).
destruct(YcU5(strlit "bs") [YaL]journal_tail w last(YbAn block_rows h)ret(YI _ _ _ _ Z2(YI _ _ _ _ Z1 Mq))ltac:(unfold Yn;rewrite G2,G1;exact Hq)Hiq(fun r In=>YcU6 r(List.in_or_app _ _ _(or_intror In)))One)as(end_&Me&He&Hie&J).
pose proof(YcTw end_ last _ ret Me He Hie J)as Buf.
destruct(YsJ _ _ _ _ _ Path _ _ Whole)as(z&All&Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal snd Keep)as G2';change(globals t=globals last)in G2'.
exists base;rewrite G2';exact(conj Binding Buf).
Qed.
End Qaz.
Module QcN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qdc ProtectedGlobal Qbz.
Open Scope N_scope.
Import Parameters.
Import Qa6 QhG QbW QbG Qg8 QaA Qak QQ Qdi QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah QcW Qfq Qcq QaT QaL Qaa QG Qde.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ Qaa Qdn Qan QaNq Qaz.
Definition bounded_empty_read {F}(s:state 64 F)(hp bs tab:word 64):=YBI s hp tab 20 24 YBT/\w2n tab+88<=w2n(YE bs) /\ YBI s(YE bs)tab 20 24 YBT.
Lemma bounded_empty_read_frame {F}(s t:state 64 F)hp next bs tab:bounded_empty_read s hp bs tab ->w2n hp<=w2n next ->memaddrs t=memaddrs s -> (forall off,off<=80 ->Yl t tab off=Yl s tab off) ->bounded_empty_read t next bs tab.
Proof.
intros(E&Bound&Tight)Grow Dom Cells;split;[exact(YQC _ _ _ _ _ _ _ _ E Grow Dom Cells)|split;[exact Bound|exact(YQC _ _ _ _ _ _ _ _ Tight(N.le_refl _)Dom Cells)]].
Qed.
Definition YcO {F}(s:state 64 F)(hp:word 64):=exists bs tab,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\Yan s bs 72 tab/\ w2n YG<=w2n bs/\w2n bs+80<=w2n tab/\w2n tab+88<=w2n hp/\bounded_empty_read s hp bs tab.
Lemma YqT {F}(s t:state 64 F)(hp next:word 64):YcO s hp ->w2n hp<=w2n next ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s -> (forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YcO t next.
Proof.
intros(bs&tab&B& (D&Slot) &Low&Gap&Fit&Empty)Grow G Dom Mem.
exists bs,tab;split;[rewrite G;exact B|split;[split;[rewrite Dom;exact D|unfold Yl;rewrite Mem;[exact Slot|rewrite Yq by(pose proof(w2n_lt hp);lia);lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]|]].
split;[exact Low|split;[exact Gap|split;[lia|]]];apply(bounded_empty_read_frame s t hp next bs tab Empty Grow Dom).
intros off Small;unfold Yl;rewrite Mem;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
Qed.
Theorem YcU8 input ctxt s0 k st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yev st ->exists hp,Yn st hp/\w2n hp<=w2n Yy/\YcO st hp.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YkM _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yev<>Call(Some(None,None))(strlit "state_init")YFS)by(vm_compute;discriminate);congruence. }
destruct(YbP _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YN _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkD _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
destruct(YcSq _ _ _(path_mapped _ _ _ _ M E) (YbLb input ctxt s0 k D _ E)Run)as(owner&hp&G&OwnerLow&H&_&Limit&Rows).
destruct(YcTv start _ _ _ M(Yaa _ _ _ D)E Run)as(bs&Bs&Sb);rewrite G in Bs;injection Bs as<-.
pose proof(YbLb input ctxt s0 k D _ E)as Ar;pose proof(path_mapped _ _ _ _ M E)as Mi.
destruct(YcTy _ _ _ Mi Ar Run)as(bs&lo&buf&B2&Key&Old&block&frontier&Below& (Slot&Room&Table) &Bound&_).
rewrite G in B2;injection B2 as<-.
destruct(YcU7 _ _ _ Mi Ar Run)as(bs&B2&Address);rewrite G in B2;injection B2 as<-.
rewrite Key in Address;injection Address as Eq.
destruct(YcQp start _ _ _ M(Yaa _ _ _ D)E Run)as(w&K&stop&Ptr&Floor&Fits);change(FLOOKUP(globals last)sk_key=Some(ValWord w))in K;rewrite Key in K;injection K as<-.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
exists hp;split;[exact H|split;[lia|]];exists owner,block;split;[exact G|split;[exact Slot|split;[exact Sb|split;[lia|split;[lia|]]]]].
split;[apply(YQC _ _ _ hp _ _ _ _ Table ltac:(lia)eq_refl);reflexivity|].
rewrite<-Eq;split;[lia|apply(YQC _ _ _ buf _ _ _ _ Table Bound eq_refl);reflexivity].
Qed.
Import QbW.
End QcN.
Module QNn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qcq QaT Qde Qab QaL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhU QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QhU Qan.
Definition YG1 {F}(s:state 64 F)(hp bs tab:word 64):=FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\Yan s bs 72 tab/\ w2n YG<=w2n bs/\w2n bs+80<=w2n tab/\w2n tab+88<=w2n hp/\ (YBI s hp tab 20 24 YBT \/YJV s hp tab 20 24).
End QNn.
Module QaNu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ Qcq QaT Qde Qab QaL Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA Qv1.
Import lemmas.
Import panLang.
Import Qrz Qan QNn.
Theorem YcU9 {F}(s t:state 64 F)hp bs tab ret:mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Yan s bs 72 tab ->w2n YG<=w2n bs ->w2n bs+80<=w2n tab ->w2n tab+88<=w2n hp ->YBI s hp tab 20 24 YBT ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\YG1 t hp bs tab.
Proof.
intros M B Slot Low Gap Fit Initial Run.
destruct(YcQY s t bs tab hp 20 24 ret M B Slot Initial Run)as(G&Live&_).
split;[exact G|split;[rewrite G;exact B|split]].
- destruct(Yp7 s t bs tab ret(proj1 M)B Slot Run)as(en&fin&v&key&Entry&Exit&_&T&K&V&Body).
change(YBI(Yj s)hp tab 20 24 YBT)in Initial;rewrite<-Entry in Initial.
destruct Initial as(ks&ns&ord&half&Lay&Head&Zero&Min&Ak&An&Ao&End&_).
destruct Slot as(D&Cell);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
unfold Yl in*;rewrite<-Cell.
change(memory(Yj t)(bs+n2w 72)%w=memory(Yj s)(bs+n2w 72)%w);rewrite Exit,<-Entry.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
refine(YbdC en fin tab(n2w 1)20 24 ks ns ord(n2w 0)(2*half)_ v Me T V Zero Head ltac:(change(1<=2*half);lia)ltac:(change(0<2*half);lia)Lay Body _ _).
left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- exact(conj Low(conj Gap(conj Fit(or_intror Live)))).
Qed.
End QaNu.
Module QaNv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qad Qab QaL QU Qau Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qho QhU QiP Qeg QhA.
Import lemmas.
Import panLang.
Import Qrz Qag Qy4.
Import Parameters.
Import alignment.
Import QaX QEv.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qau Qe7 Qrz QhU QpN.
Theorem YcUA {F}(s t:state 64 F)bs tab hp key ret:mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Yan s bs 72 tab ->88<=w2n bs ->w2n bs+80<=w2n tab ->sourceBase<=w2n tab ->w2n tab+88<=w2n hp ->YJV s hp tab 20 24 ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")key -> (forall ks ns ord cap pos next,Yxu s tab ks ns ord 20 24 cap pos next ->YpU tab hp ks ns ord cap 24 key 20) ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->exists stop,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\Yan t bs 72 tab/\YJV t stop tab 20 24.
Proof.
intros M Bs Slot Lo Gap Base Fit Live Hp Ah Hi Key Q Run.
destruct(Yp7 s t bs tab ret(proj1 M)Bs Slot Run)as(en&fin&v&actual&Entry&Exit&Addr&T&K&V&Body).
unfold Ya in Addr,Key;rewrite Key in Addr;injection Addr as<-.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(He:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Hp).
change(YJV(Yj s)hp tab 20 24)in Live;rewrite<-Entry in Live.
assert(Qe:forall ks ns ord cap pos next,Yxu en tab ks ns ord 20 24 cap pos next ->YpU tab hp ks ns ord cap 24 key 20).
{ intros ks ns ord cap pos next R;apply(Q ks ns ord cap pos next);change(Yxu(Yj s)tab ks ns ord 20 24 cap pos next);rewrite<-Entry;exact R. }
destruct(YbmW en fin tab hp key(Word(n2w 1))v 20 24 3 Live He Ah Hi Base ltac:(unfold YlI;lia)eq_refl Qe Me T K V Body)as(stop&Stop&As_&Limits&Lf).
exists stop;split;[change(Yn(Yj t)stop);rewrite Exit;exact Stop|split;[exact As_|split;[exact Limits|]]].
split.
- rewrite(Yao(strlit "bs")setter_member(proj1(YcRv _(or_intror eq_refl))) (Yh guestFn_record_pre_state_read,s) (proj1 M) (proj2(YcRv _(or_intror eq_refl)))_ _ Run);exact Bs.
- split;[|change(YJV(Yj t)stop tab 20 24);rewrite Exit;exact Lf].
destruct Slot as(D&Cell);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
unfold Yl in*;rewrite<-Cell;change(memory(Yj t)(bs+n2w 72)%w=memory(Yj s)(bs+n2w 72)%w);rewrite Exit,<-Entry.
destruct Live as(ks&ns&ord&half&pos&next&Ready&Range&Count&Min&_&_&_&End);pose proof Ready as((Lay&_) &_);pose proof Lay as((Nlow&Nend&_) &Klow&Kend&_).
refine(YbmY en fin tab ks ns ord pos 20 24(2*half)next hp key(n2w 1)v bs 80 Me He ltac:(lia)Hi ltac:(lia)T K V _ Lo ltac:(lia)ltac:(lia)_ Body _ _).
+right;split;[unfold YlI;lia|split;[exact Ready|repeat split;intros;lia]].
+unfold YoY,YU;repeat split;lia.
+unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QaNv.
Module QaNw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qad Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qho QiP QhA.
Import lemmas.
Import panLang.
Import QcH.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QpN Qan QaNu QaNv QNn QcH QhM.
Definition YcUB {F}(s:state 64 F)hp tab key:=forall ks ns ord cap pos next,Yxu s tab ks ns ord 20 24 cap pos next ->YpU tab hp ks ns ord cap 24 key 20.
Lemma YcUC {F}(s:state 64 F)hp tab key:w2n key+27<=w2n tab ->w2n tab<=w2n hp ->YcUB s hp tab key.
Proof.
intros Older Fit ks ns ord cap pos next Ready;pose proof Ready as((Layout&_) &_);pose proof Layout as(_&Gap&_).
split;[apply Yblr;lia|split;[lia|apply(Yblt s tab ks ns ord pos 20 24 cap key Layout);[apply Yblr;lia|lia]]].
Qed.
Theorem YcUD {F}(s t:state 64 F)hp bs tab key ret:mapped s ->YG1 s hp bs tab ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")key ->YcUB s hp tab key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->exists stop,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\YG1 t stop bs tab.
Proof.
intros M(B&S&Low&Gap&Fit& [Empty|Live])Hp A Hi K Q Run.
- destruct(YcU9 s t hp bs tab ret M B S Low Gap Fit Empty Run)as(G&L).
exists hp;split;[unfold Yn;rewrite G;exact Hp|split;[exact A|split;[lia|exact L]]].
- assert(88<=w2n YG/\ sourceBase<=w2n YG)by(vm_compute;split;discriminate).
destruct(YcUA s t bs tab hp key ret M B S ltac:(lia)Gap ltac:(lia)Fit Live Hp A Hi K Q Run)as(stop&P&Al&Lim&Bt&St&Lt).
exists stop;split;[exact P|split;[exact Al|split;[exact Lim|unfold YG1;split;[exact Bt|split;[exact St|split;[exact Low|split;[exact Gap|split;[lia|right;exact Lt]]]]]]]].
Qed.
End QaNw.
Module Qnb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qde Qab QaL Qau QgU Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhU QiP Qeg QhA.
Import lemmas.
Import panLang.
Import QgU.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qau QhU Qkk QNn QcN Qbe Qeu Qan.
Definition YzY {F}(s:state 64 F)(hp bs tab:word 64)(owns:word 64->N->Prop):=FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\Yan s bs 72 tab/\ w2n YG<=w2n bs/\w2n bs+80<=w2n tab/\w2n tab+88<=w2n hp/\ (forall base bytes,owns base bytes ->YU base bytes bs 80) /\ (YBI s hp tab 20 24 owns \/YJk s hp tab 20 24(Yxb owns tab 24)).
Lemma YcUE {F}(s t:state 64 F)base bytes seg len a:Yeh s t(w2n base)bytes ->YU base bytes seg len ->YD seg len a ->memory t a=memory s a.
Proof. intros Keep[A|B] [Low High];apply Keep;lia. Qed.
Theorem YcUF {F}(s t:state 64 F)hp bs tab owns base bytes:YzY s hp bs tab owns ->owns base bytes ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->be t=be s ->Yeh s t(w2n base)bytes ->YzY t hp bs tab owns.
Proof.
intros(B& (D&Slot) &Floor&Gap&Fit&Outside&Shape)Member G Dom End Keep.
assert(Cell:forall ptr off len,YU base bytes ptr len ->off+8<=len ->w2n ptr+len<=w2n hp ->Yl t ptr off=Yl s ptr off).
{ intros ptr off len Away Bound Room;unfold Yl;apply(YcUE _ _ _ _ _ _ _ Keep Away).
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[rewrite G;exact B|split;[split;[rewrite Dom;exact D|rewrite(Cell bs 72 80(Outside _ _ Member)ltac:(lia)ltac:(lia));exact Slot]|]].
split;[exact Floor|split;[exact Gap|split;[exact Fit|split;[exact Outside|]]]].
destruct Shape as[Empty|(ks&ns&ord&half&pos&next&Sep&Ready&Count&Twice&Min&Ak&An&Ao&Hi)].
- left;pose proof Empty as(ks&ns&ord&half&_&_&_&_&_&_&_&_&Sep).
apply(YQC s t hp hp tab _ _ _ Empty(N.le_refl _)Dom).
intros off Small;apply(Cell tab off 88(proj1(Sep _ _ Member)));lia.
- right;exists ks,ns,ord,half,pos,next;split;[exact Sep|split;[|auto 8]].
apply(Ybmg s t tab ks ns ord 20 24 3(2*half)pos next Ready(proj2 Count)Ak eq_refl ltac:(unfold YlI;lia)Dom End).
destruct(Sep _ _ Member)as(A&Bk&C&O);intros seg len a Segment In.
apply(YcUE _ _ _ _ seg len _ Keep);[destruct Segment as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];assumption|exact In].
Qed.
Theorem YcUG {F}(s t:state 64 F)hp bs tab owns buf ret:YzY s hp bs tab owns ->owns buf 64 ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+64<=dimword 64 ->evaluate(Yh guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->YzY t hp bs tab owns.
Proof.
intros Layout Member M G Room Run;destruct(YjU s t buf ret(proj1 M)G ltac:(lia)Run)as(Gl&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&End&_).
apply(YcUF s t hp bs tab owns buf 64 Layout Member);[rewrite Gl;reflexivity|exact D|exact End|].
intros a[A|B];apply Keep;lia.
Qed.
Lemma YcUH {F}(s:state 64 F)limit hp(owns:word 64->N->Prop):YcO s limit ->w2n limit<=w2n hp -> (forall b n,owns b n ->w2n limit<=w2n b) ->exists bs tab,YzY s hp bs tab owns.
Proof.
intros(bs&tab&Bs&Slot&Low&Gap&Fit& (ks&ns&ord&half&Lay&Head&Empty&Min&Ak&An&Ao&End&_) &_)Grow Above.
exists bs,tab;split;[exact Bs|split;[exact Slot|split;[exact Low|split;[exact Gap|split;[lia|split]]]]].
- intros b n Member;right;specialize(Above _ _ Member);lia.
- left;exists ks,ns,ord,half;split;[exact Lay|split;[exact Head|split;[exact Empty|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|]]]]]]]].
intros b n Member;specialize(Above _ _ Member);pose proof Lay as((_&Nend&_) &_&Kend&_).
unfold YoY;repeat split;right;lia.
Qed.
End Qnb.
Module QaNx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qde Qae Qad Qab QU QgU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qho QhU QiP Qeg QhA.
Import lemmas.
Import panLang.
Import Qrz QgU.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 Qrz QhU Qan QaNv QNn QaNw Qnb.
Lemma YcUI {F}(s:state 64 F)hp bs tab owns:YzY s hp bs tab owns ->YG1 s hp bs tab.
Proof.
intros(B&S&Lo&Gap&Fit&_&Shape);split;[exact B|split;[exact S|split;[exact Lo|split;[exact Gap|split;[exact Fit|]]]]].
destruct Shape as[(ks&ns&ord&h&Lay&Head&Zero&Min&Ak&An&Ao&End&_)|(ks&ns&ord&h&pos&next&_&Live)].
- left;exists ks,ns,ord,h;split;[exact Lay|split;[exact Head|split;[exact Zero|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]]]]].
intros b n H;contradiction.
- right;exists ks,ns,ord,h,pos,next;exact Live.
Qed.
Theorem YcUJ {F}(s t:state 64 F)hp bs tab key ret owns:mapped s ->YzY s hp bs tab owns ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->Ya s(strlit "addr")key ->YcUB s hp tab key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->exists stop,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\YzY t stop bs tab owns.
Proof.
intros M L Hp Ah Hi Bounds Key Query Run.
destruct(YcUD s t hp bs tab key ret M(YcUI _ _ _ _ _ L)Hp Ah Hi Key Query Run)as(stop&Ptr&Al&Span&Bt&St&Low&Gap&Fit&_).
destruct L as(B&Slot&_&_&_&Outside&Table).
exists stop;split;[exact Ptr|split;[exact Al|split;[exact Span|split;[exact Bt|split;[exact St|split;[exact Low|split;[exact Gap|split;[exact Fit|split;[exact Outside|right]]]]]]]]].
destruct(Yp7 s t bs tab ret(proj1 M)B Slot Run)as(en&fin&v&actual&Entry&Exit&Addr&T&K&V&Body).
unfold Ya in Addr,Key;rewrite Key in Addr;injection Addr as<-.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(He:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Hp).
assert(Hf:Yn fin stop)by(change(Yn(Yj t)stop)in Ptr;rewrite Exit in Ptr;exact Ptr).
change(YJk(Yj t)stop tab 20 24(Yxb owns tab 24));rewrite Exit.
destruct Table as[Empty|Live].
- change(YBI(Yj s)hp tab 20 24 owns)in Empty;rewrite<-Entry in Empty.
destruct(Ybmh en fin tab hp 20 24 owns key(n2w 1)v Empty Bounds He Hi Me T K V Body)as(P&R&_).
unfold Yn in P,Hf;rewrite Hf in P;injection P as<-;exact R.
- change(YJk(Yj s)hp tab 20 24(Yxb owns tab 24))in Live;rewrite<-Entry in Live.
assert(Base:sourceBase<=w2n tab)by(assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia).
destruct(YbmV en fin tab hp key(Word(n2w 1))v 20 24 3 _ Live ltac:(intros ks ns ord cap ns' ord' Sep Nodes Order b len H;destruct(Sep b len H)as(Header&_);destruct(Bounds b len H)as(_&_&End);split;[exact Header|split;[left;lia|split;left;lia]])He Ah Hi Base ltac:(unfold YlI;lia)eq_refl ltac:(intros ks ns ord cap pos next Ready _;apply(Query ks ns ord cap pos next);change(Yxu(Yj s)tab ks ns ord 20 24 cap pos next);rewrite<-Entry;exact Ready)Me T K V Body)as(q&P&_&_&R).
unfold Yn in P,Hf;rewrite Hf in P;injection P as<-;exact R.
Qed.
End QaNx.
Module QaNy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeO QaT Qae Qad Qab QaL QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhU QiP Qeg QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QhU QaNw QeO.
Definition YcUK(lo hi:word 64) (keys nodes order:word 64)(cap:N):=w2n order+(cap+1)*8<=w2n lo \/w2n hi<=w2n keys.
Theorem YcUL {F}(s t:state 64 F)owner tab frontier hp key ct ce:mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yan s owner 8 tab ->sourceBase<=w2n tab ->w2n tab+88<=w2n frontier ->w2n frontier<=w2n ct ->w2n ct+88<=w2n ce ->w2n ce<=w2n hp ->YJV s frontier tab 20 24 ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")key ->w2n key+27<=w2n tab ->evaluate(Yep 8 "addr",s)=(None,t) ->exists stop,Yn t stop/\YJk t stop tab 20 24(YcUK ct ce).
Proof.
intros M Ts Slot Base Fit Older Ct Limit Live Hp Ah Hi K Old Run.
destruct(Ymj s t _ _ owner tab key(proj1 M)Ts Slot K Run)as(en&fin&v&T&Key&Value&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(He:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Hp).
change(YJV(Yj s)frontier tab 20 24)in Live;rewrite<-Entry in Live.
assert(Owned:YJk en hp tab 20 24(YcUK ct ce)).
{ destruct Live as(ks&ns&ord&half&pos&next&R&N&Twice&Min&Ak&An&Ao&End).
exists ks,ns,ord,half,pos,next;split;[left;lia|split;[exact R|split;[exact N|split;[exact Twice|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|lia]]]]]]]]. }
destruct(YbmV en fin tab hp key(Word(n2w 1))v 20 24 3(YcUK ct ce)Owned ltac:(intros;right;lia)He Ah Hi Base ltac:(unfold YlI;lia)eq_refl ltac:(intros ks ns ord cap pos next Ready _;apply(YcUC en hp tab key Old ltac:(lia)ks ns ord cap pos next Ready))Me T Key Value Body)as(stop&H&Al&Bounds&Out).
exists stop;split;[change(Yn(Yj t)stop)|change(YJk(Yj t)stop tab 20 24(YcUK ct ce))];rewrite Exit;assumption.
Qed.
End QaNy.
Module QaNz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhU QiP Qeg QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM QhU Qkk Qnl QNn QaNy.
Lemma YcUM {F}(s t:state 64 F)tab hp P:YJk s hp tab 20 24 P ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n tab<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YJk t hp tab 20 24 P.
Proof.
intros(ks&ns&ord&half&pos&next&Sep&Ready&Range&Count&Min&Ak&An&Ao&End)Dom Byte Keep.
exists ks,ns,ord,half,pos,next;split;[exact Sep|split;[|auto 8]].
apply(Ybmg s t tab ks ns ord 20 24 3(2*half)pos next Ready(proj2 Range)Ak eq_refl ltac:(unfold YlI;lia)Dom Byte).
intros seg bytes a Member(Start&Last);pose proof Ready as((Lay&_) &_).
pose proof(table_segments_fit s tab ks ns ord pos 20 24(2*half)hp Lay End seg bytes Member)as Z.
pose proof Lay as((NF&NE&_) &KF&KE&_);apply Keep;destruct Member as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
End QaNz.
Module QaO0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qab Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QaNv QNn QaNw Qnb QaNx QaNz.
Definition YcUN(low high b:word 64)(bytes:N):=88<=w2n b/\24<=bytes/\w2n low<=w2n b/\w2n b+bytes<=w2n high.
Lemma YcUO {F}(s t:state 64 F)hp bs tab owns:YzY s hp bs tab owns ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YzY t hp bs tab owns.
Proof.
intros(B& (D&Slot) &Floor&Gap&Fit&Sep&Shape)G Dom Byte Keep.
split;[rewrite G;exact B|split;[split;[rewrite Dom;exact D|unfold Yl;rewrite Keep;[exact Slot| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia]|]].
split;[exact Floor|split;[exact Gap|split;[exact Fit|split;[exact Sep|]]]].
destruct Shape as[Empty|Live].
- left;apply(YQC s t hp hp tab _ _ _ Empty(N.le_refl _)Dom).
intros i I;unfold Yl;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;apply(YcUM s t tab hp _ Live Dom Byte);intros;apply Keep;lia.
Qed.
End QaO0.
Module Qa9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qab QaL Qau Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qho QiP Qeg QeE Qdr QhA QdQ.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qau Qe7 QaNv QNn QaNw Qnb QaNx QaNz QaO0 Qkk.
Import alignment.
Import QeE Qdr QaT QdQ QaL.
Record table_arrays:={array_keys:word 64;array_nodes:word 64;array_order:word 64;array_half:N}.
Definition Yde a:=2*array_half a.
Definition YIi tab stride a:=Yr5 tab(array_keys a)(array_nodes a)(array_order a)(Yde a)stride.
Definition Y2z {F}(s:state 64 F)(hp tab:word 64)size stride a:=let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in let cap:=Yde a in 1<=array_half a/\aligned 3 ks/\aligned 3 ns/\aligned 3 ord/\w2n ord+(cap+1)*8<=w2n hp/\ ((YdN s tab ks ns ord(n2w 0)size stride cap/\Ydd s tab(n2w 0)(n2w 1)cap stride/\YeB s tab) \/exists pos next,Yxu s tab ks ns ord size stride cap pos next/\0<w2n next<=cap/\w2n next=2*w2n pos).
Lemma Yh1 {F}(s:state 64 F)hp tab size stride a:Y2z s hp tab size stride a ->sourceBase<=w2n tab ->8<=stride ->forall b n,YIi tab stride a b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp.
Proof.
intros(Min&Ak&An&Ao&End&Shape)Low Str.
assert(L:exists pos,YdN s tab(array_keys a)(array_nodes a)(array_order a)pos size stride(Yde a)).
{ destruct Shape as[(L&_)|(p&q& ((L&_) &_) &_)];eauto. }
destruct L as(pos& (F0&N0&O0) &K0&K1&_).
change(2701131776<=w2n tab)in Low;intros b n[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold Yde in*;repeat split;nia.
Qed.
Lemma Ygu {F}(s t:state 64 F)hp stop tab size stride lanes a:Y2z s hp tab size stride a ->w2n hp<=w2n stop ->YlI size ->stride=8*lanes ->memaddrs t=memaddrs s ->be t=be s -> (forall b n cell,YIi tab stride a b n ->YD b n cell ->memory t cell=memory s cell) ->Y2z t stop tab size stride a.
Proof.
intros(Min&Ak&An&Ao&End&Shape)Grow Width Lanes Dom Byte Same.
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|]]]]].
destruct Shape as[(Layout&Head&Empty)|(p&q&Ready&Range&Twice)].
- left;pose proof Layout as((Floor&NR&OR) &KF&KN&Pc&Small&Len&Str&Ks&Ns&Count&Ord).
assert(Cell:forall i,i<=80 ->Yl t tab i=Yl s tab i).
{ intros i B;unfold Yl;apply(Same tab 88 _(or_introl(conj eq_refl eq_refl)));unfold YD;rewrite Yq by(pose proof(w2n_lt(array_nodes a));lia);lia. }
assert(Slot:forall i v,i<=80 ->Yan s tab i v ->Yan t tab i v).
{ intros i v B[D V];split;[now rewrite Dom|now rewrite Cell]. }
split.
+pose proof(proj1 Layout)as R;unfold YdN;repeat first[assumption|solve[eapply Slot;[lia|assumption]]|split;[apply Slot;[lia|assumption]|]|split;[assumption|]].
+split;[intros i v Cases;apply Slot;[destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|exact(Head i v Cases)]|unfold YeB;rewrite Cell by lia;exact Empty].
- right;exists p,q;split;[exact(Ybmg s t tab _ _ _ size stride lanes _ p q Ready(proj2 Range)Ak Lanes Width Dom Byte Same)|auto].
Qed.
End Qa9.
Module QwX.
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
Import QN QT QU QaQ QiF Qef Qbg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qkl Qkb Qab.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC Qek QaL Qp4 Qfg Qkk QZ4 QZI Q43.
Import Qnl Qde QUG QaB7 QDj.
Definition YrD(slots:list(word 64)):=hd(n2w 0)slots.
Fixpoint pool_links {F}(s:state 64 F)nodes(slots:list(word 64)):Prop:=match slots with[]=>True|i::rest=>YfZ s nodes i 0(YrD rest) /\pool_links s nodes rest end.
Definition Yw2 {F}(s:state 64 F)tab nodes(frontier:word 64) (live:word 64->Prop)slots:=Yan s tab 72(YrD slots) /\NoDup slots/\ Forall(fun i:word 64=>0<w2n i<w2n frontier/\~live i)slots/\pool_links s nodes slots.
Definition YuK(count frontier:word 64)(slots:list(word 64)):=w2n frontier=(if w2n count=?0 then 1 else 2*w2n count)+N.of_nat(length slots).
Lemma YcUP {F}(s t:state 64 F)nodes slots:pool_links s nodes slots ->(forall i,List.In i slots ->memory t(Yb6 nodes i(n2w 0))=memory s(Yb6 nodes i(n2w 0))) ->pool_links t nodes slots.
Proof.
induction slots as[|i rest IH];intros L Frame;[exact I|].
destruct L as(Head&Tail);split;[unfold YfZ in*;rewrite Frame by(now left);exact Head|].
apply IH;[exact Tail|intros j J;apply Frame;now right].
Qed.
Theorem YcUQ {F}(s t:state 64 F)tab nodes frontier live i rest cap ret:Yw2 s tab nodes frontier live(i::rest) ->Yw4 tab nodes cap ->w2n frontier<=cap+1 ->Yan s tab 40 nodes ->memaddrs s(Yb6 nodes i(n2w 0)) ->code s=Yi ->Ya s(strlit "t")tab ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->ret=ValWord i/\globals t=globals s/\ ~List.In i rest/\ ~live i/\ Yw2 t tab nodes frontier live rest/\forall a,a<>(tab+n2w 72)%w ->memory t a=memory s a.
Proof.
intros([D H] &Dist&All&Link&Tail)Sep N Ns Access Code T Run.
inversion Dist as[|? ? Fresh Unique];subst.
inversion All as[|? ? [Inside Dead]Other];subst.
assert(NZ:i<>n2w 0)by(intro E;subst i;change(0<0<w2n frontier)in Inside;lia).
destruct(YbWa s t tab i ret T D H NZ Run)as(-> &Frame).
destruct(YbZA s t tab nodes i(YrD rest)_ Code Ns(conj Link Access)T D H NZ Run)as(G&Top).
split;[reflexivity|split;[exact G|split;[exact Fresh|split;[exact Dead|split;[|exact Frame]]]]].
split;[split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|exact Top]|].
split;[exact Unique|split;[exact Other|]];apply(YcUP s t nodes rest Tail).
intros j J;rewrite Forall_forall in Other;specialize(Other j J);apply Frame;intro E.
apply(YBb tab nodes cap j(n2w 0)72 Sep ltac:(lia)ltac:(reflexivity)ltac:(reflexivity));symmetry;exact E.
Qed.
End QwX.
Module QXx.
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
Import QN QT QaQ QiF Qef Qbg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qkl Qkb Qab.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC Qek Qp4 Qfg QZ Qkk QZ4 QZI Q43.
Import Qnl Qde QwX.
Lemma YcUR(m:word 64->word_lab 64)addr:m addr=Word(theWord(m addr)).
Proof. destruct(m addr);reflexivity. Qed.
Fixpoint check_pool_nodes(m:word 64->word_lab 64)(nodes frontier:word 64)(live:word 64->bool)(slots:list(word 64)):bool:=match slots with[]=>true|i::rest=> (0<?w2n i) && (w2n i<?w2n frontier) &&negb(live i) &&negb(existsb(fun j=>bool_decide(i=j))rest) &&bool_decide(theWord(m(Yb6 nodes i(n2w 0)))=YrD rest) &&check_pool_nodes m nodes frontier live rest end.
Lemma YcUS(i:word 64)rest:negb(existsb(fun j=>bool_decide(i=j))rest)=true<->~List.In i rest.
Proof.
rewrite Bool.negb_true_iff;split.
- intros No In;assert(Yes:existsb(fun j=>bool_decide(i=j))rest=true)by(apply existsb_exists;exists i;split;[exact In|apply bool_decide_spec;reflexivity]);congruence.
- intros Not;destruct(existsb _ rest)eqn:E;[|reflexivity];apply existsb_exists in E as(j&J&Eq).
apply bool_decide_spec in Eq;subst j;contradiction.
Qed.
Theorem YcUT {F}(s:state 64 F)nodes frontier live slots:check_pool_nodes(memory s)nodes frontier live slots=true<->NoDup slots/\Forall(fun i:word 64=>0<w2n i<w2n frontier/\~(live i=true))slots/\pool_links s nodes slots.
Proof.
induction slots as[|i rest IH];cbn[check_pool_nodes pool_links].
- split;[intros;split;[constructor|split;constructor]|reflexivity].
- rewrite !Bool.andb_true_iff,YcUS,!N.ltb_lt,Bool.negb_true_iff,IH.
split.
+intros(Ch&Uni&Safe&Links);destruct Ch as[[[[L U]Dead]Fresh]Link].
apply bool_decide_spec in Link;split;[now constructor|split;[constructor;[split;[lia|congruence]|exact Safe]|]].
split;[unfold YfZ;rewrite<-(Link);apply YcUR|exact Links].
+intros(Uni&Safe&Lk&More);inversion Uni as[|? ? Fresh Unique];subst;inversion Safe as[|? ? [[L U]Dead]Valid];subst.
assert(B:live i=false)by(destruct(live i);auto;contradiction).
assert(Link:bool_decide(theWord(memory s(Yb6 nodes i(n2w 0)))=YrD rest)=true)by(apply bool_decide_spec;unfold YfZ in Lk;rewrite Lk;reflexivity).
tauto.
Qed.
Definition YcUU(m:word 64->word_lab 64)(tab nodes count frontier:word 64)live slots:=bool_decide(theWord(m(tab+n2w 72)%w)=YrD slots) && (w2n frontier=? (if w2n count=?0 then 1 else 2*w2n count)+N.of_nat(length slots)) &&check_pool_nodes m nodes frontier live slots.
Theorem YcUV {F}(s:state 64 F)tab nodes count frontier live slots:memaddrs s(tab+n2w 72)%w -> (YcUU(memory s)tab nodes count frontier live slots=true<->Yw2 s tab nodes frontier(fun i=>live i=true)slots/\YuK count frontier slots).
Proof.
intro D;unfold YcUU;rewrite !Bool.andb_true_iff,N.eqb_eq,YcUT.
split.
- intros(Pair&Unique&Ok&Links);destruct Pair as[Head Bal];apply bool_decide_spec in Head.
split;[split;[split;[exact D|unfold Yl;rewrite<-Head;apply YcUR]|auto]|exact Bal].
- intros(([Domain H] &Unique&Ok&Links) &Bal);split;[split;[apply bool_decide_spec;unfold Yl in H;rewrite H;reflexivity|exact Bal]|auto].
Qed.
End QXx.
Module QgR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qab QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QeE Qdr QhA QdQ.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QaNv QNn QaNw Qnb QaNx QaNz QaO0.
Import alignment.
Import QaT Qa9 QQl QwX QeE Qdr QnD QdQ.
Definition Y0I {F}(s:state 64 F)(hp tab:word 64)size stride a:=let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in let cap:=Yde a in 1<=array_half a/\aligned 3 ks/\aligned 3 ns/\aligned 3 ord/\w2n ord+(cap+1)*8<=w2n hp/\ exists pos next live slots,YdN s tab ks ns ord pos size stride cap/\Ydd s tab(YrD slots)next cap stride/\ Yw2 s tab ns next live slots/\YuK pos next slots/\0<w2n next<=cap/\ (forall i,live i ->0<w2n i<w2n next) /\ ((pos=n2w 0/\YeB s tab/\forall i,~live i) \/(0<w2n pos/\exists root tag,Ywt s tab ns ord root size pos cap live tag(fun i=>QnD.slot_address ks i stride))).
Lemma YcUW {F}(s:state 64 F)tab ns next cap stride live:Ydd s tab(n2w 0)next cap stride ->Yw2 s tab ns next live[].
Proof.
intros H;split;[exact(H 72 _(or_introl eq_refl))|split;[constructor|split;constructor]].
Qed.
Theorem YL9 {F}(s:state 64 F)hp tab size stride a:Y2z s hp tab size stride a ->Y0I s hp tab size stride a.
Proof.
intros(Min&Ak&An&Ao&End&Shape);split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]].
destruct Shape as[(Layout&Head&Empty)|(pos&next& ((Layout&Head) &root&live&tag&Idx&Bound) &Range&Twice)].
- exists(n2w 0),(n2w 1),(fun _:word 64=>False),([]:list(word 64));split;[exact Layout|split;[exact Head|split;[eapply YcUW;exact Head|split;[reflexivity|]]]].
split;[change(0<1<=2*array_half a);lia|split;[intros i Bad;contradiction|left;auto]].
- exists pos,next,live,([]:list(word 64));split;[exact Layout|split;[exact Head|split;[eapply YcUW;exact Head|]]].
assert(P:0<w2n pos)by lia;assert(Nz:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);split;[unfold YuK;rewrite Nz;change(w2n next=2*w2n pos+0);lia|].
split;[exact Range|split;[exact Bound|right;split;[exact P|exists root,tag;exact Idx]]].
Qed.
Lemma YcUX {F}(s:state 64 F)hp tab size stride a:Y2z s hp tab size stride a ->Yl s tab 72=panSem.Word(n2w 0).
Proof.
intros(_&_&_&_&_& [(L&Head&_)|(p&q& ((_&Head) &_) &_)]);exact(proj2(Head 72 _(or_introl eq_refl))).
Qed.
Lemma YcUY {F}(s:state 64 F)hp tab ns size stride a next live leaf slots:leaf<>n2w 0 ->Yw2 s tab ns next live(leaf::slots) ->~Y2z s hp tab size stride a.
Proof.
intros Nz((D&H) &_)Fresh;pose proof(YcUX s hp tab size stride a Fresh)as Old;rewrite Old in H;injection H as Eq;apply Nz;exact(eq_sym Eq).
Qed.
End QgR.
Module QX1.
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
Import QN QT QU QaQ QiF Qef Qbg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qkl Qkb Qab.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC Qek QaL Qp4 Qfg Qkk QZ4 QZI Q43.
Import Qnl Qde QDj Qiy QwX QXl.
Theorem YcUZ {F}(s t:state 64 F)tab nodes root bytes cap next slots:Yw2 s tab nodes next(fun i=>i=root)slots ->YuK(n2w 1)next slots ->0<w2n root<w2n next ->w2n next<=cap+1 ->Yw4 tab nodes cap ->code s=Yi ->Ya s(strlit "t")tab ->Yan s tab 0 bytes ->Yan s tab 40 nodes ->Yan s tab 56 root ->Yan s tab 24(n2w 1) ->YpQ s nodes(bytes*n2w 8)%w(fun i=>i=root)(fun _=>(bytes*n2w 8)%w) ->YfZ s nodes root 16(n2w 0) ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->Yan t tab 24(n2w 0) /\Yan t tab 56(n2w 0) /\ Yw2 t tab nodes next(fun _=>False)(root::slots) /\YuK(n2w 0)next(root::slots).
Proof.
intros(Free&Unique&All&Links)Bal Iroot Max Sep C T Len Nodes Root Count Tree Back Run.
destruct(YbXg s t tab nodes root bytes(YrD slots)cap C T Sep ltac:(lia)Len Nodes Root Count Free Tree Back Run)as(Zero&Empty&Head&Link&Frame).
split;[exact Zero|split;[exact Empty|split]].
- split;[exact Head|].
rewrite Forall_forall in All;split.
+constructor;[intro H;exact(proj2(All root H)eq_refl)|exact Unique].
+split.
*constructor;[split;[exact Iroot|auto]|rewrite Forall_forall;intros j J;split;[exact(proj1(All j J))|auto]].
*split;[exact Link|apply(YcUP s t nodes slots Links)].
intros j J;destruct(All j J)as(R&Diff);apply Frame.
1:exact(fun E=>YBb tab nodes cap j(n2w 0)24 Sep ltac:(lia)ltac:(reflexivity)ltac:(reflexivity) (eq_sym E)).
1:exact(fun E=>YBb tab nodes cap j(n2w 0)56 Sep ltac:(lia)ltac:(reflexivity)ltac:(reflexivity) (eq_sym E)).
1:exact(fun E=>YBb tab nodes cap j(n2w 0)72 Sep ltac:(lia)ltac:(reflexivity)ltac:(reflexivity) (eq_sym E)).
intro E;apply Diff;apply word_eq_w2n;apply(f_equal w2n)in E.
destruct Sep as(_&Safe&_);rewrite(YsI nodes j(n2w 0)cap Safe ltac:(lia)ltac:(reflexivity)),(YsI nodes root(n2w 0)cap Safe ltac:(lia)ltac:(reflexivity))in E;lia.
- unfold YuK in*;change(w2n next=2+N.of_nat(length slots))in Bal.
change(w2n next=1+N.of_nat(S(length slots)));lia.
Qed.
End QX1.
Module Qj8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qde Qae Qad Qab QU Qau QgU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhU QiP Qeg QhA.
Import lemmas.
Import panLang.
Import QgU QcH.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qau Qe7 QhU QaNv QNn QcH QaNw Qnb QaNx QaNz QaO0.
Import alignment.
Import Qde QaT QgU Qa9.
Definition YcUa(owns:word 64->N->Prop)tab stride a:=Yxb owns tab stride(array_keys a)(array_nodes a)(array_order a)(Yde a).
Lemma YcUb {F}(s:state 64 F)hp tab size stride owns:YJk s hp tab size stride(Yxb owns tab stride) ->exists a,Y2z s hp tab size stride a/\YcUa owns tab stride a.
Proof.
intros(ks&ns&ord&half&pos&next&Sep&Ready&Range&Twice&Min&Ak&An&Ao&End).
exists(Build_table_arrays ks ns ord half);split;[|exact Sep];split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|right;exists pos,next;auto]]]]].
Qed.
Theorem YcUc {F}(s t:state 64 F)hp tab size stride lanes a owns key value ret:Y2z s hp tab size stride a ->YcUa owns tab stride a -> (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) -> (forall cell,YcI key size cell ->exists b n,owns b n/\YD b n cell) ->w2n key+size<=dimword 64 ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->sourceBase<=w2n tab ->YlI size ->stride=8*lanes ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop new,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Y2z t stop tab size stride new/\YcUa owns tab stride new/\ forall b n cell,owns b n ->YD b n cell ->memory t cell=memory s cell.
Proof.
intros(Min&Ak&An&Ao&End&Shape)Sep Bounds Query Fit H A High Base Width Str M T K V Run.
destruct Shape as[(Lay&Head&Empty)|(p&q&Ready&Range&Twice)].
- assert(E:YBI s hp tab size stride owns).
{ exists(array_keys a),(array_nodes a),(array_order a),(array_half a);exact(conj Lay(conj Head(conj Empty(conj Min(conj Ak(conj An(conj Ao(conj End Sep)))))))). }
destruct(Ybmh s t tab hp size stride owns key value ret E Bounds H High M T K V Run)as(Ht&R&Frame).
destruct(YcUb _ _ _ _ _ _ R)as(new&Post&S).
exists hp,new;exact(conj Ht(conj A(conj(conj(N.le_refl _)High)(conj Post(conj S Frame))))).
- assert(L:YJk s hp tab size stride(Yxb owns tab stride)).
{ exists(array_keys a),(array_nodes a),(array_order a),(array_half a),p,q;exact(conj Sep(conj Ready(conj Range(conj Twice(conj Min(conj Ak(conj An(conj Ao End)))))))). }
destruct(Ybmc s t tab hp key value ret size stride lanes owns L Bounds Query Fit H A High Base Width Str M T K V Run)as((stop&P&Al&Span&R) &Frame).
destruct(YcUb _ _ _ _ _ _ R)as(new&Post&S);exists stop,new;exact(conj P(conj Al(conj Span(conj Post(conj S Frame))))).
Qed.
End Qj8.
Module Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qad Qab QU Qau.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP Qeg QhA.
Import lemmas.
Import panLang.
Import QcH.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qau Qe7 QaNv QNn QcH QaNw Qnb QaNx QaNz QaO0 Qkk.
Import alignment.
Import QaT Qa9 Qj8.
Record table_instance:={Yo:word 64;Yaw:N;table_lanes:N;table_arrays_at:table_arrays}.
Definition table_stride r:=8*table_lanes r.
Definition YV r:=YIi(Yo r)(table_stride r)(table_arrays_at r).
Definition YaB {F}(s:state 64 F)hp r:=sourceBase<=w2n(Yo r) /\YlI(Yaw r) /\8<=table_stride r/\ Y2z s hp(Yo r)(Yaw r)(table_stride r)(table_arrays_at r).
Definition Yau(F:word 64->N->Prop)r:=forall b n c k,F b n ->YV r c k ->YU b n c k.
Lemma YfV owns r:Yau owns r<->YcUa owns(Yo r)(table_stride r)(table_arrays_at r).
Proof.
split.
- intros A b n Own;unfold YoY;repeat split;apply(A b n _ _ Own);unfold YV,YIi,Yr5;auto 6.
- intros A b n c k Own Seg;destruct(A b n Own)as(Head&Keys&Nodes&Ord);destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];assumption.
Qed.
Lemma YCx r q:Yau(YV r)q ->Yau(YV q)r.
Proof. intros A b n c k B C;destruct(A c k b n C B);unfold YU;auto. Qed.
Definition Yeq {F}(s:state 64 F)hp(owns:word 64->N->Prop)rows:= (forall r,List.In r rows ->YaB s hp r/\Yau owns r) /\ forall r q,List.In r rows ->List.In q rows ->Yo r<>Yo q ->Yau(YV q)r.
Definition Yop(owns:word 64->N->Prop)rows(b:word 64)(n:N):Prop:=owns b n \/exists r,List.In r rows/\YV r b n.
Definition Yd7 r a:=Build_table_instance(Yo r)(Yaw r)(table_lanes r)a.
Theorem YcUd {F}(s t:state 64 F)hp owns r rows key value ret:Yeq s hp owns(r::rows) ->(forall q,List.In q rows ->Yo r<>Yo q) -> (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) -> (forall cell,YcI key(Yaw r)cell ->exists b n,Yop owns rows b n/\YD b n cell) ->w2n key+Yaw r<=dimword 64 ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->mapped s ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop new,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Yeq t stop owns(Yd7 r new::rows) /\ forall b n a,Yop owns rows b n ->YD b n a ->memory t a=memory s a.
Proof.
intros(Items&Pairs)Different Bounds Query Fit H Ah Hi M T K V Run.
destruct(Items r(or_introl eq_refl))as((Base&Width&Wide&Rep) &Sep).
assert(Full:Yau(Yop owns rows)r).
{ intros b n c k[O|(q&In&S)]C;[exact(Sep _ _ _ _ O C)|exact(Pairs r q(or_introl eq_refl)(or_intror In)(Different q In)_ _ _ _ S C)]. }
assert(Safe:forall b n,Yop owns rows b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b n[O|(q&In&Seg)];[exact(Bounds _ _ O)|].
destruct(Items q(or_intror In))as((B&W&Str&R) &_);exact(Yh1 _ _ _ _ _ _ R B Str b n Seg). }
destruct(YcUc s t hp(Yo r)(Yaw r)(table_stride r)(table_lanes r)(table_arrays_at r)(Yop owns rows)key value ret Rep(proj1(YfV _ _)Full)Safe Query Fit H Ah Hi Base Width eq_refl M T K V Run)as(stop&a&P&Al&Span&New&S&Frame).
set(fresh:=Yd7 r a).
assert(Apart:Yau(Yop owns rows)fresh)by(apply(proj2(YfV _ _));exact S).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exists stop,a;split;[exact P|split;[exact Al|split;[exact Span|split;[|exact Frame]]]].
split.
- intros q[<-|In].
+split;[exact(conj Base(conj Width(conj Wide New)))|intros b n c k O C;exact(Apart b n c k(or_introl O)C)].
+destruct(Items q(or_intror In))as((Bq&Wq&Sq&Rq) &Oq);split;[|exact Oq].
split;[exact Bq|split;[exact Wq|split;[exact Sq|]]].
apply(Ygu s t hp stop _ _ _(table_lanes q)_ Rq(proj1 Span)Wq eq_refl D B).
intros b n cell Seg Cell;apply(Frame b n cell);[right;exists q;auto|exact Cell].
- intros p q[<-|Ip][<-|Iq]Ne;[contradiction| | |].
+intros b n c k Seg Cell;apply(Apart b n c k);[right;exists q;auto|exact Cell].
+apply YCx;intros b n c k Seg Cell;apply(Apart b n c k);[right;exists p;auto|exact Cell].
+exact(Pairs p q(or_intror Ip)(or_intror Iq)Ne).
Qed.
End Qat.
Module QYR.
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
Import QT QU QN QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF QN QT Qa7 Qbg QaZ Qap Qbe QgI QeE Qfg QaL QdQ Qab.
Import Parameters.
Import Qiy QXl QDj QgR QX1 QwX QXx Qa9.
Import alignment.
Theorem YcUe {F}(s t:state 64 F)hp tab a size stride root next slots:let keys:=array_keys a in let nodes:=array_nodes a in let order:=array_order a in let cap:=Yde a in 1<=array_half a ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n hp ->YdN s tab keys nodes order(n2w 1)size stride cap ->Ydd s tab(YrD slots)next cap stride ->Yw2 s tab nodes next(fun i=>i=root)slots ->YuK(n2w 1)next slots ->0<w2n root<w2n next ->w2n next<=cap ->Yan s tab 56 root ->YpQ s nodes(n2w size*n2w 8)%w(fun i=>i=root)(fun _=>(n2w size*n2w 8)%w) ->YfZ s nodes root 16(n2w 0) ->code s=Yi ->Ya s(strlit "t")tab ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->Y0I t hp tab size stride a/\ YcUU(memory t)tab nodes(n2w 0)next(fun _=>false)(root::slots)=true/\ ~Y2z t hp tab size stride a.
Proof.
intros keys nodes order cap Min Ak An Ao End(R&KL&KR&_&Width&Len&Str&Keys&Ns&Count&Ord)H Pool Bal Range Limit Root Tree Back Code T Run.
assert(Sep:Yw4 tab nodes cap)by(destruct R as(Lo&NR&OR);pose proof(w2n_lt order);unfold Yw4;split;[lia|split;[lia|auto]]).
destruct(YcUZ s t tab nodes root(n2w size)cap next slots Pool Bal Range ltac:(lia)Sep Code T Len Ns Root Count Tree Back Run)as(Zero&Empty&New&Balanced).
destruct(YbXg s t tab nodes root(n2w size)(YrD slots)cap Code T Sep ltac:(lia)Len Ns Root Count(proj1 Pool)Tree Back Run)as(_&_&Free&_&Frame).
assert(Keep:forall off w,off<88 ->off<>24 ->off<>56 ->off<>72 ->Yan s tab off w ->Yan t tab off w).
{ intros off w Low D24 D56 D72[Valid Old];split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Valid|unfold Yl;rewrite Frame;[exact Old| | | |]].
1-3:intro Eq;apply YdI in Eq;[contradiction|change(dimword 64)with 18446744073709551616;lia|reflexivity].
exact(YBb tab nodes cap root(n2w 0)off Sep ltac:(lia)ltac:(reflexivity)Low). }
split.
- split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]].
exists(n2w 0),next,(fun _:word 64=>False),(root::slots);split.
+change(YdN t tab keys nodes order(n2w 0)size stride cap).
unfold YdN;repeat first[assumption|solve[change(0<=cap);lia]|solve[eapply Keep;[reflexivity|discriminate|discriminate|discriminate|assumption]]|split].
+split.
*intros off w Case;destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];first[exact Free|apply Keep;[reflexivity|discriminate|discriminate|discriminate|apply H;auto 8]].
*split;[exact New|split;[exact Balanced|split;[change(0<w2n next<=cap);lia|split;[intros i Bad;contradiction|left;split;[reflexivity|split;[exact(proj2 Empty)|tauto]]]]]].
- split.
+apply(proj2(YcUV t tab nodes(n2w 0)next(fun _=>false)(root::slots)(proj1 Free))).
split;[|exact Balanced];destruct New as(Head&Unique&All&Links);split;[exact Head|split;[exact Unique|split;[|exact Links]]].
eapply Forall_impl;[|exact All];intros i[Bounds _];split;[exact Bounds|discriminate].
+eapply YcUY;[|exact New];intro Eq;rewrite Eq in Range;change(w2n(n2w 0:word 64))with 0 in Range;lia.
Qed.
End QYR.
Module QaU.
Import Base.
Import panSem.
Import QJ QgV.
Open Scope N_scope.
Lemma YaP {F} root(start:state 64 F)body entry:reached root start body entry ->clock(snd(evaluate(root,start)))<=clock(snd(evaluate(body,entry))).
Proof. induction 1;[reflexivity|eapply N.le_trans;[exact IHreached|apply YF5;assumption]]. Qed.
End QaU.
Module Qhp.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast GasLimit.
Import QaB QbY QaM Qdh QT QJ QN Qa3C.
Open Scope N_scope.
Local Opaque Yi.
Definition constructor_tail:=match find_binding(strlit "hdr")attempt_body with Some(DecCall _ _ _ _ q)=>q|_=>Skip end.
End Qhp.
Module QeV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import QgW QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import Qep.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Definition YY7 f:=negb(existsb(fun n=>bool_decide(f=strlit n)) ["main";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"verify_stateless_new_payload";"run_attempt";"execute_block";"process_general_purpose_requests";"process_checked_system_transaction";"process_unchecked_system_transaction"]).
Example header_excludes_system:forallb(YaD YKa YY7)(functions guestAst)=true/\excludes_site YKa YY7 YgG=true.
Proof. vm_compute;split;reflexivity. Qed.
End QeV.
Module QhR.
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
Import alignment.
Import QN QT QU QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaEj Qep QJ QaHT QaM QQ Qbg Qs5 QY Qam QaO.
Definition YRR:=Seq(Yb9V 104 88)(Seq(Yb9V 112 96)copy_tail).
Definition YcUf(p:prog 64):=forall F(s t:state 64 F)hdr ret,mapped s ->Ya s(strlit "h")hdr ->w2n hdr+248<=dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists pre last,reached p s YRR pre/\evaluate(YRR,pre)=(Some(panSem.Return ret),last) /\ Ya pre(strlit "h")hdr/\FLOOKUP(locals pre)(strlit "pl")=FLOOKUP(locals s)(strlit "pl") /\forall a,w2n a<w2n hdr ->memory pre a=memory s a.
Lemma YcUg:YcUf YRR.
Proof. intros F s t h ret M H B E;exists s,t;split;[apply reached_root|];auto. Qed.
Lemma YcUh addr val off q:YAp(strlit "h")addr=Some off ->off<248 ->YcUf q ->YcUf(Seq(Store addr val)q).
Proof.
intros Offset Small Tail F s t h r M H B E.
destruct(Yc4 _ _ _ _ _ _ E)as(u&S&R).
assert(Hu:Ya u(strlit "h")h)by(unfold Ya;rewrite(proj1(Ybr _ _ _ _ S));exact H).
destruct(Tail F u t h r(YI _ _ _ _ S M)Hu B R)as(pre&last&At&Run&Hp&Pl&Kept).
exists pre,last;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run,S]|exact At]|].
split;[exact Run|];split;[exact Hp|];split;[rewrite Pl,(proj1(Ybr _ _ _ _ S));reflexivity|];intros a Lo;rewrite Kept by exact Lo.
exact(proj1(record_store _ 248 addr val off Offset Small F s u None h a M H B Lo S)).
Qed.
Lemma YcUi k sh args q:k<>strlit "h" ->k<>strlit "pl" ->YcUf q ->YcUf(DecCall k sh(strlit "alloc")args q).
Proof.
intros Ne Npl Tail F s t h r M H B E.
destruct(Yz3 _ _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(vs&pc&ls&rt&v&z&end_&Args&L&_&Call&Cont&Run).
rewrite(proj1 M)in L;pose proof(Ybnw _ _ _ _(dec_clock s)_ _ L(proj1 M)Call)as Mem.
lazymatch type of Run with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Hb:Ya bound(strlit "h")h)by(apply Yat;[exact Ne|exact H]).
destruct(Tail F bound end_ h r(YI _ _ _ _ Call M)Hb B Run)as(pre&last&At&Pay&Hp&Pl&Keep).
exists pre,last;split;[eapply reached_trans;eassumption|];split;[exact Pay|];split;[exact Hp|];split.
- rewrite Pl;unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- intros a Lo;rewrite Keep by exact Lo;change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
Definition YcUj:=match byte_tail with Seq _ q=>q|_=>panLang.Skip end.
Theorem YcUk:YcUf YcUj.
Proof.
unfold YcUj,byte_tail,marked_tail;cbn[prefix_target Yb9T YgG Yh guestFn_payload_header body].
repeat first[exact YcUg|eapply YcUh;[reflexivity|vm_compute;reflexivity|]|apply YcUi;[discriminate|discriminate|]].
Qed.
End QhR.
Module QaO1.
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
Import alignment.
Import QN QT QU QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qep QJ QaHT QaM QQ Qs5 QaO Qda Qbe Qre.
Definition YcUl:=match YgG with Dec _ _ _(Dec _ _ _(DecCall _ _ _ _ p))=>p|_=>panLang.Skip end.
Definition YcUm:=match YcUl with Seq _(Seq _(Seq _ p))=>p|_=>panLang.Skip end.
Definition YcUn(p:prog 64):=forall F(s t:state 64 F)hdr a,mapped s ->Ya s(strlit "h")hdr ->w2n hdr+248<=dimword 64 ->w2n a+8<=w2n hdr ->evaluate(p,s)=(None,t) ->locals t=locals s/\globals t=globals s/\memory t a=memory s a.
Lemma YcUo:YcUn(YHF(loc "h")(panLang.Const(n2w 248))).
Proof.
intros F s t hdr a M H B Lo E.
destruct(YRw s t(loc "h")(panLang.Const(n2w 248))hdr 248(proj1 M)H eq_refl eq_refl B E)as(L&G&Mem).
exact(conj L(conj G(Mem a(or_introl Lo)))).
Qed.
Lemma YcUp addr val off:YAp(strlit "h")addr=Some off ->off<248 ->YcUn(Store addr val).
Proof.
intros Offset Small F s t hdr a M H B Lo E;destruct(record_store _ 248 addr val off Offset Small F s t None hdr a M H B ltac:(lia)E)as(Mem&G).
exact(conj(proj1(Ybr _ _ _ _ E))(conj G Mem)).
Qed.
End QaO1.
Module QaO2.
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
Import alignment.
Import QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qep QJ QaM Qda QhR Qbe QaY.
Definition YcUq:=discard "keccak256"[loc "tmp";panLang.Const(n2w 1);loc "oh"].
Example ommers_hash_site:byte_tail=Seq YcUq YcUj.
Proof. reflexivity. Qed.
End QaO2.
Module QaO3.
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
Import alignment.
Import QN QT QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qae QJ QaM QQ Qad Qax.
Lemma YcUr {F}(start s t:state 64 F)root key tail n hp ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->n<dimword 64 ->reached root start(DecCall key One(strlit "alloc")[panLang.Const(n2w n)]tail)s ->evaluate(DecCall key One(strlit "alloc")[panLang.Const(n2w n)]tail,s)=(Some(panSem.Return ret),t) ->exists(b fin:state 64 F),reached root start tail b/\mapped b/\locals b=locals s|+(key,ValWord hp) /\memory b=memory s/\ globals b=globals s|+(strlit "heap_ptr",ValWord(Yac hp(n2w n))) /\ w2n hp+n<=w2n(Yac hp(n2w n)) /\w2n(Yac hp(n2w n))<=w2n Yy/\ evaluate(tail,b)=(Some(panSem.Return ret),fin).
Proof.
intros M Ptr Bound Small Path Run;destruct(Yz3 _ _ _ _ _ _ _ _ _ _ Path Run)as(vs&pc&ls&rt&val&z&fin&Args&Look&_&Call&Cont&Body).
injection Args as<-. unfold lookup_code in Look;rewrite(proj1 M),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Yd8 en z(n2w n)val(proj1 M)eq_refl Call)as(p&H&Room&Limit& -> &Mem&Gl)end.
change(Yn s p)in H;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
specialize(Room Bound);rewrite w2n_n2w,N.mod_small in Room by exact Small.
lazymatch type of Body with evaluate(_,?b)=_=>exists b,fin end.
split;[exact Cont|];split;[exact(YI _ _ _ _ Call M)|];split;[reflexivity|];split;[exact Mem|].
split;[exact Gl|];auto.
Qed.
End QaO3.
Module QaO4.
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
Import alignment.
Import QN QT QU QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QcL QaB Qep QJ QaM QQ QY Qbe.
Import QaO1.
Definition YcUs(p:prog 64):=forall F(s t:state 64 F)ret hdr,mapped s ->Ya s(strlit "h")hdr ->8<=w2n hdr ->w2n hdr+248<=dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last,reached p s YcUm u/\mapped u/\locals u=locals s/\globals u=globals s/\ (forall a,w2n a+8<=w2n hdr ->memory u a=memory s a) /\evaluate(YcUm,u)=(Some(panSem.Return ret),last).
Lemma YcUt:YcUs YcUm.
Proof. intros F s t ret hdr M H Lo Fit E;exists s,t;split;[apply reached_root|auto 8]. Qed.
Lemma YcUu x q:falls_through x=true ->YcUn x ->YcUs q ->YcUs(Seq x q).
Proof.
intros Fall Frame Tail F s t ret hdr M H Lo Fit E;destruct(YaG x q s t ret Fall E)as(v&X&R).
destruct(Frame F s v hdr(n2w 0)M H Fit ltac:(exact Lo)X)as(L&G&_).
assert(Hv:Ya v(strlit "h")hdr)by(unfold Ya;rewrite L;exact H).
destruct(Tail F v t ret hdr(YI _ _ _ _ X M)Hv Lo Fit R)as(u&last&At&Mu&Lu&Gu&Keep&End).
exists u,last;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run,X]|exact At]|].
split;[exact Mu|split;[congruence|split;[congruence|split;[|exact End]]]].
intros a Below;rewrite Keep by exact Below;exact(proj2(proj2(Frame F s v hdr a M H Fit Below X))).
Qed.
Theorem YcUv:YcUs YcUl.
Proof.
unfold YcUl;cbn[YgG Yh guestFn_payload_header body].
repeat first[exact YcUt|apply YcUu;[reflexivity|first[exact YcUo|eapply YcUp;[reflexivity|vm_compute;reflexivity]]|]].
Qed.
End QaO4.
Module QaO5.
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
Import alignment.
Import QN QT QU QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaB Qep QJ QaM QQ QY Qda QhR QVE Qbe QaY QcB QaO2.
Theorem YcUw {F}(s t:state 64 F)ret hdr tmp oh st pad frontier:mapped s ->Ya s(strlit "h")hdr ->Ya s(strlit "tmp")tmp ->Ya s(strlit "oh")oh ->Yb5 s st pad frontier ->w2n hdr+248<=dimword 64 ->w2n hdr<=w2n tmp ->w2n hdr<=w2n oh ->w2n oh+32<=dimword 64 ->evaluate(Seq Yb9U byte_tail,s)=(Some(panSem.Return ret),t) ->exists pre last,reached(Seq Yb9U byte_tail)s YRR pre/\evaluate(YRR,pre)=(Some(panSem.Return ret),last) /\ Ya pre(strlit "h")hdr/\forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory s a.
Proof.
intros M H Tmp Out(St&Pad&As&Ap&Bst&Bp)Fit Bt Bo Of E.
destruct(Yb9Y _ _ _ _ _ _ E)as(b&Byte&More).
destruct(YG3(loc "tmp") (panLang.Const(n2w 192))s b tmp(w2n tmp)1 Tmp ltac:(lia)Byte)as(LocB&GlB&ByteMem).
rewrite ommers_hash_site in More;destruct(YaG YcUq YcUj b t ret eq_refl More)as(c&Hash&Tail).
pose proof(YI _ _ _ _ Byte M)as Mb;pose proof(YI _ _ _ _ Hash Mb)as Mc.
assert(O:eval b(loc "oh")=Some(ValWord oh))by(change(FLOOKUP(locals b)(strlit "oh")=Some(ValWord oh));rewrite LocB;exact Out).
pose proof(Yil _ _ _ _ Hash)as LocC.
assert(Hc:Ya c(strlit "h")hdr)by(unfold Ya;rewrite LocC,LocB;exact H).
destruct(YcUk F c t hdr ret Mc Hc Fit Tail)as(pre&last&At&Run&Hp&Pl&Mem).
exists pre,last;split.
- eapply reached_trans;[|exact At];eapply reached_child;[|apply seq_right_run,Hash].
rewrite<-ommers_hash_site;eapply reached_child;[apply reached_root|apply seq_right_run,Byte].
- split;[exact Run|split;[exact Hp|]];intros a Low Below;rewrite Mem by lia.
rewrite(Ybnh b c(loc "tmp")(panLang.Const(n2w 1))(loc "oh")st pad oh(n2w 1)a(proj1 Mb)ltac:(rewrite GlB;exact St)ltac:(rewrite GlB;exact Pad)O eq_refl As Ap ltac:(lia)ltac:(lia)ltac:(lia)Of Hash).
apply ByteMem;left;lia.
Qed.
End QaO5.
Module QaO6.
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
Import alignment.
Import QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qep QJ QaM Qbe QTP QaO1.
Definition YcUx:=DecCall(strlit "h")One(strlit "alloc")[panLang.Const(n2w 248)]YcUl.
Definition YcUy:=Dec(strlit "raw")One(YjY(strlit "pl")0)YcUx.
Definition YcUz:=DecCall(strlit "tmp")One(strlit "alloc")[panLang.Const(n2w 8)](Seq Yb9U byte_tail).
End QaO6.
Module Qi0.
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
Import alignment.
Import QN QT QU QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qep QJ QaM QQ QY QhR Qbe QcB QTP QaO1 QaO3 Qae Qad QaO4 QaO5 QaO6 QcN Qan Qa6 Qdf Qag Qac.
Example header_keeps_block_key:keeps_key(strlit "bs")YdE YgG=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcV0 {F}(s t:state 64 F)ret hp st pad:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->YcO s hp ->Yb5 s st pad YG ->evaluate(YgG,s)=(Some(panSem.Return ret),t) ->exists pre last,reached YgG s YRR pre/\evaluate(YRR,pre)=(Some(panSem.Return ret),last) /\ Ya pre(strlit "h")hp/\YcO pre hp.
Proof.
intros M Hp Upper Table(St&Pad&Bounds)Run.
assert(Lo:8<=w2n hp)by(destruct Table as(bs&tab&_&_&_&_&Bound&_);lia).
change(evaluate(Dec(strlit "pl")One(YjY(strlit "si")0)YcUy,s)=(Some(panSem.Return ret),t))in Run.
destruct(YDA _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(v&t1&Read&_&R1&E1).
destruct(YDA _ _ _ _ _ _ _ _ _ R1 E1)as(raw&t2&_&_&R2&E2).
lazymatch type of E2 with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(YcUr s entry t2 _(strlit "h")YcUl 248 hp ret M Hp Upper eq_refl R2 E2)as(b&lastb&Rb&Mb&Lb&Memb&Gb&First&Cap1&Eb).
set(oh:=Yac hp(n2w 248))in*.
assert(Hb:Ya b(strlit "h")hp)by(unfold Ya;rewrite Lb,FLOOKUP_UPDATE;reflexivity).
assert(Fit:w2n hp+248<=dimword 64)by(pose proof(w2n_lt oh);lia).
destruct(YcUv F b lastb ret hp Mb Hb Lo Fit Eb)as(c&lastc&Rc&Mc&Lc&Gc&Memc&Ec).
assert(Hc:Yn c oh)by(unfold Yn;rewrite Gc,Gb,FLOOKUP_UPDATE;reflexivity).
change(evaluate(DecCall(strlit "oh")One(strlit "alloc")[panLang.Const(n2w 32)]YcUz,c)=(Some(panSem.Return ret),lastc))in Ec.
destruct(YcUr b c lastc _(strlit "oh")YcUz 32 oh ret Mc Hc Cap1 eq_refl Rc Ec)as(d&lastd&Rd&Md&Ld&Memd&Gd&Second&Cap2&Ed).
set(tmp:=Yac oh(n2w 32))in*.
assert(Hd:Yn d tmp)by(unfold Yn;rewrite Gd,FLOOKUP_UPDATE;reflexivity).
destruct(YcUr b d lastd _(strlit "tmp") (Seq Yb9U byte_tail)8 tmp ret Md Hd Cap2 eq_refl Rd Ed)as(e&laste&Re&Me&Le&Meme&Ge&Third&Cap3&Ee).
assert(He:Ya e(strlit "h")hp)by(unfold Ya;rewrite Le,Ld,Lc,!FLOOKUP_UPDATE;exact Hb).
assert(Oe:Ya e(strlit "oh")oh)by(unfold Ya;rewrite Le,Ld,!FLOOKUP_UPDATE;reflexivity).
assert(Te:Ya e(strlit "tmp")tmp)by(unfold Ya;rewrite Le,FLOOKUP_UPDATE;reflexivity).
assert(Ke:Yb5 e st pad YG)by(unfold Yb5;rewrite Ge,Gd,Gc,Gb,!FLOOKUP_UPDATE;exact(conj St(conj Pad Bounds))).
destruct(YcUw e laste ret hp tmp oh st pad YG Me He Te Oe Ke Fit ltac:(lia)ltac:(lia)ltac:(pose proof(w2n_lt tmp);lia)Ee)as(pre&last&At&Pay&H&Mem).
assert(Visit:reached YgG s YRR pre)by(eapply reached_trans;[exact Rb|];eapply reached_trans;[exact Re|exact At]).
exists pre,last;split;[exact Visit|split;[exact Pay|split;[exact H|]]].
apply(YqT s pre hp hp Table(N.le_refl _)).
- exact(proj2(Yaf _ _(proj1 block_pointer_after_init)_ s _ pre(proj1 M)header_keeps_block_key Visit)).
- rewrite(proj2(path_mapped _ _ _ _ M Visit));symmetry;exact(proj2 M).
- intros a Low End;rewrite(Mem a Low End),Meme,Memd,(Memc a End),Memb;reflexivity.
Qed.
End Qi0.
Module QhZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM Qwt Qav QbH Qlc Qaq Qce.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qce Qaq QbH Qav Qe3.
Import alignment.
Import QaS Qqp Qfd.
Import QhR Qep Qs5.
Definition YcV1(p:prog 64):=match p with Seq(panLang.Store a _)_=>bool_decide(YAp(strlit "h")a=Some 104)|_=>false end.
Example payload_floor_checks:forallb(YaD YcV1 writer_family)(functions guestAst)=true/\ check_marks[]YgG=true/\Yg8 YgG=true/\ excludes_site Ynb Yno YgG=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YcV2 {F}(s pre:state 64 F)low:code s=Yi ->YaJ low(globals s) ->reached YgG s YRR pre ->YaJ low(globals pre).
Proof.
intros C Floor At;destruct payload_floor_checks as(T&Marks&Pure&No);destruct permanent_sponge_checks as(Closed&_).
refine(Yom YgG s low C _ YcV1 T Marks Pure Floor _ pre At eq_refl).
intros q y args Visit Here;pose proof(YaR _ _ Closed _ _ _ _ C No Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Off.
Qed.
End QhZ.
Module QiU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM Qwt Qav Qbs Qan QmQ QcB Qmo QG Qlc.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qav.
Import alignment.
Import Qu3 Qan QmQ QcB Qep.
Definition YcV3(p:prog 64):=match p with|Dec x One _(Dec y One _(DecCall h One f _ _)) =>bool_decide(x=strlit "pl" /\y=strlit "raw" /\h=strlit "h" /\f=strlit "alloc") |_=>false end.
Example early_header_exclusion:forallb(YaD YcV3 YL6)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YcV4 {F} a b(s u:state 64 F):code s=Yi ->excludes_site YcV3 YL6 a=true ->reached(Seq a b)s YgG u ->exists t,evaluate(a,s)=(None,t) /\reached b t YgG u.
Proof.
intros C Clean Path;destruct(Ya3 _ _ _ _ Path)as[(Eq&_)|(q&st&Edge&Rest)];[discriminate Eq|].
inversion Edge;subst;[pose proof(YaR _ _ early_header_exclusion _ _ _ _ C Clean Rest)as Bad;discriminate Bad|eauto].
Qed.
Theorem YcV5 {F}(s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->reached QG.entry_call s YgG u ->Yb5 u YcZ YcY YG.
Proof.
intros M Base Path;destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x YgG u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YcV4 YgO _ entry u C eq_refl Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YcV4 YnI _ a u Ca eq_refl T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YcV4 Yn3 _ b u Cb eq_refl T2)as(c&Sponge&T3).
exact(YbLQ entry a b c M Base Mem Sha Sponge _ u T3).
Qed.
End QiU.
Module QaO7.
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
Import alignment.
Import QN QT QU QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaB Qep QJ QaM QQ QY QhR Qbe QaO3 Qad QaS.
Import Qre QaO Qs5 Qda QaO1 Qbg.
Fixpoint YcV6(p:prog 64):prog 64:=match p with|Seq _ q|Dec _ _ _ q=>YcV6 q|DecCall _ _ f _ q=>if bool_decide(f=strlit "block_rlp_length")then p else YcV6 q|_=>panLang.Skip end.
Definition YcV7:=Eval cbn[YcV6 YRR]in YcV6 YRR.
Definition YcV8 p:=forall F(s t:state 64 F)ret hdr,mapped s ->Ya s(strlit "h")hdr ->w2n hdr+248<=dimword 64 ->YaJ(w2n hdr)(globals s) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last,reached p s YcV7 u/\evaluate(YcV7,u)=(Some(panSem.Return ret),last) /\ Ya u(strlit "h")hdr/\YaJ(w2n hdr)(globals u) /\ forall a,w2n a+8<=w2n hdr ->memory u a=memory s a.
Lemma YcV9:YcV8 YcV7.
Proof. intros F s t ret hdr M H Fit Floor E;exists s,t;split;[apply reached_root|auto 8]. Qed.
Lemma YcVA a v q off:YAp(strlit "h")a=Some off ->off<248 ->YcV8 q ->YcV8(Seq(panLang.Store a v)q).
Proof.
intros A Small More F s t ret hdr M H Fit Floor E.
destruct(YaG(panLang.Store a v)q s t ret eq_refl E)as(z&W&Run).
destruct(Ybr _ _ _ _ W)as(L&G).
destruct(More F z t ret hdr(YI _ _ _ _ W M)ltac:(unfold Ya;rewrite L;exact H)Fit ltac:(rewrite G;exact Floor)Run)as(u&last&At&End&Hu&Credit&Keep).
exists u,last;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run,W]|exact At]|split;[exact End|split;[exact Hu|split;[exact Credit|]]]].
intros cell Low;rewrite(Keep cell Low);exact(proj2(proj2(YcUp a v off A Small F s z hdr cell M H Fit Low W))).
Qed.
Lemma YcVB k sh e q:k<>strlit "h" ->YcV8 q ->YcV8(Dec k sh e q).
Proof.
intros Ne More F s t ret hdr M H Fit Floor E.
destruct(YDA _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(v&last&_&_&At&Run).
destruct(More F(set_var k v s)last ret hdr M(Yat s k v _ hdr Ne H)Fit Floor Run)as(z&fin&Site&End&Hz&Credit&Keep).
exists z,fin;split;[eapply reached_trans;[exact At|exact Site]|auto 8].
Qed.
Lemma YcVC k n q:k<>strlit "h" ->n<dimword 64 ->YcV8 q ->YcV8(DecCall k One(strlit "alloc")[panLang.Const(n2w n)]q).
Proof.
intros Ne Small More F s t ret hdr M H Fit(hp&Hp&Low&Hi)E.
destruct(YcUr s s t _ k q n hp ret M Hp Hi Small(reached_root _ _)E)as(b&last&At&Mb&L&Mem&G&Space&Lim&Run).
assert(Hb:Ya b(strlit "h")hdr)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H]).
assert(Credit:YaJ(w2n hdr)(globals b))by(exists(Yac hp(n2w n));split;[rewrite G,FLOOKUP_UPDATE;reflexivity|lia]).
destruct(More F b last ret hdr Mb Hb Fit Credit Run)as(z&fin&Site&End&Hz&Cz&Keep).
exists z,fin;split;[eapply reached_trans;[exact At|exact Site]|split;[exact End|split;[exact Hz|split;[exact Cz|]]]].
intros cell Below;rewrite(Keep cell Below),Mem;reflexivity.
Qed.
Lemma YcVD name n q:strlit name<>strlit "h" ->n+32<dimword 64 ->YcV8 q ->YcV8(DecCall(strlit name)One(strlit "alloc")[panLang.Const(n2w n)](Seq(YHF(loc name)(panLang.Const(n2w n)))q)).
Proof.
intros Ne Small More F s t ret hdr M H Fit(hp&Hp&Low&Hi)E.
destruct(YcUr s s t _(strlit name)_ n hp ret M Hp Hi ltac:(lia) (reached_root _ _)E)as(b&last&At&Mb&L&Mem&G&Space&Lim&Run).
assert(Hb:Ya b(strlit "h")hdr)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H]).
assert(K:Ya b(strlit name)hp)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _);congruence).
destruct(YaG(YHF(loc name)(panLang.Const(n2w n)))q b last ret eq_refl Run)as(z&Clear&Tail).
destruct(YRw b z(loc name)(panLang.Const(n2w n))hp n(proj1 Mb)K eq_refl Small ltac:(pose proof(w2n_lt(Yac hp(n2w n)));lia)Clear)as(Lz&Gz&Same).
assert(Credit:YaJ(w2n hdr)(globals z))by(exists(Yac hp(n2w n));split;[rewrite Gz,G,FLOOKUP_UPDATE;reflexivity|lia]).
destruct(More F z last ret hdr(YI _ _ _ _ Clear Mb)ltac:(unfold Ya;rewrite Lz;exact Hb)Fit Credit Tail)as(u&fin&Site&End&Hz&Cz&Keep).
exists u,fin;split;[eapply reached_trans;[eapply reached_child;[exact At|apply seq_right_run,Clear]|exact Site]|split;[exact End|split;[exact Hz|split;[exact Cz|]]]].
intros cell Below;assert(Enough:w2n cell+8<=w2n hp)by lia;rewrite(Keep cell Below),(Same cell(or_introl Enough)),Mem;reflexivity.
Qed.
Theorem YcVE:YcV8 YRR.
Proof.
unfold YRR,Qep.copy_tail;cbn[marked_tail prefix_target YgG Yh guestFn_payload_header body].
repeat first[exact YcV9|eapply YcVA;[reflexivity|vm_compute;reflexivity|]|apply YcVB;[discriminate|]|apply YcVD;[discriminate|vm_compute;reflexivity|]|apply YcVC;[discriminate|vm_compute;reflexivity|]].
Qed.
End QaO7.
Module QaO8.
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
Import QN QT QU Qda QQ Q1N Q1M Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import QJ Qaa QaZ Qa7d QaD7 QaD8 QdH Qa2k QgI Qr7 QbY QRl Q3O.
Lemma YcVF {F}(s z:state 64 F)src size vs pc ls sh val p:mapped s ->Ya s(strlit "p")p ->w2n p+128<dimword 64 -> (forall v,eval s size=Some v ->exists w,v=ValWord w) ->OPT_MMAP(eval s)[loc "p";src;size]=Some vs ->lookup_code(code s)(strlit "rlp_encode_bytes")vs=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->exists k,1<=k/\w2n p+k<=YbHn p/\val=ValWord(n2w k) /\globals z=globals s/\ forall a,w2n a+8<=w2n p ->memory z a=memory s a.
Proof.
intros M P Room Word Args Look Run;cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args.
destruct(eval s src)as[source|]in Args;[|discriminate Args];destruct(eval s size)as[v|]eqn:V in Args;[injection Args as<-|discriminate Args].
destruct(Word v V)as(n& ->).
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YOL,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(D:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(N:Ya entry(strlit "n")n)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbHq entry z _ n val M D N Room Run)as(k&Lo&Hi&Val&G&W).
exists k;split;[exact Lo|split;[exact Hi|split;[exact Val|split;[exact G|intros a Low;apply W;left;exact Low]]]].
Qed.
Definition YcVG src size:=YQj(strlit "rlp_encode_bytes")[loc "p";src;size].
Lemma YcVH {F} src size cap: (forall(s:state 64 F)v,eval s size=Some v ->exists w,v=ValWord w) ->heapEnd+31<=cap ->cap+128<dimword 64 -> @YSv F(Seq(YcVG src size)cursor_advance)cap(cap+9).
Proof.
intros Word Limit Fit s t base top p M P Pos Hp Floor E.
destruct(Ya5 _ _ _ _ E)as(u&B&A).
destruct(YbFD _ _ _ _ B)as(vs&pc&ls&sh&val&z&Args&L&Run& ->).
destruct(YcVF s z src size vs pc ls sh val p M P ltac:(lia) (Word s)Args L Run)as(k&Lo&End& -> &G&W).
destruct(YbFE s z t p k P A)as(Q&Gt&Mt);unfold YbHn in End.
exists(p+n2w k)%w;split;[exact Q|rewrite Yq by lia;split;[lia|split;[congruence|intros a Low;rewrite Mt;apply W;lia]]].
Qed.
Lemma YcVI {F} e cap:cap+56<dimword 64 -> @YSv F(Seq(YQj(strlit "rlp_put_u256")[loc "p";e])cursor_advance)cap(cap+33).
Proof.
intros Fit s t base top p M P Pos Hp Range E.
apply(YbhN e cap Fit s t base top p M P Pos Hp Range).
destruct(Ya5 _ _ _ _ E)as(u&Call&Step);rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
assert(Equal:evaluate(YbEz e,s)=evaluate(YQj(strlit "rlp_put_u256")[loc "p";e],s)).
{ unfold YbEz,YQj;rewrite(evaluate_eqn(panLang.Call _(strlit "tx_put_u256")_)),(evaluate_eqn(panLang.Call _(strlit "rlp_put_u256")_));cbn[evaluate_body].
rewrite(proj1 M);destruct(OPT_MMAP _ _)as[vs|];[|reflexivity];cbn[option.OPTION_BIND];unfold lookup_code.
assert(A:FLOOKUP Yi(strlit "rlp_put_u256")=FLOOKUP Yi(strlit "tx_put_u256"))by(vm_compute;reflexivity).
rewrite A;reflexivity. }
rewrite Equal,Call;exact Step.
Qed.
End QaO8.
Module QaO9.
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
Import QN QT QU Qda Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import QJ Qaa QaD1 Qoe QdH Qa2k Qax QqD QgI QaA Qa1 QaB Qr7 QbY.
Definition YcVJ:=match declaration_named(strlit "payload_len")(Yh guestFn_encode_header)with|Some p=>p|None=>Skip end.
Lemma YcVK {F} (s t:state 64 F) (base:word 64)ret:code s=Yi ->Ya s(strlit "buf")base ->w2n base+20<dimword 64 ->evaluate(YcVJ,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr.
Proof.
intros C B Fit E;destruct(returned_decl _ _ _ _ _ _ _ E)as(val&u&Sub&Run& ->).
destruct(Yyk _ _ _ _ Sub)as(len& ->).
set(s1:=set_var(strlit "payload_len")(ValWord len)s)in*.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&h&z&last&Args&Look&Measure&Next& ->).
cbn[OPT_MMAP eval]in Args;unfold s1 in Args;cbn[set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(Yh guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
change(code s1)with(code s)in Look;rewrite C in Look.
pose proof(YbEU YbEV YbEW(strlit "rlp_list_header_len")eq_refl _ _ _ _ Look(set_locals ls(dec_clock s1))z _ C Measure)as Data.
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Measure with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(L:Ya entry(strlit "payload_len")len)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbFK entry z len h C L Measure)as(width&Small& ->).
destruct(returned_decl _ _ _ _ _ _ _ Next)as(start&final&V&Tail& ->).
unfold s1 in V;cbn[eval loc OPT_MMAP set_var set_locals locals]in V;rewrite !FLOOKUP_UPDATE in V;rewrite B in V;injection V as<-;rewrite(proj1 WORD_ADD_0)in Tail.
set(dst:=(base+n2w 9-n2w width)%w).
assert(B10:w2n(base+n2w 9)%w=w2n base+9)by(apply Yq;lia).
assert(W:w2n(n2w width:word 64)=width)by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
assert(Pos:w2n dst=w2n base+9-width)by(unfold dst;rewrite word_sub_w2n;[rewrite B10,W;reflexivity|apply WORD_LS;rewrite B10,W;lia]).
lazymatch type of Tail with evaluate(_,?st)=_=>set(at_start:=st)in*end.
assert(S:Ya at_start(strlit "start")dst)by(unfold at_start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaG(Call(Some(None,None))(strlit "rlp_encode_list_header")[loc "start";loc "payload_len"])_ _ _ _ eq_refl Tail)as(a&Call&After).
destruct(YbP _ _ _ _ _ Call Logic.I)as(args&hd&hs&sh&rv&done_&A&Look&Header&_& ->).
cbn[OPT_MMAP loc eval]in A;rewrite S in A;destruct(FLOOKUP(locals at_start)(strlit "payload_len"))as[v|]in A;[injection A as<-|discriminate A].
assert(Ca:code at_start=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Measure)C).
assert(Fh:FLOOKUP Yi(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yh guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Ca,Fh in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Header with evaluate(_,?st)=_=>set(he:=st)in*end.
assert(D:Ya he(strlit "dst")dst)by(unfold he,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ybgk he done_ dst rv Ca D ltac:(lia)Header)as(k&_&_&Gh&Mem).
rewrite evaluate_eqn in After;cbn[evaluate_body]in After.
destruct(eval(set_locals(locals at_start)done_)_)as[res|]in After;[|discriminate After];destruct(_<=? _)in After;[injection After as _<-|discriminate After].
split;[exact(eq_trans Gh(f_equal snd Data))|intros addr Low].
change(memory done_ addr=memory s addr);assert(Safe:w2n addr+8<=w2n dst)by lia.
exact(eq_trans(Mem addr(or_introl Safe))(f_equal(fun mg=>fst mg addr)Data)).
Qed.
End QaO9.
Module QaOA.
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
Import QN QT QU QQ Q1M Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import QJ QcL QaD7 Qad QaN QaD8 QdH Qa2k QaD9 QgI QaA Qr7 QbY Qdd QaDC QaO8 QaO9.
Definition YcVL {F} cmd cap:=forall(s t:state 64 F) (base top p:word 64)ret,mapped s ->Ya s(strlit "buf")base ->Ya s(strlit "p")p ->w2n base<=w2n p<=cap ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord top) ->w2n base<=w2n top<=w2n Yy ->evaluate(cmd,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr.
Lemma YcVM {F} head tail a b:@YaXJ F head ->(forall(s t:state 64 F),evaluate(head,s)=(None,t) ->FLOOKUP(locals t)(strlit "buf")=FLOOKUP(locals s)(strlit "buf")) -> @YSv F head a b ->@YcVL F tail b ->@YcVL F(Seq head tail)a.
Proof.
intros No Fr Head Tail s t base top p ret M Body P Pos Hp Range E;destruct(YdO _ _ _ _ _ No E)as(u&H&End).
destruct(Head s u base top p M P Pos Hp Range H)as(q&Q&B&G&Mem).
assert(Bu:Ya u(strlit "buf")base)by(unfold Ya;rewrite(Fr _ _ H);exact Body).
destruct(Tail u t base top q ret(YI _ _ _ _ H M)Bu Q ltac:(lia)ltac:(rewrite G;exact Hp)Range End)as(Gt&K).
split;[congruence|intros addr H';exact(eq_trans(K addr H')(Mem addr H'))].
Qed.
Lemma YcVN {F} head tail a b:@YaXJ F head ->framed(strlit "buf")head=true -> @YSv F head a b ->@YcVL F tail b ->@YcVL F(Seq head tail)a.
Proof. intros No Fr;apply YcVM;[exact No|intros s t E;exact(Ybg _ _ Fr _ _ _ E Logic.I)]. Qed.
Lemma YcVO {F} head tail a b:falls_through head=true ->framed(strlit "buf")head=true -> @YSv F head a b ->@YcVL F tail b ->@YcVL F(Seq head tail)a.
Proof. intros Fh;apply YcVN;intros s t v E;exact(YiM _ Fh _ _ _ E). Qed.
Lemma YcVP {F} call tail a b:falls_through call=true ->framed(strlit "buf")call=true -> @YSv F(Seq call cursor_advance)a b ->@YcVL F tail b ->@YcVL F(Seq call(Seq cursor_advance tail))a.
Proof.
intros Fall Fr H T s t base top p ret M B P Pos Hp Range E;rewrite Ybhv in E.
eapply(YcVO(Seq call cursor_advance)tail a b);[cbn[falls_through];rewrite Fall;reflexivity|cbn[framed];rewrite Fr;reflexivity|exact H|exact T|exact M|exact B|exact P|exact Pos|exact Hp|exact Range|exact E].
Qed.
Definition YcVQ:=match Yh guestFn_encode_header with|DecCall _ _ _ _(Dec _ _ _(DecCall _ _ _ _(Seq _ tail)))=>tail|_=>Skip end.
Local Ltac header_size:=intros st v Read;first[exact(YgT _ _ _ Read)|injection Read as<-;eexists;reflexivity].
Local Ltac header_pair:=first[apply YcVH;[header_size|vm_compute;discriminate||reflexivity|vm_compute;reflexivity]|apply YbhU;vm_compute;reflexivity|apply YcVI;vm_compute;reflexivity].
Theorem YcVR {F}:@YcVL F YcVQ(heapEnd+40).
Proof.
unfold YcVQ;cbv beta iota zeta delta[Yh guestFn_encode_header body].
repeat lazymatch goal with|-YcVL(Seq(Call _ ?f ?args)(Seq _ _))_=>eapply(YcVP(Call _ f args));[reflexivity|reflexivity|header_pair|]end.
eapply YcVO;[reflexivity|reflexivity| |].
- eapply YbhP;[shelve|eapply YbhM;[header_pair|header_pair]].
- intros s t base top p ret M Buf P Pos Hp Range E;apply(YcVK s t base ret(proj1 M)Buf);[change(w2n Yy)with 2952790016 in Range;change(dimword 64)with 18446744073709551616;lia|exact E].
Unshelve. vm_compute;discriminate||reflexivity.
Qed.
End QaOA.
Module QaOB.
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
Import QN QT QU QQ Q1N Q1M Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import QJ Qaa Qad QaN QdH Qa2k Qax QgI Qa1 QaB Qr7 QbY Q3O QaO8 QaOA Qae.
Theorem YcVS {F}(s t:state 64 F)hp ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_encode_header,s)=(Some(panSem.Return ret),t) ->globals t=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w 1024))) /\ forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M Ptr Ok E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&last&Args&L&Alloc&Run& ->).
cbn[OPT_MMAP eval]in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),Yey in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(Yd8 en z(n2w 1024)v(proj1 M)eq_refl Alloc)as(base&At&Room&Limit& -> &Mem&Glob)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in At;unfold Yn in Ptr;rewrite Ptr in At;injection At as<-.
set(top:=Yac hp(n2w 1024))in*;specialize(Room Ok);change(w2n hp+1024<=w2n top)in Room.
lazymatch type of Run with evaluate(_,?en)=_=>set(buf:=en)in*end.
assert(Buf:Ya buf(strlit "buf")hp)by(unfold buf,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(p&u&V&Bind& ->).
change(eval buf(increment(strlit "buf")(n2w 9))=Some p)in V.
rewrite(Ybj buf(strlit "buf")hp(n2w 9)Buf)in V;injection V as<-.
set(p:=(hp+n2w 9)%w)in*;set(first:=set_var(strlit "p")(ValWord p)buf)in*.
assert(P:Ya first(strlit "p")p)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Mf:mapped first)by(exact(YI _ _ _ _ Alloc M)).
assert(Pos:w2n p=w2n hp+9)by(unfold p;apply Yq;pose proof(w2n_lt top);lia).
destruct(Ybd _ _ _ _ _ _ _ _ Bind)as(args&fn&params&sh&val&mid&done_&A&Look&Byte&Body& ->).
destruct(YcVF first mid _(panLang.Const(n2w 32))args fn params sh val p Mf P ltac:(change(w2n Yy)with 2952790016 in Ok;change(dimword 64)with 18446744073709551616;lia)ltac:(intros x[= <-];eexists;reflexivity)A Look Byte)as(k&Lo&End& -> &G&Older).
lazymatch type of Body with evaluate(_,?en)=_=>set(width:=en)in*end.
destruct(YaG cursor_advance YcVQ width done_ ret eq_refl Body)as(next&Advance&R).
destruct(YbFE first mid next p k P Advance)as(Q&Gn&Mn).
assert(Bn:Ya next(strlit "buf")hp).
{ unfold Ya;rewrite(Ybg(strlit "buf")cursor_advance eq_refl _ _ _ Advance Logic.I).
unfold width,first;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Buf. }
assert(H:globals next=globals s|+ (strlit "heap_ptr",ValWord top))by(exact(eq_trans Gn(eq_trans G Glob))).
assert(Mnxt:mapped next)by(exact(YI _ width _ _ Advance(YI _ _ _ _ Byte Mf))).
assert(Space:w2n Yy+512<heapEnd/\heapEnd+512<dimword 64)by(split;vm_compute;reflexivity).
assert(Cap:w2n p+k<=heapEnd+40)by(unfold YbHn in End;lia).
assert(Qn:w2n(p+n2w k)%w=w2n p+k)by(apply Yq;lia).
destruct(YcVR next done_ hp top _ ret Mnxt Bn Q ltac:(lia)ltac:(rewrite H,FLOOKUP_UPDATE;reflexivity)ltac:(lia)R)as(Gt&W).
split;[exact(eq_trans Gt H)|intros addr Low;change(memory done_ addr=memory s addr);rewrite W,Mn by exact Low;rewrite Older by lia;change(memory z addr=memory s addr);rewrite Mem;reflexivity].
Qed.
End QaOB.
Module QaOC.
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
Import QN QT QU Qda QQ Qgh Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import QJ Qad QdH Qa2k Qax QgI QaB Qr7 QbY QaOA Qae.
Import alignment.
Import Qak QaOB QaQ Qex QpL QaY.
Definition encoded_part(i:N):exp 64:=RField i(loc "e").
Definition digest_header_call:=discard "keccak256"[encoded_part 0;encoded_part 1;loc "out"].
Import Qbf.
Definition YcVT:=match Yh guestFn_block_rlp_length with DecCall _ _ _ _(DecCall _ _ _ _(Seq _ r))=>r|_=>Skip end.
Example length_reads_checked:arithmetic_read_only(arithmetic_reader 8)YcVT=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcVU {F}(s t:state 64 F)hp ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_block_rlp_length,s)=(Some(panSem.Return ret),t) ->Yn t hp/\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M H Cap Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&mark&z&last&_&L&Read&Body& ->).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)YPK L)as ->.
destruct(YmR(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))hp mark H Read)as(-> & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(marked:=en)in*end.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(args&enc&ps&sh&v&mid&end_&_&Find&Encode&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "encode_header")=Some([(strlit "h",One)],(Yh guestFn_encode_header,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal marked _ _ _ _ _ _ _ _(proj1 M)Fn Find)as ->.
destruct(YcVS(set_locals ps(dec_clock marked))mid hp v M H Cap Encode)as(G&W).
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in*end.
change(evaluate(Seq(Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])YcVT,entry)=(Some(panSem.Return ret),end_))in Tail.
destruct(YaG(Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])YcVT entry end_ ret eq_refl Tail)as(r&Release&End).
assert(C:code entry=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Encode)(proj1 M))).
assert(Mark:Ya entry(strlit "mark")hp)by(unfold entry,marked,Ya;cbn[locals set_locals set_var];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YbVx entry r hp C Mark Release)as(_&Mem&Gr).
pose proof(YdJ _(Yb3 8)YcVT length_reads_checked r end_ _(eq_trans(evaluate_code_invariant _ _ _ _ Release)C)End)as Data.
pose proof(f_equal fst Data)as E;change(memory end_=memory r)in E;pose proof(f_equal snd Data)as Gl;change(globals end_=globals r)in Gl.
split;[change(FLOOKUP(globals end_)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,Gr,FLOOKUP_UPDATE;reflexivity|].
intros a Low;change(memory end_ a=memory s a);rewrite E,Mem;exact(W a Low).
Qed.
End QaOC.
Module Qic.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ QaM Qax Qab QU.
Open Scope N_scope.
Local Opaque evaluate.
Lemma YMU {F} root(start s t:state 64 F)key sh f args q ret:reached root start(DecCall key sh f args q)s ->evaluate(DecCall key sh f args q,s)=(Some(panSem.Return ret),t) ->exists vs b ls rt v mid last,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\ reached root start b(set_locals ls(dec_clock s)) /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\ reached root start q(set_var key v(set_locals(locals s)mid)) /\ evaluate(q,set_var key v(set_locals(locals s)mid))=(Some(panSem.Return ret),last) /\Yj t=Yj last.
Proof.
intros At Run;destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&mid&last&A&L&Get&End&Exit).
destruct(Yz3 _ _ _ _ _ _ _ _ _ _ At Run)as(vs1&b1&ls1&rt1&v1&mid1&last1&A1&L1&Visit&Get1&Post&End1).
rewrite A in A1;injection A1 as<-;rewrite L in L1;injection L1 as<- <- <-;rewrite Get in Get1;injection Get1 as<- <-.
exists vs,b,ls,rt,v,mid,last;split;[exact A|split;[exact L|split;[exact Visit|split;[exact Get|split;[exact Post|split;[exact End|rewrite Exit;reflexivity]]]]]].
Qed.
Lemma Ykz {F}(s t:state 64 F)e ret:evaluate(panLang.Return e,s)=(Some(panSem.Return ret),t) ->Yj t=Yj s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e);[|discriminate];destruct(_<=? 32);[intros[=_<-];reflexivity|discriminate].
Qed.
Open Scope N_scope.
Lemma YcVV {F} root(start s t:state 64 F)key sh f arg p val psh ret:reached root start(DecCall key sh f[Var Local arg](panLang.Return(Var Local key)))s ->FLOOKUP(code s)f=Some([(strlit "addr",One)],(p,psh)) ->Ya s arg val ->evaluate(DecCall key sh f[Var Local arg](panLang.Return(Var Local key)),s)=(Some(panSem.Return ret),t) ->exists en fin v,reached root start p en/\Ya en(strlit "addr")val/\Yj en=Yj s/\ evaluate(p,en)=(Some(panSem.Return v),fin) /\Yj t=Yj fin.
Proof.
intros At Decl K Run;destruct(YMU _ _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&v&mid&last&A&L&Visit&Body&_&End&Exit).
cbn[extra.OPT_MMAP eval]in A;unfold Ya in K;rewrite K in A;injection A as<-.
unfold lookup_code in L;rewrite Decl in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>exists en,mid,v end;split;[exact Visit|split;[reflexivity|split;[reflexivity|split;[exact Body|]]]].
rewrite Exit,(Ykz _ _ _ _ End);reflexivity.
Qed.
End Qic.
Module QaOD.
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
Import QN QT QU Qda QQ Qgh Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import QJ QaZ Qad QdH Qa2k Qax QgI QaB Qr7 QbY QaOA Qae.
Import alignment.
Import Qak QaOB QVE QcB QgF QaGG QaQ Qex QpL QHh QaY.
Definition encoded_part(i:N):exp 64:=RField i(loc "e").
Definition digest_header_call:=discard "keccak256"[encoded_part 0;encoded_part 1;loc "out"].
Theorem YcVW {F}(s t:state 64 F)hp st pad frontier out ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Yb5 s st pad frontier ->Ya s(strlit "out")out ->w2n out+32<=dimword 64 ->evaluate(Yh guestFn_header_hash,s)=(Some(panSem.Return ret),t) ->Yn t hp/\forall frame,owned_below frame hp ->YzR frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros M H Cap(St&Pad&As&Ap&Gap&Room)Out Fit Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&mark&z&last&_&L&Read&Body& ->).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)YPK L)as ->.
destruct(YmR(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))hp mark H Read)as(-> & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(marked:=en)in*end.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(args&enc&ps&sh&v&mid&end_&_&Find&Encode&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "encode_header")=Some([(strlit "h",One)],(Yh guestFn_encode_header,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal marked _ _ _ _ _ _ _ _(proj1 M)Fn Find)as ->.
destruct(YcVS(set_locals ps(dec_clock marked))mid hp v M H Cap Encode)as(G&W).
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(YaG digest_header_call _ entry end_ ret eq_refl Tail)as(u&Hash&Done).
destruct(YaG(discard "heap_release"[loc "mark"])_ u end_ ret eq_refl Done)as(r&Release&Exit).
assert(C:code entry=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Encode)(proj1 M))).
assert(S:FLOOKUP(globals entry)(strlit "keccak_st")=Some(ValWord st))by(change(globals entry)with(globals mid);rewrite G,FLOOKUP_UPDATE;exact St).
assert(P:FLOOKUP(globals entry)(strlit "keccak_pad")=Some(ValWord pad))by(change(globals entry)with(globals mid);rewrite G,FLOOKUP_UPDATE;exact Pad).
assert(O:Ya entry(strlit "out")out)by(unfold Ya,entry,marked;cbn[locals set_locals set_var];rewrite !FLOOKUP_UPDATE;exact Out).
assert(Mark:Ya u(strlit "mark")hp)by(unfold Ya;rewrite(proj1(Yy4 _ _ _ _ Hash));unfold entry,marked;cbn[locals set_locals set_var];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YbVx u r hp(eq_trans(evaluate_code_invariant _ _ _ _ Hash)C)Mark Release)as(_&Mem&Gr).
apply YbW5 in Exit;subst end_.
split;[change(FLOOKUP(globals r)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gr,FLOOKUP_UPDATE;reflexivity|].
intros frame Below Perm Own;destruct(Ybx0 entry u _ _ _ C Hash)as(n&Len).
change(holds frame(memory r));rewrite Mem.
eapply(Ybng entry u(encoded_part 0)(encoded_part 1)(loc "out")st pad out n C S P O Len As Ap);[pose proof(w2n_lt pad);lia|pose proof(w2n_lt frontier);lia|exact Fit|exact Hash|exact Perm|].
apply(YbCO frame hp(memory s) (memory entry));[exact W|exact Below|exact Own].
Qed.
End QaOD.
Module QiG.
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
Import alignment.
Import QN QT QU QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QJ QaM QQ QY QhR Qbe Qad QaS QcN Qa6 Qdf Qag Qac.
Import Qda.
Import asm.
Import QaO7 QaOC Qic QbX Qak QcZ.
Local Opaque guestAst Yi evaluate.
Definition indexed_transactions:=match YcV7 with DecCall _ _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Definition size_guard:exp 64:=Cmp Lower(panLang.Const(n2w 8388608))(Var Local(strlit "bl")).
Definition reject_size:prog 64:=If size_guard(Raise(strlit "BlockErr")(panLang.Const(n2w 7)))panLang.Skip.
Example header_size_call:YcV7=DecCall(strlit "bl")One(strlit "block_rlp_length")[loc "h";loc "pl"](Seq reject_size indexed_transactions).
Proof. reflexivity. Qed.
Lemma size_guard_return {F}(s t:state 64 F)size ret:Ya s(strlit "bl")size ->evaluate(Seq reject_size indexed_transactions,s)=(Some(panSem.Return ret),t) ->w2n size<=8388608/\reached(Seq reject_size indexed_transactions)s indexed_transactions s/\evaluate(indexed_transactions,s)=(Some(panSem.Return ret),t).
Proof.
intros Key E;assert(G:eval s size_guard=Some(ValWord(if 8388608<?w2n size then n2w 1 else n2w 0))).
{ unfold size_guard;cbn[eval];rewrite Key;cbn[ValWord word_cmp];rewrite word_lo_w2n;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(8388608<?w2n size)eqn:High.
- unfold reject_size in E;rewrite(evaluate_eqn(If _ _ _)s)in E;cbn[evaluate_body]in E;rewrite G in E.
change(match evaluate(Raise(strlit "BlockErr")(panLang.Const(n2w 7)),s)with|(Some _ as r,z)=>(r,z)|(None,z)=>evaluate(indexed_transactions,z)end=(Some(panSem.Return ret),t))in E.
rewrite(evaluate_eqn(Raise _ _)s)in E;cbn[evaluate_body eval]in E;destruct(FLOOKUP(eshapes s)(strlit "BlockErr"));[destruct(_&&_)%bool|];discriminate E.
- assert(R:evaluate(reject_size,s)=(None,s)).
{ unfold reject_size;rewrite(evaluate_eqn(If _ _ _)s);cbn[evaluate_body];rewrite G;change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite R in E;apply N.ltb_ge in High;split;[exact High|split;[eapply reached_child;[apply reached_root|apply seq_right_run;exact R]|exact E]].
Qed.
Theorem YcVX {F}(s t:state 64 F)hp ret:mapped s ->Ya s(strlit "h")hp ->w2n hp<=w2n Yy ->YcO s hp ->YaJ(w2n hp)(globals s) ->evaluate(YRR,s)=(Some(panSem.Return ret),t) ->exists u fin size,reached YRR s indexed_transactions u/\evaluate(indexed_transactions,u)=(Some(panSem.Return ret),fin) /\ Ya u(strlit "bl")size/\w2n size<=8388608/\YaJ(w2n hp)(globals u) /\YcO u hp.
Proof.
intros M H Hi R Credit E.
destruct(YcVE F s t ret hp M H ltac:(change(w2n hp+248<=18446744073709551616);change(w2n hp<=2952790016)in Hi;lia)Credit E)as(en&end_&Site&Body&Hh& (base&Hp&Floor&Fit) &Keep).
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(Key:keeps_key(strlit "bs")YdE YRR=true)by(vm_compute;reflexivity).
assert(Re:YcO en hp).
{ apply(YqT s en hp hp R(N.le_refl _));[exact(proj2(Yaf _ _(proj1 block_pointer_after_init)_ s _ en(proj1 M)Key Site))|rewrite(proj2 Me),(proj2 M);reflexivity|intros a _ Bound;exact(Keep a Bound)]. }
rewrite header_size_call in Site,Body.
destruct(YMU _ _ _ _ _ _ _ _ _ _ Site Body)as(vs&p&ls&rt&v&mid&last&Args&L&In&Call&Post&Tail&Exit).
assert(Fn:FLOOKUP Yi(strlit "block_rlp_length")=Some([(strlit "hdr",One);(strlit "pl",One)],(Yh guestFn_block_rlp_length,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body Args L Call)as Shape.
destruct(YfI v Shape)as[size ->].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(YcVU st mid base _ Me Hp Fit Call)as(Ptr&Same)end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(K:Ya u(strlit "bl")size)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(size_guard_return u last size ret K Tail)as(Cap&Step&Run).
exists u,last,size;split;[exact(reached_trans _ _ _ _ _ _ Post Step)|split;[exact Run|split;[exact K|split;[exact Cap|split;[exists base;exact(conj Ptr(conj Floor Fit))|]]]]].
apply(YqT en u hp hp Re(N.le_refl _)).
- rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ s _ u(proj1 M)Key Post)),(proj2(Yaf _ _(proj1 block_pointer_after_init)_ s _ en(proj1 M)Key Site));reflexivity.
- change(memaddrs mid=memaddrs en);exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros a _ Bound;apply Same;lia.
Qed.
End QiG.
Module Qh7.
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
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QiG QTP.
Definition YcVY:list(exp 64):=[YjY(strlit "pl")32;YjY(strlit "pl")40;Var Local(strlit "txr")].
Definition Yyu:=match indexed_transactions with Seq _ q=>q|_=>panLang.Skip end.
Example index_transactions_call:indexed_transactions=Seq(Call(Some(None,None))(strlit "build_mpt_indexed")YcVY)Yyu.
Proof. reflexivity. Qed.
End Qh7.
Module QaOE.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QN QT QaZ QQ Q1M QaD0 Qbe Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition YcVZ(validator address amount:exp 64) :=Seq(Y24 validator) (Seq(Seq(Ybge address 20)cursor_advance) (Y24 amount)).
Theorem YcVa {F} (s t:state 64 F)p validator address amount:mapped s ->Ya s(strlit "p")p ->w2n p+160<dimword 64 ->evaluate(YcVZ validator address amount,s)=(None,t) ->exists n,23<=n<=39/\ Ya t(strlit "p")(p+n2w n)%w/\ globals t=globals s/\ Yeh s t(w2n p)n.
Proof.
intros M P Room E.
destruct(Ya5 _ _ _ _ E)as(u&First&Rest).
destruct(Ya5 _ _ _ _ Rest)as(v&Address&Amount).
destruct(Ya5 _ _ _ _ Address)as(z&Call&Advance).
destruct(YbEt _ _ _ _(proj1 M)P ltac:(lia)First)as(a&A&Pu&Gu&Mu).
assert(U:w2n(p+n2w a)%w=w2n p+a)by(apply Yq;lia).
pose proof(YI _ _ _ _ First M)as M1.
destruct(Ybgf _ _ _ _ _ 20 M1 Pu ltac:(lia)ltac:(rewrite U;lia)Call Advance)as(Pv&_&Gv&Mv&_).
change(Ya v(strlit "p")((p+n2w a)+n2w 21)%w)in Pv.
change(Yeh u v(w2n(p+n2w a)%w)21)in Mv.
assert(V:w2n((p+n2w a)+n2w 21)%w=w2n p+a+21)by(rewrite Yq by(rewrite U;lia);lia).
pose proof(YI _ _ _ _ Address M1)as M2.
destruct(YbEt _ _ _ _(proj1 M2)Pv ltac:(rewrite V;lia)Amount)as(b&B&Pt&Gt&Mt).
exists(a+21+b);split;[lia|split].
- rewrite<- !word_add_n2w, !WORD_ADD_ASSOC;exact Pt.
- split;[congruence|intros x H;rewrite Mt by(rewrite V;lia);rewrite Mv by(rewrite U;lia);apply Mu;lia].
Qed.
End QaOE.
Module Q58.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import finite_map.
Import QaN.
Import Ast.
Import QN QT QU QaB QQ Qbe Q1M QaOE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YcVb:=match Yh guestFn_encode_withdrawal_rlp with|DecCall _ _ _ _(Dec _ _ _(DecCall _ _ _ _(Seq _ rest))) =>rest|_=>Skip end.
Definition YcVc:=match YcVb with|Seq _(Seq _(Seq _(Seq _(Seq _(Seq _ tail))))) =>tail|_=>Skip end.
Lemma YcVd {F} (s u t:state 64 F)a b:evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros A B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact B. Qed.
Theorem YcVe {F} (s t:state 64 F)p ret:mapped s ->Ya s(strlit "p")p ->w2n p+160<dimword 64 ->evaluate(YcVb,s)=(Some(panSem.Return ret),t) ->exists u n,evaluate(YcVc,u)=(Some(panSem.Return ret),t) /\ mapped u/\ FLOOKUP(locals u)(strlit "buf")=FLOOKUP(locals s)(strlit "buf") /\ 23<=n<=39/\ Ya u(strlit "p")(p+n2w n)%w/\ globals u=globals s/\ Yeh s u(w2n p)n.
Proof.
intros M P Room Run.
cbv[YcVb Yh guestFn_encode_withdrawal_rlp body]in Run.
do 6(lazymatch type of Run with evaluate(Seq ?p ?q,?st)=_=>let a:=fresh "head" in let h:=fresh "Step" in destruct(YaG p q st t ret eq_refl Run)as(a&h&Rest);clear Run;rename Rest into Run end).
lazymatch type of Step with evaluate(Call _ _[_;?validator],_)=_=>lazymatch type of Step1 with evaluate(Call _ _[_;?addr;_],_)=_=>lazymatch type of Step3 with evaluate(Call _ _[_;?amount],_)=_=>assert(Fields:evaluate(YcVZ validator addr amount,s)=(None,head4))by(unfold YcVZ,Y24;repeat first[eassumption|eapply YcVd]);destruct(YcVa _ _ _ _ _ _ M P Room Fields)as(n&B);exists head4,n;split;[exact Run|split;[exact(YI _ _ _ _ Fields M)|split;[exact(Ybg(strlit "buf") (YcVZ validator addr amount)eq_refl _ _ _ Fields Logic.I)|exact B]]]end end end.
Qed.
End Q58.
Module QQE.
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
Import QN QQ Qax Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaC.
Lemma YcVf {F}(s t:state 64 F)key e tail(size hp:word 64):mapped s ->Yn s hp ->w2n hp<=w2n Yy ->eval s e=Some(ValWord size) ->evaluate(DecCall key One(strlit "alloc")[e]tail,s)=(None,t) ->exists(b fin:state 64 F),mapped b/\locals b=locals s|+(key,ValWord hp) /\memory b=memory s/\ Yn b(Yac hp size) /\w2n hp+w2n size<=w2n(Yac hp size) /\w2n(Yac hp size)<=w2n Yy/\ evaluate(tail,b)=(None,fin) /\memory t=memory fin/\globals t=globals fin/\globals b=globals s|+ (strlit "heap_ptr",ValWord(Yac hp size)) /\t=YcX s fin key.
Proof.
intros M H Fit V E;destruct(Yhn _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&fin&Args&Look&Call&Body& ->).
cbn[extra.OPT_MMAP]in Args;rewrite V in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Yd8 en z size val(proj1 M)eq_refl Call)as(p&Hp&Room&Limit& -> &Mem&Gl)end.
change(Yn s p)in Hp;unfold Yn in H,Hp;rewrite H in Hp;injection Hp as<-;specialize(Room Fit).
lazymatch type of Body with evaluate(_,?x)=_=>exists x,fin end.
split;[exact(YI _ _ _ _ Call M)|];split;[reflexivity|];split;[exact Mem|];split.
- unfold Yn;cbn[set_var set_locals globals];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- exact(conj Room(conj Limit(conj Body(conj eq_refl(conj eq_refl(conj Gl eq_refl)))))).
Qed.
End QQE.
Module QaOF.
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
Import QN QT QU QQ Qbe Qaa Qda.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import QIg QaY QaDI Qeu Ql3 QaA Qfe.
Definition YcVg:exp 64:=Panop Mul[loc "cnt";loc "sz"].
Definition YcVh:=discard "memcpy"[Op asm.Add[loc "blob";Const(n2w 1)];loc "p";YcVg].
Theorem YcVi {F}(s t:state 64 F)blob len:mapped s ->Ya s(strlit "blob")blob ->eval s YcVg=Some(ValWord len) ->w2n blob<=scratchStart ->evaluate(YcVh,s)=(None,t) ->w2n len<=heapEnd+31/\locals t=locals s/\globals t=globals s/\Yeh s t(w2n blob+1)(w2n len).
Proof.
intros M Blob Nn Fit Run.
assert(Pos:w2n(blob+n2w 1)%w=w2n blob+1)by(apply Yq;change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
assert(A:eval s(Op asm.Add[loc "blob";Const(n2w 1)])=Some(ValWord(blob+n2w 1)%w))by(cbn[loc eval OPT_MMAP];rewrite Blob;reflexivity).
assert(G:globals t=globals s)by(exact(globals_check_sound _ YC2 YcVh eq_refl s t _(proj1 M)Run)).
assert(L:locals t=locals s)by(exact(Yil _ _ _ _ Run)).
assert(Bound:w2n len<=heapEnd+31).
{ destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Call&_& ->).
change(OPT_MMAP(eval s)[Op asm.Add[loc "blob";Const(n2w 1)];loc "p";YcVg]=Some vs)in Args.
cbn[OPT_MMAP]in Args;rewrite A,Nn in Args;destruct(eval s(loc "p"))as[v|]in Args;[injection Args as<-|discriminate].
rewrite(proj1 M)in Look;destruct(YbjP _ _ _ _ _ _ _ _ _ _ _ installed_retention_memcpy Look)as[-> ->].
lazymatch type of Call with evaluate(_,?en)=_=>exact(YbiC en z _ len rv M eq_refl eq_refl Call)end. }
split;[exact Bound|split;[exact L|split;[exact G|]]].
rewrite<-Pos;apply(Qfe.copy_call_range s t(Op asm.Add[loc "blob";Const(n2w 1)]) (loc "p")YcVg(blob+n2w 1)%w(w2n len) (proj1 M)A);[rewrite n2w_w2n;exact Nn| | |exact Run].
all:change scratchStart with 2952790016 in Fit;change(heapEnd+31)with 33806089735 in Bound;change(dimword 64)with 18446744073709551616;lia.
Qed.
End QaOF.
Module QaOG.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QU.
Open Scope N_scope.
Local Opaque evaluate.
Definition YcVj(f:N->N->N)(x y:option N):option N:=match x,y with Some a,Some b=>Some(f a b)|_,_=>None end.
  Fixpoint counter_ceiling(key:mlstring)(p:prog 64):option N:=match p with|Seq a b=>YcVj N.add(counter_ceiling key a)(counter_ceiling key b) |If _ a b=>YcVj N.max(counter_ceiling key a)(counter_ceiling key b) |Dec name _ _ q|DecCall name _ _ _ q=>if decide(name=key)then None else counter_ceiling key q|_=>counter_effect key p end.
End QaOG.
Module QaOH.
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
Import QN QT QU Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaOG.
Definition YcVk:=match Yh guestFn_encode_execution_requests with DecCall _ _ _ _ p=>p|_=>Skip end.
Definition YcVl:=match YcVk with Dec _ _ _(Dec _ _ _(Seq p _))=>p|_=>Skip end.
Definition YcVm:=match YcVl with While _ p=>p|_=>Skip end.
Example request_counter_checks:counter_ceiling(strlit "n")YcVm=Some 1/\counter_effect(strlit "i")YcVm=Some 1.
Proof. vm_compute;auto. Qed.
End QaOH.
Module QaOI.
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
Import QN QT QU Qbe Qda QbC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaOH QaOF QaO QaK QaZ.
Definition YcVn:=match YcVm with|Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _(Seq _(Seq _(Seq _(Seq(If _ yes _)_)))))))=>yes|_=>Skip end.
Definition YcVo:=match YcVn with DecCall _ _ _ _ b=>b|_=>Skip end.
Definition YcVp:=match YcVo with Seq _(Seq _ b)=>b|_=>Skip end.
Definition YcVq:exp 64:=Op asm.Add[YcVg;Const(n2w 8)].
Example request_blob_shape:YcVn=DecCall(strlit "blob")One(strlit "alloc")[YcVq]YcVo/\ YcVo=Seq(StoreByte(loc "blob")(loc "i"))(Seq YcVh YcVp).
Proof. split;reflexivity. Qed.
Lemma YcVr {F}(s t:state 64 F):locals t=locals s ->eval t YcVg=eval s YcVg.
Proof. intros L;unfold YcVg;cbn[loc eval OPT_MMAP];rewrite L;reflexivity. Qed.
Lemma YcVs {F}(s t:state 64 F)buf:locals t=locals s|+(strlit "blob",ValWord buf) ->eval t YcVg=eval s YcVg.
Proof. intros L;unfold YcVg;cbn[loc eval OPT_MMAP];rewrite L,!FLOOKUP_UPDATE;reflexivity. Qed.
Theorem YcVt {F}(s t:state 64 F)base n blob bytes:Ya s(strlit "arr")base ->Ya s(strlit "n")n ->Ya s(strlit "blob")blob ->eval s YcVg=Some(ValWord bytes) ->evaluate(YcVp,s)=(None,t) ->let slot:=(base+n*n2w 16)%w in locals t=locals s|+(strlit "n",ValWord(n+n2w 1)%w) /\globals t=globals s/\ memory t slot=Word blob/\memory t(slot+n2w 8)%w=Word(bytes+n2w 1)%w/\ forall a,a<>slot ->a<>(slot+n2w 8)%w ->memory t a=memory s a.
Proof.
intros Base Nn Blob Bytes Run;cbn zeta.
destruct(Ya5 _ _ _ _ Run)as(u&A&Rest);destruct(Ya5 _ _ _ _ Rest)as(v&B&Adv).
destruct(Ybr _ _ _ _ A)as(Lu&Gu);destruct(Ybr _ _ _ _ B)as(Lv&Gv).
set(slot:=(base+n*n2w 16)%w).
lazymatch type of A with evaluate(Store ?de _,s)=_=>assert(D:eval s de=Some(ValWord slot))by(cbn[eval OPT_MMAP];rewrite Base,Nn;change(Some(ValWord(base+(n*n2w 16+n2w 0))%w)=Some(ValWord slot));rewrite(proj1 WORD_ADD_0);reflexivity)end.
destruct(YbT _ _ _(loc "blob")_ _ D Blob A)as(_&Wa&Fa).
lazymatch type of B with evaluate(Store ?de _,u)=_=>assert(D':eval u de=Some(ValWord(slot+n2w 8)%w))by(cbn[eval OPT_MMAP];rewrite Lu,Base,Nn;change(Some(ValWord(base+(n*n2w 16+n2w 8))%w)=Some(ValWord(slot+n2w 8)%w));unfold slot;rewrite WORD_ADD_ASSOC;reflexivity)end.
assert(Bu:eval u YcVg=Some(ValWord bytes))by(rewrite(YcVr s u Lu);exact Bytes).
assert(V:eval u(Op asm.Add[YcVg;Const(n2w 1)])=Some(ValWord(bytes+n2w 1)%w))by(cbn[eval OPT_MMAP];rewrite Bu;reflexivity).
destruct(YbT _ _ _ _ _ _ D' V B)as(_&Wb&Fb).
assert(Ne:slot<>(slot+n2w 8)%w)by(intro Eq;apply(f_equal(fun x=>(x-slot)%w))in Eq;rewrite WORD_SUB_REFL,WORD_ADD_SUB2 in Eq;discriminate).
destruct(Yc5 _ _ _ _ Adv)as(val&Inc& ->);cbn[eval OPT_MMAP]in Inc;rewrite Lv,Lu,Nn in Inc;injection Inc as<-.
split;[cbn[set_var set_locals locals];rewrite Lv,Lu;reflexivity|split;[exact(eq_trans Gv Gu)|]].
split;[exact(eq_trans(Fb _ Ne)Wa)|split;[exact Wb|intros a X Y;exact(eq_trans(Fb a Y)(Fa a X))]].
Qed.
End QaOI.
Module QaOJ.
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
Import QN QT QU QQ Qbe Qaa Qda.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QQE QaOF QaOI Qad Qae QaC QaZ.
Theorem YcVu {F}(s t:state 64 F)hp base n:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "arr")base ->Ya s(strlit "n")n ->evaluate(YcVn,s)=(None,t) ->exists len next,let slot:=(base+n*n2w 16)%w in w2n hp+w2n len+8<=w2n next/\w2n next<=w2n Yy/\globals t=globals s|+ (strlit "heap_ptr",ValWord next) /\ Ya t(strlit "n")(n+n2w 1)%w/\memory t slot=Word hp/\memory t(slot+n2w 8)%w=Word(len+n2w 1)%w/\ forall a,w2n a+8<=w2n hp ->a<>slot ->a<>(slot+n2w 8)%w ->memory t a=memory s a.
Proof.
intros M H Cap Arr Nn E;rewrite(proj1 request_blob_shape)in E.
assert(Valid:exists len,eval s YcVg=Some(ValWord len)).
{ destruct(Yhn _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&u&Args&_).
change(OPT_MMAP(eval s)[Op asm.Add[YcVg;Const(n2w 8)]]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;destruct(eval s YcVg)as[[[len]| |]|]eqn:V in Args;try discriminate Args;eauto. }
destruct Valid as(len&Bytes).
assert(A:eval s YcVq=Some(ValWord(len+n2w 8)%w))by(unfold YcVq;cbn[eval OPT_MMAP];rewrite Bytes;reflexivity).
destruct(YcVf s t(strlit "blob")YcVq YcVo _ hp M H Cap A E)as(b&fin&Mb&Lb&Mem&Hb&Room&Limit&Body&Mt&Gt&Gb&Exit).
rewrite(proj2 request_blob_shape)in Body;destruct(Ya5 _ _ _ _ Body)as(u&Tag&Rest).
destruct(Ya5 _ _ _ _ Rest)as(v&Copy&Pub).
assert(Blob:Ya b(strlit "blob")hp)by(unfold Ya;rewrite Lb,FLOOKUP_UPDATE;reflexivity).
destruct(YG3(loc "blob")(loc "i")b u hp(w2n hp)1 Blob ltac:(lia)Tag)as(Lu&Gu&Bu).
assert(Bu':Ya u(strlit "blob")hp)by(unfold Ya;rewrite Lu;exact Blob).
assert(U:eval u YcVg=Some(ValWord len))by(rewrite(YcVr b u Lu),(YcVs s b hp Lb);exact Bytes).
destruct(YcVi u v hp len(YI _ _ _ _ Tag Mb)Bu' U Cap Copy)as(Small&Lv&Gv&W).
assert(Now:w2n(len+n2w 8)%w=w2n len+8)by(apply Yq;change(heapEnd+31)with 33806089735 in Small;change(dimword 64)with 18446744073709551616;lia).
assert(Bv:Ya v(strlit "blob")hp)by(unfold Ya;rewrite Lv;exact Bu').
assert(Av:Ya v(strlit "arr")base)by(unfold Ya;rewrite Lv,Lu,Lb,FLOOKUP_UPDATE;exact Arr).
assert(Nv:Ya v(strlit "n")n)by(unfold Ya;rewrite Lv,Lu,Lb,FLOOKUP_UPDATE;exact Nn).
destruct(YcVt v fin base n hp len Av Nv Bv ltac:(rewrite(YcVr u v Lv);exact U)Pub)as(Lf&Gf&C0&C8&Keep).
exists len,(Yac hp(len+n2w 8)%w);cbn zeta;split;[lia|split;[exact Limit|split;[rewrite Gt,Gf,Gv,Gu,Gb;reflexivity|split]]].
- rewrite Exit;apply YcJ;[discriminate|unfold Ya;rewrite Lf,FLOOKUP_UPDATE;reflexivity].
- split;[rewrite Mt;exact C0|split;[rewrite Mt;exact C8|intros a Low X Y;rewrite Mt,Keep by assumption;rewrite W by(left;lia);rewrite Bu by(left;lia);exact(f_equal(fun m=>m a)Mem)]].
Qed.
End QaOJ.
Module QaOK.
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
Import QN QT QU QQ Qbe Q58 Qda QbC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaOH QaOI QaC QaZ Qaj Qdb QaN Q58 Qbg.
Definition YcVv:=match YcVm with|Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq a(Seq b(Seq c(Seq d _))))))=>Seq a(Seq b(Seq c d)) |_=>Skip end.
Definition YcVw:=If(Cmp asm.NotEqual(loc "cnt")(Const(n2w 0)))YcVn Skip.
Theorem YcVx {F}(s t:state 64 F)base n:mapped s ->Ya s(strlit "arr")base ->Ya s(strlit "n")n ->evaluate(YcVm,s)=(None,t) ->exists b v:state 64 F,mapped b/\memory b=memory s/\globals b=globals s/\Ya b(strlit "arr")base/\Ya b(strlit "n")n/\ evaluate(YcVw,b)=(None,v) /\memory t=memory v/\globals t=globals v/\ (forall x,Ya v(strlit "n")x ->Ya t(strlit "n")x).
Proof.
intros M Arr Nn Run.
do 3(let x:=fresh "value" in let u:=fresh "out" in destruct(Yd3 _ _ _ _ _ _ Run)as(x&u&_&Next& ->);clear Run;rename Next into Run).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
do 4(let u:=fresh "phase" in let a:=fresh "Guard" in destruct(Ya5 _ _ _ _ Run)as(u&a&Next);clear Run;rename Next into Run).
destruct(Ya5 _ _ _ _ Run)as(v&Choose&Inc).
assert(Width:evaluate(YcVv,entry)=(None,phase2))by(unfold YcVv;repeat first[eassumption|eapply YcVd]).
pose proof(YgH no_reads Yh3 YcVv eq_refl entry phase2 None(proj1 M)Width)as Data.
destruct(Yc5 _ _ _ _ Inc)as(x&_& ->).
exists phase2,v;split;[exact(YI _ _ _ _ Width M)|split;[exact(f_equal fst Data)|split;[exact(f_equal snd Data)|split]]].
- unfold Ya;rewrite(Ybg(strlit "arr")YcVv eq_refl _ _ _ Width Logic.I);unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Arr.
- split;[unfold Ya;rewrite(Ybg(strlit "n")YcVv eq_refl _ _ _ Width Logic.I);unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nn|].
split;[exact Choose|split;[reflexivity|split;[reflexivity|]]].
intros w W;do 3(apply YcJ;[discriminate|]);apply Yat;[discriminate|exact W].
Qed.
End QaOK.
Module QON.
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
Import alignment.
Import QT QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import list.
Import QJ Qag QmQ Qav Qdc QaS ProtectedGlobal QaM.
Import extra.
Import Parameters.
Import QkH Qmo Qbq Qar QzR Qbs QG Qd4 QaKy Qfq.
Example block_index_workspace_checks:List.forallb(YaD YKl YI1)(functions guestAst)=true/\ List.forallb(YaD YKl writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YcVy {F} a b(s u:state 64 F)p:code s=Yi ->YKl(Seq a b)=false ->excludes_site YKl YI1 a=true ->YKl p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C Off A Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Rest)];[congruence|].
inversion Edge;subst;[pose proof(YaR _ _(proj1 block_index_workspace_checks)_ _ _ _ C A Rest);congruence|eauto].
Qed.
Theorem YcVz {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->YKl p=true ->reached QG.entry_call start p u ->exists out,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord out) /\ FLOOKUP(globals u)(strlit "mpt_key_scratch")=Some(ValWord out) /\ YaJ(w2n out+16)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq YgO(Seq YnI(Seq Yn3(Seq mpt_ssz_start(Seq YD5 YGr)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YcVy YgO _ entry u p(proj1 M0)eq_refl eq_refl Mark Tail)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem M0)as Ma;pose proof(Yzy entry a M0 Base Mem)as Aa.
destruct(YcVy YnI _ a u p(proj1 Ma)eq_refl eq_refl Mark T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(YcVy Yn3 _ b u p(proj1 Mb)eq_refl eq_refl Mark T2)as(c&Sponge&T3).
pose proof(YI _ _ _ _ Sponge Mb)as Mc.
destruct(YcVy mpt_ssz_start _ c u p(proj1 Mc)eq_refl eq_refl Mark T3)as(d&SSZ&T4).
pose proof(YI _ _ _ _ SSZ Mc)as Md.
destruct(YcVy YD5 _ d u p(proj1 Md)eq_refl eq_refl Mark T4)as(e&Mpt&T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check YA8 ph=true ->mapped x ->YZ x ->evaluate(ph,x)=(None,y) ->YZ y).
{ intros ph x y Q Map A Run;exact(YwS _ YK5 ph Q x y None Map A Run Logic.I). }
pose proof(Arenas YnI a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas Yn3 b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
destruct(YcIP d e hp(proj1 Md)Ptr Hi Mpt)as(out&_&Stable).
destruct(Stable YKl(proj2 block_index_workspace_checks)p u T5 Mark)as(Val&Span).
exists out;split;[|exact(conj Val Span)].
unfold YcC;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;cbn[snd].
destruct mpt_index_checks as(Closed&Safe&_).
rewrite<-(proj2(Yaf _ _ Closed _ _ _ _(proj1(YI _ _ _ _ Mpt Md))Safe T5));exact Val.
Qed.
End QON.
Module QJv.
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
Import QN QT QQ QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj QG.
Import Qha QgV QY Qkl Qkb Qab.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC Qek Qp4 Qkk Qde QrA Qth QAp QzI Qnl Qcq QaT QaB QeZ Qag Qfn Qy7 Qdq QHZ Qbm QIi QIj QIt QfX QaM QcB.
Import Qdf Qfq Qac Qdn QON Qd4.
Theorem YcW0 {F}(start s t:state 64 F)ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_state_init)s ->evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->exists key bs,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) /\ FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\w2n key+16<=w2n bs.
Proof.
intros M Base Site Run;set(root:=Yh guestFn_state_init)in*.
destruct(Yhh _ _ _ _ block_factory_position root s s t ret(reached_root _ _)Run)as(u&last&Path&At&_&Whole).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(YcVz start u YRl M Base eq_refl Visit)as(key&Startup&_&bs&H&Low&Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(YaG(Ymm(strlit "bs")80)YB7 u last ret eq_refl Whole)as(mid&Alloc&Init).
destruct(Ytu u mid _ 80 bs(proj1 Mu)H Hi eq_refl Alloc)as(_&_&_&G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(YsJ _ _ _ _ _ Path _ _ Whole)as(z&All&Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists key,bs;split;[exact Startup|];split;[|exact Low];rewrite Gl,(Yao _ _(proj1 block_pointer_after_init) (YB7,mid) (proj1(YI _ _ _ _ Alloc Mu))initialized_block_key_frame _ _ Init);exact Bs.
Qed.
End QJv.
Module QMK.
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
Import Qa6 QbW QbG Qg8 QaA Qak QQ Qdi QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw Qdf QJv Qd4.
Theorem YcW1 input ctxt s0 k st p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yev st ->reached Yev st p u ->exists key bs,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) /\ FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\w2n key+16<=w2n bs.
Proof.
intros D start Site To.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YkM _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yev<>Call(Some(None,None))(strlit "state_init")YFS)by(vm_compute;discriminate);congruence. }
destruct(YbP _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YN _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkD _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
destruct(YcW0 start _ _ _ M(Yaa _ _ _ D)E Run)as(key&bs&Key&Bs&Bound).
exists key,bs;split;[exact Key|split;[|exact Bound]].
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _(proj1(path_mapped _ _ _ _ M Site)) (proj2 block_pointer_after_init)To));exact Bs.
Qed.
End QMK.
Module QaOL.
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
Import Qbd QQ QaW QaX QG.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw Qd4 QMK Quz QaKz.
Definition YcW2(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "klen" /\ f=strlit "rlp_encode_word")|_=>false end.
Definition YcW3 f:=YP4 f&&negb(bool_decide(f=strlit "build_mpt_indexed" \/f=strlit "payload_header")).
Example index_row_after_init_checks:forallb(cut_entry Yeg YcW2 YcW3)(functions guestAst)=true/\ YfA Yeg YcW2 YcW3 QG.entry_call=true/\ YfA Yeg YcW2 YcW3 YhA=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcW4 input ctxt s0 k row:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YhA row ->exists key bs,FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) /\ FLOOKUP(globals row)(strlit "bs")=Some(ValWord bs) /\w2n key+16<=w2n bs.
Proof.
intros D start Seen;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct index_row_after_init_checks as(Closed&Init&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Init Bad Seen)as(q&st&Mark&Reach&Sub).
pose proof(Yc7 Yeg _ _ _ _(proj1 M)Reach Mark)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YcW1 input ctxt s0 k st YhA row D Reach Sub)as(key&bs&K&B&Low).
destruct(YcIS start row YhA M(Yaa _ _ _ D)eq_refl Seen)as(actual&A&Here&_).
change(FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key))in K;rewrite A in K;injection K as<-.
exists actual,bs;auto.
Qed.
End QaOL.
Module QaOM.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QT QN QKX Qa1 Qfe Qgh Qeu QaB Ql3.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.
Definition empty_digest_copy:prog 64:=panLang.Call(Some(None,None))(strlit "memcpy")[Var Local(strlit "out");Var Global(strlit "empty_trie_root");panLang.Const(n2w 32)].
Definition nonempty_root_hash:=match Yh guestFn_mpt_root with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Theorem empty_index_root_around {F}(s t:state 64 F)handle dst ret:code s=Yi ->Ya s(strlit "m")handle ->memory s handle=Word(n2w 0) ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->evaluate(Yh guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\forall a,w2n a+8<=w2n dst \/w2n dst+32<=w2n a ->memory t a=memory s a.
Proof.
intros C H Root Out Fit Eval;destruct(returned_decl _ _ _ _ _ _ _ Eval)as(v&last&Read&Tail& ->).
destruct(YcGL s v Read)as(m&old&Key&Cell& ->);unfold Ya in Key;rewrite H in Key;injection Key as<-.
rewrite Root in Cell;injection Cell as<-.
set(entry:=set_var(strlit "root")(ValWord(n2w 0))s)in*.
assert(K:Ya entry(strlit "root")(n2w 0))by(unfold Ya,entry;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
rewrite(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body eval]in Tail;rewrite K in Tail.
change(match evaluate(Seq empty_digest_copy(panLang.Return(panLang.Const(n2w 0))),entry)with|(Some _ as r,z)=>(r,z)|(None,z)=>evaluate(nonempty_root_hash,z)end=(Some(panSem.Return ret),last))in Tail.
destruct(evaluate(Seq empty_digest_copy(panLang.Return(panLang.Const(n2w 0))),entry))as[[r|]z]eqn:Done in Tail.
- injection Tail as -> <-.
destruct(YaG empty_digest_copy(panLang.Return(panLang.Const(n2w 0)))entry z ret eq_refl Done)as(u&Copy&End).
destruct(YmR u z(panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
assert(D:Ya entry(strlit "out")dst)by(unfold entry,Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Out).
pose proof(Qfe.copy_call_range entry u(Var Local(strlit "out")) (Var Global(strlit "empty_trie_root")) (panLang.Const(n2w 32))dst 32 C D eq_refl eq_refl Fit Copy)as Same.
split;[|intros a Away;apply Same;exact Away].
exact(Ql3.globals_check_sound _ YC2 empty_digest_copy eq_refl entry u None C Copy).
- rewrite(evaluate_eqn(Seq _ _))in Done;cbn[evaluate_body]in Done;rewrite fix_clock_evaluate in Done.
destruct(evaluate(empty_digest_copy,entry))as[[r|]mid];[discriminate|rewrite(evaluate_eqn(panLang.Return _))in Done;cbn[evaluate_body eval]in Done;discriminate].
Qed.
End QaOM.
Module QaON.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QT QN.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.
Import QaOM.
Definition empty_digest_copy:=QaOM.empty_digest_copy.
Definition nonempty_root_hash:=QaOM.nonempty_root_hash.
Theorem empty_index_root_around {F}(s t:state 64 F)handle dst ret:code s=Yi ->Ya s(strlit "m")handle ->memory s handle=Word(n2w 0) ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->evaluate(Yh guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\forall a,w2n a+8<=w2n dst \/w2n dst+32<=w2n a ->memory t a=memory s a.
Proof. exact(QaOM.empty_index_root_around s t handle dst ret). Qed.
Theorem YcW5 {F}(s t:state 64 F)handle dst ret:code s=Yi ->Ya s(strlit "m")handle ->memory s handle=Word(n2w 0) ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->evaluate(Yh guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\forall a,w2n a+8<=w2n dst ->memory t a=memory s a.
Proof.
intros C H R O Fit Run;destruct(empty_index_root_around s t handle dst ret C H R O Fit Run)as(G&Frame).
split;[exact G|intros a Low;apply Frame;left;exact Low].
Qed.
End QaON.
Module QaOO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QcN Qan.
Open Scope N_scope.
Section Frame.
Context(track:bool).
Definition YkA {F}(s:state 64 F)(hp:word 64):=if track then YcO s hp else True.
Lemma Y84 {F}(s t:state 64 F)(hp next:word 64):YkA s hp ->w2n hp<=w2n next ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s -> (forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YkA t next.
Proof.
unfold YkA;destruct track;[apply YqT|auto].
Qed.
End Frame.
End QaOO.
Module QaOP.
Import QaOO.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ QyY Qaa.
Import Parameters.
Import QoR QaK QgM.
Import QaX QAT QaO QbX QAr QRE QaMG QaK QyY.
Lemma YcW6(track:bool) {F}(s t:state 64 F)h hp live kinds node offsets p ret hdr:YdA s h hp live kinds ->live node -> (forall off,List.In off offsets ->off+8<=Yc6(kinds node)) ->w2n hdr<=w2n h ->(YkA track)s hdr ->evaluate(p,s)=(ret,t) ->globals t=globals s ->Ywz(YcLJ node offsets)(memory s)(memory t) ->(YkA track)t hdr.
Proof.
intros(out&dst&sec&P&O&D&Room&Low&Idx&Above&Sec&Blocks&_)In Off Le Table E G W.
specialize(Above node In);pose proof(proj1 Blocks node In)as Fit;pose proof(w2n_lt hp)as Lim.
apply((Y84 track)s t hdr hdr Table(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|].
intros a _ Bound;apply W;intros(i&Member&Eq);specialize(Off i Member).
apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia.
Qed.
Theorem YcW7(track:bool) {F}(s t:state 64 F)h hp live kinds br i child a rhs hdr:YdA s h hp live kinds ->live br ->kinds br=branch_block ->i<16 ->w2n hdr<=w2n h ->(YkA track)s hdr ->eval s a=Some(ValWord(QyY.slot_address br i)) ->eval s rhs=Some(ValWord child) ->evaluate(panLang.Store a rhs,s)=(None,t) -> (YkA track)t hdr.
Proof.
intros Pool In K I Le Table A R E.
destruct(Ybr _ _ _ _ E)as(_&G).
apply((YcW6 track)s t h hp live kinds br[32+i*8] (panLang.Store a rhs)None hdr Pool In);[|exact Le|exact Table|exact E|exact G|].
- intros off[<-|[]];rewrite K;change(32+i*8+8<=176);lia.
- destruct(YbT s t a rhs _ _ A R E)as(_&_&Away);intros addr Outside;apply Away;intro Eq;apply Outside;exists(32+i*8);split;[left;reflexivity|exact Eq].
Qed.
End QaOP.
Module QaOQ.
Import QaOO.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr QRE QaLd QaKX QaOP.
Theorem YcW8(track:bool) {F}(s t:state 64 F)h hp live kinds br v vl ptr size hdr:YdA s h hp live kinds ->live br ->kinds br=branch_block ->Ya s(strlit "br")br ->Ya s v ptr ->Ya s vl size ->w2n hdr<=w2n h ->(YkA track)s hdr ->evaluate(YcEM(strlit "br")v vl,s)=(None,t) ->(YkA track)t hdr.
Proof.
intros Pool In Kind Br V L Low Table Run;pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&Blocks&Graph&_).
destruct(Ya5 _ _ _ _ Run)as(u&A&B).
destruct(YcK1 s u t(w2n hp)kinds live br(strlit "br")v vl ptr size ltac:(pose proof(w2n_lt hp);lia)Blocks In Kind Graph Br V L A B)as(Post&G&Loc&Away).
assert(W:QaQ.Ywz(QaMG.YcLJ br[160;168])(memory s)(memory t)).
{ intros a No;apply Away;intro Eq;apply No;[exists 160|exists 168];split;try exact Eq;cbn;tauto. }
apply((YcW6 track)s t h hp live kinds br[160;168] (YcEM(strlit "br")v vl)None hdr Pool In);try assumption.
intros off[<-|[<-|[]]];rewrite Kind;cbn;lia.
Qed.
Definition YcW9 {F} := @YcW8 true F.
End QaOQ.
Module QaOR.
Import QaOO.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX Q0W Qax QAr QRE QaMJ QaKW QaKV QaML QF0 QVU QaOP.
Theorem YcWA(track:bool) {F}(start s t:state 64 F)h hp live kinds br lf k l v vl key len ptr size hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(YcEL lf k l v vl)s ->YdA s h hp live kinds ->live br ->kinds br=branch_block ->Ya s(strlit "br")br ->Ya s k key ->Ya s l len ->Ya s v ptr ->Ya s vl size ->lf<>strlit "br" ->lf<>k ->len<>n2w 0 ->YeC s h hp live kinds key len ->w2n hdr<=w2n h ->(YkA track)s hdr ->evaluate(YcEL lf k l v vl,s)=(None,t) ->(YkA track)t hdr.
Proof.
intros M B At Pool In Kind Br K L V VL FB FK Nz Buf Low Table Run.
destruct(YCz _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&ret&z&u&Args&Look&Enter&Alloc&_&Site&Write& ->).
cbn[YcEK extra.OPT_MMAP eval]in Args;rewrite K,L,V,VL in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some(List.map(fun k=>(strlit k,One))["nib";"nlen";"vptr";"vlen"],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(A:Ya en(strlit "nib")(key+n2w 1)%w/\Ya en(strlit "nlen")(len-n2w 1)%w/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;f_equal;try word_ring. }
destruct A as(Ni&Ln&Pt&Sz).
pose proof Pool as(out0&dst0&sec0&Hp0&_&_&Room0&_).
destruct(YN3 start en(Yh guestFn_node_new_leaf)M B eq_refl Enter)as(base&Ptr&_&Cap&Al);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Ptr;rewrite Hp0 in Ptr;injection Ptr as<-.
assert(Sc:YAw(List.map strlit["nib";"nlen";"vptr";"vlen"])en)by(intros q[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
pose proof(Y5G en z hp ret(YN _ _(proj1 M)_ _ Enter)Hp0 Cap Sc Alloc)as(_&_&_&Gl&Away).
assert(Tz:(YkA track)z hdr).
{ apply((Y84 track)en z hdr hdr Table(N.le_refl _));[rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Alloc))|intros a _ Bound;apply Away;left;lia]. }
destruct(YcLO start en z h hp live kinds _ _ ptr size ret M B Enter Pool(YcLT s h hp live kinds key len Nz Buf)Ni Ln Pt Sz Alloc)as(-> &New&Keep).
lazymatch type of Write with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Keys:Ya after lf hp/\Ya after(strlit "br")br/\Ya after k key).
{ unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence. }
destruct Keys as(Leaf&N&Key).
destruct(Keep key len Buf)as((Alt&_) &_);destruct Alt as[Bad|(Fit&Bytes)];[contradiction|].
assert(Pos:0<w2n len)by(destruct(N.eq_dec(w2n len)0)as[Z|];[exfalso;apply Nz;rewrite<-(n2w_w2n len),Z;reflexivity|lia]).
specialize(Bytes 0 Pos);rewrite(proj1 WORD_ADD_0)in Bytes.
destruct(Ybp6 after key Bytes)as(i&I&Byte).
pose proof(YcEI after _ _ br key i N Key Byte)as Addr.
pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_& (FitOld&_) &_).
assert(Old:forall n,live n ->Ygy kinds hp leaf_block n=kinds n).
{ intros n H;unfold Ygy;destruct(decide _)as[->|];[|reflexivity];specialize(FitOld _ H);destruct(kinds hp);cbn in FitOld;lia. }
exact((YcW7 track)after u h(Yac hp(n2w 64))(fun x=>live x \/x=hp)(Ygy kinds hp leaf_block)br i hp _(Var Local lf)hdr New(or_introl In) (eq_trans(Old br In)Kind)I Low Tz Addr Leaf Write).
Qed.
End QaOR.
Module QaOS.
Import QaOO.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgX QgM.
Import QaX QAT QbX Q0W QAr QRE QdS QaMJ QaKY QLW QaB QaKa QaOR QaOQ QaMN.
Lemma YcWB(track:bool) {F}(start s t:state 64 F)h hp live kinds br lf k l v vl hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(YZx lf k l v vl)s ->YdA s h hp live kinds ->live br ->kinds br=branch_block ->Ya s(strlit "br")br ->lf<>strlit "br" ->lf<>k ->YcLW s h hp live kinds k l v vl ->w2n hdr<=w2n h ->(YkA track)s hdr ->evaluate(YZx lf k l v vl,s)=(None,t) ->(YkA track)t hdr.
Proof.
intros M B Site P In Kind Br FB FK(key&len&ptr&size&K&L&V&VL&Buf)Low Table Run.
pose proof(branch_guard s l len(n2w 0)L)as G;unfold YZx in Site,Run.
destruct(bool_decide(len=n2w 0))eqn:Z.
- rewrite(Yrw _ _ _ _ G)in Run;exact((YcW8 track)s t h hp live kinds br v vl ptr size hdr P In Kind Br V VL Low Table Run).
- rewrite(Ynk _ _ _ _ G)in Run;pose proof(reached_child _ _ _ _ _ _ Site(branch_run _ _ _ _ _ G))as Side.
eapply((YcWA track)start s t h hp live kinds br lf k l v vl key len ptr size hdr);try eassumption.
intro E;assert(T:bool_decide(len=n2w 0)=true)by(apply bool_decide_spec;exact E);congruence.
Qed.
Theorem YcWC(track:bool) {F}(start s t:state 64 F)h hp live kinds ret hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start split_body s ->YdA s h hp live kinds ->YcLW s h hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1") ->YcLW s h hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2") ->w2n hdr<=w2n h ->(YkA track)s hdr ->evaluate(split_body,s)=(Some(panSem.Return ret),t) -> (YkA track)t hdr.
Proof.
intros M B At Pool First Second Low Table Run.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&val&z&u&Args&Look&Enter&Alloc&_&Site&Tail& ->).
assert(D:FLOOKUP Yi(strlit "node_new_branch")=Some([],(Yh guestFn_node_new_branch,One)))by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "node_new_branch")vs=Some(pc,(ls,rt)))in Look.
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof Pool as(out&dst&sec&H0&_&_&Room&_).
destruct(YN3 start en(Yh guestFn_node_new_branch)M B eq_refl Enter)as(base&Ptr&_&Cap&Al);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Ptr;rewrite H0 in Ptr;injection Ptr as<-.
destruct(YaGj en z hp val(YN _ _(proj1 M)_ _ Enter)H0 Cap Al Alloc)as(_&_&_&Gl&Away).
assert(Tz:(YkA track)z hdr).
{ apply((Y84 track)en z hdr hdr Table(N.le_refl _));[rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Alloc))|intros a _ Bound;apply Away;left;lia]. }
destruct(YcLN start en z h hp live kinds val M B Enter Pool Alloc)as(-> &New&Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Loc:forall name w,name<>strlit "br" ->Ya s name w ->Ya entry name w).
{ intros name w Ne W;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Br:Ya entry(strlit "br")hp)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(one:=YZx(strlit "lf1")(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
set(two:=YZx(strlit "lf2")(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
change(evaluate(Seq one(Seq two(panLang.Return(Var Local(strlit "br")))),entry)=(Some(panSem.Return ret),u))in Tail.
change(reached QG.entry_call start(Seq one(Seq two(panLang.Return(Var Local(strlit "br")))))entry)in Site.
destruct(YaG one _ entry u ret eq_refl Tail)as(x&A&T1).
destruct(YaG two _ x u ret eq_refl T1)as(y&B2&End).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as At1.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ A))as Rest.
pose proof(reached_child _ _ _ _ _ _ Rest(seq_left_run _ _ _))as At2.
set(h0:=Yac hp(n2w 176));set(live0:=fun n=>live n \/n=hp);set(ks0:=Ygy kinds hp branch_block).
assert(R:live0 hp)by(right;reflexivity).
assert(T:ks0 hp=branch_block)by(unfold ks0,Ygy;destruct(decide _);congruence).
assert(F1:YcLW entry h h0 live0 ks0(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ eapply YcLY;[exact First| |exact Keep];intros name w[<-|[<-|[<-|[<-|[]]]]];apply Loc;discriminate. }
assert(F2:YcLW entry h h0 live0 ks0(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ eapply YcLY;[exact Second| |exact Keep];intros name w[<-|[<-|[<-|[<-|[]]]]];apply Loc;discriminate. }
pose proof((YcWB track)start entry x h h0 live0 ks0 hp _ _ _ _ _ hdr M B At1 New R T Br ltac:(discriminate)ltac:(discriminate)F1 Low Tz A)as Tx.
destruct(YcLX start entry x h h0 live0 ks0 hp _ _ _ _ _ M B At1 New R T Br ltac:(discriminate)ltac:(discriminate)F1 A)as(h1&live1&ks1&P1&R1&T1' &L1&Old1&Keep1).
assert(Bx:Ya x(strlit "br")hp)by(unfold Ya;rewrite L1;exact Br).
assert(X2:YcLW x h h1 live1 ks1(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ eapply YcLY;[exact F2| |exact Keep1];intros name w _ W;unfold Ya;rewrite L1;exact W. }
pose proof((YcWB track)start x y h h1 live1 ks1 hp _ _ _ _ _ hdr M B At2 P1 R1 T1' Bx ltac:(discriminate)ltac:(discriminate)X2 Low Tx B2)as Ty.
destruct(YcLX start x y h h1 live1 ks1 hp _ _ _ _ _ M B At2 P1 R1 T1' Bx ltac:(discriminate)ltac:(discriminate)X2 B2)as(h2&live2&ks2&P2&R2&T2&L2&Old2&Keep2).
assert(By:Ya y(strlit "br")hp)by(unfold Ya;rewrite L2;exact Bx).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite By in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate].
exact Ty.
Qed.
End QaOS.
Module QaOT.
Import QaOO.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qr9.
Import Parameters.
Import Qr9 QoR QgM.
Import QaX QAT QbX Q0W Qax QAr QRE QaLb QaLa Qa7R Qgh.
Theorem YcWD(track:bool) {F}(start s t:state 64 F)h hp live kinds nib len child ret hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_ext)s ->YdA s h hp live kinds ->YeC s h hp live kinds nib len ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")len ->Ya s(strlit "child")child ->YfX live child ->w2n hdr<=w2n h ->(YkA track)s hdr ->evaluate(Yh guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->(YkA track)t hdr.
Proof.
intros M B Site Pool(Data&Low)Ni Ln Ch Valid Le Table Run.
pose proof Pool as(out&dst&sec&Hp&_&_&Room&_&_&_&_&Blocks&Graph&_).
destruct(YN3 start s(Yh guestFn_node_new_ext)M B eq_refl Site)as(base&Ptr&_&Cap&_);rewrite Hp in Ptr;injection Ptr as<-.
pose proof(YN _ _(proj1 M)_ _ Site)as C.
assert(Sc:YAw(List.map strlit["nib";"nlen";"child"])s)by(intros k[<-|[<-|[<-|[]]]];eexists;eassumption).
pose proof(YaAN s t hp ret C Hp Cap Sc Run)as Fresh.
destruct Fresh as(_&_&_&Gl&Away).
apply((Y84 track)s t hdr hdr Table(N.le_refl _));[rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Run))|intros a _ Bound;apply Away;left;lia].
Qed.
Definition YcWE {F} := @YcWD true F.
Theorem YcWF(track:bool) {F}(start s t:state 64 F)h hp live kinds x y z nib len child ret hdr:let args:=[x;y;z]in let call:=panLang.Call None(strlit "node_new_ext")args in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start call s ->YdA s h hp live kinds ->YeC s h hp live kinds nib len ->YfX live child ->eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->eval s z=Some(ValWord child) ->w2n hdr<=w2n h ->(YkA track)s hdr ->evaluate(call,s)=(Some(panSem.Return ret),t) ->(YkA track)t hdr.
Proof.
intros args call M B At Pool Buf Valid X Y Z Le Table E.
destruct(YcJx s t _ args ret E)as(vs&pc&ls&rt&u&A&L&Run&MG).
assert(Tick:clock s<>0).
{ intro Zero;unfold call in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,Zero in E;discriminate. }
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;tauto]. }
assert(End:(YkA track)u hdr ->(YkA track)t hdr).
{ intro H;unfold call in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L in E.
destruct(clock s=?0)eqn:Z0;[discriminate|];rewrite fix_clock_evaluate,Run in E;destruct(negb _)in E;[discriminate|];injection E as<-;exact H. }
unfold args in A;cbn[extra.OPT_MMAP]in A;rewrite X,Y,Z in A;injection A as<-.
assert(D:FLOOKUP Yi(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YN _ _(proj1 M)_ _ At),D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(N:Ya entry(strlit "nib")nib/\Ya entry(strlit "nlen")len/\Ya entry(strlit "child")child).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct N as(N&Len&Ch).
apply End;exact((YcWD track)start entry u h hp live kinds nib len child ret hdr M B Site Pool Buf N Len Ch Valid Le Table Run).
Qed.
Theorem YcWG(track:bool) {F}(start s t:state 64 F)h hp live kinds nib pl child ret hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y0h s ->YdA s h hp live kinds ->YeC s h hp live kinds nib pl ->YfX live child ->Ya s(strlit "ek")nib ->Ya s(strlit "pl")pl ->Ya s(strlit "br")child ->w2n hdr<=w2n h ->(YkA track)s hdr ->evaluate(Y0h,s)=(Some(panSem.Return ret),t) ->(YkA track)t hdr.
Proof.
intros M B At Pool Buf Valid X Y Z Le Table E.
let p:=eval hnf in Y0h in lazymatch p with Seq(If ?g ?c panLang.Skip)?k=>set(guard:=g);set(call:=c);set(last:=k)end.
change(evaluate(Seq(If guard call panLang.Skip)last,s)=(Some(panSem.Return ret),t))in E.
assert(Direct:evaluate(last,s)=(Some(panSem.Return ret),t) ->(YkA track)t hdr).
{ intro R;destruct(YmR s t(Var Local(strlit "br"))child ret Z R)as(-> & ->);exact Table. }
pose proof E as Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Choice;cbn[evaluate_body]in Choice.
destruct(eval s guard)as[[[w]| |]|]eqn:G;try discriminate Choice.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run(If guard call panLang.Skip)last s))as AtIf.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run guard call panLang.Skip s w G))as Side.
destruct(negb _)eqn:Sel in Choice,Side.
- destruct(Yb9O s t guard(strlit "node_new_ext")_ last ret E)as[Tail|R];[|now apply Direct].
eapply((YcWF track)start s t h hp live kinds _ _ _ nib pl child ret hdr M B Side Pool Buf Valid X Y Z Le Table Tail).
- rewrite(evaluate_eqn panLang.Skip)in Choice;exact(Direct Choice).
Qed.
End QaOT.
Module QaOU.
Import QaOO.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr QRE QLW QaKa QaMN QaLc QaLb Qdd QaMP QaOS QaOT.
Theorem YcWH(track:bool) {F}(start s t:state 64 F)h hp live kinds ek el rk rl pl ptr size ret hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJz s ->YdA s h hp live kinds ->YeC s h hp live kinds ek el ->YeC s h hp live kinds rk rl ->Ya s(strlit "ek")ek ->Ya s(strlit "el")el ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->w2n pl<=w2n el ->w2n pl<=w2n rl ->w2n hdr<=w2n h ->(YkA track)s hdr ->evaluate(YcJz,s)=(Some(panSem.Return ret),t) ->(YkA track)t hdr.
Proof.
intros M B At Pool Old Incoming Ek El Rk Rl Pl V VL B1 B2 Low Table E.
let p:=eval hnf in YcJz in lazymatch p with DecCall _ _ _ ?args _=>set(es:=args)end.
change(evaluate(DecCall(strlit "br")One(strlit "_create_branch_from_two_leaves")es Y0h,s)=(Some(panSem.Return ret),t))in E.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&u&Args&Look&Enter&Run&_&Site&End& ->).
let a:=eval hnf in es in lazymatch a with[?k;?l;?v;?vl;?k2;?l2;?v2;?vl2]=>change(extra.OPT_MMAP(eval s)[k;l;v;vl;k2;l2;v2;vl2]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;destruct(eval s v)as[vp|]eqn:P;[|repeat destruct(eval s _)in Args;discriminate Args];destruct(eval s vl)as[vn|]eqn:Sz;[|repeat destruct(eval s _)in Args;discriminate Args]end.
destruct(YgT _ _ _ P)as(oldp& ->);destruct(YgT _ _ _ Sz)as(oldsz& ->).
cbn[eval extra.OPT_MMAP]in Args;rewrite Ek,El,Rk,Rl,Pl,V,VL in Args.
change(Some[ValWord(ek+(pl+n2w 0))%w;ValWord(el-pl)%w;ValWord oldp;ValWord oldsz;ValWord(rk+(pl+n2w 0))%w;ValWord(rl-pl)%w;ValWord ptr;ValWord size]=Some vs)in Args;rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "_create_branch_from_two_leaves")=Some(List.map(fun k=>(strlit k,One))["k1";"l1";"v1";"vl1";"k2";"l2";"v2";"vl2"],(split_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(F1:YcLW en h hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ exists(ek+pl)%w,(el-pl)%w,oldp,oldsz;unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(YcLe s h hp live kinds ek el pl Old B1)]]]]. }
assert(F2:YcLW en h hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ exists(rk+pl)%w,(rl-pl)%w,ptr,size;unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(YcLe s h hp live kinds rk rl pl Incoming B2)]]]]. }
pose proof((YcWC track)start en z h hp live kinds val hdr M B Enter Pool F1 F2 Low Table Run)as Tz.
destruct(YcLZ start en z h hp live kinds val M B Enter Pool F1 F2 Run)as(-> &next&more&ks&Post&Live&_&_&Keep).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Loc:Ya after(strlit "ek")ek/\Ya after(strlit "pl")pl/\Ya after(strlit "br")hp).
{ unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as(X&Y&Z).
exact((YcWG track)start after u h next more ks ek pl hp ret hdr M B Site Post(Keep ek pl(YcLd s h hp live kinds ek el pl Old B1)) (or_intror Live)X Y Z Low Tz End).
Qed.
End QaOU.
Module QaOV.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaC QgS QQe.
Import lemmas.
Import Quu Qs0 QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgX QaC QgS QgM.
Import QaX QAT QbX QAr QRE QaMR QcN QF0 QQe Qa6H QaO.
Definition YcWI {F}(u:state 64 F)(parent key level len:word 64):=Ya u YbB parent/\Ya u(strlit "key")key/\Ya u(strlit "level")level/\Ya u(strlit "klen")len.
Theorem YcWJ {F}{origin:prog 64}(start s t:state 64 F)h hp live kinds hdr node seg sl key level len parent:code start=Yi ->reached origin start YcEn s ->YdA s h hp live kinds ->YcO s hdr ->Ya s(strlit "node")node ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->Ya s YbB parent ->evaluate(YcEn,s)=(None,t) -> (Ya t(strlit "res")node/\memory t=memory s/\globals t=globals s/\YdA t h hp live kinds/\YcO t hdr/\ forall k w,k<>strlit "res" ->k<>strlit "pl" ->Ya s k w ->Ya t k w) \/ (w2n sl<=w2n(len-level)%w/\exists u z,reached origin start(YuC true)u/\ YdA u h hp live kinds/\YcO u hdr/\Ya u(strlit "node")node/\ YcWI u parent key level len/\evaluate(YuC true,u)=(None,z) /\t=YcX s z(strlit "pl")).
Proof.
intros C At Pool Table N S L K Lv Len Top E.
destruct(YCz _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&mid&last&Args&Look&Enter&Run&_&Site&Arm& ->).
pose proof(YN _ _ C _ _ At)as Cs;rewrite Cs in Look.
pose proof(YPG(strlit "common_prefix_length")eq_refl vs pc ls rt Look(set_locals ls(dec_clock s))mid _ Cs Run)as Obs.
pose proof(YHU _ _ _ _ _ _ _ E)as Tick.
assert(Call:QJ.entry_call s(strlit "common_prefix_length")Yb1P pc ls rt).
{ exists vs;split;[exact Args|split;[rewrite Cs;exact Look|exact Tick]]. }
destruct(Yb1Q s mid pc ls rt val seg sl key level len Cs S L K Lv Len Call Run)as(pl& -> &Bsl&Blen).
lazymatch type of Arm with evaluate(_,?x)=_=>set(u:=x)in*end.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&BE&_).
destruct(YSo s u h hp live kinds(f_equal fst Obs)(f_equal snd Obs)D BE)as(P&_).
assert(T:YcO u hdr).
{ apply(YqT s u hdr hdr Table(N.le_refl _));[change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite(f_equal snd Obs:globals mid=globals s);reflexivity|exact D|intros a _ _;change(memory mid a=memory s a);rewrite(f_equal fst Obs:memory mid=memory s);reflexivity]. }
assert(Guard:eval u YcEl=Some(ValWord(if w2n pl<?w2n sl then n2w 1 else n2w 0))).
{ unfold u,YcEl;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;change(Some(ValWord(if(pl<+sl)%w then n2w 1 else n2w 0))=Some(ValWord(if w2n pl<?w2n sl then(n2w 1:word 64)else n2w 0)));rewrite word_lo_w2n;reflexivity. }
unfold YcEm in Arm,Site;destruct(w2n pl<?w2n sl)eqn:Side.
- rewrite(Yrw _ _ _ _ Guard)in Arm.
assert(Nu:Ya u(strlit "node")node)by exact N.
rewrite(YMR _ _ _ _ _ Nu Arm);left.
split;[apply YcJ;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|].
split;[exact(f_equal fst Obs)|split;[exact(f_equal snd Obs)|split;[exact(P Pool)|split;[exact T|]]]].
intros k w Nr Npl H;apply YcJ;[congruence|];unfold u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- rewrite(Ynk _ _ _ _ Guard)in Arm;right;apply N.ltb_ge in Side.
split;[lia|exists u,last;split;[eapply reached_child;[exact Site|exact(branch_run _ _ _ _ _ Guard)]|]].
split;[exact(P Pool)|split;[exact T|split;[exact N|split;[exact(conj Top(conj K(conj Lv Len)))|auto]]]].
Qed.
End QaOV.
Module QaOW.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaC Qk6 QgS QQe.
Import lemmas.
Import Quu QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgX QaC QgS QgM.
Import QSg QaX QAT QbX QAr QRE QcN QaOV.
Definition ext_delete_arm:=match YcHE with If _ _(If _ arm _) =>arm|_=>panLang.Skip end.
Theorem YcWK {F}{origin:prog 64}(start s t:state 64 F)h hp live kinds hdr node seg sl key level len parent:code start=Yi ->reached origin start ext_delete_arm s ->YdA s h hp live kinds ->YcO s hdr ->Ya s(strlit "node")node ->memory s(node+n2w 32)%w=Word seg ->memory s(node+n2w 40)%w=Word sl ->Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->Ya s YbB parent ->evaluate(ext_delete_arm,s)=(None,t) -> (Ya t(strlit "res")node/\YdA t h hp live kinds/\YcO t hdr/\ (forall k w,List.In k[strlit "go";strlit "top"] ->Ya s k w ->Ya t k w)) \/ (w2n sl<=w2n(len-level)%w/\exists u z,reached origin start(YuC true)u/\ YdA u h hp live kinds/\YcO u hdr/\Ya u(strlit "node")node/\YcWI u parent key level len/\evaluate(YuC true,u)=(None,z)).
Proof.
intros C At Pool Tab Nd Seg Sl K Lv Len Top E.
destruct(YwI _ _ _ _ _ _ _ _ At E)as(v&z&Read&At1&R1& ->).
pose proof(YxK s node 32 seg v Nd Seg Read)as ->.
set(a:=set_var(strlit "seg")(ValWord seg)s)in*.
assert(Na:Ya a(strlit "node")node)by exact Nd.
destruct(YwI _ _ _ _ _ _ _ _ At1 R1)as(v&mid&Read2&Site&Run& ->).
pose proof(YxK a node 40 sl v Na Sl Read2)as ->.
lazymatch type of Run with evaluate(_,?x)=_=>set(en:=x)in*end.
change(reached origin start YcEn en)in Site.
assert(S:Ya en(strlit "seg")seg/\Ya en(strlit "sl")sl/\Ya en(strlit "node")node/\Ya en(strlit "key")key/\Ya en(strlit "level")level/\Ya en(strlit "klen")len).
{ unfold en,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct S as(S&L&N&X&Y&Z).
destruct(YcWJ start en mid h hp live kinds hdr node seg sl key level len parent C Site Pool Tab N S L X Y Z Top Run)as[(R&_&_&P&T&Keep)|(Fit&u&last&A&P&T&N' &Cursor&Call&_)].
- left;split;[repeat(apply YcJ;[discriminate|]);exact R|split;[exact P|split;[exact T|]]].
intros k w[<-|[<-|[]]]W;repeat(apply YcJ;[discriminate|]);apply Keep;[discriminate|discriminate|exact W|discriminate|discriminate|exact W].
- right;split;[exact Fit|exists u,last;auto 8].
Qed.
End QaOW.
Module QaOX.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Quu QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QcN QQ QbX QaT.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QcN QRE Quu QB3.
Definition YcWL:=match Yh guestFn_node_hash with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Theorem YcWM {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node ret:mapped start ->reached root start(Yh guestFn_node_hash)s ->YdA s h hp live kinds ->live node ->Ya s(strlit "node")node ->YcO s hdr -> (forall u,reached root start YcWL u ->memory u(node+n2w 24)%w=Word(n2w 0) ->Ya u(strlit "node")node ->YdA u h hp live kinds ->YcO u hdr ->forall fin,evaluate(YcWL,u)=(Some(panSem.Return ret),fin) ->YcO fin hdr) ->evaluate(Yh guestFn_node_hash,s)=(Some(panSem.Return ret),t) ->YcO t hdr.
Proof.
intros M At P In Nd T Cold E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&last&Read&_&Site&Run& ->).
destruct(memory s(node+n2w 24)%w)as[cached]eqn:Cell;pose proof(YxK s node 24 cached v Nd Cell Read)as ->.
lazymatch type of Run with evaluate(Seq ?p ?q,?st)=_=>set(en:=st)in*;set(test:=p)in*end.
assert(K:Ya en(strlit "cached")cached)by reflexivity.
destruct(decide(cached=n2w 0))as[->|Nonzero].
- assert(Skip:evaluate(test,en)=(None,en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
assert(Next:reached root start YcWL en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
change(YcO last hdr);apply(Cold en Next Cell);[unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd|exact P|exact T|exact Run].
- assert(Bd:bool_decide(cached=n2w 0)=false)by(destruct(bool_decide _)eqn:V;[apply bool_decide_spec in V;contradiction|reflexivity]).
assert(Done:evaluate(test,en)=(Some(panSem.Return(ValWord cached)),empty_locals en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;cbn[ValWord asm.word_cmp];rewrite Bd;cbn;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Done in Run;injection Run as _<-;exact T.
Qed.
End QaOX.
Module QaOY.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qam.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR Qan QcB QaQ.
Import Parameters.
Import QoR QaK QgM.
Import QaX QAT QaO QcN Qan Qam QbX QaY Qgh QaT.
Import SourceSemantics.
Import Qgh QaB.
Local Opaque guestAst Yi evaluate.
Import QaOX QAr.
Import QVE QaM ProtectedGlobal Qa4 QaY QaK.
Definition publish_root_digest:=match YcWL with DecCall _ _ _ _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Theorem YcWN {F}(s t:state 64 F)hdr node dst len ret:code s=Yi ->Yb5 s YcZ YcY YG ->Ya s(strlit "node")node ->Ya s(strlit "h")dst ->eval s(RField 1(Var Local(strlit "r")))=Some(ValWord len) ->w2n hdr<=w2n(node+n2w 24)%w ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->YcO s hdr ->evaluate(publish_root_digest,s)=(Some(panSem.Return ret),t) ->ret=ValWord dst/\memory t(node+n2w 24)%w=Word dst/\YcO t hdr.
Proof.
intros C(St&Pad&As&Ap&Rs&Rp)Node Dst Len Low Base Fit T E.
change(evaluate(Seq(discard "keccak256"[RField 0(Var Local(strlit "r"));RField 1(Var Local(strlit "r"));Var Local(strlit "h")]) (Seq(panLang.Store(increment(strlit "node")(n2w 24))(Var Local(strlit "h")))(panLang.Return(Var Local(strlit "h")))),s)=(Some(panSem.Return ret),t))in E.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(YaG p q _ _ _ eq_refl E)as(u&Hash&Tail)end.
pose proof(Yil _ _ _ _ Hash)as Lu.
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Lu;exact Node).
assert(Du:Ya u(strlit "h")dst)by(unfold Ya;rewrite Lu;exact Dst).
destruct(Yc4 _ _ _ _ _ _ Tail)as(v&Store&Done).
destruct(YbT u v _(Var Local(strlit "h"))_ dst(Ybj u _ _ _ Nu)Du Store)as(_&W&Away).
destruct(Ybr _ _ _ _ Store)as(Lv&Gv).
assert(Dv:eval v(Var Local(strlit "h"))=Some(ValWord dst))by(cbn[eval];rewrite Lv;exact Du).
destruct(YmR v t _ _ _ Dv Done)as[-> ->].
split;[reflexivity|split;[exact W|]].
apply(YqT s v hdr hdr T(N.le_refl _)).
- rewrite Gv;exact(YbU(strlit "bs")_(@YbM F _ 6) (discard "keccak256"[RField 0(Var Local(strlit "r"));RField 1(Var Local(strlit "r"));Var Local(strlit "h")])eq_refl s u None C Hash).
- rewrite(proj1(evaluate_invariants _ _ _ _ Store));exact(proj1(evaluate_invariants _ _ _ _ Hash)).
- intros a S H;rewrite Away by(intro Eq;subst a;lia).
exact(Ybnh s u(RField 0(Var Local(strlit "r")))(RField 1(Var Local(strlit "r")))(Var Local(strlit "h"))_ _ dst len a C St Pad Dst Len As Ap ltac:(lia)ltac:(lia)ltac:(lia)Fit Hash).
Qed.
End QaOY.
Module QaOZ.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qfe.
Import Parameters.
Import QoR QgM.
Import QaX QAT QcN QQ QbX Qgh QaT.
Import SourceSemantics.
Import Qfe Qeu Qgh QaB Ql3.
Local Opaque guestAst Yi evaluate.
Import QLW QaON QaOX QRE QAr.
Definition YcWO {F} (root:prog 64)(start:state 64 F)h hdr:=forall s t hp live kinds node ret,reached root start YcWL s ->YdA s h hp live kinds ->live node ->Ya s(strlit "node")node ->memory s(node+n2w 24)%w=Word(n2w 0) ->YcO s hdr ->evaluate(YcWL,s)=(Some(panSem.Return ret),t) ->YcO t hdr.
Theorem YcWP {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node dst ret:mapped start ->YcWO root start h hdr ->reached root start nonempty_root_hash s ->YdA s h hp live kinds ->live node ->Ya s(strlit "root")node ->Ya s(strlit "out")dst ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->YcO s hdr ->evaluate(nonempty_root_hash,s)=(Some(panSem.Return ret),t) ->YcO t hdr.
Proof.
intros M Cold At Pool In R Out Low Fit T E.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&last&Args&Look&Enter&Run&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite R in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "node_hash")=Some([(strlit "node",One)],(Yh guestFn_node_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(N:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Tz:YcO z hdr).
{ apply(YcWM root start en z h hp live kinds hdr node val M Enter Pool In N T);[intros u Hit Cell Nu Pu Tu fin X;exact(Cold u fin hp live kinds node val Hit Pu In Nu Cell Tu X)|exact Run]. }
lazymatch type of Tail with evaluate(Seq ?copy ?p,?st)=_=>set(after:=st)in*;destruct(YaG copy p after last ret eq_refl Tail)as(u&Copy&Return)end.
destruct(YmR u last(panLang.Const(n2w 0))(n2w 0)ret eq_refl Return)as(-> & ->).
assert(O:Ya after(strlit "out")dst)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
pose proof(YN _ _(proj1 M)_ _ Site)as C.
pose proof(Qfe.copy_call_range after u(Var Local(strlit "out"))(Var Local(strlit "h"))(panLang.Const(n2w 32))dst 32 C O eq_refl eq_refl Fit Copy)as Away.
apply(YqT after u hdr hdr Tz(N.le_refl _));[|exact(proj1(evaluate_invariants _ _ _ _ Copy))|intros a _ B;apply Away;left;lia].
lazymatch type of Copy with evaluate(?call,_)=_=>rewrite(Ql3.globals_check_sound _ YC2 call eq_refl after u None C Copy);reflexivity end.
Qed.
End QaOZ.
Module QaOa.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR Qan QcB QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT Qax QcN Qan QbX QaT.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QaOX QAr Qbt Qae Qax QaOY.
Definition allocate_root_digest:=match YcWL with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Theorem YcWQ {F}(s t:state 64 F)hdr node hp ptr len ret:code s=Yi ->Yb5 s YcZ YcY YG ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "node")node ->FLOOKUP(locals s)(strlit "r")=Some(panSem.RStruct[ValWord ptr;ValWord len]) ->w2n hdr<=w2n(node+n2w 24)%w ->w2n hdr<=w2n hp ->YcO s hdr ->evaluate(allocate_root_digest,s)=(Some(panSem.Return ret),t) ->YcO t hdr.
Proof.
intros C(St&Pad&As&Ap&Rs&Rp)Hp Bound Node Pair Low Base T E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&rv&z&fin& [= <-] &L&Alloc&Tail& ->).
change(lookup_code(code s)(strlit "alloc")[ValWord(n2w 32)]=Some(pc,(ls,rt)))in L;rewrite C in L.
destruct(Yed _ _ _ _ _ _ _ _ Yey L)as(arg& [= <-] &A& ->).
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ Alloc))as Dz.
destruct(Yd8(set_locals ls(dec_clock s))z _ _ C A Alloc)as(p&Gp&Room&Limit& -> &Mem&Glob).
change(Yn s p)in Gp;unfold Yn in Gp,Hp;rewrite Hp in Gp;injection Gp as<-.
specialize(Room Bound);change(w2n hp+32<=w2n(Yac hp(n2w 32)))in Room.
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Scratch:Yb5 en YcZ YcY YG).
{ split;[change(FLOOKUP(globals z)(strlit "keccak_st")=Some(ValWord YcZ));rewrite Glob,FLOOKUP_UPDATE;exact St|split;[change(FLOOKUP(globals z)(strlit "keccak_pad")=Some(ValWord YcY));rewrite Glob,FLOOKUP_UPDATE;exact Pad|auto]]. }
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
assert(Len:eval en(RField 1(Var Local(strlit "r")))=Some(ValWord len))by(unfold en;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE,Pair;reflexivity).
assert(Tab:YcO en hdr).
{ apply(YqT s en hdr hdr T(N.le_refl _));[change(FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite Glob,FLOOKUP_UPDATE;reflexivity|exact Dz|intros a _ _;change(memory z a=memory s a);rewrite Mem;reflexivity]. }
destruct(YcWN en fin hdr node hp len ret(eq_trans Cz C)Scratch Nd eq_refl Len Low Base ltac:(pose proof(w2n_lt Yy);lia)Tab Tail)as(_&_&Fini);exact Fini.
Qed.
End QaOa.
Module QaOb.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Quu QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QQ QbX QaT.
Import SourceSemantics.
Import QaB.
Local Opaque guestAst Yi evaluate.
Import QB3 QAr Qak Qpy Qdd Qa83 QZH Qdi QaA.
Lemma return_pair_words {F}(s t:state 64 F)(x y:exp 64)ret: (forall v,eval s x=Some v ->exists w,v=ValWord w) -> (forall v,eval s y=Some v ->exists w,v=ValWord w) ->evaluate(panLang.Return(panLang.RStruct[x;y]),s)=(Some(panSem.Return ret),t) ->exists a b,ret=panSem.RStruct[ValWord a;ValWord b] /\t=empty_locals s.
Proof.
intros X Y;rewrite evaluate_eqn;cbn[evaluate_body eval extra.OPT_MMAP].
destruct(eval s x)as[v|]eqn:A;[|discriminate];destruct(eval s y)as[w|]eqn:B;[|discriminate].
destruct(X _ eq_refl)as(a& ->);destruct(Y _ eq_refl)as(b& ->);intros[= <- <-];exists a,b;auto.
Qed.
Theorem YcWR {F} (root:prog 64)(start s t:state 64 F)node ret:mapped start ->reached root start(Yh guestFn_node_rlp)s ->Ya s(strlit "node")node ->evaluate(Yh guestFn_node_rlp,s)=(Some(panSem.Return ret),t) ->exists ptr len,ret=panSem.RStruct[ValWord ptr;ValWord len] /\ ((memory t=memory s/\globals t=globals s/\memaddrs t=memaddrs s) \/exists en z rv,reached root start(Yh guestFn__node_rlp_fill)en/\Ya en(strlit "node")node/\ en=set_locals(locals en)(dec_clock s) /\memory en(node+n2w 8)%w=Word(n2w 0) /\ evaluate(Yh guestFn__node_rlp_fill,en)=(Some(panSem.Return rv),z) /\ memory t=memory z/\globals t=globals z/\memaddrs t=memaddrs z).
Proof.
intros M At Nd E;pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&last&Read&_&Site&Run& ->).
destruct(memory s(node+n2w 8)%w)as[cached]eqn:Cell;pose proof(YxK s node 8 cached v Nd Cell Read)as ->.
lazymatch type of Run with evaluate(Seq(If ?g ?early _) ?later,?st)=_=>set(entry:=st)in*;destruct(Y95 entry last g early later ret eq_refl Run)as(w&G&More)end.
assert(K:Ya entry(strlit "cached")cached)by reflexivity.
cbn[eval]in G;rewrite K in G;cbn[ValWord asm.word_cmp]in G;destruct(bool_decide(cached=n2w 0))eqn:Eq;injection G as<-.
2:{ destruct(return_pair_words entry last(Var Local(strlit "cached"))(Yi3 16)ret ltac:(intros v B;cbn[eval]in B;rewrite K in B;injection B as<-;eauto) (YgT entry _)More)as(a&b& -> & ->);exists a,b;split;[reflexivity|left;auto]. }
apply bool_decide_spec in Eq;subst cached.
lazymatch type of More with context[evaluate(Seq ?test(Seq ?call ?end_),_)]=>change(evaluate(Seq test(Seq call end_),entry)=(Some(panSem.Return ret),last))in More;destruct(YaG test _ entry last ret eq_refl More)as(u&Test&More2);assert(Same:u=entry)by(exact(YIy _ _ entry u C Test));subst u;destruct(YaG call end_ entry last ret eq_refl More2)as(mid&Fill&End)end.
destruct(YbP _ _ _ _ _ Fill Logic.I)as(args&pc&ls&sh&rv&z&Args&Look&Body&_& ->).
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
cbn[extra.OPT_MMAP eval]in Args;rewrite N in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "_node_rlp_fill")=Some([(strlit "node",One)],(Yh guestFn__node_rlp_fill,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Site with reached _ _(Seq ?test _)_=>assert(Skip:evaluate(test,entry)=(None,entry))by(rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity)end.
assert(Path:reached root start(Yh guestFn__node_rlp_fill)(set_locals ls(dec_clock entry))).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[exact Site|apply seq_right_run;exact Skip]|apply seq_right_run;exact Test]|apply seq_left_run]|].
apply called_run with(rt:=sh);exists[ValWord node];split;[cbn[extra.OPT_MMAP eval];rewrite N;reflexivity|];split;[exact Look|exact(YkD _ _ _ _ Fill)]. }
unfold lookup_code in Look;change(code entry)with(code s)in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
destruct(return_pair_words _ last(Yi3 8)(Yi3 16)ret(YgT _ _)(YgT _ _)End)as(a&b& -> & ->).
exists a,b;split;[reflexivity|right];eexists _,z,rv;split;[exact Path|];repeat first[exact Body|exact Cell|split|reflexivity].
Qed.
End QaOb.
Module QaOc.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR Qan QcB QaQ Qaa.
Import Parameters.
Import QoR QgM.
Import QaX QAT QcN Qan QQ QbX QaT.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QRE QAr Qae QaOZ QaOa QLW.
Definition YcWS {F} (root:prog 64)(start:state 64 F)h hdr:=forall s t hp live kinds node ret,reached root start(Yh guestFn_node_rlp)s ->YdA s h hp live kinds ->live node ->Ya s(strlit "node")node ->YcO s hdr ->evaluate(Yh guestFn_node_rlp,s)=(Some(panSem.Return ret),t) ->exists ptr len next,ret=panSem.RStruct[ValWord ptr;ValWord len] /\Yn t next/\ w2n hdr<=w2n next/\w2n next<=w2n Yy/\Yb5 t YcZ YcY YG/\YcO t hdr.
Theorem YcWT {F} (root:prog 64)(start:state 64 F)h hdr:mapped start ->w2n hdr<=w2n h ->YcWS root start h hdr ->YcWO root start h hdr.
Proof.
intros M Low Enc s t hp live kinds node ret At Pool In Nd Cell T E.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&last&Args&Look&Enter&Run&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nd in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "node_rlp")=Some([(strlit "node",One)],(Yh guestFn_node_rlp,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(N:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Enc en z hp live kinds node val Enter Pool In N T Run)as(ptr&len&next& -> &Hp&Base&Cap&Scratch&Tab).
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Na:Ya after(strlit "node")node)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(Addr:w2n hdr<=w2n(node+n2w 24)%w).
{ destruct Pool as(out&dst&sec&_&_&_&_&_&_&High&_&Blocks&_).
specialize(High node In).
destruct Blocks as(Bounds&_);specialize(Bounds node In).
rewrite Yq;[lia|].
destruct(kinds node);cbn in Bounds;pose proof(w2n_lt hp);lia. }
exact(YcWQ after last hdr node next ptr len ret(YN _ _(proj1 M)_ _ Site)Scratch Hp Cap Na eq_refl Addr Base Tab Tail).
Qed.
End QaOc.
Module QaOd.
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
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QaL1.
Definition index_root_tail:=match YcIW with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
End QaOd.
Module QaOe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM Qwt Qav Qbs Qan QmQ QcB Qmo QG Qlc Qaq.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qaq Qav.
Import alignment.
Import Qu3 Qan QmQ QaS QcB Qqp Qfd Qlc.
Definition YcWU(p:prog 64):=match p with Dec k One(panLang.Load One _)_=>bool_decide(k=strlit "cached")|_=>false end.
Lemma YcWV:forallb(YaD YcWU YL6)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YcWW:forallb(YaD YcWU Qlc.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YcWX {F} a b(s dest:state 64 F)p:code s=Yi ->excludes_site YcWU YL6 a=true ->YcWU p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya3 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaR _ _ YcWV _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem YcWY {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->YcWU p=true ->reached QG.entry_call s p u ->YaJ(w2n YG)(globals u) /\Yb5 u YcZ YcY YG.
Proof.
intros M Base Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YcWX YgO _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YcWX YnI _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YcWX Yn3 _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
pose proof(Ybxj entry a b c M Base Mem Sha Sponge)as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed&Early&Marks&Pure).
split;[|exact(YbLQ entry a b c M Base Mem Sha Sponge p u T3)].
refine(Yom YGs c(w2n YG)Cc _ YcWU YcWW Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(YaR _ _ Closed _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Ex.
Qed.
End QaOe.
Module QaOf.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR Qan QcB QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QcN Qan QQ QbX QaT.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QRE QAr Qae Qpy QZH QaOb QaOc.
Definition YcWZ {F}(s:state 64 F)hdr:=exists hp,Yn s hp/\w2n hdr<=w2n hp/\w2n hp<=w2n Yy/\ Yb5 s YcZ YcY YG/\YcO s hdr.
Lemma YcWa {F}(s t:state 64 F)hdr:memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->YcWZ s hdr ->YcWZ t hdr.
Proof.
intros Mem Gl Dom(hp&Hp&Low&Fit&Scr&Tab);exists hp;split;[unfold Yn;rewrite Gl;exact Hp|split;[exact Low|split;[exact Fit|split]]].
- unfold Yb5 in*;rewrite Gl;exact Scr.
- apply(YqT s t hdr hdr Tab(N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity].
Qed.
Theorem YcWb {F} (root:prog 64)(start:state 64 F)h hdr:mapped start ->w2n hdr<=w2n h -> (forall s hp live kinds,reached root start(Yh guestFn_node_rlp)s ->YdA s h hp live kinds ->w2n hp<=w2n Yy/\Yb5 s YcZ YcY YG) -> (forall en z hp live kinds node rv,reached root start(Yh guestFn__node_rlp_fill)en ->YdA en h hp live kinds ->live node ->Ya en(strlit "node")node ->memory en(node+n2w 8)%w=Word(n2w 0) ->YcWZ en hdr ->evaluate(Yh guestFn__node_rlp_fill,en)=(Some(panSem.Return rv),z) ->YcWZ z hdr) ->YcWS root start h hdr.
Proof.
intros M Low Init Fill s t hp live kinds node ret At Pool In Nd T E.
destruct(YcWR root start s t node ret M At Nd E)as(ptr&len& -> &Arms).
assert(Initial:YcWZ s hdr).
{ destruct(Init s hp live kinds At Pool)as(Cap&Scratch);destruct Pool as(o&d&sec&Hp&_&_&Floor&_).
exists hp;repeat first[assumption|split|lia]. }
assert(Result:YcWZ t hdr).
{ destruct Arms as[(Mem&Gl&Dom)|(en&z&rv&Ent&N&Same&Miss&Run&Mem&Gl&Dom)].
- exact(YcWa s t hdr Mem Gl Dom Initial).
- apply(YcWa z t hdr Mem Gl Dom);apply(Fill en z hp live kinds node rv Ent);[rewrite Same;exact Pool|exact In|exact N|exact Miss|rewrite Same;exact Initial|exact Run]. }
destruct Result as(next&Facts);exists ptr,len,next;auto.
Qed.
End QaOf.
Module QaOg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ QKX.
Import Parameters.
Import QoR QgX QgM.
Import QaX QAT QcN QQ QbX QaT.
Import SourceSemantics.
Import QKX.
Local Opaque guestAst Yi evaluate.
Import QaON QaOZ QWU QRE QB3.
Theorem YcWc {F} (origin:prog 64)(start s t:state 64 F)h hdr dst ret:mapped start ->YcWO origin start h hdr ->reached origin start(Yh guestFn_mpt_root)s ->Y98 s h ->Ya s(strlit "m")h ->Ya s(strlit "out")dst ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->YcO s hdr ->evaluate(Yh guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->YcO t hdr.
Proof.
intros M Cold At(hp&out&scratch&root&sec&live&kinds&Hp&Hs&K&Room&Lo&Kl&High& (Cell&Secure) &Blocks&Graph&Valid&Paths&Height)H O Low Fit T E.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(decide(root=n2w 0))as[->|Nz].
- destruct(YcW5 s t h dst ret C H Cell O Fit E)as(G&Before).
apply(YqT s t hdr hdr T(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|intros;apply Before;lia].
- destruct Valid as[Z|In];[contradiction|].
assert(Pool:YdA s h hp live kinds)by(exists out,scratch,sec;repeat first[assumption|split]).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&last&Read&_&Site&Run& ->).
destruct(YcGL s v Read)as(m&old&Key&Stored& ->);unfold Ya in Key;rewrite H in Key;injection Key as<-;rewrite Cell in Stored;injection Stored as<-.
set(en:=set_var(strlit "root")(ValWord root)s)in*.
assert(R:Ya en(strlit "root")root)by reflexivity.
lazymatch type of Run with evaluate(Seq ?p ?q,_)=_=>set(test:=p)in*end.
pose proof(branch_guard en _ root(n2w 0)R)as G;destruct(bool_decide(root=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|].
assert(Skip:evaluate(test,en)=(None,en))by(unfold test;rewrite(Ynk _ _ _ _ G);rewrite evaluate_eqn;reflexivity).
assert(Next:reached origin start nonempty_root_hash en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
exact(YcWP origin start en last h hp live kinds hdr root dst ret M Cold Next Pool In R O Low Fit T Run).
Qed.
End QaOg.
Module QaOh.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qax Qak Qad Qwp Qae QQ QJ QbX Qex Qgh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import QaOd QaON QaL3 Quz Qa1 QpL QaA QaB QaQ.
Local Opaque evaluate Yi.
Theorem YcWd {F}(s t:state 64 F)mark dst ret:mapped s ->Yn s mark ->w2n mark<=w2n Yy ->Ya s(strlit "n")(n2w 0) ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->evaluate(Yh guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->Yn t mark/\(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ forall a,w2n a+8<=w2n mark ->w2n a+8<=w2n dst ->memory t a=memory s a.
Proof.
intros M Hp Cap Zero Dest Fit Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(av&pc&ls&rt&v&z&last&_&Look&Get&Tail& ->).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)YPK Look)as ->.
destruct(YmR(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))mark v Hp Get)as(-> & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ybd _ _ _ _ _ _ _ _ Tail)as(vs&b&ps&sh&h&fin&end_& [= <-] &L&New&Body& ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yh guestFn_mpt_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code en)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L];injection L as<- <- <-.
lazymatch type of New with evaluate(_,?st)=_=>set(inside:=st)in*end.
assert(R:Ya inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:Ya inside(strlit "secured")(n2w 0))by reflexivity.
destruct(YcGH inside fin mark _ _ h(proj1 M)Hp Cap R S New)as((-> &Room&Limit&G&Keep) &Handle).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&final& [= <-] &Phase& ->).
lazymatch type of Phase with evaluate(_,?st)=_=>set(head:=st)in*end.
change(evaluate(Seq YtR index_root_tail,head)=(Some(panSem.Return ret),final))in Phase.
assert(I:Ya head(strlit "i")(n2w 0))by reflexivity.
assert(N:Ya head(strlit "n")(n2w 0))by(unfold head,en,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;exact Zero).
assert(Skip:evaluate(YtR,head)=(None,head)).
{ change(evaluate(While(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))YhA,head)=(None,head)).
rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite I,N;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in Phase;cbn[evaluate_body]in Phase;rewrite fix_clock_evaluate,Skip in Phase.
destruct(YaG(panLang.Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "m");Var Local(strlit "out")])_ head final ret eq_refl Phase)as(after&Root&Rest).
assert(Mh:Ya head(strlit "m")mark)by(unfold head,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Dh:Ya head(strlit "out")dst)by(unfold head,en,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;exact Dest).
destruct(YbP _ _ _ _ _ Root Logic.I)as(args&root&rs&shape&value&mid&A&Find&Call&_& ->).
cbn[OPT_MMAP eval]in A;rewrite Mh,Dh in A;injection A as<-.
assert(C:code head=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New)(proj1 M)).
assert(Decl:FLOOKUP Yi(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(Yh guestFn_mpt_root,One)))by(vm_compute;reflexivity).
unfold lookup_code in Find;rewrite C,Decl in Find;destruct(_&&_)%bool in Find;[|discriminate Find];injection Find as<- <- <-.
lazymatch type of Call with evaluate(_,?st)=_=>set(root_entry:=st)in*end.
destruct(YcW5 root_entry mid mark dst value C eq_refl(proj1 Handle)eq_refl Fit Call)as(Gl&Before).
destruct(YaG(panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])_ _ final ret eq_refl Rest)as(released&Release&End).
assert(Mark:Ya(set_locals(locals head)mid)(strlit "mark")mark)by(unfold head,en,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YbVx(set_locals(locals head)mid)released mark(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Mark Release)as(_&Mem&Gr).
destruct(YmR released final(panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
split;[change(FLOOKUP(globals released)(strlit "heap_ptr")=Some(ValWord mark));rewrite Gr,FLOOKUP_UPDATE;reflexivity|split].
- intros k Ne;change(FLOOKUP(globals released)k=FLOOKUP(globals s)k);rewrite Gr,FLOOKUP_UPDATE;destruct(decide(strlit "heap_ptr"=k))eqn:SameKey;[congruence|].
change(FLOOKUP(globals mid)k=FLOOKUP(globals s)k);rewrite Gl;change(FLOOKUP(globals fin)k=FLOOKUP(globals s)k);rewrite G,FLOOKUP_UPDATE,SameKey;reflexivity.
- intros a Old Low;change(memory released a=memory s a);rewrite Mem;change(memory mid a=memory s a);rewrite Before by exact Low;apply Keep;left;lia.
Qed.
End QaOh.
Module QaOi.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QcN QQ QbX Qgh QaT.
Import SourceSemantics.
Import Qgh QaB.
Local Opaque guestAst Yi evaluate.
Import QaOZ QWU QaOg Qdi QpL QaA QaOd Qak.
Theorem YcWe {F} (origin:prog 64)(start s t:state 64 F)h hdr dst mark ret:mapped start ->YcWO origin start h hdr ->reached origin start index_root_tail s ->Y98 s h ->Ya s(strlit "m")h ->Ya s(strlit "out")dst ->Ya s(strlit "mark")mark ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->YcO s hdr ->evaluate(index_root_tail,s)=(Some(panSem.Return ret),t) ->YcO t hdr.
Proof.
intros M Cold At Graph Mh Dh Mark Low Fit T E.
destruct(YaG(panLang.Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "m");Var Local(strlit "out")])_ s t ret eq_refl E)as(after&Root&Rest).
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YbP _ _ _ _ _ Root Logic.I)as(args&root&rs&shape&value&mid&A&Find&Call&_& ->).
cbn[OPT_MMAP eval]in A;rewrite Mh,Dh in A;injection A as<-.
assert(Decl:FLOOKUP Yi(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(Yh guestFn_mpt_root,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Decl Find)as ->.
assert(Entry:reached origin start(Yh guestFn_mpt_root)(set_locals rs(dec_clock s))).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_left_run]|].
apply called_run with(rt:=shape);exists[ValWord h;ValWord dst];split;[cbn[OPT_MMAP eval];rewrite Mh,Dh;reflexivity|];split;[exact Find|exact(YkD _ _ _ _ Root)]. }
unfold lookup_code in Find;rewrite C,Decl in Find;destruct(_&&_)%bool in Find;[|discriminate Find];injection Find as<- <-.
pose proof(YcWc origin start _ mid h hdr dst value M Cold Entry Graph eq_refl eq_refl Low Fit T Call)as Tmid.
destruct(YaG(panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])_ _ t ret eq_refl Rest)as(released&Release&End).
destruct(YbVx(set_locals(locals s)mid)released mark(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Mark Release)as(_&Mem&Gr).
destruct(YmR released t(panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
apply(YqT(set_locals(locals s)mid)released hdr hdr Tmid(N.le_refl _));[rewrite Gr,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Release))|intros;rewrite Mem;reflexivity].
Qed.
End QaOi.
Module QaOj.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QY QcN QQ QbX QaT Qac.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QRE QAr Qpy QZH QaOc QaOd QaOe QaOf QaOi QWU QgV QY.
Definition YcWf {F}(start:state 64 F)h hdr(en:state 64 F):=forall z hp live kinds node rv,reached QG.entry_call start(Yh guestFn__node_rlp_fill)en ->YdA en h hp live kinds ->live node ->Ya en(strlit "node")node ->memory en(node+n2w 8)%w=Word(n2w 0) ->YcWZ en hdr ->evaluate(Yh guestFn__node_rlp_fill,en)=(Some(panSem.Return rv),z) ->YcWZ z hdr.
Theorem YcWg {F}(start s t:state 64 F)h hdr dst mark ret lower:mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h -> (forall en,lower<=clock en ->YcWf start h hdr en) ->reached QG.entry_call start index_root_tail s ->Y98 s h ->Ya s(strlit "m")h ->Ya s(strlit "out")dst ->Ya s(strlit "mark")mark ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->YcO s hdr ->evaluate(index_root_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YcO t hdr.
Proof.
intros M Base Low Fill At Graph H O Mark D Fit T E Time.
pose proof(path_mapped _ _ _ _ M At)as Ms.
apply(YcWe index_root_tail s s t h hdr dst mark ret Ms);try assumption;[|apply reached_root].
apply(YcWT index_root_tail s h hdr Ms Low).
apply(YcWb index_root_tail s h hdr Ms Low).
- intros u hp live kinds P(o&d&sec&Ptr&Rest).
destruct(YcWY start u(Yh guestFn_node_rlp)M Base eq_refl(reached_trans _ _ _ _ _ _ At P))as((next&Hp&_&Cap) &Scr).
rewrite Ptr in Hp;injection Hp as<-;auto.
- intros en z hp live kinds node rv Site Pool Member N Miss Layout Run.
pose proof(Yxt _ _ _ _ Site)as Bound;rewrite E in Bound;cbn[snd]in Bound.
exact(Fill en ltac:(lia)z hp live kinds node rv(reached_trans _ _ _ _ _ _ At Site)Pool Member N Miss Layout Run).
Qed.
End QaOj.
Module QaOk.
Import alignment.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qwp Qaa QaS.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX Qwp QaS QgM.
Import asm.
Import QAT QaX QZH QaQ QAr QaL9 QFS QWU QaS Qgh.
Theorem YcWh {F}(s t:state 64 F)h dst w ret:code s=Yi ->Y98 s h ->YaJ(w2n dst+16)(globals s) ->FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) ->Ya s(strlit "dst")dst ->Ya s(strlit "w")w ->evaluate(Y01,s)=(Some(panSem.Return ret),t) ->Y98 t h.
Proof.
intros C(hp&out&d&root&sec&live&kinds&Ptr&Hash&Key&Room&Low&IndexLow&NodeLow&Handle&Blocks&Graph&Valid&Paths&AboveKeys) (hp2&P2&_&Hi)Dst D W E;rewrite Ptr in P2;injection P2 as<-;rewrite Dst in Key;injection Key as<-.
pose proof(w2n_lt hp)as Limit;destruct(YbEM s t dst w ret C D W ltac:(lia)E)as(k&B&_&G&Outside).
destruct(YcKe s t(w2n h+16)(w2n hp)kinds live Y01(Some(panSem.Return ret))ltac:(lia)Blocks NodeLow Paths AboveKeys E ltac:(intros a La;apply Outside;right;lia))as(New&AboveNew).
exists hp,out,dst,root,sec,live,kinds;rewrite G;split;[exact Ptr|split;[exact Hash|split;[exact Dst|split;[exact Room|split;[exact Low|split;[exact IndexLow|split;[exact NodeLow|]]]]]]].
split;[eapply(holds_local(YcGF h root sec));[|exact Handle];intros a[->| ->];apply Outside;right;[lia|rewrite Yq by lia;lia]|split;[exact Blocks|split;[|exact(conj Valid(conj New AboveNew))]]].
eapply(holds_local(Ylx kinds live));[|exact Graph].
intros a(n&In&Edge);pose proof(proj1 Blocks n In)as Fit;pose proof(NodeLow n In)as Above.
destruct(YcIu(kinds n)n a ltac:(lia)Edge)as(Lo&_);apply Outside;right;lia.
Qed.
End QaOk.
Module QaOl.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX Quz QFS QaL3 QaKz QWU QaOk.
Lemma YcWi {F}(start row st:state 64 F)h i:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YhA row ->Ya row(strlit "m")h ->Ya row(strlit "i")i ->Y98 row h ->follows_route[binding_tail;seq_first]YhA row indexed_set_call st ->Ya st(strlit "m")h/\Y98 st h.
Proof.
intros M B Seen H Ix Own(b&en& [= <-] &Bind&b2&en2& [= <-] &SeqEdge&_& <-).
pose proof(YN _ _(proj1 M)_ _ Seen)as C.
inversion SeqEdge;subst;destruct(Ymq _ _ _ _ _ _ _ _ _ _ index_encoder_path C Bind)as(pc&ls&rt&val&z& (vs&Args&Look&_) &Run& ->).
destruct(YcIS start row YhA M B eq_refl Seen)as(dst&_&Key&Floor).
cbn[OPT_MMAP eval]in Args;rewrite Key,Ix in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Y01,One)))by(vm_compute;reflexivity).
change(lookup_code(code row)(strlit "rlp_encode_word")[ValWord dst;ValWord i]=Some(pc,(ls,rt)))in Look.
unfold lookup_code in Look;rewrite C,Decl in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as Pc Ls Rt;subst pc ls rt.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(D:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:Ya entry(strlit "w")i)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H|exact(YcWh entry z h dst i val C Own Floor Key D W Run)].
Qed.
End QaOl.
Module QaOm.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qaa.
Import Parameters.
Import QoR QgM.
Import QaX QAT Quz QFS QaL3 QcN QaOL QQ QbX Qgh QZ QaT Qah.
Import SourceSemantics.
Lemma block_table_storage_frame {F}(s t:state 64 F)(hp next owner:word 64):YcO s hp ->w2n hp<=w2n next ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner) ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s -> (forall a,w2n owner<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YcO t next.
Proof.
intros(bs&tab&B& (D&Slot) &Low&Gap&Fit&Empty)Grow Owner G Dom Mem;rewrite B in Owner;injection Owner as<-.
exists bs,tab;split;[rewrite G;exact B|split;[split;[rewrite Dom;exact D|unfold Yl;rewrite Mem;[exact Slot|rewrite Yq by(pose proof(w2n_lt hp);lia);lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]|]].
split;[exact Low|split;[exact Gap|split;[lia|]]];apply(bounded_empty_read_frame s t hp next bs tab Empty Grow Dom).
intros off Small;unfold Yl;rewrite Mem;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
Qed.
Local Opaque guestAst Yi evaluate.
Theorem YcWj input ctxt s0 k row st hdr i:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YhA row ->Ya row(strlit "i")i ->YcO row hdr ->follows_route[binding_tail;seq_first]YhA row indexed_set_call st ->YcO st hdr.
Proof.
intros D start Seen Ix Own(b&en& [= <-] &Bind&b2&en2& [= <-] &SeqEdge&_& <-).
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ Seen)as C.
inversion SeqEdge;subst;destruct(Ymq _ _ _ _ _ _ _ _ _ _ index_encoder_path C Bind)as(pc&ls&rt&val&z& (vs&Args&Look&_) &Run& ->).
destruct(YcW4 input ctxt s0 k row D Seen)as(dst&bs&Key&Bs&Low).
cbn[OPT_MMAP eval]in Args;rewrite Key,Ix in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Y01,One)))by(vm_compute;reflexivity).
change(lookup_code(code row)(strlit "rlp_encode_word")[ValWord dst;ValWord i]=Some(pc,(ls,rt)))in Look.
unfold lookup_code in Look;rewrite C,Decl in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as Pc Ls Rt;subst pc ls rt.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(D0:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:Ya entry(strlit "w")i)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbEM entry z dst i val C D0 W ltac:(pose proof(w2n_lt bs);lia)Run)as(n&Limit&_&G&Mem).
apply(block_table_storage_frame row _ hdr hdr bs Own(N.le_refl _)Bs).
- change(FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals row)(strlit "bs"));rewrite G;reflexivity.
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros a High _;apply Mem;right;lia.
Qed.
End QaOm.
Module QaOn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QvA QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QvA QAr.
Import alignment.
Import Qa6P.
Lemma YcWk {F}(s:state 64 F)h k a b c d ls rt:code s=Yi ->Ya s k h ->QJ.entry_call s(strlit "mpt_set")[Var Local k;a;b;c;d]setter_body ls rt ->Ya(set_locals ls(dec_clock s))(strlit "m")h.
Proof.
intros C H(vs&Args&Look&_);cbn[OPT_MMAP]in Args;change(eval s(Var Local k))with(FLOOKUP(locals s)k)in Args.
rewrite H in Args;destruct(eval s a),(eval s b),(eval s c),(eval s d);try discriminate Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,Yb27 in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End QaOn.
Module QaOo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR Qpt.
Import Parameters.
Import QoR QvA Qpt QaQ.
Import Parameters.
Import Qpt QoR QgM.
Import QaX QAT QbX QvA Q0k QgM QdH QaM3 QcN.
Lemma YcWl {F}(s t:state 64 F)hdr:mapped s ->Ya s(strlit "root")(n2w 0) ->YcO s hdr ->evaluate(YzH,s)=(None,t) ->YcO t hdr/\Ya t(strlit "root")(n2w 0).
Proof.
intros M Old Table E;destruct(YqI _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
change(OPT_MMAP(eval s)Y49=Some vs)in Args;unfold Y49 in Args.
lazymatch type of Args with OPT_MMAP _[?r;?a;?b;?c]=_=>cbn[OPT_MMAP]in Args;change(eval s r)with(FLOOKUP(locals s)(strlit "root"))in Args;rewrite Old in Args;destruct(eval s a),(eval s b),(eval s c);try discriminate Args;injection Args as<- end.
unfold lookup_code in Look;rewrite(proj1 M),delete_wrapper_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")(n2w 0))by(unfold entry,Ya;cbn[YPB set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcKn entry z v(proj1 M)N Run)as(-> &Mem&G).
split;[|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
apply(YqT s _ hdr hdr Table(N.le_refl _)).
- exact(G(strlit "bs")ltac:(discriminate)).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros a _ _;change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
Lemma YcWm {F}(s t:state 64 F)hdr handle newroot ret:Ya s(strlit "m")handle ->Ya s(strlit "root")newroot ->w2n hdr<=w2n handle ->YcO s hdr ->evaluate(YcIn,s)=(Some(panSem.Return ret),t) ->YcO t hdr.
Proof.
intros H R Low Table E;destruct(YcIo s t handle newroot ret H R E)as(G&_&Mem).
apply(YqT s t hdr hdr Table(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|].
intros a _ Bound;rewrite Mem;destruct(decide(a=handle));[subst a;lia|reflexivity].
Qed.
End QaOo.
Module QaOp.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ QaS.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX Qax QgM QcN QaS.
Theorem YcWn {F}(s t:state 64 F)hdr dst args:code s=Yi ->YaJ(w2n hdr)(globals s) ->YcO s hdr ->evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")args,s)=(None,t) ->exists r,Ya t dst r/\YcO t hdr.
Proof.
intros C(hp&Ptr&Floor&Cap)Table E;destruct(YqI _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Leaf& ->).
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look.
destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
apply Bool.andb_true_iff in Sh as[_ Types];apply bool_decide_spec in Types.
repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;subst;clear H|H:list.LIST_REL _[]_|- _=>inversion H;subst;clear H end.
repeat match goal with H:snd _=shape_of _|- _=>cbn[snd]in H end.
repeat match goal with S:One=shape_of ?val|- _=>let w:=fresh "word" in destruct(YfI val(eq_sym S))as(w& ->);clear S end.
lazymatch type of Leaf with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Sc:forall k,List.In k(List.map strlit["nib";"nlen";"vptr";"vlen"]) ->exists w,Ya entry k w).
{ intros k[<-|[<-|[<-|[<-|[]]]]];unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;eexists;reflexivity. }
destruct(Y5G entry z hp v C Ptr Cap ltac:(intros k In;destruct(Sc k In)as[w H];exists(Word w);exact H)Leaf)as(-> &_&_&G&Mem).
exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
apply(YqT s _ hdr hdr Table(N.le_refl _)).
- change(FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(proj1(evaluate_invariants _ _ _ _ Leaf)).
- intros a _ Bound;apply Mem;left;lia.
Qed.
End QaOp.
Module QaOq.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaN QaC Qk6 QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ QaS.
Import Parameters.
Import QoR QgX QaC QaN QgM.
Import QaX QAT QaO QbX QgM QaFj Qa6F QgX Qns Qnm QdH QoM QbC Qaj Qdb QcN QaS QaOp.
Definition YcWo {F}(t:state 64 F)h:=exists r,Ya t(strlit "result")r/\YcO t h/\inactive(strlit "go")t.
Lemma YcWp {F}(s t:state 64 F)h r:code s=Yi ->Ya s(strlit "slot")(n2w 0) ->Ya s(strlit "r")r ->YcO s h ->inactive(strlit "go")s ->evaluate(YUl,s)=(None,t) ->YcWo t h.
Proof.
intros C Slot R Ready Z E;rewrite insertion_tail_shape in E;destruct(Ya5 _ _ _ _ E)as(u&Write&Rotate).
unfold Y02 in Write;pose proof(branch_guard s _(n2w 0)(n2w 0)Slot)as G.
rewrite(Yrw _ _ _ _ G)in Write;rewrite(YMR _ _ _ _ _ R Write)in Rotate.
lazymatch type of Rotate with evaluate(_,?entry)=_=>set(en:=entry)in*end.
pose proof(YgH no_reads(@Yh3 F)Y6w eq_refl en t None C Rotate)as Obs.
exists r;split;[unfold Ya;rewrite(Ybg(strlit "result")Y6w eq_refl _ _ _ Rotate I);unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[apply(YqT en t h h Ready(N.le_refl _));[rewrite(f_equal snd Obs:globals t=globals en);reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Rotate))|intros;rewrite(f_equal fst Obs:memory t=memory en);reflexivity]|].
unfold inactive,Ya;rewrite(Ybg(strlit "go")Y6w eq_refl _ _ _ Rotate I);unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Z.
Qed.
Definition YcWq {F}(start:state 64 F)h p:=forall s t,reached QG.entry_call start p s ->Ya s(strlit "node")(n2w 0) ->Ya s(strlit "slot")(n2w 0) ->YaJ(w2n h)(globals s) ->YcO s h ->evaluate(p,s)=(None,t) ->YcWo t h.
Lemma YcWr {F}(start:state 64 F)h k sh e p:k<>strlit "node" ->k<>strlit "slot" ->k<>strlit "go" ->k<>strlit "result" ->YcWq start h p ->YcWq start h(Dec k sh e p).
Proof.
intros N S G R Next s t At Node Slot Credit Own E;destruct(YwI _ _ _ _ _ _ _ _ At E)as(v&z&_&Site&Run& ->).
destruct(Next _ _ Site ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)Credit Own Run)as(r&Res&Ready&Off).
exists r;split;[now apply YcJ|split;[exact Ready|apply YcJ;assumption]].
Qed.
Theorem YcWs {F}(start:state 64 F)h:mapped start ->base_addr start=n2w sourceBase ->YcWq start h Ydi.
Proof.
intros M B;unfold Ydi,outer_step;cbn[first_loop Yh guestFn__mpt_insert_node body].
do 4(apply YcWr;[discriminate|discriminate|discriminate|discriminate|]).
intros s t Site Node Slot Credit Own E;destruct(Ya5 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya5 _ _ _ _ Rest)as(last&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as ChoSite.
destruct(Yc5 _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Nd:Ya en(strlit "node")(n2w 0))by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
pose proof(branch_guard en _(n2w 0)(n2w 0)Nd)as Test;rewrite(Yrw _ _ _ _ Test)in Choice.
pose proof(reached_child _ _ _ _ _ _ ChoSite(branch_run _ _ _ en _ Test))as Leaf.
destruct(YcWn en last h(strlit "r")_(YN _ _(proj1 M)_ _ Leaf)Credit Own Choice)as(r&R&Ready).
pose proof(evaluate_code_invariant _ _ _ _ Choice)as Code.
apply(YcWp last t h r);[rewrite Code;exact(YN _ _(proj1 M)_ _ Leaf)| |exact R|exact Ready| |exact Tail].
- unfold Ya;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(Ybg(strlit "slot")p eq_refl _ _ _ Choice I)end;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Slot.
- unfold inactive,Ya;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(Ybg(strlit "go")p eq_refl _ _ _ Choice I)end;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QaOq.
Module QaOr.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qd0 QoR Qjb.
Import Parameters.
Import QoR QaQ QaS.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QgM Qns QdH QoM Qa6Q Qd0 Qa1 Qgh QaOq QcN QaS.
Lemma YcWt {F}(start s t:state 64 F)h:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(While Yd1 Ydi)s ->Ya s(strlit "node")(n2w 0) ->Ya s(strlit "slot")(n2w 0) ->Ya s(strlit "go")(n2w 1) ->YaJ(w2n h)(globals s) ->YcO s h ->evaluate(While Yd1 Ydi,s)=(None,t) ->YcWo t h.
Proof.
intros M B At Nd Slot Go Credit Own E;assert(G:eval s Yd1=Some(ValWord(n2w 1)))by(cbn[Yd1 Yvt eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(Ydi,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfU Ydi eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start Ydi(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(YcWs start h M B(dec_clock s)u Site Nd Slot Credit Own Row)as(r&R&Ready&Off).
assert(Stop:eval u Yd1=Some(ValWord(n2w 0)))by(unfold inactive,Ya in Off;cbn[Yd1 Yvt eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as<-;exists r;auto.
Qed.
Theorem YcWu {F}(start s t:state 64 F)h ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__mpt_insert_node)s ->Ya s(strlit "node")(n2w 0) ->YaJ(w2n h)(globals s) ->YcO s h ->evaluate(Yh guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\YcO t h.
Proof.
intros M B At Nd Credit Own Run;rewrite insertion_prologue_checked in Run,At;unfold Yb2B,Yb2A in Run,At.
do 3(lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_=>let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&Read&BodyRun& ->);injection Read as<-;pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl))as Next;clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
unfold Yb29 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While Yd1 Ydi,entry))as[[o|]u]eqn:Loop.
- injection Run as ->_;exact(False_rect _(YfU(While Yd1 Ydi)eq_refl _ _ _ Loop)).
- pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Site.
assert(N:Ya entry(strlit "node")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd).
destruct(YcWt start entry u h M B Site N ltac:(reflexivity)ltac:(reflexivity)Credit Own Loop)as(r&R&Ready&Off).
destruct(YmR u _(Var Local(strlit "result"))r ret R Run)as(-> & ->);exists r;auto.
Qed.
End QaOr.
Module QaOs.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ QaS.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QR5 QgM QdH QaL8 QaOr QcN QaS.
Lemma YcWv {F}(start s t:state 64 F)hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ys5 s ->Ya s(strlit "root")(n2w 0) ->YaJ(w2n hdr)(globals s) ->YcO s hdr ->evaluate(Ys5,s)=(None,t) ->exists r,Ya t(strlit "root")r/\YcO t hdr.
Proof.
intros M B Site Old Credit Table E;destruct(YqI _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Site|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YB6;exact E]]]. }
assert(D:FLOOKUP Yi(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP]in Args;change(eval s(Var Local(strlit "root")))with(FLOOKUP(locals s)(strlit "root"))in Args;rewrite Old in Args.
repeat match type of Args with context[eval s ?e]=>destruct(eval s e)eqn:?;try discriminate Args end;injection Args as<-.
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ Site),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")(n2w 0))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcWu start entry z hdr v M B Visit N Credit Table Run)as(r& -> &Kept).
exists r;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Kept].
Qed.
End QaOs.
Module QaOt.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX QbN QPA QOx Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QvA QMe QaQ QaS QKX.
Import Parameters.
Import Qwi QoR QgM.
Import QaX QAT QbX QvA QaS Qwi QAr.
Import alignment.
Import QOx QaS.
Local Opaque guestAst Yi evaluate.
Theorem YcWw {F}(start st before:state 64 F)handle(hdr:word 64):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body st ->Ya st(strlit "m")handle ->YaJ(w2n hdr)(globals st) ->child_run setter_body st YQ2 before ->YaJ(w2n hdr)(globals before).
Proof.
intros M B Site Hm(hp&Hp&Floor&Bound)Edge.
destruct(YcFV start st M B Site)as(h&n&Ptr&Lim&K&Fit);rewrite Hp in Ptr;injection Ptr as<-.
pose proof(YN _ _(proj1 M)_ _ Site)as C.
destruct(Ymq _ _ _ _ _ _ _ _ _ _ setter_binding_path C Edge)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Exec& ->).
cbn[OPT_MMAP eval]in Args;rewrite Hm,K in Args;destruct(FLOOKUP(locals st)(strlit "key"))as[k|];[|discriminate Args].
injection Args as<-.
assert(D:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yh guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(En:Ya entry(strlit "klen")n)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Mh:Ya entry(strlit "m")handle)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcEh entry z hp n val C Hp Lim En Fit Exec)as(hashed&Room&Ret&_).
destruct Ret as(_&Next&Cap&_).
eexists;split;[exact Next|split;[|exact Cap]].
change(w2n hdr<=w2n(Yac hp(n2w(2*key_words hashed n))));lia.
Qed.
End QaOt.
Module QaOu.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QvA QaQ QaS.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QvA QgM QdH QZr QaL8.
Import QaOo QaOs QcN QaS Qac QaM.
Lemma YcWx {F}(start s t:state 64 F)hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YxP s ->Ya s(strlit "root")(n2w 0) ->YaJ(w2n hdr)(globals s) ->YcO s hdr ->evaluate(YxP,s)=(None,t) ->exists r,Ya t(strlit "root")r/\YcO t hdr.
Proof.
intros M B Site Root Credit Table E.
let g:=eval hnf in YxP in lazymatch g with If ?guard _ _=>change(evaluate(If guard YzH Ys5,s)=(None,t))in E end.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of E with context[eval s ?g]=>set(guard:=g)in*end.
destruct(eval s guard)as[[[w]| |]|]eqn:G;try discriminate E.
assert(Parent:reached QG.entry_call start(If guard YzH Ys5)s)by(exact Site).
pose proof(reached_child _ _ _ _ _ _ Parent(branch_run guard YzH Ys5 s w G))as At.
destruct(negb _)eqn:Side.
- destruct(YcWl s t hdr(path_mapped _ _ _ _ M At)Root Table E)as(Keep&Key);exists(n2w 0);auto.
- exact(YcWv start s t hdr M B At Root Credit Table E).
Qed.
End QaOu.
Module QaOv.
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
Import alignment.
Import QT QN Qae Qad QcB QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaKd Qa4 QaKe.
Theorem YcWy {F}(s t:state 64 F)hp ret:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_mpt_init,s)=(Some(panSem.Return ret),t) ->exists out dst,FLOOKUP(globals t)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ FLOOKUP(globals t)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n out+40<=w2n dst.
Proof.
intros C H Hi E;rewrite mpt_init_phrases in E.
pose proof(YcFd YcFe _ s t hp ret eq_refl C H Hi E)as Prefix.
destruct(allocation_result YcFe hp(globals s))as[out gs].
destruct Prefix as(u&Gu&Ptr& (Low&Upper) &Cu&Tail).
destruct(YaG YcFg _ u t ret eq_refl Tail)as(b&Alloc&Next).
destruct(Ytu u b _ 40 out Cu Ptr Upper eq_refl Alloc)as(Room&High&Al&Gb).
set(after_hash:=Yac out(n2w 40))in*.
assert(Hb:Yn b after_hash)by(unfold Yn;rewrite Gb,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cu)as Cb.
destruct(YaG YcFh _ b t ret eq_refl Next)as(z&Key&End).
destruct(Ytu b z _ 16 after_hash Cb Hb High eq_refl Key)as(Room2&High2&Al2&Gz).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Key)Cb)as Cz.
assert(G:forall k,call_global_check k(preserves_key k 6)YcFf=true ->FLOOKUP(globals t)k=FLOOKUP(globals z)k).
{ intros k Q;exact(YbU k _(YbM k 6)_ Q z t _ Cz End). }
exists out,after_hash;split;[rewrite(G _ eq_refl),Gz,Gb,!FLOOKUP_UPDATE;reflexivity|split;[rewrite(G _ eq_refl),Gz,!FLOOKUP_UPDATE;reflexivity|exact Room]].
Qed.
End QaOv.
Module QaOw.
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
Import alignment.
Import QT QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import list.
Import QJ Qag QmQ Qdc Qak ProtectedGlobal QaM QaA.
Import extra.
Import Parameters.
Import QkH Qmo Qbq Qar QzR Qbs QG Qd4 QaKy QaKz QaOv Qak.
Theorem YcWz {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->YcIQ p=true ->reached QG.entry_call start p u ->exists out key,FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ FLOOKUP(globals u)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key.
Proof.
intros M Base Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq YgO(Seq YnI(Seq Yn3(Seq mpt_ssz_start(Seq YD5 YGr)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YcIR YgO _ entry u p(proj1 M0)eq_refl Mark Tail)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem M0)as Ma;pose proof(Yzy entry a M0 Base Mem)as Aa.
destruct(YcIR YnI _ a u p(proj1 Ma)eq_refl Mark T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(YcIR Yn3 _ b u p(proj1 Mb)eq_refl Mark T2)as(c&Sponge&T3).
pose proof(YI _ _ _ _ Sponge Mb)as Mc.
destruct(YcIR mpt_ssz_start _ c u p(proj1 Mc)eq_refl Mark T3)as(d&SSZ&T4).
pose proof(YI _ _ _ _ SSZ Mc)as Md.
destruct(YcIR YD5 _ d u p(proj1 Md)eq_refl Mark T4)as(e&Mpt&T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check YA8 ph=true ->mapped x ->YZ x ->evaluate(ph,x)=(None,y) ->YZ y).
{ intros ph x y Q Map A Run;exact(YwS _ YK5 ph Q x y None Map A Run Logic.I). }
pose proof(Arenas YnI a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas Yn3 b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
pose proof(YI _ _ _ _ Mpt Md)as Me.
destruct(YbP _ _ _ _ _ Mpt Logic.I)as(vs&pc&ls&rt&v&fin&Args&L&Run&_& ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_init")=Some([],(Yh guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Md)Fn L)as ->.
destruct(YcWy(set_locals ls(dec_clock d))fin hp v(proj1 Md)Ptr Hi Run)as(out&key&Hash&Key&Low).
destruct mpt_scratch_checks as(Ch&Sh&_);destruct mpt_index_checks as(Ck&Sk&_).
exists out,key;split;[rewrite(proj2(Yaf _ _ Ch _ _ _ _(proj1 Me)Sh T5));exact Hash|split;[rewrite(proj2(Yaf _ _ Ck _ _ _ _(proj1 Me)Sk T5));exact Key|exact Low]].
Qed.
End QaOw.
Module QaOx.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT Quz QFS QaL3 QaOL QQ QbX Qaw Qgh QaT Qah.
Import SourceSemantics.
Import QaOL QaOw.
Definition YcX0 {F}(s:state 64 F):=exists out bs,FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\w2n out+40<=w2n bs.
Local Opaque guestAst Yi evaluate.
Theorem YcX1 input ctxt s0 k row st i:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YhA row ->Ya row(strlit "i")i ->follows_route[binding_tail;seq_first]YhA row indexed_set_call st ->YcX0 st.
Proof.
intros D start Seen Ix(b&en& [= <-] &Bind&b2&en2& [= <-] &SeqEdge&_& <-).
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YcWz(set_clock k s0)row YhA M(Yaa _ _ _ D)eq_refl Seen)as(out&scratch&Hash&K0&Range).
pose proof(YN _ _(proj1 M)_ _ Seen)as C.
inversion SeqEdge;subst;destruct(Ymq _ _ _ _ _ _ _ _ _ _ index_encoder_path C Bind)as(pc&ls&rt&val&z& (vs&Args&Look&_) &Run& ->).
destruct(YcW4 input ctxt s0 k row D Seen)as(dst&bs&Key&Bs&Low).
cbn[OPT_MMAP eval]in Args;rewrite Key,Ix in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Y01,One)))by(vm_compute;reflexivity).
change(lookup_code(code row)(strlit "rlp_encode_word")[ValWord dst;ValWord i]=Some(pc,(ls,rt)))in Look.
unfold lookup_code in Look;rewrite C,Decl in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as Pc Ls Rt;subst pc ls rt.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(D0:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:Ya entry(strlit "w")i)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbEM entry z dst i val C D0 W ltac:(pose proof(w2n_lt bs);lia)Run)as(n&Limit&_&G&Mem).
rewrite Key in K0;injection K0 as<-.
exists out,bs;change(FLOOKUP(globals z)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals z)(strlit "bs")=Some(ValWord bs) /\w2n out+40<=w2n bs);rewrite G;split;[exact Hash|split;[exact Bs|lia]].
Qed.
End QaOx.
Module QaOy.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QvA QMe QQY QQ2 Qan QaQ QgF QaS QKX.
Import Parameters.
Import Qwi QoR QgM.
Import QaX QAT QbX QvA QaS Qwi QAr.
Import alignment.
Import QcN QaS Qdf Qag Qa6.
Local Opaque guestAst Yi evaluate.
Import QaOm QaOx QQY Qan QQ2 QgF.
Theorem YcX2 {F}(start st before:state 64 F)handle hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body st ->Ya st(strlit "m")handle ->YcX0 st ->YaJ(w2n hdr)(globals st) ->YcO st hdr ->child_run setter_body st YQ2 before ->YcO before hdr.
Proof.
intros M B Site Hm(out&bs&Hash&Bs&OutSpan) (hp&Hp&Floor&Bound)Table Edge.
destruct(YcFV start st M B Site)as(h&n&Ptr&Lim&K&Fit);rewrite Hp in Ptr;injection Ptr as<-.
pose proof(YN _ _(proj1 M)_ _ Site)as C.
destruct(Ymq _ _ _ _ _ _ _ _ _ _ setter_binding_path C Edge)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Exec& ->).
cbn[OPT_MMAP eval]in Args;rewrite Hm,K in Args;destruct(FLOOKUP(locals st)(strlit "key"))as[k|];[|discriminate Args].
injection Args as<-.
assert(D:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yh guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(En:Ya entry(strlit "klen")n)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Mh:Ya entry(strlit "m")handle)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcFq start st setter_body M B eq_refl Site)as(Layout&_).
assert(Base:w2n YG<=w2n bs).
{ destruct Table as(b&tab&G&_&Below&_);rewrite Bs in G;injection G as<-;exact Below. }
apply(block_table_storage_frame st _ hdr hdr bs Table(N.le_refl _)Bs).
- assert(Q:keeps_key(strlit "bs")YdE(Yh guestFn_mpt_nibble_key)=true)by(vm_compute;reflexivity).
exact(Yao _ _(proj1 block_pointer_after_init) (_,entry)C Q _ _ Exec).
- exact(proj1(evaluate_invariants _ _ _ _ Exec)).
- intros a Above Low;set(frame:=Yjx a(memory st a)).
refine(YcFt entry z hp n val YcZ YcY YG out frame C Hp Lim En Fit Layout Hash _ _ _ eq_refl Exec).
+pose proof(w2n_lt bs);lia.
+intros x ->;lia.
+destruct Layout as(_&_&_&_&StateEnd&PadEnd);unfold YzR;repeat split;intros x -> (Overlap&_);lia.
Qed.
End QaOy.
Module QaOz.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qr9 Qaa.
Import Parameters.
Import Qr9 QoR QgM.
Import QaX QAT QbX QGF.
Import QaM Q0k QaL9 QAr QWU QZs.
Definition path_returned_root {F}(s:state 64 F)h root:=exists hp out dst sec live kinds,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp/\ Yg2 out<=w2n h/\w2n dst+16<=w2n h/\(forall n,live n ->w2n h+16<=w2n n) /\ memory s(h+n2w 8)%w=Word sec/\YjO(w2n hp)live kinds/\holds(Ylx kinds live)(memory s) /\YfX live root/\Yxa s(w2n hp)live kinds/\Yx5 s(w2n h+16)live kinds.
Definition path_replacement {F}(s:state 64 F)h:=exists r,Ya s(strlit "m")h/\Ya s(strlit "root")r/\path_returned_root s h r.
Lemma path_store_result {F}(s t:state 64 F)h ret:path_replacement s h ->evaluate(YcIn,s)=(Some(panSem.Return ret),t) ->Y98 t h.
Proof.
intros(r&H&R&hp&out&dst&sec&live&kinds&Ptr&Hash&Key&Room&Low&Idx&Above&Secure&Blocks&Graph&Valid&Paths&Keys)E.
destruct(YcIo s t h r ret H R E)as(G&_&Cells).
assert(Away:forall a,w2n h+16<=w2n a ->memory t a=memory s a).
{ intros a Lo;rewrite Cells;destruct(decide _)as[->|Ne];[lia|reflexivity]. }
destruct(YcKe s t(w2n h+16)(w2n hp)kinds live YcIn(Some(panSem.Return ret))ltac:(pose proof(w2n_lt hp);lia)Blocks Above Paths Keys E Away)as(New&High).
exists hp,out,dst,r,sec,live,kinds;rewrite G;split;[exact Ptr|split;[exact Hash|split;[exact Key|split;[exact Room|split;[exact Low|split;[exact Idx|split;[exact Above|]]]]]]].
split;[split;rewrite Cells;destruct(decide _)as[Eq|Ne];try congruence;exfalso;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia|].
split;[exact Blocks|split;[|exact(conj Valid(conj New High))]].
eapply(holds_local(Ylx kinds live));[|exact Graph].
intros a(n&In&Edge);rewrite Cells;destruct(decide _)as[->|];[|reflexivity].
pose proof(proj1 Blocks n In)as Fit;pose proof(Above n In)as A.
destruct(YcIu(kinds n)n h ltac:(pose proof(w2n_lt hp);lia)Edge);exfalso;lia.
Qed.
End QaOz.
Module QaP0.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX Quz.
Definition indexed_set_call:=match YhA with DecCall _ _ _ _(Seq a _)=>a|_=>panLang.Skip end.
Definition indexed_set_mark(p:prog 64):=match p with panLang.Call _ f[Var Local k;Var Global g;_;_;_]=>bool_decide(f=strlit "mpt_set") &&bool_decide(k=strlit "m") &&bool_decide(g=strlit "mpt_key_scratch")|_=>false end.
Example index_encoder_path:unique_route[binding_tail;seq_first]indexed_set_mark YhA indexed_set_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QaL3.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Local Opaque guestAst Yi evaluate.
End QaP0.
Module QaP1.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QcN.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QWU.
Definition YcX3 {F}(s:state 64 F)hdr h:=Y98 s h/\YcO s hdr/\Ya s(strlit "m")h.
End QaP1.
Module QaP2.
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
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QaL1.
Definition index_root_tail:=match YcIW with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
End QaP2.
Module QaP3.
Import QaOO.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaN QaC Qk6.
Import lemmas.
Import Qlv Quu Qs0 QoR.
Import Parameters.
Import QoR Qlv QaQ Qaa.
Import Parameters.
Import QoR QgX QaC QaN QI2 QOv QgM.
Import QaX QAT QbX QgM QgX QdH QbC Qaj QSg Quu QI2 QaMD Qlv QaN QRE QaM9 QaMH Q8T.
Lemma stored_delete_arm {F}(s t:state 64 F)h node:code s=Yi ->Ya s(strlit "node")node ->path_returned_root s h node ->evaluate(YcLB,s)=(None,t) ->exists r,Ya t(strlit "res")r/\path_returned_root t h r.
Proof.
intros C N Own E;pose proof(YgH YaEs(@YPG F)YcLB eq_refl s t None C E)as Obs.
pose proof(YcL1 s t h node YcLB None Own E(f_equal fst Obs)(f_equal snd Obs))as Ready.
destruct(YcLD s t node C N E)as[R|R].
- exists node;auto.
- exists(n2w 0);split;[exact R|apply Y3Y in Ready as(hp&live&ks&Pool&_);apply Y3Y;exists hp,live,ks;split;[exact Pool|left;reflexivity]].
Qed.
Import QcN Qaa QAr.
Lemma YcX4(track:bool) {F}(s t:state 64 F)hdr h node:code s=Yi ->path_returned_root s h node ->node<>n2w 0 ->Ya s(strlit "node")node ->w2n hdr<=w2n h ->(YkA track)s hdr ->evaluate(Y0c,s)=(None,t) ->(YkA track)t hdr.
Proof.
intros C(hp&out&dst&sec&live&kinds&Ptr&Hash&Key&Room&Lo&Idx&Above&Sec&Blocks&Graph& [Z|In] &_)Nz N Low Table E;[contradiction|].
destruct(Ybiw s t node C N E)as(G&W).
destruct(Ybiu s t node C N E)as(Loc&Away).
pose proof(proj1 Blocks node In)as Fit;assert(Span:32<=Yc6(kinds node))by(destruct(kinds node);cbn;lia).
pose proof(w2n_lt hp)as Limit;specialize(Above node In).
apply((Y84 track)s t hdr hdr Table(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|].
intros a _ Bound;apply Away;intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia.
Qed.
Definition YcX5 {F} := @YcX4 true F.
Theorem YcX6 {F}(s t:state 64 F)h node hdr:code s=Yi ->path_returned_root s h node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->Ya s(strlit "node")node ->Ya s(strlit "top")(n2w 0) ->w2n hdr<=w2n h ->YcO s hdr ->evaluate(YiF,s)=(None,t) ->exists r,Ya t(strlit "res")r/\YcO t hdr/\Ya t(strlit "go")(n2w 0) /\Ya t(strlit "top")(n2w 0).
Proof.
intros C Own Nz Tag N Top Low Table E;destruct(Ya5 _ _ _ _ E)as(mid&Reset&Choice).
destruct(Yc5 _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Ne:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
pose proof(branch_guard entry _ node(n2w 0)Ne)as G;destruct(bool_decide(node=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
rewrite(Ynk _ _ _ _ G)in Choice.
destruct(YwI _ _ _ _ _ _ _ _(reached_root _ _)Choice)as(val&z&Read&_&Run& ->).
assert(Cell:memory entry(node+n2w 0)%w=Word(n2w 1))by(rewrite(proj1 WORD_ADD_0);change(memory s node=Word(n2w 1));rewrite<-Tag;destruct(memory s node);reflexivity).
pose proof(YxK entry node 0(n2w 1)val Ne Cell Read)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ya5 _ _ _ _ Run)as(x&Reject&Rest).
assert(K:Ya en(strlit "k")(n2w 1))by reflexivity.
destruct(YcHD en x(n2w 1)C K Reject)as(_& ->).
destruct(Ya5 _ _ _ _ Rest)as(u&W&Arm).
assert(Nn:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ne).
destruct(YcLL en u h node C Own Nz Nn W)as(Post&Mem&Loc).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Loc;exact Nn).
assert(Ku:Ya u(strlit "k")(n2w 1))by(unfold Ya;rewrite Loc;exact K).
pose proof(branch_guard u _(n2w 1)(n2w 1)Ku)as Test;rewrite(Yrw _ _ _ _ Test)in Arm.
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ W);exact C).
destruct(stored_delete_arm u z h node Cu Nu Post Arm)as(r&R&Ready).
pose proof(YcX5 en u hdr h node C Own Nz Nn Low Table W)as Tu.
pose proof(YgH YaEs(@YPG F)YcLB eq_refl u z None Cu Arm)as Obs.
assert(Tz:YcO z hdr).
{ apply(YqT u z hdr hdr Tu(N.le_refl _));[rewrite(f_equal snd Obs:globals z=globals u);reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Arm))|intros;rewrite(f_equal fst Obs:memory z=memory u);reflexivity]. }
exists r;split;[apply YcJ;[discriminate|exact R]|split;[exact Tz|split]].
- apply YcJ;[discriminate|]. unfold Ya;rewrite(Ybg(strlit "go")YcLB eq_refl _ _ _ Arm I),Loc;reflexivity.
- apply YcJ;[discriminate|]. unfold Ya;rewrite(Ybg(strlit "top")YcLB eq_refl _ _ _ Arm I),Loc.
unfold en,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top.
Qed.
End QaP3.
