From Candidate Require Import ProofBatch0082 ProofBatch0091 ProofBatch0090 ProofBatch0034 ProofBatch0067 ProofBatch0014 ProofBatch0001 ProofBatch0058 ProofBatch0000 ProofBatch0021 ProofBatch0066 ProofBatch0074 ProofBatch0024 ProofBatch0084 ProofBatch0039 ProofBatch0004 ProofBatch0077 ProofBatch0083 ProofBatch0007 ProofBatch0120 ProofBatch0013 ProofBatch0011 ProofBatch0003 ProofBatch0092 ProofBatch0062 ProofBatch0018 ProofBatch0054 ProofBatch0035 ProofBatch0022 ProofBatch0095 ProofBatch0002 ProofBatch0093 ProofBatch0080 ProofBatch0057 ProofBatch0086 ProofBatch0006 ProofBatch0046 ProofBatch0085 ProofBatch0089 ProofBatch0023 ProofBatch0073 ProofBatch0038 ProofBatch0072 ProofBatch0040 ProofBatch0064 ProofBatch0012 ProofBatch0047 ProofBatch0059 ProofBatch0087 ProofBatch0053 ProofBatch0055 ProofBatch0045 ProofBatch0028 ProofBatch0063 ProofBatch0096 ProofBatch0081 ProofBatch0025 ProofBatch0051 ProofBatch0100 ProofBatch0111 ProofBatch0005 ProofBatch0061 ProofBatch0065 ProofBatch0052 ProofBatch0036 ProofBatch0114 ProofBatch0097 ProofBatch0094 ProofBatch0098 ProofBatch0060 ProofBatch0102 ProofBatch0026 ProofBatch0101 ProofBatch0019 ProofBatch0076 ProofBatch0043 ProofBatch0071 ProofBatch0044 ProofBatch0070 ProofBatch0010 ProofBatch0037 ProofBatch0056 ProofBatch0032 ProofBatch0041 ProofBatch0020 ProofBatch0069 ProofBatch0078 ProofBatch0075 ProofBatch0107 ProofBatch0106 ProofBatch0108 ProofBatch0088 ProofBatch0099 ProofBatch0009 ProofBatch0049 ProofBatch0116 ProofBatch0103 ProofBatch0113 ProofBatch0119 ProofBatch0104 ProofBatch0105.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib.Sorting Require Permutation.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
Module QcKF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QFm QbQ3 Qr9 BBPc Qdb Qav Qj2 Qfa Qb0 FrameIterationWork Qba QbZ Qaj QcM Qbx Qa1 QQ QaK QbO Qvd Qab QjN Qai Qcw QaE Qcr QzT QJ QcKE Qkq QcKD Qaa QN QG Qat QbQ6 Qae Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Theorem Yi0Z {F}(start s t:state 64 F)bs tx msg fence first hp j:mapped s ->YbS start s ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(YU,s)=(None,t) ->source_work YI YU s=Some j ->Ynz bs tx msg fence first s ->Ynz bs tx msg fence first t \/YfFt s t j.
Proof.
intros M(ev&rec&tail&root&stack&Live&Nest&Spill&_)H Max Run W Old.
destruct(YmY s t j(proj1 M)Run W)as[Finish|(pc&u&b&k&Pc&Fetch&Call&Grade&End&Cost)].
{ right;now left. }
destruct(Yp9(w2n b))eqn:Cb;[left|right;right;exists pc,b;auto].
set(en:=Ybk(Ya0 s)pc)in*.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcE s ev rec Live)as Low.
pose proof(Yep s en ev rec eq_refl Live)as Entry.
destruct(Ye41 en u ev rec hp(w2n b)Cb Fetch M Fr Low Gap H Max Entry Call)as(Next&Obs).
destruct(YFI en u ev rec hp b(or_introl(YfMk b Cb))Fetch M Fr Low Gap(proj1 Entry)H Max Call)as(_&Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Call)as(D&_&Be&_).
pose proof(proj1 Next)as(Et&Ct&_).
pose proof(proj1 Entry)as(E&C&_).
refine(Yi0V u t bs tx msg fence first End _).
refine(Yi0O bs tx msg fence first en u ev rec tail root stack(conj E(conj C(Yie s en ev rec _ eq_refl Spill)))Nest Et Ct Obs _(Yi0V s en bs tx msg fence first eq_refl Old)).
intros owns R;exists owns;split;[|auto].
pose proof R as(h&os&fs&ws&Ptr&Al&_).
assert(He:Yo en hp)by exact H.
unfold Yo in Ptr,He;rewrite He in Ptr;injection Ptr as<-.
refine(YFN en u bs tx msg fence first hp hp owns R H _ Al(conj(N.le_refl _)Max)_ _ D Be Keep).
- unfold Yo;rewrite Keys;[exact He|cbn;tauto].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
Qed.
Definition Yi0a {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=forall x y j,Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->Live x ->Live y ->cut<=clock y ->source_work YI YU(dec_clock x)=Some j ->YbS start x ->Ynz bs tx msg fence first x ->YfFt(dec_clock x)y j ->YbS start y/\Ynz bs tx msg fence first y.
Theorem Yi0b input ctxt s0 k lower head bs tx msg fence first Inv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->Yi0a start head lower bs tx msg fence first Inv ->Yi0X start head lower bs tx msg fence first Inv.
Proof.
intros D start U P At Other x y j Past On Run Next Lx Ly Cut W Bank Keys.
destruct(classic(YfFt(dec_clock x)y j))as[Rest|Placed].
{ exact(Other x y j Past On Run Next Lx Ly Cut W Bank Keys Rest). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ At(Yck head x Past))as Visit.
split.
- refine(Yg6j input ctxt s0 k lower head x y j D U P At Past On Run Cut Bank W _ _).
+intros pc u op a Pc Site Body End Fetch _ Miss Live.
assert(Check:Yp9(w2n op)=true).
{ destruct(Yp9 _)eqn:E;[reflexivity|exfalso;apply Placed;right;exists pc,op;auto]. }
assert(Ex:w2n op=231 \/w2n op=232).
{ apply(Yg6m op Check);intros[Test|Range];apply Miss;[left;left;exact Test|right;exact Range]. }
unfold w2w in Fetch;destruct Ex as[E|E];rewrite E in Fetch.
*exact(Yg6w false a u(path_mapped _ _ _ _ M Site)Fetch Body Live).
*exact(Yg6w true a u(path_mapped _ _ _ _ M Site)Fetch Body Live).
+intros[[[Cases _]_]_];exfalso;apply Placed.
destruct Cases as[[Cl|[Cases _]]_];[now left|].
destruct Cases as[Done|(pc&b&Pc&Fetch&Bad&_)];[now left|right;exists pc,b;auto].
- pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
destruct(Ymp start x Yb7 lower M(Yae _ _ _ D)U P eq_refl Visit ltac:(lia))as(hp&fp&sp& (H&_) &_&Max&_).
destruct(Yi0Z start(dec_clock x)y bs tx msg fence first hp j(path_mapped _ _ _ _ M Visit)(Yg6e start x Bank)H Max Run W(Yi0V x(dec_clock x)bs tx msg fence first eq_refl Keys))as[End|Fail].
+exact End.
+contradiction.
Qed.
End QcKF.
Module QcKG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qnk QbQ7 BBPc QbRb Qdb QGF QJ9 Qj2 Qfa Qb0 QaJ QcW FrameIterationWork Qba Qap QbZ QaF QbK Qaj QcM QbQ5 QSD Qbx Qa1 QQ QaK QbO Qje Qcg Qab QjN Qai QaE Qcr QzT QJ QcKF Qkq QcKD QXS Qaa QN QG Qat.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Lemma Yi0c input ctxt s0 k a u ev rec(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->eval a Yaq=Some(ValWord(w2w op)) ->w2n op=86 \/w2n op=87 \/w2n op=53 ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Yad a ev ->evaluate(YA,a)=(None,u) ->YdA a u ev rec/\Yad u ev.
Proof.
intros D start Site Fetch Byte M Fr Gap Live Buf Run.
assert(Entry:YF3 a)by(exists ev,rec;exact(conj Fr(conj Gap(conj(proj1 Live)Buf)))).
assert(Both:YdA a u ev rec/\YF3 u).
{ pose proof Fetch as F0;unfold w2w in Fetch.
destruct Byte as[Eq|[Eq|Eq]];rewrite Eq in Fetch.
- exact(conj(YfLi false a u ev rec Fetch M Fr Gap Live Run)
(Yg6t false a u M Fetch Run Entry)).
- exact(conj(YfLi true a u ev rec Fetch M Fr Gap Live Run)
(Yg6t true a u M Fetch Run Entry)).
- exact(conj(YfMh input ctxt s0 k a u ev rec D Site Fetch M Fr Gap Live Run)
(Yg74 input ctxt s0 k a u op D Site F0 ltac:(rewrite Eq;right;now left)M Run Entry)). }
destruct Both as(B&p&r&_&_& (A&_) &Out).
pose proof(proj1(proj1(proj1 B)))as Act.
unfold YF in Act,A;rewrite Act in A;injection A as<-;exact(conj B Out).
Qed.
Definition Yi0d {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=forall x y j,Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->Live x ->Live y ->cut<=clock y ->source_work YI YU(dec_clock x)=Some j ->YbS start x ->Ynz bs tx msg fence first x ->YfYR(dec_clock x)y j ->YbS start y/\Ynz bs tx msg fence first y.
Theorem Yi0e input ctxt s0 k lower head bs tx msg fence first Inv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->Yi0d start head lower bs tx msg fence first Inv ->Yi0a start head lower bs tx msg fence first Inv.
Proof.
intros D start U P At Other x y j Past On Run Next Lx Ly Cut W Bank Keys.
intros Bad.
destruct(classic(YfYR(dec_clock x)y j))as[Rest|Small].
{ exact(Other x y j Past On Run Next Lx Ly Cut W Bank Keys Rest). }
assert(NC:~YbP(dec_clock x)y j)by(intro H;apply Small;now left).
destruct Bad as[C|(pc&b&Pc&Fetch&Check)];[contradiction|].
assert(Byte:w2n b=86 \/w2n b=87 \/w2n b=53).
{ destruct(classic(w2n b=86 \/w2n b=87 \/w2n b=53))as[Yes|N];[exact Yes|exfalso];apply Small;right;exists pc,b;tauto. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
split.
- refine(YgCE input ctxt s0 k lower head x y j pc D U P At Past On Run Cut Bank W NC Pc _).
intros u Site Call Ma Arena ev rec Live Buf Fr Gap.
exact(Yi0c input ctxt s0 k _ u ev rec b D Site Fetch Byte Ma Fr Gap Live Buf Call).
- pose proof(Yn _ _ _ _ _ _ At(Yck head x Past))as Visit.
destruct(Qcg.YeL x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
destruct(Yg6i _ start(dec_clock x)y(proj1 Mi)Inside Run)as[Fin|(q&u&Q&Site&Call& ->)].
{ exfalso;apply NC;destruct Fin as(mid&fin&Reach&Sel&Done&Fm&FinRun& ->).
destruct(YaL YI Ybu mid)as(j' &J').
apply(YBJ(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';split;[exact Sel|split;[exact Done|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
rewrite Pc in Q;injection Q as<-.
set(a:=Ybk(Ya0(dec_clock x))pc)in*.
destruct Bank as(ev&rec&tail&root&stack&Live&Nest&Spill&_&_&Buf&_).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yep x a ev rec eq_refl Live)as Entry.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(Yi0c input ctxt s0 k a u ev rec b D Site Fetch Byte Ma Fr Gap Entry Buf Call)as((End&Obs) &_).
pose proof(proj1 End)as(Et&Ct&_);pose proof(proj1 Entry)as(E&Cur&_).
refine(Yi0V u(YjN(dec_clock x)u pc)bs tx msg fence first eq_refl _).
refine(Yi0O bs tx msg fence first a u ev rec tail root stack(conj E(conj Cur(Yie x a ev rec _ eq_refl Spill)))Nest Et Ct Obs _(Yi0V x a bs tx msg fence first eq_refl Keys)).
assert(Pr:YeK a b).
{ left;right;right;right;destruct Byte as[J|[J|J]];[right;left;exists false|right;left;exists true|left];exact J. }
intros owns R;exists owns;split;[|auto].
exact(proj1(YfMj a u ev rec b bs tx msg fence first owns Pr Fetch Ma Fr(YcE a ev rec Entry)Gap(proj1 Entry)Call R)).
Qed.
End QcKG.
Module QcKH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbQ7 QHL Qwk QKv QkL QbRb QiE Qdb QJ9 Qj2 Qfa Qb0 QaJ QcW FrameIterationWork Qba Qap QbZ Qak QaF Qaj QcM Qbx Qa1 QQ QaK QbO Qcg Qab QjN Qai QaE Qm9 QJ Qac QcKG Qkq QcKD Qaa QN QG Qat QSg.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Definition Yi0f(b:word 8):=Ykn b \/w2n b=64 \/w2n b=92.
Lemma Yi0g input ctxt s0 k lower head x y j pc(b:word 8)bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->lower<=clock y ->source_work YI YU(dec_clock x)=Some j ->YbS start x ->Ynz bs tx msg fence first x ->
~YbP(dec_clock x)y j ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->eval(Ybk(Ya0(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) ->Yi0f b ->
(forall a u,Yl a=Yl x ->reached QG.entry_call start YA a ->eval a Yaq=Some(ValWord(w2w b)) ->evaluate(YA,a)=(None,u) ->YeT a u bs tx msg fence first) ->YbS start y/\Ynz bs tx msg fence first y.
Proof.
intros D start U P At Past On Run Cut W Bank Keys NC Pc Fetch Ar Pass.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Member:List.In(w2n b)YfUb).
{ destruct Ar as[[[<-|[<-|[<-|[<-|[<-|[]]]]]]|[<-|[<-|[]]]]|[->| ->]];unfold YfUb;cbn[List.In];tauto. }
assert(Watch:forall u ev rec,let a:=Ybk(Ya0(dec_clock x))pc in
reached QG.entry_call start YA a ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->evaluate(YA,a)=(None,u) ->YdA a u ev rec).
{ intros u ev rec a Caller M0 Fr Gap L Call.
destruct Member as[B|[B|Arith]].
- change(eval(Ybk(Ya0(dec_clock x))pc)Yaq=Some(ValWord(n2w(w2n b))))in Fetch;rewrite<-B in Fetch.
exact(YfUJ input ctxt s0 k _ u ev rec D Caller Fetch M0 Fr Gap L Call).
- change(eval(Ybk(Ya0(dec_clock x))pc)Yaq=Some(ValWord(n2w(w2n b))))in Fetch;rewrite<-B in Fetch.
exact(YfMh input ctxt s0 k _ u ev rec D Caller Fetch M0 Fr Gap L Call).
- assert(C:Y0b(w2w b)=true)by(exact(proj1(forallb_forall _ _)arithmetic_bank_bytes(w2n b)Arith)).
exact(YTi input ctxt s0 k _ u ev rec(w2w b)D Caller C Fetch M0 Fr Gap L Call). }
split.
- refine(YgCE input ctxt s0 k lower head x y j pc D U P At Past On Run Cut Bank W NC Pc _).
intros u Site Call Ma Arena ev rec Live Buf Fr Gap.
pose proof(Watch u ev rec Site Ma Fr Gap Live Call)as B.
split;[exact B|].
destruct(Yg74 input ctxt s0 k _ u b D Site Fetch
Member Ma Call(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Gap(conj(proj1 Live)Buf))))))as(p&r&_&_& (A&_) &Out).
pose proof(proj1(proj1(proj1 B)))as Act.
unfold YF in Act,A;rewrite Act in A;injection A as<-;exact Out.
- pose proof(Yn _ _ _ _ _ _ At(Yck head x Past))as Visit.
destruct(Qcg.YeL x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
pose proof(YkU _ start(dec_clock x)y j pc(proj1 Mi)Inside Run W NC Pc)as Site.
destruct(YmY _ _ _(proj1 Mi)Run W)as[Finish|(q&u&byte&cost&Q&_&Call&_&End&_)];[contradiction|].
rewrite Pc in Q;injection Q as<-.
set(a:=Ybk(Ya0(dec_clock x))pc)in*.
destruct Bank as(ev&rec&tail&root&stack&Live&Nest&Spill&_).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yep x a ev rec eq_refl Live)as Entry.
pose proof(YcE a ev rec Entry)as Small.
destruct(Watch u ev rec Site Mi Fr Gap Entry Call)as((Et&More) &Obs).
pose proof(proj1 Entry)as(E&Cur&_).
refine(Yi0V u y bs tx msg fence first End _).
refine(Yi0O bs tx msg fence first a u ev rec tail root stack(conj E(conj Cur(Yie x a ev rec _ eq_refl Spill)))Nest(proj1 Et)(proj1(proj2 Et))Obs _(Yi0V x a bs tx msg fence first eq_refl Keys)).
exact(Pass a u eq_refl Site Fetch Call).
Qed.
Import HostMemory.
Definition Yi0h {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=forall x y j,Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->Live x ->Live y ->cut<=clock y ->source_work YI YU(dec_clock x)=Some j ->YbS start x ->Ynz bs tx msg fence first x ->
(YbP(dec_clock x)y j \/exists pc(b:word 8),eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc/\
eval(Ybk(Ya0(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) /\
Yp9(w2n b)=false/\w2n b<>86/\w2n b<>87/\w2n b<>53/\~Yi0f b) ->YbS start y/\Ynz bs tx msg fence first y.
Theorem Yi0i input ctxt s0 k lower head bs tx msg fence first(Live:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->
(forall x a u(b:word 8),Live x ->Yi0f b ->Yl a=Yl x ->reached QG.entry_call start YA a ->eval a Yaq=Some(ValWord(w2w b)) ->evaluate(YA,a)=(None,u) ->YeT a u bs tx msg fence first) ->Yi0h start head lower bs tx msg fence first Live ->Yi0d start head lower bs tx msg fence first Live.
Proof.
intros D start U P At Pass Other x y j Past On Run Next Lx Ly Cut W Bank Keys Cases.
specialize(Other x y j Past On Run Next Lx Ly Cut W Bank Keys).
destruct(classic(YbP(dec_clock x)y j))as[C|NC];[apply Other;now left|].
destruct Cases as[C|(pc&b&Pc&Fetch&Bad&J&Ji&Data)];[contradiction|].
destruct(classic(Yi0f b))as[Ar|Not].
- exact(Yi0g input ctxt s0 k lower head x y j pc b bs tx msg fence first
D U P At Past On Run Cut W Bank Keys NC Pc Fetch Ar(fun a u=>Pass x a u b Lx Ar)).
- apply Other;right;exists pc,b;tauto.
Qed.
End QcKH.
Module QcKI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbDa BBCopy QbRb QiM Qb6 Qdb QbQB Qav Qj2 Qfa Qb0 Qan QaJ QcW FrameIterationWork Qba Qap QbZ Qak QaF QbK Qaj QcM QbQD Qoo Qbx Qa1 QQ QbQC QaK QT8 QTR QEN QbO Qcg QbQA Qab QjN Qai Qcw QaE Qm9 QJ QcKH Qkq QcKD Qaa QaR QN QG Qat Qlr Qae Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Lemma Yi0j input ctxt s0 k a u v ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA a ->Ymy a v ->eval a Yaq=Some(ValWord(n2w v)) ->evaluate(YA,a)=(None,u) ->mapped a ->Y8 a ->Yaz a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->YdA a u ev rec/\Yad u ev.
Proof.
intros D start M Site Test Fetch Body Ma Arena L Buf Fr Gap.
pose proof(YcE a ev rec L)as Lo.
pose proof(proj1(proj1 L))as E.
destruct Test as[->|[(Copy&Ready)|[->|[(rev& ->)|(Store&Check)]]]].
- exact(Yg7a input ctxt s0 k a u ev rec D Site Fetch Ma Fr Gap Lo L Buf Arena(YSl start a M(Yae guestAst _ s0 D)Site)Body).
- destruct(YuL a ev Buf Arena(Ready ev E))as(Lc&Gc&Gc2&Alc&Rfc).
destruct Copy as[->|[->|[->| ->]]].
+exact(Yg7U input ctxt s0 k a u true ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+exact(Yg7U input ctxt s0 k a u false ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+exact(Yg7R input ctxt s0 k a u ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+exact(Yg7X input ctxt s0 k a u ev rec _ _ D Site Fetch Ma Fr Gap Lo L Buf Arena Lc Gc Gc2 Alc Rfc Body).
- pose proof(YfNW a u ev rec Fetch Ma Fr Gap L Buf Arena Body)as B.
split;[exact B|].
destruct(YfVO a u Ma Arena Fetch Body(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Gap(conj(proj1 L)Buf))))))as(p&r&_&_& (A&_) &Out).
pose proof(proj1(proj1(proj1 B)))as Act.
unfold YF in Act,A;rewrite Act in A;injection A as<-;exact Out.
- exact(Yg7K input ctxt s0 k a u rev ev rec D Site Fetch Ma Fr Gap L Buf Arena Body).
- destruct(Ye4b a ev rec Fr(proj1 L)Buf(Check ev E))as(cur&gas&Len&Gas&Cap&Align&Roof).
destruct Store as[->| ->].
+exact(YfOc true a u ev rec cur gas Fetch Ma Fr Gap L Buf Arena Len Gas(or_introl Cap)Align Roof Body).
+exact(YfOc false a u ev rec cur gas Fetch Ma Fr Gap L Buf Arena Len Gas(or_introl Cap)Align Roof Body).
Qed.
Lemma Yi0k input ctxt s0 k lower head x y j pc(b:word 8)bs tx msg fence first(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->lower<=clock y ->source_work YI YU(dec_clock x)=Some j ->YbS start x ->Ynz bs tx msg fence first x ->
~YbP(dec_clock x)y j ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->eval(Ybk(Ya0(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) ->Ymy(Ybk(Ya0(dec_clock x))pc)(w2n b) ->w2n YG<=w2n bs ->Y7 x bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->YbS start y/\Ynz bs tx msg fence first y.
Proof.
intros D start U P At Past On Run Cut W Bank Keys NC Pc Fetch Test Sponge R Prefix.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
split.
- refine(YgCE input ctxt s0 k lower head x y j pc D U P At Past On Run Cut Bank W NC Pc _).
intros u Site Call Ma Arena ev rec Live Buf Fr Gap.
exact(Yi0j input ctxt s0 k _ u(w2n b)ev rec D M Site Test Fetch Call Ma Arena Live Buf Fr Gap).
- pose proof(Yn _ _ _ _ _ _ At(Yck head x Past))as Visit.
destruct(Qcg.YeL x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
pose proof(YkU _ start(dec_clock x)y j pc(proj1 Mi)Inside Run W NC Pc)as Site.
destruct(YmY _ _ _(proj1 Mi)Run W)as[Finish|(q&u&byte&cost&Q&_&Call&_&End&_)];[contradiction|].
rewrite Pc in Q;injection Q as<-.
set(a:=Ybk(Ya0(dec_clock x))pc)in*.
destruct Bank as(ev&rec&tail&root&stack&Live&Nest&Spill&_&_&Buf&_).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yep x a ev rec eq_refl Live)as Entry.
pose proof(YcE a ev rec Entry)as Small.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
assert(Arena:Y8 a)by exact(Ymp start x Yb7 lower M(Yae _ _ _ D)U P eq_refl Visit ltac:(lia)).
destruct(proj1(Yi0j input ctxt s0 k a u(w2n b)ev rec D M Site Test Fetch Call Mi Arena Entry Buf Fr Gap))as((Et&More) &Obs).
pose proof(proj1 Entry)as(E&Cur&_).
refine(Yi0V u y bs tx msg fence first End _).
refine(Yi0O bs tx msg fence first a u ev rec tail root stack(conj E(conj Cur(Yie x a ev rec _ eq_refl Spill)))Nest(proj1 Et)(proj1(proj2 Et))Obs _(Yi0V x a bs tx msg fence first eq_refl Keys)).
pose proof(Ya4 x a bs tx msg fence first eq_refl owns R)as Ra.
pose proof Ra as(hp&old&fresh&warm&Hp&Al&Max&_).
destruct(YgFm input ctxt s0 k a u(w2n b)ev rec hp D Site Test(YSl start a M(Yae guestAst _ s0 D)Site)Mi Arena Entry Buf Fetch Fr Small Gap Hp Max Call)as(_&Ks&Keep).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
intros extra T;exists extra;split;[|auto].
refine(YfUH a u bs tx msg fence first extra owns(w2n bs)T Ra Prefix(N.le_refl _)_ _ _ Dom Be _).
+apply Ks;cbn;tauto.
+apply Ks;cbn;tauto.
+apply Ks;cbn;tauto.
+intros h H addr Low Bound;unfold Yo in H,Hp;rewrite Hp in H;injection H as<-;apply Keep;lia.
Qed.
Import HostMemory.
Definition Yi0l {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=forall x y j,Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->Live x ->Live y ->cut<=clock y ->source_work YI YU(dec_clock x)=Some j ->YbS start x ->Ynz bs tx msg fence first x ->
(YbP(dec_clock x)y j \/exists pc(b:word 8),eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc/\
eval(Ybk(Ya0(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) /\
Yp9(w2n b)=false/\w2n b<>86/\w2n b<>87/\w2n b<>53/\~Yi0f b/\
~Ymy(Ybk(Ya0(dec_clock x))pc)(w2n b)) ->YbS start y/\Ynz bs tx msg fence first y.
Theorem Yi0m input ctxt s0 k lower head bs tx msg fence first(Live:state 64 HostMemory.HostMemory->Prop) (owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n YG<=w2n bs ->owns(n2w 88)(w2n bs+80-88) ->
(forall x,Live x ->Y7 x bs tx msg fence first owns) ->Yi0l start head lower bs tx msg fence first Live ->Yi0h start head lower bs tx msg fence first Live.
Proof.
intros D start U P At Sponge Prefix Tables Other x y j Past On Run Next Lx Ly Cut W Bank Keys Cases.
specialize(Other x y j Past On Run Next Lx Ly Cut W Bank Keys).
destruct(classic(YbP(dec_clock x)y j))as[C|NC];[apply Other;now left|].
destruct Cases as[C|(pc&b&Pc&Fetch&Bad&J&Ji&Data&Ar)];[contradiction|].
destruct(classic(Ymy(Ybk(Ya0(dec_clock x))pc)(w2n b)))as[Test|Not].
- exact(Yi0k input ctxt s0 k lower head x y j pc b bs tx msg fence first owns
D U P At Past On Run Cut W Bank Keys NC Pc Fetch Test Sponge(Tables x Lx)Prefix).
- apply Other;right;exists pc,b;tauto.
Qed.
End QcKI.
Module QZL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qnk Qei BBPc QbRb QiM QLP QiE Qdb Qj2 Qfa Qb0 QaJ QcW FrameIterationWork Qba Qap QbZ Qak QaF QbK Qaj QcM Qbx Qa1 QQ QaK QbO Qje Qcg QeF Qab QjN Qai QaE Qzq Qcr QzT QJ Qkq QcKD QcKI Qaa QN QbQ8 Q8I QiR QG Qat Qtm.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Lemma payment_rejected {F}(a u:state 64 F)ev rec(b:word 8):YrK a b \/Yrz a b ->eval a Yaq=Some(ValWord(w2w b)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Yad a ev ->evaluate(YA,a)=(None,u) ->YdA a u ev rec/\Yad u ev.
Proof.
intros[Early|Short]Fetch M Fr Gap L Buf Call.
- exact(conj(YfgF a u ev rec b Early Fetch M Fr Gap L Call)
(YfgG a u ev rec b Early Fetch M Fr Gap L Buf Call)).
- pose proof Short as(other&Active&Test).
pose proof(proj1(proj1 L))as Ev;unfold YF in Active,Ev;rewrite Ev in Active;injection Active as<-.
pose proof(Yg4A a u ev rec b M Fr Gap L Test Fetch Call)as B.
split;[exact B|].
destruct(Yg77 a u b M Short Fetch Call(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Gap(conj(proj1 L)Buf))))))as(p&r&_&_& (A&_) &Out).
pose proof(proj1(proj1(proj1 B)))as Act.
unfold YF in Act,A;rewrite Act in A;injection A as<-;exact Out.
Qed.
Lemma Yi0n(b:word 8):Yp9(w2n b)=false ->w2n b<>86 ->w2n b<>87 ->w2n b<>53 ->~Yess b.
Proof.
intros Bad J Ji Data.
unfold Yp9,YdDU,YdCk in Bad.
repeat rewrite orb_false_iff in Bad.
repeat rewrite N.eqb_neq in Bad.
destruct Bad as((Ex&Sw) &NotSwap&Push&Effect).
intros[C|[P|[S|[D|[([] &Jump)|([] &X)]]]]].
- change(YwC YcH 3(w2w b)=false)in Effect;congruence.
- apply andb_false_iff in Push;destruct Push as[H|H];apply N.leb_gt in H;lia.
- apply andb_false_iff in NotSwap;destruct NotSwap as[H|H];apply N.leb_gt in H;lia.
- contradiction.
- exact(Ji Jump).
- exact(J Jump).
- exact(Sw X).
- exact(Ex X).
Qed.
Import HostMemory.
Definition Yi0o {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=forall x y j,Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->Live x ->Live y ->cut<=clock y ->source_work YI YU(dec_clock x)=Some j ->YbS start x ->Ynz bs tx msg fence first x ->
(YbP(dec_clock x)y j \/exists pc(b:word 8),eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc/\
eval(Ybk(Ya0(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) /\
let a:=Ybk(Ya0(dec_clock x))pc in
~YeK a b/\YgFo a(w2n b) /\~Ymy a(w2n b) /\
reached driver head YA a/\
exists u,evaluate(YA,a)=(None,u) /\y=YjN(dec_clock x)u pc) ->YbS start y/\Ynz bs tx msg fence first y.
Theorem Yi0p input ctxt s0 k lower head bs tx msg fence first Inv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->Yi0o start head lower bs tx msg fence first Inv ->Yi0l start head lower bs tx msg fence first Inv.
Proof.
intros D start U P At Other x y j Past On Run Next Lx Ly Cut W Bank Keys.
intros Cases;specialize(Other x y j Past On Run Next Lx Ly Cut W Bank Keys).
destruct(classic(YbP(dec_clock x)y j))as[C|NC];[apply Other;now left|].
destruct Cases as[C|(pc&b&Pc&Fetch&Bad&J&Ji&Data&Ar&Read)];[contradiction|].
set(a:=Ybk(Ya0(dec_clock x))pc)in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yck head x Past)as Visit.
destruct(Qcg.YeL x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At Inside))as Mi.
destruct(Yg6i _ head(dec_clock x)y(proj1 Mi)Inside Run)as[Fin|(q&u&Q&Site&Call&End)].
{ exfalso;apply NC;destruct Fin as(mid&fin&Reach&Sel&Done&Fm&FinRun& ->).
destruct(YaL YI Ybu mid)as(j' &J').
apply(YBJ(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';split;[exact Sel|split;[exact Done|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
rewrite Pc in Q;injection Q as<-.
destruct(classic(YrK a b \/Yrz a b))as[Reject|OK].
2:{ assert(No:~YeK a b)by(intros[Price|R];[exact(Yi0n b Bad J Ji Data Price)|contradiction]).
pose proof(YgD1 a b(fun H=>Ar(or_introl H)) (fun H=>Ar(or_intror(or_introl H)))
(fun H=>Ar(or_intror(or_intror H)))No)as K.
apply Other;right;exists pc,b.
exact(conj Pc(conj Fetch(conj No(conj(YgFp a _ Read K)(conj Read(conj Site(ex_intro _ u(conj Call End)))))))). }
split.
- refine(YgCE input ctxt s0 k lower head x y j pc D U P At Past On Run Cut Bank W NC Pc _).
intros v Here E Ma Arena ev rec Live Buf Fr Gap.
exact(payment_rejected a v ev rec b Reject Fetch Ma Fr Gap Live Buf E).
- subst y.
destruct Bank as(ev&rec&tail&root&stack&Live&Nest&Spill&_&_&Buf&_).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yep x a ev rec eq_refl Live)as Entry.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At Site))as Ma.
destruct(payment_rejected a u ev rec b Reject Fetch Ma Fr Gap Entry Buf Call)as((End&Obs) &_).
pose proof(proj1 End)as(Et&Ct&_);pose proof(proj1 Entry)as(E&Cur&_).
refine(Yi0V u(YjN(dec_clock x)u pc)bs tx msg fence first eq_refl _).
refine(Yi0O bs tx msg fence first a u ev rec tail root stack(conj E(conj Cur(Yie x a ev rec _ eq_refl Spill)))Nest Et Ct Obs _(Yi0V x a bs tx msg fence first eq_refl Keys)).
assert(Pr:YeK a b)by(now right).
intros owns R;exists owns;split;[|auto].
exact(proj1(YfMj a u ev rec b bs tx msg fence first owns Pr Fetch Ma Fr(YcE a ev rec Entry)Gap(proj1 Entry)Call R)).
Qed.
End QZL.
Module Qsu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QiM QfL QiE Qdb QY QaJ QcW FrameIterationWork Qba QbZ Qak QaF QoG Qbx Qa1 QaK Qje QaE Qcr QJ Qac Qah Qms Qkq Qiu QZL QN Qat Qa8 Qlr.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Definition payment_history {F}(Live:state 64 F->Prop)head x:=Live x/\live_history Live head x.
Lemma Yi0q {F}(Live:state 64 F->Prop)head x:live_history Live head x ->live_history(payment_history Live head)head x.
Proof.
intros Hist;induction Hist as[|a b H IH Past On Run La Lb].
- constructor.
- refine(history_next _ _ a b IH Past On Run(conj La H)_).
intros More;exact(conj(Lb More)(history_next _ _ a b H Past On Run La Lb)).
Qed.
Definition Yi0r {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=forall x y j,Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->Live x ->Live y ->cut<=clock y ->source_work YI YU(dec_clock x)=Some j ->YbS start x ->Ynz bs tx msg fence first x ->
(YbP(dec_clock x)y j \/exists pc(b:word 8),eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc/\
eval(Ybk(Ya0(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) /\
let a:=Ybk(Ya0(dec_clock x))pc in
~YeK a b/\List.In(w2n b)Yfr/\~Ymy a(w2n b) /\
reached driver head YA a/\
exists u,evaluate(YA,a)=(None,u) /\y=YjN(dec_clock x)u pc) ->YbS start y/\Ynz bs tx msg fence first y.
End Qsu.
Module QcKJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qya Qix Qbe QbHk QbEj QbMR QbHd QbHz QT Qag QLY Qax Qb9C QzE Qan QaJ Qc4 Qdx Qvu Qh2 Quf QQ Qab Qai Qcw QfR QiF Qaf QfZ QJ QaV Qah QJe Qaa QN SiteTracker QG Qau Qad QbJk QbMQ QDq.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import asm.
Import Ast.
Import Parameters.
Import SourceSemantics.
Local Definition leaf_site:=YZH(strlit "ws_account_leaf").
Local Example leaf_excluded:forallb(YaG leaf_site Yl4)(functions guestAst)=true/\
forallb(YaG leaf_site Yjn)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example nibble_same:forallb(Qag.entry_ok YOW Yf5R)(functions guestAst)=true/\
Qag.keeps_key YOW Yf5R YvP=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yi0s input ctxt s0 k sys s t sp lower v base:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YvP s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n Yz ->YlP sp(globals s) ->lower<=clock t ->evaluate(YvP,s)=(Some(panSem.Return v),t) ->forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros D start main M B Sys Path U P Base BsBound Ptr Time Run a High Cap.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Root.
pose proof(YP _ _(proj1 M)_ _ Root)as C.
assert(Arena:Y8 s).
{ pose proof(evaluate_clock _ _ _ _ Run)as Clock.
refine(YkO leaf_site start s YvP lower(proj1 leaf_excluded)(proj2 leaf_excluded)eq_refl eq_refl _ _ _ M B U P eq_refl Root ltac:(lia)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(Arena)as(hp&fp&top& (H&_) &_&L&_).
destruct(Yhy7 input ctxt s0 k sys YvP s D Sys Path)as(bs&nib&G&N&Below).
assert(Nib:forall p u,reached YvP s p u ->FLOOKUP(globals u)YOW=Some(ValWord nib)).
{ intros p u A;rewrite(proj2(Yal _ _(proj1 nibble_same)_ _ _ _ C(proj2 nibble_same)A));exact N. }
assert(Fl:YjJ(Yky 0)s)by(exists hp;split;[exact H|split;[lia|exact L]]).
assert(Sponge:w2n YG<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
assert(Top:w2n Yz<=w2n a)by exact High.
assert(Fit:w2n bs<=w2n Yz).
{ rewrite(YBN sys s _(YP _ _(proj1 M)_ _ Sys)Path),Base in G;injection G as<-;exact BsBound. }
refine(Yfp1 s t a nib _ 0 C ltac:(lia)ltac:(lia)Top Nib Fl(YfwX start s M B Root)_ Run Logic.I).
refine(witness_decoder_high start s a sp M B(YZG input ctxt s0 k D)Root Ptr Cap High _).
intros u At.
pose proof(Ywm _ _ _ _ At)as Ex;rewrite Run in Ex;cbn[snd]in Ex.
refine(YkO YHt start u YvV lower decoder_call_writers decoder_call_setup
eq_refl eq_refl _ _ _ M B U P eq_refl(Yn _ _ _ _ _ _ Root At)ltac:(lia)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
Theorem Yi0t input ctxt s0 k sys s t sp lower v base:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_ws_storage_root_of)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n Yz ->YlP sp(globals s) ->lower<=clock t ->evaluate(Yi guestFn_ws_storage_root_of,s)=(Some(panSem.Return v),t) ->forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros D start main M B Sys Path U P Base Limit Ptr Time Run a High Cap.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Sys Path))as C.
cbn[Yi guestFn_ws_storage_root_of body]in Run.
destruct(YwB _ s s t _ _ _ _ _ v(lr0 _ _)Run)as(b&ls&rt&val&z&last&En&Body&L&Post& ->).
assert(Fn:FLOOKUP Yh(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(YvP,One)))by(vm_compute;reflexivity).
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Visit:reached main sys YvP(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Path|exact(bound_run _ _ _ _ _ _ _ _ _ En)]. }
assert(T:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Post)as E;change(clock last<=clock z)in E;exact(N.le_trans _ _ _ Time E). }
lazymatch type of Post with evaluate(?q,?y)=_=>pose proof(Yf7 _(YbV 8)q ltac:(vm_compute;reflexivity)y last _(Yc2 _ _ _ _ C L)Post)as Data;change(memory last a=memory s a);rewrite(f_equal fst Data:memory last=memory y)end.
exact(Yi0s input ctxt s0 k sys _ z sp lower val base D M B Sys Visit U P Base Limit Ptr T Body a High Cap).
Qed.
Theorem Yi0u input ctxt s0 k sys x t sp lower v base floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YJe x ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n Yz ->YlP sp(globals x) ->lower<=clock t ->evaluate(YJe,x)=(Some(panSem.Return v),t) ->scratchStart<=floor ->w2n sp<=floor ->Yfwa x sp lower floor ->Yfiv x floor.
Proof.
intros D start main M B Sys Path U P Base Limit Ptr Time Run High Bound Trie site y f args b ls rt z val At Here Cases En Body.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Path))as Mx.
pose proof(Yfhi x y YJe sp site Mx Ptr(proj1(proj2 storage_cursor_checks))At)as K.
pose proof(reached_child _ _ _ _ _ _(Yac _ _ _ _ At)(QiF.call_child _ _ _ _ _ _ _ Here En))as Call.
pose proof(YaO _ _ _ _ Call)as T;rewrite Run,Body in T;cbn[snd]in T.
destruct Cases as[->| ->];[|exact(Trie site y args b ls rt z val At Here En K(N.le_trans _ _ _ Time T)Body)].
assert(Fn:FLOOKUP Yh(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(Yi guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(Yc2 _ _ _ _(proj1 Mx)At)En Fn)as ->.
intros a A;exact(Yi0t input ctxt s0 k sys _ z sp lower val base D M B Sys(Yn _ _ _ _ _ _ Path Call)U P Base Limit K(N.le_trans _ _ _ Time T)Body a(N.le_trans _ _ _ High A)(N.le_trans _ _ _ Bound A)).
Qed.
End QcKJ.
Module QcKK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QbHr QbEl QbHd QbHx QT QLY Qfa QbHw QaJ Qh2 QQ QiF Qaf QJ Qaa QN SiteTracker QG QJO Qad.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import asm.
Import Ast.
Import Parameters.
Import SourceSemantics.
Lemma Yi0v input ctxt s0 k sys s t bs args b ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
mapped start ->reached QG.entry_call start main sys ->reached main sys YJe s ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yz ->forall site x,lreach YJe s site x ->QJ.entry_call x(strlit "trie_lookup")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->Yu9 x t scratchStart.
Proof.
intros D start main M Sys Path G Limit site x L En Run.
pose proof(Yn _ _ _ _ _ _ Path(Yac _ _ _ _ L))as Site.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Sys Site))as C.
destruct(Yhy7 input ctxt s0 k sys site x D Sys Site)as(bs' &nib&B&N&Bound).
rewrite(YBN sys x _(YP _ _(proj1 M)_ _ Sys)Site),G in B;injection B as<-.
assert(Fn:FLOOKUP Yh(strlit "trie_lookup")=Some([(strlit "root",One);(strlit "key_hash32",One)],(Yi guestFn_trie_lookup,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(Yfin(set_locals ls(dec_clock x))t v nib C N ltac:(lia)Run)as(_&Keep).
intros a A;change scratchStart with(w2n Yz)in A;exact(Keep a ltac:(lia)).
Qed.
Theorem Yi0w input ctxt s0 k sys h rec bs pl rows n bo arr tx log builder msg fence first ev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_op_sload)h ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yz ->Yfiq h rec ->YO7 h rec bs pl rows n bo arr tx log builder msg fence first ev.
Proof.
intros D start main M Sys Path G Limit Sites p s args b ls rt t v L Here En Run(Ms&_)Bank.
destruct(proj1(proj2(proj1 Bank)))as(base&cap&top&_&_&Ptr&Bound&_).
assert(Fn:FLOOKUP Yh(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yfz,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 Ms)En Fn)as ->.
pose proof(reached_child _ _ _ _ _ _(Yac _ _ _ _ L)(QiF.call_child _ _ _ _ _ _ _ Here En))as Enter.
refine(Yfho(set_locals ls(dec_clock s))top(w2n rec)Ms Ptr Bound _).
intros x z val Route Sp End.
pose proof(Yn _ _ _ _ _ _ Enter Route)as Visit.
destruct(Sites x z val top Visit Sp Bound End)as(Arena&Rest).
split;[exact Arena|].
intros q y f inputs body local sh u rv At Call Leaf Entry Body.
destruct Leaf as[Root|[Trie|[Hash| ->]]].
- exact(Rest q y f inputs body local sh u rv At Call(or_introl Root)Entry Body).
- exact(Rest q y f inputs body local sh u rv At Call(or_intror(or_introl Trie))Entry Body).
- exact(Rest q y f inputs body local sh u rv At Call(or_intror(or_intror Hash))Entry Body).
- intros a A;exact(Yi0v input ctxt s0 k sys x u bs inputs body local sh rv D M Sys(Yn _ _ _ _ _ _ Path Visit)G Limit q y At Entry Body a(N.le_trans _ _ _(YcE s ev rec(proj1 Bank))A)).
Qed.
End QcKK.
Module QcKL.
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
Import QbHr QT Qag Qko Qb0 QaJ Qap QbK Qaj Qa7 Qwo QCC QjX QcJz QdE QQ Qab Qc9 QJ Qac Qah Qaa QN QZm QG Qaz Qbv QrR QUV QVx QGf Qfa QY QaU.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example load_keeps_bs:keeps_key(strlit "bs")Ydm YA=true.
Proof. vm_compute;reflexivity. Qed.
Definition storage_read_frames(s:S)(ev rec:word 64):=forall h,reached YA s(Yi guestFn_op_sload)h ->Yl h=Yl s ->forall bs pl rows n bo arr tx log builder msg fence first a b,Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->YO7 h rec bs pl rows n bo arr tx log builder msg fence first ev.
Theorem Yi0x input ctxt s0 k(s t:S)ev rec bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(YA,s)=(None,t) ->Yaz s ev rec ->Yad s ev ->YH ev ->w2n rec+104<=w2n ev ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->storage_read_frames s ev rec ->qbb s ev rec t/\Yj t ev 112=Yj s ev 112.
Proof.
intros D start Site Fetch Run St Buf Fr Gap L Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
pose proof(proj1 L)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
pose proof(Yfw input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Handler:forall h z r,reached YA s(Yi guestFn_op_sload)h ->Yl h=Yl s ->evaluate(Yi guestFn_op_sload,h)=(r,z) ->Yaf r ->qbb s ev rec z/\Yj z ev 112=Yj s ev 112).
{ intros h z r At E Body Flow.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
assert(Live:qbb s ev rec h)by exact(Yg6 s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf)).
pose proof(Yol s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)E)
(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rh.
assert(All:forall p u,reached(Yi guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u A;pose proof(Yn _ _ _ _ _ _ At A)as R.
destruct(Ylm input ctxt s0 k s p u D Site R)as(block&B&K).
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)load_keeps_bs R))in B.
rewrite Bs in B;injection B as<-;exact K. }
assert(KeyH:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb)).
{ rewrite(f_equal(@globals _ _)E:globals h=globals s);exact Key. }
pose proof(YhzY h z bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r Mh Rh(proj1(proj1(proj1(proj1 Live))))Fr Gap KeyH ltac:(change sourceBase with 2701131776 in Lo;lia)Space All Order(Frames h At E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)
(conj(conj(proj1(proj1 Live))(fun addr _=>eq_refl))(proj2 Live))Body Flow)as(((Stack&Obs) &Bz) &Slot).
split;[|unfold Yj;rewrite<-(f_equal memory E:memory h=memory s);exact Slot].
refine(conj(conj Stack _)Bz).
intros addr W;rewrite(Obs addr W);exact(proj2(proj1 Live)addr W).
}
split.
- refine(Yhyv s t ev rec 84 ltac:(cbn;tauto)Fetch Ms Fr Gap St Buf _ Run).
intros h At E Mh I z r Body Good;exact(proj1(Handler h z r At E Body Good)).
- destruct(Y6F s ev rec Fr Gap St)as(_&Hand&_).
refine(YVP YA s s t ev rec 84 _ ltac:(cbn;tauto) (reached_root _ _)Fetch Ms Fr Gap(YcE s ev rec St)Hand _ Run).
intros h z r At E Body Good.
destruct(Handler h z r At E Body Good)as(((Stack&Obs) &Bz) &Slot).
destruct(Y6F z ev rec Fr Gap Stack)as(_&_&Cells).
unfold Yj in Slot;now rewrite<-Slot.
Qed.
End QcKL.
Module QcKM.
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
Import QbMS QbHy QbHz QT QLY QcKJ QcKK Qav Qfa Qb0 QaJ Qaj QcKL QQ Qai Qaf QJ QaV Qaa QN QG Qac.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yi0y lower(s:S)(ev rec:word 64):=forall h,reached YA s(Yi guestFn_op_sload)h ->Yl h=Yl s ->Yfwd h lower.
Theorem Yi0z input ctxt s0 k(s t:S)ev rec lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA s ->evaluate(YA,s)=(None,t) ->lower<=clock t ->Yaz s ev rec ->Yi0y lower s ev rec ->storage_read_frames s ev rec.
Proof.
intros D start U P Sys Run Time Live Cache h Body E bs pl rows n bo arr tx log builder msg fence first a b L.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
pose proof(proj1 L)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs0&Ts&_).
rewrite(YBN s h _(YP _ _(proj1 M)_ _ Sys)Body)in Bs0.
assert(EndTime:lower<=clock(snd(evaluate(YA,s))))by(rewrite Run;exact Time).
pose proof(Yfwe start _ rec lower M Base(Yn _ _ _ _ _ _ Sys Body)U P(Cache h Body E))as Writers.
pose proof(Yfit start _ rec lower M Base(Yn _ _ _ _ _ _ Sys Body)
(N.le_trans _ _ _ EndTime(YaO _ _ _ _ Body))U P(fun x z v sp At Ptr Bound End T=>Yfiw input ctxt s0 k x(w2n rec)D(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Sys Body)At)
(YcE s ev rec Live)(Yi0u input ctxt s0 k s x z sp lower v bs(w2n rec)D M Base Sys(Yn _ _ _ _ _ _ Body At)U P Bs0 ltac:(lia)Ptr T End(YcE s ev rec Live)Bound(Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(Yi0w input ctxt s0 k s _ rec bs pl rows n bo arr tx log builder msg fence first ev
D M Sys Body Bs0 ltac:(lia)Sites)as Frames.
exact Frames.
Qed.
End QcKM.
Module QuH.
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
Import QbHr QT Qag Qko Qb0 QaJ Qap QbK Qaj Qa7 Qwo QCC QjX QcJz QdE QQ Qab Qc9 QJ Qac Qah Qaa QN QZm QG Qaz Qbv QcJp QcKM QLY QbMV Qq8 Qai Qaf.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Y1I(start s:S)(ev rec:word 64):=exists bs pl rows n bo arr tx log builder msg fence first a b,Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b/\
YOf start(Yl s)bs pl rows n bo arr tx log builder msg fence first.
Theorem Yi10 input ctxt s0 k(s t:S)ev rec lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA s ->evaluate(YA,s)=(None,t) ->lower<=clock t ->Yaz s ev rec ->YH ev ->Y1I start s ev rec ->Yi0y lower s ev rec.
Proof.
intros D start U P Site Run Time St Fr(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&a&b&L&Head)h At E.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
pose proof(proj1 L)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
pose proof(Yfw input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(Yol s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)E)
(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rh.
destruct(Ylm input ctxt s0 k s _ _ D Site At)as(block&B&Sk).
rewrite(YBN s h _(proj1 Ms)At),Bs in B;injection B as<-.
assert(G:globals h=globals s)by exact(f_equal(@globals _ _)E).
assert(TimeS:lower<=clock(snd(evaluate(YA,s))))by(rewrite Run;exact Time).
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
refine(Yhyb input ctxt s0 k s h lower D M Site At TimeS U P _).
refine(Yfwy start h bs pl rows n bo arr tx log builder msg fence first Mh Order _).
refine(YgFx start h bs pl rows n bo arr tx log builder msg fence first ev kb a b Mh Rh _ Fr _
ltac:(change sourceBase with 2701131776 in Lo;lia)Space Sk Order _).
- rewrite G;exact(proj1(proj1 St)).
- rewrite G;exact Key.
- rewrite E;exact Head.
Qed.
End QuH.
Module QcKN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QbHr QbHm QbHb QbEk QbHc QbEl QbHn QT Qa2 Q9f Qfa FirstDirectRows Qvl Qap QFy QbNM Qh2 QaU Qor QjX QdE QQ Qa6 Qfb Qg2 QdT QJ QN SiteTracker Qaz Qbv Qad.
Import Qab QrR QZ QY Qbe Qei QbN2 QdN QhC QbYA QkJ QVx Qah QbK Qbn Qac.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import list.
Import ListNotations.
Local Example warm_globals:forallb(fun k=>call_global_check k(enabled(YFr k))(Yi guestFn_warm_storage_key))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import ListNotations.
Import Qao Qj2 QcJz QcJg QcJo QTG.
Local Lemma storage_lookup_body:FLOOKUP Yh(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yfz,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh.
Definition Yi11 {F}(h:state 64 F)(rec:word 64)bs pl rows n bo arr tx log builder msg fence first ev:=forall site x args b ls rt z v,lreach(Yi guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->sinv bs pl rows n bo arr tx log builder msg fence first ev x ->YdA h x ev rec ->YhyV(set_locals ls(dec_clock x))msg.
Theorem Yi12 {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r:mapped h ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(Yi guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yak bs tx ->YO7 h rec bs pl rows n bo arr tx log builder msg fence first ev ->Yi11 h rec bs pl rows n bo arr tx log builder msg fence first ev ->qbb h ev rec h ->evaluate(Yi guestFn_op_sload,h)=(r,t) ->Yaf r ->qbb h ev rec t/\Yj t msg 32=Yj h msg 32.
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames World Live Run Good.
pose proof(All _ _(reached_root _ _))as Sk.
pose proof(proj1 Rh)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
change(w2n Yz)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fits:w2n(YE bs)+52<=scratchStart)by(destruct Order;lia).
assert(Off:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Low:w2n(msg+n2w 32)%w+8<=scratchStart)by lia.
set(Q:=fun y:state 64 F=>qbb h ev rec y/\Yj y msg 32=Yj h msg 32).
assert(Move:forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y _ Eq _ _(B&Ptr);split;[exact(Ypi h x y ev rec Eq B)|unfold Yj;rewrite(f_equal(@fst _ _)Eq:memory y=memory x);exact Ptr]).
refine(Y06(Yi guestFn_op_sload)h Q Move YhzS _ M YhzT r t(conj Live eq_refl)Run _).
2:{ destruct r;[exact Good|contradiction]. }
intros site f args Ch Here.
unfold YhzS in Ch;apply orb_true_iff in Ch as[Other|Ch].
{ apply orb_true_iff in Other as[Stack|Read].
- apply Ytu;intros x b ls rt o z At(W&Ptr)En Body Flow.
split;[exact(YVV _ h h ev rec site f args M Fr Gap Stack Here x b ls rt o z At W En Body Flow)|].
destruct(YUL x ev rec _ Fr Gap(proj1(proj1 W))Low)as(Clear&_&Sx).
exact(eq_trans(proj2(proj2(YCq _ h ev rec _ _ M Fr Gap Clear site f args Stack Here x b ls rt o z At Sx En Body Flow)))Ptr).
- intros x b ls rt o z At W(vs&VsArgs&Lk&_)Body Flow.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Move x z(path_mapped _ _ _ _ M(Yac _ _ _ _ At)) (YbV 5 f Read vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W). }
unfold YhzR in Ch;apply orb_true_iff in Ch as[Ch|Ch].
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(W&Keep)En Body Flow.
pose proof(YcE x ev rec(proj1(proj1 W)))as Floor.
destruct(Ywr guestFn_op_sload h x z site args b ls rt o kb
ltac:(unfold YFz;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
split;[|rewrite<-Keep;apply Words;right;lia].
refine(YCh h x z ev rec Fr Gap _ _(proj1 W)(proj2 W));[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit(N.le_trans _ _ _ Floor A)))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At(W&Keep)En Body Flow.
pose proof(YcE x ev rec(proj1(proj1 W)))as Floor.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeH f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
destruct Ch as[->|Writers].
+pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YJB)as ->.
pose proof(All _ _(Yac _ _ _ _ At))as K.
destruct(YKi(set_locals ls(dec_clock x))z v(YE bs)C K
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia)Body)as(G&_&_&_&Words&_).
split;[|rewrite<-Keep;apply Words;right;destruct Order;lia].
refine(YCh h x z ev rec Fr Gap _ _(proj1 W)(proj2 W));[intros k _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits(N.le_trans _ _ _ Floor A)))).
+destruct(YfiU h x bs pl rows n bo arr tx log builder msg fence first ev kb a b0 site f args
M Rh Ev Fr Kb Lo Hi Sk Order At Here Writers)as(Mx&R& (E&K) &Links).
pose proof(YhM x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
destruct Writers as[->| ->].
*pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En Yv7)as ->.
split.
2:{ exact(eq_trans(YhyB(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first ev v
Mx Fr E K Links Order R' Body)Keep). }
refine(YCh h x z ev rec Fr Gap _ _(proj1 W)(proj2 W)).
-- intros k In;exact(YbI k _(@YmU F k)_(proj1(forallb_forall _ _)warm_globals k In)
(set_locals ls(dec_clock x))z _ C Body).
-- intros addr A;exact(YfaX(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v
Mx R' E Fr Links K Order Body addr(N.le_trans _ _ _ Floor A)).
*pose proof(Frames site x args b ls rt z v At Here En Body(conj Mx(conj R(conj(conj E K)Links)))(proj1 W))as H.
pose proof(World site x args b ls rt z v At Here En Body(conj Mx(conj R(conj(conj E K)Links)))(proj1 W))as Wsite.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En storage_lookup_body)as ->.
destruct(proj1(proj2(proj1(proj1 W))))as(base&cap&top&_&_&Ptr&_).
assert(Scratch:FLOOKUP(globals z)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr")).
{ rewrite Ptr;exact(YfhX(set_locals ls(dec_clock x))z top v Mx Ptr Body). }
split.
2:{ exact(eq_trans(YhyW(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first v
Mx R' K Order Wsite Body)Keep). }
refine(YCh h x z ev rec Fr Gap _ _(proj1 W)(proj2 W)).
-- exact(Yfid(set_locals ls(dec_clock x))z _ C Body Scratch).
-- exact(Yfab(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first(w2n rec)v
Mx R' K Order(YcE x ev rec(proj1(proj1 W)))
(Yfhh(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first(w2n rec)Mx R' K Order(YcE x ev rec(proj1(proj1 W)))H)Body).
Qed.
End QcKN.
Module QcKO.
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
Import Qh8 QY QT Qag Qko Qfa Qb0 Qan QaJ Qap QaF QbK Qaj Qa7 Qwo QCC QjX QrR QcKL QdE QQ Qab Qc9 QJ Qac Qah QTG QcKN QUV Qaa QN QG Qaz Qbv.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example load_keeps_bs:keeps_key(strlit "bs")Ydm YA=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yi13 input ctxt s0 k(s t:S)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(YA,s)=(None,t) ->Yaz s ev rec ->Yad s ev ->YH ev ->w2n rec+104<=w2n ev ->Yl3 bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n bs ->storage_read_frames s ev rec ->(forall h,reached YA s(Yi guestFn_op_sload)h ->Yl h=Yl s ->Yi11 h rec bs pl rows n bo arr tx log builder msg fence first ev) ->Yj t msg 32=Yj s msg 32.
Proof.
intros D start Site Fetch Run St Buf Fr Gap(e&rr&a&b&_&_&_& (E0&_) &L)Sponge Frames World.
pose proof St as((A0&_) &_).
unfold YF in E0,A0;rewrite A0 in E0;injection E0 as<-.
assert(Below:w2n(msg+n2w 32)%w+8<=scratchStart).
{ apply(Yhz6 s msg);exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1 L)Sponge). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
pose proof(proj1 L)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
pose proof(Yfw input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YUL s ev rec _ Fr Gap St Below)as(_&Hand&_).
refine(YVP YA s s t ev rec 84 _ ltac:(cbn;tauto) (reached_root _ _)Fetch Ms Fr Gap(YcE s ev rec St)Hand _ Run).
intros h z r At E Body Flow.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
assert(Live:qbb s ev rec h)by exact(Yg6 s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf)).
pose proof(Yol s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)E)
(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rh.
assert(All:forall p u,reached(Yi guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u A;pose proof(Yn _ _ _ _ _ _ At A)as R.
destruct(Ylm input ctxt s0 k s p u D Site R)as(block&B&K).
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)load_keeps_bs R))in B.
rewrite Bs in B;injection B as<-;exact K. }
assert(KeyH:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb)).
{ rewrite(f_equal(@globals _ _)E:globals h=globals s);exact Key. }
pose proof(Yi12 h z bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r Mh Rh(proj1(proj1(proj1(proj1 Live))))Fr Gap KeyH ltac:(change sourceBase with 2701131776 in Lo;lia)Space All Order(Frames h At E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh) (World h At E)
(conj(conj(proj1(proj1 Live))(fun addr _=>eq_refl))(proj2 Live))Body Flow)as(((Stack&Obs) &Bz) &Slot).
refine(YXw z ev rec _ _ Below Stack _).
unfold Yj in Slot;rewrite(f_equal memory E:memory h=memory s)in Slot.
exact Slot.
Qed.
End QcKO.
Module QcKP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ4 Qjp QbHl QbHm QbTA QbEl QT Qko QLY QuH Qb0 QaJ Qap Qaj Qwo QCC Qh2 QdE QQ Qab Qai Q2M Qao QJ Qac Qah QcKN QcJr Qaa QaI QN Qas SiteTracker QG Qae QcF.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yh.
Import lemmas.
Import alignment.
Import alignment.
Import list.
Import ListNotations.
Local Opaque evaluate.
Definition Yi14 {F}(s:state 64 F)msg:=forall hp ws item,YbX s hp ws item ->w2n ws<=w2n msg/\Yaw(Yhye msg)item.
Theorem Yi15 input ctxt s0 k lower sys ev rec msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YA,sys))) ->Yaz sys ev rec ->YH ev ->Y1I start sys ev rec ->Yi14(Yl sys)msg ->forall h,reached YA sys(Yi guestFn_op_sload)h ->Yl h=Yl sys ->forall bs pl rows n bo arr tx log builder fence first,Yao h bs pl rows n bo arr tx log builder msg fence first ->Yi11 h rec bs pl rows n bo arr tx log builder msg fence first ev.
Proof.
intros D start Site U P Cut St Fr(bs&pl&rows&n&bo&arr&tx&log&builder&other&fence&first&a&b&L&Head)Gap h At E b1 p1 r1 n1 o1 a1 t1 l1 g1 f1 i1 R1 site x args bd ls rt z v Lex Call En Run _ _.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
pose proof(proj1 L)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yjv input ctxt s0 k sys D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
pose proof(Yfw input ctxt s0 k sys bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(Yol sys h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)E)
(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rh.
destruct(Ylm input ctxt s0 k sys _ _ D Site At)as(block&B&Sk).
rewrite(YBN sys h _(proj1 Ms)At),Bs in B;injection B as<-.
assert(G:globals h=globals sys)by exact(f_equal(@globals _ _)E).
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(Yc2 _ _ _ _(proj1 Mh)Lex)as C.
assert(Fn:FLOOKUP Yh(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yfz,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Enter:reached(Yi guestFn_op_sload)h Yfz(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact(Yac _ _ _ _ Lex)|].
clear -Call En;destruct site;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];
[eapply called_run|eapply bound_run];exact En. }
refine(Yhyh input ctxt s0 k lower sys _ msg D Site(Yn _ _ _ _ _ _ At Enter)U P Cut _).
intros y Inside.
pose proof(Yn _ _ _ _ _ _ Enter(Yac _ _ _ _ Inside))as ToY.
destruct R1 as(h0&_&_&_&Ptr&_&Bound&_&_&_&Size0&First0&_).
destruct(YgIq h y h0(proj1 Mh)Ptr Bound ToY)as(top&Htop&Grow&Max).
destruct(Head kb Key)as(ws&item&Work&_&Prefix).
destruct(proj1 Prefix)as(oldhp&_&_&_&_&Ready0).
destruct(Gap oldhp ws item Ready0)as(Low&Sep).
assert(Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite G).
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact(proj1(proj1 St))).
change sourceBase with 2701131776 in Lo.
rewrite<-E in Prefix.
pose proof(Yfaq(Yl h)h ws item kb bs pl rows n bo arr tx log builder other fence first Prefix ltac:(lia)Space Order eq_refl eq_refl eq_refl(fun _ _ _ _=>eq_refl))as Input.
pose proof(YX5 h bs pl rows n bo arr tx log builder other fence first ev kb a b Rh ltac:(lia)Space)as Ready.
destruct(QbHl.YfiT h bs pl rows n bo arr tx log builder other fence first ev kb Mh(proj1 Rh)Ev Fr(proj2(proj2 Rh))Kb ltac:(lia)Space Sk Order Ready x site(strlit "get_storage")args Lex Call(or_intror eq_refl))as((_&_& (_&Skx) &_) &Out).
pose proof(proj1(proj2 Input))as Apart.
pose proof(Yfam x(set_locals ls(dec_clock x))ws item bs pl rows n bo arr tx log builder other fence first(Out eq_refl ws item Input)Apart Order eq_refl eq_refl eq_refl(fun _ _=>eq_refl))as Layout.
destruct(Yfan(set_locals ls(dec_clock x))y ws item bs pl rows n bo arr tx log builder other fence first
Ycq[Var Local(strlit "addr");Var Local(strlit "key")] (path_mapped _ _ _ _ Mh Enter)Apart Layout Skx Order Inside(conj eq_refl eq_refl))as(last&Heap&_&Limit&_&Cache).
unfold Yo in Htop,Heap;rewrite Htop in Heap;injection Heap as<-.
exists ws,item,top;refine(conj Work(conj Htop(conj Max(conj Cache(conj Low(conj _ Sep))))));lia.
Qed.
Import QY QaF Qan QcKM QcKO QbK Qh8.
Theorem Yi16 input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(YA,s)=(None,t) ->Yaz s ev rec ->Yad s ev ->YH ev ->w2n rec+104<=w2n ev ->Yl3 bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n bs ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->Y1I start s ev rec ->Yi14(Yl s)msg ->Yj t msg 32=Yj s msg 32.
Proof.
intros D start Site Fetch Run St Buf Fr Gap Warm Sponge U P Time Head Apart.
pose proof(Yi10 input ctxt s0 k s t ev rec lower D U P Site Run Time St Fr Head)as Cache.
refine(Yi13 input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first
D Site Fetch Run St Buf Fr Gap Warm Sponge(Yi0z input ctxt s0 k s t ev rec lower D U P Site Run Time St Cache)_).
intros h At E.
refine(Yi15 input ctxt s0 k lower s ev rec msg D Site U P _ St Fr Head Apart
h At E bs pl rows n bo arr tx log builder fence first _).
- rewrite Run;exact Time.
- destruct Warm as(e&r&aa&ak&_&_&_&_&L).
exact(proj1(Yol s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)E)
(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)).
Qed.
End QcKP.
Module QcKQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QbgV QKS QbHl QbHm QbHn QT Quw FirstDirectRows Qvl Qap Qh2 QaU Qor QjX QcJz QdE QQ Qa6 Qbb Qfb Qab QdT Qao QJ QcK4 QaI QN SiteTracker Qaz Qbv.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Theorem Yi17 {F} sel(h x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r:let Pass:=fun s t=>Yk6 s t bs tx msg fence first sel in
mapped h ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(Yi guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yak bs tx ->YhzR f=true ->lreach(Yi guestFn_op_sload)h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->qbb h ev rec x ->Pass h x ->
(f=strlit "get_storage" ->forall v,r=Some(panSem.Return v) ->Pass x z) ->Pass x z.
Proof.
intros Pass M Links Ev Fr Kb K88 KB All Order Allow At Here En Body Flow Bank P Get.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
assert(RM:Yao x bs pl rows n bo arr tx log builder msg fence first)by exact(proj1(P _(proj1 Links))).
pose proof RM as(hp&old&fresh&warm&Ptr&_&Lim&BT&TF&FM&MF&FH&_).
pose proof Order as(Lo&Hi).
pose proof(All _ _(Yac _ _ _ _ At))as Sx.
assert(Buf:globals z=globals x ->
(YdH x z(w2n kb)32 \/YdH x z(w2n(YE bs))52) ->Pass x z).
{ intros G W;refine(YhPz x z _ _ _ _ _ _(YJp x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order G D B _)_).
- intros p End A H;destruct W as[Key|Block];auto.
- intros p High End;destruct W as[Key|Block];[apply Key|apply Block];right;lia. }
unfold YhzR in Allow;apply orb_true_iff in Allow as[Key|Other].
- apply bool_decide_spec in Key;subst f.
destruct(Ywr guestFn_op_sload h x z site args body ls rt r kb
ltac:(unfold YFz;cbn[List.In];tauto)(proj1 M)Kb ltac:(change(w2n hp<=scratchStart)in Lim;lia)At Here En Body Flow)as(G&W).
exact(Buf G(or_introl W)).
- apply bool_decide_spec in Other.
assert(Quiet:YeH f=true)by(destruct Other as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
destruct Other as[->|[->| ->]].
+pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YJB)as ->.
destruct(YKi(set_locals ls(dec_clock x))z v(YE bs)C Sx
ltac:(pose proof(w2n_lt tx);lia)Body)as(G&_&_&_&W&_).
exact(Buf G(or_intror W)).
+pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En Yv7)as ->.
pose proof(YX5 h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(YfiS h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr(proj2(proj2 Links))Kb K88 KB(All _ _(reached_root _ _))Order Cold x site _ args At Here(or_introl eq_refl))as((_&_&_&L) &_&Ready).
destruct(Ready eq_refl)as(fl&a' &b' &Car&_).
set(c:=set_locals ls(dec_clock x)).
refine(Yim x c z bs tx msg fence first _(Yon x c _ _ _ _ _ _ eq_refl)_).
pose proof(Yhzl c z bs pl rows n bo arr tx log builder msg fence first ev fl a' b' v
ltac:(lia)Mx Fr(proj1(proj1(proj1(proj1 Bank))))Sx(Yiv x c fl ev a' b' eq_refl Car)L
Order(YhM x c _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl eq_refl)Body)as AllWords.
intros X Init;destruct(AllWords X Init)as(Post&Keep);split;[exact Post|].
intros ptr len addr Owned _;exact(Keep ptr len addr Owned Logic.I).
+exact(Get eq_refl v eq_refl).
Qed.
End QcKQ.
Module QcKR.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QPl QanQ QmO QT QtI QzE Qet Qj0 Qao Qac QN SiteTracker.
Import QbN3 Qe8 QEL QJ QQ Qah Qap Qce QaU Qbn Qad QoF.
Import Parameters.
Import Qaa Qei Qab.
Open Scope N_scope.
Import string.
Import Ast.
Local Opaque evaluate Yh guestAst.
Lemma Yi18 {F}(h t x z:state 64 F)ev rec site args body ls rt r v:mapped h ->YH ev ->Ya5 z ev rec ->evaluate(Yi guestFn_op_sload,h)=(r,t) ->Yaf r ->lreach(Yi guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->forall p,w2n p+8<=scratchStart ->memory t p=memory z p.
Proof.
intros M Fr St Run Good At Here En Body.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(YQ _ _ _ _ Body Mx)as Mz.
destruct(Yyn YfyH(strlit "get_storage") (Yi guestFn_op_sload)YfyI h x site args eq_refl At Here)as(mid&Prefix&Rest).
unfold YfyI in Rest.
apply YgU in Rest;destruct Rest as[[-> ->]|(p&l&ty&w&u&_&_&_&_&Later)].
2:{ exfalso;refine(YmK _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity. }
destruct(evaluate(YfyI,mid))as[out last]eqn:Exit.
destruct(YrC _ _ _ _ _ Prefix out last Exit)as(end_&Whole&Same).
rewrite Run in Whole;injection Whole as<- <-.
cbn[YN]in Here;destruct Here as(_&Ha);subst args.
destruct En as(vs&Args&Look&Left).
unfold YfyI in Exit;rewrite evaluate_eqn in Exit;cbn[evaluate_body]in Exit.
rewrite Args,Look in Exit;destruct(clock mid=?0)eqn:Zero;[apply N.eqb_eq in Zero;contradiction|].
rewrite fix_clock_evaluate,Body in Exit.
destruct(_&&_)%bool in Exit.
- lazymatch type of Exit with context[evaluate(?q,?s)]=>set(tail:=q)in*;set(entry:=s)in*end.
destruct(evaluate(tail,entry))as[result y]eqn:Post;injection Exit as<- <-.
destruct(Ytj tail entry y ev rec 5 result
ltac:(vm_compute;reflexivity)Mz Fr St Post ltac:(destruct result;[exact Good|contradiction]))as(_&_&Words).
intros p Hi;rewrite(f_equal fst Same:memory t=memory y);exact(Words p Hi).
- injection Exit as<- <-;destruct Good.
Qed.
End QcKR.
Module QcKS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QKS QbHr QT Qap QaU QjX QrR QcJz QdE QQ Qa6 Qxn Qao QJ QcKQ Qm3 QN SiteTracker QEL Qaz Qbv Qae.
Import QcKR QbNM Qfb QdT Qkk Qaq Qah QaR Qab.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Definition Yi19 {F}(x z:state 64 F)bs tx msg fence first(sel:word 64->N->Prop):=forall X,Y7 x bs tx msg fence first X ->forall b len addr,X b len ->sel b len ->w2n msg+176<=w2n b ->YB b len addr ->memory z addr=memory x addr.
Theorem Yi1A {F} sel(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o:let Pass:=fun s t=>Yk6 s t bs tx msg fence first sel in
mapped h ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(Yi guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yak bs tx ->YO7 h rec bs pl rows n bo arr tx log builder msg fence first ev ->
(forall x z site args body ls rt v,lreach(Yi guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->qbb h ev rec x ->Pass h x ->Yi19 x z bs tx msg fence first sel) ->qbb h ev rec h ->evaluate(Yi guestFn_op_sload,h)=(o,t) ->Yaf o ->Yi19 h t bs tx msg fence first sel.
Proof.
intros Pass M Links Ev Fr Gap Kb Lo Hi All Order Frames Get Q Run Good.
 
set(Done:=Yi19 h t bs tx msg fence first sel).
set(I:=fun x=>Pass h x \/Done).
assert(End:I t).
2:{ destruct End as[PassT|Result];[intros X R;exact(proj2(PassT X R))|exact Result]. }
refine(proj2(YhzW I h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o
M Links Ev Fr Gap Kb Lo Hi All Order Frames _ _ _(or_introl(Yon h h _ _ _ _ _ _ eq_refl))Q Run Good)).
- intros x z E D B[Prior|Result];[left|now right].
refine(Yim h x z _ _ _ _ _ _ Prior(YhPz x z _ _ _ _ _ _ _ _)).
+intros owns R;refine(Yi0 x z _ _ _ _ _ owns R D B _ _).
*intros k _;now rewrite(f_equal snd E:globals z=globals x).
*intros addr _;now rewrite(f_equal fst E:memory z=memory x).
+intros addr _ _;now rewrite(f_equal fst E:memory z=memory x).
- intros site f args Stack Here x body ls rt r z At(Bank&Prior)En Body Flow.
split;[exact(YVV _ h h ev rec site f args M Fr Gap Stack Here x body ls rt r z At Bank En Body Flow)|].
destruct Prior as[Prior|Result];[left|now right].
destruct(YDF _ h x ev rec M Fr site f args Stack Here x body ls rt r z At(conj(proj1(proj1(proj1 Bank)))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(_&Keys&LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
refine(Yim h x z _ _ _ _ _ _ Prior(YhPz x z _ _ _ _ _ _ _(fun u _ H=>LowW u H))).
intros X Tx.
pose proof Tx as(hp&_&_&_&Hp&A&Lim&_).
refine(Ytw x z bs tx msg fence first X hp hp Tx _).
constructor;[exact Hp|unfold Yo;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim).
- intros x z(site&f&args&body&ls&rt&r&Writer&At&Here&En&Body&Flow)Bank[Prior|Result]Keys Words;[|now right].
destruct(bool_decide(f=strlit "get_storage"))eqn:Test.
{ apply bool_decide_spec in Test;subst f;right.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeH(strlit "get_storage")=true)by(vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
pose proof(YCh h x z ev rec Fr Gap Keys Words(proj1 Bank)(proj2 Bank))as Bz.
pose proof(Yi18 h t x z ev rec site args body ls rt o v M Fr(proj1(proj1(proj1 Bz)))Run Good At Here En Body)as Last.
intros X R base len addr Own Sel Floor Cell.
destruct(Prior X R)as(Rx&Eq).
rewrite Last.
- rewrite(Get x z site args body ls rt v At Here En Body Bank Prior X Rx base len addr Own Sel Floor Cell).
exact(Eq base len addr Own Sel Floor Cell).
- destruct R as(top&_&_&_&_&_&Bound&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(proj2(proj2(Bounds base len Own)))as Fit;change(w2n top<=scratchStart)in Bound.
unfold YB in Cell;lia. }
left;refine(Yim h x z _ _ _ _ _ _ Prior(Yi17 sel h x z bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r
M Links Ev Fr Kb Lo Hi All Order Writer At Here En Body Flow Bank Prior _)).
intros ->;discriminate Test.
Qed.
End QcKS.
Module QcKT.
Import QXX.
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
Import QY QT QU Qe5 Qb0 QaJ QZ Qap QaU Qgv QQ Qbk QaE QJ Qac Qah Qil QN QGf Qat Qgx.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate dispatcher.
Import extra.
Theorem Yi1B {F}(s t:state 64 F)ev rec l op name body:
(exists n,YfU(n2w op)dispatcher=Some(n,Some(handler_leaf name))) ->FLOOKUP Yh name=Some([], (body,One)) ->eval s Yaq=Some(ValWord(n2w op)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
(forall h y o,reached YA s(body)h ->Yl h=Yl s ->evaluate(body,h)=(o,y) ->Yaf o ->placeP y ev rec l) ->evaluate(YA,s)=(None,t) ->placeP t ev rec l.
Proof.
intros Route Fn Fetch M Fr Gap WW Call.
pose proof(YiN _ s s t(n2w op)(proj1 M)(reached_root YA s)Fetch Call)as DL.
assert(Hop:Ya(YaZ s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Action:forall z r,evaluate(dispatcher,YaZ s(n2w op))=(r,z) ->Yaf r ->placeP z ev rec l).
{ intros z r Run Fl.
assert(Done:forall h t' o,reached YA s(body)h ->Yl h=Yl s ->evaluate(body,h)=(o,t') ->Yl z=Yl t' ->QaU.Yaf o ->placeP z ev rec l).
{ intros h t' o At En Exec End Flow.
exact(placeP_data t' z ev rec l(f_equal(@Yy _)End) (WW h t' o At En Exec Flow)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YzH _ s(YaZ s(n2w op))z op _ _ rv Route Fn(proj1 M)Hop DL Run)as(h&t' &value&At&En&Exec&End).
exact(Done h t' _ At En Exec End I).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YzG _ s(YaZ s(n2w op))z op _ _ exn Route Fn(proj1 M)Hop DL Run)as(h&t' &At&En&Exec&End).
exact(Done h t' _ At En Exec End eq_refl).
}
set(en:=YaZ s(n2w op)).
destruct(YaL YI YA s)as(kk&W).
destruct(Yha s t(n2w op)kk(proj1 M)Fetch Call W)as(z&j&Cost& [(rv&Run& -> &_)|(exn&h0&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz&Pz&Lxz);pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YnS entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(Yep u t ev rec(f_equal(@Yy _)End)(Y7o entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+intros b1 c1 Bb Cc;unfold Yj in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+unfold Yj;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.
Theorem Yi1C {F}(s t:state 64 F)ev rec l op:List.In op YA5 ->eval s Yaq=Some(ValWord(n2w op)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
(forall h y o,reached YA s(Yi(Yt7 op))h ->Yl h=Yl s ->evaluate(Yi(Yt7 op),h)=(o,y) ->Yaf o ->placeP y ev rec l) ->evaluate(YA,s)=(None,t) ->placeP t ev rec l.
Proof.
intros Byte.
exact(Yi1B s t ev rec l op(Yfb6 op) (Yi(Yt7 op))
(YFW op Byte)(YFV op Byte)).
Qed.
End QcKT.
Module QcKU.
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
Import QkL QKS QbXw Qc7M QbYB Qc7p QT Qag Qko QuH QcKM Qgq Qfa Qes QaJ Qap QbK Qaj Qa7 Qwo QCC QaU Qgv QjX QrR QcKL QcJz QdE QQ QbS QbO Qs5 Qab Qai Qc9 Qao QJ Qac Qah QcKS QTG QcKT QUV QeN Qkk Qaa QN Qaq SiteTracker QG QkJ Qaz Qbv.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example load_keeps_bs:keeps_key(strlit "bs")Ydm YA=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yi1D(s:S)lower bs tx msg fence first ev rec tail:=let sel:=fun b len=>exists p r,List.In(p,r)((ev,rec)::tail) /\Yev s p b len in
let Pass:=fun x y=>Yk6 x y bs tx msg fence first sel in
forall g,reached YA s(Yi guestFn_op_sload)g ->Yl g=Yl s ->forall x z site args body ls rt v,lreach(Yi guestFn_op_sload)g site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->qbb g ev rec x ->Pass g x ->Yi19 x z bs tx msg fence first sel.
Theorem Yi1E input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(YA,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->Y1I start s ev rec ->nested_frames root stack((ev,rec)::tail) ->Yad s ev ->Ycr s bs tx msg fence first((ev,rec)::tail) ->YeT s t bs tx msg fence first ->Yi1D s lower bs tx msg fence first ev rec tail ->xinv ev rec tail l t/\Yd1 s t ev rec/\
(forall p,Yed s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Site Fetch Run X Fr Gap L U P Time Head Nest Buf C Move Get.
pose proof X as(St&_&Place).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
pose proof(proj1 L)as(hp&old&fresh&warm&Hp&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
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
destruct(Yi0x input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first a b
D Site Fetch Run St Buf Fr Gap L Frames)as(((_&Obs) &_) &_).
set(sel:=fun base len=>exists p r,List.In(p,r)((ev,rec)::tail) /\Yev s p base len).
set(I:=fun x:S=>placeP x ev rec l/\
forall p,YlY ev rec p ->w2n rec<=w2n p ->cellP s ev rec p(memory s p) ->cellP x ev rec p(memory s p)).
assert(Handler:forall g y r,reached YA s(Yi guestFn_op_sload)g ->Yl g=Yl s ->evaluate(Yi guestFn_op_sload,g)=(r,y) ->Yaf r ->Yi19 g y bs tx msg fence first sel/\I y).
{ intros g y r Hit E Act Flow.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mg.
pose proof(Yol s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)E)
(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rg.
assert(Q:qbb g ev rec g).
{ destruct(Yg6 s s g ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))as((Sg&_) &Bg).
exact(conj(conj Sg(fun _ _=>eq_refl))Bg). }
assert(Kg:FLOOKUP(globals g)(strlit "evm_key_buf")=Some(ValWord kb))by(rewrite(f_equal(@globals _ _)E:globals g=globals s);exact Key).
assert(Sg:forall p u,reached(Yi guestFn_op_sload)g p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(intros p u At;exact(Sk p u(Yn _ _ _ _ _ _ Hit At))).
split.
{ refine(Yi1A sel g y bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
Mg Rg(proj1(proj1(proj1(proj1 Q))))Fr Gap Kg LoK Space Sg Order(Frames g Hit E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rg)_ Q Act Flow).
intros x z site args body ls rt v Lex Call En Body.
refine(Get g Hit E x z site args body ls rt v Lex Call En Body _).
assert(Enter:reached(Yi guestFn_op_sload)g body(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact(Yac _ _ _ _ Lex)|].
clear -Call En;destruct site;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];
[eapply called_run|eapply bound_run];exact En. }
exact(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Hit Enter)Run Body)). }
refine(proj2(YhzX I g y bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
Mg Rg(proj1(proj1(proj1(proj1 Q))))Fr Gap Kg LoK Space Sg Order(Frames g Hit E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rg)_ _ _ _ Q Act Flow)).
- intros x z Eq(B&W);split;[exact(placeP_data x z ev rec l Eq B)|].
intros p Cl Hi Cell;exact(cellP_data x z ev rec p _ Eq(W p Cl Hi Cell)).
- intros site f args Stack Here x body ls rt o z At(Banks&B&W)En Body Good.
split;[exact(YVV _ g g ev rec site f args Mg Fr Gap Stack Here x body ls rt o z At Banks En Body Good)|].
split;[exact(Y3R _ g ev rec l Mg Fr Gap site f args Stack Here x body ls rt o z At B En Body Good)|].
intros p Cl Hi Cell;exact(YCq _ g ev rec p _ Mg Fr Gap Cl site f args Stack Here
x body ls rt o z At(W p Cl Hi Cell)En Body Good).
- intros x z Banks(B&W)Keys Words.
split;[exact(proj1(YhaI x z ev rec l Fr Gap(conj B(proj2 Banks))Keys Words))|].
intros p Cl Hi Cell;exact(YgT9 x z ev rec p _ Fr Gap Hi(W p Cl Hi Cell)Keys Words).
- split;[exact(placeP_data s g ev rec l(f_equal(@Yy _)E)(conj St Place))|].
intros p _ _ Cell;exact(cellP_data s g ev rec p _(f_equal(@Yy _)E)Cell). }
pose proof(Yi1C s t ev rec l 84 ltac:(cbn;tauto)Fetch Ms Fr Gap(fun g y r Hit E Act Flow=>proj1(proj2(Handler g y r Hit E Act Flow)))Run)as Post.
pose proof(YcE s ev rec St)as Low.
assert(Keep:forall p,Yed s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
{ intros addr A High.
destruct(YEw s root stack ev rec tail l hp Nest X Hp Lim addr A High)as(Clear&Hand&_&Above&Live).
refine(YVP YA s s t ev rec 84 _ ltac:(cbn;tauto) (reached_root _ _)Fetch Ms Fr Gap Low Hand _ Run).
intros g y r Hit E Act Flow;exact(proj2(proj2(Handler g y r Hit E Act Flow))addr Clear Above Live). }
assert(Heap:forall p r,List.In(p,r)((ev,rec)::tail) ->forall base len,Yev s p base len ->forall addr,YB base len addr ->memory t addr=memory s addr).
{ intros p rr Member base len Seg addr Cell.
destruct C as(owns&Rt&All).
destruct(All p rr Member base len Seg)as(Own&Floor).
assert(Below:w2n addr+8<=scratchStart).
{ destruct Rt as(top&_&_&_&_&_&Bound&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(proj2(proj2(Bounds base len Own)))as End.
change(w2n top<=scratchStart)in Bound;unfold YB in Cell;lia. }
destruct(YUL s ev rec addr Fr Gap St Below)as(_&Hand&_).
refine(YVP YA s s t ev rec 84 _ ltac:(cbn;tauto) (reached_root _ _)Fetch Ms Fr Gap Low Hand _ Run).
intros g y r Hit E Act Flow.
destruct(Handler g y r Hit E Act Flow)as(Pass& (Sy&_) &_).
refine(YXw y ev rec addr _ Below Sy _).
destruct(Yon s g bs tx msg fence first sel E owns Rt)as(Rg&Frame).
rewrite(Pass owns Rg base len addr Own(ex_intro _ p(ex_intro _ rr(conj Member Seg)))Floor Cell).
exact(Frame base len addr Own(ex_intro _ p(ex_intro _ rr(conj Member Seg)))Floor Cell). }
pose proof(YhZe s t root stack ev rec tail l bs tx msg fence first hp Ms Run Nest Hp
X C Move Heap Post Obs Keep)as(New&_).
exact(conj New(conj Obs Keep)).
Qed.
End QcKU.
Module QcKV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ4 Qjp Qb6 QbHl Qq8 QbHm QbTA QbEl QT Qko QLY Qb0 FirstDirectRows QaJ Qap Qaj Qwo QCC Qh2 QdE QQ Qab Qai Q2M Qao QJ Qac Qah QcKP QcKS QcKU QcJo QcJr QeN Qkk Qaa QN Qas SiteTracker QG Qae QcF.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yh.
Import lemmas.
Import alignment.
Import alignment.
Import list.
Import ListNotations.
Local Opaque evaluate.
Definition Yi1F {F}(s:state 64 F)(frames:list(word 64*word 64)) :=forall hp ws item,YbX(Yl s)hp ws item ->Yaw(fun base len=>exists p r,List.In(p,r)frames/\Yev s p base len)item.
Theorem Yi1G input ctxt s0 k lower sys ev rec tail bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YA,sys))) ->Yaz sys ev rec ->YH ev ->Ydc sys bs pl rows n bo arr tx log builder msg fence first ev a b ->YOf start(Yl sys)bs pl rows n bo arr tx log builder msg fence first ->Yi14(Yl sys)msg ->Ycr sys bs tx msg fence first((ev,rec)::tail) ->Yi1F sys((ev,rec)::tail) ->Yi1D sys lower bs tx msg fence first ev rec tail.
Proof.
intros D start Site U P Cut St Fr L Head Gap(owns&R0&All)Disjoint. unfold Yi1D. intros h At E
x z site args bd ls rt v Lex Call En Run _ _ _. unfold Yi19. intros X RX base len watch Own Pick High Cell.
pose proof Pick as(p&r&Member&Seg).
destruct(All p r Member base len Seg)as(Old&_).
pose proof R0 as(h0&_&_&_&Ptr&_&Bound&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds base len Old)as(_&SizeB&TopB).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
pose proof(proj1 L)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yjv input ctxt s0 k sys D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
pose proof(Yfw input ctxt s0 k sys bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(Yol sys h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)E)
(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rh.
destruct(Ylm input ctxt s0 k sys _ _ D Site At)as(block&B&Sk).
rewrite(YBN sys h _(proj1 Ms)At),Bs in B;injection B as<-.
assert(G:globals h=globals sys)by exact(f_equal(@globals _ _)E).
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(Yc2 _ _ _ _(proj1 Mh)Lex)as C.
assert(Fn:FLOOKUP Yh(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yfz,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Enter:reached(Yi guestFn_op_sload)h Yfz(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact(Yac _ _ _ _ Lex)|].
clear -Call En;destruct site;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];
[eapply called_run|eapply bound_run];exact En. }
destruct(Head kb Key)as(ws&item&Work&_&Prefix).
destruct(proj1 Prefix)as(oldhp&_&_&_&_&Ready0).
destruct(Gap oldhp ws item Ready0)as(Low&_).
pose proof(Disjoint oldhp ws item Ready0)as Sep.
assert(Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite G).
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact(proj1(proj1 St))).
change sourceBase with 2701131776 in Lo.
rewrite<-E in Prefix.
pose proof(Yfaq(Yl h)h ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix ltac:(lia)Space Order eq_refl eq_refl eq_refl(fun _ _ _ _=>eq_refl))as Input.
pose proof(YX5 h bs pl rows n bo arr tx log builder msg fence first ev kb a b Rh ltac:(lia)Space)as Ready.
destruct(QbHl.YfiT h bs pl rows n bo arr tx log builder msg fence first ev kb Mh(proj1 Rh)Ev Fr(proj2(proj2 Rh))Kb ltac:(lia)Space Sk Order Ready x site(strlit "get_storage")args Lex Call(or_intror eq_refl))as((Mx&Rx& (_&Skx) &_) &Out).
pose proof(YhM x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
refine(YhyX(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first watch v
Mx Rx' Skx Order ltac:(lia)_ _ Run).
- exists X,base,len;exact(conj(Ya4 x(set_locals ls(dec_clock x))_ _ _ _ _ eq_refl X RX)
(conj Own(conj High Cell))).
- refine(dispatch_world_word input ctxt s0 k lower sys _ base len watch D Site(Yn _ _ _ _ _ _ At Enter)U P Cut _).
intros y Inside.
pose proof(Yn _ _ _ _ _ _ Enter(Yac _ _ _ _ Inside))as ToY.
assert(Ph:Yo h h0)by(unfold Yo;rewrite G;exact Ptr).
destruct(YgIq h y h0(proj1 Mh)Ph Bound ToY)as(top&Htop&Grow&Max).
pose proof(proj1(proj2 Input))as Apart.
pose proof(Yfam x(set_locals ls(dec_clock x))ws item bs pl rows n bo arr tx log builder msg fence first(Out eq_refl ws item Input)Apart Order eq_refl eq_refl eq_refl(fun _ _=>eq_refl))as Layout.
destruct(Yfan(set_locals ls(dec_clock x))y ws item bs pl rows n bo arr tx log builder msg fence first
Ycq[Var Local(strlit "addr");Var Local(strlit "key")] (path_mapped _ _ _ _ Mh Enter)Apart Layout Skx Order Inside(conj eq_refl eq_refl))as(last&Heap&_&Limit&_&Cache).
unfold Yo in Htop,Heap;rewrite Htop in Heap;injection Heap as<-.
split;[exact Cell|];split;[exact SizeB|].
exists ws,item,top;refine(conj Work(conj Htop(conj Max(conj Cache(conj _(conj _ _))))));try lia.
intros u m c l(-> & ->)Hit;exact(Sep base len c l Pick Hit).
Qed.
Import Qba QaF Qbx Qa1 QbV Qfm.
Definition Yi1H {F}(start head:state 64 F)lower bs pl rows n bo arr tx log builder msg fence first(Live:state 64 F->Prop):=forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->lower<=clock x ->Live x ->forall a u,Yl a=Yl x ->reached QG.entry_call start YA a ->eval a Yaq=Some(ValWord(n2w 84)) ->evaluate(YA,a)=(None,u) ->lower<=clock u ->forall ev rec tail,YaM x ev rec tail ->Ycr a bs tx msg fence first((ev,rec)::tail) ->Ykw a bs pl rows n bo arr tx log builder msg fence first/\Yi1F a((ev,rec)::tail).
End QcKV.
Module QcKW.
Import Qs4 Qn5 QcJl QaR Qas Qaq.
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
Import Qjh QbYb Qhe QbZ8 QbZN QY Qan Qr8 Qap Qm5 QaD QQ QbS QJ QeI Qac QcK5 QaI QN SiteTracker Qad QT QU Qao.
Open Scope N_scope.
Local Opaque evaluate guestAst.
 
Definition Yi1I {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb watch:=exists X base len prior address lo items,Y7 s bs tx msg fence first X/\X base len/\w2n msg+176<=w2n base/\YB base len watch/\
(forall q,List.In q items ->Yaw X q) /\
Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.
Definition Yi1J {F} lower(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first target kb:=Yao s bs pl rows n bo arr tx log builder msg fence first/\
YbZ s bs tx/\
(exists prior address lo items,Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items) /\
forall account after v,reached(Yi guestFn_set_storage)s(Yi guestFn_get_account_optional)account ->Yl account=Yl s ->Ya account(strlit "addr")target ->evaluate(Yi guestFn_get_account_optional,account)=(Some(panSem.Return v),after) ->lower<=clock after ->forall prior address lo items,Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->Ybw after bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.
Theorem Yi1K {F}(h x:state 64 F)ev cm target kb site args p ls rt v z lower
bs pl rows n bo arr tx log builder msg fence first:let s:=set_locals ls(dec_clock x)in
mapped h ->YH ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->Yrg ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->lreach(Yi guestFn_op_sstore)h site x ->YN site(strlit "set_storage")args ->QJ.entry_call x(strlit "set_storage")args p ls rt ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(YcL bs target \/Ycb s bs tx msg fence first target) ->evaluate(p,s)=(Some(panSem.Return v),z) ->lower<=clock z ->Yi1J lower s bs pl rows n bo arr tx log builder msg fence first target kb ->Yhzs s msg/\
(forall watch,Yi1I s bs pl rows n bo arr tx log builder msg fence first kb watch ->YhyI s msg watch).
Proof.
intros s Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Query Run Time(Tables&Ix&Initial&Post).
destruct(YSr h x ev cm target kb site args p ls rt Map Fr Ev Kb Fit Safe Ptr Cell At Here En)as(Body&Addr&Key);subst p.
assert(ModeKey:(Ycb s bs tx msg fence first target/\YbZ s bs tx) \/
(account_key_phase true s tx target/\YeW s bs target/\
(w2n target<=w2n log \/ (w2n Yz<=w2n target/\w2n target+20<=dimword 64)))).
{ destruct Query as[Sep|Created];[right|left;exact(conj Created Ix)].
assert(Mode:QgB.Yd6 s bs tx target).
{ destruct Sep as[Early|High];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first target Tables Ix Early)|now left]. }
destruct(Yf5 s bs tx target Ix Mode)as(T&Bl).
refine(conj T(conj Bl _));destruct Sep;[left;lia|now right].
}
split.
- exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,target,kb.
refine(conj Tables(conj Low(conj B(conj L(conj Addr(conj Key(conj ModeKey _))))))).
intros account after rv Reach Same Arg Read.
destruct Initial as(prior&address&lo&items&Rows).
exists prior,address,lo,items.
exact(Post account after rv Reach Same Arg Read(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ Reach Run Read))prior address lo items Rows).
- intros watch(X&base&len&prior&address&lo&items&RT&Own&High&CellW&Away&Rows).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,target,kb,X,base,len.
refine(conj RT(conj Own(conj High(conj CellW _)))).
refine(conj Tables(conj Low(conj B(conj L(conj Addr(conj Key(conj ModeKey _))))))).
intros account after rv Reach Same Arg Read.
exists prior,address,lo,items;refine(conj Away _).
exact(Post account after rv Reach Same Arg Read(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ Reach Run Read))prior address lo items Rows).
Qed.
End QcKW.
Module QcKX.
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
Import Qjh QbYb Qhe QbTk Qb6 Qbbl QDN QiA QT Qan Qr8 Qm5 QaD QgB Qai Qao QJ QeI QcKW Qaa SiteTracker QG.
Open Scope N_scope.
Local Opaque evaluate guestAst.
 
Theorem Yi1L input ctxt s0 k lower s bs pl rows n bo arr tx log builder msg fence first target kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_set_storage)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(YcL bs target \/Ycb s bs tx msg fence first target) ->YbZ s bs tx ->
(exists prior address lo items,Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items) ->Yi1J lower s bs pl rows n bo arr tx log builder msg fence first target kb.
Proof.
intros D start Site U P Low B L Query Ix Initial.
pose proof Initial as(p0&a0&l0&i0&Rows).
pose proof Rows as(_& (_&_&_&_&_&Tables&_) &_).
refine(conj Tables(conj Ix(conj Initial _))).
clear Rows.
intros account after v At Entry Arg Run Time prior address lo items Rows.
pose proof(YcN s account bs pl rows n bo arr tx prior log kb address builder msg fence first lo items B L Entry Rows)as Ra.
pose proof(Qaa.Yn _ _ _ _ _ _ Site At)as Hit.
pose proof(YdO s account bs tx Entry Ix)as Ia.
destruct Query as[Sep|Created].
- assert(Mode:QgB.Yd6 account bs tx target).
{ destruct Sep as[Early|High];[|now left].
pose proof Ra as(_& (_&_&_&_&_&Ta&_) &_).
exact(transfer_low_key account bs pl rows n bo arr tx log builder msg fence first target Ta Ia Early). }
destruct(Yf5 account bs tx target Ia Mode)as(T&Bl).
exact(YgJl input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
D Hit U P Run Time Low B L target T Bl Arg Ra).
- pose proof(Yca s account bs tx msg fence first target(Ya4 s account bs tx msg fence first Entry)Created)as Ca.
destruct(Ylf account bs tx msg fence first target Ca Ia)as(T&Bl).
exact(YgaZ input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
D Hit U P Run Time Low B L target T Bl Arg Ra).
Qed.
Definition Yi1M {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb:=YbZ x bs tx/\
exists prior address lo items,Ybw x bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.
Theorem Yi1N input ctxt s0 k lower h site x args body ls rt bs pl rows n bo arr tx log builder msg fence first target kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_op_sstore)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->lreach(Yi guestFn_op_sstore)h site x ->YN site(strlit "set_storage")args ->QJ.entry_call x(strlit "set_storage")args body ls rt ->body=Yi guestFn_set_storage ->
(YcL bs target \/Ycb x bs tx msg fence first target) ->Yi1M x bs pl rows n bo arr tx log builder msg fence first kb ->let en:=set_locals ls(dec_clock x)in(YcL bs target \/Ycb en bs tx msg fence first target) /\
Yi1J lower en bs pl rows n bo arr tx log builder msg fence first target kb.
Proof.
intros D start Site U P Low B L Lex Here En ->Q(Ix&prior&address&lo&items&Rows)en.
assert(Query:YcL bs target \/Ycb en bs tx msg fence first target).
{ destruct Q as[A|A];[now left|right].
exact(Yca x en bs tx msg fence first target(Ya4 x en bs tx msg fence first eq_refl)A). }
split;[exact Query|].
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lex)Here En)as Visit.
refine(Yi1L input ctxt s0 k lower en bs pl rows n bo arr tx log builder msg fence first target kb
D(Qaa.Yn _ _ _ _ _ _ Site Visit)U P Low B L Query(YdO x en bs tx eq_refl Ix)_).
exists prior,address,lo,items.
exact(YcN x en bs pl rows n bo arr tx prior log kb address builder msg fence first lo items B L eq_refl Rows).
Qed.
End QcKX.
Module QcKY.
Import Qas.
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
Import Qjh QbYb Qhe QbTk Qb6 Qbbl QDN QiA QT Qan Qr8 Qm5 QaD QgB Qai Qao QJ QeI QcKW Qaa SiteTracker QG.
Import Qar QbUB QbgV QbN4 QOZ QbN0 Qa6 Qbb QcKX Qaz Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst.
 
Definition row_guard:=word 64 ->list table_instance ->Prop.
Definition Yi1O {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb(Gd:row_guard) :=YbZ x bs tx/\
exists prior address lo items,Gd address items/\
Ybw x bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.
Definition Yi1P(F:Type):= ((state 64 F*word 64) *row_guard)%type.
Definition Yi1Q {F}(x:state 64 F)bs tx msg fence first(origin:Yi1P F):=Yb8(fst(fst origin))x bs tx msg fence first/\
(YcL bs(snd(fst origin)) \/Ycb x bs tx msg fence first(snd(fst origin))).
Lemma Yi1R {F}(x y:state 64 F)bs tx msg fence first origin:Yb8 x y bs tx msg fence first ->Yi1Q x bs tx msg fence first origin ->Yi1Q y bs tx msg fence first origin.
Proof.
intros Pass(Before&Key).
split;[exact(YeO _ _ _ _ _ _ _ _ Before Pass)|].
destruct Key as[Old|New];[now left|right].
exact(Yca x y bs tx msg fence first _ Pass New).
Qed.
Section Step.
Context {F:Type}(bs pl rows:word 64)(n:word 64)(bo arr tx log:word 64)
(builder:Qar.builder_region)(msg fence first kb:word 64)(origin:Yi1P F).
Local Abbreviation Input:=(fun x:state 64 F=>Yi1O x bs pl rows n bo arr tx log builder msg fence first kb(snd origin)).
Local Abbreviation Mode:=(fun x:state 64 F=>Yi1Q x bs tx msg fence first origin).
Lemma Yi1S(x y:state 64 F):88<=w2n kb ->w2n kb+128<=w2n bs ->Yak bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->
((forall a,w2n a+8<=w2n Yz ->memory y a=memory x a) \/YdH x y(w2n kb)32 \/YdH x y(w2n(YE bs))52) ->Input x ->Mode x ->Input y/\Mode y.
Proof.
intros Low Fit Order Gap After G D B W(Ix&prior&address&lo&items&OK&Rows)Query.
pose proof Rows as(_& (_&_&_&_&_&Tables&_) &_).
split.
- split;[exact(YgKO x y bs pl rows n bo arr tx log builder msg fence first kb
Tables Ix ltac:(lia)Order G D B W)|].
exists prior,address,lo,items;split;[exact OK|].
destruct Order as(Before&_).
destruct W as[Heap|[Early|Key]].
+exact(Yyr x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
ltac:(lia)After(conj G(conj D(conj B Heap)))Rows).
+exact(Y7n x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo items kb
Low ltac:(lia)ltac:(lia)After G D B Early Rows).
+exact(YDw x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
Before Gap After G D B Key Rows).
- refine(Yi1R x y bs tx msg fence first origin(YJp x y kb bs pl rows n bo arr tx log builder msg fence first Tables Low Fit Order G D B _)Query).
intros a End Away Clear;destruct W as[Heap|[Early|Key]];[exact(Heap a End)|exact(Early a Away)|exact(Key a Clear)].
Qed.
End Step.
End QcKY.
Module QcKZ.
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
Import QcI QhH Qfm QaI Qb8r QcF Qb37 Qas Qaq Qa6 QbA Qa3.
Open Scope N_scope.
 
Lemma Yi1T {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws item:YbX s bs ws item ->sourceBase<=w2n ws ->Ycf s ws bs ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Ykw s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C Low Placed(hp&old&fresh&warm&H&A&Cap&BT&TF&FM&MF&FH&Bs&Ts&Bl&Tx&W&Group&ND&Bounds).
pose proof(Yk3 s bs ws item Low C)as Fit.
exists ws,item;split.
{ intros c len Seg;destruct(Fit c len(or_intror Seg))as(_&_&End);unfold YV;lia. }
split;[exact Placed|];split.
{ exists hp;refine(conj H(conj A(conj Cap(conj Low _)))).
exact(Yiz s s bs hp ws item C ltac:(lia)eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)). }
exists hp,old,fresh,warm.
refine(conj H(conj A(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj Bs(conj Ts(conj Bl(conj Tx(conj W(conj(conj _(proj2 Group))(conj ND _))))))))))))))).
- intros r I;destruct(proj1 Group r I)as(R&Sep);split;[exact R|].
intros b len c k[Old|Cache]Seg;[exact(Sep b len c k Old Seg)|].
pose proof(Yf4Q s bs pl rows n bo arr tx log builder fence first hp _ r c k Group I Seg).
specialize(Fit b len Cache);left;lia.
- intros b len[Old|Cache];[exact(Bounds b len Old)|].
specialize(Fit b len Cache);lia.
Qed.
 
Lemma Yi1U {F}(s:state 64 F)hp bs tx msg tx' msg' item:Yto bs tx msg item ->YaB s hp item ->w2n hp<=w2n tx' ->w2n tx'+72<=w2n msg' ->Yto bs tx' msg' item.
Proof.
intros Old Ready Floor Gap b len Seg.
split;[exact(proj1(Old b len Seg))|].
pose proof(Yde s hp item b len Ready Seg);unfold YV;lia.
Qed.
End QcKZ.
Module QcKa.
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
Import QbjT Q6P QHf Q8N QY Qn9 QbV QaF Qzg Qcr QXS.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import ListNotations.
 
Definition Yi1V {F}(x:state 64 F)ev(msg:word 64):=forall b len,YcJ x ev b len ->w2n msg+176<=w2n b.
Lemma Yi1W {F}(x s:state 64 F)ev msg Q:memory s=memory x ->Yi1V x ev msg ->YiY s ev Q ->forall l data,Yj s ev 88=panSem.Word l ->Yj s l 0=panSem.Word data ->w2n data<scratchStart ->w2n msg+176<=w2n data.
Proof.
intros E Floor(l&data&count&cap&Slot& (Ptr&_&Size) &_&_&_&_&Bound&_)l' d S D Low.
rewrite Slot in S;injection S as<-;rewrite Ptr in D;injection D as<-.
apply(Floor data(8*cap));right;exists l,cap.
unfold Yj in Slot,Ptr,Size;rewrite E in Slot,Ptr,Size.
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
exact(conj Slot(conj Ptr(conj Size(conj Small(conj Low eq_refl))))).
Qed.
End QcKa.
Module QHx.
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
Import Q8N QbVy QbVv QY QT Qag Qcc QjA QZ QbD Qap QfQ QaF Qaj Qh2 QbG QQ QaK Qs5 Qab Qai QbBQ Qj8 QdG Qaf QdF Qmh QJ Qac Qah Qil Qb4 QmL QN QG QjG Qam Qay.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QcKa QbV Qcg Qct QeN Qa8 Qkk Qn9 QY.
Definition Ysk {F}(x:state 64 F)msg:=forall ev rec tail,YaM x ev rec tail ->forall p r,List.In(p,r)((ev,rec)::tail) ->Yi1V x p msg.
Lemma Yi1X {F}(head:state 64 F)msg:Yne(Yc0 head) ->YIA head ->Ysk(Yc0 head)msg.
Proof.
intros(e&top&E&R&Tag)Fields ev rec tail(A&C&Ch)p r I.
rewrite E in A;injection A as<-;rewrite R in C;injection C as<-.
pose proof(YlC _ e top _ Ch _(spill_root(Yc0 head)e top Tag))as Eq.
injection Eq as ->;destruct I as[Pair|[]];injection Pair as<- <-.
destruct(Fields e top E R)as(l&_&_&Slot&Scr&_&Above).
intros b len Hit;change(YcJ head e b len)in Hit.
destruct Hit as[D|(v&cap&Name&Data&_&_&Low&_)].
- exfalso;exact(YfIe head e b len Scr D).
- rewrite Slot in Name;injection Name as<-;pose proof(Above b Data);lia.
Qed.
End QHx.
Module QpG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import QmH QbNr Qtv QbRD Q8N QY Qgq Qh5 Qes Qn9 QZ Qap QfQ QbV QaF QbO Qcg Qs5 QjN Qce Qac Qct QN Qa8 Qi1 QoS.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Definition Yi1Y {F}(s:state 64 F)ev:=forall l data,Yj s ev 88=panSem.Word l ->Yj s l 0=panSem.Word data ->Yj s l 16<>panSem.Word(n2w 1).
 
Fixpoint packet_order {F}(s:state 64 F)(frames:list(word 64*word 64)):Prop:=match frames with| []=>True| (ev,_)::tail=>Yi1Y s ev/\packet_order s tail/\
forall b len,YcJ s ev b len ->forall p r,List.In(p,r)tail ->forall a n,YcJ s p a n ->w2n a+n<=w2n b
end.
Definition Yui {F}(s:state 64 F):=forall ev rec tail,YaM s ev rec tail ->packet_order s((ev,rec)::tail).
Lemma Yi1Z {F}(head:state 64 F):Yne(Yc0 head) ->YIA head ->Yui(Yc0 head).
Proof.
intros(e&top&E&R&Tag)Fields ev rec tail(A&C&Ch).
rewrite E in A;injection A as<-;rewrite R in C;injection C as<-.
pose proof(YlC _ e top _ Ch _(spill_root(Yc0 head)e top Tag))as Eq.
injection Eq as ->.
destruct(Fields e top E R)as(l&_&_&Slot&_&Cap&_).
split;[|split;[exact Logic.I|intros b len Item p r[]]].
intros q d Name _;change(Yj head e 88=panSem.Word q)in Name;rewrite Slot in Name;injection Name as<-.
change(Yj head l 16<>panSem.Word(n2w 1));rewrite Cap;discriminate.
Qed.
Lemma Yi1a {F}(s:state 64 F)ev rec tail l:Yui s ->YaM s ev rec tail ->xinv ev rec tail l s ->YTR s ev tail/\Yj s l 16<>panSem.Word(n2w 1).
Proof.
intros Order Chain(_& ((tab&keys&nodes&ord&max&size&stride&_&_&_&
(q&data&n&cap&Slot& (Data&_) &_) &_) &_) &_&L).
destruct(Order ev rec tail Chain)as(Big&_&Older).
split.
- intros h d c A B C Small Low p r b len I R;right.
exact(Older d(8*c) (or_intror(ex_intro _ h(ex_intro _ c(conj A(conj B(conj C(conj Small(conj Low eq_refl))))))))p r I b len(or_introl R)).
- rewrite L in Slot;injection Slot as<-;exact(Big l data L Data).
Qed.
Lemma Yi1b {F}(s t:state 64 F)frames:packet_order s frames ->
(forall p r,List.In(p,r)frames ->Yi1Y s p ->Yi1Y t p) ->
(forall p r,List.In(p,r)frames ->forall b len,YcJ t p b len ->YcJ s p b len) ->packet_order t frames.
Proof.
induction frames as[|[e c]tl IH];[intros;exact Logic.I|].
intros(Big&Old&Before)Next Back;split;[exact(Next e c(or_introl eq_refl)Big)|].
split.
- exact(IH Old(fun p r I=>Next p r(or_intror I))(fun p r I=>Back p r(or_intror I))).
- intros b len A p r I a n B;exact(Before b len(Back e c(or_introl eq_refl)b len A)p r I a n(Back p r(or_intror I)a n B)).
Qed.
Lemma Yi1c {F}(s t:state 64 F)ev parent previous:Ypo s t ev ->YH parent ->w2n ev+280<=w2n previous ->Ycu s parent previous ->Yi1Y s parent ->Yi1Y t parent.
Proof.
intros Hi(_&Roof&_)Gap(tab&k&n&o&cap&size&stride&Tab&_&
(A&B&C&D&E) & (l&data&count&max&L&_&_&Room&_) &Lower&Above&_)Big h d Name Data Cap.
specialize(Above l L).
change(w2n parent+280<=2965299200)in Roof.
assert(High:forall p i,w2n previous<=w2n p ->w2n p+i<=w2n parent+280 ->Yj t p i=Yj s p i).
{ intros p i H Bound;unfold Yj;apply Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite High in Name by lia;rewrite L in Name;injection Name as<-.
rewrite High in Data,Cap by lia;exact(Big l d L Data Cap).
Qed.
Lemma Yi1d {F}(s t:state 64 F)ev rec tail root stack:YaM s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YyC s tail ->Yui s ->Ya5 t ev rec ->Yd1 s t ev rec ->
(Yi1Y s ev ->Yi1Y t ev) ->
(forall b len,YcJ t ev b len ->YcJ s ev b len \/forall p r,List.In(p,r)tail ->forall a n,YcJ s p a n ->w2n a+n<=w2n b) ->Yui t.
Proof.
intros Current N Full Old(Et&Ct&_)Obs Big Advance e top rest(E&R&Chain).
pose proof(proj2(proj2 Current))as C.
destruct(YaN _ _ _ N)as(((_&Roof&_) &Gap&_) &_).
change scratchEnd with 2965299200 in Roof.
pose proof(YpA s t ev rec _ _ C(proj1(YpS _ _ _ _ _ N))Obs)as Sp.
assert(High:Ypo s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite Yq in A by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YF in Et;rewrite Et in E;injection E as<-;rewrite Ct in R;injection R as<-.
pose proof(YlC t ev rec _ Sp _ Chain)as Eq;injection Eq as<-.
destruct(Old ev rec tail Current)as(Ample&Prior&Before).
assert(Back:forall p r,List.In(p,r)tail ->forall b len,YcJ t p b len ->YcJ s p b len).
{ intros p r I;destruct(YlG _ _ _ _ _ N p r I)as(Above&Fr).
exact(Y1X s t ev p r High Fr Above(Full p r I)). }
split;[exact(Big Ample)|];split.
- refine(Yi1b s t tail Prior _ Back).
intros p r I;destruct(YlG _ _ _ _ _ N p r I)as(Above&Fr).
exact(Yi1c s t ev p r High Fr Above(Full p r I)).
- intros b len Item p r I a n W.
specialize(Back p r I a n W).
destruct(Advance b len Item)as[A|Fresh];[exact(Before b len A p r I a n Back)|exact(Fresh p r I a n Back)].
Qed.
Lemma YEB {F}(s t:state 64 F):Yl t=Yl s ->Yui s ->Yui t.
Proof.
intros Eq Old ev rec tail(E&R&Ch).
rewrite(f_equal(@globals 64 _)Eq:globals t=globals s)in E,R.
pose proof(Yie t s ev rec _(eq_sym(f_equal(@memory 64 _)Eq))Ch)as Chain.
refine(Yi1b s t _(Old ev rec tail(conj E(conj R Chain)))_ _).
- intros p r I Big;change(Yi1Y(Yl t)p);rewrite Eq;exact Big.
- intros p r I b n A;change(YcJ(Yl s)p b n);rewrite<-Eq;exact A.
Qed.
Lemma Yi1e {F}(s t:state 64 F)ev rec:YF s ev ->YF t ev ->YH ev ->Ycu s ev rec ->
(forall x,Yed s ev x ->scratchStart<=w2n x ->memory t x=memory s x) ->Yi1Y s ev ->Yi1Y t ev.
Proof.
intros A B Fr Full Keep Big.
assert(Unique:forall e,YF t e ->e=ev)by(intros e E;unfold YF in B,E;rewrite B in E;now injection E).
refine(Yg0x s t ev rec A Unique _ Fr Full Keep ev B).
intros e E;unfold YF in A,E;rewrite A in E;injection E as<-;exact Big.
Qed.
End QpG.
Module Q8q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import QmH QbaF QLP QbRm QbRD QbaG QbaH Q45 QO6 QY Qgq Qh5 Qj2 Qfa Qes QaJ QZ QfQ QbV QaF QQ QbO Qbk Qs5 Qcr QbCX Qce QcKa QHx QoF Qkk QN Q8I QiR Qa8 Qi1 Qae QoS Qad QwS QOd QiJ Qaq Qgv Qn9.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst dispatcher.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation F:=HostMemory.HostMemory.
 
Definition YMY {T}(x:state 64 T)(Q:word 64->N->Prop):=forall ev rec tail,YaM x ev rec tail ->forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YcJ x p b len ->Q b len.
Definition Yi1f(msg b:word 64) (_:N):=w2n msg+176<=w2n b.
Lemma Yi1g(s t:S)ev rec tail root stack PropertyOfSegment:YaM s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YyC s tail ->YMY s PropertyOfSegment ->Ya5 t ev rec ->Yd1 s t ev rec ->
(forall b len,YcJ t ev b len ->PropertyOfSegment b len) ->YMY t PropertyOfSegment.
Proof.
intros Current N Full Old(Et&Ct&_)Obs Advance e top rest(E&R&Chain).
pose proof(proj2(proj2 Current))as C.
destruct(YaN _ _ _ N)as(((_&Roof&_) &Gap&_) &_).
change scratchEnd with 2965299200 in Roof.
pose proof(YpA s t ev rec _ _ C(proj1(YpS _ _ _ _ _ N))Obs)as Sp.
assert(High:Ypo s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite Yq in A by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YF in Et;rewrite Et in E;injection E as<-;rewrite Ct in R;injection R as<-.
pose proof(YlC t ev rec _ Sp _ Chain)as Eq;injection Eq as<-.
intros p r[Pair|I].
- injection Pair as<- <-;exact Advance.
- destruct(YlG _ _ _ _ _ N p r I)as(Above&Fr).
intros b len Alloc;exact(Old ev rec tail Current p r(or_intror I)b len(Y1X s t ev p r High Fr Above(Full p r I)b len Alloc)).
Qed.
Import QpG.
Definition Yi1h(s:S)Q:=YMY s Q/\Yui s.
Lemma Yi1i(s t:S)ev rec tail root stack Q:YaM s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YyC s tail ->Yi1h s Q ->Ya5 t ev rec ->Yd1 s t ev rec ->
(Yi1Y s ev ->Yi1Y t ev) ->
(forall b len,YcJ t ev b len ->YcJ s ev b len) ->Yi1h t Q.
Proof.
intros C N Tl(Old&Order)St Obs Cap Back.
split.
- refine(Yi1g s t ev rec tail root stack Q C N Tl Old St Obs _).
intros b len A;exact(Old ev rec tail C ev rec(or_introl eq_refl)b len(Back b len A)).
- exact(Yi1d s t ev rec tail root stack C N Tl Order St Obs Cap(fun b len A=>or_introl(Back b len A))).
Qed.
Lemma Yi1j(s t:S)ev rec tail root stack l(op:word 8)hp PropertyOfSegment:Yo s hp ->w2n hp<=w2n Yz ->Yp9(w2n op)=true ->eval s Yaq=Some(ValWord(w2w op)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->evaluate(YA,s)=(None,t) ->YaM s ev rec tail ->Yi1h s PropertyOfSegment ->xinv ev rec tail l t/\Yd1 s t ev rec/\Yi1h t PropertyOfSegment.
Proof.
intros H Max Check Fetch M N X Run Chain Old.
pose proof(proj1 X)as Exec.
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
pose proof(YcE s ev rec Exec)as Low.
destruct(xinv_extended_bank_byteLog s s t root stack ev rec tail l hp(w2n op)Check Fetch M N H Max(conj X(logFields_refl s ev))Run)as(_&_&_&Logs).
destruct(xinv_extended_bank_byteQ(Yev s ev)s t root stack ev rec tail l hp(w2n op)Check Fetch M N H Max(conj X(fun b len R=>R))Run)as(Xt&Del).
destruct(Ye41 s t ev rec hp(w2n op)Check Fetch M Fr Low Gap H Max Exec Run)as(End&Obs).
split;[exact Xt|split;[exact Obs|]].
refine(Yi1i s t ev rec tail root stack PropertyOfSegment Chain N(proj1(proj2(proj1(proj2 X))))Old(proj1 End)Obs _ _).
- intros Big h d P D Cap;destruct(Logs h d 1 P D Cap)as(A&B&K);exact(Big h d A B K).
- intros b len Item.
destruct Item as[S|(header&cap&Slot&Data&Size&Rest)];[left;exact(Del b len S)|].
destruct(Logs header b cap Slot Data Size)as(P&R&C).
right;exists header,cap;exact(conj P(conj R(conj C Rest))).
Qed.
Lemma Yi1k(en out:S)root stack ev rec tail l(op:word 8)hp PropertyOfSegment:Yo en hp ->w2n hp<=w2n Yz ->
(YrK en op \/Yrz en op) ->eval en Yaq=Some(ValWord(w2w op)) ->mapped en ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->evaluate(YA,en)=(None,out) ->YaM en ev rec tail ->Yi1h en PropertyOfSegment ->xinv ev rec tail l out/\Yd1 en out ev rec/\Yi1h out PropertyOfSegment.
Proof.
intros Hp Hi Short Fetch M N Live Call Chain Old.
destruct(YaN _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof Ps as(Act&Tl&_).
pose proof(YcE en ev rec Sx)as Low.
pose proof(proj1(proj1 Sx))as Ev.
change(w2n hp<=scratchStart)in Hi.
destruct(YfgH en out ev rec op Short Fetch M Fe Gap(proj1 Sx)Call)as(J&Cells).
assert(Foot:(forall k,List.In k YiF ->FLOOKUP(globals out)k=FLOOKUP(globals en)k) /\
forall a,w2n a+8<=scratchStart ->memory out a=memory en a).
{ destruct Short as[E|S].
- exact(proj2(Yesu en out ev rec op E Fetch M Fe Low Gap(proj1 Sx)Call)).
- exact(proj2(Yesn en out ev rec op S Fetch M Fe Low Gap(proj1 Sx)Call)). }
destruct Foot as(Keys&W).
assert(Fields:forall i,i=8 \/i=88 \/i=136 \/i=232 ->Yj out ev i=Yj en ev i).
{ intros i I;destruct(YgCj ev rec i Fe Gap I);now apply Cells. }
assert(Bank:YdA en out ev rec).
{ destruct Short as[E|(other&Active&Test)].
- exact(YfgF en out ev rec op E Fetch M Fe Gap Sx Call).
- unfold YF in Active;rewrite(proj1(proj1 Sx))in Active;injection Active as<-.
exact(Yg4A en out ev rec op M Fe Gap Sx Test Fetch Call). }
destruct Bank as(Wo&Obs).
assert(Own:forall a,Yed en ev a ->memory out a=memory en a).
{ intros a A;destruct(YyH en ev rec hp a(YeM en ev rec Act)Fe Hp A)as[X|X].
- apply W;lia.
- destruct(YfNd ev rec a Fe Low Gap X)as(_&Hd&_).
destruct X as[(_&Lt&_)|[->| ->]];[|apply Fields;auto|apply Fields;auto].
apply Cells;[split;[|lia]|exact Hd].
intro E;subst a;rewrite Yq in Lt by(pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);lia. }
split.
{ split;[exact Wo|split].
2:{ split;[intros b c B C;apply Pl;[rewrite<- (Fields 8)by auto;exact B|rewrite<- (Fields 232)by auto;exact C]|rewrite Fields by auto;exact L88]. }
apply(YSD en out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h&H&Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- exact Own.
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite Yq in A by(pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);lia].
- intros p r b len I Rs x Cw.
destruct(YHd en p r b len x(YeM en p r(Tl p r I))Rs Cw)as(h&H&Lo2&Hb).
unfold Yo in Hp;rewrite Hp in H;injection H as<-;apply W;lia. }
split;[exact Obs|].
exact(Yi1i en out ev rec tail root stack PropertyOfSegment Chain N Tl Old(proj1 Wo)Obs(Yi1e en out ev rec Ev(proj1(proj1 Wo))Fe Act(fun a A _=>Own a A))
(YgWn en out ev rec Act Own)).
Qed.
Import QJ9 Qbhi QSD QtV QJ QG QeF Qei.
Local Opaque YwC YcH.
Lemma Yi1l(s t:S)ev rec tail root stack l PropertyOfSegment:YaM s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yi1h s PropertyOfSegment ->YdA s t ev rec ->
(forall a,Yed s ev a ->memory t a=memory s a) ->Yi1h t PropertyOfSegment.
Proof.
intros C N(_& (Act&Tl&_) &_)Old(Exec&Obs)Keep.
destruct(YaN _ _ _ N)as((Fr&_) &_).
exact(Yi1i s t ev rec tail root stack PropertyOfSegment C N Tl Old(proj1 Exec)Obs(Yi1e s t ev rec(proj1 C) (proj1(proj1 Exec))Fr Act(fun a A _=>Keep a A))
(YgWn s t ev rec Act Keep)).
Qed.
Theorem Yi1m input ctxt s0 k(s t:S)root stack ev rec tail(op:word 8)hp l PropertyOfSegment:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->YeK s op ->eval s Yaq=Some(ValWord(w2w op)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yo s hp ->w2n hp<=w2n Yz ->YaM s ev rec tail ->evaluate(YA,s)=(None,t) ->Yi1h s PropertyOfSegment ->xinv ev rec tail l t/\Yd1 s t ev rec/\Yi1h t PropertyOfSegment.
Proof.
intros D start Site Price Fetch M N X Hp Hi C Call Old.
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
assert(B:Yp9(w2n op)=true ->xinv ev rec tail l t/\Yd1 s t ev rec/\Yi1h t PropertyOfSegment)by(intro Test;exact(Yi1j s t ev rec tail root stack l op hp PropertyOfSegment Hp Hi Test Fetch M N X Call C Old)).
destruct Price as[[Check|[Push|[Swap|[LoadOp|[[cond Jump]|[ex E]]]]]]|Short].
- apply B;apply orb_true_iff;right;apply orb_true_iff;right;apply orb_true_iff;right;exact Check.
- apply B;apply orb_true_iff;right;apply orb_true_iff;right;apply orb_true_iff;left;apply andb_true_iff;rewrite !N.leb_le;exact Push.
- apply B;apply orb_true_iff;right;apply orb_true_iff;left;apply andb_true_iff;rewrite !N.leb_le;exact Swap.
- change(eval s Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite LoadOp in Fetch.
split;[exact(YfNG input ctxt s0 k s t root stack ev rec tail l D Site Fetch M N X Call)|].
split;[exact(proj2(YfMh input ctxt s0 k s t ev rec D Site Fetch M Fr Gap(proj1 X)Call))|].
exact(Yi1l s t ev rec tail root stack l PropertyOfSegment C N X Old(YfMh input ctxt s0 k s t ev rec D Site Fetch M Fr Gap(proj1 X)Call)
(Ygq6 input ctxt s0 k s t root stack ev rec tail l D Site Fetch M N X Call)).
- change(eval s Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Jump in Fetch.
split;[exact(YfMt cond s t root stack ev rec tail l Fetch M N X Call)|].
split;[exact(proj2(YfLi cond s t ev rec Fetch M Fr Gap(proj1 X)Call))|].
exact(Yi1l s t ev rec tail root stack l PropertyOfSegment C N X Old(YfLi cond s t ev rec Fetch M Fr Gap(proj1 X)Call)
(Ygq5 cond s t root stack ev rec tail l Fetch M N X Call)).
- apply B;rewrite E;destruct ex;reflexivity.
- exact(Yi1k s t root stack ev rec tail l op hp PropertyOfSegment Hp Hi Short Fetch M N X Call C Old).
Qed.
End Q8q.
Module QlX.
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
Import QkL QHf Q8N Qn9 QbV Qcg Qzt Q8q QHx QXS QeN Qct QaR.
Open Scope N_scope.
Import ListNotations.
 
Definition Yr3 {F}(x:state 64 F)bs tx msg fence first:=exists owns,Y7 x bs tx msg fence first owns/\
YMY x owns.
Lemma Yi1n {F}(head:state 64 F)bs tx msg fence first owns:Yne(Yc0 head) ->YIA head ->Y7(Yc0 head)bs tx msg fence first owns ->Yr3(Yc0 head)bs tx msg fence first.
Proof.
intros Root Fields Rt;exists owns;split;[exact Rt|].
intros ev rec tail Chain p r I b len Item.
 
pose proof(Yi1X head b Root Fields ev rec tail Chain p r I b len Item);lia.
Qed.
Lemma Yi1o {F}(x y:state 64 F)bs tx msg fence first:Yr3 x bs tx msg fence first ->YeT x y bs tx msg fence first ->
(forall Q:word 64->N->Prop,YMY x Q ->YMY y Q) ->Yr3 y bs tx msg fence first.
Proof.
intros(owns&Rt&Old)Move Keep.
destruct(Move owns Rt)as(more&R&Sub).
exists more;split;[exact R|].
intros ev rec tail Chain p r I b len Item.
exact(Sub b len(Keep owns Old ev rec tail Chain p r I b len Item)).
Qed.
Theorem Yil {F}(start x:state 64 F)bs tx msg fence first:YuE start x ->Ysk x msg ->Yr3 x bs tx msg fence first ->Yvp start x bs tx msg fence first/\
forall ev rec tail,YaM x ev rec tail ->forall p r,List.In(p,r)((ev,rec)::tail) ->YjO x bs tx msg fence first p.
Proof.
intros Full Floor(owns&R&All).
split.
- split;[exact Full|];intros ev rec tail C;exists owns;split;[exact R|].
intros p r I b len D.
exact(conj(All ev rec tail C p r I b len(or_introl D))
(Floor ev rec tail C p r I b len(or_introl D))).
- intros ev rec tail C p r I l data cap Slot Data Size Small Low.
assert(Item:YcJ x p data(8*cap)).
{ right;exists l,cap;exact(conj Slot(conj Data(conj Size(conj Small(conj Low eq_refl))))). }
split;[exact(Floor ev rec tail C p r I data _ Item)|].
exists owns;exact(conj R(All ev rec tail C p r I data _ Item)).
Qed.
End QlX.
Module QcKb.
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
Import QaA Qb4L Qb8j Qar Qdz QxL Qb4H QaD QkZ QQ Qb9 Qjq QaR QN QaQ Qae Qcu.
Open Scope N_scope.
Local Opaque Yh evaluate.
Lemma Yi1p {F}(x:state 64 F)tx log b len:YetY x log b len ->YFx x tx log b len.
Proof.
intros(h&items&count&_&_&_&N&Gr&_&Cover&_)cnt i hp r E Lt Slot H Ready _.
rewrite N in E;injection E as<-.
pose proof(Cover i _ Lt Slot)as Inside;apply in_map_iff in Inside as(q&A&I).
destruct(proj1 Gr q I)as(Rq&Aq).
assert(q=r)by(exact(Ya8 x h hp q r Rq Ready A));subst q.
intros c k S;exact(Aq b len c k(or_introl(conj eq_refl eq_refl))S).
Qed.
Lemma Yi1q {F}(en last:state 64 F)bs pl rows n bo arr tx log buf address msg fence first floor:let builder:=BuilderKeyBuffer buf in
mapped en ->Yax en ->YbO bs tx log bo arr floor ->YrV en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->witer journal_guard journal_body en last ->YrV last bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first.
Proof.
intros builder M Links(Before&After&Bo&Arr&_) (rn&prior&L&N&Cap&Dir&Hist&Rt&O&Ext&Cv)W.
pose proof Rt as(h&os&fs&ws&_&_&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&Bounds).
assert(Regs:YS bs pl rows n bo arr tx log builder fence first log YJ).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof(Bounds _ _ Regs)as(Low&_).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp&outer&members&_&_&Id& (_& (_&Slot) &_) &_).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address).
- cbn;auto 8.
- rewrite<-Id;exact Slot. }
pose proof(YetR en last tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
M ltac:(lia)Ord Low Cap N Dir Hist Regs Before ltac:(lia)Rt O Ext Cv W)as(cnt&items&Next).
exists cnt,prior,items;exact Next.
Qed.
Lemma Yi1r {F}(x y:state 64 F)bs pl rows n bo arr tx log buf address msg fence first owns b len:YrV x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first ->Y7 x bs tx msg fence first owns ->owns b len ->YFx x tx log b len ->YIL x y log ->YFx y tx log b len.
Proof.
intros(rn&prior&items&Live)Rt O Sep Group.
pose proof(Yf3z x bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior owns b len(fun _=>False) (ex_intro _ rn(ex_intro _ items Live))Rt O Sep(fun _ Bad=>False_rect _ Bad) (fun _ _ _ _ Bad=>False_rect _ Bad))as G.
destruct Rt as(h&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds b len O)as(Low&Size&End).
apply Yi1p;refine(proj1(Group b len(fun _=>False)Low Size _ G)).
intros hp H;unfold Yo in Ptr,H;rewrite Ptr in H;now injection H as<-.
Qed.
End QcKb.
Module Q5k.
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
Import Qgf Qb4L Qb8j Qqz Qar QdY Qdz QSK QxL QZ Qap QfQ QbV QkZ QQ Qac Qb8k QlX QcKb QeN Qkk Qjq QN Qae Qcu Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Definition YRi {F}(x:state 64 F) (frames:list(word 64*word 64))bs pl rows n bo arr tx log buf msg fence first:Prop:=
(exists address,YrV x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\
(forall p r,List.In(p,r)frames ->forall b len,Yev x p b len ->YFx x tx log b len).
Lemma Yi1s {F}(x mid ep en:state 64 F)child rec frames bs pl rows n bo arr tx log buf msg fence first floor:mapped x ->YaM x child rec frames ->Yr3 x bs tx msg fence first ->
(forall p q,List.In(p,q)frames ->YH p) ->YyC x frames ->Yax x ->YbO bs tx log bo arr floor ->Yl mid=Yl x ->evaluate(QdY.epilogue_call,mid)=(None,ep) ->Yl en=Yl ep ->YRi x frames bs pl rows n bo arr tx log buf msg fence first ->YRi en frames bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros M C(owns&Rt&Seg)Frames Pack Links Bounds Mid Call End((address&Live) &Sep).
assert(Mm:mapped mid)by(change(mapped(Yl mid));now rewrite Mid).
assert(Path:exists e last,Yl e=Yl x/\witer journal_guard journal_body e last/\Yl en=Yl last).
{ destruct(Y9Q mid ep(proj1 Mm)Call)as[Eq|(e&last&sw&Fe&Snap&Arg&W&Stop&Fl)].
- exists mid,mid;exact(conj Mid(conj(wi0 _ _ mid)(eq_trans End Eq))).
- exists e,last;split;[now rewrite Fe,Mid|split;[exact W|now rewrite End,Fl]]. }
destruct Path as(e&last&Xe&W&Ye).
assert(Me:mapped e)by(change(mapped(Yl e));now rewrite Xe).
pose proof(Ycc x e Xe Links)as Le.
pose proof(Y8x x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live)as Re.
destruct(YLa e last bs pl rows n bo arr tx log buf address msg fence first floor Me Le Bounds Re W)as(_&_&H&_&Groups).
split.
- exists address;exact(Y8x last en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ye(Yi1q e last bs pl rows n bo arr tx log buf address msg fence first floor Me Le Bounds Re W)).
- pose proof(proj1(YoD x e en(YmE x e Xe)(YoD e last en H(YmE last en Ye))))as High.
intros p q I b len L.
destruct(Frames p q I)as(P&Roof&_).
destruct(Pack p q I)as(tab&k&nodes&o&cap&z&w&Pub&_& (Lo&ON&NK&KT&TE) &_).
change scratchEnd with 2965299200 in Roof;change(w2n Yz)with scratchStart in High.
assert(Back:Yev x p b len).
{ refine(YBY x en p tab b len Pub _ _ L).
- apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i[<-|[<-|[<-|[<-|[]]]]];apply High;rewrite Yq by(pose proof(w2n_lt p);lia);lia. }
refine(Yi1r x en bs pl rows n bo arr tx log buf address msg fence first owns b len Live Rt(Seg child rec _ C p q(or_intror I)b len(or_introl Back)) (Sep p q I b len Back)_).
apply(Yetd x last en log Ye).
intros base size extra Low Size Fit Gr.
assert(Bound:forall h,Yo e h ->w2n base+size<=w2n h).
{ intros h Ptr;apply Fit;unfold Yo in Ptr;now rewrite(f_equal globals Xe:globals e=globals x)in Ptr. }
destruct(Groups base size extra Low Size Bound(Qb4L.Yeta x e _ _ _ _ Xe Gr))as(G&Keep).
split;[exact G|intros a Cell;rewrite(Keep a Cell);now rewrite(f_equal memory Xe:memory e=memory x)].
Qed.
End Q5k.
Module Qku.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaA QY Qr1 Qfq Qbs QeI Qby QaI QN Qaz QaQ Qbq.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
 
Lemma Yi1t {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yao s bs pl rows n bo arr tx log builder msg fence first ->forall spec,List.In spec message_access_rows ->w2n bs<=w2n(Yaa(memory s)msg(record_offset spec)).
Proof.
intros(hp&old&fresh&warm&H&Al&Lim&BT&Th&Fm&Msg&Top&BG&TG&Block&Tx&Warm&Group&ND&Bounds)spec In.
assert(O:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold Ybq;right;right;right;right;right;auto).
destruct(Ybn s msg message_access_rows warm spec Warm In)as(pr&actual&po&Eq&Slot&_).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready&Away).
destruct Slot as(_&Cell);unfold Yj in Cell;unfold Yaa;rewrite Cell;cbn[theWord].
destruct(Away _ _ _ _ O(or_introl(conj eq_refl eq_refl)))as[Sep|Sep];change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia.
Qed.
Definition Yom {F}(s:state 64 F):=exists bs tx,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
YfR s tx(YE bs) /\YbZ s bs tx.
Lemma Yic {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yom s ->Yet s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros R(bs' &tx' &B&T&Rest).
pose proof R as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
rewrite Bs in B;injection B as<-;rewrite Ts in T;injection T as<-.
split;[exact(conj R Rest)|split].
- exact(Yi1t s bs pl rows n bo arr tx log builder msg fence first R(Build_record_table 152 20 24 4)(or_introl eq_refl)).
- exact(Yi1t s bs pl rows n bo arr tx log builder msg fence first R(Build_record_table 160 52 56 4)(or_intror(or_introl eq_refl))).
Qed.
End Qku.
Module QcKc.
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
Import QawM QawI QbQ Qa9 QbA Qa3 Qas QaI Qbh Qfh Qbm QaH Qad QT QU QQ QN QgM QaEo Qac QaQ Qao QaW QJ Qaq QZ Qae Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QawN Q5t QDs QdR Qiw QawO QawP QawC Q3x QWL QBf.
Import Qw5 QuP SiteTracker Qet QawQ.
Import Permutation.
Import QawT QawS Qef Qeo QawU QawK Qfh Qdi.
Import lemmas.
Import QeW Q7Y Qs6 Qef QcQ Qi5 QgU QaD QaZp Qcq QY QaP.
Import QDo QIE Qcp Q7e QmF QnH Qt6 QtF Qp2 Q8n Q0a Qme QD0 Q9u Qawk QiN QeQ QI9 Qip Qab Ql7 QHl QFw Qawl QbJ QaB QEg Qaws Qawr.
Import Qawt Qawu Qaww Q8D QUe Qcn QbL Qcs Qax QfE QaS QG QzO Qax1 Qxm QnQ QeH Qag Qa7 QIX QFd QAD Qay Qax3 QyJ.
Theorem Yi1u {F}(s t:state 64 F)(block:bool)bs tx hp target addr b len x:Yo s hp ->w2n hp<=w2n Yz ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Yan s(if block then bs else tx)(if block then 72 else 8)(Yx target) ->Ybd s hp target ->Yaw(fun c k=>c=b/\k=len)target ->mapped s ->Ya s(strlit "addr")addr ->evaluate(Y64 block,s)=(None,t) ->88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->YB b len x ->memory t x=memory s x.
Proof.
intros Hp Fit Ts Bs Slot Ready Sep M Addr Run Low Len End Cell.
set(kind:=if block then BlockRead else TransactionRead).
assert(Dest:eval s(YEg kind)=Some(ValWord(Yx target))).
{ destruct block;[exact(YB7 s "bs" bs 72 _ Bs Slot)|exact(YB7 s "ts" tx 8 _ Ts Slot)]. }
change(evaluate(YEf kind(Var Local(strlit "addr"))(panLang.Const(n2w 1)),s)=(None,t))in Run.
destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&v&last&Args&Look&Eval&_& ->).
change(extra.OPT_MMAP(eval s)[YEg kind;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Dest,Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup kind)in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Eq:writer_body kind=Yi guestFn_htab_set)by(destruct block;reflexivity);rewrite Eq in Eval.
lazymatch type of Eval with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Entry:Yl en=Yl s)by reflexivity.
assert(Tab:Ya en(strlit "t")(Yx target))by(destruct block;reflexivity).
assert(K:Ya en(strlit "key")addr)by(destruct block;reflexivity).
assert(V:Ya en(strlit "value")(n2w 1))by(destruct block;reflexivity).
assert(Able:Ybd en hp target).
{ destruct Ready as(L&W&Wide&Rep);refine(conj L(conj W(conj Wide _))).
apply(YlA s en hp hp _ _ _(table_lanes target)_ Rep(N.le_refl _)W eq_refl);[reflexivity|reflexivity|intros;reflexivity]. }
change(memory last x=memory en x);apply(YHg en last hp target addr(n2w 1)v x Able Hp Fit M Tab K V Eval).
exists b,len;exact(conj Low(conj Len(conj End(conj(proj1(Yfk _ _)Sep b len(conj eq_refl eq_refl))Cell)))).
Qed.
End QcKc.
Module QcKd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QcKc QaA QGo Qjp QbNc QhH Qxl Qbd QaWx QT QU Qvl QQ QaWv Qac QaI QN Qaq Qbq.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import extra.
Import ListNotations.
Import SourceSemantics.
Lemma Yi1v {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr v:mapped s ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Ya s(strlit "addr")addr ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return v),t) ->forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros M(hp&old&fresh&warm&H&Al&Lim&BT&TF&FM&MF&FH&Bs&Ts&Bl&Tx&W& (Items&Pairs) &ND&Bounds)Addr Run a Low High.
destruct(Ybn _ _ _ _ YaF Bl ltac:(apply in_or_app;right;now left))as(xs&q&ys&Eq&Slot&_&Str).
assert(Q:List.In q((old++fresh)++warm)).
{ apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt. }
destruct(Items q Q)as(Ready&Clear).
assert(Own:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88)).
{ left;left;do 5 right;auto. }
destruct(Bounds _ _ Own)as(A&B&C).
cbn[Yi guestFn_record_pre_state_read body]in Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Mark&End).
rewrite(proj1(YeZ1 _ _ _ _ End)).
refine(Yi1u s mid true bs tx hp q addr(n2w 88)(w2n bs+80-88)a H Lim Ts Bs Slot Ready _ M Addr Mark A B C _).
- intros b len d size(-> & ->)Seg;exact(Clear _ _ _ _ Own Seg).
- unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Theorem Yi1w {F}(s mark marked before:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first addr v:YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ycf s ws bs ->mapped mark ->Yl mark=Yl s ->Ya mark(strlit "addr")addr ->evaluate(Yi guestFn_record_pre_state_read,mark)=(Some(panSem.Return v),marked) ->Yl before=Yl marked ->YbG before ws item kb bs pl rows n bo arr tx log builder msg fence first ->exists lo hi,88<=lo/\hi<=w2n ws/\Y3W before ws lo hi.
Proof.
intros C Placed M Entry A Run Next Cb.
assert(R:Yao mark bs pl rows n bo arr tx log builder msg fence first).
{ destruct(YcK s mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry C)as(_&_&_&hp&o&f&w&Lay&_);exists hp,o,f,w;exact Lay. }
pose proof(Yi1v mark marked bs pl rows n bo arr tx log builder msg fence first addr v M R A Run)as Keep.
pose proof(proj1 C)as(_&_&_&_&Base&_);unfold sourceBase in Base.
assert(P:Ycf before ws bs).
{ apply(Yhe s before ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed).
intros a L U;rewrite(f_equal(@memory 64 _)Next:memory before=memory marked),Keep by lia.
now rewrite(f_equal(@memory 64 _)Entry:memory mark=memory s). }
destruct P as(lo&hi&Min&tab&bound&kinds&live&child&_&_&_&Graph).
destruct Cb as((top&_&_&_&_&Ready) &_&_&hp&o&f&w& (H&_&Limit&BT&TF&FM&MF&FH&Bs&_) &_).
assert(Block:Ys4 before ws bs lo hi).
{ refine(Yg05 before before ws bs lo hi bound kinds live child Graph Bs _(proj1 Ready) (fun _ _=>eq_refl)).
exists hp;split;[exact H|lia]. }
exists lo,hi;exact(conj Min(conj(proj2(proj2(proj2 Block)))(Ycpj before ws bs lo hi Block))).
Qed.
End QcKd.
Module QcKe.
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
Import QbT0 QbSv Qgo QbT QRL Qav QaJ QaT Qaj Qmp Qbi QQ QahF QbSz Qai Qcw QaWv Q2M QJ Qb8 Qaa QN QG.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition Yi1x:=outside_names(map strlit["process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";"process_transaction";"process_unchecked_system_transaction";"run_frames"]).
Example dispatch_after_output_checked:forallb(cut_entry Yh2 YeYX Yi1x)(functions guestAst)=true/\
Yfc Yh2 YeYX Yi1x QG.entry_call=true/\
Yfc Yh2 YeYX Yi1x YA=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yi1y input ctxt s0 k sys s lower ws lo hi:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
reached QG.entry_call start main sys ->reached main sys Ycq s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yba start ws ->lower<=clock s ->88<=lo ->hi<=w2n ws ->Y3W s ws lo hi ->YgIO s ws.
Proof.
intros D start main Sys At U P Work Time Lo High Forest.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as Base.
destruct dispatch_after_output_checked as(Closed&Allowed&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Sys)as(q&out&Mark&Init&Before).
pose proof(Yc4 Yh2 _ _ _ _(proj1 M)Init Mark)as Member.
destruct block_output_dominates_messages as(_&_&_&Unique&_).
rewrite Unique in Member;destruct Member as[<-|[]].
pose proof(Yn _ _ _ _ _ _ Before At)as Path.
split.
- refine(YkO YgIW start s Ycq lower(proj1 ProofBatch0093.QbT0.YgCv)(proj2 ProofBatch0093.QbT0.YgCv)eq_refl eq_refl _ _ _ M Base U P _(Yn _ _ _ _ _ _ Sys At)Time).
+vm_compute;reflexivity.
+destruct tag;reflexivity.
+intros tag tail;destruct tag;reflexivity.
+vm_compute;reflexivity.
- split;[exact(YdZL start out s Yas Ycq M Base eq_refl Init Path)|].
destruct(YgIU start out Yas Ycq s M Base eq_refl Init Path)as(root&hash&nib&T&H&K&Low&End).
destruct Work as(_&_&_&n&Kn&Fit).
pose proof(eq_trans(eq_sym K)(eq_trans(YhyY input ctxt s0 k sys Ycq s D Sys At)Kn))as E;injection E as<-.
exists lo,hi,root,hash;split;[exact Forest|].
split;[exact T|split;[exact H|]].
unfold sourceBase in Low;lia.
Qed.
End QcKe.
Module QcKf.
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
Import QaA QcI Qjp Q9Q Qbgk Qb6 QT QU QbEd QQ Qac Qah Qb9 QcK8 QcJr QiI Qfh QaR Qas Qae.
Open Scope N_scope.
Lemma Yi1z {F}(s t:state 64 F)msg:Yl t=Yl s ->forall watch,Yhzz s msg watch ->Yhzz t msg watch.
Proof.
intros E watch(bs&tx&f&i&X&b&n&Low&Rt&O&High&Cell&Clear).
exists bs,tx,f,i,X,b,n;refine(conj Low(conj(Ya4 s t bs tx msg f i E X Rt)
(conj O(conj High(conj Cell _))))).
intros hp ws item W;apply(Clear hp ws item).
exact(cache_transfer t s hp ws item(eq_sym(f_equal(@Yy _)E))
(eq_sym(f_equal(@memaddrs 64 _)E))(eq_sym(f_equal(@be 64 _)E))W).
Qed.
 
Lemma Yi20 {F}(s t:state 64 F)bs tx msg fence first ws item next:
(exists Y,Y7 s bs tx msg fence first Y) ->YaC s ws item ->YaC t ws next ->Yb8 s t bs tx msg fence first ->
(forall hp,Yo s hp ->forall b len,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->Yaw(Y86 b len)item ->Yaw(Y86 b len)next) ->forall watch,Yhzz s msg watch ->Yhzz t msg watch.
Proof.
intros(Y&hp&_&_&_&H&_&_&_&TF&FM&MF&FH&B&T&_)
(old&Ptr&_&_&_&C) (top&_&_&_&_&K& (_&Sl) &_&_&V&Size&Str&Ready)Move Next watch(bs0&tx0&f&i&X&b&n&Low&Rt&O&High&Cell&Clear).
destruct Rt as(h&os&fs&ws0&P&A&Max&BL&_&_&_&_&Bs&Ts&Rest).
rewrite B in Bs;injection Bs as<-;rewrite T in Ts;injection Ts as<-.
unfold Yo in H,P;rewrite H in P;injection P as<-.
assert(R:Y7 s bs tx msg fence first X).
{ exists hp,os,fs,ws0;do 10(split;[assumption|]);exact Rest. }
exists bs,tx,fence,first,X,b,n;refine(conj Low(conj(Move X R)(conj O(conj High(conj Cell _))))).
intros stop w q(K' & (_&Sl') &_&_&V' &Size' &Str' &Ready').
rewrite K in K';injection K' as<-.
assert(E:q=next).
{ refine(Ya8 t stop top q next(conj V'(conj Size'(conj Str'(YJz _ _ _ _ _ _ Ready'))))
(conj V(conj Size(conj Str(YJz _ _ _ _ _ _ Ready))))_).
congruence. }
subst q.
destruct Rest as(_&_&_&_&_&Fit).
destruct(Fit b n O)as(L&Len&End).
exact(Next hp H b n L Len End(Clear old ws item C)).
Qed.
Lemma Yi21 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws item kb addr rv:mapped s ->Ygz s bs addr ->Ya s(strlit "addr")addr ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first ->YbG t ws item kb bs pl rows n bo arr tx log builder msg fence first ->forall watch,Yhzz s msg watch ->Yhzz t msg watch.
Proof.
intros M Ready K Run(Live&_&_&h&o&f&w&Lay&_)Post.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(RM:Y7 s bs tx msg fence first base)by(exists h,o,f,w;exact Lay).
refine(Yi20 s t bs tx msg fence first ws item item(ex_intro _ base RM)Live(proj1 Post)_(fun _ _ _ _ _ _ _ A=>A)).
intros X Rx.
set(O:=fun b len=>base b len \/X b len).
pose proof(Yij s bs tx msg fence first base X RM Rx)as Tables.
apply(YdY t bs tx msg fence first O X(fun b len P=>or_intror P)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
exact(proj1(Ygnu s t bs tx msg fence first addr rv O M Ready K Run Tables BsR TxR MsgR)).
Qed.
End QcKf.
Module QcKg.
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
Import QbA QbMS QbSr QbSv QbSa QbSu QbSq QbSt Qag QRL Qav Qan QaJ Qaj Qcd QQ Qab Qai Qcw QaWv Q2M QJ Qb8 Qac QanC Qcn Qaa QN Qaq Qas QG Qaqh Qaxu QbHa Qae Qau Qad QcF QcJq.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Theorem Yi22 input ctxt s0 k sys s t lower hp ws item ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
reached QG.entry_call start main sys ->reached main sys YUz s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yba start ws ->Yo s hp ->w2n hp<=w2n Yz ->YbX s hp ws item ->evaluate(YUz,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists h,Yo t h/\YbX t h ws item.
Proof.
intros D start main Sys At U P Work H Limit C Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(proj1(path_mapped _ _ _ _ M Root))as Code.
destruct(Yhw YUz s t(w2n hp)ret Code eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top&Ptr&Grow&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists top;split;[exact Ptr|].
refine(YeOY s t hp top ws item C Grow Dom Byte(Yar _ _(proj1 ProofBatch0093.QbSu.ws_frame)(YUz,s)Code(proj2 ProofBatch0093.QbSu.ws_frame)_ _ Run)_).
intros b n a Region Cell.
destruct Work as(Floor&_&_&nib&K&Low).
pose proof(YhyY input ctxt s0 k sys YUz s D Sys At)as Eq.
destruct C as(_&_&_&End&Ready).
assert(Range:w2n ws<=w2n a/\w2n a+8<=w2n hp).
{ unfold YB in Cell;destruct Region as[(-> & ->)|Seg].
- pose proof(proj2(Yde s hp item _ _ Ready(or_introl(conj eq_refl eq_refl))));lia.
- destruct(Yde s hp item b n Ready Seg);lia. }
exact(YgIL start s t ret nib hp a lower M(Yae _ _ _ D)Root U P H Limit(eq_trans Eq K)ltac:(lia)ltac:(lia) (proj2 Range)Run Time).
Qed.
Theorem Yi23 input ctxt s0 k sys s t lower hp fp sp lo hi ws nib empty code_hash item(owns:word 64->N->Prop)ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
reached QG.entry_call start main sys ->reached main sys YxW s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yba start ws ->YbX s hp ws item ->YaK s hp fp sp ->Ybz hp fp sp ->Yb5 s Yc9 Yc8 YG ->Y3W s ws lo hi ->FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n ws ->FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) ->88<=lo ->hi<=w2n ws ->88<=w2n empty ->w2n empty+32<=w2n ws ->Yaw owns item ->(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->evaluate(YxW,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists top next,Yo t top/\YbX t top ws next/\Yaw owns next.
Proof.
intros D start main Sys At U P Work WC A O Layout Forest Nib Room Default Hash Lo Hi EL EH Sep Bounds Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(YgGj s t ret(proj1 Ms)Run)as(x&z&v&Read&Frame&Get&Cases).
assert(H:Yo x hp)by(change(Yo(Yl x)hp);rewrite Frame;exact(proj1 A)).
destruct(YhyZ input ctxt s0 k sys x z lower hp hp ws item v D Sys(Yn _ _ _ _ _ _ At Read)U P H(conj(N.le_refl _)(proj1(proj2 O)))Work(YwO s x hp ws item Frame WC)Get(N.le_trans _ _ _ Time(Y8Z _ _ _ _ _ _ _ _ Read Run Get)))as(h&Hz&Bz&Cz&_).
destruct Cases as[Done|(e&y&u&last&out&Into&Entry&Call&Site&Next&Body&Exit)].
- exists h,item;split;[change(Yo(Yl t)h);rewrite Done;exact Hz|exact(conj(YwO z t h ws item Done Cz)Sep)].
- assert(Ae:Y8 e).
{ refine(YkO YfhG start e YvT lower(proj1 trie_entry_excluded)(proj2 trie_entry_excluded)eq_refl eq_refl _ _ _ M(Yae _ _ _ D)U P _(Yn _ _ _ _ _ _ Root Into)_).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- vm_compute;reflexivity.
- exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(Y8Z _ _ _ _ _ _ _ _ Into Run Call)(evaluate_clock _ _ _ _ Call))). }
assert(W:w2n ws<=w2n hp).
{ destruct WC as(_&_&_&Weak&Ready).
pose proof(proj2(Yde s hp item _ _ Ready(or_introl(conj eq_refl eq_refl))));lia. }
assert(He:Yo e h)by(change(Yo(Yl e)h);rewrite Entry;exact Hz).
destruct(YgIG s e y hp fp sp lo hi ws nib empty code_hash item owns out Ms A O Layout Forest(proj1 Work)Nib Room Default Hash Lo Hi W EL EH Into Ae(ex_intro _ h(conj He(conj(proj1 Bz)(YwO z e h ws item Entry Cz))))Sep Bounds Call)as(top&next&Hy&Grow&Cy&Away&_).
assert(Hu:Yo u top)by(change(Yo(Yl u)top);rewrite Next;exact Hy).
destruct(Yi22 input ctxt s0 k sys u last lower top ws next ret D Sys(Yn _ _ _ _ _ _ At Site)U P Work Hu(proj2 Grow)(YwO y u top ws next Next Cy)Body(N.le_trans _ _ _ Time(Y8Z _ _ _ _ _ _ _ _ Site Run Body)))as(fin&Hf&Cf).
exists fin,next;split;[change(Yo(Yl t)fin);rewrite Exit;exact Hf|exact(conj(YwO last t fin ws next Exit Cf)Away)].
Qed.
Theorem Yi24 input ctxt s0 k sys s t lower hp ws item(owns:word 64->N->Prop)ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
reached QG.entry_call start main sys ->reached main sys Ycq s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yba start ws ->Yo s hp ->YbX s hp ws item ->YgIO s ws ->Yaw owns item ->(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->evaluate(Ycq,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists top next,Yo t top/\YbX t top ws next/\Yaw owns next/\
(forall base len a,owns base len ->YB base len a ->w2n YG<=w2n a ->
(forall nib,FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n a) ->memory t a=memory s a).
Proof.
intros D start main Sys At U P Work H WC((h&fp&sp&A&O) &Layout&lo&hi&empty&code_hash&Forest&Default&Hash&Lo&Hi&EL&EH)Sep Bounds Run Time.
unfold Yo in H.
assert(Same:h=hp)by(unfold YaK in A;rewrite H in A;destruct A as[Eq _];now injection Eq).
subst h.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(proj1(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At)))as Code.
pose proof Work as(_&_&_&nib&K&Room).
pose proof(YhyY input ctxt s0 k sys Ycq s D Sys At)as Eq.
destruct(Ydt9 _ _ _ _ _ s t ret Run)as(b&ls&rt&v&z&last&En&Get&Edge&Tail&Exit).
assert(Decl:FLOOKUP Yh(strlit "ws_get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YxW,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs&_&L&_);unfold lookup_code in L;rewrite Code,Decl in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
set(e:=set_locals ls(dec_clock s))in*.
assert(Path:reached Ycq s YxW e)by(eapply reached_child;[apply reached_root|eapply bound_run;exact En]).
assert(Cut:lower<=clock z)by(exact(N.le_trans _ _ _ Time(Y8Z _ _ _ _ _ _ _ _ Path Run Get))).
assert(Fe:Y3W e ws lo hi).
{ apply(Ycpg s e ws hp lo hi Forest H);[exists hp;exact(conj H(conj(N.le_refl _)(proj1(proj2 O))))|reflexivity|intros;reflexivity]. }
destruct(Yi23 input ctxt s0 k sys e z lower hp fp sp lo hi ws nib empty code_hash item owns v D Sys(Yn _ _ _ _ _ _ At Path)U P Work(YwO s e hp ws item eq_refl WC)A O Layout Fe(eq_trans Eq K)Room Default Hash Lo Hi EL EH Sep Bounds Get Cut)as(top&next&Ptr&Ready&Away).
assert(Frame:Yl t=Yl z).
{ subst t;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail.
destruct(eval _ _)in Tail;try discriminate Tail;destruct(_<=? 32)in Tail;try discriminate Tail;injection Tail as _<-;reflexivity. }
exists top,next;split;[change(Yo(Yl t)top);rewrite Frame;exact Ptr|split;[exact(YwO z t top ws next Frame Ready)|split;[exact Away|]]].
intros base len a Own Cell Floor Low.
rewrite(f_equal(@memory 64 _)Frame:memory t=memory z).
assert(End:lower<=clock(snd(evaluate(Ycq,s))))by(rewrite Run;exact Time).
refine(Yhyc input ctxt s0 k sys s e z v nib hp a lower owns D Sys At U P H(proj1(proj2 O)) (eq_trans Eq K)Floor(Low nib(eq_trans Eq K))_(Yhyd input ctxt s0 k sys s hp ws item lower owns D Sys At U P H(proj1(proj2 O))Work WC Sep End)Path Get End).
exists base,len;exact(conj Own(conj Cell(Bounds base len Own))).
Qed.
End QcKg.
Module QcKh.
Import QcKf QcK8 QcJr Qb6 QaA.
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
Import QZ4 QcI QbNb Qb9G Qb92 QbSv Qcs Qag QRL Qav Qb8r QaJ Qaj QfX Qd6 QQ Qa6 Qab Qai Q2M Qao QJ Qb8 QcK6 QcKg Qcn Qaa Qbh QN Qaq Qas QG Qaz Qae Qfm Qjp Qn7 QhH QbA QY QmQ QcF.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition read_segments bs tx msg(tables:list table_instance) (b:word 64)(len:N):=
(b=bs/\len=80) \/ (b=tx/\len=72) \/ (b=msg/\len=176) \/exists r,List.In r tables/\YZ r b len.
Definition Yi25 bs tx msg kb tables b len:=read_segments bs tx msg tables b len \/ (b=YE bs/\len=64) \/ (b=kb/\len=32).
Theorem Yi26 input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
let tables:=(old++fresh)++warm in let X:=Yi25 bs tx msg kb tables in
reached QG.entry_call start YA sys ->reached YA sys Ycq s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yba start ws ->w2n ws<=w2n msg ->Yak bs tx ->YaC s ws item ->Yfal ws item bs ->
(forall b len,YnZ ws item b len ->YV b len kb 32) ->Ygq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
(forall r,List.In r tables ->Yaw(YnZ ws item)r) ->YgIO s ws ->Yto bs tx msg item ->w2n ws<=w2n bs ->88<=w2n kb ->w2n kb+32<=w2n bs ->evaluate(Ycq,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(forall watch,Yhzz s msg watch ->Yhzz t msg watch) /\
exists next,Yto bs tx msg next/\
(Ycf s ws bs ->Ycf t ws bs) /\
YbG t ws next kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start tables X Sys At U P Work Low Order(h&Ptr&_&_&Min&WC)Key Kb Lay Sep Reader Loc WS K88 KB Run Time.
pose proof Lay as(H&Align&Limit&BT&TF&FM&MF&FH&_&_&_&_&_&Group&_).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof Work as(Sponge&_&_&nib&K&Space).
pose proof(YhyY input ctxt s0 fuel sys Ycq s D Sys At)as Eq.
assert(Nib:FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib))by exact(eq_trans Eq K).
assert(ReadFit:forall b len,read_segments bs tx msg tables b len ->w2n bs<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[(-> & ->)|[(-> & ->)|[(-> & ->)|(r&I&Sg)]]];try solve[lia].
pose proof(Yf4Q s bs pl rows n bo arr tx log builder fence first hp tables r b len Group I Sg)as Start.
destruct(proj1 Group r I)as((Base&_&Stride&Ready) &_).
pose proof(Ycw s hp _ _ _ _ Ready Base Stride b len Sg);lia. }
assert(Fit:forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ destruct Order;intros b len[I|[(-> & ->)|(-> & ->)]];[specialize(ReadFit b len I)| |];lia. }
assert(Clear:Yaw X item).
{ intros b len c k[I|[(-> & ->)|(-> & ->)]]Seg.
- destruct I as[(-> & ->)|[(-> & ->)|[(-> & ->)|(r&In&Part)]]].
+destruct(proj1(Loc c k Seg));destruct Order;unfold YV;lia.
+exact(proj1(proj2(Loc c k Seg))).
+exact(proj2(proj2(Loc c k Seg))).
+destruct(Sep r In c k b len(or_intror Seg)Part);[right|left];assumption.
- destruct(Key c k(or_intror Seg));[right|left];assumption.
- destruct(Kb c k(or_intror Seg));[right|left];assumption. }
pose proof WC as(_& (_&Slot) &_&Span0&Ready0).
pose proof(proj2(Yde s hp item(Yx item)88 Ready0(or_introl(conj eq_refl eq_refl))))as Space0.
assert(Lo:88<=w2n ws)by(change(2701132496<=w2n ws)in Sponge;lia).
set(hold:=fun b len=>X b len \/ (b=ws/\len=w2n(Yx item)-w2n ws) \/
(b=bs/\len=w2n(YE bs)+64-w2n bs)).
assert(Hold:Yaw hold item).
{ intros b len c width[Own|[(-> & ->)|(-> & ->)]]Seg.
- exact(Clear b len c width Own Seg).
- left;pose proof(YtY s hp item Ready0 c width Seg);lia.
- destruct(proj1(Loc c width Seg));destruct Order;unfold YV;lia. }
assert(Range0:forall b len,hold b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[Own|[(-> & ->)|(-> & ->)]];[exact(Fit b len Own)|lia|destruct Order;lia]. }
set(protected:=fun b len=>88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\Yaw(Y86 b len)item).
assert(Extend:forall b len,hold b len ->protected b len).
{ intros b len I;destruct(Range0 b len I)as(L&W&E);refine(conj L(conj W(conj E _))).
intros u m c k(-> & ->)Seg;exact(Hold b len c k I Seg). }
destruct(Yi24 input ctxt s0 fuel sys s t lower hp ws item protected ret D Sys At U P Work H WC Reader(fun b len c k I=>proj2(proj2(proj2 I))b len c k(conj eq_refl eq_refl))
(fun b len I=>conj(proj1 I)(conj(proj1(proj2 I))(proj1(proj2(proj2 I)))))Run Time)as(stop&next&Top&Ready&AllSep&AllKeep).
pose proof(fun b len c k I=>AllSep b len c k(Extend b len I))as Protected.
pose proof(fun b len a I=>AllKeep b len a(Extend b len I))as Keep.
assert(Away:Yaw X next)by(intros b len c k I;exact(Protected b len c k(or_introl I))).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(proj1 Ms)as Code.
assert(LowHp:sourceBase<=w2n hp)by lia.
assert(Range:Ygg s)by(exists hp;split;[exact H|exact(conj LowHp(conj Limit Align))]).
destruct(Ywf QG.entry_call start 0(proj1 M)Base(Yvw start M Base)(Ycq,s)Root eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Al).
unfold Yo in Top;rewrite Top in Ptr;injection Ptr as<-.
assert(Names:forall k,List.In k Yf5L ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(ProofBatch0080.Qb9G.storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yar _ _ Closed(Ycq,s)(proj1 Ms)AtKey _ _ Run). }
pose proof(Names(strlit "bs") (or_introl eq_refl))as Bs.
pose proof(Names(strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
destruct(Yhw Ycq s t(w2n hp)ret Code eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(q&Q&Span).
unfold Yo in Q;rewrite Top in Q;injection Q as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(LayoutKeep:forall a,Yh8 bs tx msg tables a ->memory t a=memory s a).
{
assert(Frame:forall b len a,read_segments bs tx msg tables b len ->YB b len a ->memory t a=memory s a).
{ intros b len a I Cell;specialize(ReadFit b len I).
refine(Keep b len a(or_introl(or_introl I))Cell _ _);unfold YB in Cell;[lia|].
intros ptr Val;rewrite Nib in Val;injection Val as<-;lia. }
intros a[C|[C|[C|(r&b&len&I&Sg&C)]]].
- apply(Frame bs 80 a);[left;auto|exact C].
- apply(Frame tx 72 a);[right;left;auto|exact C].
- apply(Frame msg 176 a);[right;right;left;auto|exact C].
- apply(Frame b len a);[do 3 right;exists r;auto|exact C].
}
split.
{ refine(Yi20 s t bs tx msg fence first ws item next _(ex_intro _ hp(conj H(conj Align(conj Limit(conj Min WC)))))
(ex_intro _ stop(conj Top(conj Al(conj(proj2 Span)(conj Min Ready)))))
(YZM s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
Lay Top Al Span Bs Ts Dom Byte LayoutKeep)_).
- exists(YS bs pl rows n bo arr tx log builder fence first),hp,old,fresh,warm;exact Lay.
- intros h0 P0 b len L Width End Disj c k d size(-> & ->)Seg.
unfold Yo in P0;rewrite H in P0;injection P0 as<-.
exact(AllSep b len d size(conj L(conj Width(conj End Disj)))Seg). }
exists next;split.
- intros c k Sg;split.
+pose proof(Protected bs(w2n(YE bs)+64-w2n bs)c k(or_intror(or_intror(conj eq_refl eq_refl)))Sg)as Zone.
unfold YV in Zone;destruct Order;lia.
+split.
*apply(Away tx 72 c k);[left;right;left;auto|exact Sg].
*apply(Away msg 176 c k);[left;right;right;left;auto|exact Sg].
- split.
1:{ intros(lo&hi&Minimum&Placed).
exists lo,hi;split;[exact Minimum|].
apply(Yrr s t ws bs lo hi _ Placed Slot Span0).
intros a L U0.
refine(Keep ws(w2n(Yx item)-w2n ws)a(or_intror(or_introl(conj eq_refl eq_refl)))_ _ _).
- unfold YB;lia.
- lia.
- intros ptr Val;rewrite Nib in Val;injection Val as<-;lia. }
split;[exists stop;exact(conj Top(conj Al(conj(proj2 Span)(conj Min Ready))))|].
split.
+intros b len[Ws|Sg];[apply Key;now left|].
destruct(Away _ _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))Sg);[right|left];assumption.
+split.
*intros b len[Ws|Sg];[apply Kb;now left|].
destruct(Away _ _ _ _(or_intror(or_intror(conj eq_refl eq_refl)))Sg);[right|left];assumption.
*exists stop,old,fresh,warm;split.
-- apply(YqZ s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Top Al Span Bs Ts Dom Byte).
exact LayoutKeep.
-- intros r I c k b len[Ws|Sg]Rw;[apply(Sep r I c k b len);[now left|exact Rw]|].
assert(Z:X b len)by(left;do 3 right;exists r;auto).
destruct(Away b len c k Z Sg);[right|left];assumption.
Qed.
Theorem Yi27 input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
let tables:=(old++fresh)++warm in let X:=Yi25 bs tx msg kb tables in
reached QG.entry_call start YA sys ->reached YA sys Ycq s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yba start ws ->w2n ws<=w2n msg ->Yak bs tx ->YaC s ws item ->Yfal ws item bs ->
(forall b len,YnZ ws item b len ->YV b len kb 32) ->Ygq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
(forall r,List.In r tables ->Yaw(YnZ ws item)r) ->YgIO s ws ->Yto bs tx msg item ->w2n ws<=w2n bs ->88<=w2n kb ->w2n kb+32<=w2n bs ->evaluate(Ycq,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yhzu start t msg false.
Proof.
intros D start tables X Sys At U P Work Low Order Live Key Kb Lay Sep Reader Loc WS K88 KB Run Time.
destruct(Yi26 input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ret
D Sys At U P Work Low Order Live Key Kb Lay Sep Reader Loc WS K88 KB Run Time)as(_&next&Gaps&_&Cache).
exists ws,next,kb,bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
refine(conj Work(conj Low(conj _(conj Cache Order)))).
intros b len c k(-> & ->)Seg;exact(proj2(proj2(Gaps c k Seg))).
Qed.
End QcKh.
Module QcKi.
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
Import QGo Qjp QbZ8 QbSX QbZK QbTr QbTy QbNJ QiA QY QT QU QaJ Qap QjX QdE QQ Qa6 QmA Qs4 Q5I Qab Q2M Qaf Qao QJ Qb8 Qac QcK5 QcK6 QcJr QN Qas SiteTracker Qaz Qbv Qea Qad.
Import QcKd QcJh QhH Qxl Qaa Qaq QbNb QaWv QcKe QcKh QaV Qaj Qai QG Q9Q Qbgf Qfm.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem Yi28 {F}(h x:state 64 F)bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target site args p ls rt:mapped h ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yak bs tx ->
(forall q u,lreach(Yi guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yrg ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygz h bs target ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Ycf h ws bs ->w2n kb+128<=w2n ws ->lreach(Yi guestFn_op_sstore)h site x ->YN site(strlit "get_storage_original")args ->QJ.entry_call x(strlit "get_storage_original")args p ls rt ->p=Yi guestFn_get_storage_original/\
let c:=set_locals ls(dec_clock x)in
Ycf c ws bs/\YbG c ws cache kb bs pl rows n bo arr tx log builder msg fence first/\
Ygz c bs target/\Ya c(strlit "addr")target.
Proof.
intros M Links Ev Fr Kb K88 KB Order All Safe Ptr Cell Key Cache Placed PW At Here En.
destruct(YhyD h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb K88 KB Order All Cache x site args At Here)as(Slab&Cx&Keys&Shape&_).
subst site.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
pose proof(YVS h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At)as T.
destruct(YMc x target args p ls rt(Yc2 _ _ _ _(proj1 M)At)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
split;[reflexivity|].
split.
{ refine(Yhe h c ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed _).
intros ptr L H;exact(Slab ptr ltac:(lia)H). }
split;[exact(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)|].
exact(conj(YhU x c bs target eq_refl(Keys target Key))Addr).
Qed.
Definition Yi29 {F}(start h:state 64 F)msg:=exists bs pl rows n bo arr tx log builder fence first ev kb a b ws cache cm target,w2n ws<=w2n bs/\Yba start ws/\
Yto bs tx msg cache/\
Ycf h ws bs/\w2n kb+128<=w2n ws/\
Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b/\
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) /\YH ev/\
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) /\88<=w2n kb/\
Yak bs tx/\
(forall q u,lreach(Yi guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) /\
Yrg ev cm kb/\
Yj h ev 112=Word cm/\Yj h cm 32=Word target/\Ygz h bs target/\
YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Lemma Yi2A {F}(start s t:state 64 F)msg:Yl t=Yl s ->Yhzu start s msg false ->Yhzu start t msg false.
Proof.
intros E(ws&item&kb&bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&W&L&A&C&O).
exists ws,item,kb,bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
exact(conj W(conj L(conj A(conj(YcK s t ws item kb bs pl rows n bo arr tx log builder msg fence first E C)O)))).
Qed.
Theorem Yi2B input ctxt s0 k lower sys h msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys(Yi guestFn_op_sstore)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YA,sys))) ->mapped h ->Yi29 start h msg ->forall site x args p ls rt f,lreach(Yi guestFn_op_sstore)h site x ->YN site f args ->QJ.entry_call x f args p ls rt ->
(f=strlit "get_storage_original" ->Yhzu start(set_locals ls(dec_clock x))msg true) /\
(f=strlit "get_storage" ->Yhzu start(set_locals ls(dec_clock x))msg false).
Proof.
intros D start Sys VisitH U P Cut M(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ev&kb&a&b&ws&cache&cm&target&WS&Work&Loc&Placed&PW&Links&Ev&Fr&Kb&K88&Order&All&Safe&Ptr&Cell&Key&Cache)site x args p ls rt f At Here En.
assert(Lo:w2n bs+80<=w2n msg).
{ pose proof(proj1 Links)as(_&_&_&_&_&_&_&BT&TF&FM&_);lia. }
assert(Low:w2n ws<=w2n msg)by lia.
assert(Sep:Yaw(Yhye msg)cache).
{ intros c len d size(-> & ->)Seg;exact(proj2(proj2(Loc d size Seg))). }
assert(Old:forall u site0 args0 body ol ort,lreach(Yi guestFn_op_sstore)h site0 u ->YN site0(strlit "get_storage_original")args0 ->QJ.entry_call u(strlit "get_storage_original")args0 body ol ort ->body=Yi guestFn_get_storage_original/\
let c:=set_locals ol(dec_clock u)in
Ycf c ws bs/\YbG c ws cache kb bs pl rows n bo arr tx log builder msg fence first/\
Ygz c bs target/\Ya c(strlit "addr")target).
{ intros u site0 args0 body ol ort;exact(Yi28 h u bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target site0 args0 body ol ort M Links Ev Fr Kb K88 ltac:(lia)Order All Safe Ptr Cell Key Cache Placed PW). }
split;intro Eq;subst f.
- destruct(Old _ _ _ _ _ _ At Here En)as(_&_&C&K&Addr).
exists ws,cache,kb,bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
refine(conj Work(conj Low(conj Sep(conj C _)))).
exists target;exact(conj K Addr).
- destruct(YMd h x site args At Here)as(_&u&op&ol&ort&value&z&Visit&Called&Enter&Read&E).
refine(Yi2A start z(set_locals ls(dec_clock x))msg ltac:(rewrite E;reflexivity)_).
destruct(Old _ _ _ _ _ _ Visit Called Enter)as(-> &Pc&C&K&Addr).
set(c:=set_locals ol(dec_clock u))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Visit)Called Enter)as Hit.
destruct(YZ2 _ h c z target value Hit(YP _ _(proj1 M)_ _ Hit)Addr Read)as[Frame|(mark&marked&before&done_&val&AtMark&Entry&A&Write&Next&B&AtWitness&Run&Exit)].
+exists ws,cache,kb,bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
exact(conj Work(conj Low(conj Sep(conj(YcK c z ws cache kb bs pl rows n bo arr tx log builder msg fence first Frame C)Order)))).
+refine(Yi2A start done_ z msg Exit _).
pose proof(Y2b mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb target val(YcK c mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry C)
(YhU c mark bs target Entry K) (path_mapped _ _ _ _ M AtMark)A Write)as Ck.
destruct(YcK marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as(Live&Gap&KB&hp&o&f&w&Lay&Apart).
pose proof(Yn _ _ _ _ _ _ VisitH AtWitness)as Path.
pose proof(YaO _ _ _ _ Path)as Time;rewrite Run in Time.
destruct(Yi1w c mark marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first target val
C Pc(path_mapped _ _ _ _ M AtMark)Entry A Write Next(YcK marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck))as(lo&hi&Minimum&Bound&Forest).
assert(Clock:lower<=clock before)by exact(N.le_trans _ _ _(N.le_trans _ _ _ Cut Time)(evaluate_clock _ _ _ _ Run)).
pose proof(Yi1y input ctxt s0 k sys before lower ws lo hi D Sys Path U P Work Clock Minimum Bound Forest)as Ready.
exact(Yi27 input ctxt s0 k sys before done_ lower ws cache kb bs pl rows n bo arr tx log builder msg fence first
hp o f w value D Sys Path U P Work Low Order Live Gap KB Lay Apart Ready Loc WS K88
ltac:(lia)Run(N.le_trans _ _ _ Cut Time)).
Qed.
Definition Yi2C {F}(start:state 64 F)lower(s:state 64 F)ev rec msg:=forall h,reached YA s(Yi guestFn_op_sstore)h ->Yl h=Yl s ->Yi29 start h msg/\
forall site args x body ls rt v z,lreach(Yi guestFn_op_sstore)h site x ->YN site(strlit "set_storage")args ->qbb s ev rec x ->QJ.entry_call x(strlit "set_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yhzs(set_locals ls(dec_clock x))msg.
Theorem Yi2D input ctxt s0 k lower s ev rec msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YA,s))) ->mapped s ->Yi2C start lower s ev rec msg ->Yhzv start lower s ev rec msg.
Proof.
intros D start Sys U P Cut M Duties h At Frame site f args x body ls rt v z In Lex Here Q En Run Time.
destruct(Duties h At Frame)as(Seed&Write).
destruct(Yi2B input ctxt s0 k lower s h msg D Sys At U P Cut(path_mapped _ _ _ _ M At)Seed site x args body ls rt f Lex Here En)as(Old&Current).
refine(conj Old(conj Current _)).
intro E;subst f;exact(Write site args x body ls rt v z Lex Here Q En Run Time).
Qed.
End QcKi.
Module Qte.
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
Import SourceSemantics.
Import alignment.
Import QgK QeH Qag Qav QaJ QaT Qaj Qc4 Qdx Qmp QaD Qb7 Qbi QbBn QcJv QQ Qc9 Qaf QJ QaI QN QG Qaz Qbv QbBm Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem Yi2E input ctxt s0 k s bs tx:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->w2n bs+80<=w2n tx ->w2n bs<=w2n Yz ->exists log,FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) /\
w2n(YE bs)+64<=w2n log/\w2n bs+80<=w2n log/\w2n log+YJ<=w2n tx.
Proof.
intros D start Site Bs Ts Fit Limit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
destruct dispatch_after_init_checked as(Closed&Init&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Init Bad Site)as(q&st&K&Visit&From).
pose proof(Yc4 Yd4 _ _ _ _(proj1 M)Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YP _ _(proj1 M)_ _ Visit)as Cs.
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(block&B&Key).
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)From))in Bs;rewrite B in Bs;injection Bs as<-.
destruct(YAU start st M(Yae _ _ _ D)Visit)as(buf&log&stop& (Buf&J&Cap&Pt) &Pre&Size).
change(FLOOKUP(globals st)sk_key=Some(ValWord buf))in Buf;rewrite Key in Buf;injection Buf as<-.
assert(Floor:YjJ(Yky(w2n log+YJ))st).
{ exists stop;split;[exact Pt|unfold Yky;lia]. }
destruct(YfJw st _ Cs Floor(YfK0 input ctxt s0 k st D Visit)_ _ From)as(w&W&Bound).
rewrite Ts in W;injection W as<-.
assert(Keep:forall key,Y5t key ->FLOOKUP(globals s)key=FLOOKUP(globals st)key).
{ intros key[Stable All];exact(proj2(Yal _ _ All _ _ _ _ Cs Stable From)). }
destruct journal_globals_fixed as[J0 Cap0].
exists log;rewrite(Keep _ J0),(Keep _ Cap0).
refine(conj J(conj Cap(conj Pre(conj _ _)))).
- pose proof(YlR _ Limit);lia.
- destruct Bound as[->|Ok];[change(w2n block+80<=0)in Fit;lia|exact Ok].
Qed.
Definition Yi2F(s:state 64 HostMemory.HostMemory)(ev rec:word 64):=exists bs pl rows n bo arr tx log builder msg fence first,Yao s bs pl rows n bo arr tx log builder msg fence first/\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log).
Theorem Yi2G input ctxt s0 k s ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->Yi2F s ev rec ->Yhz0 s ev rec.
Proof.
intros D start Site(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&R&J).
pose proof R as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yi2E input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as(l&H&Cap&_&Before&After).
rewrite J in H;injection H as<-.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;auto.
Qed.
End Qte.
Module QcKj.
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
Import Qjh QbYb Qhe QbTk Qb6 Qbbl QDN QiA QT Qan Qr8 Qm5 QaD QgB Qai Qao QJ QeI QcKW Qaa SiteTracker QG.
Import Qar QbUB QbgV QbN4 QOZ QbN0 Qa6 Qbb QcKX Qaz Qad QbUe QbTq QbUE QbTt QbTu Qcc Qap QAK QQ QcKY QN Qbv Qac Qab.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Definition YA6 {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb origin:=Yi1O x bs pl rows n bo arr tx log builder msg fence first kb(snd origin) /\
Yi1Q x bs tx msg fence first origin.
Theorem Yi2H {F}(h t:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first kb origin lower
r site0 x0 args0:let I:=fun x=>YA6 x bs pl rows n bo arr tx log builder msg fence first kb origin in
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n kb+32<=scratchStart ->Yak bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
(forall site x,lreach opcode h site x ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))) ->
(forall site f args x body ls rt v z,
(f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage") ->lreach opcode h site x ->YN site f args ->I x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z) ->I h ->evaluate(opcode,h)=(r,t) ->lower<=clock t ->lreach opcode h site0 x0 ->YN site0(strlit "set_storage")args0 ->I x0.
Proof.
intros I M Ev Fr Kb Low Fit Room Order Gap After All Writers Init Run Time At Here.
refine(YgL5 h t ev I r lower site0 x0 args0 M Ev Fr _ _ _ Init Run Time At Here).
- intros x y E((Ix&prior&address&lo&items&OK&Rows) &Q).
split.
+split;[exact(YdO x y bs tx E Ix)|].
exists prior,address,lo,items;split;[exact OK|].
exact(YcN x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
ltac:(destruct Order;lia)After E Rows).
+exact(Yi1R x y bs tx msg fence first origin(Ya4 x y bs tx msg fence first E)Q).
- intros x y _(G&D&B&W) (Rows&Q).
exact(Yi1S bs pl rows n bo arr tx log builder msg fence first kb origin x y
Low Fit Order Gap After G D B(or_introl W)Rows Q).
- intros site f args x body ls rt v z[Prefix|Other]Lex Call Pre En Body End.
2:{ exact(Writers site f args x body ls rt v z Other Lex Call Pre En Body End). }
pose proof(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDd Lex))Ev)as Ex.
destruct(YIl h x z ev kb bs site f args body ls rt v M Kb Room ltac:(pose proof(w2n_lt log);lia)Lex Call Prefix En Body Ex(All site x Lex))as(Gl&Eff).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
refine(Yi1S bs pl rows n bo arr tx log builder msg fence first kb origin x z
Low Fit Order Gap After Gl D B _(proj1 Pre)(proj2 Pre)).
destruct Eff as[S|W];[left|now right].
intros a EndA;apply S;intro Bad;pose proof(Yur ev a Fr Bad);lia.
Qed.
End QcKj.
Module QcKk.
Import QcKY Qr8 QDN Qb6 QjX QcK5 QcJl.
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
Import Qh8 QGo Qjp QhH Qxl Q9Q Qee QbNb QY QT Qko QLY QaJ QaF QCC QgB QjX QdV QmA Qku Qaf Qao QJ Qb8 Qac QcKi QcK5 Qaa QN SiteTracker QG Qea.
Import Qfm QcKW Qhe QbZ8 Qan QaD QQ Qap Qad Qab Qm5 Qai QcKX QbZN.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition Yi2I {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=Ykw s bs pl rows n bo arr tx log builder msg fence first.
Theorem Yi2J input ctxt s0 k s h ev bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->reached YA s(Yi guestFn_op_sstore)h ->Yl h=Yl s ->YF s ev ->Yl3 bs pl rows n bo arr tx log builder msg fence first s ->Yom s ->YcB bs tx msg fence first s ev ->Yi2I s bs pl rows n bo arr tx log builder msg fence first ->Yi29 start h msg/\
exists kb cm target,YH ev/\FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) /\w2n kb+32<=scratchStart/\
Yrg ev cm kb/\Yj h ev 112=Word cm/\Yj h cm 32=Word target/\
Ycv bs tx msg fence first h target.
Proof.
intros D start Site At E Ev(child&rec&a&b&Fr&Lo&Gap&Stack&L)
(bs0&tx0&B&T&Code&Reads)Target Head.
pose proof(proj1 Stack)as Ch;unfold YF in Ev,Ch;rewrite Ev in Ch;injection Ch as<-.
pose proof(proj1 L)as(hp&o&f&w&H&Al&Max&BT&TF&FM&MF&FH&Bs&Ts&_).
rewrite Bs in B;injection B as<-;rewrite Ts in T;injection T as<-.
assert(Ix:YdR s bs pl rows n bo arr tx log builder msg fence first)by exact(conj(proj1 L)(conj Code Reads)).
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&Low&_&BL&Kb&Fit).
rewrite Bs in BL;injection BL as<-.
destruct(Ymz input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site Head Kb)as(Order&ws&cache&WS&Work&PW&Loc&Placed&Cache&_).
destruct(YGL s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)as(cm&target&Ptr&Cell&Safe&Key).
pose proof(Yik s h ev rec bs pl rows n bo arr tx log builder msg fence first a b E(conj Stack L))as(St&Lh).
assert(G:globals h=globals s)by exact(f_equal(@globals _ _)E).
assert(Mem:memory h=memory s)by exact(f_equal(@memory _ _)E).
split.
2:{ exists kb,cm,target.
refine(conj Fr(conj(proj1 St)_)).
split;[rewrite G;exact Kb|].
split;[change(w2n Yz)with scratchStart in Max;lia|].
split;[exact Safe|].
destruct(YfP bs tx msg fence first s h ev E Target)as(p&value&P&C&KeyAt&_).
unfold Yj in P,C;rewrite Mem in P,C;unfold Yj in Ptr,Cell.
rewrite Ptr in P;injection P as<-;rewrite Cell in C;injection C as<-.
unfold Yj;rewrite Mem;exact(conj Ptr(conj Cell KeyAt)). }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ev,kb,a,b,ws,cache,cm,target.
refine(conj WS(conj Work(conj Loc(conj(Yoi s h ws bs E Placed)(conj PW(conj Lh(conj(proj1 St)(conj Fr _)))))))).
split;[rewrite G;exact Kb|].
change(2701131776<=w2n kb)in Low.
assert(K88:88<=w2n kb)by lia.
refine(conj K88(conj Order _)).
split.
- intros q u Lex.
pose proof(Yn _ _ _ _ _ _ At(Yac _ _ _ _ Lex))as Visit.
destruct(Ylm input ctxt s0 k s q u D Site Visit)as(other&Bo&Sk).
assert(C:code s=Yh)by exact(YP QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _ Site).
rewrite(YBN s u _ C Visit),Bs in Bo;injection Bo as<-;exact Sk.
- split;[exact Safe|].
split;[unfold Yj;rewrite Mem;exact Ptr|].
split;[unfold Yj;rewrite Mem;exact Cell|].
exact(conj(YhU s h bs target E Key)(YcK s h ws cache kb bs pl rows n bo arr tx log builder msg fence first E Cache)).
Qed.
Definition Yi2K {F}(start:state 64 F)lower(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):=Yi2I s bs pl rows n bo arr tx log builder msg fence first/\
forall h,reached YA s(Yi guestFn_op_sstore)h ->Yl h=Yl s ->forall site args x body ls rt v z,lreach(Yi guestFn_op_sstore)h site x ->YN site(strlit "set_storage")args ->qbb s ev rec x ->QJ.entry_call x(strlit "set_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->forall kb cm target,FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
(Ycb h bs tx msg fence first target ->Ycb x bs tx msg fence first target) /\
Yi1O x bs pl rows n bo arr tx log builder msg fence first kb Gd/\
Yb8 h x bs tx msg fence first.
Definition Yi2L {F}(start:state 64 F)lower(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):=forall h,reached YA s(Yi guestFn_op_sstore)h ->Yl h=Yl s ->Yi29 start h msg/\
forall site args x body ls rt v z,lreach(Yi guestFn_op_sstore)h site x ->YN site(strlit "set_storage")args ->qbb s ev rec x ->QJ.entry_call x(strlit "set_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yhzs(set_locals ls(dec_clock x))msg/\
(forall watch,(forall kb,FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->Yb8 s(set_locals ls(dec_clock x))bs tx msg fence first ->forall prior address lo items,Gd address items ->Ybw x bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->Yi1I(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first kb watch) ->YhyI(set_locals ls(dec_clock x))msg watch).
Lemma Yi2M {F}(start:state 64 F)lower s ev rec bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):Yi2L start lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd ->Yi2C start lower s ev rec msg.
Proof.
intros Both h At E;destruct(Both h At E)as(Read&Write).
split;[exact Read|].
intros site args x body ls rt v z Lex Here Q En Run Time.
exact(proj1(Write site args x body ls rt v z Lex Here Q En Run Time)).
Qed.
Theorem Yi2N input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->YF s ev ->Yl3 bs pl rows n bo arr tx log builder msg fence first s ->Yom s ->YcB bs tx msg fence first s ev ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->mapped s ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yi2K start lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd ->Yi2L start lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd.
Proof.
intros D start Site Ev Warm Core Target U P M Low B L(Seed&Write)h At Frame.
destruct(Yi2J input ctxt s0 k s h ev bs pl rows n bo arr tx log builder msg fence first
D Site At Frame Ev Warm Core Target Seed)as(Read&kb&cm&target&Fr&Name&Kb&Fit&Safe&Ptr&Cell&Query).
split;[exact Read|].
intros site args x body ls rt v z Lex Here Q En Run Time.
destruct(Write h At Frame site args x body ls rt v z Lex Here Q En Run Time kb cm target Kb Ptr Cell)as(Carry& (Indexes&prior&address&lo&items&OK&Data) &Pass).
assert(Rows:Yi1M x bs pl rows n bo arr tx log builder msg fence first kb).
{ split;[exact Indexes|exists prior,address,lo,items;exact Data]. }
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(proj1(YSr h x ev cm target kb site args body ls rt Mh Fr Name Kb Fit Safe Ptr Cell Lex Here En))as Body.
assert(Qx:YcL bs target \/Ycb x bs tx msg fence first target).
{ destruct Query as[Old|New];[now left|right;exact(Carry New)]. }
destruct(Yi1N input ctxt s0 k lower h site x args body ls rt bs pl rows n bo arr tx log builder msg fence first target kb
D(Qaa.Yn _ _ _ _ _ _ Site At)U P Low B L Lex Here En Body Qx Rows)as(Mode&Ready).
destruct(Yi1K h x ev cm target kb site args body ls rt v z lower bs pl rows n bo arr tx log builder msg fence first
Mh Fr Name Kb Fit Safe Ptr Cell Lex Here En Low B L Mode Run Time Ready)as(Ordinary&Packet).
split;[exact Ordinary|intros watch R;apply Packet;refine(R kb Kb _ prior address lo items OK Data)].
refine(YeO s h _ bs tx msg fence first(Ya4 s h _ _ _ _ _ Frame)_).
exact(YeO h x _ bs tx msg fence first Pass(Ya4 x(set_locals ls(dec_clock x))_ _ _ _ _ eq_refl)).
Qed.
End QcKk.
Module QcKl.
Import QcKY.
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
Import Qhe QbkV QbSD Qb6 Qbd Qr8 QaD QkZ QakO Qd6 QcKj QN QaQ Qae Qad QIx QZ Qb9 QY Qbq QaW Qaq Qas.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Theorem Yi2O {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb(origin:Yi1P F)stop prior address lo items hp old fresh warm:w2n log+YJ<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->Yo t stop ->aligned 3 stop ->w2n stop<=w2n Yz ->
(forall hp,Yo s hp ->w2n hp<=w2n stop) ->snd origin address items ->Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->Ygq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
(forall a,Y7V bs tx msg log(items++(old++fresh)++warm)a ->memory t a=memory s a) ->
(YA6 s bs pl rows n bo arr tx log builder msg fence first kb origin ->YA6 t bs pl rows n bo arr tx log builder msg fence first kb origin) /\
Yfx s t tx msg/\
Ybw t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.
Proof.
intros After D B Names Bs Ts P Al Limit Grow
OK Rows Lay Frame.
pose proof(proj1 Lay)as H.
specialize(Grow hp H).
pose proof(Ygus s t stop bs pl rows n bo arr tx prior log kb address builder msg fence first lo hp old fresh warm items
Rows Lay After D B Names Bs Ts Frame P Al(conj Grow Limit))as Post.
assert(Keep:forall a,Yh8 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a A;apply Frame;left.
destruct A as[X|[X|[X|(r&b&len&I&Sg&Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now right|exact(conj Sg Cell)]. }
split.
2:{ split;[|exact Post].
pose proof Post as(_& (_&_&_&_&_&Rt&_) &_).
pose proof Lay as(_&_&Max&_&TF&FM&Top&Fit&_&_&_&Tx&_&Group&_).
refine(YgOb s t bs pl rows n bo arr tx log builder msg fence first Rt D B _ _ _).
- unfold Yj;apply Keep;right;right;left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold Yj;apply Keep;right;left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind h r Ph Slot Tr b len a Seg Cell.
unfold Yo in Ph;rewrite H in Ph;injection Ph as<-.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybn _ _ _ _ spec Tx Member)as(pre&q&rest&Eq&Binding).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(Ya8 s hp hp r q(proj1 Tr) (proj1(proj1 Group q I))Same)as Id;subst q.
apply Keep;do 3 right;exists r,b,len;auto. }
intros((Ix&_) &Q).
split.
- split.
+destruct Ix as((ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb).
unfold Yo in Ha,Hb;rewrite H in Ha,Hb;injection Ha as<-;injection Hb as<-.
assert(Bin:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(YdgM s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm false(Build_record_table 8 20 24 32)a Lay(or_introl eq_refl)ltac:(change(8+8<=72);lia)Sa Ra Grow D B Keep)as(As&Ar).
destruct(YdgM s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm true
_ b Lay Bin ltac:(change(72+8<=80);lia)Sb Rb Grow D B Keep)as(Bs' &Br).
split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs'(conj Br Wb)))].
+exists prior,address,lo,items;split;[exact OK|].
exact Post.
- exact(Yi1R s t bs tx msg fence first origin(YZM s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
Lay P Al(conj Grow Limit)Bs Ts D B Keep)Q).
Qed.
End QcKl.
Module QcKm.
Import QcKY.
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
Import QZ4 QcI QbNb Qb9G Qb92 QbSv Qcs Qag QRL Qav Qb8r QaJ Qaj QfX Qd6 QQ Qa6 Qab Qai Q2M Qao QJ Qb8 QcK6 QcKg Qcn Qaa Qbh QN Qaq Qas QG Qaz Qae Qfm QfM Qan QbSD Qr8 QaD QkZ QcKh QcKl QcKj Qad QIx.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
 
Definition Y6s {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb item(Gd:row_guard) :=
(forall b len,YZ item b len ->YV log YJ b len) /\
exists prior address lo inner,Gd address inner/\
Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo inner/\
forall r,List.In r inner ->Yaw(YZ item)r.
Definition Yi2P bs tx msg log tables b len:=read_segments bs tx msg tables b len \/ (b=log/\len=YJ).
Theorem Yi2Q input ctxt s0 fuel sys s t lower ws item kb(target:Yi1P HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
reached QG.entry_call start YA sys ->reached YA sys Ycq s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yba start ws ->w2n ws<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YaC s ws item ->YgIO s ws ->
(exists prior address lo inner hp old fresh warm,snd target address inner/\
Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo inner/\
Ygq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm/\
Yaw(Yi2P bs tx msg log(inner++(old++fresh)++warm))item) ->evaluate(Ycq,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(YA6 s bs pl rows n bo arr tx log builder msg fence first kb target ->YA6 t bs pl rows n bo arr tx log builder msg fence first kb target) /\
Yfx s t tx msg/\
(forall next,YaC t ws next ->Y6s t bs pl rows n bo arr tx log builder msg fence first kb next(snd target)).
Proof.
intros D start Sys At U P Work WS Before After(h&Ptr&_&_&Min&WC)Reader(prior&address&lo&inner&hp&old&fresh&warm&OK&Rows&Lay&Clear)Run Time.
set(tables:=inner++(old++fresh)++warm)in*.
set(X:=Yi2P bs tx msg log tables)in*.
pose proof Rows as(_& (_&_&_&_&_&_&_&Ext&_) &_).
pose proof(proj1(Ext hp old fresh warm Lay))as Group.
pose proof Lay as(H&Align&Limit&BT&TF&FM&MF&FH&_).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof Work as(Sponge&_&_&nib&K&Space).
pose proof(YhyY input ctxt s0 fuel sys Ycq s D Sys At)as Eq.
assert(Nib:FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib))by exact(eq_trans Eq K).
assert(Fit:forall b len,X b len ->w2n bs<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[[(-> & ->)|[(-> & ->)|[(-> & ->)|(r&I&Sg)]]]|(-> & ->)];try solve[lia].
2:{ change(YJ)with 16777216;change(YJ)with 16777216 in After;lia. }
pose proof(Yf4Q s bs pl rows n bo arr tx log builder fence first hp tables r b len Group I Sg)as Start.
destruct(proj1 Group r I)as((Base&_&Stride&Ready) &_).
pose proof(Ycw s hp _ _ _ _ Ready Base Stride b len Sg);lia. }
assert(Width:forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len I;specialize(Fit b len I);change(w2n YG)with 2701132496 in Sponge;lia. }
destruct(Yi24 input ctxt s0 fuel sys s t lower hp ws item X ret D Sys At U P Work H WC Reader Clear Width Run Time)as(stop&next&Top&Ready&Away&Keep).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(proj1 Ms)as Code.
assert(LowHp:sourceBase<=w2n hp)by lia.
assert(Range:Ygg s)by(exists hp;split;[exact H|exact(conj LowHp(conj Limit Align))]).
destruct(Ywf QG.entry_call start 0(proj1 M)Base(Yvw start M Base)(Ycq,s)Root eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Al).
unfold Yo in Top;rewrite Top in Ptr;injection Ptr as<-.
assert(Names:forall k,List.In k Yf5L ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(ProofBatch0080.Qb9G.storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yar _ _ Closed(Ycq,s)(proj1 Ms)AtKey _ _ Run). }
pose proof(Names(strlit "bs") (or_introl eq_refl))as Bs.
pose proof(Names(strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
destruct(Yhw Ycq s t(w2n hp)ret Code eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(q&Q&Span).
unfold Yo in Q;rewrite Top in Q;injection Q as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Counters:forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name I;apply Names;destruct I as[<-|[<-|[<-|[]]]];unfold Yf5L;cbn[List.In];tauto. }
assert(Cells:forall a,Y7V bs tx msg log tables a ->memory t a=memory s a).
{
assert(Frame:forall b len a,X b len ->YB b len a ->memory t a=memory s a).
{ intros b len a I Cell;specialize(Fit b len I).
refine(Keep b len a I Cell _ _);unfold YB in Cell;[lia|].
intros ptr Val;rewrite Nib in Val;injection Val as<-;lia. }
intros a[[C|[C|[C|(r&b&len&I&Sg&C)]]]|C].
+apply(Frame bs 80 a);[left;left;auto|exact C].
+apply(Frame tx 72 a);[left;right;left;auto|exact C].
+apply(Frame msg 176 a);[left;right;right;left;auto|exact C].
+apply(Frame b len a);[left;do 3 right;exists r;auto|exact C].
+apply(Frame log YJ a);[right;auto|exact C].
}
destruct(Yi2O s t bs pl rows n bo arr tx log builder msg fence first kb target stop
prior address lo inner hp old fresh warm After Dom Byte Counters Bs Ts Top Al(proj2 Span)ltac:(intros h0 P0;unfold Yo in P0;rewrite H in P0;injection P0 as<-;exact(proj1 Span))OK Rows Lay Cells)as(Post&Records&RowsT).
split;[exact Post|split;[exact Records|]].
intros q Live.
assert(LiveNext:YaC t ws next)by(exists stop;exact(conj Top(conj Al(conj(proj2 Span)(conj Min Ready))))).
pose proof(proj2(live_cache_unique t ws next ws q LiveNext Live))as ->.
split.
- intros b len Seg;exact(Away log YJ b len(or_intror(conj eq_refl eq_refl))Seg).
- exists prior,address,lo,inner;split;[exact OK|split;[exact RowsT|]].
intros r I c k b len Seg Part.
assert(Own:X b len).
{ left;do 3 right;exists r;split;[apply in_or_app;now left|exact Part]. }
destruct(Away b len c k Own Seg);[right|left];assumption.
Qed.
End QcKm.
Module QcKn.
Import QcKY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QGo Qjp QbN4 QOZ Qbgh QbTq QbZK QbTt QbTu QDN QbN0 QbN9 QT Qa2 Quw Qvl Qr8 Qap Qh2 QaD Qet QdE QQ Qa6 Qab Qao Qac QcKm QcJh QN SiteTracker Qaz Qbv Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yh guestAst.
Import ListNotations.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Theorem Yi2R {F}(h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache(Gd:row_guard):mapped h ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yak bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->Y6s h bs pl rows n bo arr tx log builder msg fence first kb cache Gd ->forall x site args ls,lreach opcode h site x ->YN site(strlit "get_storage_original")args ->Y6s(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first kb cache Gd.
Proof.
intros M Links Ev Fr Kb Low Fit Order All Cache Before Gap After(Log&prior&address&lo&items&OK&Rows&Sep)x site args ls Lex Here.
split;[exact Log|exists prior,address,lo,items;split;[exact OK|split;[|exact Sep]]].
set(P:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\
Ybw u bs pl rows n bo arr tx prior log kb address builder msg fence first lo items).
assert(Move:forall u z,Yl z=Yl u ->P u ->P z).
{ intros u z E(Name&R);split.
- rewrite(f_equal(@globals 64 _)E:globals z=globals u);exact Name.
- exact(YcN u z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items Before After E R). }
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Bound:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
assert(Whole:YlF opcode h P YZ1).
{ intros q u f argv bdy ls0 rt Visit Call Allowed En z v Run Pre.
destruct(Move(Yl u)u eq_refl Pre)as(E&Ru).
apply(Move z(Yl z)eq_refl).
unfold YZ1 in Allowed;apply orb_true_iff in Allowed as[Prefix|Warm].
- destruct(YIl h u z ev kb bs q f argv bdy ls0 rt v M Kb Bound ltac:(destruct Order;pose proof(w2n_lt tx);lia)Visit Call Prefix En Run E(All q u Visit))as(G&Eff).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[now rewrite G|].
destruct Eff as[S|[Early|Key]].
+refine(Yyr u z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
Before After(conj G(conj D(conj B _)))Ru).
intros ptr H;apply S;intro Bad;pose proof(Yur ev ptr Fr Bad);change scratchStart with(w2n Yz)in H;lia.
+exact(Y7n u z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items kb
Low ltac:(lia)Before After G D B Early Ru).
+exact(YDw u z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items(proj1 Order)Gap After G D B Key Ru).
- apply bool_decide_spec in Warm;subst f.
destruct(proj1(YhyC h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb Low Fit Order All Cache)u q argv Visit Call)as(_&Cu&c&d&_& (fl&Car) &L).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Visit))as Mu.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mu)En Yv7)as ->.
set(en:=set_locals ls0(dec_clock u))in*.
split;[exact(eq_trans(YbI(strlit "ev")_(Ybx _ 8)_ ProofBatch0096.QbZK.warm_ev en z _(proj1 Mu)Run)E)|].
destruct(proj1(Ygnf en z bs pl rows n bo arr tx log builder msg fence first ev fl c d v ws cache kb
Mu Fr E(All q u Visit) (Yiv u en fl ev c d eq_refl Car)L Order(YcK u en ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Run))as(e&t&top&rv&G&D&B&W&Me&Slot&Tr&H&Q&T&K&V&Body&Exit).
pose proof(YDw u e bs pl rows n bo arr tx prior log kb address builder msg fence first lo items(proj1 Order)Gap After G D B W Ru)as Re.
exact(YcN t z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items Before After Exit(YfyU e t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items d top(YE bs) (n2w 1)rv
Me After Re(or_intror Slot)Tr H(or_intror Q)T K V Body)). }
destruct(YgJy h x P site args(proj1 M)(Move h(Yl h)eq_refl(conj Ev Rows))Whole Lex Here)as(End&_).
exact(proj2(Move(Yl x) (set_locals ls(dec_clock x))eq_refl End)).
Qed.
End QcKn.
Module QcKo.
Import QcKY.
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
Import QcI Qjp QbSv Qr8 QaJ QaD Qa6 Qai Q2M QJ Qb8 QcKm Qfm QcKj QN Qaq Qas QG QIx.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Theorem Yi2S input ctxt s0 fuel sys s t lower ws item kb(target:Yi1P HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
reached QG.entry_call start YA sys ->reached YA sys Ycq s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yba start ws ->w2n ws<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yto bs tx msg item ->YgIO s ws ->Yak bs tx ->Y6s s bs pl rows n bo arr tx log builder msg fence first kb item(snd target) ->evaluate(Ycq,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(YA6 s bs pl rows n bo arr tx log builder msg fence first kb target ->YA6 t bs pl rows n bo arr tx log builder msg fence first kb target) /\
Yfx s t tx msg/\
(forall next,YaC t ws next ->Y6s t bs pl rows n bo arr tx log builder msg fence first kb next(snd target)).
Proof.
intros D start Sys At U P Work WS Before After(Live&_&_&hp&old&fresh&warm&Lay&Sep)Loc Reader Order(Log&prior&address&lo&inner&OK&Rows&Inner)Run Time.
refine(Yi2Q input ctxt s0 fuel sys s t lower ws item kb target bs pl rows n bo arr tx log builder msg fence first ret
D Sys At U P Work WS Before After Live Reader _ Run Time).
exists prior,address,lo,inner,hp,old,fresh,warm;split;[exact OK|]. refine(conj Rows(conj Lay _)).
intros b len c k[[(-> & ->)|[(-> & ->)|[(-> & ->)|(r&I&Sg)]]]|(-> & ->)]Seg.
- destruct(proj1(Loc c k Seg));destruct Order;unfold YV;lia.
- exact(proj1(proj2(Loc c k Seg))).
- exact(proj2(proj2(Loc c k Seg))).
- apply in_app_or in I;destruct I as[In|In].
+exact(YBD item r(Inner r In)b len c k Sg Seg).
+destruct(Sep r In c k b len(or_intror Seg)Sg);[right|left];assumption.
- exact(Log c k Seg).
Qed.
End QcKo.
Module QcKp.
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
Import Qjh QbYb Qhe QbTk Qb6 Qbbl QDN QiA QT Qan Qr8 Qm5 QaD QgB Qai Qao QJ QeI QcKW Qaa SiteTracker QG.
Import Qar QbUB QbgV QbN4 QOZ QbN0 Qa6 Qbb QcKX Qaz Qad QbUe QbTq QbUE QbTt QbTu Qcc Qap QAK QQ QcKY QN Qbv Qac Qab QU QaA QbN7 QbN9 QbTv QY QaI QaR Qas Qb9 Qae QaQ QgH QiI Qcp QcKj Qbgk Qbgv Q9Q Qaiy.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem setter_mark {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb origin addr rv:mapped s ->w2n log+YJ<=w2n tx ->Ygz s bs addr ->YA6 s bs pl rows n bo arr tx log builder msg fence first kb origin ->Ya s(strlit "addr")addr ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->YA6 t bs pl rows n bo arr tx log builder msg fence first kb origin.
Proof.
intros M After Ready((Ix&prior&address&lo&inner&OK&Rows) &Q)Arg Run.
pose proof Rows as(_& (_&_&_&_&_&Tables&_) &_).
split.
- split.
+exact(conj(YddV s t bs pl rows n bo arr tx log builder msg fence first rv Tables(proj1 Ix)M Run)
(YgoV s t bs pl rows n bo arr tx log builder msg fence first addr rv Tables Ready M Arg Run)).
+exists prior,address,lo,inner;split;[exact OK|].
exact(proj2(Ygnv s t bs pl rows n bo arr tx log builder msg fence first prior kb address lo inner addr rv
M After Ready Rows Arg Run)).
- refine(Yi1R s t bs tx msg fence first origin _ Q).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yij s bs tx msg fence first base X Tables RX)as Joined.
apply(YdY t bs tx msg fence first O X(fun ptr len I=>or_intror I)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
exact(proj1(Ygnu s t bs tx msg fence first addr rv O M Ready Arg Run Joined BsR TxR MsgR)).
Qed.
End QcKp.
Module QcKq.
Import QcKY QcKf QcK8.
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
Import QGo Qjp QbZ8 QbSX QbZK QbTr QbTy QbNJ QiA QY QT QU QaJ Qap QjX QdE QQ Qa6 QmA Qs4 Q5I Qab Q2M Qaf Qao QJ Qb8 Qac QcK5 QcK6 QcJr QN Qas SiteTracker Qaz Qbv Qea Qad.
Import QcKd QcJh QhH Qxl Qaa Qaq QbNb QaWv QcKe QcKh QaV Qaj Qai QG Q9Q Qbgf Qfm QcKp QcKo Qbgk QcKX QcKj QDN Qb6 Qhe QeI QaD QIx QbXh.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QbNO QbEl.
Import QcKm QaI.
Definition Yi2T {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb ws(Gd:row_guard):=Ycf x ws bs/\exists next,YbG x ws next kb bs pl rows n bo arr tx log builder msg fence first/\
Yto bs tx msg next/\
Y6s x bs pl rows n bo arr tx log builder msg fence first kb next Gd.
Lemma Yi2U {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb ws(Gd:row_guard):w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yl y=Yl x ->Yi2T x bs pl rows n bo arr tx log builder msg fence first kb ws Gd ->Yi2T y bs pl rows n bo arr tx log builder msg fence first kb ws Gd.
Proof.
intros B L E(Placed&next&C&Loc&Log&prior&address&low&inner&OK&Rows&Sep).
split;[exact(Yoi x y ws bs E Placed)|].
exists next;refine(conj(YcK x y ws next kb bs pl rows n bo arr tx log builder msg fence first E C)(conj Loc(conj Log _))).
exists prior,address,low,inner;split;[exact OK|split;[|exact Sep]].
exact(YcN x y bs pl rows n bo arr tx prior log kb address builder msg fence first low inner B L E Rows).
Qed.
Theorem Yi2V input ctxt s0 k lower sys body c t bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let I:=fun x=>YA6 x bs pl rows n bo arr tx log builder msg fence first kb origin in
reached QG.entry_call start YA sys ->reached YA sys body c ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yba start ws ->w2n ws<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YbG c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ycf c ws bs ->Yto bs tx msg item ->Yak bs tx ->Ygz c bs addr ->Ya c(strlit "addr")addr ->Y6s c bs pl rows n bo arr tx log builder msg fence first kb item(snd origin) ->
(body=Yi guestFn_get_storage_original \/body=YBs) ->evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(YA,sys))) ->
(I c ->I t) /\Yfx c t tx msg/\
(88<=w2n kb ->w2n kb+32<=w2n bs ->
(forall watch,Yhzz c msg watch ->Yhzz t msg watch) /\
Yi2T t bs pl rows n bo arr tx log builder msg fence first kb ws(snd origin)).
Proof.
intros D start I Sys At U P Work WS B L Cache Placed Loc Order Key Addr Clear Choice Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
assert(Frame:forall x y,Yl y=Yl x ->I x ->I y).
{ intros x y E((Ix&prior&address&lo&inner&OK&Rows) &Q).
split.
- split;[exact(YdO x y bs tx E Ix)|].
exists prior,address,lo,inner;split;[exact OK|].
exact(YcN x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo inner B L E Rows).
- exact(Yi1R x y bs tx msg fence first origin(Ya4 x y bs tx msg fence first E)Q). }
assert(PathCases:Yl t=Yl c \/exists en fin before last rv,reached YA sys(Yi guestFn_record_pre_state_read)en/\Yl en=Yl c/\Ya en(strlit "addr")addr/\
evaluate(Yi guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\
Yl before=Yl fin/\Ya before(strlit "addr")addr/\
reached YA sys Ycq before/\evaluate(Ycq,before)=(Some(panSem.Return v),last) /\Yl t=Yl last).
{ destruct Choice as[->| ->].
- exact(YZ2 _ sys c t addr v At(YP _ _(proj1 Ms)_ _ At)Addr Run).
- exact(Yfzl _ sys c t addr v At(YP _ _(proj1 Ms)_ _ At)Addr Run). }
destruct PathCases
as[E|(mark&marked&before&done_&val&AtMark&Entry&A&Write&Next&_&Path&Read&Exit)].
- split;[exact(Frame c t E)|split;[exact(Ygw c t tx msg E)|]].
intros _ _;split;[exact(Yi1z c t msg E)|]. apply(Yi2U c t bs pl rows n bo arr tx log builder msg fence first kb ws(snd origin)B L E).
split;[exact Placed|exists item;exact(conj Cache(conj Loc Clear))].
- pose proof(path_mapped _ _ _ _ Ms AtMark)as Mm.
pose proof(YhU c mark bs addr Entry Key)as Rk.
pose proof(Y2b mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr val(YcK c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)Rk Mm A Write)as Ck.
pose proof(YcK marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
destruct(Yi1w c mark marked before ws item kb bs pl rows n bo arr tx log builder msg fence first addr val
Cache Placed Mm Entry A Write Next Cb)as(lo&hi&Minimum&Bound&Forest).
assert(Time:lower<=clock done_).
{ pose proof(YaO _ _ _ _ Path)as Time;rewrite Read in Time;exact(N.le_trans _ _ _ Cut Time). }
assert(Clock:lower<=clock before)by exact(N.le_trans _ _ _ Time(evaluate_clock _ _ _ _ Read)).
pose proof(Yi1y input ctxt s0 k sys before lower ws lo hi D Sys Path U P Work Clock Minimum Bound Forest)as Ready.
assert(ClearB:Y6s before bs pl rows n bo arr tx log builder msg fence first kb item(snd origin)).
{
destruct Clear as(Log&prior&address&low&inner&OK&Rows&Sep).
split;[exact Log|exists prior,address,low,inner;split;[exact OK|split;[|exact Sep]]].
apply(YcN marked before bs pl rows n bo arr tx prior log kb address builder msg fence first low inner B L Next).
exact(proj2(Ygnv mark marked bs pl rows n bo arr tx log builder msg fence first prior kb address low inner addr val
Mm L Rk(YcN c mark bs pl rows n bo arr tx prior log kb address builder msg fence first low inner B L Entry Rows)A Write)).
}
destruct(Yi2S input ctxt s0 k sys before done_ lower ws item kb origin bs pl rows n bo arr tx log builder msg fence first v
D Sys Path U P Work WS B L Cb Loc Ready Order ClearB Read Time)as(Advance&Records&Sep).
split.
+intro Init;apply(Frame done_ t Exit);apply Advance;apply(Frame marked before Next).
exact(setter_mark mark marked bs pl rows n bo arr tx log builder msg fence first kb origin addr val Mm L Rk(Frame c mark Entry Init)A Write).
+split.
1:{ refine(YgG c mark t tx msg(Ygw c mark tx msg Entry)_).
refine(YgG mark marked t tx msg(YgRp mark marked bs pl rows n bo arr tx log builder msg fence first val _ _ Mm Write)_).
- destruct(YcK c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)as(_&_&_&h0&o0&f0&w0&Lay0&_);exists h0,o0,f0,w0;exact Lay0.
- destruct Ck as(_&_&_&h0&o0&f0&w0&Lay0&_);exists h0,o0,f0,w0;exact Lay0.
- exact(YgG marked before t tx msg(Ygw marked before tx msg Next)
(YgG before done_ t tx msg Records(Ygw done_ t tx msg Exit))). }
intros K88 KB.
destruct Cb as(Live&Gap&KB0&hp&o&f&w&Lay&Apart).
pose proof Lay as(_&_&_&BT&TF&FM&MF&_).
destruct(Yi26 input ctxt s0 k sys before done_ lower ws item kb bs pl rows n bo arr tx log builder msg fence first
hp o f w v D Sys Path U P Work ltac:(lia)Order Live Gap KB0 Lay Apart Ready Loc WS K88 KB Read Time)as(Through&next&Gaps&Place&Prefix).
split.
{ intros watch W.
refine(Yi1z done_ t msg Exit watch(Through watch(Yi1z marked before msg Next watch _))).
exact(Yi21 mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr val
Mm Rk A Write(YcK c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)Ck watch(Yi1z c mark msg Entry watch W)). }
apply(Yi2U done_ t bs pl rows n bo arr tx log builder msg fence first kb ws(snd origin)B L Exit).
split;[apply Place|exists next;exact(conj Prefix(conj Gaps(Sep next(proj1 Prefix))))].
apply(Yhe c before ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
assert(R:Yao mark bs pl rows n bo arr tx log builder msg fence first).
{ destruct(YcK c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)as(_&_&_&h0&o0&f0&w0&Lay0&_);exists h0,o0,f0,w0;exact Lay0. }
pose proof(Yi1v mark marked bs pl rows n bo arr tx log builder msg fence first addr val Mm R A Write)as Keep.
pose proof Work as(Sponge&_);change(2701132496<=w2n ws)in Sponge.
intros a La Ua;rewrite(f_equal(@memory 64 _)Next:memory before=memory marked),Keep by lia.
now rewrite(f_equal(@memory 64 _)Entry:memory mark=memory c).
Qed.
Theorem Yi2W input ctxt s0 k lower sys body c t bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let I:=fun x=>YA6 x bs pl rows n bo arr tx log builder msg fence first kb origin in
reached QG.entry_call start YA sys ->reached YA sys body c ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yba start ws ->w2n ws<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YbG c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ycf c ws bs ->Yto bs tx msg item ->Yak bs tx ->Ygz c bs addr ->Ya c(strlit "addr")addr ->I c ->Y6s c bs pl rows n bo arr tx log builder msg fence first kb item(snd origin) ->
(body=Yi guestFn_get_storage_original \/body=YBs) ->evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(YA,sys))) ->I t.
Proof.
intros D start I Sys At U P Work WS B L Cache Placed Loc Order Key Addr Init Clear Choice Run Cut.
exact(proj1(Yi2V input ctxt s0 k lower sys body c t bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v
D Sys At U P Work WS B L Cache Placed Loc Order Key Addr Clear Choice Run Cut)Init).
Qed.
Theorem Yi2X input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let I:=fun x=>YA6 x bs pl rows n bo arr tx log builder msg fence first kb origin in
reached QG.entry_call start YA sys ->reached YA sys(Yi guestFn_get_storage_original)c ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yba start ws ->w2n ws<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YbG c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ycf c ws bs ->Yto bs tx msg item ->Yak bs tx ->Ygz c bs addr ->Ya c(strlit "addr")addr ->I c ->Y6s c bs pl rows n bo arr tx log builder msg fence first kb item(snd origin) ->evaluate(Yi guestFn_get_storage_original,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(YA,sys))) ->I t.
Proof.
intros D start I Sys At U P Work WS B L Cache Placed Loc Order Key Addr Init Clear.
exact(Yi2W input ctxt s0 k lower sys(Yi guestFn_get_storage_original)c t
bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v
D Sys At U P Work WS B L Cache Placed Loc Order Key Addr Init Clear(or_introl eq_refl)).
Qed.
End QcKq.
Module QcKr.
Import Base Classical.
Import words.
Import alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qeb QbMa QbMb Qb8d QbMc QY QU QQ Qa6 Qac Qb9 QaR QN Qaq Qas Qaz QK9 QaQ Qae Qea Qbq QlH QaW Qcp Q2A QbNJ Qjp QGo QaI QaA QgJ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma Yi2Y {F}(s t:state 64 F)bs tx msg fence first(O:word 64->N->Prop):O bs 80 ->O tx 72 ->O fence(w2n first-w2n fence) ->mapped s ->Y7 s bs tx msg fence first O ->O(YE bs)64 ->Yf1 s tx(Build_record_table 24 52 56 32) ->Yak bs tx ->Ya s(strlit "k")(YE bs) ->evaluate(YdZ 24 "k",s)=(None,t) ->Y7 t bs tx msg fence first O/\
(forall b len a,O b len ->YB b len a ->memory t a=memory s a) /\
(forall ws cache kb pl rows n bo arr log builder,YbG s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YbG t ws cache kb bs pl rows n bo arr tx log builder msg fence first).
Proof.
intros BsR TxR MsgR M Tables Buffer(h&q&P&Q&R)Order K Run.
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp&os&fs&warm&H&A&Lim&_&_&_&_&_&_&Tsg&_&Tx&_&Group&_&Bounds).
destruct(Ybn s tx _ _ spec Tx Member)as(pre&item&post&Parts&Slot&Width&_).
set(tab:=Yx item).
set(key:=YE bs).
destruct(Ylk s t 24 "k" tx tab key(proj1 M)Tsg Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx 24=Word tab)by(change(Yj(Yl en)tx 24=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(Mark:YfxP en bs tx tab)by(right;exists spec;split;[exact Member|split;[cbn;tauto|exact SlotE]]).
assert(Query:mark_key en tab key).
{
assert(In:List.In item((os++fs)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Parts;apply in_elt).
pose proof(proj2 Slot)as Read;change(Yj s tx 24=Word(Yx item))in Read.
change(Yj s tx 24=Word(Yx q))in Q;rewrite Q in Read;injection Read as Eq.
pose proof(Ya8 s h hp q item(proj1 R)(proj1(proj1 Group item In))Eq)as Id.
subst q;unfold Yo in H,P;rewrite H in P;injection P as<-.
exists hp,item;split;[change(Yo(Yl en)hp);rewrite Entry;exact H|].
split;[reflexivity|split;[exact(Yib s en hp item Entry R)|]].
right;unfold key.
refine(YeeK hp item(YE bs)8 _ _ _ _).
- apply aligned_align.
- rewrite Width;change(record_key_size spec)with 52;lia.
- exact(proj2(proj2(Bounds _ _ Buffer))).
- intros base len ptr width(-> & ->)Seg;exact(proj2(proj1 Group item In)_ _ _ _ Buffer Seg). }
destruct(YfxR en fin bs tx msg fence first tab key(n2w 1)ret O BsR TxR MsgR Me(YuU s en bs tx msg fence first O Entry Tables)Mark(YfxL _ _ _ _ Query)T Key V Body)as(Final&Protected&_).
pose proof(YuU fin t bs tx msg fence first O Exit Final)as Own.
split;[exact Own|].
split.
2:{ intros ws0 cache kb pl rows n bo arr log builder Prefix.
apply(YcK fin t ws0 cache kb bs pl rows n bo arr tx log builder msg fence first Exit).
exact(Yfyn en fin ws0 cache kb bs pl rows n bo arr tx log builder msg fence first tab key(n2w 1)ret(YcK s en ws0 cache kb bs pl rows n bo arr tx log builder msg fence first Entry Prefix)Mark(YfxL _ _ _ _ Query)Me T Key V Body). }
intros b len a U C;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Protected b len a U C).
Qed.
End QcKr.
Module QcKs.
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
Import Qeb QaA Qb8m Qb91 Qb8q QbNI QU QsD Qsq Qr8 QaD QQ Qa6 QcKr Qb8E QN Qaq Qas Qaz QaQ Qb9k Qea QlH QaW QgJ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem Yi2Z {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kbuf address lo L:let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped s ->w2n log+YJ<=w2n tx ->Yak bs tx ->Yf1 s tx(Build_record_table 24 52 56 32) ->R s ->Ya s(strlit "k")(YE bs) ->evaluate(YdZ 24 "k",s)=(None,t) ->R t.
Proof.
intros R M After Order Links Rows K Run.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
pose proof(Yf46 s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=YGq(YS bs pl rows n bo arr tx log builder fence first)L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp&os&fs&ws&H&A&Lim&_&_&_&_&_&_&Tsg&_&Tx&_).
set(key:=YE bs).
destruct(Yi2Y s t bs tx msg fence first O BsR TxR MsgR M Tables(or_introl(or_introl(active_key_region bs pl rows n bo arr tx log builder)))Links Order K Run)as(Own&Keep&_).
destruct(Yf8P(YdZ 24 "k")s t hp None ltac:(vm_compute;reflexivity)M H A Lim Run Logic.I)as(stop&Ptr&_&Grow&_).
pose proof(Yf5C s t bs tx msg fence first O hp spec "k" key Tables Member M K Run(or_intror(or_introl eq_refl))H)as Mutable.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Inner:forall q b len a,List.In q L ->YZ q b len ->YB b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(Yf47 s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B Inner Own)as Et.
destruct RM as(h&old&fresh&warm&Lay).
pose proof(Yc3 s hp h H(proj1 Lay))as E;subst h.
destruct Own as(top&old' &fresh' &warm' &Pt&Al&Hi&BT&TF&FM&MF&Fh&Bs&Ts&Bl&Tl&Wl&Gr&ND&Bounds).
pose proof(Yc3 t stop top Ptr Pt)as E;subst top.
pose proof Lay as(_&_&_&_&_&_&_&_&Bs0&Ts0&_).
refine(Yf4P s t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
+refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
*exact(Yf2S t stop _ O _(fun b len Own=>or_introl Own)Gr).
*intros b len Own;exact(Bounds b len(or_introl Own)).
+intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;apply(Yfyl s t _(proj1 M)Run);cbn;auto.
+intros a Cell;exact(Keep tx 72 a TxR Cell).
+intros a Cell;apply(Keep log YJ a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
+intros q I b len a;exact(Inner q b len a I).
Qed.
End QcKs.
Module QcKt.
Import QcKY.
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
Import Qeb QaA Qhe Qb6 QbTw QU QaD QQ Qa6 QcKj QcKr QcKs QiI QN Qaz QaQ Qea QlH QgJ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem Yi2a {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb origin:mapped s ->w2n log+YJ<=w2n tx ->Yak bs tx ->Yf1 s tx(Build_record_table 24 52 56 32) ->YA6 s bs pl rows n bo arr tx log builder msg fence first kb origin ->Ya s(strlit "k")(YE bs) ->evaluate(YdZ 24 "k",s)=(None,t) ->YA6 t bs pl rows n bo arr tx log builder msg fence first kb origin.
Proof.
intros M After Order Links((Ix&prior&address&lo&inner&OK&Rows) &Q)Arg Run.
pose proof Rows as(_& (_&_&_&_&_&Tables&_) &_).
split.
- split.
+exact(YgK7 s t bs pl rows n bo arr tx log builder msg fence first(YE bs)Tables Ix M Arg Run).
+exists prior,address,lo,inner;split;[exact OK|].
exact(Yi2Z s t bs pl rows n bo arr tx log builder msg fence first prior kb address lo inner
M After Order Links Rows Arg Run).
- refine(Yi1R s t bs tx msg fence first origin _ Q).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yij s bs tx msg fence first base X Tables RX)as Joined.
apply(YdY t bs tx msg fence first O X(fun ptr len I=>or_intror I)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
exact(proj1(Yi2Y s t bs tx msg fence first O BsR TxR MsgR M Joined(or_introl(or_introl(active_key_region bs pl rows n bo arr tx log builder)))Links Order Arg Run)).
Qed.
End QcKt.
Module QcKu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaA QbNC QGo Qjp QhH QbZ9 QbZA Qxl Q9Q QbN0 QbEl Qty QbEj QY QT QBQ QU Qbc QdI FirstDirectRows Qvl QZ Qh2 QaD QQ Qa6 Qbb Qac QcKo QcKj QcKY QcKr QcKs QcKt QN Qaq SiteTracker Qaz Qbv QFs QaQ Qea QaW Qay.
Import QcKm QgJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Theorem Yi2b {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr v ws cache kb target:let I:=fun x=>YA6 x bs pl rows n bo arr tx log builder msg fence first kb target in
let Clear:=fun x=>Y6s x bs pl rows n bo arr tx log builder msg fence first kb cache(snd target)in
88<=w2n kb ->w2n kb+128<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->I c ->Clear c ->88<=w2n ws ->Ycf c ws bs ->mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->Yf9 c tx ->YbG c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Ygz c bs addr ->evaluate(Yfz,c)=(Some(panSem.Return v),t) ->exists mid last,lreach Yfz c YBs mid/\
evaluate(YBs,mid)=(Some(panSem.Return v),last) /\Yl t=Yl last/\
Ya mid(strlit "addr")addr/\Ygz mid bs addr/\
YbG mid ws cache kb bs pl rows n bo arr tx log builder msg fence first/\
Ycf mid ws bs/\I mid/\Clear mid.
Proof.
intros I Clear Low Room Gap After Init SepRows WS Place M Addr Sk Order Links Cache Key Run.
pose proof(proj1 Init)as(_&old&base&lo&inner&_& (_& (_&_&_&_&_&Rc0&_) &_)).
pose proof(proj1 M)as C.
cbn[Yfz Yi guestFn_get_storage body]in Run.
destruct(YwB Yfz c c t _ _ _ _ _ v(lr0 _ _)Run)as(b&ls&rt&val&z1&last&En&Run1&L&Tail& ->).
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YDa)as ->.
set(c1:=set_locals ls(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YED c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(Yjw c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in*.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid&Mark&End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- destruct(YbE _ _ x1 mid None Mark Logic.I)as(vs&p2&ls2&rt2&v2&u2&_&_&_&_& ->).
change(Ya x1(strlit "addr")addr);apply Yat;[discriminate|exact Addr].
- pose proof(YhM c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHe c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(YhM z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)as Rx.
pose proof(YgnZ c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1(YhU c c1 bs addr eq_refl Key))as Kz.
assert(Mx:mapped x1)by exact(YQ _ _ _ _ Run1 M).
split;[exact(Ygnb x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YE bs)Rx(YhU z1 x1 bs addr eq_refl Kz)Mx(YaS _ _ _)Mark)|].
pose proof(YgVF c x1 bs pl rows n bo arr tx log builder msg fence first(proj1 Order)(proj2 Order)G1 D1 B1 U1 Rc0)as Keep.
pose proof(proj2 Keep Links)as Lx.
pose proof(Y2T c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcK c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
destruct(Yi2Y x1 mid bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)ltac:(left;left;left;auto)ltac:(left;right;auto)ltac:(right;auto)Mx Rx(or_introl(active_key_region bs pl rows n bo arr tx log builder)) (proj1 Lx)Order(YaS _ _ _)Mark)as(_&Hold&Preserve).
split;[exact(Preserve ws cache kb pl rows n bo arr log builder(YcK z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz))|].
assert(Buf:YdH c x1(w2n(YE bs))52)by exact U1.
split.
+refine(Yhe c mid ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Place _).
intros a LowA HighA.
transitivity(memory x1 a).
*apply(Hold(n2w 88)(w2n bs+80-88));[left;left;do 5 right;auto|].
unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
*apply Buf;left;destruct Order;lia.
+split.
*refine(Yi2a x1 mid bs pl rows n bo arr tx log builder msg fence first kb target
Mx After Order(proj1 Lx)_(YaS _ _ _)Mark).
exact(Yi1S bs pl rows n bo arr tx log builder msg fence first kb target c x1
Low Room Order Gap After G1 D1 B1(or_intror(or_intror Buf)) (proj1 Init)(proj2 Init)).
*destruct SepRows as(Log&prior&address&floor&items&OK&Rows&Sep).
split;[exact Log|exists prior,address,floor,items;split;[exact OK|split;[|exact Sep]]].
exact(Yi2Z x1 mid bs pl rows n bo arr tx log builder msg fence first prior kb address floor items
Mx After Order(proj1 Lx)
(YDw c x1 bs pl rows n bo arr tx prior log kb address builder msg fence first floor items(proj1 Order)Gap After G1 D1 B1 Buf Rows) (YaS _ _ _)Mark).
Qed.
End QcKu.
Module QcKv.
Import QcKY.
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
Import Qjp Qhe QhH Q9Q Qb6 QDN QbEl Qty QU QaJ Qaj QaD QQ Qa6 Qab Qai QJ Qb8 QeI Qac Qfm QcKo QcKq QcKj QcKu Qaa QN SiteTracker QG Qaz Qbv Qea.
Import QcKm.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem Yi2c input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let I:=fun x=>YA6 x bs pl rows n bo arr tx log builder msg fence first kb origin in
reached QG.entry_call start YA sys ->reached YA sys Yfz c ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yba start ws ->w2n ws<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YbG c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ycf c ws bs ->Yto bs tx msg item ->Yak bs tx ->Ygz c bs addr ->Ya c(strlit "addr")addr ->I c ->Y6s c bs pl rows n bo arr tx log builder msg fence first kb item(snd origin) ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n(YE bs)+64<=w2n log ->88<=w2n ws ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yf9 c tx ->evaluate(Yfz,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(YA,sys))) ->I t.
Proof.
intros D start I Sys At U P Work WS B L Cache Placed Loc Order Key Addr Init Clear Low Room Gap Min Sk Links Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
assert(Frame:forall x y,Yl y=Yl x ->I x ->I y).
{ intros x y E((Ix&prior&address&lo&inner&OK&Rows) &Q).
split.
- split;[exact(YdO x y bs tx E Ix)|].
exists prior,address,lo,inner;split;[exact OK|].
exact(YcN x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo inner B L E Rows).
- exact(Yi1R x y bs tx msg fence first origin(Ya4 x y bs tx msg fence first E)Q). }
destruct(Yi2b c t bs pl rows n bo arr tx log builder msg fence first addr v ws item kb origin
Low Room Gap L Init Clear Min Placed(path_mapped _ _ _ _ Ms At)Addr Sk Order Links Cache Key Run)as(mid&last&Visit&End&Close&A&Readable&Cm&Pm&Im&Sep).
apply(Frame last t Close).
exact(Yi2W input ctxt s0 k lower sys YBs mid last bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v
D Sys(Qaa.Yn _ _ _ _ _ _ At(Yac _ _ _ _ Visit))U P Work WS B L Cm Pm Loc Order Readable A Im Sep(or_intror eq_refl)End Cut).
Qed.
End QcKv.
Module QcKw.
Import QcKY QcKf QcK8.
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
Import Qh8 QGo Qjp QhH Qxl Q9Q Qee QbNb QY QT Qko QLY QaJ QaF QCC QgB QjX QdV QmA Qku Qaf Qao QJ Qb8 Qac QcKi QcK5 Qaa QN SiteTracker QG Qea.
Import Qfm QcKW Qhe QbZ8 Qan QaD QQ Qap Qad Qab Qm5 Qai QcKX QbZN Qte Qbv Qaz QbUa QDN QcKj QcKk QeI Qr8 QaV Qwo QcJh QIx Qty.
Open Scope N_scope.
Import QU QcKv QbEl Qty Qh2 QcKq QcKo QcKm QcKY QiA Qjh QbYb QbMe Qb9 Qas QbTr QbTy QdE Qa6 QbZ8 QbTq.
Local Opaque evaluate guestAst Yh.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Lemma Yi2d {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb dispatchOrigin target(Gd:row_guard):YA6 s bs pl rows n bo arr tx log builder msg fence first kb(dispatchOrigin,target,Gd) ->Ygz s bs target.
Proof.
intros((Reads&prior&address&lo&inner&_& (_& (_&_&_&_&_&Tables&_) &_)) &_&Key).
destruct Key as[Sep|Created].
+assert(Q:Yd6 s bs tx target).
{ destruct Sep as[Before|High];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first target Tables Reads Before)|now left]. }
pose proof Tables as(hp&_&_&_&H&Al&_).
destruct(YfxX s bs target hp H Al(proj2(Yf5 s bs tx target Reads Q)))as(tab&Slot&h&r&Ph&Addr&Row&K).
destruct(proj2 Reads)as(h0&r0&P0&Slot0&Row0&Size).
assert(r=r0)by(apply(Ya8 s h h0 r r0(proj1 Row)(proj1 Row0));pose proof(proj2 Slot);pose proof(proj2 Slot0);congruence).
subst tab r0;exists h,r;auto 7.
+destruct(proj2(Ylf s bs tx msg fence first target Created Reads))as(h&r&H&Slot&Row&Size&Q).
exists h,r;exact(conj H(conj Slot(conj Row(conj Size(or_intror Q))))).
Qed.
Theorem Yi2e input ctxt s0 k lower sys h x bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target site args body ls rt(Gd:row_guard):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys opcode h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YA,sys))) ->Yba start ws ->w2n ws<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yto bs tx msg cache ->mapped h ->Yf9 h tx ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yak bs tx ->
(forall q u,lreach(Yi guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yrg ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygz h bs target ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Ycf h ws bs ->w2n kb+128<=w2n ws ->
(forall u p ol ort v z,lreach opcode h YoR u ->QJ.entry_call u(strlit "get_storage_original")read_args p ol ort ->evaluate(p,set_locals ol(dec_clock u))=(Some(panSem.Return v),z) ->Y6s(set_locals ol(dec_clock u))bs pl rows n bo arr tx log builder msg fence first kb cache Gd) ->lreach opcode h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args body ls rt ->body=Yfz/\
Ya(set_locals ls(dec_clock x))(strlit "addr")target/\
Yf9(set_locals ls(dec_clock x))tx/\
(forall watch,(forall u ol,lreach opcode h YoR u ->Yhzz(set_locals ol(dec_clock u))msg watch) ->Yhzz(set_locals ls(dec_clock x))msg watch) /\
Yi2T(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first kb ws Gd.
Proof.
intros D start Sys At U P Cut Work WS B L Loc M HeadLinks Links Ev Fr Kb K88 KB Order All Safe Ptr Cell Key Cache Placed PW Clear Lex Call En.
destruct(YMd h x site args Lex Call)as(-> &u&op&ol&ort&value&z&Visit&Called&Enter&Read&Resume).
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
pose proof(YVS h u ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell Visit)as Tu.
assert(Tx:Ya x(strlit "target")target)by(rewrite Resume;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(YgJz x target args body ls rt(Yc2 _ _ _ _(proj1 M)Lex)Tx Call En)as(-> &Ax).
split;[reflexivity|split;[exact Ax|]].
assert(E:Yl(set_locals ls(dec_clock x))=Yl z)by(rewrite Resume;reflexivity).
destruct(YhyD h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M Links Ev Fr Kb K88 KB Order All Cache u YoR read_args Visit Called)as(_&_&_&_&Earlier).
destruct(Yi28 h u bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target YoR read_args op ol ort
M Links Ev Fr Kb K88 KB Order All Safe Ptr Cell Key Cache Placed PW Visit Called Enter)as(-> &Pc&C&K&Addr).
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Visit)Called Enter)as Hit.
destruct(proj2(Yi2V input ctxt s0 k lower sys(Yi guestFn_get_storage_original)
(set_locals ol(dec_clock u))z bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)target ws cache value
D Sys(Qaa.Yn _ _ _ _ _ _ At Hit)U P Work WS B L C Pc Loc Order K Addr(Clear u _ ol ort value z Visit Enter Read) (or_introl eq_refl)Read Cut))as(OriginalRecords&Cached).
split.
- exact(proj2(Ygw z(set_locals ls(dec_clock x))tx msg E)
(proj2 OriginalRecords(proj2(Ygw u(set_locals ol(dec_clock u))tx msg eq_refl)(proj2 Earlier HeadLinks)))).
- destruct(Cached K88 ltac:(lia))as(Move&After).
split;[|exact(Yi2U z(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first kb ws Gd B L E After)].
intros watch Before;exact(Yi1z z _ msg E watch(Move watch(Before u ol Visit))).
Qed.
End QcKw.
Module QcKx.
Import QcKY.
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
Import Qh8 QGo Qjp QhH Qxl Q9Q Qee QbNb QY QT Qko QLY QaJ QaF QCC QgB QjX QdV QmA Qku Qaf Qao QJ Qb8 Qac QcKi QcK5 Qaa QN SiteTracker QG Qea.
Import Qfm QcKW Qhe QbZ8 Qan QaD QQ Qap Qad Qab Qm5 Qai QcKX QbZN Qte Qbv Qaz QbUa QDN QcKj QcKk QeI Qr8 QaV Qwo.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Definition Yi2f {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):=exists prior old address lo items,Gd address items/\Ybw s bs pl rows n bo arr tx prior log old address builder msg fence first lo items.
Definition Yi2g {F}(s:state 64 F)lower ev bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):=forall h,reached YA s opcode h ->Yl h=Yl s ->forall kb cm target,FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->let I:=fun x:state 64 F=>YA6 x bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)in
forall site f args x body ls rt v z,
(f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage") ->lreach opcode h site x ->YN site f args ->I x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z.
Theorem Yi2h input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->YF s ev ->Yl3 bs pl rows n bo arr tx log builder msg fence first s ->Yom s ->YcB bs tx msg fence first s ev ->mapped s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->lower<=clock(snd(evaluate(YA,s))) ->Yi2I s bs pl rows n bo arr tx log builder msg fence first ->Yi2f s bs pl rows n bo arr tx log builder msg fence first Gd ->Yi2g s lower ev bs pl rows n bo arr tx log builder msg fence first Gd ->Yi2K start lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd.
Proof.
intros D start Site Ev Warm Core Target M Journal Time Head(prior&old&address&lo&items&OK&Rows)Calls.
split;[exact Head|].
intros h At E site args x body ls rt v z Lex Here _ _ _ _ kb cm target Kb Ptr Cell.
destruct(Yi2J input ctxt s0 k s h ev bs pl rows n bo arr tx log builder msg fence first
D Site At E Ev Warm Core Target Head)as(_&key&ptr&addr&Fr&Name&Key&Fit&_&P&C&Query).
rewrite Kb in Key;injection Key as<-;rewrite Ptr in P;injection P as<-;rewrite Cell in C;injection C as<-.
pose proof Rows as(_& (_&_&_&_&_& (hp&o&f&w&_&_&Max&BT&TF&FM&MF&FH&Bs&Ts&_) &_) &_).
destruct Core as(bs0&tx0&B&T&_&Reads).
rewrite Bs in B;injection B as<-;rewrite Ts in T;injection T as<-.
destruct(Yi2E input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as(lg&J&_&Gap&Before&After).
rewrite Journal in J;injection J as<-.
pose proof(Yfw input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(Yjv input ctxt s0 k s D Site)as(block&buf&Low&_&BL&Buf&Room).
rewrite Bs in BL;injection BL as<-.
change(FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord buf))in Buf.
rewrite(f_equal(@globals _ _)E:globals h=globals s)in Kb;rewrite Kb in Buf;injection Buf as<-.
assert(Init:YA6 h bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)).
{ refine(conj(conj(YdO s h bs tx E Reads)_) (conj(fun X R=>R)Query)).
exists prior,address,lo,items;split;[exact OK|].
exact(YcN s h bs pl rows n bo arr tx prior log kb address builder msg fence first lo items Before After E(YDf s bs pl rows n bo arr tx prior log old kb address builder msg fence first lo items ltac:(lia)Rows)). }
assert(All:forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u L.
pose proof(Qaa.Yn _ _ _ _ _ _ At(Yac _ _ _ _ L))as Hit.
destruct(Ylm input ctxt s0 k s q u D Site Hit)as(b&Hb&Sk).
rewrite(YBN s u _(proj1 M)Hit),Bs in Hb;injection Hb as<-;exact Sk. }
assert(Key:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal(@globals _ _)E:globals h=globals s)).
pose proof(YaO _ _ _ _ At)as Cut.
destruct(evaluate(opcode,h))as[r t]eqn:Run.
change(2701131776<=w2n kb)in Low.
destruct(Yi2H h t ev bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)lower r site x args(path_mapped _ _ _ _ M At)Name Fr Key ltac:(lia)Room Fit Order Gap After All(Calls h At E kb cm target Key Ptr Cell)Init Run(N.le_trans _ _ _ Time Cut)Lex Here)as(Ready&Pass&Mode).
split;[|exact(conj Ready Pass)].
intro New;destruct Mode as[Bad|Good];[|exact Good].
exfalso;exact(YgVq h bs tx msg fence first target New Bad).
Qed.
End QcKx.
Module QcKy.
Import QcKY.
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
Import QaA Qhe Qb6 QbTv QbN9 QbN7 QY QT QU QaD QQ QcKj QiI QN Qas Qae Qcp.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Theorem Yi2i {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb origin r hp key value ret:mapped s ->w2n log+YJ<=w2n tx ->YA6 s bs pl rows n bo arr tx log builder msg fence first kb origin ->Yj s msg 160=Word(Yx r) ->YaP s hp r ->Yo s hp ->YfyP r hp key ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YA6 t bs pl rows n bo arr tx log builder msg fence first kb origin.
Proof.
intros M After((Ix&prior&address&lo&items&OK&Rows) &Mode)Slot Tr H Q T K V Run.
pose proof Rows as(_& (_&_&_&_&_&Tables&_) &_).
split.
- split.
+exact(YgK5 s t bs pl rows n bo arr tx log builder msg fence first _ _ _ ret
Tables Ix(or_intror Slot)M T K V Run).
+exists prior,address,lo,items;split;[exact OK|].
exact(YfyU s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items r hp key value ret
M After Rows(or_intror Slot)Tr H Q T K V Run).
- refine(Yi1R s t bs tx msg fence first origin _ Mode).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yij s bs tx msg fence first base X Tables RX)as Joined.
apply(YdY t bs tx msg fence first Ow X(fun ptr len I=>or_intror I)).
assert(BsR:Ow bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:Ow tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:Ow fence(w2n first-w2n fence))by(left;right;split;reflexivity).
exact(proj1(YfyQ s t bs tx msg fence first r hp key value ret Ow BsR TxR MsgR M Joined(or_intror Slot)Tr H Q T K V Run)).
Qed.
End QcKy.
Module QcKz.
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
Import Qjh QbYb Qhe QbTk Qb6 Qbbl QDN QiA QT Qan Qr8 Qm5 QaD QgB Qai Qao QJ QeI QcKW Qaa SiteTracker QG.
Import Qar QbUB QbgV QbN4 QOZ QbN0 Qa6 Qbb QcKX Qaz Qad QbUe QbTq QbUE QbTt QbTu Qcc Qap QAK QQ QcKY QN Qbv Qac Qab QU QaA QbN7 QbN9 QbTv QY QaI QaR Qas Qb9 Qae QaQ QgH QiI Qcp QcKj Qjp Qbgh QhF Qb5 QcKy QGo Quw QdE QcJh Qvl Qh2 QbS.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem Yi2j {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb target:mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->YeV c fl ev a b ->Ybg c ev msg ->Yak bs tx ->YbG c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->YA6 c bs pl rows n bo arr tx log builder msg fence first kb target ->evaluate(Yi guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->YA6 t bs pl rows n bo arr tx log builder msg fence first kb target.
Proof.
intros M Fr Ev Sk Car Links Order Prefix Low Fit Gap After(Rows&Mode)Run.
destruct(proj1(Ygnf c t bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb
M Fr Ev Sk Car Links Order Prefix Run))as(e&u&hp&rv&G&D&B&W&Me&Slot&Tr&H&Q&T&K&V&Body&E).
pose proof(Yi1S bs pl rows n bo arr tx log builder msg fence first kb target c e
Low Fit Order Gap After G D B(or_intror(or_intror W))Rows Mode)as Pre.
destruct(Yi2i e u bs pl rows n bo arr tx log builder msg fence first kb target b hp(YE bs) (n2w 1)rv Me After Pre Slot Tr H(or_intror Q)T K V Body)as(Ru&Qu).
refine(Yi1S bs pl rows n bo arr tx log builder msg fence first kb target u t
Low Fit Order Gap After(f_equal(@globals _ _)E) (f_equal(@memaddrs _ _)E) (f_equal(@be _ _)E)_ Ru Qu).
left;intros ptr _;rewrite(f_equal(@memory _ _)E:memory t=memory u);reflexivity.
Qed.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Theorem Yi2k {F}(h x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
target site args body ls rt v:mapped h ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yak bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->lreach opcode h site x ->YN site(strlit "warm_storage_key")args ->YA6 x bs pl rows n bo arr tx log builder msg fence first kb target ->QJ.entry_call x(strlit "warm_storage_key")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YA6 z bs pl rows n bo arr tx log builder msg fence first kb target.
Proof.
intros M Links Ev Fr Kb Low Fit Order All Cache Gap After Lex Here(Rows&Mode)En Run.
destruct(proj1(YhyC h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb Low Fit Order All Cache)x site args Lex Here)as(Name&Prefix&c&d&_& (fl&Car) &L).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Lex))as Mx.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yv7)as ->.
set(e:=set_locals ls(dec_clock x))in*.
refine(Yi2j e z bs pl rows n bo arr tx log builder msg fence first ev fl c d v ws cache kb target
Mx Fr Name(All site x Lex) (Yiv x e fl ev c d eq_refl Car)L Order(YcK x e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix)Low Fit Gap After _ Run).
exact(Yi1S bs pl rows n bo arr tx log builder msg fence first kb target x e
Low Fit Order Gap After eq_refl eq_refl eq_refl(or_introl(fun _ _=>eq_refl))Rows Mode).
Qed.
End QcKz.
Module QcL0.
Import QeN Qkk Qas QcJr.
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
Import Qh8 QGo Qjp QhH Qxl Q9Q Qee QbNb QY QT Qko QLY QaJ QaF QCC QgB QjX QdV QmA Qku Qaf Qao QJ Qb8 Qac QcKi QcK5 Qaa QN SiteTracker QG Qea.
Import Qfm QcKW Qhe QbZ8 Qan QaD QQ Qap Qad Qab Qm5 Qai QcKX QbZN Qte Qbv Qaz QbUa QDN QcKj QcKk QeI Qr8 QaV Qwo QcKm QIx Qcu QaW QcKn QfM QcI.
Open Scope N_scope.
Import QU QcKv QbEl Qty Qh2 QcKw QbTq QbTr.
Local Opaque evaluate guestAst Yh.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Import QcKx QcKz QcKq QcKo QcKY QiA.
 
Definition write_guard {F}(s:state 64 F)bs tx msg fence first frames:row_guard:=fun _ items=>Ycr s bs tx msg fence first frames ->forall p r,List.In(p,r)frames ->forall base len,Yev s p base len ->forall q,List.In q items ->Yaw(Y86 base len)q.
Definition Yi2l {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):=Yi2I s bs pl rows n bo arr tx log builder msg fence first/\
exists ws item old,YaC s ws item/\
Y6s s bs pl rows n bo arr tx log builder msg fence first old item Gd.
Import QcK8.
Definition Yi2m {F}(s:state 64 F)lower ev bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):=forall h,reached YA s opcode h ->Yl h=Yl s ->forall kb cm target,FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->let I:=fun x:state 64 F=>YA6 x bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)in
forall site f args x body ls rt v z,
(f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage") ->lreach opcode h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->(I x ->I z) /\
(f=strlit "get_storage" ->forall watch,(forall u ol,lreach opcode h YoR u ->Yhzz(set_locals ol(dec_clock u))msg watch) ->Yhzz(set_locals ls(dec_clock x))msg watch).
Theorem Yi2n input ctxt s0 k lower s ev bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->YF s ev ->Yl3 bs pl rows n bo arr tx log builder msg fence first s ->Yom s ->Yax s ->YcB bs tx msg fence first s ev ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YA,s))) ->mapped s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yi2l s bs pl rows n bo arr tx log builder msg fence first Gd ->Yi2m s lower ev bs pl rows n bo arr tx log builder msg fence first Gd.
Proof.
intros D start Site Ev(child&rec&a&b&Fr&Lo&Gap&Stack&L)Core LinksAt Target U P Cut M Journal(Head&cw&item&old&Live&Log&floor&address&lo&items&OK&Rows&Apart)h At E kb cm target Kb Ptr Cell I site fn args x body ls rt v z Cases Lex Call En Run Time.
pose proof(proj1 Stack)as Ch;unfold YF in Ev,Ch;rewrite Ev in Ch;injection Ch as<-.
pose proof(proj1 L)as(hp&o&f&w&H&Al&Max&BT&TF&FM&MF&FH&Bs&Ts&_).
destruct(Yi2E input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as(lg&J&_&KeyGap&Before&After).
rewrite Journal in J;injection J as<-.
destruct(Yjv input ctxt s0 k s D Site)as(block&key&Low&_&BL&Key&Fit).
rewrite Bs in BL;injection BL as<-.
assert(Ks:FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb)).
{ rewrite<-(f_equal(@globals _ _)E:globals h=globals s);exact Kb. }
change(FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord key))in Key.
rewrite Ks in Key;injection Key as<-.
change(2701131776<=w2n kb)in Low.
destruct(Ymz input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site Head Ks)as(Order&ws&cache&WS&Work&PW&Loc&Placed&Cache&_).
pose proof(Yik s h ev rec bs pl rows n bo arr tx log builder msg fence first a b E(conj Stack L))as(St&Lh).
assert(All:forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u Visit.
pose proof(Qaa.Yn _ _ _ _ _ _ At(Yac _ _ _ _ Visit))as Hit.
destruct(Ylm input ctxt s0 k s q u D Site Hit)as(b0&Hb&Sk).
rewrite(YBN s u _(proj1 M)Hit),Bs in Hb;injection Hb as<-;exact Sk. }
destruct Cases as[Warm|Other].
- subst fn. split;[|intro Bad;discriminate Bad]. intro Pre.
refine(Yi2k h x z bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache(h,target,Gd)site args body ls rt v(path_mapped _ _ _ _ M At)Lh(proj1 St)Fr Kb ltac:(lia)Fit Order _(YcK s h ws cache kb bs pl rows n bo arr tx log builder msg fence first E Cache)KeyGap After Lex Call Pre En Run).
exact All.
- destruct(live_cache_unique s ws cache cw item(proj1 Cache)Live)as(-> & ->).
assert(Initial:Y6s h bs pl rows n bo arr tx log builder msg fence first kb cache Gd).
{ split;[exact Log|exists floor,address,lo,items;split;[exact OK|split;[|exact Apart]]].
exact(YcN s h bs pl rows n bo arr tx floor log kb address builder msg fence first lo items Before After E(YDf s bs pl rows n bo arr tx floor log old kb address builder msg fence first lo items ltac:(lia)Rows)). }
pose proof(Yi2R h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache Gd(path_mapped _ _ _ _ M At)Lh(proj1 St)Fr Kb ltac:(lia)Fit Order All(YcK s h ws cache kb bs pl rows n bo arr tx log builder msg fence first E Cache)Before KeyGap After Initial)as Reads.
destruct Core as(bs0&tx0&B&T&Code&Read).
rewrite Bs in B;injection B as<-;rewrite Ts in T;injection T as<-.
assert(Ix:YdR s bs pl rows n bo arr tx log builder msg fence first)by exact(conj(proj1 L)(conj Code Read)).
destruct(YGL s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)as(cm0&target0&Ptr0&Cell0&Safe&Readable).
assert(Mem:memory h=memory s)by exact(f_equal(@memory _ _)E).
unfold Yj in Ptr0,Cell0;rewrite<-Mem in Ptr0,Cell0.
unfold Yj in Ptr,Cell;rewrite Ptr in Ptr0;injection Ptr0 as<-;rewrite Cell in Cell0;injection Cell0 as<-.
pose proof(YcK s h ws cache kb bs pl rows n bo arr tx log builder msg fence first E Cache)as ChCache.
destruct Other as[Original|Current].
2:{ subst fn.
destruct(LinksAt bs tx Bs Ts)as(_&Linked&_).
assert(HeadLinks:Yf9 h tx).
{ apply(proj2(Ygw s h tx msg E)).
unfold Yf9;split;apply Linked;cbn[tx_rows List.In];tauto. }
assert(Sep:forall u p ol ort v0 z0,lreach opcode h YoR u ->QJ.entry_call u(strlit "get_storage_original")read_args p ol ort ->evaluate(p,set_locals ol(dec_clock u))=(Some(panSem.Return v0),z0) ->Y6s(set_locals ol(dec_clock u))bs pl rows n bo arr tx log builder msg fence first kb cache Gd).
{ intros u p ol ort v0 z0 Visit Ent R0.
assert(Here:YN YoR(strlit "get_storage_original")read_args)by(split;reflexivity).
exact(Reads u YoR read_args ol Visit Here). }
destruct(Yi2e input ctxt s0 k lower s h x bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target site args body ls rt Gd D Site At U P Cut Work WS Before After Loc(path_mapped _ _ _ _ M At)HeadLinks Lh(proj1 St)Fr Kb ltac:(lia)Fit Order All Safe Ptr Cell(YhU s h bs target E Readable)ChCache(Yoi s h ws bs E Placed)PW Sep Lex Call En)as(-> &Addr&Links&Transfer&Place&fresh&Prefix&Gaps&Clear).
split;[|intros _;exact Transfer]. intro Pre.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lex)Call En)as Enter.
pose proof(Yi1S bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)x(set_locals ls(dec_clock x))ltac:(lia)Fit Order KeyGap After eq_refl eq_refl eq_refl(or_introl(fun _ _=>eq_refl)) (proj1 Pre)(proj2 Pre))as Init.
exact(Yi2c input ctxt s0 k lower s(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)target ws fresh v
D Site(Qaa.Yn _ _ _ _ _ _ At Enter)U P Work WS Before After Prefix Place Gaps Order(Yi2d _ bs pl rows n bo arr tx log builder msg fence first kb h target Gd Init)Addr Init
Clear ltac:(lia)Fit KeyGap ltac:(lia) (All site x Lex)Links Run Cut). }
subst fn. split;[|intro Bad;discriminate Bad]. intro Pre.
pose proof(Reads x site args ls Lex Call)as Required.
destruct(Yi28 h x bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target site args body ls rt(path_mapped _ _ _ _ M At)Lh(proj1 St)Fr Kb ltac:(lia)Fit Order All Safe Ptr Cell(YhU s h bs target E Readable)ChCache(Yoi s h ws bs E Placed)PW Lex Call En)as(-> &Pc&C&K&Addr).
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lex)Call En)as Enter.
refine(Yi2X input ctxt s0 k lower s(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)target ws cache v
D Site(Qaa.Yn _ _ _ _ _ _ At Enter)U P Work WS Before After C Pc Loc Order K Addr _
Required Run Cut).
exact(Yi1S bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)x(set_locals ls(dec_clock x))ltac:(lia)Fit Order KeyGap After eq_refl eq_refl eq_refl(or_introl(fun _ _=>eq_refl)) (proj1 Pre)(proj2 Pre)).
Qed.
Theorem Yi2o input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->YF s ev ->Yl3 bs pl rows n bo arr tx log builder msg fence first s ->Yom s ->Yax s ->YcB bs tx msg fence first s ev ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->mapped s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->lower<=clock(snd(evaluate(YA,s))) ->Yi2l s bs pl rows n bo arr tx log builder msg fence first Gd ->Yi2K start lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd.
Proof.
intros D start Site Ev Warm Core LinksAt Target U P M Journal Cut Source.
pose proof Source as(Head&ws&item&old&_&_&prior&address&lo&items&OK&Rows&_).
refine(Yi2h input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd
D Site Ev Warm Core Target M Journal Cut Head ltac:(exists prior,old,address,lo,items;exact(conj OK Rows))_).
intros h At E kb cm target K Ptr Cell I site fn args x body ls rt v z Cases Lex Call Pre En Run Time.
exact(proj1(Yi2n input ctxt s0 k lower s ev bs pl rows n bo arr tx log builder msg fence first Gd
D Site Ev Warm Core LinksAt Target U P Cut M Journal Source h At E kb cm target K Ptr Cell site fn args x body ls rt v z Cases Lex Call En Run Time)Pre).
Qed.
End QcL0.
Module QcL1.
Import QcKY.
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
Import QcI QhH Qb8j Qar QY QbEd Qb8r Qr8 Qac Qb9 Qfm QcKZ QcKV Q5k QcL0 QeN Qkk Qfh QaI Qaq Qas QcF.
Open Scope N_scope.
Import ListNotations.
 
Lemma Yi2p {F}(x:state 64 F)bs pl rows n bo arr tx log address builder msg fence first lo inner b len:Ybw x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->
(forall r,List.In r inner ->forall c k,YZ r c k ->YV b len c k) ->YFx x tx log b len.
Proof.
intros(prior& (count&N&_& (_&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &Hist&
(hp&old&fresh&warm&Lay) &_&Ext&Cv) &_)Safe cnt i h r E Lt T H R No c k Seg.
rewrite N in E;injection E as<-.
destruct(Hist i Lt)as(t&key&val&Sl&_&_&Known);rewrite T in Sl;injection Sl as<-.
destruct Known as[(off&Io&_&S)|[Eq|Reg]].
- exfalso;apply No;exists off;split;[cbn in Io|-*;tauto|exact S].
- exfalso;apply No;exists 32;split;[cbn;auto|congruence].
- destruct(Cv _ Reg)as(q&I&A).
destruct(Ext hp old fresh warm Lay)as(Group&_).
destruct(proj1 Group q(in_or_app _ _ _(or_introl I)))as(Rq&_).
assert(q=r)by exact(Ya8 x hp h q r Rq R A).
subst q;exact(Safe r I c k Seg).
Qed.
Lemma Yi2q {F}(x:state 64 F)frames bs pl rows n bo arr tx log buf address msg fence first lo inner:Ybw x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo inner ->
(forall r,List.In r inner ->Yaw(fun b len=>exists p q,List.In(p,q)frames/\Yev x p b len)r) ->YRi x frames bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Rows Safe;split.
- destruct Rows as(prior& (count&H) &_).
exists address,count,prior,inner;exact H.
- intros p q I b len Seg.
refine(Yi2p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows _).
intros r InR c k S;apply(Safe r InR b len c k);[exists p,q;auto|exact S].
Qed.
 
Theorem Yi2r {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws item floor kb address lo inner(Gd:row_guard):YbX s bs ws item ->sourceBase<=w2n ws ->Ycf s ws bs ->w2n bs<=w2n log ->Ybw s bs pl rows n bo arr tx floor log kb address builder msg fence first lo inner ->Gd address inner ->Yi2l s bs pl rows n bo arr tx log builder msg fence first Gd.
Proof.
intros W Low Place Gap Rows OK.
pose proof Rows as(_& (_&_&_&_&_&Rt&_&Ext&_) &_).
pose proof(Yi1T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W Low Place Rt)as Head.
split;[exact Head|].
destruct Rt as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&A&Cap&BT&TF&FM&MF&FH&_).
exists ws,item,kb;split.
- exists hp;refine(conj H(conj A(conj Cap(conj Low _)))).
exact(Yiz s s bs hp ws item W ltac:(lia)eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
- pose proof(Yk3 s bs ws item Low W)as Fit.
split.
+intros b len Seg;right;exact(N.le_trans _ _ _(proj2(proj2(Fit b len(or_intror Seg))))Gap).
+exists floor,address,lo,inner;split;[exact OK|split;[exact Rows|]].
intros r I b len c k Seg S;left.
destruct(Ext hp old fresh warm Lay)as(Group&_).
pose proof(Yf4Q s bs pl rows n bo arr tx log builder fence first hp _ r c k
Group(in_or_app _ _ _(or_introl I))S)as Floor.
specialize(Fit b len(or_intror Seg));lia.
Qed.
Lemma Yi2s {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first frames ws item:YbX s bs ws item ->sourceBase<=w2n ws ->Ycf s ws bs ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Ycr s bs tx msg fence first frames ->Ykw s bs pl rows n bo arr tx log builder msg fence first/\Yi1F s frames.
Proof.
intros W Low Place Rt(owns&_&Above).
split;[exact(Yi1T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W Low Place Rt)|].
pose proof(Yk3 s bs ws item Low W)as Fit.
destruct Rt as(hp0&os&fs&ws0&_&_&_&BT&TF&FM&_).
destruct W as(K& (_&Sl) &_&_&B&V&Str&T).
intros hp w q C.
destruct(cache_transfer(Yl s)s hp w q eq_refl eq_refl eq_refl C)as(K' & (_&Sl') &_&_&B' &V' &Str' &T').
change(FLOOKUP(globals s)(strlit "ws")=Some(ValWord w))in K'.
rewrite K in K';injection K' as<-.
assert(E:q=item).
{ refine(Ya8 s hp bs q item(conj B'(conj V'(conj Str'(YJz _ _ _ _ _ _ T'))))
(conj B(conj V(conj Str(YJz _ _ _ _ _ _ T))))_).
change(Yj s ws 32=panSem.Word(Yx q))in Sl';congruence. }
subst q;intros b len c k(p&r&I&Rel)Seg;right.
pose proof(proj2(Above p r I b len Rel));specialize(Fit c k(or_intror Seg));lia.
Qed.
End QcL1.
Module QcL2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcKP QcJr QcF Qb0N QbNb QaH Qaq Qas.
Open Scope N_scope.
Lemma Yi2t {F}(s:state 64 F)msg hp ws item:YbX s hp ws item ->w2n ws<=w2n msg ->Yaw(Yhye msg)item ->Yi14 s msg.
Proof.
intros(W& (_&Slot) &_&_&R)Low Apart top w i(W1& (_&Slot1) &_&_&R1).
rewrite W in W1;injection W1 as<-.
rewrite Slot in Slot1;injection Slot1 as Addr.
rewrite<-(Yedy s top i R1),<-Addr,(Yedy s hp item R).
exact(conj Low Apart).
Qed.
End QcL2.
Module QcL3.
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
Import QGo Qko QuH QaJ QdE Qac QJ QcKP QcL2 Qfm QG.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Theorem Yi2u input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->Ykw s bs pl rows n bo arr tx log builder msg fence first ->Y1I start s ev rec/\Yi14(Yl s)msg.
Proof.
intros D start Site Links Owner.
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&_&_&_&Kb&_).
destruct(Ymz input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site Owner Kb)as(_&ws&item&WS&Work&_&Loc&_&Prefix&Apart).
pose proof(YcK s(Yl s)ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix)as Frame.
split.
- exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,a,b;split;[exact Links|].
intros key Eq;change(FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord key))in Eq.
unfold QUe.Yef in Kb;rewrite Kb in Eq;injection Eq as<-.
exists ws,item;exact(conj Work(conj Apart Frame)).
- destruct Frame as((hp&_&_&_&_&Cache) &_).
pose proof(proj1 Links)as(_&_&_&_&_&_&_&BT&TF&FM&_).
apply(Yi2t(Yl s)msg hp ws item Cache ltac:(lia)).
intros c len d size(-> & ->)Seg;exact(proj2(proj2(Loc d size Seg))).
Qed.
End QcL3.
Module QcL4.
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
Import Qwk QbNt QbNu Qwd QKY QVo QY QT QU Qj2 Qfa Qes Qe7 QaJ QZ Qap QaF QbK QaU Qbn Q5K QbDA QbCw QQ QbO Qbk QbS4 QJ Qbu Qac Qah QaS Qil Qaa QN QG Qf9 Qd3 Qau.
Import Qcx Qby QrR QjX QDl QbS8 Qb0 BBCopy.
Open Scope N_scope.
Local Opaque guestAst Yh evaluate dispatcher.
Theorem Yi2v {F}(start a out:state 64 F)ev rec l op:mapped start ->reached QG.entry_call start YA a ->160<=op<=164 ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->YMl(Yl a)ev rec l ->Yad a ev ->Y8 a ->Yd9 a ->evaluate(YA,a)=(None,out) ->qbb a ev rec out.
Proof.
intros Ms Site Range Fetch M Fe Gap St Logs Bf Ba Ready Call.
destruct(YuL a ev Bf Ba(Ready ev(proj1(proj1 St))))as(H32&G64&Gas&Align&_).
assert(Al:Ydw a ev)by(eexists;exact(conj H32 Align)).
set(gas:=Yaa(memory a)ev 64)in*.
set(height:=Yaa(memory a)ev 16).
assert(H16:Yj a ev 16=Word height)by apply Ybp.
set(P:=qbb a ev rec).
assert(Pcl:forall x y,Yl y=Yl x ->P x ->P y)by(intros;apply(Yg6 a x y ev rec);assumption).
set(en_d:=YaZ a(n2w op)).
pose proof(YiN _ start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->Yaf r ->P z).
{ intros z r Run Good.
assert(Hop:Ya en_d(strlit "op")(n2w op)).
{ unfold Ya,en_d,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
apply(YfRv en_d z op r P Pcl Range Hop M);[|exact Run|exact Good].
intros en zz o R SF Nt Body Fl.
assert(SFa:Yl en=Yl a)by exact SF.
assert(Mem:memory en=memory a)by exact(f_equal(@memory 64 F)SFa).
assert(G:globals en=globals a)by exact(f_equal(@globals 64 F)SFa).
assert(Dom:memaddrs en=memaddrs a)by exact(f_equal(@memaddrs 64 F)SFa).
assert(Be:be en=be a)by exact(f_equal(@be 64 F)SFa).
assert(Cdn:panSem.code en=panSem.code a)by exact(f_equal(@panSem.code 64 F)SFa).
assert(MG:Yy en=Yy a)by(unfold Yy;rewrite Mem,G;reflexivity).
assert(Men:mapped en)by(split;[rewrite Cdn;exact(proj1 M)|rewrite Dom;exact(proj2 M)]).
pose proof(Yn _ _ _ _ _ _ Dispatch R)as Root.
pose proof(Yep a en ev rec MG St)as Sen.
assert(W:YMl en ev rec l)by(change(YMl(Yl en)ev rec l);rewrite SFa;exact Logs).
pose proof Sen as((Ev&_) &_).
assert(Bfen:Yad en ev)by exact(Yem a en ev MG Bf).
assert(Baen:Y8 en)by(unfold Y8,YaK in*;rewrite G;exact Ba).
assert(H16e:Yj en ev 16=Word height)by(unfold Yj in*;rewrite Mem;exact H16).
assert(G64e:Yj en ev 64=Word gas)by(unfold Yj in*;rewrite Mem;exact G64).
assert(Nb:w2n(n2w(op-160):word 64)<=4)by(rewrite w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia).
assert(L0:Y3A en ev rec l en).
{ split;[exact(conj Sen W)|].
split;[exact Bfen|split;[exact Baen|split;[intros c _;reflexivity|]]].
split;[exact(proj1(YmR a a en ev rec MG(conj(conj St Al)(N.le_refl _))))|apply N.le_refl]. }
pose proof(YgEc start en ev rec l _ gas height Ms Root Men Fe Gap Nt Nb Ev Baen H16e G64e Gas)as PP.
assert(Lf:YaX o)by(destruct o;[exact Fl|contradiction Fl]).
destruct(PP en o zz(reached_root _ _)L0 Body Lf)as((Sz&_) &Bz&_&Oz&_).
refine(conj(conj Sz _)Bz);intros c A;rewrite(Oz c A);exact(f_equal(fun m=>m c)Mem). }
split;[exact(Y5x a out ev rec _ Fetch M Fe Gap(fun z r E G=>proj1(Transfer z r E G))Call)|].
refine(proj2(YdeP a out ev rec _ Fetch M Fe Gap(conj(proj1 St)Bf)_ Call)).
intros z r E Fz;destruct(Transfer z r E Fz)as((Sz&_) &Bz);exact(conj(proj1 Sz)Bz).
Qed.
End QcL4.
Module QcL5.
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
Theorem Yi2w {F}(start a out:state 64 F)ev rec l op(hp:word 64) (Q:word 64->Prop):YGi a ev l hp Q ->mapped start ->reached QG.entry_call start YA a ->160<=op<=164 ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->YMl(Yl a)ev rec l ->Yad a ev ->Y8 a ->Yd9 a ->evaluate(YA,a)=(None,out) ->YgEk a out ev rec hp Q.
Proof.
intros Storage Ms Site Range Fetch M Fe Gap St Logs Bf Ba Ready Call.
destruct(YuL a ev Bf Ba(Ready ev(proj1(proj1 St))))as(H32&G64&Gas&AlignLen&_).
assert(Al:Ydw a ev)by(eexists;exact(conj H32 AlignLen)).
set(gas:=Yaa(memory a)ev 64)in*.
set(height:=Yaa(memory a)ev 16).
assert(H16:Yj a ev 16=Word height)by apply Ybp.
pose proof Storage as(data&count&cap&H&Hi&_&_&_&_&_&_&Cells).
assert(Below:forall c,Q c ->w2n c+8<=w2n hp)by(intros c A;exact(proj1(Cells c A))).
set(P:=fun z:state 64 F=>YgEk a(Yl z)ev rec hp Q).
assert(Pcl:forall x y,Yl y=Yl x ->P x ->P y)by(unfold P;intros x y E;now rewrite E).
set(en_d:=YaZ a(n2w op)).
pose proof(YiN _ start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->Yaf r ->P z).
{ intros z r Run Good.
assert(Hop:Ya en_d(strlit "op")(n2w op)).
{ unfold Ya,en_d,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
apply(YfRv en_d z op r P Pcl Range Hop M);[|exact Run|exact Good].
intros en zz o R SF Nt Body Fl.
assert(SFa:Yl en=Yl a)by exact SF.
assert(Mem:memory en=memory a)by exact(f_equal(@memory 64 F)SFa).
assert(G:globals en=globals a)by exact(f_equal(@globals 64 F)SFa).
assert(Dom:memaddrs en=memaddrs a)by exact(f_equal(@memaddrs 64 F)SFa).
assert(Be:be en=be a)by exact(f_equal(@be 64 F)SFa).
assert(Cdn:panSem.code en=panSem.code a)by exact(f_equal(@panSem.code 64 F)SFa).
assert(MG:Yy en=Yy a)by(unfold Yy;rewrite Mem,G;reflexivity).
assert(Men:mapped en)by(split;[rewrite Cdn;exact(proj1 M)|rewrite Dom;exact(proj2 M)]).
pose proof(Yn _ _ _ _ _ _ Dispatch R)as Root.
pose proof(Yep a en ev rec MG St)as Sen.
assert(W:YMl en ev rec l)by(change(YMl(Yl en)ev rec l);rewrite SFa;exact Logs).
pose proof Sen as((Ev&_) &_).
assert(Bfen:Yad en ev)by exact(Yem a en ev MG Bf).
assert(Baen:Y8 en)by(unfold Y8,YaK in*;rewrite G;exact Ba).
assert(H16e:Yj en ev 16=Word height)by(unfold Yj in*;rewrite Mem;exact H16).
assert(G64e:Yj en ev 64=Word gas)by(unfold Yj in*;rewrite Mem;exact G64).
assert(Nb:w2n(n2w(op-160):word 64)<=4)by(rewrite w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia).
assert(L0:Y3A en ev rec l en).
{ split;[exact(conj Sen W)|].
split;[exact Bfen|split;[exact Baen|split;[intros c _;reflexivity|]]].
split;[exact(proj1(YmR a a en ev rec MG(conj(conj St Al)(N.le_refl _))))|apply N.le_refl]. }
assert(Hen:Yo en hp)by(unfold Yo;rewrite G;exact H).
pose proof(YgEf start en ev rec l _ gas height hp Q Hen Hi Below Ms Root Men Fe Gap Nt Nb Ev Baen H16e G64e Gas)as PP.
assert(Lf:YaX o)by(destruct o;[exact Fl|contradiction Fl]).
assert(Init:log_guard en ev rec l(w2n hp)Q en).
{ split;[exact L0|split;[reflexivity|split;[reflexivity|split;[intros;reflexivity|split;[intros;reflexivity|]]]]].
exists hp;split;[lia|]. split;[apply YgEV|]. change(YGi(Yl en)ev l hp Q);rewrite SFa;exact Storage. }
destruct(PP en o zz(reached_root _ _)Init Body Lf)as(((Sz&_) &_&Arena&_) &B&T&Keep&Slots&stop&Le&_&_&_&_&Hs&Lim&_).
destruct Arena as(h&fp&sp& (Hh&_) &_&_&_&_&_&Align&_).
unfold Yo in Hs;rewrite Hh in Hs;injection Hs as<-.
rewrite G in B,T;rewrite Mem in Keep;unfold Yj in Slots;rewrite Mem in Slots.
exact(conj(proj1 Sz)(conj B(conj T(conj Keep(conj Slots(ex_intro _ h(conj Hh(conj Align(conj Le Lim))))))))). }
destruct(YaL YI YA a)as(kk&W).
destruct(Yha a out _ kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&HH&_)]).
- exact(Transfer z _ Run Logic.I).
- lazymatch type of Handler with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(Mz:mapped z)by exact(YQ _ en_d _ _ Run M).
assert(Er:FLOOKUP(locals u)(strlit "err")=Some exn).
{ unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct(Yhz u out exn(proj1 Mz)Er Handler)as(err&ls&v&rv& -> &Arg&Body&End).
set(entry:=set_locals ls(dec_clock u))in*.
assert(Pre:YgEk a entry ev rec hp Q)by exact(Transfer z _ Run eq_refl).
destruct Pre as((Ev&Cur&Empty&_) &B&T&Keep&Slots&stop&Hs&Align&Bounds).
destruct(YnS entry v ev rec err rv(map strlit["heap_ptr";"bs";"ts"])ltac:(vm_compute;reflexivity)Mz Empty Ev Cur Fe Gap Arg Body)as(Keys&Words).
pose proof(YcE a ev rec St)as Rlo.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;pose proof(w2n_lt ev);lia).
assert(MemO:memory out=memory v)by exact(f_equal(@memory 64 F)End).
assert(GO:globals out=globals v)by exact(f_equal(@globals 64 F)End).
split;[exact(proj1(proj1(proj1(Yi2v start a out ev rec l op Ms Site Range Fetch M Fe Gap St Logs Bf Ba Ready Call))))|].
rewrite GO,(Keys(strlit "bs")ltac:(cbn;tauto)),(Keys(strlit "ts")ltac:(cbn;tauto)).
split;[exact B|split;[exact T|split]].
+intros c A;rewrite MemO,Words;[exact(Keep c A)|].
specialize(Below c A);split;[intros i I E;subst c;rewrite Off in Below by(cbn in I;intuition lia);lia|intros ->;lia].
+split.
*intros i I;rewrite<-(Slots i I);unfold Yj;rewrite MemO;apply Words;split.
-- intros j' J' E;apply(f_equal w2n)in E;rewrite !Off in E by(cbn in J';intuition lia);cbn in J';intuition lia.
-- intro E;apply(f_equal w2n)in E;rewrite Off,R32 in E by lia;lia.
*exists stop;split;[unfold Yo;rewrite GO,Keys by(cbn;tauto);exact Hs|exact(conj Align Bounds)].
Qed.
 
Definition Yi2x {F}(a:state 64 F)ev(msg:word 64):=forall l data,Yj a ev 88=panSem.Word l ->Yj a l 0=panSem.Word data ->w2n data<scratchStart ->w2n msg+40<=w2n data.
Lemma Yi2y {F}(start a out:state 64 F)ev rec l op bs tx msg fence first owns:mapped start ->reached QG.entry_call start YA a ->160<=op<=164 ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->YMl(Yl a)ev rec l ->Yad a ev ->Y8 a ->Yd9 a ->evaluate(YA,a)=(None,out) ->Y7 a bs tx msg fence first owns ->Yj out ev 112=Yj a ev 112/\
(Yi2x a ev msg ->Yj out msg 32=Yj a msg 32).
Proof.
intros Ms Site Range Fetch M Fe Gap St Logs Bf Ba Ready Call(hp&old&fresh&warm&H&_&Max&_&_&_&Size&Room&_).
change(w2n Yz)with scratchStart in Max.
assert(Storage:YGi a ev l hp(fun c=>Yi2x a ev msg/\c=(msg+n2w 32)%w)).
{ change(YMl a ev rec l)in Logs.
destruct Logs as((_&l' &data&n&cap&Slot&Vec&Low&High&Pos&Fit&End&_) &_&Ptr).
rewrite Ptr in Slot;injection Slot as<-.
exists data,n,cap;refine(conj H(conj Max(conj Vec(conj Pos(conj Fit(conj Low(conj High(conj End _)))))))).
intros c(Floor& ->);rewrite Yq by(pose proof(w2n_lt hp);lia).
split;[lia|left].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[Heap|Scratch];[|lia].
specialize(Floor l data Ptr(proj1 Vec)Heap);lia. }
destruct(Yi2w start a out ev rec l op hp _ Storage Ms Site Range Fetch M Fe Gap St Logs Bf Ba Ready Call)as(_&_&_&Keep&Slots&_).
exact(conj(Slots 112(or_introl eq_refl))(fun Floor=>Keep _(conj Floor eq_refl))).
Qed.
End QcL5.
Module QcL6.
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
Import QbNt QY QfQ Qn9 QcKa QcL5 Qkk Qac.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Lemma Yi2z {F}(x s:state 64 F)ev msg rec l:memory s=memory x ->Yi1V x ev msg ->YMl(Yl s)ev rec l ->Yi2x s ev msg.
Proof.
intros E Floor((_&Log) &_)p d Slot Ptr Low.
pose proof(Yi1W x s ev msg _ E Floor Log p d Slot Ptr Low);lia.
Qed.
Lemma Yi30 {F}(x s:state 64 F)ev msg rec:memory s=memory x ->Yi1V x ev msg ->Ycu s ev rec ->
(forall l data,Yj s ev 88=panSem.Word l ->Yj s l 0=panSem.Word data ->w2n data<scratchStart ->w2n msg+176<=w2n data) /\
(forall b len,Yev s ev b len ->w2n msg+176<=w2n b).
Proof.
intros E Floor(tab&keys&nodes&ord&cap&size&stride&_&_&_&Owned&_).
split;[exact(Yi1W x s ev msg _ E Floor Owned)|].
intros base len R;apply(Floor base len);left.
unfold Yev,Yj in R;now rewrite E in R.
Qed.
End QcL6.
Module QcL7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QiM QbQB Qnj Qav Qd2 Qj2 Qfa Qb0 QaJ Qap QaF QbK Qgv QbQD Qps Qoo QQ QbQC Qpt QT8 QTR Qnu QEN QdH QbQA Qi2 QJ QN QG QkJ Qlr QnC Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Lemma Yi31 input ctxt s0 k a u v ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA a ->Ymy a v ->eval a Yaq=Some(ValWord(n2w v)) ->evaluate(YA,a)=(None,u) ->mapped a ->Y8 a ->Yaz a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->YdA a u ev rec/\Yad u ev.
Proof.
intros D start M Site Test Fetch Body Ma Arena L Buf Fr Gap.
pose proof(YcE a ev rec L)as Lo.
pose proof(proj1(proj1 L))as E.
destruct Test as[->|[(Copy&Ready)|[->|[(rev& ->)|(Store&Check)]]]].
- exact(Yg7a input ctxt s0 k a u ev rec D Site Fetch Ma Fr Gap Lo L Buf Arena(YSl start a M(Yae guestAst _ s0 D)Site)Body).
- destruct(YuL a ev Buf Arena(Ready ev E))as(Lc&Gc&Gc2&Alc&Rfc).
destruct Copy as[->|[->|[->| ->]]].
+exact(Yg7U input ctxt s0 k a u true ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+exact(Yg7U input ctxt s0 k a u false ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+exact(Yg7R input ctxt s0 k a u ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+exact(Yg7X input ctxt s0 k a u ev rec _ _ D Site Fetch Ma Fr Gap Lo L Buf Arena Lc Gc Gc2 Alc Rfc Body).
- pose proof(YfNW a u ev rec Fetch Ma Fr Gap L Buf Arena Body)as B.
split;[exact B|].
destruct(YfVO a u Ma Arena Fetch Body(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Gap(conj(proj1 L)Buf))))))as(p&r&_&_& (A&_) &Out).
pose proof(proj1(proj1(proj1 B)))as Act.
unfold YF in Act,A;rewrite Act in A;injection A as<-;exact Out.
- exact(Yg7K input ctxt s0 k a u rev ev rec D Site Fetch Ma Fr Gap L Buf Arena Body).
- destruct(Ye4b a ev rec Fr(proj1 L)Buf(Check ev E))as(cur&gas&Len&Gas&Cap&Align&Roof).
destruct Store as[->| ->].
+exact(YfOc true a u ev rec cur gas Fetch Ma Fr Gap L Buf Arena Len Gas(or_introl Cap)Align Roof Body).
+exact(YfOc false a u ev rec cur gas Fetch Ma Fr Gap L Buf Arena Len Gas(or_introl Cap)Align Roof Body).
Qed.
Lemma Yi32 input ctxt s0 k a u v ev rec l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA a ->Ymy a v ->eval a Yaq=Some(ValWord(n2w v)) ->evaluate(YA,a)=(None,u) ->mapped a ->Y8 a ->Yaz a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->placeP a ev rec l ->placeP u ev rec l/\
forall x,YlY ev rec x ->YeF ev rec x ->w2n rec<=w2n x ->x<>(ev+n2w 32)%w ->x<>(ev+n2w 40)%w ->
(forall i,List.In i YQM ->YlI(w2n ev+i)8 x) ->cellP a ev rec x(memory a x) ->memory u x=memory a x.
Proof.
intros D start M Site Test Fetch Body Ma Arena L Buf Fr Gap Place.
pose proof(YcE a ev rec L)as Lo.
pose proof(YSl start a M(Yae guestAst _ s0 D)Site)as ReadyK.
pose proof(proj1(proj1 L))as E.
destruct Test as[->|[(Copy&Ready)|[->|[(rev& ->)|(Store&Check)]]]].
- split;[exact(YfYJ input ctxt s0 k a u ev rec l D Site Fetch Ma Fr Gap Lo Buf Arena Place ReadyK Body)|].
intros x C H R N32 N40 _ P.
exact(YfYI input ctxt s0 k a u ev rec x D Site Fetch Ma Fr Gap Lo C H R N32 N40 Buf Arena P ReadyK Body).
- destruct(YuL a ev Buf Arena(Ready ev E))as(Lc&Gc&Gc2&Alc&Rfc).
destruct Copy as[->|[->|[->| ->]]].
+split;[exact(YfQ6 input ctxt s0 k a u true ev rec l _ _ D Site Fetch Ma Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Place Body)|].
intros x C H R N32 N40 _ P.
exact(YfQ5 input ctxt s0 k a u true ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc P Body).
+split;[exact(YfQ6 input ctxt s0 k a u false ev rec l _ _ D Site Fetch Ma Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Place Body)|].
intros x C H R N32 N40 _ P.
exact(YfQ5 input ctxt s0 k a u false ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc P Body).
+split;[exact(YfPo input ctxt s0 k a u ev rec l _ _ D Site Fetch Ma Fr Gap Buf Arena Place Lc Gc Gc2 Alc Rfc Body)|].
intros x C H R N32 N40 _ P.
exact(YfPn input ctxt s0 k a u ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena P Lc Gc Gc2 Alc Rfc Body).
+split;[exact(YfVo input ctxt s0 k a u ev rec l _ _ D Site Fetch Ma Fr Gap Lo Buf Arena Place Lc Gc Gc2 Alc Rfc Body)|].
intros x C H R N32 N40 _ P.
exact(YfVn input ctxt s0 k a u ev rec x _ _ D Site Fetch Ma Fr Gap Lo C H R N32 N40 Buf Arena P Lc Gc Gc2 Alc Rfc Body).
- split;[exact(YfNv a u ev rec l Fetch Ma Fr Gap Buf Arena Place Body)|].
intros x C H R N32 N40 _ P;exact(YfNu a u ev rec x Fetch Ma Fr Gap C H R N32 N40 Buf Arena P Body).
- split;[exact(YfPQ input ctxt s0 k a u rev ev rec l D Site Fetch Ma Fr Gap Buf Arena Place Body)|].
intros x C H R N32 N40 O P;exact(YfPP input ctxt s0 k a u rev ev rec x D Site Fetch Ma Fr Gap C H R N32 N40 O Buf Arena P Body).
- destruct(Ye4b a ev rec Fr(proj1 L)Buf(Check ev E))as(cur&gas&Len&Gas&Cap&Align&Roof).
destruct Store as[->| ->].
+split;[exact(YfP2 a u ev rec l cur gas Fetch Ma Fr Gap Buf Arena Len Gas Cap Align Roof Place Body)|].
intros x C H R N32 N40 _ P;exact(YfP1 a u ev rec x cur gas Fetch Ma Fr Gap C H R N32 N40 Buf Arena Len Gas Cap Align Roof P Body).
+split;[exact(YfOs a u ev rec l cur gas Fetch Ma Fr Gap Buf Arena Len Gas Cap Align Roof Place Body)|].
intros x C H R N32 N40 _ P;exact(YfOr a u ev rec x cur gas Fetch Ma Fr Gap C H R N32 N40 Buf Arena Len Gas Cap Align Roof P Body).
Qed.
End QcL7.
Module QcL8.
Import QpG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import QOd QTY QbEx QHL Qwk QbaK QbY6 QiE Q45 QO6 Qag Qd2 Qgq Qfa Qes QaJ QZ QfQ QbV Qaj Qa7 Qmp QayX Qwo QCC Qgv QQ QbO Qbk Qs5 QwS QiJ QJ Q8q QHx Qkk QaR QN Qaq QG QkJ Qaz Qbv Qfj Qae QSg QbDb Qad Qnu QTR QbK Qau QcL7 QiM Qan Qi2 QdH Qav Qoo.
Open Scope N_scope.
Local Example tload_keeps_bs:keeps_key(strlit "bs")Ydm YA=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yh guestAst dispatcher.
 
Theorem Yi33 input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l(byte:word 8)bs tx msg fence first owns PropertyOfSegment:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->(((Ykn byte \/w2n byte=64) \/w2n byte=92) \/Ymy a(w2n byte)) ->w2n YG<=w2n bs ->
(Ymy a(w2n byte) ->Yad a ev) ->Y8 a ->eval a Yaq=Some(ValWord(w2w byte)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YaM a ev rec tail ->Y7 a bs tx msg fence first owns ->evaluate(YA,a)=(None,out) ->Ysk a msg ->Yi1h a PropertyOfSegment ->
(forall x,Yed a ev x ->memory out x=memory a x) /\
xinv ev rec tail l out/\ Yd1 a out ev rec/\ Yi1h out PropertyOfSegment.
Proof.
intros D start Site Cases Front Buf Arena Fetch M N Live Chain Rt Call FloorAtInput Old.
pose proof Live as(_&Ps&_).
pose proof Live as(Sx& (Act&Tl&_) &Pl&L88).
destruct(YaN _ _ _ N)as((Fe&Gap&_) &_).
pose proof(YcE a ev rec Sx)as Low.
destruct(Y5H input ctxt s0 k a D Site)as(bsg&ws&B&W&Fit).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
rewrite Bs in B;injection B as<-.
change(w2n Yz)with scratchStart in Hi.
assert(Ms:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Obs:Yd1 a out ev rec).
{ destruct Cases as[Cases|LoadOp].
2:{ exact(proj2(proj1(Yi31 input ctxt s0 k a out _ ev rec D Ms Site LoadOp Fetch Call M Arena Sx(Buf LoadOp)Fe Gap))). }
destruct Cases as[Arith|Tload].
- assert(Price:Y0b(n2w(w2n byte))=true).
{ destruct Arith as[Ar|Eq];[exact(proj2(YgWu byte Ar))|rewrite Eq;vm_compute;reflexivity]. }
exact(proj2(YTi input ctxt s0 k a out ev rec _ D Site Price Fetch M Fe Gap Sx Call)).
- change(eval a Yaq=Some(ValWord(n2w(w2n byte))))in Fetch;rewrite Tload in Fetch.
exact(proj2(YfUJ input ctxt s0 k a out ev rec D Site Fetch M Fe Gap Sx Call)). }
assert(Effects:placeP out ev rec l/\
FLOOKUP(globals out)(strlit "heap_ptr")=FLOOKUP(globals a)(strlit "heap_ptr") /\
(forall x,w2n msg+176<=w2n x ->w2n x+8<=w2n hp ->memory out x=memory a x) /\
(forall x,YlY ev rec x ->YeF ev rec x ->scratchStart<=w2n x ->w2n rec<=w2n x ->x<>(ev+n2w 32)%w ->x<>(ev+n2w 40)%w ->
(forall i,List.In i YQM ->YlI(w2n ev+i)8 x) ->cellP a ev rec x(memory a x) ->memory out x=memory a x)).
{ destruct Cases as[Cases|LoadOp].
2:{ destruct(Yi32 input ctxt s0 k a out _ ev rec l D Ms Site LoadOp Fetch Call M Arena Sx(Buf LoadOp)Fe Gap(conj Sx(conj Pl L88)))as(Placed&Protect).
pose proof(YSl start a Ms(Yae guestAst _ s0 D)Site)as Rdy.
destruct(YgFm input ctxt s0 k a out _ ev rec hp D Site LoadOp Rdy M Arena Sx(Buf LoadOp)Fetch Fe Low Gap Hp Hi Call)as(_&Keys&Wint).
split;[exact Placed|split;[exact(Keys(strlit "heap_ptr")(or_introl eq_refl))|split]].
- intros x L H;exact(Wint x ltac:(lia)ltac:(lia)).
- intros x Cls Hd _;exact(Protect x Cls Hd). }
destruct Cases as[Cases|Tload].
2:{ change(eval a Yaq=Some(ValWord(n2w(w2n byte))))in Fetch;rewrite Tload in Fetch.
destruct(YKh input ctxt s0 k a D Site)as(block&kb&Al0&B&Kb&Space).
rewrite Bs in B;injection B as<-.
pose proof(Yfw input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(change(w2n Yz)with scratchStart;lia))as(Ok1&Ok2).
assert(Sk:forall q u,reached YA a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ylm input ctxt s0 k a q u D Site R)as(b' &B' &K').
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
assert(KF:w2n kb+32<=scratchStart)by lia.
assert(SF:w2n(YE bs)+52<=scratchStart)by lia.
split;[exact(YfUO input ctxt s0 k a out ev rec l D Site Fetch M Fe Gap(conj Sx(conj Pl L88))Call)|].
destruct(Y6G input ctxt s0 k a out ev rec kb(YE bs)D Site Fetch Fe Low Gap(proj1 Sx)Kb Sk KF SF Call)as(_&Keys&Wint).
split;[exact(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto))|split].
- intros x L H;exact(Wint x ltac:(split;right;lia)ltac:(lia)).
- intros x Cls Hd Sa _ _ _ _ Cell;exact(YfUN input ctxt s0 k a out ev rec x D Site Fetch M Fe Gap Cls Hd Sa Cell Call). }
destruct Cases as[Ar|Eq].
- pose proof(proj1(YgWu byte Ar))as Check.
split;[exact(YfbF input ctxt s0 k a out ev rec l ws _ D Site Check Fetch Fe Gap W(conj Sx(conj Pl L88))Call)|].
destruct(YfbH input ctxt s0 k a out ev rec _ ws D Site Check Fetch Fe Low Gap(proj1 Sx)W Call)as(_&Keys&Wint).
split;[exact(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto))|split].
+intros x L H;exact(Wint x ltac:(lia)ltac:(lia)).
+intros x Cls Hd Sa _ _ _ _ Cell;exact(YfbD input ctxt s0 k a out ev rec x ws _ D Site Check Fetch Fe Gap Cls Hd W ltac:(lia)Cell Call).
- assert(Check:YfK8(n2w(w2n byte))=true)by(rewrite Eq;exact ancestor_byte_checked).
assert(Lb:w2n bs+80<=scratchStart)by lia.
split;[exact(YfNa start a out ev rec l bs _ Ms Site Check Fetch Fe Gap Bs Lb(conj Sx(conj Pl L88))Call)|].
destruct(YfNc start a out ev rec _ bs Ms Site Check Fetch Fe Low Gap(proj1 Sx)Bs Lb Call)as(_&Keys&Wint).
split;[exact(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto))|split].
+intros x L H;exact(Wint x ltac:(lia)ltac:(lia)).
+intros x Cls Hd Sa _ _ _ _ Cell;exact(YfNZ start a out ev rec x bs _ Ms Site Check Fetch Fe Gap Cls Hd Bs Lb ltac:(right;lia)Cell Call). }
destruct Effects as((Wo&Plo&L88o) &Heap&Wint&High).
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->Yua a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;rewrite C0 in Cc;injection Cc as<-;exact X. }
 
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->Yev a p b len ->forall x,YB b len x ->w2n msg+176<=w2n x/\w2n x+8<=w2n hp).
{ intros p r b len I Rs x Cw.
pose proof(FloorAtInput ev rec tail Chain p r I b len(or_introl Rs))as Mb.
assert(Pp:YBU a p r)by(destruct I as[E|I];[injection E as<- <-;exact(YeM a ev rec Act)|exact(YeM a p r(Tl p r I))]).
destruct(YHd a p r b len x Pp Rs Cw)as(h&H&Lo2&Hb).
unfold Yo in Hp;rewrite Hp in H;injection H as<-.
unfold YB in Cw;split;lia. }
assert(Keep:forall x,Yed a ev x ->memory out x=memory a x).
{ intros x A.
destruct(YyH a ev rec hp x(YeM a ev rec Act)Fe Hp A)as[Hlow|X].
{ destruct(YJH a ev rec hp x(YeM a ev rec Act)Fe Hp A Hlow)as(b&len&Rs&Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1&S2);exact(Wint x S1 S2). }
pose proof(YRQ a ev rec base(w2n cap)hp(YeM a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
destruct(YfNd ev rec x Fe Low Gap X)as(Cls&Hd&Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x/\x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct X as[X|[->| ->]];(split;[|split;intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]);rewrite ?Off by lia;lia. }
assert(Out:forall i,List.In i YQM ->YlI(w2n ev+i)8 x).
{ intros i I;unfold YlI;cbn in I;destruct X as[X|[->| ->]];rewrite ?Off by lia;repeat destruct I as[<-|I];try contradiction;lia. }
exact(High x Cls Hd Sa(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Out(conj Sx(conj(Ba x Bm)eq_refl))).
}
split;[exact Keep|].
split.
2:{ split;[exact Obs|].
refine(Yi1i a out ev rec tail root stack PropertyOfSegment Chain N Tl Old(proj1 Wo)Obs(Yi1e a out ev rec(proj1 Chain) (proj1(proj1 Wo))Fe Act(fun x A _=>Keep x A))_).
intros b0 len0 Alloc.
refine(Y8b a out ev rec Fe Act(fun a A _=>Keep a A)b0 len0 Alloc).
}
split;[exact Wo|split;[|exact(conj Plo L88o)]].
apply(YSD a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h&H&Bd);exists h;rewrite Heap;exact(conj H Bd).
- exact Keep.
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1&S2);exact(Wint x S1 S2).
Qed.
Theorem Yi34 input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l(byte:word 8)bs tx msg fence first owns PropertyOfSegment:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->(((Ykn byte \/w2n byte=64) \/w2n byte=92) \/Ymy a(w2n byte)) ->w2n YG<=w2n bs ->Yad a ev ->Y8 a ->eval a Yaq=Some(ValWord(w2w byte)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YaM a ev rec tail ->Y7 a bs tx msg fence first owns ->evaluate(YA,a)=(None,out) ->Ysk a msg ->Yi1h a PropertyOfSegment ->xinv ev rec tail l out/\ Yd1 a out ev rec/\ Yi1h out PropertyOfSegment.
Proof.
intros D start Site Cases Front Buf Arena Fetch M N Live Chain Rt Call FloorAtInput Old.
exact(proj2(Yi33 input ctxt s0 k a out root stack ev rec tail l byte bs tx msg fence first owns PropertyOfSegment
D Site Cases Front(fun _=>Buf)Arena Fetch M N Live Chain Rt Call FloorAtInput Old)).
Qed.
End QcL8.
Module QcL9.
Import QpG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import QbEx QkL QiM Qav Qfa Qb0 Qan QaJ Qap QbK Qaj Qoo QQ Qcr QJ QaR Qdv QN Qaa QG Qae Qau.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Lemma Yi35 input ctxt s0 k a out ev rec(op:word 8)bs tx msg fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->
(YeK a op \/Ymy a(w2n op)) ->w2n YG<=w2n bs ->Yad a ev ->Y8 a ->eval a Yaq=Some(ValWord(w2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y7 a bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->evaluate(YA,a)=(None,out) ->YeT a out bs tx msg fence first.
Proof.
intros D start Site Cases Front Buf Arena Fetch M Fe Gap X Rt Prefix Run.
pose proof Rt as(hp&os&fs&ws&Hp&_&Max&_).
pose proof(YcE a ev rec X)as Low.
assert(Effect:(forall key,List.In key Yl2 ->FLOOKUP(globals out)key=FLOOKUP(globals a)key) /\
forall p,w2n bs<=w2n p ->w2n p+8<=w2n hp ->memory out p=memory a p).
{ destruct Cases as[Price|Mem].
- destruct(YFI a out ev rec hp op Price Fetch M Fe Low Gap(proj1 X)Hp Max Run)as(_&Keys&Write).
split;[intros key I;apply Keys;apply in_or_app;now left|intros p _ End;exact(Write p End)].
- assert(Ms:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(YgFm input ctxt s0 k a out(w2n op)ev rec hp D Site Mem(YSl start a Ms(Yae guestAst _ s0 D)Site)M Arena X Buf Fetch Fe Low Gap Hp Max Run)as(_&Keys&Write).
split;[exact Keys|intros p L End;exact(Write p(N.le_trans _ _ _ Front L)End)]. }
destruct Effect as(Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
intros extra T;exists extra;split;[|auto].
refine(YfbJ a out bs tx msg fence first extra owns(w2n bs)T Rt Prefix(N.le_refl _)_ _ _ Dom Be _).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros h H;unfold Yo in H,Hp;rewrite Hp in H;injection H as<-;exact Keep.
Qed.
Import QiE QbV QbO Q8q QlX QcL8 QHx Qes.
Lemma Yi36 input ctxt s0 k a out root stack ev rec tail l(op:word 8)bs tx msg fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->
((Ykn op \/w2n op=64 \/w2n op=92) \/YeK a op \/Ymy a(w2n op)) ->w2n YG<=w2n bs ->Yad a ev ->Y8 a ->eval a Yaq=Some(ValWord(w2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YaM a ev rec tail ->Y7 a bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->evaluate(YA,a)=(None,out) ->Ysk a msg ->Yr3 a bs tx msg fence first ->Yui a ->
((Ykn op \/w2n op=64 \/w2n op=92) ->YeT a out bs tx msg fence first) ->Yr3 out bs tx msg fence first.
Proof.
intros D start Site Cases Front Buf Arena Fetch M N X C Rt Prefix Run Old Own Order Read.
refine(Yi1o a out bs tx msg fence first Own _ _).
- destruct Cases as[Ar|Other];[exact(Read Ar)|].
destruct(YaN _ _ _ N)as((Fe&Gap&_) &_).
exact(Yi35 input ctxt s0 k a out ev rec op bs tx msg fence first owns D Site Other
Front Buf Arena Fetch M Fe Gap(proj1 X)Rt Prefix Run).
- intros Q Prev.
destruct Cases as[Ar|[Price|Mem]].
+refine(proj1(proj2(proj2(Yi34 input ctxt s0 k a out root stack ev rec tail l op bs tx msg fence first owns Q
D Site _ Front Buf Arena Fetch M N X C Rt Run Old(conj Prev Order)))));tauto.
+pose proof Rt as(hp&os&fs&ws&Hp&_&Max&_).
exact(proj1(proj2(proj2(Yi1m input ctxt s0 k a out root stack ev rec tail op hp l Q
D Site Price Fetch M N X Hp Max C Run(conj Prev Order))))).
+exact(proj1(proj2(proj2(Yi34 input ctxt s0 k a out root stack ev rec tail l op bs tx msg fence first owns Q
D Site(or_intror Mem)Front Buf Arena Fetch M N X C Rt Run Old(conj Prev Order))))).
Qed.
End QcL9.
Module Q0Y.
Import QY QpG Qje.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qey QkF QiE Qb6 Qav Qgq QkD Qh5 Qes Qn9 QaJ QZ QcW FrameIterationWork Qba QbZ Qak QbV QaF Qaj QcM Qbx Qa1 QQ QaK QbO Qcg Qab QjN Qzt Qai Qcw QaE QbDP Qcr QoH Qej Qer QdF Qm9 QJ Qac Qah Qiu QcL8 Q8q QcKa QHx Qaa QaR QN Qn4 QG Qat Qa8 QAw.
Import Qdb QbK QiM Qan.
Import QfL BBCopy Qlr.
Import QlX QcL9 QkL.
Import Qnk BBPc Qje.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yi37(s t:S)Q:Yl t=Yl s ->YMY s Q ->YMY t Q.
Proof.
intros Frame Old ev rec tail(E&R&Ch)p r I b len Item.
rewrite(f_equal(@globals 64 _)Frame:globals t=globals s)in E,R.
pose proof(Yie t s ev rec _(eq_sym(f_equal(@memory 64 _)Frame))Ch)as Chain.
apply(Old ev rec tail(conj E(conj R Chain))p r I b len).
change(YcJ(Yl s)p b len);rewrite<-Frame;exact Item.
Qed.
Lemma Yyt(s t:S)msg:Yl t=Yl s ->Ysk s msg ->Ysk t msg.
Proof. exact(Yi37 s t(Yi1f msg)). Qed.
Lemma YA0(s t:S)bs tx msg fence first:Yl t=Yl s ->Yr3 s bs tx msg fence first ->Yr3 t bs tx msg fence first.
Proof.
intros Same(owns&R&All);exists owns.
exact(conj(Ya4 s t bs tx msg fence first Same owns R)
(Yi37 s t owns Same All)).
Qed.
Definition Yi38(start:S)bs tx msg fence first(Live:S->Prop):=forall x a u(op:word 8),Live x ->(Ykn op \/w2n op=64 \/w2n op=92) ->Yl a=Yl x ->reached QG.entry_call start YA a ->eval a Yaq=Some(ValWord(w2w op)) ->evaluate(YA,a)=(None,u) ->YeT a u bs tx msg fence first.
Theorem Yi39 {F}(start s t:state 64 F)ev rec tail l:YuE start s ->YaM s ev rec tail ->clock t<=clock s ->Yd1 s t ev rec ->xinv ev rec tail l t ->YuE start t.
Proof.
intros(B&X)Cs Time Obs Xt.
pose proof B as(ev0&rec0&tail0&root&stack&Live&Nest&Spill&Launch&Banks).
pose proof Cs as(E&R&C).
destruct(proj1 Live)as(V&Cur&_);unfold YF in V;rewrite E in V;injection V as<-;rewrite R in Cur;injection Cur as<-.
pose proof(YlC s ev rec _ Spill _ C)as Eq;injection Eq as ->.
destruct(X ev rec tail Cs)as(_&Pk).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(High:forall a,w2n ev+280<=w2n a ->memory t a=memory s a)by(intros a A;apply Obs;split;[right;exact A|intro Ea;subst a;rewrite R32 in A;lia]).
destruct(YVs start s t root stack ev rec tail Nest Spill Launch Time Obs)as(Sp&La).
assert(Bt:parked_banks(memory t)tail=true)by(rewrite(YfFy s t root stack ev rec tail Nest High);exact Banks).
destruct(X ev rec tail Cs)as((l0&Xs) &_).
pose proof Xs as(_&(_&Tl&_) &_).
pose proof(YfSy s t root stack ev rec tail Nest Tl Pk High)as Pt.
pose proof Xt as(St&_).
pose proof(proj1 St)as(Et&Crt&_).
assert(Ct':YaM t ev rec tail)by exact(conj Et(conj Crt Sp)).
split.
- exists ev,rec,tail,root,stack;split;[exact St|split;[exact Nest|split;[exact Sp|split;[exact La|exact Bt]]]].
- intros ev' rec' tail'(E' &R' &C').
unfold YF in Et;rewrite Et in E';injection E' as<-;rewrite Crt in R';injection R' as<-.
pose proof(YlC t ev rec _ Sp _ C')as Eq2;injection Eq2 as<-.
exact(conj(ex_intro _ l Xt)Pt).
Qed.
Definition packet_live {F}(Live:state 64 F->Prop) (start:state 64 F)bs tx msg fence first x:=Live x/\YuE start x/\Ysk x msg/\Yr3 x bs tx msg fence first/\Yui x.
Lemma Yi3A {F}(Live:state 64 F->Prop)start bs tx msg fence first head x:live_history(packet_live Live start bs tx msg fence first)head x ->live_history Live head x.
Proof.
intros Hist;induction Hist as[|a b H IH Past On Run La Lb].
- constructor.
- exact(history_next _ _ a b IH Past On Run(proj1 La) (fun On'=>proj1(Lb On'))).
Qed.
Definition Yi3B {F}(head:state 64 F)lower(Live:state 64 F->Prop):=forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->lower<=clock x ->live_history Live head x ->forall a(op:word 8),Yl a=Yl x ->reached driver head YA a ->eval a Yaq=Some(ValWord(w2w op)) ->List.In(w2n op)YgCp ->Yd9 a/\forall ev,YF a ev ->YKC(memory a)ev=true.
Lemma Yi3C {F}(a:state 64 F)(op:word 8):
~(((Ykn op \/w2n op=64) \/w2n op=92) \/Ymy a(w2n op)) ->
~YeK a op ->
(List.In(w2n op)YgCp ->Yd9 a/\forall ev,YF a ev ->YKC(memory a)ev=true) ->List.In(w2n op)Yfr.
Proof.
intros Ex P Ranges.
assert(N:~Ykn op)by(intro Ar;apply Ex;left;left;now left).
assert(B:w2n op<>64)by(intro H;apply Ex;left;left;now right).
assert(T:w2n op<>92)by(intro H;apply Ex;left;now right).
assert(No:~Ymy a(w2n op))by(intro H;apply Ex;now right).
destruct(YgD1 a op N B T P)as[Yes|[R|[LoadOp|[K|[Ret|Rev]]]]];[exact Yes| | | | |];exfalso;apply No.
- destruct(Ranges R)as(C&St).
assert(Which:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ unfold YgCp in R;cbn[List.In]in R;intuition congruence. }
destruct Which as[Copy|Store];[right;left;auto|right;right;right;right;auto].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev.
Qed.
Definition Yi3D {F}(start head:state 64 F)lower bs tx msg fence first(Live Aux:state 64 F->Prop):=forall x y j,Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->Live x ->live_history Live head x ->Live y ->lower<=clock y ->source_work YI YU(dec_clock x)=Some j ->Aux x ->YbS start x ->YuE start x ->Ysk x msg ->Yr3 x bs tx msg fence first ->Yui x ->
(YbP(dec_clock x)y j ->Yj y msg 32=Yj x msg 32/\YuE start y/\Ysk y msg/\Yr3 y bs tx msg fence first/\Yui y) /\
(forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->eval a Yaq=Some(ValWord(w2w op)) ->~(((Ykn op \/w2n op=64) \/w2n op=92) \/Ymy a(w2n op)) ->evaluate(YA,a)=(None,u) ->Yl y=Yl u ->reached driver head YA a ->lower<=clock u ->
~YbP(dec_clock x)y j ->y=YjN(dec_clock x)u pc ->
~YeK a op ->List.In(w2n op)Yfr ->YuE start y/\Ysk y msg/\Yr3 y bs tx msg fence first/\Yui y).
End Q0Y.
Module QcLA.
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
Import Qjt QbYS QbXd QbXg QbYP Qbur Qbut Qbuu Qbra QDc Qbuz Qbux QbZ3 QbXR QbYO QbkR Qbv2 Qbv3 QbXf Qtv QbhV QbhX Qee QCu QHf Qbha QiA Qcs QY QT Qa2 Qkd Qan QaJ QZ QfQ QaF QbK Qaj Qco QaU Qqv QaN QQ Qa6 QbO Qab Qai Qao QJ QaV Qac Qby Qkk Qaa QN Qaq QdC SiteTracker QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Theorem Yi3E input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped start ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YjO s bs tx msg fence first ev ->
(forall h mid,reached main start opcode h ->Yl h=Yl s ->caller_path emit_mark YgTz mid opcode h ->forall b len,Yev s ev b len ->forall p,YB b len p ->memory mid p=memory s p) ->forall h site args x,reached main start opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "htab_set")args ->Ygg x/\YgRd s x ev tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log HeapKeep.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycu s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
intros h site args x Hit Eq At Here.
destruct(YaN _ _ _(proj1 B))as((Fr&_) &_).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
assert(Msg:w2n msg+176<=w2n hp)by lia.
assert(Tx:w2n tx+72<=w2n hp)by lia.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
refine(YgU4 h x site args(fun u=>Ygg u/\YgRd s u ev tx msg)Mh
_ _ _ At Here).
- intros u v Data Dom Be(Range&Pre).
split;[apply(Yb28 u v);[now rewrite(f_equal snd Data:globals v=globals u)|exact Range]|].
exact(YgRe s u v ev tx msg Data Dom Be Pre).
- intros mid Path.
pose proof(YJN input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path)as Prefix.
split.
{ destruct(proj1(proj1(Prefix _(or_introl(or_introl eq_refl)))))as(top&_&_&_&Hp&Al&Max&BT' &TF' &FM' &MF' &FH' &_).
exists top;split;[exact Hp|split;[change(2701132496<=w2n bs)in Floor;unfold sourceBase;lia|exact(conj Max Al)]]. }
split;[exact(proj1(proj2(Prefix _(or_introl(or_introl eq_refl)))))|].
intros tab Pub p Cell.
destruct(YgRm s ev rec l hp tab p Packet Fr Ptr Slot Pub Cell)as[Watch|(base' &len&Seg&Word)].
+exact(proj2(proj2(Prefix p Watch))).
+exact(HeapKeep h mid Hit Eq Path base' len Seg p Word).
- intros q u argv body ls rt z v Trail Name En Call(_&Pre).
pose proof(YJN input ctxt initial k main start h u s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YCO h u q argv Trail Name))as Prefix.
pose proof(YFZ s u ev l Slot(fun p Watch=>proj2(proj2(Prefix p(or_introl Watch)))))as Header.
pose proof(YgR9 s ev rec bs tx msg fence first hp Fr Packet Log Ptr Hi Msg Tx)as Seed.
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
exact(YgRf input ctxt initial k s h u z hp ev rec bs pl rows n bo arr tx log builder msg fence first q argv body ls rt v
D(Yn _ _ _ _ _ _ Sys Hit)Fr Eh Ptr Msg Tx Packet Seed Header(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor)
(proj1(Prefix _(or_introl(or_introl eq_refl))))Trail Name En Call Pre).
Qed.
Theorem Yi3F input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped start ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YjO s bs tx msg fence first ev ->forall h t r,reached main start opcode h ->Yl h=Yl s ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->Yad h ev ->Yad t ev.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log.
assert(Write:forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->List.In f YMx ->lreach opcode h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->forall p,w2n ev<=w2n p ->memory z p=memory x p).
{ refine(Yh8Q input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Floor Order Time Init Journal _).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound p Above.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycu s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaN _ _ _(proj1 B))as((Fr&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
destruct Name as[<-|[<-|[]]].
- pose proof(YJN input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YCO h x site args At Here))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YFZ s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
exact(YgV7 input ctxt initial k s h x z ev rec bs pl rows n bo arr tx log builder msg fence first site args body ls rt v
D(Yn _ _ _ _ _ _ Sys Hit)Fr Eh Packet Header(proj1(Prefix _(or_introl(or_introl eq_refl))))At Here En Call p Above).
- destruct(Yi3E input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log(fun h' mid H E Path=>Y0g input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YgU7 s h x z ev rec tail bs tx msg fence first hp site args body ls rt v
Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call)as(_&_&Keep).
exact(Keep p Above).
}
intros h t r Hit Eq Run Flow Bound.
destruct(YaN _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1(proj1(proj1(proj1(proj1(proj2 B))))))).
assert(GL:call_global_check(strlit "frame_mem_ptr")(preserves_key(strlit "frame_mem_ptr")22)opcode=true)by(vm_compute;reflexivity).
pose proof(YbI _ _(Ybx(strlit "frame_mem_ptr")22)_ GL h t r(proj1(path_mapped _ _ _ _ M Hit))Run)as Keep.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Cells:forall off,List.In off[24;32;40] ->Yj t ev off=Yj h ev off).
{ intros off I.
assert(Small:off<=40)by(cbn in I;intuition lia).
assert(Off:w2n(ev+n2w off)%w=w2n ev+off)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
refine(Ygpo h t ev r lower(ev+n2w off)%w(path_mapped _ _ _ _ M Hit)Eh Fr _ ltac:(lia)_ Run Flow Bound).
- intros i J E;apply(f_equal w2n)in E;cbn in I,J;rewrite Off,Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros site f args x body ls rt v z Name At Here En Call L.
exact(Write h site f args x body ls rt v z Hit Eq Name At Here En Call L(ev+n2w off)%w ltac:(lia)). }
unfold Yad,Yaa;unfold Yj in Cells.
rewrite Keep,(Cells 24 ltac:(cbn;auto)),(Cells 32 ltac:(cbn;auto)),(Cells 40 ltac:(cbn;auto));auto.
Qed.
Theorem Yi3G input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped start ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YjO s bs tx msg fence first ev ->Yad s ev ->
(forall h site args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "emit_transfer_log")args ->rj_inv s ev rec tail l bs tx msg fence first x ->QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->rj_inv s ev rec tail l bs tx msg fence first z) ->forall t,evaluate(YA,s)=(None,t) ->rj_inv s ev rec tail l bs tx msg fence first t/\Yad t ev.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log Buf Emit t Call.
pose proof(proj1 B)as N.
refine(YhFC main start s t root stack ev rec tail l bs tx msg fence first Site Fetch(path_mapped _ _ _ _ M Site)N _ Call).
intros h y r Hit Eq Run Flow.
pose proof(YaO _ _ _ _ Hit)as Tick;rewrite Run in Tick;cbn[snd]in Tick.
assert(Low:lower<=clock y)by exact(N.le_trans _ _ _ Time Tick).
split.
2:{ refine(Yi3F input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log h y r Hit Eq Run Flow Low _).
change(Yad(Yl h)ev);rewrite Eq;exact Buf. }
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(J:rj_inv s ev rec tail l bs tx msg fence first y).
{ refine(YhFD h y s root stack ev rec tail l bs tx msg fence first r lower Mh N _(Yjq s h s root stack ev rec tail l bs tx msg fence first N Eq(proj1(proj2 B)))Run Flow Low).
intros site f args x body ls rt v z Name At Here Ix En Body Bound.
pose proof(YhFN input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys U P M Site Fetch B Loc Floor Order Time Init Journal
h site f args x body ls rt v z Hit Eq)as Q.
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
1-4:exact(Q ltac:(cbn[Qbux.YhFK map In];auto)At Here En Body Bound Ix).
- exact(Emit h site args x body ls rt v z Hit Eq At Here Ix En Body Bound).
- assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1(proj1(proj1(proj2(proj2 B)))))).
exact(YhFA s h x z root stack ev rec tail l bs tx msg fence first site args body ls rt v Mh Eh N Ix At Here En Body). }
destruct J as(X&C&Obs);split;[exact X|split;[exact C|]].
intros addr H;rewrite(Obs addr H);symmetry;exact(f_equal(fun x=>memory x addr)Eq).
Qed.
Theorem Yi3H input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped start ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YjO s bs tx msg fence first ev ->Yad s ev ->YTR s ev tail ->forall t,evaluate(YA,s)=(None,t) ->rj_inv s ev rec tail l bs tx msg fence first t/\Yad t ev.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log Buf Apart t Call.
pose proof(proj1 B)as N.
refine(Yi3G input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log Buf _ t Call).
intros h site args x body ls rt v z Hit Eq At Here J En Run Bound.
pose proof(Ygun input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YCO h x site args At Here))as Rel.
pose proof(Ygpb input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b site args lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal At Here)as Prefix.
pose proof(proj1(proj1(proj2 B)))as X.
pose proof(YFZ s x ev l(proj2(proj2(proj2 X))) (fun p W=>proj2(Prefix p W)))as Header.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Into.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Hit)(Yac _ _ _ _ At))as Mx.
destruct En as(vs&_&L&_).
assert(Fn:FLOOKUP Yh(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yi guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
assert(Map:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YR _ _ _ D)).
exact(YhFQ input ctxt initial k y z s root stack ev rec tail l bs tx msg fence first v
D Map(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))N(Yjq x y s root stack ev rec tail l bs tx msg fence first N eq_refl J)
(YhFR s y root stack ev rec tail l bs tx msg fence first N(proj1(proj2 X))
(Yjq x y s root stack ev rec tail l bs tx msg fence first N eq_refl J)Log Apart(Yqg s x y _ _ _ _ _ Rel(YvM x y _ _ _ _ _ eq_refl))Header)Run).
Qed.
End QcLA.
Module QjB.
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
Import Qjt QbYS QbXd QbXg QbYP Qbur Qbut Qbuu Qbra QDc Qbuz Qbux QbZ3 QbXR QbYO QbkR Qbv2 Qbv3 QbXf Qtv QbhV QbhX Qee QCu QHf Qbha QiA Qcs QY QT Qa2 Qkd Qan QaJ QZ QfQ QaF QbK Qaj Qco QaU Qqv QaN QQ Qa6 QbO Qab Qai Qao QJ QaV Qac Qby Qkk Qaa QN Qaq QdC SiteTracker QG.
Import SourceSemantics.
Import QcLA Qwo QbEN QjX Qj2 Qaj QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Definition Yu3(s:state 64 HostMemory.HostMemory)(ev rec:word 64):=exists root stack tail l bs pl rows n bo arr tx log builder msg fence first a b,Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s/\
YcB bs tx msg fence first s ev/\
Ybv s bs pl rows n bo arr tx log builder msg fence first/\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
YjO s bs tx msg fence first ev/\YTR s ev tail.
Theorem Yi3I input ctxt s0 k s t ev rec lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->evaluate(YA,s)=(None,t) ->lower<=clock t ->Yu3 s ev rec ->Yad s ev ->qbb s ev rec t.
Proof.
intros D start U P Site Fetch Run Time(root&stack&tail&l&bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&a&b&B0&Loc&Init&Journal&Log&Apart)Pb.
pose proof(proj1 Init)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YON input ctxt s0 k s D Site)as(block&B&Floor).
rewrite Bs in B;injection B as<-.
pose proof(Yfw input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Cut:lower<=clock(snd(evaluate(YA,s))))by(rewrite Run;exact Time).
destruct(Yi3H input ctxt s0 k YA s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Site U P Ms(reached_root _ _)Fetch B0 Loc Order Floor Cut Init Journal Log Pb Apart t Run)as(((X&_) &_&Obs) &Bt).
exact(conj(conj X Obs)Bt).
Qed.
End QjB.
Module QcLB.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QT QYF Qax QQ QbRP Qao QJ Qk7 QN QAs QEs QbRO.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Import Qab QU QHu ReachKey QXY QjI Qpg QK6 QbRN Qsi Qah Qac Qap Qad Qaa Qaf.
End QcLB.
Module QcLC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcQ QTS QHu Qar QT QU QYF Q5g QEB Qbc Qax Qap QAU QgB Q8w Qbj Qbw QG6 QQ Qfq QE1 Q2z Q8g QbGX Q8L Qao QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbcS Qbm Qab Qaa Qaf QjI QK6 Qah QcLB QbF2 QbcR.
Lemma Yi3J(g x:S)val ev:mapped g ->YdGm g ev val ->FLOOKUP(locals g)(strlit "dl")=Some val ->
(forall key fee,val=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key) ->reached YTv g delegated_warm x ->exists key,Ya x(strlit "code_address")key.
Proof.
intros M Priced Dl Project At.
destruct(Ya2 _ _ _ _ At)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|].
unfold YTv in Edge;inversion Edge;subst;try rename u into g.
match goal with Eq:eval _ _=Some(ValWord _) |- _=>cbn[eval]in Eq;rewrite Dl in Eq;destruct Priced as[(other& ->)|(key&fee&R&Rel)];
[injection Eq as<-|pose proof(Project key fee R)as Word;rewrite R in Eq;injection Eq as<-]end.
- change(reached panLang.Skip g delegated_warm x)in Tail.
destruct(Ya2 _ _ _ _ Tail)as[(Bad&_)|(? & ? &Impossible&_)];[discriminate Bad|inversion Impossible].
- change(reached(Seq delegation_charge delegated_warm)g delegated_warm x)in Tail.
destruct(charge_site g x delegated_warm M Tail eq_refl)as(_&Run).
destruct(Yc5 g x None _ _ Run)as(b&ls&sh&ret&u&_&_&_&Loc).
exists key;unfold Ya;rewrite Loc;exact Word.
Qed.
Lemma Yi3K op(mid x:S)val ev:
(op=244 \/op=250) ->mapped mid ->YdGm mid ev val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->reached(after_price(YdGu op))mid delegated_warm x ->exists key,Ya x(strlit "code_address")key.
Proof.
intros Op M Placed Dl At.
destruct(Ya2 _ _ _ _ At)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in*end.
destruct(Ya2 _ _ _ _ Tail)as[(Bad&_)|(q&u&E&R)];[discriminate Bad|].
inversion E;subst.
- refine(Yi3J g x val ev M(YVt mid g ev val eq_refl Placed)Dl _ R).
intros key fee Eq;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,Eq in H;injection H as<- end;apply YaS.
- match goal with Run:evaluate(YTv,g)=(None,u)|-_=>pose proof(YQ _ _ _ _ Run(M:mapped g))as Mu end.
destruct(YgcH _ _ _ _(proj1(proj2(YgcI op Op)))Mu R eq_refl)as(Bad&_).
destruct Op as[->| ->];discriminate Bad.
Qed.
End QcLC.
Module QcLD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import Qaz QT QN QQ Qap QaI Qau Qad Qsc Qss.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Import QVD QjX QbNM QFy Qa2 Qkx QajA QkC Qkp QxU.
Local Abbreviation gc:=(Yi guestFn_get_code).
Lemma Yi3L {F}(x z:state 64 F)r:panSem.code x=Yh ->evaluate(gc,x)=(r,z) ->forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k.
Proof.
intros C Run k I;cbn[frame_keys map List.In]in I.
repeat destruct I as[<-|I];try match goal with|- FLOOKUP _ ?k=_=>exact(YbI k _(Ybx k 16)(gc)ltac:(vm_compute;reflexivity)x z r C Run)end.
all:contradiction.
Qed.
Theorem Yi3M {F}(s t o:state 64 F)ev rec ret bs pl rows n bo arr tx log builder msg fence first:let buf:=YE bs in
Yao s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->evaluate(gc,s)=(Some(panSem.Return ret),t) ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->qbb o ev rec t.
Proof.
intros buf RM Lo Hi M B Run Fe Gap(Banks&Buffer).
destruct(YeX s ev rec(proj1 Banks))as(sp&_&L&H).
refine(YCh o s t ev rec Fe Gap(Yi3L s t _(proj1 M)Run)_ Banks Buffer).
intros a A;apply(Ydds s t bs pl rows n bo arr tx log builder msg fence first ret RM Lo Hi M B Run).
change(scratchStart<=w2n a);lia.
Qed.
Lemma Yi3N:Yqq gc.
Proof. unfold Yqq,YbL7;intros k I;cbn[YIz map List.In]in I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma Yi3O:complete_pairs gc=true.
Proof. vm_compute;reflexivity. Qed.
End QcLD.
Module Quu.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import Qaz QT QN QQ Qap QaI Qau Qad Qsc Qss.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Import QVD QjX QbNM QFy Qa2 Qkx QajA QkC Qkp QxU.
Import SourceSemantics.
Import QcLD QrR Qsi QG Qai Qan QeI Qa6 QU QgB Qaj Qab Qaa QJ Qjt Qac Qgl Qjh QbS QbXi Qam QbHQ QgG QG6.
Import QbXp QXZ Qaj4 Qah.
Lemma Yfp {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yl y=Yl x ->YdR x bs pl rows n bo arr tx log builder msg fence first ->YdR y bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros E H;exact(Yis x y _ _ _ _ _ _ _ _ _ _ _ _ H(f_equal(@Yy _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)).
Qed.
Theorem Yi3P input ctxt s0 k ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_ext_code_of)ex ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->YdR ex bs pl rows n bo arr tx log builder msg fence first ->Yak bs tx ->Ya ex(strlit "addr")target ->Yd6 ex bs tx target ->evaluate(Yi guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->YdR ef bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Time Sponge Ready Order Addr Target Run.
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
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Yfp ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ready)as(Rm&Cache&Idx).
pose proof(Y92 input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(Qaa.Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge Rm Cache Idx Order eq_refl(YCV ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as ReadyZ.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
pose proof(Yfp z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl ReadyZ)as I1.
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Yfp last1 ef _ _ _ _ _ _ _ _ _ _ _ _ Ft1).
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
pose proof(Yfp u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl I1)as(RM2&C2&I2).
assert(In2f:reached(Yi guestFn_ext_code_of)ex(Yi guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YOE input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
destruct(Ydc2 en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as(Rz&Cz).
pose proof(Yddg en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 I2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Iz.
apply(Yfp last2 last1 _ _ _ _ _ _ _ _ _ _ _ _ Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
apply(Yfp u2 last2 _ _ _ _ _ _ _ _ _ _ _ _(YjL _ _ _ _ Tail2)).
exact(Yfp z2 u2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(conj Rz(conj Cz Iz))).
Qed.
End Quu.
Module Q7x.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import Qaz QT QN QQ Qap QaI Qau Qad Qsc Qss.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Import QVD QjX QbNM QFy Qa2 Qkx QajA QkC Qkp QxU.
Import SourceSemantics.
Import QcLD QrR Qsi QG Qai Qan QeI Qa6 QU QgB Qaj Qab Qaa QJ Qjt Qac Qgl Qjh QbS QbXi Qam QbHQ QgG QG6.
Import QY QZ.
Theorem Yi3Q input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_ext_code_of)ex ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec ex ->Yao ex bs pl rows n bo arr tx log builder msg fence first ->YbZ ex bs tx ->Yak bs tx ->Ya ex(strlit "addr")target ->Yd6 ex bs tx target ->evaluate(Yi guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->qbb o ev rec ef/\Yj ef ev 112=Yj ex ev 112.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run.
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
pose proof(Yg6 o ex en ev rec eq_refl Ix)as Ien.
destruct(YeX en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
assert(Idxen:YbZ en bs tx)by exact(YdO ex en _ _ eq_refl Idx).
assert(Key:Yd6 en bs tx target)by(exact(YCV ex en _ _ _ Target eq_refl eq_refl eq_refl)).
destruct(Yf5 en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yao en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycm ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(Yfzg input ctxt s0 k en z o ev rec v1 sp lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)Fe Gap RMen target Kp Kaddr Spen SpLo SpRec Ien)as Iz.
pose proof(proj1(YgRv input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)Sponge target Kp Kb Kaddr RMen))as RMz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
pose proof(Yg6 o z u1 ev rec eq_refl Iz)as I1.
assert(RM1:Yao u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycm z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
pose proof Fe as(Floor&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(High:w2n(ev+n2w 112)%w=w2n ev+112)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ptr:Yj z ev 112=Yj ex ev 112).
{ exact(Y3i input ctxt s0 k en z v1(ev+n2w 112)%w sp lower bs pl rows n bo arr tx log builder msg fence first D(Qaa.Yn _ _ _ _ _ _ At In)RMen target Kp Kaddr Spen ltac:(lia)ltac:(lia)U P Body ltac:(lia)). }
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
pose proof(Yg6 o u1 en2 ev rec eq_refl I1)as Ien2.
assert(RM2:Yao en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycm u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(In2f:reached(Yi guestFn_ext_code_of)ex(Yi guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YOE input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(Yi3M en2 z2 o ev rec v2 bs pl rows n bo arr tx log builder msg fence first RM2(proj1 Order)(proj2 Order)Me2 Sk Body2 Fe Gap Ien2)as Iz2.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
split.
2:{ unfold Yj;rewrite(f_equal memory Ft1:memory ef=memory last1),(f_equal memory Ft2:memory last1=memory last2),
(f_equal memory(YjL _ _ _ _ Tail2):memory last2=memory u2).
exact(eq_trans(Ydds en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2(proj1 Order)(proj2 Order)Me2 Sk Body2(ev+n2w 112)%w ltac:(change(w2n Yz)with scratchStart;lia))Ptr). }
apply(Yg6 o last1 ef ev rec Ft1).
apply(Yg6 o last2 last1 ev rec Ft2).
exact(Yg6 o u2 last2 ev rec(YjL _ _ _ _ Tail2)(Yg6 o z2 u2 ev rec eq_refl Iz2)).
Qed.
Theorem Yi3R input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_ext_code_of)ex ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec ex ->Yao ex bs pl rows n bo arr tx log builder msg fence first ->YbZ ex bs tx ->Yak bs tx ->Ya ex(strlit "addr")target ->Yd6 ex bs tx target ->evaluate(Yi guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->qbb o ev rec ef.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run.
exact(proj1(Yi3Q input ctxt s0 k ex ef v lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run)).
Qed.
End Q7x.
Module Q88.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import Qaz QT QN QQ Qap QaI Qau Qad Qsc Qss.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Import QVD QjX QbNM QFy Qa2 Qkx QajA QkC Qkp QxU.
Import SourceSemantics.
Import QcLD QrR Qsi QG Qai Qan QeI Qa6 QU QgB Qaj Qab Qaa QJ Qjt Qac Qgl Qjh QbS QbXi Qam QbHQ QgG QG6.
Import Q7x Q55 QpP Qbo Qae QEB Qnm QqJ QaU Qah.
Local Abbreviation ec:=(Yi guestFn_ext_code_of).
Lemma Yi3S:Yqq ec.
Proof. unfold Yqq,YbL7;intros k I;cbn[YIz map List.In]in I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma Yi3T:complete_pairs ec=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi3U {F}:@YDO F YiW.
Proof.
apply(YAt YoO(@YhT F)).
vm_compute;reflexivity.
Qed.
Lemma Yi3V {F}(x y o:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->fresh_step x y ->rjbL o ev rec x ->rjbL o ev rec y.
Proof.
intros Fe Gap(hp&stop&HF&G&Hi) (Banks&Buffer&fp0&fp&sp& (Hp&Fp&Sp) &L&H&A&B&C&Al&Af&As0).
pose proof(table_heap_before _ _ _ _ HF)as Hb;unfold Yo in Hb;rewrite Hp in Hb;injection Hb as<-.
assert(Keys:forall k,List.In k frame_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k).
{ intros k I;apply G;cbn[frame_keys map List.In]in I;repeat destruct I as[<-|I];try discriminate 1;contradiction. }
destruct(YeX x ev rec(proj1 Banks))as(ptr&_&Lo&Hr).
destruct(YCh o x y ev rec Fe Gap Keys(fun a Ha=>Hi a ltac:(lia))Banks Buffer)as(W&Buf).
split;[exact W|split;[exact Buf|]].
exists stop,fp,sp;split.
- split;[exact(table_heap_after _ _ _ _ HF)|];rewrite(G(strlit "frame_mem_ptr"))by discriminate 1;rewrite(G(strlit "scratch_ptr"))by discriminate 1;auto.
- pose proof(table_heap_span _ _ _ _ HF)as Span;change(w2n Yz)with scratchStart in Span.
unfold Ybz;split;[lia|split;[lia|exact(conj A(conj B(conj C(conj(table_heap_aligned _ _ _ _ HF)(conj Af As0)))))]].
Qed.
Import QY QZ.
Theorem Yi3W input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(YiW)ex ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->rjbL o ev rec ex ->Yao ex bs pl rows n bo arr tx log builder msg fence first ->YbZ ex bs tx ->Yak bs tx ->Ya ex(strlit "addr")target ->Yd6 ex bs tx target ->evaluate(YiW,ex)=(Some(panSem.Return v),ef) ->rjbL o ev rec ef/\Yj ef ev 112=Yj ex ev 112.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
set(Q:=fun y:state 64 HostMemory.HostMemory=>rjbL o ev rec y/\Yj y ev 112=Yj ex ev 112).
refine(Y13 ex ef v Q Mx Run _(fun x X=>proj2(proj2(proj1 X)))_ _).
- intros x y E _ _(H&Slot);split;[exact(rjbL_data o x y ev rec E H)|].
unfold Yj;rewrite(f_equal(@fst _ _)E:memory y=memory x);exact Slot.
- intros x y Fresh(H&Slot);split;[exact(Yi3V x y o ev rec Fe Gap Fresh H)|].
destruct Fresh as(_&_&_&_&Hi).
rewrite<-Slot;unfold Yj;apply Hi.
pose proof Fe as(Base&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros b ls rt val z Enter Body.
pose proof Enter as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(In:reached YiW ex ec en).
{ eapply reached_child;[exact(reached_root _ _)|eapply bound_run;exact Enter]. }
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run Body)as Tz.
pose proof(Qaa.Yn _ _ _ _ _ _ At In)as Re.
destruct(Yi3Q input ctxt s0 k en z val lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P ltac:(lia)Sponge Fe Gap(Ypi o ex en ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix))))
(Ycm ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
(YdO ex en _ _ eq_refl Idx)Order eq_refl(YCV ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as((W&Buf) &Slot).
split;[|exact Slot].
exact(conj W(conj Buf(YgBZ input ctxt s0 k lower en z ec _ D U P Re Yi3S Yi3T Body Logic.I ltac:(lia)(proj2(proj2 Ix))))).
Qed.
End Q88.
Module QQY.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import Qaz QT QN QQ Qap QaI Qau Qad Qsc Qss.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Import QVD QjX QbNM QFy Qa2 Qkx QajA QkC Qkp QxU.
Import SourceSemantics.
Import QcLD QrR Qsi QG Qai Qan QeI Qa6 QU QgB Qaj Qab Qaa QJ Qjt Qac Qgl Qjh QbS QbXi Qam QbHQ QgG QG6.
Import Q7x Q55 QpP Qbo Qae QEB Qnm QqJ QaU Qah.
Import Q88 Qbu QaJ Qbp Qao.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yi guestFn_ext_code_of).
Definition Yi3X(en:S):=exists bs pl rows n bo arr tx log builder msg fence first target,w2n YG<=w2n bs/\Yak bs tx/\
Yao en bs pl rows n bo arr tx log builder msg fence first/\
YbZ en bs tx/\Ya en(strlit "addr")target/\Yd6 en bs tx target.
Import QY.
Definition Yi3Y(o:S)ev rec(x:S):=rjbL o ev rec x/\Yj x ev 112=Yj o ev 112.
Lemma Yi3Z input ctxt s0 k lower(a u e o:S)ev rec mark body site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a body e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site f args ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x f args p ls rt ->Yi3X(set_locals ls(dec_clock x))) ->forall x p ls rt r z,reached(before_mark mark body)e site x ->rjbL o ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->rjbL o ev rec z/\Yj z ev 112=Yj x ev 112.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl.
destruct(Ysb a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Qaa.Yn _ _ _ _ _ _ Site Rp)as Re.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Re)as Men.
pose proof(rjbL_data o x en ev rec eq_refl Ix)as Ien.
destruct(Seeds x p ls rt At Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&target&Floor&Order&RM&Idx&Addr&Key).
destruct Enter as(vs&_&Found&_).
assert(C:panSem.code x=Yh)by exact(proj1 Men).
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+destruct(Yi3Q input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P Lz Floor Fe Gap(conj(proj1 Ien)(proj1(proj2 Ien)))RM Idx Order Addr Key Body)as((Bz&Pz) &Slot).
split;[|exact Slot].
exact(conj Bz(conj Pz(YgBZ input ctxt s0 k lower en z ec _ D U P Re Yi3S Yi3T Body Logic.I Lz(proj2(proj2 Ien))))).
+change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite C in Found.
exact(YhT(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Body).
- assert(Fn:FLOOKUP Yh(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiW,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+destruct(Yi3W input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P Lz Floor Fe Gap Ien RM Idx Order Addr Key Body)as(Q&Slot).
exact(conj Q Slot).
+change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yi3U en z ex C Body).
Qed.
Lemma Yi3a input ctxt s0 k lower(a u e o:S)ev rec mark body site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a body e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site f args ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x f args p ls rt ->Yi3X(set_locals ls(dec_clock x))) ->YcF(before_mark mark body)e(rjbL o ev rec)site f args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl.
exact(proj1(Yi3Z input ctxt s0 k lower a u e o ev rec mark body site f args
D U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl)).
Qed.
End QQY.
Module QcLE.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcQ QTS QHu Qar QT QU QYF Q5g QEB Qbc Qax Qap QAU QgB Q8w Qbj Qbw QG6 QQ Qfq QE1 Q2z Q8g QbGX Q8L Qao QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbcS Qbm Qab Qaa Qaf QjI QK6 Qac Qah QcLC QcLB Qam Qpg QAs QbF2 QbcR.
Import Qaj Qad Quu Qai Qan Qa6 QajV QG QbS.
Import SourceSemantics.
Import extra.
Lemma Yi3b input ctxt s0 k s t lower addr ret bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YiW s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->w2n YG<=w2n bs ->let P:=fun u=>YdR u bs pl rows n bo arr tx log builder msg fence first in
P s ->Yak bs tx ->Ya s(strlit "addr")addr ->w2n Yz<=w2n addr ->w2n addr+20<=dimword 64 ->evaluate(YiW,s)=(Some(panSem.Return ret),t) ->P t/\Ydeg t bs tx ret.
Proof.
intros D start Site U P Time Floor Ready Rs Order Arg High Fit Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
apply(Ydel s t bs pl rows n bo arr tx log builder msg fence first addr ret Ms Arg High Fit Run).
intros b ls rt val z Enter Call.
pose proof Enter as(vs&Args&Look&Tick);cbn[extra.OPT_MMAP eval]in Args;rewrite Arg in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(u:=en)in*end.
assert(Reach:reached YiW s(Yi guestFn_ext_code_of)u).
{ change YiW with(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]YdGb).
eapply reached_child;[constructor|eapply bound_run;exact Enter]. }
pose proof(Ya6 _ _ _ _ _ _ _ _ Reach Run Call)as T.
exact(Yi3P input ctxt s0 k u z val lower bs pl rows n bo arr tx log builder msg fence first addr D(Yn _ _ _ _ _ _ Site Reach)U P ltac:(lia)Floor(Yis s u _ _ _ _ _ _ _ _ _ _ _ _ Rs eq_refl eq_refl eq_refl)Order eq_refl(or_introl(conj High Fit))Call).
Qed.
End QcLE.
Module QRH.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcQ QTS QHu Qar QT QU QYF Q5g QEB Qbc Qax Qap QAU QgB Q8w Qbj Qbw QG6 QQ Qfq QE1 Q2z Q8g QbGX Q8L Qao QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbcS Qbm Qab Qaa Qaf QjI QK6 Qac Qah QcLC QcLB Qam Qpg QAs QbF2 QbcR.
Import Qaj Qad Quu Qai Qan Qa6 QajV QG QbS.
Import SourceSemantics.
Import extra.
Import QaI QQY QcLE.
Definition YNK(en:S)bs pl rows n bo arr tx log builder msg fence first:=exists key,w2n YG<=w2n bs/\Yak bs tx/\
YdR en bs pl rows n bo arr tx log builder msg fence first/\
Ya en(strlit "addr")key/\Yd6 en bs tx key.
Lemma Yi3c en bs pl rows n bo arr tx log builder msg fence first:YNK en bs pl rows n bo arr tx log builder msg fence first ->Yi3X en.
Proof.
intros(key&Low&Order& (R&_&I) &Rest).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,key.
exact(conj Low(conj Order(conj R(conj I Rest)))).
Qed.
Lemma Yi3d(x:S)bs pl rows n bo arr tx log builder msg fence first name key p ls rt:mapped x ->w2n YG<=w2n bs ->Yak bs tx ->YdR x bs pl rows n bo arr tx log builder msg fence first ->Ya x name key ->Yd6 x bs tx key ->QJ.entry_call x(strlit "ext_code_of")[Var Local name]p ls rt ->YNK(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Floor Order Ix Word Key(vs&Args&Look&_).
assert(Fc:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Word in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Fc in Look;destruct(_&&_)%bool in Look;[injection Look as _ Ls _;subst ls|discriminate Look].
exists key;refine(conj Floor(conj Order(conj _(conj eq_refl _)))).
- lazymatch goal with|-YdR ?en _ _ _ _ _ _ _ _ _ _ _ _=>exact(Yis x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)end.
- lazymatch goal with|-Yd6 ?en _ _ _=>exact(YCV x en _ _ _ Key eq_refl eq_refl eq_refl)end.
Qed.
Definition Yi3e(q:prog 64):=match q with panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "ext_code_of")|_=>false end.
Example ext_closed:forallb(YaG Yi3e Y12)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example gate_no_ext:excludes_site Yi3e Y12 YTv=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi3f op(mid x:S)val ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
(op=244 \/op=250) ->mapped mid ->YH ev ->w2n YG<=w2n bs ->Yak bs tx ->YfV mid ev rec ev bs pl rows n bo arr tx log builder msg fence first ->YdR mid bs pl rows n bo arr tx log builder msg fence first ->YdGm mid ev val ->Ydeg mid bs tx val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->reached(after_price(YdGu op))mid site x ->YN site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->YNK(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Op M Fr Floor Order Live Ix Placed Pr Dl At Here En.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(Ya2 _ _ _ _ At)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in*end.
assert(Project:forall flag key fee,val=panSem.RStruct[ValWord(n2w flag);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key).
{ intros flag key fee R;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,R in H;injection H as<- end;apply YaS. }
destruct(Ya2 _ _ _ _ Tail)as[(<- &_)|(q&u&E&R)];[discriminate Mark|].
inversion E;subst.
- pose proof(YaU _ _ ext_closed _ _ _ _(proj1(M:mapped g))gate_no_ext R)as No.
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No.
- match goal with Run:evaluate(YTv,g)=(None,u)|-_=>rename Run into Gate end.
pose proof(YQ _ _ _ _ Gate(M:mapped g))as Mu.
destruct(YgcH _ _ _ _(proj1(proj2(YgcI op Op)))Mu R Mark)as(-> & ->).
destruct(Ydes g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr(or_introl eq_refl)
(YnU mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live)
(Yis mid g _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)
(Ydeh mid g _ _ _ Pr eq_refl eq_refl eq_refl)(YVt mid g _ _ eq_refl Placed)Dl(Project 1)Gate)as(Iu& (flag&key&fee&Form&Ku) &Loc).
rewrite(Ydev op Op)in Here;destruct Here as(_& <-).
refine(Yi3d u bs pl rows n bo arr tx log builder msg fence first _ key p ls rt Mu Floor Order Iu _ Ku En).
unfold Ya;rewrite Loc;exact(Project flag key fee Form).
Qed.
End QRH.
Module QcLF.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcQ QTS QHu Qar QT QU QYF Q5g QEB Qbc Qax Qap QAU QgB Q8w Qbj Qbw QG6 QQ Qfq QE1 Q2z Q8g QbGX Q8L Qao QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbcS Qbm Qab Qaa Qaf QjI QK6 Qac Qah QcLC QcLB Qam Qpg QAs QbF2 QbcR.
Import Qaj Qad Quu Qai Qan Qa6 QajV QG QbS.
Import SourceSemantics Parameters.
Import extra.
Import QaI QQY QcLE.
Import QRH QZ Qsi QaM.
End QcLF.
Module QcLG.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcQ QTS QHu Qar QT QU QYF Q5g QEB Qbc Qax Qap QAU QgB Q8w Qbj Qbw QG6 QQ Qfq QE1 Q2z Q8g QbGX Q8L Qao QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbcS Qbm Qab Qaa Qaf QjI QK6 Qac Qah QcLC QcLB Qam Qpg QAs QbF2 QbcR.
Import Qaj Qad Quu Qai Qan Qa6 QajV QG QbS.
Import SourceSemantics Parameters.
Import extra.
Import QaI QQY QcLE.
Import QRH QZ Qsi QaM.
Import QcLF QEs Qk7 QbRQ QAU Qkh.
Definition priced_arg op(args:list(exp 64)):=match args with|[Var Local name]=>bool_decide(name=YgV op)
|_=>false end.
Lemma priced_arg_eq op args:priced_arg op args=true ->args=[Var Local(YgV op)].
Proof.
unfold priced_arg;intro H.
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
apply bool_decide_spec in H;subst;reflexivity.
Qed.
Definition Yi3g op(q:prog 64):=match q with|panLang.Call _ f _=>bool_decide(f=strlit "calculate_delegation_cost")
|panLang.DecCall _ _ f args _=>bool_decide(f=strlit "calculate_delegation_cost") &&negb(priced_arg op args)
|_=>false end.
Example price_shapes op:(op=244 \/op=250) ->forallb(YaG(Yi3g op)outside_price)(functions guestAst)=true/\
excludes_site(Yi3g op)outside_price(YdM(Yi(Yid op)))=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.
End QcLG.
Module Qrs.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcQ QTS QHu Qar QT QU QYF Q5g QEB Qbc Qax Qap QAU QgB Q8w Qbj Qbw QG6 QQ Qfq QE1 Q2z Q8g QbGX Q8L Qao QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbcS Qbm Qab Qaa Qaf QjI QK6 Qac Qah QcLC QcLB Qam Qpg QAs QbF2 QbcR.
Import Qaj Qad Quu Qai Qan Qa6 QajV QG QbS.
Import SourceSemantics Parameters.
Import extra.
Import QaI QQY QcLE.
Import QRH QZ Qsi QaM.
Import QcLF QEs Qk7 QbRQ QAU Qkh.
Definition priced_arg op(args:list(exp 64)):=match args with|[Var Local name]=>bool_decide(name=YgV op)
|_=>false end.
Lemma priced_arg_eq op args:priced_arg op args=true ->args=[Var Local(YgV op)].
Proof.
unfold priced_arg;intro H.
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
apply bool_decide_spec in H;subst;reflexivity.
Qed.
Import QcLG QpP Qbu QaJ QPe Qb0 Qau Qb5 QiK QbU QbS.
Lemma YQV f:Ydx Yh4 f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost".
Proof.
intros M A B;apply Ymj in M;cbn[Yh4 map List.In]in M.
destruct M as[<-|[<-|[<-|[<-|[]]]]];auto;contradiction.
Qed.
Definition Yf4(a:S)bs pl rows n bo arr tx log builder msg fence first:=w2n YG<=w2n bs/\Yak bs tx/\Yet a bs pl rows n bo arr tx log builder msg fence first.
End Qrs.
Module QcLH.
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
Import Qjt QIx QbYS QbYn QbXS QbXR QbXf QbhW QbhV QbhX Qee QHf QY QT Qan QaJ QfQ QaF QcLA QQ Qa6 QbO Qab Qai QJ Qaa QN QdC SiteTracker QG Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Theorem Yi3h input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped start ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YjO s bs tx msg fence first ev ->evaluate(YA,s)=(None,t) ->Yj t msg 32=Yj s msg 32.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Res Run.
assert(Packet:Ycu s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
refine(proj1(Ygpd input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal _ Run)).
intros h site f args x body ls rt v z Hit Eq Name At Here Hx Rx En Call Bound.
destruct(YaN _ _ _(proj1 B))as((Fr&_) &_).
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
assert(Msg:w2n msg+176<=w2n hp)by lia.
assert(Tx:w2n tx+72<=w2n hp)by lia.
assert(G:globals h=globals s)by exact(f_equal(@globals 64 _)Eq).
assert(Eh:YF h ev)by(unfold YF;rewrite G;exact Ev).
destruct Name as[<-|[<-|[]]].
- pose proof(YgR9 s ev rec bs tx msg fence first hp Fr Packet Res Ptr Hi Msg Tx)as Seed.
pose proof(Ygpb input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b site args lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time
Init Journal At Here)as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YFZ s x ev l Slot(fun p Watch=>proj2(Prefix p Watch)))as Header.
destruct(proj1(Prefix _(or_introl eq_refl))hp Ptr)as(top&_&_&Words).
pose proof(YgRD s x ev tx msg hp rec Fr Packet Ptr Seed Header Words)as Live.
assert(Ph:Yo h hp)by(unfold Yo;rewrite G;exact Ptr).
destruct(YgUj input ctxt initial k h x z hp ev tx msg site args body ls rt v D(Yn _ _ _ _ _ _ Sys Hit)Fr Eh Ph Hi Msg Tx At Here Hx Live En Call)as(Post&Keep).
exact(conj Post(YgG s x z tx msg Rx Keep)).
- destruct(Yi3E input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Res(fun h' mid H E Path=>Y0g input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)h site args x Hit Eq At Here)as(_&Cov&Cells).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YgU7 s h x z ev rec tail bs tx msg fence first hp site args body ls rt v
Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr Msg Tx Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call)as(Post&Keep&_).
exact(conj Post(YgG s x z tx msg Rx Keep)).
Qed.
End QcLH.
Module QcLI.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA Qb5 Qa9 Qby QaI QaR Qas QaQ Qae Q0a.
Open Scope N_scope.
Lemma Yi3i {F}(s:state 64 F)ev old msg left right:Ybg s ev old ->Ybg s ev msg ->List.Forall2(YaR s old)message_access_rows left ->List.Forall2(YaR s msg)message_access_rows right ->List.Forall2(YaR s msg)message_access_rows left.
Proof.
intros(A&B)(C&D)X Y.
assert(E:forall spec,List.In spec message_access_rows ->Yaa(memory s)old(record_offset spec)=Yaa(memory s)msg(record_offset spec)).
{ intros spec[<-|[<-|[]]];[exact(eq_trans(eq_sym A)C)|exact(eq_trans(eq_sym B)D)]. }
revert right Y E;induction X as[|spec item rest items H T IH];intros right Y E;[constructor|].
inversion Y as[|spec' other rest' others K U];subst.
destruct H as(P&Width&Stride).
pose proof(proj1 K)as V.
assert(Same:Yx item=Yx other).
{ rewrite<-(YeJe _ _ _ _ P),<-(YeJe _ _ _ _ V);exact(E spec(or_introl eq_refl)). }
constructor.
- split;[now rewrite Same|exact(conj Width Stride)].
- exact(IH _ U(fun a I=>E a(or_intror I))).
Qed.
Lemma Yi3j {F}(s:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first old f low owns:Yao s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev old ->Ybg s ev msg ->Y7 s bs tx old f low owns ->Y7 s bs tx msg fence first owns.
Proof.
intros(hp&_&_&warm&Ptr&_&_&_&Lower&Middle&Upper&End&_&_&_&_&W&_)Old New(h&os&fs&ws&H&A&Max&Fit&_&_&_&_&Bs&Ts&O&R&V&Rest).
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
exists h,os,fs,ws.
refine(conj H(conj A(conj Max(conj Fit(conj Lower(conj Middle(conj Upper(conj End(conj Bs(conj Ts(conj O(conj R(conj _ Rest))))))))))))).
exact(Yi3i s ev old msg ws warm Old New V W).
Qed.
End QcLI.
Module QcLJ.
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
Import Qee Qb5 QY Qes QaJ Qaj QjB Qrs QQ QbO Qab Qai QJ QcLH QcLI Qkk QN QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yi3k {F}(s:state 64 F)ev(msg:word 64):=
(forall l data,Yj s ev 88=panSem.Word l ->Yj s l 0=panSem.Word data ->w2n data<scratchStart ->w2n msg+176<=w2n data) /\
(forall b len,Yev s ev b len ->w2n msg+176<=w2n b).
Theorem Yi3l input ctxt s0 k(s t:S)ev rec lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->evaluate(YA,s)=(None,t) ->lower<=clock t ->Yf4 s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->YcB bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yu3 s ev rec ->Yi3k s ev msg ->Yj t msg 32=Yj s msg 32.
Proof.
intros D start U P Site Fetch Run Time(Floor&Order&Handles)Links Target Journal(root&stack&tail&l&bs0&pl0&rows0&n0&bo0&arr0&tx0&lg&tag&old&f&low&a&b&
(Nest& (X& (owns&R&Own) &Obs) & (Startup&_&Access&Old) &_) &_& (R0&Reads&Fields&Linked) &_&Res&_) (LogFloor&PacketFloor).
pose proof(proj1(proj1 Handles))as Tables.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct R0 as(_&_&_&_&_&_&_&_&_&_&_&_&Bs0&Ts0&_).
rewrite Bs in Bs0;injection Bs0 as<-.
rewrite Ts in Ts0;injection Ts0 as<-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yi3j s ev bs pl rows n bo arr tx log builder msg fence first old f low)as Change.
 
destruct(YaN _ _ _ Nest)as((Fe&Gap&_) &_).
assert(Active:xinv ev rec[]l s).
{ destruct X as(Stack& (Packet&_) &Bank&Header).
refine(conj Stack(conj(conj Packet(conj _ _))(conj Bank Header))).
- intros p r Bad;inversion Bad.
- intros tab stride Htab Hstride Small p r base len Bad;inversion Bad. }
refine(Yi3h input ctxt s0 k YA s s t rec[]ev rec[]l bs pl rows n bo arr tx log builder msg fence first a b lower
D Site U P(path_mapped _ _ _ _ M Site) (reached_root _ _)Fetch _ Target Order Floor
ltac:(rewrite Run;exact Time) (conj Tables(conj Reads(conj Fields Linked)))Journal _ Run).
- refine(conj(single_frame ev rec Fe Gap)(conj(conj Active(conj _ Obs))(conj(conj Startup(conj Tables(conj Access Links)))Handles))).
exists owns;split;[exact(Change owns Tables Old Links R)|].
intros p r In base len Rel.
destruct In as[Eq|Bad];[injection Eq as<- <-|inversion Bad].
exact(conj(proj1(Own ev rec(or_introl eq_refl)base len Rel))(PacketFloor base len Rel)).
- intros h data cap Slot Data Size Limit Low.
destruct(Res h data cap Slot Data Size Limit Low)as(_&other&Ro&Saved).
split;[exact(LogFloor h data Slot Data Low)|].
exists other;exact(conj(Change other Tables Old Links Ro)Saved).
Qed.
End QcLJ.
Module QcLK.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbKj QEy Qts Qa7 Qbi QaT QG Qaf QJ QQ QT QN Qao Qaz Qav Qaj QaI Qad QdC Qa6 QgK Qb09 QbLh Qcl QHS Qab Qaa QSL Qac Qah QbYX Qbed Qee Qmp QCC QCZ QU QaJ Qbv QeH Qag QaD.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YWs input ctxt s0 k d body en bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA d ->reached YA d body en ->Yao en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Yak bs tx/\FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) /\
w2n bs+80<=w2n log/\w2n log+YJ<=w2n tx/\
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)).
Proof.
intros D start Site Later R J.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof R as(h&old&fresh&warm&_&_&Limit&Positive&Tlo&Fence&Msg&Bound&B&T&_).
destruct dispatch_after_init_checked as(Closed&Init&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Init Bad Site)as(q&st&Q&Visit&From).
pose proof(Yc4 Yd4 _ _ _ _(proj1 M)Visit Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(Yn _ _ _ _ _ _ From Later)as Path.
destruct(YCy input ctxt s0 k st _ en bs tx D Visit Path B T Positive)as(j&Low&High&Name).
destruct journal_globals_fixed as((Stable&JK) & (Fixed&CK)).
pose proof(YP _ _(proj1 M)_ _ Visit)as Cs.
rewrite(proj2(Yal _ _ JK _ _ _ _ Cs Stable Path)),Name in J;injection J as ->.
destruct(YAU start st M(Qav.Yae _ _ _ D)Visit)as(buf&actual&stop& (_&_&Cap&_) &_).
destruct(Ylm input ctxt s0 k d _ en D Site Later)as(base&BG&K).
rewrite B in BG;injection BG as<-.
pose proof(YlR bs ltac:(lia)).
split;[split;lia|]. split;[exact K|]. split;[lia|]. split;[exact High|].
rewrite(proj2(Yal _ _ CK _ _ _ _ Cs Fixed Path));exact Cap.
Qed.
Theorem Yi3m input ctxt s0 k d en t bs pl rows n bo arr tx log builder msg fence first addr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA d ->reached YA d(Yi guestFn_modify_state_commit)en ->Ybv en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Ya en(strlit "addr")addr ->Ycv bs tx msg fence first en addr ->evaluate(Yi guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->Ybv t bs pl rows n bo arr tx log builder msg fence first/\
(forall a,scratchStart<=w2n a ->memory t a=memory en a).
Proof.
intros D start Site Path(R&Ix&Fields&Links)J Arg Key Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Path))as Me.
destruct(YWs input ctxt s0 k d _ en bs pl rows n bo arr tx log builder msg fence first
D Site Path R J)as(Order&K&Before&After&Cap).
destruct Key as[Sep|Created].
- assert(Range:YoB tx addr).
{ destruct Sep as[Low|Hi];[left;lia|now right]. }
destruct(YgUE en t bs pl rows n bo arr tx log builder msg fence first ret addr
Me R Ix Fields Links Order K Before After J Cap Arg Range Run)as(New&Index&Floor&All&High&_).
exact(conj(conj New(conj Index(conj Floor All)))High).
- destruct(Ygi5 en t bs pl rows n bo arr tx log builder msg fence first ret addr
Me R Ix Fields Links Order K Before After J Cap Arg Created Run)as(New&Index&Floor&All&_&High&_).
exact(conj(conj New(conj Index(conj Floor All)))High).
Qed.
End QcLK.
Module QcLL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbYg Qhe QKp QT QcLK QaJ QQ QJ QbLn QN Qaq QdC QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters.
Theorem Yi3n input ctxt s0 k d en t bs pl rows n bo arr tx log builder msg fence first ca ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA d ->reached YA d(Yi guestFn_destroy_storage)en ->mapped en ->Ybv en bs pl rows n bo arr tx log builder msg fence first ->Ycb en bs tx msg fence first ca ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->evaluate(Yi guestFn_destroy_storage,en)=(Some(panSem.Return ret),t) ->Ybv t bs pl rows n bo arr tx log builder msg fence first/\
Ycb t bs tx msg fence first ca/\YLu en t bs tx msg fence first/\
(forall a,scratchStart<=w2n a ->memory t a=memory en a) /\
(forall a,YB msg 176 a ->memory t a=memory en a).
Proof.
intros D start Site Path M(R&Ix&Order&Links)Key J Run.
destruct(YWs input ctxt s0 k d _ en bs pl rows n bo arr tx log builder msg fence first
D Site Path R J)as(SK&K&Before&After&Cap).
pose proof(YgUZ en t bs pl rows n bo arr tx log builder msg fence first ret
M R Ix Order Links SK K Before After J Cap Run)as Step.
destruct(Y39 en t bs pl rows n bo arr tx log builder msg fence first ret
M R Ix Order Links SK K Before After J Cap Run)as(T&I&F&A&High&Msg).
refine(conj(conj T(conj I(conj F A)))(conj _(conj Step(conj High Msg)))).
exact(Yca en t bs tx msg fence first ca(fun owns H=>proj1(proj2 Step owns H))Key).
Qed.
End QcLL.
Module QVS.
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
Import Qjh Qeb QbI QaB QT QU Qnm QaJ Qap QS1 QbEa QFy Qbp Qaj QbNM QVD QjX QrR QpP Qsi QQ QbS Qbk Qaj8 QML Qc5 Qab Qai Qaf Qao QOQ QJ Qbu Qgl Qac Qbm QgG QnS Qaa QaI QN QkC Qqq QnQ QG QaQ Qam Qaid Qaj7.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
 
Definition YGz {F} initial(s:state 64 F)tx key:=account_key_phase initial s tx key \/Ye6 s tx 8 20 key.
Lemma readable_frame {F} phase(s t:state 64 F)tx key:Yl t=Yl s ->YGz phase s tx key ->YGz phase t tx key.
Proof.
intros E[A|B];[left;exact(account_key_phase_frame phase s t tx key E A)|right;exact(YnK s t tx 8 20 key E B)].
Qed.
Theorem Yi3o {F} phase(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:let R:=fun u=>Yao u bs pl rows n bo arr tx log builder msg fence first in
R s ->YGz phase s tx key ->mapped s ->Ya s(strlit "addr")key ->evaluate(YdZ 8 "addr",s)=(None,t) ->R t/\(phase=true ->YGz false t tx key).
Proof.
intros R Tables[Old|Res]M K Run.
- destruct(account_mark_step phase s t bs pl rows n bo arr tx log builder msg fence first key Tables Old M K Run)as(Rt&Next).
split;[exact Rt|intro E;left;exact(Next E)].
- destruct(Yg9Q s t bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" 20 key(or_introl eq_refl)ltac:(cbn;lia)M Tables Res K Run)as(Rt&Next).
split;[exact Rt|intro E;right;exact Next].
Qed.
Theorem Yi3p input ctxt s0 k en result target rv addr sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_get_account_optional)en ->Yao en bs pl rows n bo arr tx log builder msg fence first ->YGz true en tx target ->Ya en(strlit "addr")target ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account_optional,en)=(Some(panSem.Return rv),result) ->lower<=clock result ->memory result addr=memory en addr.
Proof.
intros D start Visit R Phase Key Sp Cap Floor U P Run Low.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ Ms Visit)as M.
pose proof Run as Run0.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaD(YdZ 8 "addr")(YmT(Yi guestFn_get_account_optional))en result rv eq_refl Run)as(after&Mark&Tail).
pose proof(Yi3o true en after bs pl rows n bo arr tx log builder msg fence first target R Phase M Key Mark)as(Ra&Next).
pose proof(Ydc0 en after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark addr Floor)as H1.
pose proof(Yddn en after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark)as G1.
assert(Slot:List.In(strlit "scratch_ptr")Yw1)by(unfold Yw1;cbn[List.map List.In];tauto).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Yc5 en after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Key).
assert(AtTail:reached(Yi guestFn_get_account_optional)en(YmT(Yi guestFn_get_account_optional))after).
{ rewrite(proj1 installed_account_marks);exact(reached_child _ _ _ _ _ _(reached_root _ _)(seq_right_run _ _ _ _ Mark)). }
assert(Ma:mapped after)by exact(path_mapped _ _ _ _ M AtTail).
destruct(Yya _ _ after result target rv AtTail(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- rewrite<-H1;exact(f_equal(fun s=>memory s addr)Hit).
- assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
pose proof(Ycm after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(Yi3o false m z bs pl rows n bo arr tx log builder msg fence first target Rm(readable_frame false after m tx target Fm(Next eq_refl))M2 K2 Write)as(Rz&_).
pose proof(Ydc0 m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write addr Floor)as H2.
pose proof(Yddn m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write)as G2.
assert(Sz:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite G2 by exact Slot;change(FLOOKUP(globals(Yl m))(strlit "scratch_ptr")=Some(ValWord sp));rewrite Fm;change(FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp));rewrite G1 by exact Slot;exact Sp. }
assert(K3:Ya z(strlit "addr")target)by(destruct(Yc5 m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
pose proof(Ya6 _ _ _ _ _ _ _ _ Where Run0 Read)as Tl.
pose proof(YfaA input ctxt s0 k z last target v addr sp lower bs pl rows n bo arr tx log builder msg fence first D(Qaa.Yn _ _ _ _ _ _ Visit Where)Rz K3 Sz Cap Floor U P Read ltac:(lia))as Hb.
rewrite<-H1;change(memory(Yl result)addr=memory(Yl after)addr);rewrite Final,<-Fm;change(memory last addr=memory m addr);now rewrite Hb,H2.
Qed.
Theorem YIW input ctxt s0 k s t ret addr sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_get_account)s ->Yao s bs pl rows n bo arr tx log builder msg fence first ->forall key,YGz true s tx key ->Ya s(strlit "addr")key ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->memory t addr=memory s addr.
Proof.
intros D start Root R key Kp Ka Sp Cap Floor U P Run Low.
assert(C:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ C _ _ Root)as Cs.
destruct(Yd9T input ctxt s0 k s t ret D Root Run)as(args&ls&result&z&A&L&Get&HighK).
pose proof Run as Run1;rewrite Yv1 in Run1.
assert(R0:reached(Yi guestFn_get_account)s(DecCall(strlit "a")One(strlit "get_account_optional")[loc "addr"]
(Seq(If Yqz Ygj panLang.Skip)(panLang.Return(loc "a"))))s)by(rewrite<-Yv1;exact(reached_root _ _)).
destruct(YKa _ _ _ _ _ _ _ _ _ _ R0 Run1)as(vs&b&ls1&rt&v&mid&last&A1&L1&Visit&Get1&_&_&_).
rewrite A in A1;injection A1 as<-.
rewrite Cs,L in L1;injection L1 as Eb Els _;subst b ls1.
assert(Same:(Some(panSem.Return v),mid)=(Some(panSem.Return result),z))by(rewrite<-Get1,<-Get;reflexivity).
injection Same as<- <-.
set(en:=set_locals ls(dec_clock s))in*.
pose proof(Ya6 _ _ _ _ _ _ _ _ Visit Run Get)as Tz.
pose proof L as L0;destruct(Yd2 _ _ _ _ _ _ _ _ optional_decl_k L0)as(m0& -> &Lm&_).
assert(Em:m0=key).
{ cbn[extra.OPT_MMAP eval]in A;unfold Ya in Ka;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Ka;rewrite Ka in A;injection A as E;exact(eq_sym E). }
subst m0.
pose proof(readable_frame true s en tx key eq_refl Kp)as Phase.
assert(Key:Ya en(strlit "addr")key)by(unfold Ya,en;cbn[set_locals locals];exact Lm).
assert(Ren:Yao en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycm s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R).
pose proof(Qaa.Yn _ _ _ _ _ _ Root Visit)as Ven.
rewrite(HighK addr Floor).
exact(Yi3p input ctxt s0 k en mid key v addr sp lower bs pl rows n bo arr tx log builder msg fence first D Ven Ren Phase Key Sp Cap Floor U P Get ltac:(lia)).
Qed.
Theorem Yi3q input ctxt s0 k(en z o:state 64 HostMemory.HostMemory)ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_get_account)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YH ev ->w2n rec+104<=w2n ev ->Yao en bs pl rows n bo arr tx log builder msg fence first ->forall key,YGz true en tx key ->Ya en(strlit "addr")key ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->qbb o ev rec en ->qbb o ev rec z.
Proof.
intros D start At U P Run Low Fe Gap RM key Kp Ka Sp SpLo SpRec(Bs&Ps).
assert(C0:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Men.
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory en a)by(intros a A;exact(YIW input ctxt s0 k en z ret a sp lower bs pl rows n bo arr tx log builder msg fence first D At RM key Kp Ka Sp ltac:(lia)ltac:(lia)U P Run Low)).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(Ys7 en z _(proj1 Men)Run _(or_introl eq_refl)).
+exact(Ys7 en z _(proj1 Men)Run _(or_intror(or_introl eq_refl))).
+exact(Ys7 en z _(proj1 Men)Run _(or_intror(or_intror(or_introl eq_refl)))).
+exact(Ys7 en z _(proj1 Men)Run _(or_intror(or_intror(or_intror eq_refl)))).
+pose proof(YKR en z sp ret Men Sp Run)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
exact(YCh o en z ev rec Fe Gap Gk High Bs Ps).
Qed.
Definition Y6g(en:state 64 HostMemory.HostMemory):=exists bs pl rows n bo arr tx log builder msg fence first key,Yao en bs pl rows n bo arr tx log builder msg fence first/\YGz true en tx key/\Ya en(strlit "addr")key.
 
Lemma Yi3r input ctxt s0 k lower root(start' o:state 64 HostMemory.HostMemory)ev rec site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->mapped start' ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "get_account")args ->
(forall x p ls rt r z,reached root start' site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->reached QG.entry_call start(Yi guestFn_get_account)(set_locals ls(dec_clock x)) /\lower<=clock z/\
Y6g(set_locals ls(dec_clock x))) ->YcF root start'(qbb o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt r z At Enter Body)as(Re&Low& (bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka)).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(Ypi o x _ ev rec eq_refl Ix).
destruct(YeX _ ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(Yi3q input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first
D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YoO(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(YhT(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
Lemma Yi3s input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a body e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "get_account")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->Y6g(set_locals ls(dec_clock x))) ->YcF(before_mark mark body)e(rjbL o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
assert(C0:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rd))as Me.
destruct(Ysb a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
assert(GS:forall x' p' ls' rt' r' z',reached(before_mark mark body)e site x' ->QJ.entry_call x'(strlit "get_account")args p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock x'))=(r',z') ->reached QG.entry_call start(Yi guestFn_get_account)(set_locals ls'(dec_clock x')) /\lower<=clock z' /\Y6g(set_locals ls'(dec_clock x'))).
{ intros x' p' ls' rt' r' z' At' Enter' Body'.
destruct(Ysb a u e x' z' mark body site _ args p' ls' rt' r' lower Rd DRun Low At' Here Enter' Body')as(Lz' &Rp').
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rp'))as Mn'.
pose proof Enter' as(vs' &_&Look' &_).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mn')Fn Look')as Bq;subst p'.
exact(conj(Yn _ _ _ _ _ _ Site Rp')(conj Lz'(Seeds x' _ ls' rt' At' Enter'))). }
pose proof(Yi3r input ctxt s0 k lower(before_mark mark body)e o ev rec site args D U P Me Fe Gap Here GS
x _ ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl)as(Bz&Pz).
exact(conj Bz(conj Pz(YgBZ input ctxt s0 k lower _ z _ r D U P(Yn _ _ _ _ _ _ Site Rp)YgBX YgBY Body Fl Lz(proj2(proj2 Ix))))).
Qed.
End QVS.
Module QL9.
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
Import Qjh Qhe Qbef QCu Qb6 QZl QT QU Qan Qvc QbS Qai QJ Qah Qaa QN Qaq QdC QG Qae Qm5 Qee QXT QbeT QSa Qab Qbo Qac QQ QcLK Qyf QaJ QeH QVS Qbs QaA QjS Qbq Qb9 Qain Qas QaW Qbd QaQ QaH Qa9 Qcp QaI QPA QeI QY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yi3t input ctxt initial k(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let getter:=Yi guestFn_get_account in
let Tables:=fun u:S=>Ybv u bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call boot getter s ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->Tables s ->Ya s(strlit "addr")ca ->YcL bs ca ->w2n YG<=w2n bs ->evaluate(getter,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Tables t.
Proof.
intros D boot getter Tables Site U P I Addr Key Floor Call Time.
refine(YMa input ctxt initial k getter s s t ret Tables D Site(reached_root _ _)I _ _ _ _ Call).
- intros u w Frame L.
exact(Yel u w bs pl rows n bo arr tx log builder msg fence first(f_equal Yy Frame)(f_equal memaddrs Frame)(f_equal be Frame)L).
- intros u((hp&_&_&_&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_) &_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next(Live&Indexes&Ord&Links)F.
exact(Yse u w bs pl rows n bo arr tx log builder msg fence first hp next Live Indexes Ord Links F).
- intros en last rv At Fr Ad L Opt.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Call Opt)as Tl.
exact(YfvK input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first ca
D(Yn _ _ _ _ _ _ Site At)U P ltac:(lia)L Floor(Ad ca Addr)Key Opt).
Qed.
Lemma Yi3u {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:Yao s bs pl rows n bo arr tx log builder msg fence first ->YbZ s bs tx ->w2n key+27<=w2n bs+80 ->Y96 true s tx key.
Proof.
intros(hp&old&fresh&warm&H&Al&Lim&BT&Th&Fm&Msg&Top&BG&TG&Block&Tx&Warm&Group&ND&Bounds)((ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb)Low.
unfold Yo in Ha,Hb;rewrite H in Ha,Hb;injection Ha as<-;injection Hb as<-.
assert(O:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold Ybq;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_&Len&_).
assert(Carry:forall base specs items spec q,(forall r,List.In r items ->List.In r((old++fresh)++warm)) ->List.Forall2(YaR s base)specs items ->List.In spec specs ->Yan s base(record_offset spec)(Yx q) ->YaP s hp q ->Yau q=20 ->Y7t hp q key).
{ intros base specs items spec q Side Re In Slot R Width;destruct(Ybn s base specs items spec Re In)as(pr&actual&po&Eq&Sa0&_).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready&Away).
assert(Same:q=actual)by(apply(Ya8 s hp hp q actual(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sa0);congruence).
subst actual;left;rewrite Width;destruct(Away _ _ _ _ O(or_introl(conj eq_refl eq_refl)))as[Sep|Sep];change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia. }
- exists hp,a;split;[exact H|split;[exact Sa|split;[exact Ra|split;[exact Wa|]]]].
apply(Carry tx tx_rows fresh(Build_record_table 8 20 24 32)a);[intros;apply in_or_app;left;apply in_or_app;auto|exact Tx|left;reflexivity|exact Sa|exact Ra|exact Wa].
Qed.
Local Abbreviation nonce:=(Yi guestFn_increment_nonce).
Theorem Yi3v input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret sp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let Tables:=fun u:S=>Ybv u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>Ycv bs tx msg fence first u ca in
reached QG.entry_call boot YA d ->reached YA d nonce s ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n YG<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Tables t/\forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros D boot Tables Key Root Rd U P M I Addr K J Sp Floor Call Time.
assert(Phase:YGz true s tx ca).
{ pose proof(proj1(proj2 I))as Reads.
destruct(Ywn bs tx msg fence first s ca K Reads)as[[Low|High]|[Res _]].
- left;right;exact(Yi3u s bs pl rows n bo arr tx log builder msg fence first ca(proj1 I)Reads Low).
- left;left;exact(conj(proj1 Reads)High).
- right;exact Res. }
pose proof(Yn _ _ _ _ _ _ Root Rd)as Site.
assert(Read:forall g z val,reached nonce s(Yi guestFn_get_account)g ->Yl g=Yl s ->Ya g(strlit "addr")ca ->evaluate(Yi guestFn_get_account,g)=(Some(panSem.Return val),z) ->Tables z/\Key z).
{ intros g z val At E Arg Get.
pose proof(Yel s g bs pl rows n bo arr tx log builder msg fence first(f_equal Yy E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(Yn _ _ _ _ _ _ Site At)as Visit.
destruct K as[Sep|Created].
- exact(conj(Yi3t input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Sep Floor Get ltac:(lia))(or_introl Sep)).
- pose proof(Yca s g _ _ _ _ _ _(Ya4 s g _ _ _ _ _ E)Created)as Kg.
destruct(YZd input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Kg Floor Get ltac:(lia))as(New&Keep&_).
exact(conj New(or_intror(Yca g z _ _ _ _ _ _ Keep Kg))). }
unshelve epose proof(Yghg s t ret ca M Addr _ Call)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Arg&Get&At&A&Fresh&Frame&Body&End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live&Ix&Ord&Links) &Kz).
pose proof(Yse z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Ku:Key u).
{ destruct Kz as[Sep|Created];[now left|right].
exact(Yca z u _ _ _ _ _ _(fun X H=>proj1(Yxy z u _ _ _ _ _ hp top Frame X H))Created). }
pose proof(Yn _ _ _ _ _ _ Rd At)as Path.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)).
{ rewrite(dispatch_journal input ctxt initial k d _ u _ D Root Path(proj1 journal_globals_fixed)),
<-(dispatch_journal input ctxt initial k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
destruct(Yi3m input ctxt initial k d u last bs pl rows n bo arr tx log builder msg fence first ca v
D Root Path New Ju A Ku Body)as(Final&High).
split;[exact(Yel last t _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yy End)(f_equal memaddrs End)(f_equal be End)Final)|].
intros a H Fit.
rewrite(f_equal memory End:memory t=memory last),High by exact H.
rewrite(fresh_high _ _ _ _ Fresh a H),<-(f_equal memory E:memory g=memory s).
pose proof(Ya6 _ _ _ _ _ _ _ _ Visit Call Get)as Tl.
exact(YIW input ctxt initial k g z val a sp lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Site Visit)
(proj1(Yel s g _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yy E)(f_equal memaddrs E)(f_equal be E)I))ca(readable_frame true s g tx ca E Phase)Arg
ltac:(rewrite(f_equal globals E:globals g=globals s);exact Sp)Fit H U P Get ltac:(lia)).
Qed.
End QL9.
Module QcLM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qbe QY QT QbKu QbLa QbM1 QU QdI QaD QQ Qbb Qab Qac Qah Qaf QJ Qew QaI Qaa QN Qaz Qbv Qam QbM2 Qad.
Open Scope N_scope.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation set_account:= (Yi guestFn_set_account).
Local Abbreviation table_set:= (Yi guestFn_htab_set).
Local Abbreviation journal_del:= (Yi guestFn_jdel).
Local Abbreviation journal_set:= (Yi guestFn_jset).
Local Abbreviation Yus:= (Yi guestFn_sk_make).
Import SourceSemantics.
Import QbM3 Qts QeH Qag Qa7 QbKj Qav QG Qaj.
Local Opaque evaluate guestAst Yh.
Definition Yi3w {F}(en:state 64 F)(R:state 64 F->Prop)log:Prop:=FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\
(forall u,reached commit en journal_set u ->R u) /\
(forall u,reached commit en clear_storage u ->R u/\(forall z,reached clear_storage u table_set z ->R z) /\
(forall z,reached clear_storage u journal_del z ->R z)).
Example commit_journal_stable:keeps_key(strlit "journal")Ydm commit=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yi3x input ctxt s0 k en bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start commit en ->let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
Yi3w en R log ->Yfvr en R bs log.
Proof.
intros D start M Visit R(J&Writes&Clear).
pose proof(YP _ _(proj1 M)_ _ Visit)as Ce.
assert(Binding:forall body u,(body=journal_set \/body=journal_del) ->reached commit en body u ->Yfvn u log).
{ intros body u Kind At.
destruct(Yfjo start u body M(Qav.Yae _ _ _ D)Kind(Yn _ _ _ _ _ _ Visit At))as(hp&buf&_&_&_&_&Cap).
split;[|exact Cap].
rewrite(proj2(Yal _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ Ce commit_journal_stable At));exact J. }
split.
- intros u At;exact(conj(Writes u At)(Binding _ _(or_introl eq_refl)At)).
- intros u At;destruct(Clear u At)as(Ru&Setters&Deletes).
refine(conj Ru(conj Setters(conj _ _))).
+intros z Key.
destruct Ru as(h&old&fresh&warm&_&_&_&_&_&_&_&_&BG&_).
exact(Yfro input ctxt s0 k u bs D(Yn _ _ _ _ _ _ Visit At)BG _ z Key).
+intros z Del;exact(conj(Deletes z Del)(Binding _ _(or_intror eq_refl)(Yn _ _ _ _ _ _ At Del))).
Qed.
End QcLM.
Module QcLN.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbKj Qts Qb7 Qa7 Qbi QeL QaT Qc9 Qag QG Qaf QJ QQ QT QN Qaa Qao Qaz Qbv Qc4 Qdx QbBm QbBn QaD QeH Qav Qaj QaI Qad.
Open Scope N_scope.
Local Opaque evaluate.
Import QcLM QEy QgK QbM3 QbKu QKZ Qab Qah Qac.
Local Opaque Yh guestAst.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation journal_set:= (Yi guestFn_jset).
Example write_after_init:Yfc Yd4 ProofBatch0087.Qts.Y1D
ProofBatch0087.Qts.Yfjn journal_set=false.
Proof. vm_compute;reflexivity. Qed.
Theorem Yi3y input ctxt s0 k en body u bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start commit en ->
(body=journal_set \/body=clear_storage) ->reached commit en body u ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Yao u bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log/\w2n log+YJ<=w2n tx/\w2n(YE bs)+64<=w2n tx.
Proof.
intros D start Root Kind Visit J(hp&old&fresh&warm&_&_&Limit&Positive&TF&FM&MF&End&B&T&_).
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Bad:Yfc Yd4 ProofBatch0087.Qts.Y1D
ProofBatch0087.Qts.Yfjn body=false).
{ destruct Kind as[->| ->];[exact write_after_init|exact destroy_requires_initialization]. }
destruct ProofBatch0087.Qts.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfo _ _ _ Closed _ _ _ _ C Good Bad(Yn _ _ _ _ _ _ Root Visit))as(q&st&Q&Init&Path).
pose proof(Yc4 Yd4 _ _ _ _ C Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YCy input ctxt s0 k st _ u bs tx D Init Path B T Positive)as(j&Low&High&Name).
destruct journal_globals_fixed as((Stable&JK) &_).
pose proof(Yal _ _ JK _ _ _ _(YP _ _ C _ _ Init)Stable Path)as FromInit.
pose proof(Yal _ _ JK _ _ _ _(YP _ _ C _ _ Root)commit_journal_stable Visit)as FromCommit.
rewrite<-(proj2 FromCommit),(proj2 FromInit),Name in J;injection J as<-.
pose proof(YlR bs ltac:(lia));lia.
Qed.
Theorem Yi3z input ctxt s0 k en t bs pl rows n bo arr tx log builder msg fence first ret a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start commit en ->Yi3w en(fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first)log ->scratchStart<=w2n a ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->memory t a=memory en a.
Proof.
intros D start M Visit L High Run.
pose proof(path_mapped _ _ _ _ M Visit)as Map.
destruct(Yi3x input ctxt s0 k en bs pl rows n bo arr tx log builder msg fence first D M Visit L)as(Journal&Clear).
refine(YZX en t(fun st=>memory st a=memory en a)ret Map Run _ _ _ eq_refl).
- intros u v Frame Old;exact(eq_trans(f_equal(fun z:state 64 HostMemory.HostMemory=>memory z a)Frame)Old).
- intros u v _ Same _ _ Old;rewrite(f_equal fst Same:memory v=memory u);exact Old.
- intros body u v val Kind At Eval Old;rewrite<-Old.
assert(Tables:Yao u bs pl rows n bo arr tx log builder msg fence first).
{ destruct Kind as[->| ->];[exact(proj1(Journal u At))|exact(proj1(Clear u At))]. }
destruct(Yi3y input ctxt s0 k en body u bs pl rows n bo arr tx log builder msg fence first D Visit Kind At(proj1 L)Tables)as(Before&After&Buffer).
destruct Kind as[->| ->].
+destruct(Journal u At)as(_&Log&Cap).
exact(YfsO en u v bs pl rows n bo arr tx log builder msg fence first val a Map Tables Before After Log Cap At Eval High).
+exact(Yfvq u v bs pl rows n bo arr tx log builder msg fence first val a(path_mapped _ _ _ _ Map At)(Clear u At)Before After Buffer High Eval).
Qed.
End QcLN.
Module QcLO.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ QG QfX QMQ Qi3 QaM QbL Qcs QdA Qau QfR Qax Qaa QJ Qaf Qao QcU Qbj Qj1 Qav Qaj QN.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QNw QT.
Definition Yi40(p:prog 64):=match p with|DecCall k One f[Var Local addr]_=>bool_decide(k=strlit "a") &&bool_decide(f=strlit "get_account") &&bool_decide(addr=strlit "addr")
|_=>false end.
Example nonce_heap_checks:forallb(YaG Yi40 Qi3.writer_family)(functions guestAst)=true/\
forallb(YaG Yi40 Yjn)(functions guestAst)=true/\
excludes_site Yi40 Yjn Yf3=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yi41 {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yi guestFn_increment_nonce)s ->Ygg s.
Proof.
intros M Base Hit.
destruct nonce_heap_checks as(Writers&Init&First).
exact(Ydct start s Yi40(Yi guestFn_increment_nonce)M
Base Writers Init eq_refl eq_refl First eq_refl Hit).
Qed.
End QcLO.
Module QcLP.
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
Import QbH QT Qa2 QRg Qdk QQ Qg2 QJe QN.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
 
Example is_account_alive_frame_globals:call_global_check(strlit "ev")(enabled(YFr(strlit "ev")))(Yi guestFn_is_account_alive)=true/\
call_global_check(strlit "cur_cont")(enabled(YFr(strlit "cur_cont")))(Yi guestFn_is_account_alive)=true/\
call_global_check(strlit "evm_empty")(enabled(YFr(strlit "evm_empty")))(Yi guestFn_is_account_alive)=true/\
call_global_check(strlit "frame_mem_ptr")(enabled(YFr(strlit "frame_mem_ptr")))(Yi guestFn_is_account_alive)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example get_account_optional_scratch_check:arena_check Yde6(Yi guestFn_get_account_optional)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yi42 {F}(s t:state 64 F)sp v:mapped s ->YlP sp(globals s) ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return v),t) ->YlP sp(globals t).
Proof.
intros M Sp Run.
pose proof(YoE Yqn(@YsC(YlP sp)F) (@YCP(YlP sp)(YUm sp)F)Yde5 Yde3(Yde4 sp))as Env.
exact(YpQ _(YUm sp)_ Env _ get_account_optional_scratch_check s t _ M Sp Run Logic.I).
Qed.
Theorem Y5M {F}(s t:state 64 F)r:code s=Yh ->evaluate(Yi guestFn_is_account_alive,s)=(r,t) ->forall k,k=strlit "ev" \/k=strlit "cur_cont" \/k=strlit "evm_empty" \/k=strlit "frame_mem_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros C Run k K;destruct is_account_alive_frame_globals as(G1&G2&G3&G4).
destruct K as[->|[->|[->| ->]]].
- exact(YbI _ _(@YmU F _)_ G1 s t r C Run).
- exact(YbI _ _(@YmU F _)_ G2 s t r C Run).
- exact(YbI _ _(@YmU F _)_ G3 s t r C Run).
- exact(YbI _ _(@YmU F _)_ G4 s t r C Run).
Qed.
End QcLP.
Module QcLQ.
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
Import QcLP Qkp Qbe QT QxU Qss QU Qnm QaJ Qap QbEa QFy Qsc Qbp Qaj QbNM QVD QjX QrR QpP Qsi QQ QbS Qbk Qab Qai Qao QJ Qbu Qaa QXZ QaI QN Qb9P QkC QG Qam.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
Theorem Yi43 input ctxt s0 k(en z o:state 64 HostMemory.HostMemory)ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_is_account_alive)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YH ev ->w2n rec+104<=w2n ev ->Yao en bs pl rows n bo arr tx log builder msg fence first ->forall key,account_key_phase true en tx key ->Ya en(strlit "addr")key ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->qbb o ev rec en ->qbb o ev rec z.
Proof.
intros D start At0 U P Run Low Fe Gap RM key Kp Ka Sp SpLo SpRec(Bs&Ps).
assert(C0:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At0)as Men.
pose proof Men as Me;pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yi body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Ka in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yi guestFn_is_account_alive)en(Yi guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yi body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yi guestFn_get_account_optional)in Run end.
destruct(evaluate(Yi guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Ya6 _ _ _ _ _ _ _ _ At Whole B)as Tl.
pose proof(YRx en x _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl)as Rx.
pose proof(account_key_phase_frame true en x tx key eq_refl Kp)as Phase.
assert(Sy:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord sp))by exact(Yi42 x y sp _ Me Sp B).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YQ _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydq _(YbV 12)_ Check u last _(proj1 My)Rest)as Data.
assert(High:forall a,w2n rec<=w2n a ->memory last a=memory en a).
{ intros a A0;rewrite(f_equal fst Data:memory last=memory u).
exact(YfaB input ctxt s0 k x y key _ a sp lower bs pl rows n bo arr tx log builder msg fence first D(Yn _ _ _ _ _ _ At0 At)Rx Phase eq_refl Sp ltac:(lia)ltac:(lia)U P B ltac:(lia)). }
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals last)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(Y5M en _ _(proj1 Men)Whole _(or_introl eq_refl)).
+exact(Y5M en _ _(proj1 Men)Whole _(or_intror(or_introl eq_refl))).
+exact(Y5M en _ _(proj1 Men)Whole _(or_intror(or_intror(or_introl eq_refl)))).
+exact(Y5M en _ _(proj1 Men)Whole _(or_intror(or_intror(or_intror eq_refl)))).
+rewrite(f_equal snd Data:globals last=globals u);transitivity(Some(ValWord sp));[exact Sy|symmetry;exact Sp]. }
exact(Ypi o last _ ev rec eq_refl(YCh o en last ev rec Fe Gap Gk High Bs Ps)).
Qed.
Lemma Yi44:Yqq(Yi guestFn_is_account_alive).
Proof. unfold Yqq,YbL7;intros k I;cbn[YIz map List.In]in I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma Yi45:complete_pairs(Yi guestFn_is_account_alive)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi46 input ctxt s0 k lower root(start' o:state 64 HostMemory.HostMemory)ev rec site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->mapped start' ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "is_account_alive")args ->
(forall x p ls rt r z,reached root start' site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->reached QG.entry_call start(Yi guestFn_is_account_alive)(set_locals ls(dec_clock x)) /\lower<=clock z/\
ga_rt(set_locals ls(dec_clock x))) ->YcF root start'(qbb o ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U P M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt r z At Enter Body)as(Re&Low& (bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka)).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(Ypi o x _ ev rec eq_refl Ix).
destruct(YeX _ ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(Yi43 input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first
D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YoO(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(YhT(strlit "is_account_alive")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
Lemma Yi47 input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a body e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "is_account_alive")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->ga_rt(set_locals ls(dec_clock x))) ->YcF(before_mark mark body)e(rjbL o ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
assert(C0:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rd))as Me.
destruct(Ysb a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
assert(GS:forall x' p' ls' rt' r' z',reached(before_mark mark body)e site x' ->QJ.entry_call x'(strlit "is_account_alive")args p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock x'))=(r',z') ->reached QG.entry_call start(Yi guestFn_is_account_alive)(set_locals ls'(dec_clock x')) /\lower<=clock z' /\ga_rt(set_locals ls'(dec_clock x'))).
{ intros x' p' ls' rt' r' z' At' Enter' Body'.
destruct(Ysb a u e x' z' mark body site _ args p' ls' rt' r' lower Rd DRun Low At' Here Enter' Body')as(Lz' &Rp').
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rp'))as Mn'.
pose proof Enter' as(vs' &_&Look' &_).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mn')Fn Look')as Bq;subst p'.
exact(conj(Yn _ _ _ _ _ _ Site Rp')(conj Lz'(Seeds x' _ ls' rt' At' Enter'))). }
pose proof(Yi46 input ctxt s0 k lower(before_mark mark body)e o ev rec site args D U P Me Fe Gap Here GS
x _ ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl)as(Bz&Pz).
exact(conj Bz(conj Pz(YgBZ input ctxt s0 k lower _ z _ r D U P(Yn _ _ _ _ _ _ Site Rp)Yi44 Yi45 Body Fl Lz(proj2(proj2 Ix))))).
Qed.
End QcLQ.
Module QcLR.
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
Import Qjh Qeb QbI QaB QT QU Qnm Qap QS1 QbEa QFy Qbp Qaj QbNM QVD QrR QpP QQ QbS Qbk Qaj8 QML Qc5 Qab Qai Qaf Qao QOQ QJ Qgl Qac Qbm QgG QnS Qaa QaI QN QkC Qqq QnQ QG QaQ Qam Qaid Qaj7.
Import QcLQ QVS Qsi Q9f QjX QaJ SiteTracker QhC QaU Qbu.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YTy root(h:S)f(Seed:S->Prop):=forall site args x p ls rt,YN site f args ->lreach root h site x ->QJ.entry_call x f args p ls rt ->Seed(set_locals ls(dec_clock x)).
Lemma Yi48 input ctxt s0 k lower(a u h o:S)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a body h ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "get_account")args ->YTy(before_mark mark body)h(strlit "get_account")Y6g ->Yhn(before_mark mark body)h(qbb o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
destruct(Ysb a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
pose proof(Yn _ _ _ _ _ _ Site Rp)as Re.
destruct(Seeds site args x _ ls rt Here Route Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(Ypi o x _ ev rec eq_refl Ix).
destruct(YeX _ ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(Yi3q input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first
D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YoO(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(YhT(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
End QcLR.
Module QEJ.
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
Import QT Qa2 QS1 QFy QQ Qfb QcCp Qg2 Qaf QJ Qfc QJe QN Qam.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation nonce_body:=(Yi guestFn_increment_nonce).
Example nonce_keys_check:List.forallb(fun k=>call_global_check k(enabled(YFr k))nonce_copy_tail)frame_keys=true.
Proof. vm_compute;reflexivity. Qed.
Example nonce_evm_check:evm_free YeH nonce_body=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi49 {F}(s t:state 64 F)sp v:mapped s ->YlP sp(globals s) ->evaluate(nonce_body,s)=(Some(panSem.Return v),t) ->forall k,List.In k frame_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros M Sp Run k In.
assert(Shape:nonce_body=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]nonce_copy_tail)by reflexivity.
rewrite Shape in Run.
destruct(YeS _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yaj s _ _ _ _ _ _ _ _(proj1 M)Fn Lookup)as ->.
rewrite(f_equal globals Frame:globals t=globals last).
pose proof nonce_keys_check as All;rewrite List.forallb_forall in All.
rewrite(YbI _ _(@YmU F k)nonce_copy_tail(All k In)_ _ _(YP _ _(proj1 M)_ _ Post)Tail).
change(FLOOKUP(globals mid)k=FLOOKUP(globals s)k).
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]].
all:try solve[apply(Ys7(set_locals ls(dec_clock s))mid _(proj1 M)Get);auto 5].
change(YlP sp(globals s))in Sp.
unfold YlP,scratch_key in Sp;rewrite Sp;exact(YKR(set_locals ls(dec_clock s))mid sp value M Sp Get).
Qed.
End QEJ.
Module QcLS.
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
Import QL9 QdC Qee QU Qan QcLN QcLM QcLO Qcs QT QbM3 QcLR QEJ Qav QaJ Qap Qaj QbNM QaD QfX QjX QrR Qsi QQ QbS Qfb QcCp Qab QVS Qai Qao QJ Qgl Qac QhC Qaa QaI QN QkC SiteTracker QG Qaz Qae Qam.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce_body:=(Yi guestFn_increment_nonce).
Definition Yi4A(s:S):=forall en,reached nonce_body s(Yi guestFn_modify_state_commit)en ->exists bs pl rows n bo arr tx log builder msg fence first,Yi3w en(fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first)log.
Definition Yi4B(s:S):=exists bs pl rows n bo arr tx log builder msg fence first addr,Ybv s bs pl rows n bo arr tx log builder msg fence first/\
Ya s(strlit "addr")addr/\Ycv bs tx msg fence first s addr/\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs.
Definition Yi4C(s:S):=Yi4A s \/Yi4B s.
Definition Yi4D(s:S):=(Y6g s/\Yi4A s) \/Yi4B s.
Theorem Yi4E input ctxt s0 k(d s t o:S)ev rec ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA d ->reached YA d nonce_body s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YH ev ->w2n rec+104<=w2n ev ->Yi4D s ->qbb o ev rec s ->qbb o ev rec t.
Proof.
intros D start Site Rd U P Run Low Fr Gap Seed I.
pose proof(Yn _ _ _ _ _ _ Site Rd)as Visit.
destruct Seed as[Seed|Indexed].
2:{ destruct Indexed as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&Tables&Addr&Key&J&Floor).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YeX s ev rec(proj1(proj1 I)))as(sp&Sp&Bound&Cap).
destruct(Yi3v input ctxt s0 k d s t key lower bs pl rows n bo arr tx log builder msg fence first ret sp
D Site Rd U P Ms Tables Addr Key J Sp Floor Run Low)as(_&High).
refine(YCh o s t ev rec Fr Gap(Yi49 s t sp ret Ms Sp Run)_(proj1 I)(proj2 I)).
intros a Hi;exact(High a ltac:(lia)ltac:(lia)). }
destruct Seed as((bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Phase&Addr) &Sites).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(Qav.Yae _ _ _ D)as Base.
pose proof(Yi41 start s Map Base Visit)as Init.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YeX s ev rec(proj1(proj1 I)))as(sp&Sp&Floor&Cap).
refine(YCh o s t ev rec Fr Gap(Yi49 s t sp ret Ms Sp Run)_(proj1 I)(proj2 I)).
set(H:=fun x:S=>forall a,w2n rec<=w2n a ->memory x a=memory s a).
refine(Yhjl s t ret(fun x=>H x/\Ygg x)H Ms(conj(fun a _=>eq_refl)Init)_ _ _ _ _ _ Run).
- intros u v E A;change(H(Yl v) /\Ygg(Yl v));rewrite E;exact A.
- intros u v E A;change(H(Yl v));rewrite E;exact A.
- intros en last v At Frame Arg(Old&Heap)Get.
pose proof(Yn _ _ _ _ _ _ Visit At)as Root.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Get)as Time.
split.
+intros a Hi;rewrite<-(Old a Hi).
exact(YIW input ctxt s0 k en last v a sp lower bs pl rows n bo arr tx log builder msg fence first
D Root(Ycm s en _ _ _ _ _ _ _ _ _ _ _ _ Frame RM)key(readable_frame true s en tx key Frame Phase)(Arg key Addr)ltac:(rewrite(f_equal globals Frame:globals en=globals s);exact Sp)ltac:(lia)ltac:(lia)U P Get ltac:(lia)).
+exact(Ywf QG.entry_call start 0(proj1 Map)Base(Yvw start Map Base)(Yi guestFn_get_account,en)Root eq_refl _ _ Get
Logic.I(N.le_0_l _)Heap).
- intros pre At(_&hp&Ptr&_&Hi&Al);exists hp;exact(conj Ptr(conj Al Hi)).
- intros pre updated hp next At(Old&h&Ptr&Lo&_) [Before After Al Span _ _ _ _ _]Keys Keep.
split.
+intros a Hi;rewrite(Keep a ltac:(lia));exact(Old a Hi).
+unfold Yo in Before;rewrite Ptr in Before;injection Before as<-.
exists next;split;[exact After|split;[exact(N.le_trans _ _ _ Lo(proj1 Span))|exact(conj(proj2 Span)Al)]].
- intros en last v At Arg(Old&_)Edit a Hi.
destruct(Sites en At)as(b&p&r&count&out&ar&tr&l&bu&m&f&fst&Layout).
rewrite<-(Old a Hi).
exact(Yi3z input ctxt s0 k en last b p r count out ar tr l bu m f fst v a D Map(Yn _ _ _ _ _ _ Visit At)Layout ltac:(lia)Edit).
Qed.
Lemma Yi4F input ctxt s0 k lower(a u h o:S)ev rec body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a body h ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "increment_nonce")args ->YTy(body)h(strlit "increment_nonce")Yi4D ->Yhn(body)h(qbb o ev rec)site(strlit "increment_nonce")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Rd At)(YNA x site _ args p ls rt Here Enter))as Rp.
pose proof(Ya6 _ _ _ _ _ _ _ _ Rp DRun Body)as Bound.
assert(Low:lower<=clock z)by lia.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yh(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yi guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
- exact(Yi4E input ctxt s0 k a _ z o ev rec rv lower D Site Rp U P Body Low Fe Gap(Seeds site args x _ ls rt Here Route Enter)(Ypi o x _ ev rec eq_refl Ix)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjE(Yi guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)nonce_evm_check _ _ Body ex eq_refl).
Qed.
End QcLS.
Module QcLT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbeY Qbes QkY QY QT QU Qa0 Qaf QJ Qac Qaa QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yi4G(s:S)ca body(u v:S):Prop:=reached Ygi s body u/\Ya u(strlit "addr")ca/\
exists ret,evaluate(body,u)=(Some(panSem.Return ret),v).
Definition Yi4H(s:S)ca z:Prop:=exists a b c d e f,Yl a=Yl s/\Yi4G s ca(Yi guestFn_destroy_storage)a b/\
Yl c=Yl b/\Yi4G s ca(Yi guestFn_mark_account_created)c d/\
Yl e=Yl d/\Yi4G s ca(Yi guestFn_increment_nonce)e f/\
Yl z=Yl f.
Theorem Yi4I(s z:S)m ca:code s=Yh ->Ya s(strlit "cm")m ->Ya s(strlit "kind")(n2w 2) ->Yj s m 32=panSem.Word ca ->evaluate(Ygi,s)=(None,z) ->Yi4H s ca z.
Proof.
intros C M K Cell Prefix.
assert(Site:reached Ygi s Yghv s).
{ eapply reached_child;[apply reached_root|].
unfold Ygi;cbn[Yi guestFn_start_child body].
lazymatch goal with|-child_run(If ?g ?a ?b)_ _ _=>exact(branch_run g a b s(n2w 1)ltac:(cbn[eval];rewrite K;reflexivity))end. }
rewrite evaluate_eqn in Prefix;cbn[Ygi Yi guestFn_start_child body evaluate_body eval]in Prefix.
rewrite K in Prefix.
destruct(Ygif s z m ca C M Cell Prefix)as(x&fin&At&Eq&Target&Writes&Out).
pose proof(Yn _ _ _ _ _ _ Site At)as W.
destruct(Ya3 _ _ _ _ Writes)as(y&Delete&More).
destruct(Ya3 _ _ _ _ More)as(w&Mark&Nonce).
pose proof(reached_child _ _ _ _ _ _ W(seq_right_run _ _ _ _ Delete))as Y.
pose proof(reached_child _ _ _ _ _ _ Y(seq_right_run _ _ _ _ Mark))as N.
destruct(Ygig x y(strlit "destroy_storage")(strlit "addr")(Yi guestFn_destroy_storage)ca(YP _ _ C _ _ W)ltac:(vm_compute;reflexivity)Target Delete)as(a&b&v&P&A&Addr&Del&B&Ty).
destruct(Ygig y w(strlit "mark_account_created")(strlit "addr")(Yi guestFn_mark_account_created)ca(YP _ _ C _ _ Y)ltac:(vm_compute;reflexivity)Ty Mark)as(c&d&v' &Q&D&Adr&Mk&E&Tw).
destruct(Ygig w fin(strlit "increment_nonce")(strlit "addr")(Yi guestFn_increment_nonce)ca(YP _ _ C _ _ N)ltac:(vm_compute;reflexivity)Tw Nonce)as(e&f&v'' &R&F&Arg&Inc&G&_).
exists a,b,c,d,e,f.
refine(conj(eq_trans A Eq)(conj _(conj(eq_trans D B)(conj _(conj(eq_trans F E)(conj _(eq_trans Out G))))))).
- split;[eapply Yn;[eapply reached_child;[exact W|apply seq_left_run]|exact P]|split;[exact Addr|now exists v]].
- split;[eapply Yn;[eapply reached_child;[exact Y|apply seq_left_run]|exact Q]|split;[exact Adr|now exists v']].
- split;[exact(Yn _ _ _ _ _ _ N R)|split;[exact Arg|now exists v'']].
Qed.
End QcLT.
Module QcLU.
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
Import QAB QkU Qqi QY QT Qkh Qav QaJ QZ Qap Qbp Qaj QjX QpP QQ Qfb Qaw Qab Qai QfZ Qao QJ QhC Qaa QN QkC SiteTracker QG Qd3 QnT.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yi4J input ctxt s0 k lower(a u h o:S)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a body h ->evaluate(YA,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "child_message")args ->Yhn(before_mark mark body)h(qbb o ev rec)site(strlit "child_message")args.
Proof.
intros D start U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Ix Enter Body Fl.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(Yac _ _ _ _ Route)as At.
destruct(YgQ mark _ _ _ _ _ _ _ _ Rd At Here)as(site' &R' &H').
pose proof(Ywm _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(YdO1 start a YA lower site' x args Map(Qav.Yae _ _ _ D)U P Site R' H' ltac:(lia))as Ga.
pose proof(proj1(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Site R')))as C.
destruct Enter as(vs&_&Look&_);rewrite C in Look.
destruct(YJt(dec_clock x)vs p ls rt Look)as(-> &gas&bank&Typed).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjE(Yi guestFn_child_message,set_locals ls(dec_clock x))C
ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
pose proof Ga as(hp&fp&sp& (_&Fp&Sp) &_&_&_&Order&_).
destruct(YeX x ev rec(proj1(proj1 Ix)))as(q&Q&_&Cap).
rewrite Sp in Q;injection Q as<-.
destruct(YQy(set_locals ls(dec_clock x))z fp sp rv C Sp Fp Order Body)as(m& -> &Lo&Hi&Gm).
destruct(YWj(set_locals ls(dec_clock x))z fp sp gas bank(ValWord m)C Sp Fp Order Typed Body)as(region&Rlo&Rhi&Outside).
split.
- refine(Yfz3 x z o ev rec fp sp m Fe Gap Ga Fp Sp Lo ltac:(lia)Cap Gm _(proj1 Ix)).
intros addr A;apply Outside;unfold Yxi;lia.
- apply(YiV x z ev);[| |exact(proj2 Ix)].
+change(globals z=globals x|+ (strlit "scratch_ptr",ValWord m))in Gm.
rewrite Gm,FLOOKUP_UPDATE;reflexivity.
+intros i I;unfold YmO in I;unfold Yj;apply Outside;unfold Yxi;right.
pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcLU.
Module QcLV.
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
Import QblG QY QT Qom QU QZ Qap QaG QbU QUH Qbn QbNL QjX QrR QQ QqJ Qab Q4s Qao Qbu Qah Qkx Qzh QN Qam Qay Qa5.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import ListNotations.
Definition qroom {F}(o:state 64 F)ev rec(x:state 64 F):=qbb o ev rec x/\Yiw x ev.
Lemma Yi4K {F}(o x z:state 64 F)ev rec:Yy z=Yy x ->qroom o ev rec x ->qroom o ev rec z.
Proof.
intros D(Ix&Fit);split;[exact(Ypi o x z ev rec D Ix)|].
refine(YZv x z ev Fit _);intros;unfold Yj;now rewrite(f_equal fst D:memory z=memory x).
Qed.
Lemma Yi4L {F} root(start o:state 64 F)ev rec site args:mapped start ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "charge_state_gas")args ->YcF root start(qroom o ev rec)site(strlit "charge_state_gas")args.
Proof.
intros M Fe Gap Here x p ls rt r z At(Ix&Fit)Enter Body Fl.
split;[exact(YfzT root start o ev rec site args M Fe Gap Here x p ls rt r z At Ix Enter Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)charge_lookup Look)as ->.
pose proof Ix as((Sx&_) &_).
pose proof(proj1(proj1 Sx))as Ev.
pose proof(YfzD(set_locals ls(dec_clock x))z ev _ YbNz r(proj1 Mx)Ev Fe(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))(proj2(proj2 state_charge_writes_checked))charge_cw Body)as Kp.
refine(YZv x z ev Fit _).
intros i[-> | ->];apply Kp;right;right;[exists 16|exists 232];cbn;tauto.
Qed.
Lemma Yi4M {F}(x z o:state 64 F)ev rec r:mapped x ->YH ev ->w2n rec+104<=w2n ev ->qroom o ev rec x ->evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->YaX r ->qroom o ev rec z.
Proof.
intros Mx Fe Gap(Ix&Fit)Run Flow.
split;[exact(YfzU x z o ev rec r Mx Fe Gap Ix Run Flow)|].
destruct Ix as((Sx&Ox) &Bx).
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(Safe:@YDO F(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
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
refine(YZv x(set_locals(locals x)u)ev Fit _).
intros i I;apply Keep;intros j J Eq;apply Yds in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in J;intuition lia.
Qed.
Lemma Yi4N {F}(x z o:state 64 F)ev rec a e r:Yvv[64;72;184]a e=true ->YH ev ->w2n rec+104<=w2n ev ->qroom o ev rec x ->evaluate(panLang.Store a e,x)=(r,z) ->YaX r ->qroom o ev rec z.
Proof.
intros Sq Fe Gap(Ix&Fit)Run Flow.
split;[exact(YfzV x z o ev rec a e r Sq Fe Gap Ix Run Flow)|].
pose proof Ix as((Sx&_) &_);pose proof(proj1(proj1 Sx))as Ev.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YAq _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
refine(YZv x z ev Fit _).
intros j J;apply(proj2(proj2(YbK _ _ _ _ _ _ A V Run)));intro Eq.
apply Yds in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in In;intuition lia.
Qed.
End QcLV.
Module QcLW.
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
Import Qcf QjF QT Qkd Q9f QcLR QcLU QEJ QcLS QyZ QaJ Qap Qbp Qaj QCF QjX QrR Qsi QQ Qfb Qab Qai Qao QJ QhC Qaa QN SiteTracker QG QR9 Qam.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation prefix:=(before_mark Ysu YcT).
Definition YS4 f:=YPs f||bool_decide(f=strlit "child_message").
Example tail_covered:create_checked YS4 prefix=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi4O input ctxt s0 k lower(a u h o:S)ev rec site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YcT h ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "increment_nonce")args ->YTy prefix h(strlit "increment_nonce")Yi4D ->Yhn prefix h(qbb o ev rec)site(strlit "increment_nonce")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
destruct(Ysb a u h x z Ysu YcT site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yh(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yi guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
- exact(Yi4E input ctxt s0 k a _ z o ev rec rv lower D Site Rp U P Body Low Fe Gap(Seeds site args x _ ls rt Here Route Enter)(Ypi o x _ ev rec eq_refl Ix)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjE(Yi guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)nonce_evm_check _ _ Body ex eq_refl).
Qed.
Import Qb0.
Definition tail_active(h:S):=exists ev rec,Yaz h ev rec.
Definition tail_sites(o:S)ev rec(h:S):=YTy prefix h(strlit "increment_nonce")Yi4D/\
forall w last ex,tail_active h ->reached YcT h YhV w ->qbb o ev rec w ->evaluate(YhV,w)=(Some(Exception(strlit "EvmErr")ex),last) ->qbb o ev rec last.
Lemma Yi4P input ctxt s0 k lower(a u h last o:S)ev rec ex:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YcT h ->evaluate(YA,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->tail_sites o ev rec h ->qbb o ev rec h ->evaluate(YcT,h)=(Some(Exception(strlit "EvmErr")ex),last) ->qbb o ev rec last.
Proof.
intros D start U P Root Rd DRun Cut Fe Gap(Seed&Launch)I Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Root Rd))as M.
assert(W:Yhyn o ev rec prefix h YS4).
{ intros site f args Name Here;unfold YS4,YPs in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Yi4O input ctxt s0 k lower a u h o ev rec site args D U P Root Rd DRun Cut M Fe Gap Here Seed).
- exact(Yi4J input ctxt s0 k lower a u h o ev rec Ysu YcT site args D U P Root Rd DRun Cut Fe Gap Here). }
destruct(YDJ _ _ _ sc_cut YcT h h last _ ex(reached_root YcT h)Run)as[Pre|(w&lst&Path&Site&Bind)].
{ exact(Yhyo h last o ev rec _ _ YS4 tail_covered M Fe Gap W I Pre eq_refl). }
destruct(YjU _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfJ _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Yhyo h pre o ev rec _ None YS4 tail_covered M Fe Gap W I Exec Logic.I)as Ipre.
pose proof(Ypi o pre w ev rec(eq_sym Data)Ipre)as Iw.
destruct(seq_split _ _ _ _ _ Bind)as[(m&Sc&Ret)|(_&Sc)].
- exfalso;rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(_<=?_)in Ret;discriminate Ret.
- exact(Yg6 o lst last ev rec Exit(Launch w lst ex(ex_intro _ ev(ex_intro _ rec(proj1(proj1 I))))(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))Iw Sc)).
Qed.
End QcLW.
Module QcLX.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import Qjh Qjt QbXi Qar QT QU QbHQ Qan Qap Qaj QgB QjX QrR QG6 QQ QbS Qa6 Qab Qai QJ QeI Qgl Qaa QajA QaI QN QkC QG Qam Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Import SourceSemantics.
Theorem Yi4Q input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_ext_code_of)ex ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec ex ->Yao ex bs pl rows n bo arr tx log builder msg fence first ->YbZ ex bs tx ->Yak bs tx ->Ya ex(strlit "addr")target ->Yd6 ex bs tx target ->evaluate(Yi guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->forall addr,w2n rec<=w2n addr ->memory ef addr=memory ex addr.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run addr Above.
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
pose proof(Yg6 o ex en ev rec eq_refl Ix)as Ien.
destruct(YeX en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
assert(Idxen:YbZ en bs tx)by exact(YdO ex en _ _ eq_refl Idx).
assert(Key:Yd6 en bs tx target)by(exact(YCV ex en _ _ _ Target eq_refl eq_refl eq_refl)).
destruct(Yf5 en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yao en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycm ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(Y3i input ctxt s0 k en z v1 addr sp lower bs pl rows n bo arr tx log builder msg fence first D(Qaa.Yn _ _ _ _ _ _ At In)RMen _ Kp Kaddr Spen ltac:(lia)ltac:(lia)U P Body ltac:(lia))as Kz.
pose proof(proj1(YgRv input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)Sponge target Kp Kb Kaddr RMen))as RMz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yao u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycm z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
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
assert(In2f:reached(Yi guestFn_ext_code_of)ex(Yi guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YOE input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(Ydds en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2(proj1 Order)(proj2 Order)Me2 Sk Body2 addr ltac:(change(w2n Yz)with scratchStart;lia))as K2.
assert(E1:memory ef=memory last1)by exact(f_equal(@memory 64 _)Ft1).
assert(E2:memory last1=memory last2)by exact(f_equal(@memory 64 _)Ft2).
rewrite E1,E2.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
rewrite evaluate_eqn in Tail2;cbn[evaluate_body]in Tail2.
repeat match type of Tail2 with context[match ?x with _=>_ end]=>destruct x end;inversion Tail2;subst;change(memory z2 addr=memory ex addr);rewrite K2;exact Kz.
Qed.
Theorem Yi4R input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_ext_code_of)ex ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec ex ->Yao ex bs pl rows n bo arr tx log builder msg fence first ->YbZ ex bs tx ->Yak bs tx ->Ya ex(strlit "addr")target ->Yd6 ex bs tx target ->evaluate(Yi guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->forall addr,w2n ev<=w2n addr ->memory ef addr=memory ex addr.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run addr Above.
exact(Yi4Q input ctxt s0 k ex ef v lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run addr ltac:(lia)).
Qed.
End QcLX.
Module QcLY.
Import QkC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import QblG Q55 Qar QY QT QU QEB QcLX Qan QZ Qap Qaj QgB QVD QrR Q7x Q88 QpP QG6 QQ QbS Qa6 Qab Qai QJ QeI Qgl Qzh Qaa QaI QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation ec:=(Yi guestFn_ext_code_of).
Definition has_room {F}(o:state 64 F)ev rec(x:state 64 F):=rjbL o ev rec x/\Yiw x ev.
Lemma Yi4S {F}(x z:state 64 F)ev:YH ev ->Yiw x ev ->
(forall a,w2n ev<=w2n a ->memory z a=memory x a) ->Yiw z ev.
Proof.
intros(L&H&_)Fit K.
change scratchEnd with 2965299200 in H.
apply(YZv x z ev Fit);intros i I;unfold Yj;apply K.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem Yi4T input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(YiW)ex ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->rjbL o ev rec ex ->Yao ex bs pl rows n bo arr tx log builder msg fence first ->YbZ ex bs tx ->Yak bs tx ->Ya ex(strlit "addr")target ->Yd6 ex bs tx target ->evaluate(YiW,ex)=(Some(panSem.Return v),ef) ->forall q,w2n rec<=w2n q ->memory ef q=memory ex q.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run q Above.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
refine(proj2(Y13 ex ef v(fun y=>rjbL o ev rec y/\memory y q=memory ex q)Mx Run _(fun x X=>proj2(proj2(proj1 X)))_ _)).
{ intros x y E _ _(Bx&Fx);split;[exact(rjbL_data o x y ev rec E Bx)|].
now rewrite(f_equal fst E:memory y=memory x). }
{ intros x y Step(Bx&Fx);split;[exact(Yi3V x y o ev rec Fe Gap Step Bx)|].
destruct Step as(hp&stop&HF&G&Hi).
rewrite<-Fx;apply Hi.
destruct(YeX x ev rec(proj1(proj1 Bx)))as(sp&_&Lo&Bound);lia. }
intros b ls rt val z Enter Body.
pose proof Enter as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(In:reached YiW ex ec en).
{ eapply reached_child;[exact(reached_root _ _)|eapply bound_run;exact Enter]. }
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run Body)as Tz.
pose proof(Qaa.Yn _ _ _ _ _ _ At In)as Re.
destruct(Yi3R input ctxt s0 k en z val lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P ltac:(lia)Sponge Fe Gap(Ypi o ex en ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix))))
(Ycm ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
(YdO ex en _ _ eq_refl Idx)Order eq_refl(YCV ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as(W&Buf).
split.
2:{
exact(Yi4Q input ctxt s0 k en z val lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P ltac:(lia)Sponge Fe Gap(Ypi o ex en ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix))))
(Ycm ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
(YdO ex en _ _ eq_refl Idx)Order eq_refl(YCV ex en _ _ _ Target eq_refl eq_refl eq_refl)Body q Above). }
exact(conj W(conj Buf(YgBZ input ctxt s0 k lower en z ec _ D U P Re Yi3S Yi3T Body Logic.I ltac:(lia)(proj2(proj2 Ix))))).
Qed.
Theorem Yi4U input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(YiW)ex ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->rjbL o ev rec ex ->Yao ex bs pl rows n bo arr tx log builder msg fence first ->YbZ ex bs tx ->Yak bs tx ->Ya ex(strlit "addr")target ->Yd6 ex bs tx target ->evaluate(YiW,ex)=(Some(panSem.Return v),ef) ->Yiw ex ev ->Yiw ef ev.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run Fits.
apply(Yi4S ex ef ev Fe Fits).
intros q Above.
exact(Yi4T input ctxt s0 k ex ef v lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run q ltac:(lia)).
Qed.
End QcLY.
Module QcLZ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qap QZ Qzh QY QcLY QjX QrR Qah QcLV.
Import Parameters SourceSemantics.
Open Scope N_scope.
 
Definition parent_watch {F}(origin:option(state 64 F))(x:state 64 F)ev:=match origin with|None=>Yiw x ev|Some s=>Yj x ev 112=Yj s ev 112
end.
Definition Yi4V {F}(origin:option(state 64 F))(o:state 64 F)ev rec x:=qbb o ev rec x/\parent_watch origin x ev.
Lemma Yi4W {F} origin(x z:state 64 F)ev:YH ev ->parent_watch origin x ev ->
(forall a,w2n ev<=w2n a ->memory z a=memory x a) ->parent_watch origin z ev.
Proof.
destruct origin as[s|];[|exact(Yi4S x z ev)].
intros(_&Roof&_)Eq Keep;change scratchEnd with 2965299200 in Roof.
unfold parent_watch,Yj in*;rewrite Keep;[exact Eq|].
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Yi4X {F} origin(o x z:state 64 F)ev rec:Yy z=Yy x ->Yi4V origin o ev rec x ->Yi4V origin o ev rec z.
Proof.
intros E(B&Watch);split;[exact(Ypi o x z ev rec E B)|].
destruct origin.
- unfold parent_watch,Yj in*;rewrite(f_equal fst E:memory z=memory x);exact Watch.
- exact(proj2(Yi4K o x z ev rec E(conj B Watch))).
Qed.
End QcLZ.
Module QcLa.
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
Import QAB Qcs QkU Qqi QT Qkd QcLN QcLR QL9 QcLU QEJ QcLO QcLS QcLV QyZ QcLW Qkh Qav QaJ Qap Qbp Qaj QfX QjX QrR Qsi QQ QbS Qfb Qaw QcCp Qab QVS Qai QcLY QfZ Qao QJ Qgl Qac QhC Qzh Qaa QN QkC SiteTracker QG Qae Qam QnT.
Import QcLZ.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce_body:=(Yi guestFn_increment_nonce).
Theorem Yi4Y saved input ctxt s0 k(d s t o:S)ev rec ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA d ->reached YA d nonce_body s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YH ev ->w2n rec+104<=w2n ev ->Yi4D s ->qbb o ev rec s ->parent_watch saved s ev ->parent_watch saved t ev.
Proof.
intros D start Site Rd U P Run Low Fr Gap Seed I Fits.
apply(Yi4W saved s t ev Fr Fits);intros cell Above.
pose proof(Yn _ _ _ _ _ _ Site Rd)as Visit.
destruct Seed as[Seed|Indexed].
2:{ destruct Indexed as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&Tables&Addr&Key&J&Floor).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YeX s ev rec(proj1(proj1 I)))as(sp&Sp&Bound&Cap).
destruct(Yi3v input ctxt s0 k d s t key lower bs pl rows n bo arr tx log builder msg fence first ret sp
D Site Rd U P Ms Tables Addr Key J Sp Floor Run Low)as(_&High).
exact(High cell ltac:(lia)ltac:(lia)). }
destruct Seed as((bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Phase&Addr) &Sites).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(Qav.Yae _ _ _ D)as Base.
pose proof(Yi41 start s Map Base Visit)as Init.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YeX s ev rec(proj1(proj1 I)))as(sp&Sp&Floor&Cap).
set(H:=fun x:S=>forall a,w2n rec<=w2n a ->memory x a=memory s a).
enough(Final:H t)by exact(Final cell ltac:(lia)).
refine(Yhjl s t ret(fun x=>H x/\Ygg x)H Ms(conj(fun a _=>eq_refl)Init)_ _ _ _ _ _ Run).
- intros u v E A;change(H(Yl v) /\Ygg(Yl v));rewrite E;exact A.
- intros u v E A;change(H(Yl v));rewrite E;exact A.
- intros en last v At Frame Arg(Old&Heap)Get.
pose proof(Yn _ _ _ _ _ _ Visit At)as Root.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Get)as Time.
split.
+intros a Hi;rewrite<-(Old a Hi).
exact(YIW input ctxt s0 k en last v a sp lower bs pl rows n bo arr tx log builder msg fence first
D Root(Ycm s en _ _ _ _ _ _ _ _ _ _ _ _ Frame RM)key(readable_frame true s en tx key Frame Phase)(Arg key Addr)ltac:(rewrite(f_equal globals Frame:globals en=globals s);exact Sp)ltac:(lia)ltac:(lia)U P Get ltac:(lia)).
+exact(Ywf QG.entry_call start 0(proj1 Map)Base(Yvw start Map Base)(Yi guestFn_get_account,en)Root eq_refl _ _ Get
Logic.I(N.le_0_l _)Heap).
- intros pre At(_&hp&Ptr&_&Hi&Al);exists hp;exact(conj Ptr(conj Al Hi)).
- intros pre updated hp next At(Old&h&Ptr&Lo&_) [Before After Al Span _ _ _ _ _]Keys Keep.
split.
+intros a Hi;rewrite(Keep a ltac:(lia));exact(Old a Hi).
+unfold Yo in Before;rewrite Ptr in Before;injection Before as<-.
exists next;split;[exact After|split;[exact(N.le_trans _ _ _ Lo(proj1 Span))|exact(conj(proj2 Span)Al)]].
- intros en last v At Arg(Old&_)Edit a Hi.
destruct(Sites en At)as(b&p&r&count&out&ar&tr&l&bu&m&f&fst&Layout).
rewrite<-(Old a Hi).
exact(Yi3z input ctxt s0 k en last b p r count out ar tr l bu m f fst v a D Map(Yn _ _ _ _ _ _ Visit At)Layout ltac:(lia)Edit).
Qed.
Local Abbreviation prefix:=(before_mark Ysu YcT).
Lemma Yi4Z saved input ctxt s0 k lower(a u h o:S)ev rec site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YcT h ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "increment_nonce")args ->YTy prefix h(strlit "increment_nonce")Yi4D ->Yhn prefix h(Yi4V saved o ev rec)site(strlit "increment_nonce")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route(Ix&Fits)Enter Body Fl.
split;[exact(Yi4O input ctxt s0 k lower a u h o ev rec site args D U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl)|].
pose proof(Yac _ _ _ _ Route)as At.
destruct(Ysb a u h x z Ysu YcT site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yh(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yi guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
- exact(Yi4Y saved input ctxt s0 k a _ z o ev rec rv lower D Site Rp U P Body Low Fe Gap(Seeds site args x _ ls rt Here Route Enter)(Ypi o x _ ev rec eq_refl Ix)Fits).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjE(Yi guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)nonce_evm_check _ _ Body ex eq_refl).
Qed.
Lemma Yi4a saved input ctxt s0 k lower(a u h o:S)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a body h ->evaluate(YA,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "child_message")args ->Yhn(before_mark mark body)h(Yi4V saved o ev rec)site(strlit "child_message")args.
Proof.
intros D start U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route(Ix&Fits)Enter Body Fl.
split;[exact(Yi4J input ctxt s0 k lower a u h o ev rec mark body site args D U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Ix Enter Body Fl)|].
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(Yac _ _ _ _ Route)as At.
destruct(YgQ mark _ _ _ _ _ _ _ _ Rd At Here)as(site' &R' &H').
pose proof(Ywm _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(YdO1 start a YA lower site' x args Map(Qav.Yae _ _ _ D)U P Site R' H' ltac:(lia))as Ga.
pose proof(proj1(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Site R')))as C.
destruct Enter as(vs&_&Look&_);rewrite C in Look.
destruct(YJt(dec_clock x)vs p ls rt Look)as(-> &gas&bank&Typed).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjE(Yi guestFn_child_message,set_locals ls(dec_clock x))C
ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
pose proof Ga as(hp&fp&sp& (_&Fp&Sp) &_&_&_&Order&_).
destruct(YeX x ev rec(proj1(proj1 Ix)))as(q&Q&_&Cap).
rewrite Sp in Q;injection Q as<-.
destruct(YQy(set_locals ls(dec_clock x))z fp sp rv C Sp Fp Order Body)as(m& -> &Lo&Hi&Gm).
destruct(YWj(set_locals ls(dec_clock x))z fp sp gas bank(ValWord m)C Sp Fp Order Typed Body)as(region&Rlo&Rhi&Outside).
apply(Yi4W saved x z ev Fe Fits);intros addr A;apply Outside;unfold Yxi;lia.
Qed.
End QcLa.
Module QIo.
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
Import Qhe Qyf QQG Qb6 Qbev QeH QkY QY QU QcLL QcLS QcLT Qan QaJ Qap QbNM QjX QrR QQ QbS Qab Qai QJ Qac Qah Qaa QN QkC QdC QG Qad QcLa QcLZ.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yi4b(s:S):=exists bs pl rows n bo arr tx log builder msg fence first m ca,Ybv s bs pl rows n bo arr tx log builder msg fence first/\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs/\
Ya s(strlit "cm")m/\Ya s(strlit "kind")(n2w 2) /\
Yj s m 32=panSem.Word ca/\Ycb s bs tx msg fence first ca.
Lemma YnG(x y:S)bs pl rows n bo arr tx log builder msg fence first ca:let Tables:=fun u:S=>Ybv u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>Ycb u bs tx msg fence first ca in
Yl y=Yl x ->Tables x ->Key x ->Tables y/\Key y.
Proof.
intros Tables Key Eq Tbl K;split.
- exact(Yel x y bs pl rows n bo arr tx log builder msg fence first(f_equal Yy Eq)(f_equal memaddrs Eq)(f_equal be Eq)Tbl).
- exact(Yca x y bs tx msg fence first ca(Ya4 x y _ _ _ _ _ Eq)K).
Qed.
Theorem Yi4c input ctxt s0 k lower(d u s z o:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA d ->reached YA d Ygi s ->evaluate(YA,d)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->mapped s ->Yi4b s ->qbb o ev rec s ->evaluate(Ygi,s)=(None,z) ->qbb o ev rec z/\Yj z ev 112=Yj s ev 112.
Proof.
intros D start U P Root Rd DRun Cut Fe Gap M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&m&ca&T&J&Floor&Cm&Kind&Cell&K)I Pre.
destruct(Yi4I s z m ca(proj1 M)Cm Kind Cell Pre)as(a&b&c&v&e&f&A& (At&_&ret&Del) &B& (Ct&Addr&rv&Mark) &E& (Et&Arg&r&Inc) &F).
pose proof(Yn _ _ _ _ _ _ Rd At)as Ra.
pose proof(Yn _ _ _ _ _ _ Rd Et)as Re.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite<-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
destruct(YnG s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta&Ka).
destruct(Yi3n input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret
D Root Ra Ma Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del)as(Tb&Kb&_&High&_).
destruct(YnG b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc&Kc).
destruct(YSP c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)as(Tv&Keep&Hi&_).
pose proof(Yca c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(YnG v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te&Ke).
pose proof(Ya6 _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
assert(Seed:Yi4D e).
{ right.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
exact(conj Te(conj Arg(conj(or_intror Ke)(conj(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re(proj1 journal_globals_fixed))Jd)Floor)))). }
destruct(YeX s ev rec(proj1(proj1 I)))as(sp&_&Bound&Cap).
assert(Preserve:forall x,w2n rec<=w2n x ->memory e x=memory s x).
{ intros x H;change(w2n Yz)with scratchStart in Hi;rewrite(f_equal memory E:memory e=memory v),Hi,(f_equal memory B:memory c=memory b),High,(f_equal memory A:memory a=memory s);[reflexivity|lia|lia]. }
assert(Ie:qbb o ev rec e).
{ refine(YCh o s e ev rec Fe Gap _ Preserve(proj1 I)(proj2 I)).
+intros key In.
rewrite(f_equal globals E:globals e=globals v),
(Ygi0 c v guestFn_mark_account_created rv(proj1 Mc) (or_intror(or_introl eq_refl))Mark key In),
(f_equal globals B:globals c=globals b),
(Ygi0 a b guestFn_destroy_storage ret(proj1 Ma) (or_introl eq_refl)Del key In),
(f_equal globals A:globals a=globals s);reflexivity.
}
split.
- exact(Yg6 o f z ev rec F(Yi4E input ctxt s0 k d e f o ev rec r lower D Root Re U P Inc ltac:(lia)Fe Gap Seed Ie)).
- rewrite(f_equal(fun state=>Yj state ev 112)F:Yj z ev 112=Yj f ev 112).
refine(Yi4Y(Some s)input ctxt s0 k d e f o ev rec r lower D Root Re U P Inc ltac:(lia)Fe Gap Seed Ie _).
refine(Yi4W(Some s)s e ev Fe eq_refl _).
intros x H;apply Preserve;lia.
Qed.
End QIo.
Module QcLb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QBp QkY QT QU Qjz QJ Qac QN QEW QbDM Qay QcJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QFu Qfb QIJ QyZ Qah QQ Qaa.
Lemma Yi4d(s t:S)err:code s=Yh ->evaluate(Yi guestFn_start_child,s)=(Some(Exception evm_tag err),t) ->exists z,reached(Yi guestFn_start_child)s Ygi(YjB s) /\
evaluate(Ygi,YjB s)=(None,z) /\Yy t=Yy z.
Proof.
intros C Run;rewrite start_child_exn_shape in Run|-*.
destruct(Yd83 true _ _ _ _ _ _ err Run)as(v&u& [= <-] &B& ->).
lazymatch type of B with evaluate(?q,_) =_=>change(evaluate(q,YjB s)=(Some(Exception evm_tag err),u))in B end.
destruct(YFL Ygi _(YjB s)u err C ltac:(vm_compute;reflexivity)B)as(z&Pre&Tail).
exists z;split.
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;reflexivity]|apply seq_left_run]. }
split;[exact Pre|].
destruct(YJS _ _ _ _ _ Tail)as[(r&_&Guard)|(v&Guard&Rest)].
- destruct(YdJv _ _ _ _ _ _ Guard)as(M&G);exact(f_equal2 pair M G).
- exfalso;pose proof(evaluate_code_invariant _ _ _ _ Guard)as Cv.
rewrite(evaluate_code_invariant _ _ _ _ Pre)in Cv;change(code v=code s)in Cv;rewrite C in Cv.
destruct(YFL panLang.Skip _ v u err Cv eq_refl Rest)as(w&Skip&Start).
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(YFL YdJu _ v u err Cv ltac:(vm_compute;reflexivity)Start)as(y&Open&After).
exact(YdBt y u err(eq_trans(evaluate_code_invariant _ _ _ _ Open)Cv)After).
Qed.
End QcLb.
Module QcLc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qhe Qbem QkY QY QT QU QIo QcLb QyZ Qan QaJ Qap Qaj QjX QrR QQ Qfb QFu Qab Qai QJ Qac Qah Qaa QN QdC QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yi4e(s:S):=exists bs pl rows n bo arr tx log builder msg fence first m ca,Ybv s bs pl rows n bo arr tx log builder msg fence first/\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs/\
Ya s(strlit "cm")m/\
Yj s m 32=panSem.Word ca/\Ycb s bs tx msg fence first ca.
Definition Yi4f(s:S)msg:=exists bs pl rows n bo arr tx log builder fence first m ca,Ybv s bs pl rows n bo arr tx log builder msg fence first/\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs/\
Ya s(strlit "cm")m/\
Yj s m 32=panSem.Word ca/\Ycb s bs tx msg fence first ca.
Lemma Yi4g msg(s t:S)err:code s=Yh ->Yi4f s msg ->evaluate(YhV,s)=(Some(Exception evm_tag err),t) ->exists en z,(Yi4f en msg/\Ya en(strlit "kind")(n2w 2) /\
FLOOKUP(locals en)(strlit "cm")=FLOOKUP(locals s)(strlit "cm")) /\reached YhV s Ygi en/\Yl en=Yl s/\
evaluate(Ygi,en)=(None,z) /\Yy t=Yy z.
Proof.
intros C(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&m&ca&T&J&Floor&Cm&Cell&K)Run;unfold YhV in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate Run].
destruct(lookup_code _ _ _)as[[p[ls rt]]|]eqn:L;[|discriminate Run].
destruct(clock s=?0)eqn:Tick;[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,_))as[[r|]last]eqn:Body;[destruct r|];try discriminate Run.
1:destruct(negb _)in Run;discriminate Run.
injection Run as -> -> <-.
assert(At:reached YhV s p(set_locals ls(dec_clock s))).
{ eapply reached_child;[apply reached_root|apply called_run with(rt:=rt)];exists vs;split;[exact A|split;[exact L|apply N.eqb_neq;exact Tick]]. }
change(extra.OPT_MMAP(eval s)Qbem.create_args=Some vs)in A.
cbn[Qbem.create_args extra.OPT_MMAP eval]in A;rewrite Cm in A.
destruct(FLOOKUP(locals s)(strlit "child_mark"))in A;[|discriminate A].
destruct(FLOOKUP(locals s)(strlit "child_mem_mark"))in A;[|discriminate A].
destruct(FLOOKUP(locals s)(strlit "new_account_charged"))in A;[|discriminate A].
destruct(FLOOKUP(locals s)(strlit "contract_address"))in A;[|discriminate A].
injection A as<-.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP Yh(strlit "start_child")=Some(List.map(fun key=>(strlit key,One))
["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(Yi guestFn_start_child,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- Hls _|discriminate L].
destruct(Yi4d(set_locals ls(dec_clock s))last err C Body)as(z&R&Pre&Data).
exists(YjB(set_locals ls(dec_clock s))),z.
split.
{ subst ls;split;[|split;[reflexivity|rewrite Cm;reflexivity]];exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca.
lazymatch goal with|-Ybv ?en _ _ _ _ _ _ _ _ _ _ _ _/\ _=>destruct(YnG s en bs pl rows n bo arr tx log builder msg fence first ca eq_refl T K)as(Ts&Ks)end.
exact(conj Ts(conj J(conj Floor(conj eq_refl(conj Cell Ks))))). }
exact(conj(Yn _ _ _ _ _ _ At R)(conj eq_refl(conj Pre Data))).
Qed.
Lemma Yi4h(s t:S)err:code s=Yh ->Yi4e s ->evaluate(YhV,s)=(Some(Exception evm_tag err),t) ->exists en z,Yi4b en/\reached YhV s Ygi en/\Yl en=Yl s/\
evaluate(Ygi,en)=(None,z) /\Yy t=Yy z.
Proof.
intros C(bs&pl&rows&n&bo&arr&tx&log&builder&msg&Seed)Run.
assert(At:Yi4f s msg)by(exists bs,pl,rows,n,bo,arr,tx,log,builder;exact Seed).
destruct(Yi4g msg s t err C At Run)as(en&z& ((b&p&rs&ct&out&ar&tr&l&build&fence&first&m&ca&T&J&Floor&Cm&Cell&K) &Kind&_) &Rest).
exists en,z;split;[|exact Rest].
exists b,p,rs,ct,out,ar,tr,l,build,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))).
Qed.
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
Lemma Yi4i input ctxt s0 k lower(a u w last o:S)ev rec ex:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YhV w ->evaluate(YA,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->Yi4e w ->qbb o ev rec w ->evaluate(YhV,w)=(Some(Exception(strlit "EvmErr")ex),last) ->qbb o ev rec last/\Yj last ev 112=Yj w ev 112.
Proof.
intros D start U P Root Rd DRun Cut Fe Gap Seed I Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Root Rd))as Mw.
destruct(Yi4h w last ex(proj1 Mw)Seed Run)as(s&z&Ready&At&Frame&Pre&Data).
destruct(Yi4c input ctxt s0 k lower a u s z o ev rec D U P Root(Yn _ _ _ _ _ _ Rd At)DRun Cut Fe Gap(path_mapped _ _ _ _ Mw At)Ready(Yg6 o w s ev rec Frame I)Pre)as(Q&Slot).
split;[exact(Ypi o z last ev rec Data Q)|].
unfold Yj in Slot|-*;rewrite(f_equal fst Data:memory last=memory z),Slot,(f_equal memory Frame:memory s=memory w);reflexivity.
Qed.
Lemma Yi4j input ctxt s0 k lower(a u w last o:S)ev rec ex:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YhV w ->evaluate(YA,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->Yi4e w ->qbb o ev rec w ->evaluate(YhV,w)=(Some(Exception(strlit "EvmErr")ex),last) ->qbb o ev rec last.
Proof.
intros D start U P Root Rd DRun Cut Fe Gap Seed I Run.
exact(proj1(Yi4i input ctxt s0 k lower a u w last o ev rec ex
D U P Root Rd DRun Cut Fe Gap Seed I Run)).
Qed.
End QcLc.
Module QcLd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbXK QcC6 QcBt Qc2z Qdw Qb2 QbWe Qc8 QT QU Qca Qav QJi Qaj QbPS QND Qch QQ Qab QJ Qaa QN QG QcHL.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import panLang.
 
Theorem Yi4k input ctxt s0 k b t bo arr pl rows n bs cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->reached QG.entry_call start YaV b ->evaluate(Yj8,b)=(None,t) ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->YbR b bo arr pl rows n bs cell ->YbR t bo arr pl rows n bs cell.
Proof.
intros D start Checked Rb Run Ws Pl Low Cat.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
destruct(YgD start M(Yae _ _ _ D)(YgE _(proj1 M)Checked))as[U P].
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
rewrite(proj2 beacon_call_shape)in Run.
destruct(YZY b t YkW(proj1 Mb)Run)as(ls&rv&z&Body& -> &Rs&Entry).
set(sys:=set_locals ls(dec_clock b))in*.
assert(Site:reached YaV b(Yi guestFn_process_unchecked_system_transaction)sys).
{ rewrite(proj1 beacon_call_shape),(proj2 beacon_call_shape);eapply Yn;[|exact Rs].
eapply reached_child;[apply reached_root|apply seq_left_run]. }
pose proof(Yn _ _ _ _ _ _ Rb Site)as Root.
destruct(Yg42 input ctxt s0 k b sys D Rb Site U P)as(_&_&_&_&_&_&ws&Wh&_&Sw&_).
rewrite Ws in Wh;injection Wh as<-.
destruct(YXx start b 0 M(Yae _ _ _ D)U P Rb(N.le_0_l _))as(before&Rbefore&ToB&BeB&_).
destruct(YXN input ctxt s0 k 0 D U P before Rbefore(N.le_0_l _))as(be&hp&Be&_).
rewrite Be in BeB.
pose proof(YhTL input ctxt s0 k b 0 bo arr pl rows n bs cell be D U P Rb(N.le_0_l _)Cat BeB)as Room.
pose proof(YgQv YkW sys input ctxt s0 k b 0 bo arr pl rows n bs cell be D U P Rb(N.le_0_l _)Cat BeB Entry Root)as Band.
destruct(YhiA input ctxt s0 k b sys z 0 bs pl rows n bo arr cell(be+n2w 32)%w rv
D Rb Pl Entry Root U P(N.le_0_l _)Body Cat Sw Low Band Room(fun j=>Yhhq YkW sys j input ctxt s0 k b 0 bo arr pl rows n bs cell be D U P Rb(N.le_0_l _)Cat BeB Entry Root))as(Early&Join&_).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(YyU b sys bo arr pl rows n bs cell Mb eq_refl Cat)as C.
destruct(YhWY input ctxt s0 k b sys z rv 0 bs pl rows n bo arr cell D Rb Pl Root Body(N.le_0_l _)U P Low Early Join C)as(Final&_).
exact(YyU z(set_locals(locals b)z)bo arr pl rows n bs cell(YQ _ _ _ _ Body Ms)eq_refl Final).
Qed.
End QcLd.
Module QcLe.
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
Import Qbe QEG Qhe Qb6 QbhJ QZl QT QU Qan Qaj QgB Quu QQ QbS Qbk Qab Qai QJ Qac Qaa QN QG Qaz QcLP.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
Import alignment.
Theorem Yi4l input ctxt s0 k(en z:state 64 HostMemory.HostMemory)ret lower bs pl rows n bo arr tx log builder msg fence first key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_is_account_alive)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->w2n YG<=w2n bs ->w2n bs<=w2n(YE bs) ->YdR en bs pl rows n bo arr tx log builder msg fence first ->Ycb en bs tx msg fence first key ->Ya en(strlit "addr")key ->YdR z bs pl rows n bo arr tx log builder msg fence first/\
Yb8 en z bs tx msg fence first/\
(forall sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp)).
Proof.
intros D start At0 U P Run Low Floor Order Ix Created Ka.
assert(C0:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At0)as Men.
pose proof Men as Me;pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yi body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Ka in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yi guestFn_is_account_alive)en(Yi guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yi body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yi guestFn_get_account_optional)in Run end.
destruct(evaluate(Yi guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Ya6 _ _ _ _ _ _ _ _ At Whole B)as Tl.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as ->Out.
assert(Ez:Yl z=Yl last)by(rewrite<-Out;reflexivity).
pose proof(YQ _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydq _(YbV 12)_ Check u last _(proj1 My)Rest)as Data.
pose proof(Yn _ _ _ _ _ _ At0 At)as Site.
pose proof(Yfp en x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yca en x bs tx msg fence first key(Ya4 en x _ _ _ _ _ eq_refl)Created)as Cx.
destruct(Ylf x bs tx msg fence first key Cx(proj2(proj2 Index)))as(Tx&Bl).
assert(Arg:Ya x(strlit "addr")key)by reflexivity.
pose proof(YgpE input ctxt s0 k x y _ key lower bs pl rows n bo arr tx log builder msg fence first
D Site U P ltac:(lia)Floor Order Index Tx Bl Arg B)as Post.
pose proof(YgaU input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D Site U P B ltac:(lia)Floor key Tx Bl Arg(proj1 Index))as Pass.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
split;[apply(Yfp last z _ _ _ _ _ _ _ _ _ _ _ _ Ez);exact(Yis y last _ _ _ _ _ _ _ _ _ _ _ _ Post Data Dom Byte)|].
split.
- intros X R.
pose proof(Pass X(Ya4 en x _ _ _ _ _ eq_refl X R))as Ry.
exact(Ya4 last z _ _ _ _ _ Ez X(YSB y last bs tx msg fence first X Ry Data Dom Byte)).
- intros sp Sp.
rewrite(f_equal globals Ez:globals z=globals last),(f_equal snd Data:globals last=globals y).
exact(Yi42 x y sp _ Me Sp B).
Qed.
End QcLe.
Module QcLf.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QQK Qcy QT Qag QaT Qa7 Qj5 Qbi Qcz Qdu Qaf QJ Qjg QN QG Qm2 Qii.
Open Scope N_scope.
Local Fixpoint preceding_calls(p:prog 64):list funname:=if Yd4 p then[]else
match p with|Seq a b|If _ a b=>preceding_calls a++preceding_calls b|While _ b|Dec _ _ _ b=>preceding_calls b|DecCall _ _ f _ b|Call(Some(_,Some(_,(_,b))))f _=>f::preceding_calls b|Call _ f _=>[f]
|_=>[]end.
Local Fixpoint preceding_functions fuel seen pending:=match fuel,pending with|S k,f::tail=>if existsb(fun g=>bool_decide(g=f))seen then preceding_functions k seen tail
else preceding_functions k(f::seen)(preceding_calls(YcLs f)++tail)
|_,_=>seen
end.
Local Definition before_names:=Eval vm_compute in preceding_functions 5000[](preceding_calls QG.entry_call).
Local Definition before_name f:=existsb(fun k=>bool_decide(k=f))before_names.
Local Definition witness_read_suffix(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "ws_get_account_optional")|_=>false end.
Local Example witness_after_initialization:forallb(cut_entry Yd4 witness_read_suffix before_name)(functions guestAst)=true/\
Yfc Yd4 witness_read_suffix before_name QG.entry_call=true/\
Yfc Yd4 witness_read_suffix before_name(Yi guestFn_ws_storage_root_of)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example nibble_stable:keeps_key YaH Ys1 Yeo=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque functions keeps_key Qag.entry_ok forallb.
Theorem Yi4m input ctxt initial k s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_ws_storage_root_of)s ->Ycvj s YaH 64.
Proof.
intros D start Visit.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ _ _ D).
destruct witness_after_initialization as(Closed&Init&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _ C Init Bad Visit)as(q&st&K&Before&After).
pose proof(Yc4 Yd4 _ _ _ _ C Before K)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(Ycx2 input ctxt initial k st D Before)as(bs&ptr&B&P&Fit).
pose proof(YP _ _ C _ _ Before)as Code.
exists bs,ptr;split;[|split;[|exact Fit]].
- rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _ Code(proj2 block_pointer_after_init)After));exact B.
- rewrite(proj2(Yal _ _(proj1 nibble_key_checked)_ _ _ _ Code nibble_stable After));exact P.
Qed.
End QcLf.
Module QcLg.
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
Import QbH Qbc4 Qbc5 Qcs QT Qa2 Qav QRg Qan Qdk Qaj QdA QfX QQ Qcz Qab Qai Qg2 Qaf Qao QJ Qcn QJe QN QG Qb3P Qae Qad.
Import Qbc6 QcLf QbcA Qbbv Qb9I Qb9N QnQ QaI QbNM QFy QrR QjX QkC Qaa Qac Qap Qsi QU QbS Qgl Qbu QQK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(Yi guestFn_ws_storage_root_of).
Theorem Yi4n input ctxt s0 k(s t o:S)ev rec key ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start deploy_checks s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YH ev ->w2n rec+104<=w2n ev ->Ya s(strlit "addr")key ->Yao s bs pl rows n bo arr tx log builder msg fence first ->qbb o ev rec s ->qbb o ev rec t.
Proof.
intros D start At U P Run Low Fr Gap Key RM I.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ygbe _ _ _ _ _ _(reached_root _ _) (proj1 Ms)Key Run)as[Eq|(x&y&a&b&r&q&Rx&Ex&Kx&Mark&Ra&Ea&Read&Et)].
{ exact(Yg6 o s t ev rec Eq I). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(Ycm s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(Yf62 x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)as(G&hp&H&Fit).
pose proof(Yg6 o s x ev rec Ex I)as Ix.
destruct(YeX x ev rec(proj1(proj1 Ix)))as(sp&Sp&Floor&Cap).
assert(Iy:qbb o ev rec y).
{ refine(YCh o x y ev rec Fr Gap _ _(proj1 Ix)(proj2 Ix)).
- intros name In;apply G;unfold Yw1,frame_keys in*;cbn[List.map List.In]in In|-*;tauto.
- intros addr Hi;apply(Yf5X x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark).
change(w2n Yz)with scratchStart;lia. }
pose proof(Yg6 o y a ev rec Ea Iy)as Ia.
apply(Yg6 o b t ev rec Et).
pose proof(Yn _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(Yi4m input ctxt s0 k a D Root)as(owner&nib&Bs&Nib&Nlo).
pose proof R as(h&old&fresh&warm&Ptr&Al&Lim&Room&Tx&Fm&Mf&End&BG&_).
assert(Ka:forall name,List.In name Yw1 ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
rewrite(Ka _(or_introl eq_refl)),BG in Bs;injection Bs as<-.
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[exact Sp|unfold Yw1;cbn[List.map List.In];tauto]. }
assert(Ha:Yo a hp)by(change(Yo(Yl a)hp);rewrite Ea;exact H).
pose proof(Ya6 _ _ _ _ _ _ _ _ Ra Run Read)as Time.
refine(YCh o a b ev rec Fr Gap _ _(proj1 Ia)(proj2 Ia)).
- intros name In;assert(Cases:List.In name YgbU \/name=strlit "scratch_ptr").
{ unfold frame_keys in In;unfold YgbU;cbn[List.map List.In]in In|-*;intuition congruence. }
destruct Cases as[InK| ->].
+pose proof root_keys_check as All;rewrite List.forallb_forall in All.
exact(YbI _ _(@YmU _ name)root_read(All name InK)a b _(proj1 Ma)Read).
+rewrite Spa;exact(YgbT a b sp q Ma Spa Read).
- intros addr Hi;refine(YgbL input ctxt s0 k a b q nib addr hp sp lower D Root ltac:(lia)Ha Fit Spa ltac:(lia)U P ltac:(lia)Nib _ Read).
change(w2n Yz)with scratchStart in Lim;lia.
Qed.
End QcLg.
Module QcLh.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QbI QCV QbZc Q1O Qbbt Q1z QbbY Qbbm Qyq Qar QT QU Qav Qan Qap Qaj QaD QQ Qa6 Qc5 Qab Qai QOQ QJ Qah Qfc Qaa Qm3 QaR QN QkC Qqq QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Import Qbbg QaI Qgl QnS QSa Qd6 Qmj QbS.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation optional_body:= (Yi guestFn_get_account_optional).
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If Yqz Ygj panLang.Skip).
Local Example optional_decl:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem Yi4o input ctxt s0 k(en z:S)ret lower bs pl rows n bo arr tx log builder msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_get_account)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->Yao en bs pl rows n bo arr tx log builder msg fence first ->Ye6 en tx 8 20 target ->Ye6 en bs 72 20 target ->Ya en(strlit "addr")target ->evaluate(Yi guestFn_get_account,en)=(Some(panSem.Return ret),z) ->Yao z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Root U P Time Sponge RM Tk Bk Addr Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
pose proof(reached_root(Yi guestFn_get_account)en)as Visit.
destruct(Yd9T input ctxt s0 k en z ret D Root Run)as(args&ls0&result&y&A0&L0&Get0&HighK).
rewrite Yv1 in Visit,Run,Root.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
rewrite A0 in Args;injection Args as<-.
rewrite(proj1 M),L0 in Lookup;injection Lookup as Eb Els Er;subst body ls rt.
pose proof(eq_trans(eq_sym Get)Get0)as Same;injection Same as Ev Ez;subst value mid.
destruct(Yd2 _ _ _ _ _ _ _ _ optional_decl L0)as(m0& -> &Lm&_).
assert(Em:m0=target).
{ cbn[extra.OPT_MMAP eval]in A0;unfold Ya in Addr;change(FLOOKUP(locals en)(strlit "addr"))with(eval en(Qc5.loc "addr"))in Addr;rewrite Addr in A0;injection A0 as E;exact(eq_sym E). }
subst m0.
set(e:=set_locals ls0(dec_clock en))in*.
assert(K:Ya e(strlit "addr")target)by(unfold Ya,e;cbn[set_locals locals];exact Lm).
pose proof(Ya6 _ _ _ _ _ _ _ _ ReadSite Run Get0)as T.
pose proof(proj1(YgaS input ctxt s0 k e y result lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Root ReadSite)U P Get0 ltac:(lia)Sponge target(YnK en e _ _ _ _ eq_refl Tk)
(YnK en e _ _ _ _ eq_refl Bk)K(Ycm en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)))as Ry.
destruct Ry as(hp&old&fresh&warm&L).
pose proof L as(Ptr&Align&Lim&Bt&Tf&Fm&Mf&Fh&_).
destruct(Ygax start en y(set_var(strlit "a")result(set_locals(locals en)y))last z _ hp ret
M0(Qav.Yae _ _ _ D)Root Post Ptr Align Lim ltac:(lia)eq_refl Tail Frame HighK)as(stop&Out).
exists stop,old,fresh,warm.
pose proof(fresh_globals _ _ _ _ Out)as G.
refine(YqZ y z bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm L(fresh_new _ _ _ _ Out)(fresh_aligned _ _ _ _ Out)(fresh_span _ _ _ _ Out)
(G(strlit "bs")ltac:(discriminate))(G(strlit "ts")ltac:(discriminate))(fresh_domain _ _ _ _ Out)(fresh_byte _ _ _ _ Out)_).
intros a Cell.
exact(fresh_low _ _ _ _ Out a(N.le_trans _ _ _ Sponge(YIi y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell))
(Ytc y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)).
Qed.
End QcLh.
Module QcLi.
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
Import Qjh Qeb QbI QaB QT QU Qnm Qap QS1 QbEa QFy Qbp Qaj QbNM QVD QrR QpP QQ QbS Qbk Qaj8 QML Qc5 Qab Qai Qaf Qao QOQ QJ Qgl Qac Qbm QgG QnS Qaa QaI QN QkC Qqq QnQ QG QaQ Qam Qaid Qaj7.
Import QcLQ QVS Qsi Q9f QjX QaJ SiteTracker QhC QaU Qbu.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcLR QcLg QcLh Qbbv Qfb Qfc QbS Qgl Qaa QnS Qan QaI QU QrR.
Local Lemma deploy_entry:Yi guestFn_account_deployable=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.
Definition deploy_seed(en:S):=exists bs pl rows n bo arr tx log builder msg fence first target,w2n YG<=w2n bs/\
Yao en bs pl rows n bo arr tx log builder msg fence first/\
Ye6 en tx 8 20 target/\Ye6 en bs 72 20 target/\
Ya en(strlit "addr")target.
Theorem Yi4p input ctxt s0 k(en z o:S)ev rec ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_account_deployable)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YH ev ->w2n rec+104<=w2n ev ->deploy_seed en ->qbb o ev rec en ->qbb o ev rec z.
Proof.
intros D start Visit U P Run Low Fr Gap(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&target&Sponge&RM&Tk&Bk&Addr)I.
assert(C:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run.
destruct(YeS _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(Ce),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in*end.
pose proof(Ya6 _ _ _ _ _ _ _ _ ReadSite Run Get)as Time.
pose proof(Yn _ _ _ _ _ _ Visit ReadSite)as Root.
pose proof(Ycm en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)as Re.
pose proof(YnK en e _ _ _ _ eq_refl Tk)as Te.
pose proof(Yi4o input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first target
D Root U P ltac:(lia)Sponge Re Te(YnK en e _ _ _ _ eq_refl Bk)eq_refl Get)as Rm.
destruct(YeX en ev rec(proj1(proj1 I)))as(sp&Sp&Floor&Cap).
pose proof(Yi3q input ctxt s0 k e mid o ev rec value sp lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Get ltac:(lia)Fr Gap Re target(or_intror Te)eq_refl Sp Floor Cap(Yg6 o en e ev rec eq_refl I))as Im.
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:Ya x(strlit "addr")target)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
apply(Yg6 o last z ev rec Frame).
pose proof(Ya6 _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
exact(Yi4n input ctxt s0 k x last o ev rec target ret lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Post)U P Tail ltac:(lia)Fr Gap Key(Ycm mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Rm)(Yg6 o mid x ev rec eq_refl Im)).
Qed.
Lemma Yi4q input ctxt s0 k lower(a u h o:S)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a body h ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "account_deployable")args ->YTy(before_mark mark body)h(strlit "account_deployable")deploy_seed ->Yhn(before_mark mark body)h(qbb o ev rec)site(strlit "account_deployable")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
destruct(Ysb a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yh(strlit "account_deployable")=Some([(strlit "addr",One)],(Yi guestFn_account_deployable,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
pose proof(Yn _ _ _ _ _ _ Site Rp)as Re.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
- exact(Yi4p input ctxt s0 k _ z o ev rec rv lower D Re U P Body Low Fe Gap(Seeds site args x _ ls rt Here Route Enter)(Ypi o x _ ev rec eq_refl Ix)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjE(Yi guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl).
Qed.
End QcLi.
Module QcLj.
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
Import QcLP Qkp Qbe QT QxU Qss QU Qnm QaJ Qap QbEa QFy Qsc Qbp Qaj QbNM QVD QjX QrR QpP Qsi QQ QbS Qbk Qab Qai Qao QJ Qbu Qaa QXZ QaI QN Qb9P QkC QG Qam.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
Import QcLQ QVS QhC SiteTracker QcLR QcLi Qan QbZc QaR QgB QnS.
Import alignment.
Theorem Yi4r input ctxt s0 k(en z o:state 64 HostMemory.HostMemory)ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_is_account_alive)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YH ev ->w2n rec+104<=w2n ev ->Yao en bs pl rows n bo arr tx log builder msg fence first ->forall key,YGz true en tx key ->Ya en(strlit "addr")key ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->qbb o ev rec en ->qbb o ev rec z.
Proof.
intros D start At0 U P Run Low Fe Gap RM key Kp Ka Sp SpLo SpRec(Bs&Ps).
assert(C0:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At0)as Men.
pose proof Men as Me;pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yi body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Ka in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yi guestFn_is_account_alive)en(Yi guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yi body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yi guestFn_get_account_optional)in Run end.
destruct(evaluate(Yi guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Ya6 _ _ _ _ _ _ _ _ At Whole B)as Tl.
pose proof(YRx en x _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl)as Rx.
pose proof(readable_frame true en x tx key eq_refl Kp)as Phase.
assert(Sy:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord sp))by exact(Yi42 x y sp _ Me Sp B).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YQ _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydq _(YbV 12)_ Check u last _(proj1 My)Rest)as Data.
assert(High:forall a,w2n rec<=w2n a ->memory last a=memory en a).
{ intros a A0;rewrite(f_equal fst Data:memory last=memory u).
exact(Yi3p input ctxt s0 k x y key _ a sp lower bs pl rows n bo arr tx log builder msg fence first D(Yn _ _ _ _ _ _ At0 At)Rx Phase eq_refl Sp ltac:(lia)ltac:(lia)U P B ltac:(lia)). }
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals last)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(Y5M en _ _(proj1 Men)Whole _(or_introl eq_refl)).
+exact(Y5M en _ _(proj1 Men)Whole _(or_intror(or_introl eq_refl))).
+exact(Y5M en _ _(proj1 Men)Whole _(or_intror(or_intror(or_introl eq_refl)))).
+exact(Y5M en _ _(proj1 Men)Whole _(or_intror(or_intror(or_intror eq_refl)))).
+rewrite(f_equal snd Data:globals last=globals u);transitivity(Some(ValWord sp));[exact Sy|symmetry;exact Sp]. }
exact(Ypi o last _ ev rec eq_refl(YCh o en last ev rec Fe Gap Gk High Bs Ps)).
Qed.
Lemma Yi4s input ctxt s0 k lower(a u h o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a body h ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "is_account_alive")args ->YTy(before_mark mark body)h(strlit "is_account_alive")Y6g ->Yhn(before_mark mark body)h(qbb o ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
destruct(Ysb a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
pose proof(Yn _ _ _ _ _ _ Site Rp)as Re.
destruct(Seeds site args x _ ls rt Here Route Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(Ypi o x _ ev rec eq_refl Ix).
destruct(YeX _ ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(Yi4r input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first
D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YoO(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(YhT(strlit "is_account_alive")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
Definition Yi4t(s:state 64 HostMemory.HostMemory):=exists bs pl rows n bo arr tx log builder msg fence first addr owns,w2n YG<=w2n bs/\YdR s bs pl rows n bo arr tx log builder msg fence first/\
Y7 s bs tx msg fence first owns/\owns addr 24/\aligned 3 addr/\Ya s(strlit "addr")addr.
Lemma Yi4u s:Yi4t s ->deploy_seed s.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&addr&owns&Floor& (RM&Cache&Read) &Own&Room&Al&Addr).
destruct(YUH s bs tx msg fence first addr(ex_intro _ owns(conj Own Room))Al Read)as(Tk&Bk).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
exact(conj Floor(conj RM(conj Tk(conj Bk Addr)))).
Qed.
Lemma Yi4v s:deploy_seed s ->Y6g s.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&addr&_&RM&Tk&_&Addr).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
exact(conj RM(conj(or_intror Tk)Addr)).
Qed.
End QcLj.
Module QcLk.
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
Import QaA Qhe Qb8q Qb8H QbN7 Qbd QSn Qadd QcK QY QT QU Qsq Qp2 QQ Q2A Qb9 Qade QFF QWp Qoy QI9 Qb8E Qbh QaI QaR QN Qaq Qas QnQ QaQ Qae Qbq QaW Qcp.
Open Scope N_scope.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Local Opaque evaluate Yh guestAst.
 
Lemma Yi4w {F}(x:state 64 F)bs tx msg fence first ca hp row:let spec:=Build_record_table 152 20 24 4 in
Ycb x bs tx msg fence first ca ->Yj x msg 152=panSem.Word(Yx row) ->Yo x hp ->Ybd x hp row ->YIZ hp row ca.
Proof.
intros spec(Al&_&owns& (top&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&_&_&T&Group&_&Bounds) &Own)Slot H Ready.
pose proof(Yc3 x hp top H Ptr)as Eq;subst top.
destruct(Ybn x msg message_access_rows warm spec T(or_introl eq_refl))as(pre&actual&post&Ord& (Field&Bytes&_)).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;right;rewrite Ord;apply in_elt).
destruct(proj1 Group actual I)as(R&Apart).
assert(Eq:row=actual)by(apply(Ya8 x hp hp row actual Ready R);pose proof(proj2 Field)as B;change(Yj x msg 152=panSem.Word(Yx actual))in B;rewrite Slot in B;now injection B).
subst actual;destruct(Bounds ca 24 Own)as(_&_&End).
change(Yau row=20)in Bytes.
refine(YeeK hp row ca 3 Al ltac:(lia)End _).
intros b len c n[-> ->]Seg;exact(Apart ca 24 c n Own Seg).
Qed.
Theorem Yi4x {F}(s t:state 64 F)bs tx msg fence first r hp key value ret(owns:word 64->N->Prop):owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->Y7 s bs tx msg fence first owns ->warm_binding s msg r ->YaP s hp r ->Yo s hp ->YIZ hp r key ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Y7 t bs tx msg fence first owns/\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a) /\
Yf4O s t tx hp/\exists top,Yo t top/\w2n hp<=w2n top.
Proof.
intros BsOwn TxOwn FenceOwn M(h0&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Slot Row H Q ArgD Key Val Run.
pose proof(Yc3 s hp h0 H Ptr)as E;subst h0.
destruct(YfyO s msg r Slot)as(spec&Member&AtSlot).
destruct(Ybn s msg _ _ spec Warm Member)as(pre&target&post&WarmEq& ((_&Dptr) &_)).
rewrite AtSlot in Dptr;injection Dptr as Di.
set(front:=(old++fresh)++pre).
assert(Eq:(old++fresh)++warm=front++target::post)by(unfold front;rewrite WarmEq;repeat rewrite<-app_assoc;reflexivity).
assert(Iw:List.In target warm)by(rewrite WarmEq;apply in_elt).
assert(It:List.In target((old++fresh)++warm))by(apply in_or_app;now right).
assert(target=r)by exact(Ya8 s hp hp target r(proj1(proj1 Gr target It))(proj1 Row)(eq_sym Di)).
subst target.
pose proof(Ykr s t hp r key value ret(proj1 Row)H Max M ArgD Key Val Run)as Keep.
assert(Mutable:Yf4O s t tx hp).
{ intros off q I SlotQ Tr b len a Seg Cell.
destruct(YWG off I)as(specQ&InSpec&Mut&E);subst off.
destruct(Ybn s tx tx_rows fresh specQ Tx InSpec)as(preR&row&postR&Parts& (Sq&_)).
assert(Iq:List.In row(old++fresh))by(apply in_or_app;right;rewrite Parts;apply in_elt).
assert(Im:List.In row((old++fresh)++warm))by(apply in_or_app;now left).
assert(row=q)by(apply(Ya8 s hp hp row q(proj1(proj1 Gr row Im))(proj1 Tr));pose proof(proj2 Sq);congruence).
subst row.
assert(Ne:Yx r<>Yx q)by(intro Bad;exact(Yf2W(old++fresh)warm q r ND Iq Iw(eq_sym Bad))).
pose proof(proj2 Gr r q It Im Ne)as Peer.
destruct(proj1 Tr)as(Base&_&Str&Rep).
destruct(Ycw s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
exact(Keep b len a Low Size End(proj1(Yfk _ _)Peer b len Seg)Cell). }
rewrite Eq in Gr,ND.
destruct(YoX s t hp ret M H A Max Run)as(_&top&P&Al&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Next:exists arrays,Yc1 t top owns(front++YdD r arrays::post) /\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a).
{ destruct(YeKl s t hp r key value ret Row H A Max Q M ArgD Key Val Run)as[Same|(ns&ord&stop&Ps&_&Grown)].
- exists(table_arrays_at r);replace(YdD r(table_arrays_at r))with r by(destruct r;reflexivity).
pose proof(YqT _ _ _ _ Same(proj1 Span))as New.
exact(YdFt s t hp top owns front r post Gr ND(proj1 Span)Bounds Dom Byte(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound))) (proj2(proj2(proj2(proj1 New))))).
- pose proof(Yc3 t top stop P Ps)as E;subst stop.
exists(table_arrays_at(relocated_row r hp ns ord)).
exact(YdFv s t hp top owns front r post ns ord Gr ND(proj1 Span)Bounds Dom Byte(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound))) (proj1 Grown)). }
destruct Next as(arrays&Group&W).
split;[|split;[exact W|split;[exact Mutable|exists top;exact(conj P(proj1 Span))]]].
pose proof(YB9 s t ret M Run)as Gl.
exists top,old,fresh,(pre++YdD r arrays::post).
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(YUA t msg _ pre r post arrays);rewrite<-WarmEq.
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold YB;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*replace((old++fresh)++(pre++YdD r arrays::post))with(front++YdD r arrays::post)by(unfold front;repeat rewrite<-app_assoc;reflexivity).
split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
End QcLk.
Module QcLl.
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
Import QV6 QaA QaB QU7 Qhe Qb6 Qfo QY QT QU QcLk Qlx Qap QgB QaH Quu QQ QgH QSw Qbl Qac Qbm QaR QN Qas Qaz QaQ QcY QhO Qae Qcp Q68 QWV QkL Qee.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma Yi4y {F}(s t:state 64 F)child tab key:mapped s ->Ya s(strlit "contract_address")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yan s child 168 tab ->evaluate(YtS,s)=(None,t) ->exists setter_entry fin rv,Yl setter_entry=Yl s/\Yl t=Yl fin/\locals t=locals s/\
Ya setter_entry(strlit "t")tab/\Ya setter_entry(strlit "key")key/\
Ya setter_entry(strlit "value")(n2w 1) /\
evaluate(Yi guestFn_htab_set,setter_entry)=(Some(panSem.Return rv),fin).
Proof.
intros M K Ev(D&Slot)Run.
destruct(Yc5 s t None _ _ Run)as(b&ls&sh&ret&z& (vs&Args&Look&_) &Call&Outer&Names).
cbn[QU7.YnY extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),entry)=(Some(panSem.Return ret),z))in Call;destruct(YaD warm_mark _ entry z ret eq_refl Call)as(mid&Write&End).
assert(EndFrame:Yl z=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Yc5 entry mid None _ _ Write)as(pc&l&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval entry)[Ygp 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeI entry child 168 tab Ev D Slot)in Read.
change(eval entry(Var Local(strlit "addr")))with(Some(ValWord key))in Read;injection Read as<-.
assert(Fs:FLOOKUP Yh(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(panSem.code entry)with(panSem.code s)in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(setter_entry:=st)in*end.
exists setter_entry,fin,rv.
split;[reflexivity|split;[now rewrite Outer,EndFrame,Inner|split;[exact Names|]]].
exact(conj eq_refl(conj eq_refl(conj eq_refl SetCall))).
Qed.
Theorem Y7b {F}(s t:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first ca:mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 168=Yj s msg 152 ->YjQ s msg 152 ->Ya s(strlit "contract_address")ca ->Ycb s bs tx msg fence first ca ->YdR s bs pl rows n bo arr tx log builder msg fence first ->evaluate(YtS,s)=(None,t) ->locals t=locals s/\Ycb t bs tx msg fence first ca/\
YdR t bs pl rows n bo arr tx log builder msg fence first/\
YeT s t bs tx msg fence first.
Proof.
intros M Fr Ev Link Tr K Created I Run.
destruct(proj1 I)as(hp&old&fresh&warm&Ptr&_).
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
set(O:=YS bs pl rows n bo arr tx log builder fence first).
assert(Pass:YeT s t bs tx msg fence first).
{ intros X Old.
set(Both:=fun b len=>O b len \/X b len).
pose proof(Yij en bs tx msg fence first O X Rm(Ya4 s en _ _ _ _ _ Entry X Old))as Joined.
exists Both;split;[|intros;now right].
refine(Yhg fin t bs tx msg fence first Both Exit _).
refine(proj1(Yi4x en fin bs tx msg fence first r hp ca(n2w 1)rv Both _ _ _
Me Joined(or_introl SlotE)Re H Query Tab Key V SetCall)).
- left;left;left;left;split;reflexivity.
- left;left;right;split;reflexivity.
- left;right;split;reflexivity. }
split;[exact Names|split;[exact(YR6 s t bs tx msg fence first ca Pass Created)|]].
split;[|exact Pass].
destruct(Pass O(proj1 I))as(Y&Rt&Inc).
refine(Yfp fin t _ _ _ _ _ _ _ _ _ _ _ _ Exit(conj _(conj _ _))).
+exact(Yej fin bs tx msg fence first O Y(Yhg t fin bs tx msg fence first Y(eq_sym Exit)Rt)Inc).
+exact(Ydbr en fin bs pl rows n bo arr tx log builder msg fence first(YE bs)warm_fields(Build_record_table 152 20 24 4) (Yx r)ca(n2w 1)rv
Rm Cache(or_introl eq_refl)eq_refl SlotE Me Tab Key V SetCall).
+exact(Ydep en fin bs pl rows n bo arr tx log builder msg fence first(Yx r)ca(n2w 1)rv Rm Idx SlotE Me Tab Key V SetCall).
Qed.
End QcLl.
Module QcLm.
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
Import QXo QaA QbI QaB QY QT QU Qkd Qcx Qap Qbp QbNM QjX QrR Qsi QQ Qbl Qj0 Qao Qac Qby QhC Qbm QzI Qjq QaI QN QkC Qas SiteTracker QaQ QcY QhO Qae Qbq Q68 Qad.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
 
Theorem Yi4z {F}(s t o:state 64 F)ev rec r hp addr ret:YH ev ->w2n rec+104<=w2n ev ->w2n Yz<=w2n rec ->mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 168=Word(Yx r) ->Ybd s hp r ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "addr")addr ->qbb o ev rec s ->evaluate(Yi guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->qbb o ev rec t.
Proof.
intros Fr Gap HL M Ev S168 Row Hp Lim Addr(Bs&Ps)Run.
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
assert(Men:mapped en)by exact M.
pose proof(YLl en fin hp r addr(n2w 1)rv(YBu s en hp r eq_refl Row)Hp Lim Men eq_refl eq_refl eq_refl SetCall)as High.
pose proof(YWB en fin _(proj1 Men)SetCall)as G.
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
destruct(YCh o s fin ev rec Fr Gap G(fun a A=>High a ltac:(lia))Bs Ps)as(Bf&Pf).
exact(Yg6 o fin t ev rec FrT(conj Bf Pf)).
Qed.
Definition Yi50(s:S)ev:=exists hp r,Yj s ev 168=Word(Yx r) /\ Ybd s hp r/\
Yo s hp/\ w2n hp<=w2n Yz.
Lemma Yi51(s:S)ev bs pl rows n bo arr tx log builder msg fence first:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yj s ev 168=Yj s msg 152 ->Yi50 s ev.
Proof.
intros(hp&old&fresh&warm&Hp&_&Lim&_&_&_&_&_&_&_&_&_&Warm&Group&_)Link.
destruct(Ybn s msg message_access_rows warm(Build_record_table 152 20 24 4)Warm(or_introl eq_refl))as(pre&r&post& -> & (_&Cell) &_).
exists hp,r;split;[rewrite Link;exact Cell|].
split;[|exact(conj Hp Lim)].
refine(proj1(proj1 Group r _));apply in_or_app;right;apply in_or_app;right;now left.
Qed.
Definition YV7:=match before_mark gc_m2 YgO with Seq _ b=>b|_=>panLang.Skip end.
Lemma Yi52(s o:S)ev rec site args:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yi50 s ev ->YN site(strlit "warm_address")args ->Yhn(before_mark gc_m2 YgO)s(qbb o ev rec)site(strlit "warm_address")args.
Proof.
intros M Fe Gap(hp&row&Cell&Ready&Hp&Lim)Here x p ls rt r z Route Ix Enter Body Fl.
change(lreach(Seq(panLang.Call(Some(None,None))(strlit "warm_address")
[Var Local(strlit "contract_address")])YV7)s site x)in Route.
assert(E:x=s).
{ destruct(YeD _ _ _ _ _ Route)as[[_ E]|[L|(u&_&L)]];[exact E| |].
- destruct(YeQJ _ _ _ _ _ _ L)as[[_ E]|(dst&tag&key&h&body&ls' &rt' &exn&u&sh&Eq&_)];[exact E|discriminate Eq].
- exfalso;exact(YgF _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)). }
subst x.
destruct Enter as(vs&_&Look&_).
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
destruct(Yd2 _ _ _ _ _ _ _ _ Fn Look)as(addr&_&Addr& ->).
set(en:=set_locals ls(dec_clock s))in*.
pose proof(proj1(proj1 Ix))as Ex.
destruct(YeX s ev rec Ex)as(sp&_&Low&High).
assert(HL:w2n Yz<=w2n rec)by(change(w2n Yz)with scratchStart;lia).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(Yi4z en z o ev rec row hp addr rv Fe Gap HL M(proj1(proj1 Ex))Cell(YBu s en hp row eq_refl Ready)Hp Lim Addr(Ypi o s en ev rec eq_refl Ix)Body).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y2y en z ex(proj1 M)Body).
Qed.
End QcLm.
Module QcLn.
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
Import QbI QU7 Qhe Qb6 QY QT QU Qkd QcLj QcLR QcLl QcLm Qlx Qan Qcx Qap Qbp QaF QgB Quu Qsi QQ Qab QVS Qbl Qj0 QJ Qac Qby Qjq QN SiteTracker Qaz.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Import Qa6 Qee.
Definition Yi53(s:S)ev:=exists bs pl rows n bo arr tx log builder msg fence first ca,YH ev/\FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\
Yj s ev 168=Yj s msg 152/\YjQ s msg 152/\
Ya s(strlit "contract_address")ca/\Ycb s bs tx msg fence first ca/\
YdR s bs pl rows n bo arr tx log builder msg fence first/\w2n YG<=w2n bs/\Yak bs tx/\
exists sp sender,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\
Ya s(strlit "sender_address")sender/\Ycv bs tx msg fence first s sender.
Definition Yi54(t:S):=exists bs pl rows n bo arr tx log builder msg fence first ca,w2n YG<=w2n bs/\YdR t bs pl rows n bo arr tx log builder msg fence first/\
Ycb t bs tx msg fence first ca/\Ya t(strlit "contract_address")ca/\
w2n bs<=w2n(YE bs) /\exists ev,YH ev/\YF t ev.
Lemma Yi55(s t:S)ev:mapped s ->Yi53 s ev ->evaluate(YtS,s)=(None,t) ->Yi54 t.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&Fr&Ev&Link&Tr&K&Key&I&Floor&Order&_)Run.
destruct(Y7b s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Key I Run)as(Names&KeyT&It&_).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
refine(conj Floor(conj It(conj KeyT(conj _(conj _ _)))));[unfold Ya;rewrite Names;exact K|pose proof(proj1 Order);lia|].
exists ev;split;[exact Fr|].
destruct(Yi4y s t ev(Yaa(memory s)ev 168)ca M K Ev(conj(Ycg s ev 168 M Fr ltac:(lia)eq_refl)(Ybp s ev 168))Run)as(en&fin&rv&Entry&Exit&_&_&_&_&Call).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
unfold YF;rewrite(f_equal globals Exit:globals t=globals fin),
(YWB en fin _(proj1 Me)Call _(or_introl eq_refl)),
(f_equal globals Entry:globals en=globals s);exact Ev.
Qed.
Lemma Yi56(s:S)f p ls rt expected:mapped s ->Yi54 s ->FLOOKUP Yh f=Some([(strlit "addr",One)],(expected,One)) ->QJ.entry_call s f QU7.YnY p ls rt ->Yi4t(set_locals ls(dec_clock s)).
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&Floor&Ix&Created&K&_)Fn(vs&Args&Look&_).
rewrite(proj1 M)in Look.
destruct(Yd2 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr&_).
cbn[QU7.YnY extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s)).
destruct(Yca s en bs tx msg fence first ca(Ya4 s en _ _ _ _ _ eq_refl)Created)as(Al&_&X&R&Own).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,X.
exact(conj Floor(conj(Yfp s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(conj R(conj Own(conj Al Addr))))).
Qed.
Definition Yi57:=match YV7 with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma Yi58(s:S)ev:mapped s ->Yi53 s ev ->YTy(before_mark gc_m2 YgO)s(strlit "is_account_alive")Y6g.
Proof.
intros M Seed site args x p ls rt Here Route Enter.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Route))as Mx.
change(lreach(Seq YtS YV7)s site x)in Route.
destruct(YeD _ _ _ _ _ Route)as[[->_]|[L|(u&Warm&L)]].
- contradiction.
- exfalso;exact(YgF _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QU7.YnY Yi57)u site x)in L.
destruct(YgU _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&z&_&_&_&_&Rest)].
+pose proof(proj2 Here)as Eq;subst args.
apply Yi4v;apply Yi4u.
exact(Yi56 u(strlit "is_account_alive")p ls rt(Yi guestFn_is_account_alive)Mx(Yi55 s u ev M Seed Warm)ltac:(vm_compute;reflexivity)Enter).
+exfalso;exact(YgF _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)).
Qed.
End QcLn.
Module QcLo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import Qaz QT QN QQ Qap QaI Qau Qad Qsc Qss.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Import QVD QjX QbNM QFy Qa2 Qkx QajA QkC Qkp QxU.
Import SourceSemantics.
Import QcLD QrR Qsi QG Qai Qan QeI Qa6 QU Qaj Qab Qaa QJ Qjt Qac Qgl Qjh QbS QbXi Qam QbHQ QgG QG6.
Import Qpg QbNK Qb5 Qby QZ Qcx QY Ql9 Qlx Qas QiK Qb8V QgB.
Lemma Yi59 {F}(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:YfV s ev rec ev bs pl rows n bo arr tx log builder msg fence first ->YjQ s msg 152/\YjQ s msg 160.
Proof.
intros(_&_&_& (L&H) &a&b&RM& (floor&Rows) &_).
split;intros hp Ptr;destruct(YxR s bs tx hp msg fence first _ ev floor a b RM Ptr Rows L H)as(A&B&_&_&Ra&Rb&_).
- exists a;split;[rewrite A,L;apply Ybp|exact Ra].
- exists b;split;[rewrite B,H;apply Ybp|exact Rb].
Qed.
Lemma Yi5A {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:YH ev ->w2n rec<=w2n ev ->YfV s ev rec ev bs pl rows n bo arr tx log builder msg fence first ->Y8 t ->
(forall k,List.In k frame_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall addr,w2n rec<=w2n addr ->memory t addr=memory s addr) ->
(forall off,off=152 \/off=160 ->Yj t msg off=Yj s msg off) ->Yao t bs pl rows n bo arr tx log builder msg fence first ->YbW t msg 152 ->YbW t msg 160 ->YfV t ev rec ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fe Gap(_& (fp&sp&Fp&Sp&Bound) &St& (L&H) &_)Arena Keys Hi Slots RM W1 W2.
assert(Links:Ybg t ev msg).
{ pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof.
unfold Ybg,Yaa in*;unfold Yj in Slots.
split;rewrite Hi by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);rewrite Slots by auto;assumption. }
split;[exact Arena|split].
- exists fp,sp;rewrite !Keys by(cbn;tauto);auto.
- exact(conj(Yfyq s t ev rec(w2n rec)Fe Gap Keys Hi St)
(conj Links(Yf8E t ev bs pl rows n bo arr tx log builder msg fence first RM Fe Links W1 W2))).
Qed.
End QcLo.
Module QcLp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import Qaz QT QN QQ Qap QaI Qau Qad Qsc Qss.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Import QVD QjX QbNM QFy Qa2 Qkx QajA QkC Qkp QxU.
Import SourceSemantics.
Import QcLD QrR Qsi QG Qai Qan QeI Qa6 QU Qaj Qab Qaa QJ Qjt Qac Qgl Qjh QbS QbXi Qam QbHQ QgG QG6.
Import Qpg QbNK Qb5 Qby QZ Qcx QY Ql9 Qlx Qas QiK Qb8V QgB.
Import QcLo QajF QbGN QXZ Qaj4.
Local Abbreviation gc:=(Yi guestFn_get_code).
Theorem Yi5B input ctxt s0 k(en z:state 64 HostMemory.HostMemory)ev rec ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start gc en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(gc,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YH ev ->w2n rec<=w2n ev ->Yak bs tx ->YfV en ev rec ev bs pl rows n bo arr tx log builder msg fence first ->YdR en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord(YE bs)) ->YfV z ev rec ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Run Low Fe Gap(Lo&Hi)Live(RM&Cache&Ix)Sk.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Men.
pose proof Live as(Arena& (fp&sp&Fp&Sp&_&SpRec) &_&Links&a&b&_& (floor&Rows) &_).
pose proof Arena as(hp&f&top& (_&_&Top) &_&_&Bot&Bound&_).
rewrite Sp in Top;injection Top as<-.
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory en addr).
{ intros q H;apply(Ydds en z bs pl rows n bo arr tx log builder msg fence first ret RM Lo Hi Men Sk Run).
change(scratchStart<=w2n q);lia. }
assert(Slots:forall off,off=152 \/off=160 ->Yj z msg off=Yj en msg off).
{ pose proof RM as(h&old&fresh&warm&_&_&Limit&_&_&Fence&End&First&_).
intros off I;unfold Yj;apply(Yfen en z bs pl rows n bo arr tx log builder msg fence first ret RM Lo Hi Men Sk Run);rewrite Yq by(change(dimword 64)with 18446744073709551616;change(w2n Yz)with 2952790016 in Limit;lia);lia. }
destruct(YdeA en z bs pl rows n bo arr tx log builder msg fence first ret floor ev a b
Men RM Sk Lo Hi Fe Rows Links Run)as(next&A&B&_&_&Ra&Rb&_).
pose proof(proj1(Ydc2 en z bs pl rows n bo arr tx log builder msg fence first ret RM Cache Lo Hi Men Sk Run))as Rz.
refine(Yi5A en z ev rec bs pl rows n bo arr tx log builder msg fence first Fe Gap Live(YgBZ input ctxt s0 k lower en z gc _ D U P At Yi3N Yi3O Run Logic.I Low Arena)
(Yi3L en z _(proj1 Men)Run)High Slots Rz _ _).
pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof.
- exists next,a;split;[|exact Ra].
rewrite Slots by auto;rewrite A,Ybp,<- (proj1 Links);unfold Yaa;rewrite High by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity.
- pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof.
exists next,b;split;[|exact Rb].
rewrite Slots by auto;rewrite B,Ybp,<- (proj2 Links);unfold Yaa;rewrite High by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity.
Qed.
End QcLp.
Module QcLq.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import Qaz QT QN QQ Qap QaI Qau Qad Qsc Qss.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Import QVD QjX QbNM QFy Qa2 Qkx QajA QkC Qkp QxU.
Import SourceSemantics.
Import QcLD QrR Qsi QG Qai Qan QeI Qa6 QU Qaj Qab Qaa QJ Qjt Qac Qgl Qjh QbS QbXi Qam QbHQ QgG QG6.
Import Qpg QbNK Qb5 Qby QZ Qcx QY Ql9 Qlx Qas QiK Qb8V QgB.
Import QcLo Qbqn QS1 QbqR Qae.
Local Abbreviation ga:=(Yi guestFn_get_account).
Theorem Yi5C input ctxt s0 k(en z:state 64 HostMemory.HostMemory)ev rec ret lower bs pl rows n bo arr tx log builder msg fence first key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start ga en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(ga,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YH ev ->w2n rec<=w2n ev ->w2n YG<=w2n bs ->YfV en ev rec ev bs pl rows n bo arr tx log builder msg fence first ->YdR en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")key ->w2n Yz<=w2n key ->w2n key+20<=dimword 64 ->YfV z ev rec ev bs pl rows n bo arr tx log builder msg fence first/\
YdR z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Run Low Fe Gap Floor Live(RM&Cache&Ix)Ka HighKey Fit.
pose proof Live as(Arena& (fp&sp&Fp&Sp&_&SpRec) &_).
pose proof Arena as(hp&f&top& (_&_&Top) &_&_&Lo&Bound&_).
rewrite Sp in Top;injection Top as<-.
assert(SpLo:scratchStart<=w2n sp)by lia.
pose proof(Yf5 en bs tx key Ix(or_introl(conj HighKey Fit)))as(Kp&_).
assert(C0:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Men.
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory en a)by(intros a A;exact(Y3i input ctxt s0 k en z ret a sp lower bs pl rows n bo arr tx log builder msg fence first D At RM key Kp Ka Sp ltac:(lia)ltac:(lia)U P Run Low)).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(Ys7 en z _(proj1 Men)Run _(or_introl eq_refl)).
+exact(Ys7 en z _(proj1 Men)Run _(or_intror(or_introl eq_refl))).
+exact(Ys7 en z _(proj1 Men)Run _(or_intror(or_intror(or_introl eq_refl)))).
+exact(Ys7 en z _(proj1 Men)Run _(or_intror(or_intror(or_intror eq_refl)))).
+pose proof(YKR en z sp ret Men Sp Run)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
assert(Pin:Yoo en en bs tx msg).
{ split;[exact(conj Cache(conj Ix(Yi59 en ev rec bs pl rows n bo arr tx log builder msg fence first Live)))|auto]. }
destruct(Yh6o en input ctxt s0 k en z key lower bs pl rows n bo arr tx log builder msg fence first ret
D At U P RM Ka(or_introl(or_intror(conj HighKey Fit)))Floor Run Low Pin)as(Rz& (Cz&Iz&A&B) &Slots).
split;[|exact(conj Rz(conj Cz Iz))].
refine(Yi5A en z ev rec bs pl rows n bo arr tx log builder msg fence first Fe Gap Live(YgBZ input ctxt s0 k lower en z ga _ D U P At YgBX YgBY Run Logic.I Low Arena)Gk High Slots Rz _ _).
all:destruct Rz as(h&old&fresh&warm&Ptr&_);exists h;auto.
Qed.
End QcLq.
Module QcLr.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import Qaz QT QN QQ Qap QaI Qau Qad Qsc Qss.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Import QVD QjX QbNM QFy Qa2 Qkx QajA QkC Qkp QxU.
Import SourceSemantics.
Import QcLD QrR Qsi QG Qai Qan QeI Qa6 QU QgB Qaj Qab Qaa QJ Qjt Qac Qgl Qjh QbS QbXi Qam QbHQ QgG QG6.
Import QcLp QcLq Quu Qpg Qah.
Theorem Yi5D input ctxt s0 k ex ef v lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_ext_code_of)ex ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->YH ev ->w2n rec<=w2n ev ->YfV ex ev rec ev bs pl rows n bo arr tx log builder msg fence first ->YdR ex bs pl rows n bo arr tx log builder msg fence first ->Yak bs tx ->Ya ex(strlit "addr")target ->w2n Yz<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yi guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->YfV ef ev rec ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Time Sponge Fe Gap Ix Ready Order Addr High Fit Run.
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
let T:=constr:(fun u:state 64 HostMemory.HostMemory=>YfV u ev rec ev bs pl rows n bo arr tx log builder msg fence first)in
assert(Same:forall x y,Yl y=Yl x ->T x ->T y)by(intros x y E;exact(YnU x y ev rec ev bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yy _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E))).
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
destruct(Yi5C input ctxt s0 k en z ev rec v1 lower bs pl rows n bo arr tx log builder msg fence first target
D(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)Fe Gap Sponge(Same ex en eq_refl Ix)
(Yfp ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ready)eq_refl High Fit)as(Iz&Rz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Same last1 ef Ft1).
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
pose proof(Yfp z en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Rz)as Ready2.
pose proof(proj1 Ready2)as RM2.
assert(In2f:reached(Yi guestFn_ext_code_of)ex(Yi guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YOE input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ In2 Run0 Body2)as Tz2.
pose proof(Yi5B input ctxt s0 k en2 z2 ev rec v2 lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ At In2)U P Body2 ltac:(lia)Fe Gap Order(Same z en2 eq_refl Iz)Ready2 Sk)as Iz2.
apply(Same last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
exact(Same u2 last2(YjL _ _ _ _ Tail2)(Same z2 u2 eq_refl Iz2)).
Qed.
End QcLr.
Module QcLs.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcQ QTS QHu Qar QT QU QYF Q5g QEB Qbc Qax Qap QAU QgB Q8w Qbj Qbw QG6 QQ Qfq QE1 Q2z Q8g QbGX Q8L Qao QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbcS Qbm Qab Qaa Qaf QjI QK6 Qac Qah QcLC QcLB Qam Qpg QAs QbF2 QbcR.
Example price_setup_route op:(op=244 \/op=250) ->route_to price_site price_leaf Y12(Yog op)=Some(YgcC op).
Proof. intros[->| ->];reflexivity. Qed.
End QcLs.
Module QcLt.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QT QYF Qax QQ QbRP Qao QJ Qk7 QN QAs QEs QbRO.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Import Qab QU QHu ReachKey QXY QjI Qpg QK6 QbRN Qsi Qah Qac Qap Qad Qaa Qaf.
Import QbF2 Qbe Qada QEk QE0 QbU.
Definition Yi5E f:=bool_decide(strlit "charge_gas"=f) ||bool_decide(strlit "extend_memory_cost2"=f) ||arithmetic_reader 12 f.
Definition Yi5F f:=Yi5E f||bool_decide(f=strlit "calculate_delegation_cost").
Example early_warm_check op:(op=244 \/op=250) ->rrk_check wcall wcx(wlf op)Yi5F(YgV op)(Yog op)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Example early_price_check op:(op=244 \/op=250) ->rrk_check QbF2.price_site QbF2.YfbR(wlf op)Yi5F(YgV op)(Yog op)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Theorem Yi5G {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let P:=fun u=>YfV u ev rec root bs pl rows n bo arr tx log builder msg fence first in
forall site f args,Yi5E f=true ->YN site f args ->YdFb(Yog op)s P site f args.
Proof.
intros M Fr Root Sep P site f args Check Here;unfold Yi5E in Check;apply orb_true_iff in Check as[Effect|Pure].
+apply orb_true_iff in Effect as[X|X];apply bool_decide_spec in X;intros x b ls rt rv t At Px Enter Run;eapply(YdFo op s ev rec root bs pl rows n bo arr tx log builder msg fence first site f args M Fr Root Sep ltac:(intuition congruence)x b ls rt(Some(panSem.Return rv))t At Px Enter Run Logic.I);intuition congruence.
+intros x p ls rt rv t At Px Enter Run;destruct Enter as(vs&A&Look&_);pose proof(YP _ _(proj1 M)_ _ At)as C;rewrite C in Look.
pose proof(YbV 12 f Pure vs p ls rt Look(set_locals ls(dec_clock x))t _ C Run)as E.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);exact(YnU x t ev rec root bs pl rows n bo arr tx log builder msg fence first E D B Px).
Qed.
Theorem Yi5H {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
(op=244 \/op=250) ->mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let P:=fun u=>YfV u ev rec root bs pl rows n bo arr tx log builder msg fence first in(forall site args,YN site(strlit "calculate_delegation_cost")args ->YdGT(Yog op)s P(YgV op)(ev+n2w 240)%w site(strlit "calculate_delegation_cost")args) ->P s ->Ya s(YgV op)(ev+n2w 240)%w ->forall mark allow,forallb(YaG mark allow)(functions guestAst)=true ->rrk_check mark allow(wlf op)Yi5F(YgV op)(Yog op)=true ->forall site t,reached(Yog op)s site t ->mark site=true ->P t/\Ya t(YgV op)(ev+n2w 240)%w.
Proof.
intros Op M Fr Root Geo P CD Ps Key mark allow Closed Check site t R Mk.
assert(Tr:forall x y:state 64 F,Yl y=Yl x ->P x ->P y).
{ intros x y E;apply(YnU x y ev rec root bs pl rows n bo arr tx log builder msg fence first);
[exact(f_equal(@Yy _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Yi5G op s ev rec root bs pl rows n bo arr tx log builder msg fence first M Fr Root Geo)as Call.
assert(Leaves:forall q,wlf op q=true ->forall x y,reached(Yog op)s q x ->P x ->Ya x(YgV op)(ev+n2w 240)%w ->evaluate(q,x)=(None,y) ->P y).
{ intros q L x y Rq Px Kx E;unfold wlf in L;apply orb_true_iff in L as[L|L].
- exact(YdGW op s ev rec root bs pl rows n bo arr tx log builder msg fence first q M Fr Root Geo L x y Rq Px E).
- apply YgBf in L;subst q.
exact(YdGt x y _ ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M Rq)Fr Root Px Kx E). }
assert(Calls:forall site' f args,Yi5F f=true ->YN site' f args ->YdGT(Yog op)s P(YgV op)(ev+n2w 240)%w site' f args).
{ intros site' f args A Here;unfold Yi5F in A;apply orb_true_iff in A as[A|A].
- intros x b ls' rt' rv y Rx Px _ En E;exact(Call site' f args A Here x b ls' rt' rv y Rx Px En E).
- apply bool_decide_spec in A;subst f;exact(CD site' args Here). }
destruct(YgBc mark allow(wlf op)Yi5F(YgV op)(Yog op)s P(ev+n2w 240)%w
Tr Leaves Calls Closed(Yog op)Check s site t(proj1 M)(reached_root _ _)Ps Key R Mk)as(Pt&Kt).
exact(conj Pt Kt).
Qed.
End QcLt.
Module QPi.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcQ QTS QHu Qar QT QU QYF Q5g QEB Qbc Qax Qap QAU QgB Q8w Qbj Qbw QG6 QQ Qfq QE1 Q2z Q8g QbGX Q8L Qao QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbcS Qbm Qab Qaa Qaf QjI QK6 Qac Qah QcLC QcLB Qam Qpg QAs QbF2 QbcR.
Import Qaj Qad Quu Qai Qan Qa6 QajV QG QbS.
Import SourceSemantics Parameters.
Import extra.
Import QaI QQY QcLE.
Import QRH QZ Qsi QaM.
Import Qadt QcLt QXY.
 
Definition YrM {F} main(start:state 64 F)(P:state 64 F->Prop):=forall site x args ls rt,reached main start site x ->YN site(strlit "calculate_delegation_cost")args ->QJ.entry_call x(strlit "calculate_delegation_cost")args YiW ls rt ->let en:=set_locals ls(dec_clock x)in P en ->forall pc l sh v y,QJ.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]pc l sh ->evaluate(pc,set_locals l(dec_clock en))=(Some(panSem.Return v),y) ->P y.
Lemma Yi5I {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YH root ->let P:=fun u=>YfV u ev rec root bs pl rows n bo arr tx log builder msg fence first in
YrM(Yog op)s P ->forall site args,YN site(strlit "calculate_delegation_cost")args ->YdGT(Yog op)s P(YgV op)(ev+n2w 240)%w site(strlit "calculate_delegation_cost")args.
Proof.
intros M Ev Root P Code site args Here x p ls rt rv t R Px _ Entry Run.
pose proof(path_mapped _ _ _ _ M R)as Mx.
set(en:=set_locals ls(dec_clock x))in*.
assert(Pen:P en)by(exact(YnU x en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Px)).
pose proof Entry as(vs&_&L&_).
assert(Fd:FLOOKUP Yh(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiW,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fd L)as ->.
apply(YdGg en t ev rec root bs pl rows n bo arr tx log builder msg fence first rv Mx Ev Root Pen Run).
exact(Code site x args ls rt R Here Entry Pen).
Qed.
Lemma Yi5J op main(start s x:S)name ev rec root bs pl rows n bo arr tx log builder msg fence first:
(op=244 \/op=250) ->mapped start ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let P:=fun u=>YfV u ev rec root bs pl rows n bo arr tx log builder msg fence first in
YrM main start P ->reached main start(price_and_warm name(YdGu op))s ->P s ->reached(price_and_warm name(YdGu op))s delegated_warm x ->exists key,Ya x(strlit "code_address")key.
Proof.
intros Op M Fr Root Geo P Code At Live R.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|].
assert(Fd:FLOOKUP Yh(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiW,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold price_and_warm in Edge;inversion Edge;subst;match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;pose proof Enter as(vs&Args&Lookup&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;set(en:=set_locals ls(dec_clock s))in*.
- destruct(YgcH _ _ _ _(proj1(YgcI op Op)) (Ms:mapped en)Tail eq_refl)as(Bad&_);discriminate Bad.
- match goal with R:evaluate(YiW,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,Yl y=Yl x ->P x ->P y).
{ intros x0 y E;apply(YnU x0 y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yy _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Code _ s _ ls _ At(conj eq_refl eq_refl)Enter(Same s en eq_refl Live))as Inner.
match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?z)=>pose proof(YdGn en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Root(Same s en eq_refl Live)Call Inner)as Placed;lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in*end;refine(Yi3K op mid x rv ev Op(YQ _ _ _ _ Call Ms)(YVt z mid ev rv eq_refl Placed)_ Tail)end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Yi5K input ctxt s0 k lower op z(s x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(op=244 \/op=250) ->mapped s ->YH ev ->w2n YG<=w2n bs ->Yak bs tx ->let P:=fun u=>YfV u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
P s ->YdR s bs pl rows n bo arr tx log builder msg fence first ->Ya s(YgV op)(ev+n2w 240)%w ->YrM(Yog op)z P ->reached(Yog op)z(YgcC op)s ->
(forall ls rt,QJ.entry_call s(strlit "calculate_delegation_cost")[Var Local(YgV op)]YiW ls rt ->reached QG.entry_call start YiW(set_locals ls(dec_clock s))) ->reached(YgcC op)s site x ->lower<=clock x ->YN site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls0 rt0 ->YNK(set_locals ls0(dec_clock x))bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start U Saved Op Ms Fr Floor Order P Live Ix Orig Code At Real R Low Here Ex.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
set(orig:=(ev+n2w 240)%w)in*.
assert(Range:w2n Yz<=w2n orig/\w2n orig+20<=dimword 64).
{ pose proof Fr as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
unfold orig;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(Ya2 _ _ _ _ R)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
assert(Fd:FLOOKUP Yh(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiW,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold YgcC,price_and_warm in Edge;inversion Edge;subst;match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;pose proof Enter as(vs&Args&Lookup&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;set(en:=set_locals ls(dec_clock s))in*;assert(Aen:Ya en(strlit "addr")orig)by(cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-;unfold lookup_code in Lookup;rewrite(proj1 Ms),Fd in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as Ls _;subst ls|discriminate Lookup];reflexivity);pose proof(Yis s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
- destruct(YgcH _ _ _ _(proj1(YgcI op Op)) (Ms:mapped en)Tail Mark)as(-> & ->).
destruct Here as(_& <-).
exact(Yi3d en bs pl rows n bo arr tx log builder msg fence first _ orig p ls0 rt0 Ms Floor Order Ien Aen(or_introl Range)Ex).
- match goal with R:evaluate(YiW,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,Yl y=Yl x ->P x ->P y).
{ intros x0 y E;apply(YnU x0 y ev rec ev bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yy _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Code _ s _ ls _ At(conj eq_refl eq_refl)Enter(Same s en eq_refl Live))as Inner.
pose proof(YaE _ _ _ _ Tail)as Time.
match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?y)=>change(clock x<=clock y)in Time;pose proof(YdGn en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Placed;pose proof(YdGg en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Py;destruct(Yi3b input ctxt s0 k en y lower orig rv bs pl rows n bo arr tx log builder msg fence first
D(Real _ _ Enter)U Saved ltac:(lia)Floor Ien Order Aen(proj1 Range)(proj2 Range)Call)as(Iy&Ky);lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in*end;refine(Yi3f op mid x rv ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0
Op(YQ _ _ _ _ Call Ms)Fr Floor Order(Same y mid eq_refl Py)
(Yis y mid _ _ _ _ _ _ _ _ _ _ _ _ Iy eq_refl eq_refl eq_refl)
(YVt y mid ev rv eq_refl Placed)(Ydeh y mid _ _ _ Ky eq_refl eq_refl eq_refl)_ Tail Here Ex)end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QPi.
Module Q0I.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcQ QTS QHu Qar QT QU QYF Q5g QEB Qbc Qax Qap QAU QgB Q8w Qbj Qbw QG6 QQ Qfq QE1 Q2z Q8g QbGX Q8L Qao QJ QN QcLr.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbcS Qbm Qab Qaa Qaf QjI QK6 Qac Qah QcLC QcLB Qam Qpg QAs QbF2 QbcR.
Import Qaj Qad Quu Qai Qan Qa6 QajV QG QbS.
Import SourceSemantics Parameters.
Import extra.
Import QaI QQY QcLE.
Import QRH QZ QaM.
Import QcLF QEs Qk7 QbRQ QAU Qkh.
Import QcLG QpP Qbu QaJ QPe Qb0 Qau Qb5 QiK QbU QbS.
Import QcLs Qrs QPi QcLt QbYD QbRP QbRO QbRN Qsi ReachKey QXY.
Import QbcU Qxo Qx7 Qf1.
Example paid_shapes op:(op=241 \/op=242) ->forallb(YaG(Yi3g op)outside_price)(functions guestAst)=true/\
excludes_site(Yi3g op)outside_price(YeC op)=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.
Lemma YRh input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi f0)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->YaA op=f0 ->mapped e ->Yl e=Yl(YaZ a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>YfV v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(YeC op)e P.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P site x args ls rt At Here Enter en Pen pc l sh v y Ex Body.
subst f0.
assert(J:Ylq e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoq a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yry a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
destruct(paid_shapes op Op)as(Closed&Scan).
pose proof(YaU _ _ Closed _ _ _ _(proj1 M)Scan At)as No.
assert(Shape:price_site site=true/\args=[Var Local(YgV op)]).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> <-];[discriminate No|].
split;[reflexivity|];cbn[Yi3g]in No;apply priced_arg_eq;apply Bool.negb_false_iff;exact No. }
destruct Shape as(Mark& ->).
destruct(YgcV op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J At Mark)as((_&IxX&_) &Orig).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Rd At Here)as(q&Rq&Hq).
pose proof(reached_child _ _ _ _ _ _ Rq(YNA x q _ _ _ ls rt Hq Enter))as Cost.
assert(Rx:reached YA a pc(set_locals l(dec_clock en)))by(eapply reached_child;[exact Cost|eapply bound_run;exact Ex]).
pose proof(Ya6 _ _ _ _ _ _ _ _ Rx DRun Body)as T.
set(orig:=(ev+n2w 240)%w).
assert(Aen:Ya en(strlit "addr")orig).
{ destruct Enter as(vs&Args&Look&_).
assert(Fd:FLOOKUP Yh(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiW,Comb[One;One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mx),Fd in Look;destruct(_&&_)%bool in Look;[injection Look as Ls _;subst ls|discriminate Look].
reflexivity. }
assert(Range:w2n Yz<=w2n orig/\w2n orig+20<=dimword 64).
{ unfold orig.
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
pose proof Ex as(ws&Arg&Look&_).
assert(Fc:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx:code en=Yh)Fc Look)as ->.
cbn[extra.OPT_MMAP eval]in Arg;rewrite Aen in Arg;injection Arg as<-.
unfold lookup_code in Look;rewrite(proj1 Mx:code en=Yh),Fc in Look;destruct(_&&_)%bool in Look;[injection Look as Loc _|discriminate Look].
assert(Arg0:Ya(set_locals l(dec_clock en))(strlit "addr")orig)by(subst l;reflexivity).
set(inner:=set_locals l(dec_clock en))in*.
exact(Yi5D input ctxt s0 k inner y v lower ev rec bs pl rows n bo arr tx log builder msg fence first orig D(Yn _ _ _ _ _ _ Site Rx)U Saved ltac:(lia)Floor Fe ltac:(lia)
(YnU en inner _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Pen)
(Yis x inner _ _ _ _ _ _ _ _ _ _ _ _ IxX eq_refl eq_refl eq_refl)Order Arg0(proj1 Range)(proj2 Range)Body).
Qed.
End Q0I.
Module QcLu.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcQ QTS QHu Qar QT QU QYF Q5g QEB Qbc Qax Qap QAU QgB Q8w Qbj Qbw QG6 QQ Qfq QE1 Q2z Q8g QbGX Q8L Qao QJ QN QcLr.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbcS Qbm Qab Qaa Qaf QjI QK6 Qac Qah QcLC QcLB Qam Qpg QAs QbF2 QbcR.
Import Qaj Qad Quu Qai Qan Qa6 QajV QG QbS.
Import SourceSemantics Parameters.
Import extra.
Import QaI QQY QcLE.
Import QRH QZ QaM.
Import QcLF QEs Qk7 QbRQ QAU Qkh.
Import QcLG QpP Qbu QaJ QPe Qb0 Qau Qb5 QiK QbU QbS.
Import QcLs Qrs QPi QcLt QbYD QbRP QbRO QbRN Qsi ReachKey QXY.
Import QbcU Qxo Qx7 Qf1 Qbp Q0I QbcT.
Definition Yi5L bs pl rows n bo arr tx log builder msg fence first(en:S):=YdR en bs pl rows n bo arr tx log builder msg fence first/\
exists key,Ya en(strlit "addr")key/\Yd6 en bs tx key.
Lemma Yi5M(x:S)bs pl rows n bo arr tx log builder msg fence first name key p ls rt:mapped x ->w2n YG<=w2n bs ->Yak bs tx ->YdR x bs pl rows n bo arr tx log builder msg fence first ->Ya x name key ->Yd6 x bs tx key ->QJ.entry_call x(strlit "ext_code_of")[Var Local name]p ls rt ->Yi5L bs pl rows n bo arr tx log builder msg fence first(set_locals ls(dec_clock x)).
Proof.
intros M Floor Order Ix Word Key(vs&Args&Look&_).
assert(Fc:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Word in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Fc in Look;destruct(_&&_)%bool in Look;[injection Look as _ Ls _;subst ls|discriminate Look].
match goal with|-Yi5L _ _ _ _ _ _ _ _ _ _ _ _ ?en=>split;[exact(Yis x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)|];exists key;exact(conj eq_refl(YCV x en _ _ _ Key eq_refl eq_refl eq_refl))end.
Qed.
Lemma Yi5N op(mid x:S)val ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
(op=241 \/op=242) ->mapped mid ->YH ev ->w2n YG<=w2n bs ->Yak bs tx ->YfV mid ev rec ev bs pl rows n bo arr tx log builder msg fence first ->YdR mid bs pl rows n bo arr tx log builder msg fence first ->YdGm mid ev val ->Ydeg mid bs tx val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->reached(after_price(paid_tail op))mid site x ->YN site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->Yi5L bs pl rows n bo arr tx log builder msg fence first(set_locals ls(dec_clock x)).
Proof.
intros Op M Fr Floor Order Live Ix Placed Pr Dl At Here En.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(Ya2 _ _ _ _ At)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in*end.
assert(Project:forall flag key fee,val=panSem.RStruct[ValWord(n2w flag);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key).
{ intros flag key fee R;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,R in H;injection H as<- end;apply YaS. }
destruct(Ya2 _ _ _ _ Tail)as[(<- &_)|(q&u&E&R)];[discriminate Mark|].
inversion E;subst.
- pose proof(YaU _ _ ext_closed _ _ _ _(proj1(M:mapped g))gate_no_ext R)as No.
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No.
- match goal with Run:evaluate(YTv,g)=(None,u)|-_=>rename Run into Gate end.
pose proof(YQ _ _ _ _ Gate(M:mapped g))as Mu.
destruct(YgcH _ _ _ _(proj1(proj2(YgcP op Op)))Mu R Mark)as(-> & ->).
destruct(Ydes g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr(or_introl eq_refl)
(YnU mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live)
(Yis mid g _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)
(Ydeh mid g _ _ _ Pr eq_refl eq_refl eq_refl)(YVt mid g _ _ eq_refl Placed)Dl(Project 1)Gate)as(Iu& (flag&key&fee&Form&Ku) &Loc).
destruct(proj2(proj2(YgcP op Op)))as(rest&Eq);rewrite Eq in Here;destruct Here as(_& <-).
refine(Yi5M u bs pl rows n bo arr tx log builder msg fence first _ key p ls rt Mu Floor Order Iu _ Ku En).
unfold Ya;rewrite Loc;exact(Project flag key fee Form).
Qed.
Lemma Yi5O input ctxt s0 k lower op z(s x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(op=241 \/op=242) ->mapped s ->YH ev ->w2n YG<=w2n bs ->Yak bs tx ->let P:=fun u=>YfV u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
P s ->YdR s bs pl rows n bo arr tx log builder msg fence first ->Ya s(YgV op)(ev+n2w 240)%w ->YrM(YeC op)z P ->reached(YeC op)z(YgcO op)s ->
(forall ls rt,QJ.entry_call s(strlit "calculate_delegation_cost")[Var Local(YgV op)]YiW ls rt ->reached QG.entry_call start YiW(set_locals ls(dec_clock s))) ->reached(YgcO op)s site x ->lower<=clock x ->YN site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls0 rt0 ->Yi5L bs pl rows n bo arr tx log builder msg fence first(set_locals ls0(dec_clock x)).
Proof.
intros D start U Saved Op Ms Fr Floor Order P Live Ix Orig Code At Real R Low Here Ex.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
set(orig:=(ev+n2w 240)%w)in*.
assert(Range:w2n Yz<=w2n orig/\w2n orig+20<=dimword 64).
{ pose proof Fr as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
unfold orig;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(Ya2 _ _ _ _ R)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
assert(Fd:FLOOKUP Yh(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiW,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold YgcO,price_and_warm in Edge;inversion Edge;subst;match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;pose proof Enter as(vs&Args&Lookup&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;set(en:=set_locals ls(dec_clock s))in*;assert(Aen:Ya en(strlit "addr")orig)by(cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-;unfold lookup_code in Lookup;rewrite(proj1 Ms),Fd in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as Ls _;subst ls|discriminate Lookup];reflexivity);pose proof(Yis s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
- destruct(YgcH _ _ _ _(proj1(YgcI 244(or_introl eq_refl))) (Ms:mapped en)Tail Mark)as(-> & ->).
destruct Here as(_& <-).
exact(Yi5M en bs pl rows n bo arr tx log builder msg fence first _ orig p ls0 rt0 Ms Floor Order Ien Aen(or_introl Range)Ex).
- match goal with R:evaluate(YiW,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,Yl y=Yl x ->P x ->P y).
{ intros x0 y E;apply(YnU x0 y ev rec ev bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yy _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Code _ s _ ls _ At(conj eq_refl eq_refl)Enter(Same s en eq_refl Live))as Inner.
pose proof(YaE _ _ _ _ Tail)as Time.
match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?y)=>change(clock x<=clock y)in Time;pose proof(YdGn en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Placed;pose proof(YdGg en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Py;destruct(Yi3b input ctxt s0 k en y lower orig rv bs pl rows n bo arr tx log builder msg fence first
D(Real _ _ Enter)U Saved ltac:(lia)Floor Ien Order Aen(proj1 Range)(proj2 Range)Call)as(Iy&Ky);lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in*end;refine(Yi5N op mid x rv ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0
Op(YQ _ _ _ _ Call Ms)Fr Floor Order(Same y mid eq_refl Py)
(Yis y mid _ _ _ _ _ _ _ _ _ _ _ _ Iy eq_refl eq_refl eq_refl)
(YVt y mid ev rv eq_refl Placed)(Ydeh y mid _ _ _ Ky eq_refl eq_refl eq_refl)_ Tail Here Ex)end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Yi5P input ctxt s0 k lower op(e x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(op=241 \/op=242) ->mapped e ->YH ev ->w2n YG<=w2n bs ->Yak bs tx ->Ylq e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->let P:=fun u=>YfV u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(YeC op)e P ->reached QG.entry_call start(Yi(YaA op))e ->reached(YeC op)e site x ->lower<=clock x ->YN site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->Yi5L bs pl rows n bo arr tx log builder msg fence first(set_locals ls(dec_clock x)).
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Here En.
- assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(YgcA price_site price_leaf Y12 price_leaf_closed _ _(proj1(YgcP op Op))e x site(proj1 M)At Mark)as(s&Price&Tail).
destruct(YgcV op e s _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fr J Price eq_refl)as((Live&Ix&_) &Orig).
refine(Yi5O input ctxt s0 k lower op e s x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
D U Saved Op(path_mapped _ _ _ _ M Price)Fr Floor Order Live Ix Orig Cb Price _ Tail Low Here En).
intros l ty Enter.
destruct(YgQ Yb0 _ _ _ _ _ _(strlit "calculate_delegation_cost") [Var Local(YgV op)]Reach Price(conj eq_refl eq_refl))as(a&R&Call).
exact(reached_child _ _ _ _ _ _ R(YNA s a _ _ _ l ty Call Enter)).
Qed.
End QcLu.
