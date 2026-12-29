From Candidate Require Import ProofBatch0002 ProofBatch0035 ProofBatch0095 ProofBatch0086 ProofBatch0094 ProofBatch0060 ProofBatch0024 ProofBatch0000 ProofBatch0023 ProofBatch0026 ProofBatch0014 ProofBatch0007 ProofBatch0022 ProofBatch0083 ProofBatch0078 ProofBatch0045 ProofBatch0057 ProofBatch0025 ProofBatch0047 ProofBatch0063 ProofBatch0059 ProofBatch0082 ProofBatch0038 ProofBatch0064 ProofBatch0006 ProofBatch0054 ProofBatch0081 ProofBatch0041 ProofBatch0012 ProofBatch0011 ProofBatch0003 ProofBatch0090 ProofBatch0073 ProofBatch0001 ProofBatch0013 ProofBatch0062 ProofBatch0034 ProofBatch0046 ProofBatch0036 ProofBatch0040 ProofBatch0080 ProofBatch0039 ProofBatch0066 ProofBatch0055 ProofBatch0044 ProofBatch0085 ProofBatch0021 ProofBatch0089 ProofBatch0076 ProofBatch0056 ProofBatch0053 ProofBatch0084 ProofBatch0058 ProofBatch0043 ProofBatch0010 ProofBatch0093 ProofBatch0067 ProofBatch0072 ProofBatch0018 ProofBatch0004 ProofBatch0077 ProofBatch0092 ProofBatch0091 ProofBatch0037 ProofBatch0028 ProofBatch0070 ProofBatch0065 ProofBatch0075 ProofBatch0051 ProofBatch0061 ProofBatch0088 ProofBatch0087 ProofBatch0052 ProofBatch0074 ProofBatch0069 ProofBatch0049 ProofBatch0005 ProofBatch0068 ProofBatch0071 ProofBatch0030.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.

Module QDo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qbg QIF QbXT QOu QbU7 QbXU Qiz Qcv QT Qah Qce QaJ QZ Qap QaK QaG QbU Qcs QaU Qbq QAA QpP QQ QbT Qe8 Qab QdW Qcg Qao QJ QaV Qac Qag QdP QhT QN Qa2.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Definition YOe p:=Ysu p||
match p with Store a e=>Yvn[104]a e|_=>false end.
Definition YMe:=List.map strlit["warm_address";"is_account_alive";"get_account";
"move_ether";"emit_transfer_log";"htab_set"].
Definition YCt f:=arithmetic_reader 8 f||
Ydr(List.map strlit["stack_pop";"charge_gas";"pc_add";"credit_state_gas_refund";"charge_state_gas"])f||
bool_decide(f=strlit "to_address_masked") ||Ydr YMe f.
Lemma destruct_checked:YeR YOe YCt opcode=true.
Proof. vm_compute;reflexivity. Qed.


Lemma YgRP {F}(h x z:state 64 F)ev q r:
code h=Yi ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->YH ev ->
YOe q=true ->lreach opcode h q x ->evaluate(q,x)=(r,z) ->YaW r ->Yle x z.
Proof.
intros C Ev(Lo&Hi&_)Check At Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply orb_true_iff in Check as[Check|Sq].
- assert(Read:Ylx(fun _=>false)q=true).
{ destruct q;cbn[Ysu]in Check;try discriminate Check;
cbn[Qag.Ylx Qac.Ylx];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(Yf5 _ NoCalls q Read x z r(Yc2 _ _ _ _ C At)Run)as Eq.
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory z=memory x).
- destruct q;try discriminate Sq.
lazymatch type of Sq with Yvn _ ?a ?e=true=>rename a into dstExp;rename e into valExp end.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dstExp)as[[[dst]| |]|]eqn:A,(eval x valExp)as[v|]eqn:V;
try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YAb _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
refine(conj(proj2(Ybj _ _ _ _ Run))(conj D(conj B _))).
intros addr End;apply(proj2(proj2(YbH _ _ _ _ _ _ A V Run)));intro Eq;subst addr.
destruct In as[<-|[]];change scratchEnd with 2965299200 in Hi.
rewrite Yq in End by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma YvP:keeps_key(strlit "ev")YmA opcode=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YgRQ:List.forallb YeH YMe=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YgRR {F}(h t:state 64 F)ev(P:state 64 F->Prop)r lower:
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
(forall x y,mapped x ->Yle x y ->P x ->P y) ->
(forall site f args x body ls rt v z,List.In f YMe ->
lreach opcode h site x ->YN site f args ->P x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->P z) ->
P h ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->P t.
Proof.
intros M Ev Fr Move Write Init Run Good Time.
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(YpC _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YvP L))Ev). }
refine(YEc opcode h P YOe YCt M _ _ _ destruct_checked r t Init Run _).
- intros x y Mx Eq D B;apply(Move x y Mx).
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory y=memory x).
- intros q Check x o z L Px Body Flow.
exact(Move x z(path_mapped _ _ _ _ M(Yac _ _ _ _ L))
(YgRP h x z ev q o(proj1 M)(Active q x L)Fr Check L Body Flow)Px).
- intros site f args Check Here x body ls rt o z L Px En Body Flow.
pose proof(Yac _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YCt in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[[Read|Gas]|Mask]|W].
+destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
pose proof(YbQ 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
refine(Move x z Mx(conj(f_equal snd Eq)(conj D(conj B _)))Px);intros;now rewrite(f_equal fst Eq:memory z=memory x).
+exact(Move x z Mx(Y36 x z ev f args body ls rt o Mx Fr(Active site x L)Gas En Body Flow)Px).
+apply bool_decide_spec in Mask;subst f.
exact(Move x z Mx(YW0 x ev(strlit "to_address_masked")args 0 body ls rt o z eq_refl Mx Fr(Active site x L)En Body Flow)Px).
+apply Ymc in W.
pose proof((proj1(List.forallb_forall _ _))YgRQ f W)as Quiet.
destruct(YcF _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
pose proof(YeU _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya6 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
exact(Write site f args x body ls rt v z W L Here Px En Body ltac:(lia)).
- destruct r;exact Good||contradiction.
Qed.


 
Theorem YgRS {F} main(start s t:state 64 F)ev rec tx msg lower:
mapped start ->Ya3 s ev rec ->reached main start YA s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
w2n tx+72<=scratchStart ->w2n msg+176<=scratchStart ->Ygd s ->
lower<=clock(snd(evaluate(main,start))) ->
(forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->
List.In f YMe ->lreach opcode h site x ->YN site f args ->
Ygd x ->Yfu s x tx msg ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Ygd z/\Yfu s z tx msg) ->
evaluate(YA,s)=(None,t) ->Yfu s t tx msg.
Proof.
intros M Stack Site Fetch Fr Gap Low Tx Msg Range Time Writers Run.
refine(YgRN 255(or_intror(or_introl eq_refl))main start s t ev rec tx msg
Stack Site Fetch(path_mapped _ _ _ _ M Site)Fr Gap Low Tx Msg _ Run).
intros h y r Hit Eq Eval Good.
change(reached main start opcode h)in Hit.
change(evaluate(opcode,h)=(r,y))in Eval.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Hit))as End;rewrite Eval in End.
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as Gl.
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev))by(rewrite Gl;exact(proj1 Stack)).
enough(Ygd y/\Yfu s y tx msg)by tauto.
refine(YgRR h y ev(fun u=>Ygd u/\Yfu s u tx msg)r lower
(path_mapped _ _ _ _ M Hit)Ev Fr _ _ _ Eval Good End).
- intros x z Mx(G&D&B&W) (Hx&Rx).
split;[apply(Yb28 x z);[now rewrite G|exact Hx]|].
exact(YgB s x z tx msg Rx(YgRM x z tx msg Tx Msg Hx D B ltac:(now rewrite G)W)).
- intros q f args x p ls rt v z In At Here(Hx&Rx).
exact(Writers h q f args x p ls rt v z Hit Eq In At Here Hx Rx).
- split;[apply(Yb28 s h);[now rewrite Gl|exact Range]|exact(Ygy s h tx msg Eq)].
Qed.
End QDo.

Module QbXV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbAs QbWT Ql3 Qm6 QY QT Qah QbAu QbAt Qax Qce QZ Qap QaF QQ Qy0 Qab QfO Qf0 Qaf Qao QJ QN Qb9y QG Qad Qae.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).

Local Opaque evaluate Yi guestAst.

 
Theorem YgRT input ctxt s0 k en t ev hp ret a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start emitter en ->YH ev ->YF en ev ->
Yo en hp ->w2n hp<=w2n Yz ->(w2n a+8<=w2n hp \/scratchStart<=w2n a) ->
YiX en ev(fun p=>p=a \/p=(ev+n2w 88)%w) ->
evaluate(emitter,en)=(Some(panSem.Return ret),t) ->memory t a=memory en a.
Proof.
intros D start M Enter Fr Ev H Hi[Low|HighA]Layout Run.
{ exact(YYS input ctxt s0 k en t ev hp ret a D M Enter Fr Ev H Hi Low Layout Run). }
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(YfFj en t ret Me Run)as[Same|(x&b&ls&rt&v&y&At&E&Ex&Same)].
{ now rewrite(f_equal fst Same:memory t=memory en). }
assert(Here:YN ProofBatch0082.QbAu.log_site(strlit "log_append")ProofBatch0082.QbAu.log_args)by(split;reflexivity).
pose proof(YP _ _(proj1 Me)_ _ At)as Cx.
destruct(ProofBatch0082.QbAu.heap_checks)as(Table&Marks&Pure&NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->YN q(strlit "mem_init")args ->False).
{ intros q y' args Visit Here';pose proof(YaT _ _(proj1 permanent_sponge_checks)_ _ _ _(proj1 Me)NoInit Visit)as Off.
destruct q;cbn[YN]in Here';try contradiction;destruct Here' as[->_];discriminate Off. }
destruct(Ym9 emitter en(w2n hp)(proj1 Me)NoReset YfFh Table Marks Pure
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))ProofBatch0082.QbAu.log_site x At eq_refl)as(h&Ptr&Bound).
pose proof(eq_trans(proj2(Yak _ _(proj1 active_writer_table)_ _ _ _(proj1 Me)ProofBatch0082.QbAu.ev_check At))Ev)as Owner.
pose proof(path_mapped _ _ _ _ Me At)as Mx.

assert(Keep:forall p,scratchStart<=w2n p ->memory x p=memory en p).
{ intros p High;exact(YfFi input ctxt s0 k en x _ _ p D(proj1 M)Enter High At Here). }
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(ev+n2w 88)%w=w2n ev+88)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
set(P:=fun p=>p=a \/p=(ev+n2w 88)%w).
assert(Px:YiX x ev P).
{ destruct Layout as(l&data&n&cap&Slot& (Data&Len&Size) &Above&Gap&Rest).
exists l,data,n,cap;split;[|split;[|exact(conj Above(conj Gap Rest))]].
- unfold Yj;rewrite Keep by(rewrite Off;change(scratchStart<=w2n ev)in Pf;lia);exact Slot.
- unfold Yfa,Yj;repeat split;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt ev);lia);lia);assumption. }
destruct(Ydh x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E ProofBatch0082.QbAu.append_decl eq_refl eq_refl)as(w& -> &Read&Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as<-.
destruct(Ydh x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E ProofBatch0082.QbAu.append_decl eq_refl eq_refl)as(entry&_&_&Log).
assert(Band:forall p,P p ->w2n p+8<=w2n h \/scratchStart<=w2n p).
{ intros p[->| ->];right;[exact HighA|rewrite Off;change(scratchStart<=w2n ev)in Pf;lia]. }
rewrite(f_equal fst Same:memory t=memory y).
rewrite(proj2(Yf9u(set_locals ls(dec_clock x))y ev entry h v P Mx Fr Ptr(proj2 Bound)
Band(or_intror eq_refl)Px Name Log Ex)a(or_introl eq_refl)).
exact(Keep a HighA).
Qed.
End QbXV.

Module QbXW.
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
Import QbXP QbXM QbWR QbXL QbWU QbWT QbXV Qtz Qcv QY QT QDa QrX QZ Qap QfN QaF QQ Qab Qf0 QJ QN QG Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YgRU input ctxt s0 k s en t ev rec tx msg hp ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)en ->
YH ev ->YF en ev ->Yct s ev rec ->
Yo s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
YgQz s ev tx msg ->YgR3 s en ev ->covered_step s en tx msg ->
Yga en tx ->Ygd en ->
evaluate(Yh guestFn_emit_transfer_log,en)=(Some(panSem.Return ret),t) ->
covered_step s t tx msg/\ (forall tab,Yj s ev 136=Word tab ->
forall p,YxS s tab ev p ->memory t p=memory en p).
Proof.
intros D start M Enter Fr Ev Packet H Msg Tx Seed Header Step Links(h&Ph&Lo&Max&Al)Run.
destruct(Step hp H)as(z&Z&Le&Cover).
pose proof(Yc0 en h z Ph Z)as Id;subst z.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
split.
- destruct(YgOV en t _ h ret(or_introl eq_refl)Me Ph Al Max Run)as(top&Stop&Align&More&Limit).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(YgR5 s en ev tx msg hp rec Fr Packet H Seed Header Cover)as Layout.
assert(Keep:forall p,record_word en tx msg p ->memory t p=memory en p).
{ intros p Watch.
refine(YYS input ctxt s0 k en t ev h ret p D M Enter Fr Ev Ph Max
(YgOX en tx msg h Ph ltac:(lia)ltac:(lia)p Watch)_ Run).
destruct Layout as(l&data&n&cap&Slot&Vec&Low&Gap&Pos&Size&End&Clear).
exists l,data,n,cap;refine(conj Slot(conj Vec(conj Low(conj Gap(conj Pos(conj Size(conj End _))))))).
intros a[->| ->];apply Clear;auto. }
apply(YFU s en t tx msg Step).
intros u Pu;pose proof(Yc0 en h u Ph Pu)as Eq;subst u.
exists top;refine(conj Stop(conj More _)).
intros p W;left;exact(YgR2 en t tx msg h Links Ph Dom Byte Keep p W).
- intros tab Pub p Cell.
destruct Packet as(tab' &ok&on&oo&oc&size&stride&Pub' &R&Order&Own&_).
rewrite Pub in Pub';injection Pub' as<-.
refine(YgRT input ctxt s0 k en t ev h ret p D M Enter Fr Ev Ph Max _ _ Run).
+pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
destruct Cell as[->|[->|B]];try(right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
destruct(Y4Y s ev hp tab ok on oo oc size stride H R Order p B)as[Low|High];[left|right];lia.
+destruct Own as(l&data&n&cap&Slot& (Data&Len&Size) &Low&Gap&Pos&Fit&End&Clear).
destruct Header as(A&Words).
exists l,data,n,cap;rewrite A;split;[exact Slot|split].
*unfold Yfa;rewrite !Words by(first[exact Slot|cbn;auto]);auto.
*refine(conj Low(conj Gap(conj Pos(conj Fit(conj End _))))).
intros a[->| ->];apply Clear;[exact Cell|now left].
Qed.
End QbXW.

Module QbXX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import QbXS QbXP QDo QbXW QbXM QbXL QbWQ Qiz Qcv QY QT Qah QDa Qce Qap QfN QaF Qaj QQ Qab Qao QJ Qag Qaa QN QdF Qa2 QG Qad QbWR.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).

Local Opaque evaluate Yi guestAst.


Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Definition YgRV {F}(s x:state 64 F)ev tx msg:=
covered_step s x tx msg/\ (forall tab,Yj s ev 136=Word tab ->
forall p,YxS s tab ev p ->memory x p=memory s p).

Lemma YgRW {F}(s x y:state 64 F)ev tx msg:
Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->
YgRV s x ev tx msg ->YgRV s y ev tx msg.
Proof.
intros D A B(Cov&Cells);split.
- exact(YFU s x y tx msg Cov(YMc x y tx msg D A B)).
- rewrite(f_equal fst D:memory y=memory x);exact Cells.
Qed.

Lemma YgRX input ctxt s0 k s h x z hp ev rec bs pl rows n bo arr tx log builder msg fence first q args body ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start opcode h ->YH ev ->YF h ev ->
Yo s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
Yct s ev rec ->YgQz s ev tx msg ->YgR3 s x ev ->
sourceBase<=w2n bs ->Ybu x bs pl rows n bo arr tx log builder msg fence first ->
lreach opcode h q x ->YN q(strlit "emit_transfer_log")args ->
QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
YgRV s x ev tx msg ->Ygd z/\YgRV s z ev tx msg.
Proof.
intros D start Root Fr Ev H Msg Tx Packet Seed Header Floor Tables Trail Here En Call Pre.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Mh.
pose proof(Yac _ _ _ _ Trail)as At.
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ At Here En)as Into.
pose proof(eq_trans(proj2(Yak _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)YvP At))Ev)as Ex.
destruct En as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(emitter,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct Tables as((top&old&fresh&warm&Ptr&A&Hi&BT&TF&FM&MF&FH&_) &_&_&Links).
assert(Range:Ygd y).
{ exists top;split;[exact Ptr|split;[lia|exact(conj Hi A)]]. }
destruct(YgRW s x y ev tx msg eq_refl eq_refl eq_refl Pre)as(Cov&Cells).
destruct(YgRU input ctxt s0 k s y z ev rec tx msg hp v D M
(Yn _ _ _ _ _ _ Root Into)Fr Ex Packet H Msg Tx Seed Header Cov
(Y5x x y tx eq_refl eq_refl eq_refl(marked_links x tx Links))Range Call)as(Post&Keep).
destruct(YgOV y z _ top v(or_introl eq_refl)Mx Ptr A Hi Call)as(fin&Stop&Align&More&Limit).
split;[exists fin;split;[exact Stop|split;[lia|exact(conj Limit Align)]]|].
split;[exact Post|intros tab Pub a Cell].
exact(eq_trans(Keep tab Pub a Cell)(Cells tab Pub a Cell)).
Qed.
End QbXX.

Module QbXY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.

Import Qiq Qkh Qcw QT Qda Qau Qax QaEp Qaj Qt1 QkS QQ QbT Qdv QnT Qai QaqZ Qaf QJ QZA Qaa QN Qmr QG.
Open Scope N_scope.

Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Definition observe_account_witness(p:prog 64):bool:=
match p with DecCall k One f[Var Local addr] (panLang.Return(Var Local x)) =>
bool_decide(k=strlit "a")&&bool_decide(f=strlit "ws_get_account_optional")&&
bool_decide(addr=strlit "addr")&&bool_decide(x=strlit "a")
|_=>false end.

Local Example witness_observer_checked:
forallb(YaG observe_account_witness YlV)(functions guestAst)=true/\
observe_account_witness after_block_read=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example opcode_scratch_checker:
excludes_site YCT neutral opcode=true/\
check_live false opcode=true/\Yqc opcode.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque Yi guestAst evaluate.

Theorem YgRY {F}(en st:state 64 F)cap:
code en=Yi ->Yd7 cap(globals en) ->
reached opcode en after_block_read st ->Yd7 cap(globals st).
Proof.
intros Code Order Visit.
destruct witness_observer_checked as(Closed&Mark).
destruct opcode_scratch_checker as(Stable&Live&Safe).
exact(YdBM opcode en st cap after_block_read observe_account_witness
Closed Code Stable Live Safe Order Visit Mark).
Qed.



Theorem YgRZ input ctxt initial k en s t value a lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->lower<=clock t ->
reached QG.entry_call start opcode en ->
reached opcode en after_block_read s ->scratchStart<=w2n a ->
Yd7(w2n a)(globals en) ->
evaluate(after_block_read,s)=(Some(panSem.Return value),t) ->
memory t a=memory s a.
Proof.
intros D start Releases Pairs Low Pro Read Above Order Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(YP _ _(proj1 Map)_ _ Pro)as Code.
pose proof(Qau.Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Pro Read)as Visit.
destruct(YgRY en s(w2n a)Code Order Read)as(fp&sp&Fp&Sp&Range).
destruct(Ye0b start s Map Base Visit)as(hp&Heap&_&Fit&_).
destruct nibble_global_sources as(Only&Observe&Callees).
assert(Small:64<=scratchStart)by(change(64<=2952790016);lia).
pose proof(Ybnq YOy 64 Small eq_refl _ _ D)as Init.
destruct(Ybnp YOy 64 Small Only Observe Callees start Map Base Init
after_block_read s Visit)as(buf&Buf&End).
exact(Ye0Z input ctxt initial k s t value buf a hp sp lower D Visit Above
Heap Fit Sp(proj2 Range)Releases Pairs Low Buf ltac:(lia)Run).
Qed.


Theorem YgRa input ctxt initial k en a lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
reached QG.entry_call start opcode en ->scratchStart<=w2n a ->
Yd7(w2n a)(globals en) ->
forall root s t result,reached opcode en root s ->
evaluate(root,s)=(result,t) ->lower<=clock t ->YSj root s a.
Proof.
intros D start U P At High Order root s t result Site Run Cut x y rv Path Read.
exact(YgRZ input ctxt initial k en x y rv a lower D U P
(N.le_trans _ _ _ Cut(Ya6 _ _ _ _ _ _ _ _ Path Run Read))
At(Yn _ _ _ _ _ _ Site Path)High Order Read).
Qed.
End QbXY.

Module QbXZ.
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
Import QjA QbXY QbXM QY QT Qus Qau QaJ QZ Qaj QQ QbT QbP QnT Qai QJ Qac Qaa QN QG.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).



Definition YgRb(ev l p:word 64):=
p=(ev+n2w 88)%w \/exists i,List.In i[0;8;16] /\p=(l+n2w i)%w.

Lemma YFK {F}(s t:state 64 F)ev l:
Yj s ev 88=Word l ->
(forall p,YgRb ev l p ->memory t p=memory s p) ->YgR3 s t ev.
Proof.
intros Slot Keep;split;[apply Keep;now left|].
intros q Q i I;rewrite Slot in Q;injection Q as<-;apply Keep;right;exists i;auto.
Qed.

Definition YgRc(ev rec l p:word 64):=
YgRb ev l p \/p=(ev+n2w 136)%w \/
(scratchStart<=w2n p/\w2n rec<=w2n p/\w2n p+8<=w2n ev).

Lemma YgRd input ctxt initial k main start(h o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->reached main start opcode h ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
reached main start YA o ->Yl h=Yl o ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
lower<=clock(snd(evaluate(main,start))) ->
forall p,YgRc ev rec l p ->scratchStart<=w2n p/\(w2n p+8<=w2n ev \/p=(ev+n2w 88)%w \/p=(ev+n2w 136)%w) /\
forall q x y r,reached opcode h q x ->evaluate(q,x)=(r,y) ->lower<=clock y ->
YSj q x p.
Proof.
intros D boot Sys Hit U P Site Eq(N& ((Exec&Packet&Bank&Slot) &_) &_)Time p Watch.
assert(M:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)
(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))initial D)).
assert(Cut:lower<=clock o).
{ destruct(evaluate(main,start))as[r last]eqn:R;cbn in Time.
destruct(evaluate(YA,o))as[v z]eqn:E.
exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(Ya6 _ _ _ _ _ _ _ _ Site R E)(evaluate_clock _ _ _ _ E))). }
destruct(YyG boot o lower M(Yae _ _ _ D)U P
(Yn _ _ _ _ _ _ Sys Site)Cut)as(hp&fp&sp& (_&Fp&Sp) &_&_&_&Ord&_).
destruct Exec as(_& (base&cap&top&_&_&T&Le&_) &_).
rewrite Sp in T;injection T as<-.
destruct Packet as((tab&keys&nodes&ord&max&size&stride&_&_&
(Low&O&Nk&Kt&Te) & (l0&data&n0&count&Read&_&High&Gap&_) &Rec&Head&_) &_).
rewrite Slot in Read;injection Read as<-;specialize(Head l Slot).
destruct(YaM _ _ _ N)as(((Pf&Roof&_) &_) &_).
change scratchEnd with 2965299200 in Roof.
assert(Band:w2n sp<=w2n p/\scratchStart<=w2n p/\(w2n p+8<=w2n ev \/p=(ev+n2w 88)%w \/p=(ev+n2w 136)%w)).
{ destruct Watch as[[->|(i&I& ->)]|[->|(Hp&Rp&Ep)]].
- rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);split;[lia|split;[lia|right;now left]].
- assert(Bd:i<=16)by(cbn in I;intuition lia).
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);split;[lia|split;[lia|left;lia]].
- rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);split;[lia|split;[lia|right;now right]].
- split;[lia|split;[exact Hp|left;exact Ep]]. }
destruct Band as(Below&Hi&Place);split;[exact Hi|split;[exact Place|]].
apply(YgRa input ctxt initial k h p lower D U P(Yn _ _ _ _ _ _ Sys Hit)Hi).
rewrite(f_equal(@globals 64 _)Eq:globals h=globals o);exists fp,sp;auto.
Qed.
End QbXZ.

Module QbXa.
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
Import QbXZ QY QDa Qap QfN Qkm Qaq Qad.
Open Scope N_scope.

 
Lemma YgRe {F}(s:state 64 F)ev rec l hp tab a:
Yct s ev rec ->YH ev ->Yo s hp ->
Yj s ev 88=Word l ->Yj s ev 136=Word tab ->
YxS s tab ev a ->
YgRc ev rec l a \/
exists b len,Yev s ev b len/\YB b len a.
Proof.
intros P Fr H Slot Pub Cell.
pose proof P as(tab0&ok&on&oo&oc&size&stride&Pub0&R&Order&Own&Rec&Head&_).
rewrite Pub in Pub0;injection Pub0 as<-.
destruct Cell as[->|[->|B]];[left;left;now left|left;right;now left|].
destruct(Y4Y s ev hp tab ok on oo oc size stride H R Order a B)as[Low|High].
- right;refine(YJo s ev rec hp a(YeK s ev rec P)Fr H _ Low).
left;exists tab;exact(conj Pub(or_intror(or_intror B))).
- left;right;right.
destruct Own as(l' &data&n&cap&Read&_&_&Gap&_).
rewrite Slot in Read;injection Read as<-;specialize(Head l Slot).
destruct Order as(Lo&ON&NK&KT&TE).
destruct B as[Header|(ns&c&Small&V&C&Range)];[lia|].
destruct R as(keys&nodes&ord&pos&next&root&tag&cap' & (_&Hd&Lay&_) &_&_&_&_&_&_&Cb&_&_&_&_&_&_&Place).
pose proof Lay as(_&_&_&_&_&_&_&_&_& (_&V40) &_).
assert(VN:Yj s tab 40=panSem.Word nodes)by exact V40.
rewrite VN in V;injection V as<-.
destruct Place as[(_& -> &_)|(_&_&End&h&Ptr&Bound&Max)].
+lia.
+change(w2n h<=scratchStart)in Max.
assert(V80:Yj s tab 80=panSem.Word(n2w cap'))by exact(proj2(Hd 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite V80 in C;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia).
lia.
Qed.
End QbXa.

Module QbXb.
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
Import Qeb QaA QIF Qbd QY QT QU Qno QFX QZ QaH Qd5 QQ Qac Qb9 Qoh Qb8A Qbj QaI QN Qaq Qas Qb8w QaQ Qad Qbt QaW.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




Lemma YgRf {F}(s t en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key value ret:
Ygl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
Yam t bs pl rows n bo arr tx log builder msg fence first ->
(List.In item old \/List.In item warm \/
exists spec,List.In spec tx_rows/\(record_offset spec=8 \/record_offset spec=40) /\
List.In item fresh/\Yan s tx(record_offset spec)(Yx item)) ->
mapped s ->Yl en=Yl s ->Yl t=Yl fin ->
Ya en(strlit "t")(Yx item) ->Ya en(strlit "key")key ->Ya en(strlit "value")value ->
evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return ret),fin) ->
Yfu s t tx msg.
Proof.
intros(H&Al&Lim&BT&TF&FM&Top&Fit&BG&TG&Block&Tx&Warm&Group&ND&Bounds)
Post Where M Entry Exit T K V Body.
assert(In:List.In item((old++fresh)++warm)).
{ destruct Where as[O|[W|(spec&_&_&I&_)]];apply in_or_app;[left;apply in_or_app;auto|auto|left;apply in_or_app;auto]. }
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Ptr:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
assert(Re:Ybe en hp item).
{ pose proof(YkD s en hp hp _ _ Group(N.le_refl _)
(f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry)
(fun r b n a _ _ _=>f_equal(fun st:state 64 F=>memory st a)Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
pose proof(Ykj en fin hp item key value ret Re Ptr Lim Me T K V Body)as Keep.
set(O:=YS bs pl rows n bo arr tx log builder fence first).
assert(Owned:forall b len a,O b len ->YB b len a ->memory t a=memory s a).
{ intros b len a Ob Cell;destruct(Bounds b len Ob)as(Low&Size&End).
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(Keep b len a Low Size End(proj1(Yfg _ _)(proj2(proj1 Group item In))b len Ob)Cell). }
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
refine(YgOT s t bs pl rows n bo arr tx log builder msg fence first Post _ _ _ _ _).
- change(memaddrs(Yl t)=memaddrs(Yl s));rewrite Exit,<-Entry;exact D.
- change(be(Yl t)=be(Yl s));rewrite Exit,<-Entry;exact B.
- unfold Yj;apply(Owned fence(w2n first-w2n fence));[right;split;reflexivity|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold Yj;apply(Owned tx 72);[left;right;split;reflexivity|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind h r Ph Slot Tr b len a Seg Cell.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybl _ _ _ _ spec Tx Member)as(pre&q&rest&Eq&Binding).
assert(Iq:List.In q fresh)by(rewrite Eq;apply in_elt).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(Ya7 s h hp r q(proj1 Tr) (proj1(proj1 Group q I))Same)as Id;subst r.
assert(Ne:Yx item<>Yx q).
{ destruct Where as[Old|[W|(sp&Sp&Off&It&Sl)]].
- rewrite map_app in ND;exact(Yf2T old fresh item q(proj1(YOz _ _ ND))Old Iq).
- intro E;apply(Yf2T(old++fresh)warm q item ND(in_or_app _ _ _(or_intror Iq))W);symmetry;exact E.
- rewrite map_app in ND;pose proof(proj1(YOz _ _ ND))as Dist;rewrite map_app in Dist.
refine(Yf56 s tx _ _ Tx(proj2(YOz _ _ Dist))sp spec _ _ Sp Member _ Sl(proj1 Binding)).
destruct Kind as[->| ->];cbn;lia. }
pose proof(proj2 Group item q In I Ne)as Peer.
destruct(proj1(proj1 Group q I))as(Base&_&Str&Rep).
destruct(YcA s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(Keep b len a Low Size End(proj1(Yfg _ _)Peer b len Seg)Cell).
Qed.

Lemma YgRg {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec name key:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yam t bs pl rows n bo arr tx log builder msg fence first ->
List.In spec tx_rows ->(record_offset spec=8 \/record_offset spec=40) ->
mapped s ->Ya s(strlit name)key ->evaluate(YdX(record_offset spec)name,s)=(None,t) ->
Yfu s t tx msg.
Proof.
intros(hp&old&fresh&warm&Lay)Post Member Off M A Run.
pose proof Lay as(_&_&_&_&_&_&_&_&_&TG&_&Tx&_).
destruct(Ybl _ _ _ _ spec Tx Member)as(pre&item&rest&Eq& (Slot&_)).
destruct(Yk9 s t _ name tx(Yx item)key(proj1 M)TG Slot A Run)
as(en&fin&ret&T&K&V&Entry&Body&Exit).
refine(YgRf s t en fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key _ ret
Lay Post _ M Entry Exit T K V Body).
right;right;exists spec;refine(conj Member(conj Off(conj _ Slot)));rewrite Eq;apply in_elt.
Qed.

Lemma YgRh {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yam t bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
Yfu s t tx msg.
Proof.
intros(hp&old&fresh&warm&Lay)Post M Run.
pose proof Lay as(_&_&_&_&_&_&_&_&BG&_&Block&_).
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl _ _ _ _ _ Block Member)as(pre&item&rest&Eq& (Slot&_)).
destruct(YoQ s t bs(Yx item)ret(proj1 M)BG Slot Run)
as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
refine(YgRf s t en fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key _ rv
Lay Post _ M Entry Exit T K V Body).
left;rewrite Eq;apply in_elt.
Qed.
End QbXb.

Module QbXc.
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
Import Qjl Qeb QaB QIF QbXb QbMa Qcw Qar QT QU Qan Qaj QUm Qg6 QOd QQ QbT QsN QnT QMe Q47 Qab Qai QiL QJ Qac Qaa Qbj QaI QMy QN QG QaQ Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qar.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>Yam x bs pl rows n bo arr tx log builder msg fence first).

Definition YGf(s t:state 64 F):=RM t/\Yfu s t tx msg.
Lemma YgRi(s t:state 64 F):RM s ->Yl t=Yl s ->YGf s t.
Proof. intros R E;exact(conj(proj1(YfxU bs pl rows n bo arr tx log builder msg fence first s t R E))(Ygy s t tx msg E)). Qed.
Lemma Y1M(s u t:state 64 F):YGf s u ->YGf u t ->YGf s t.
Proof. intros(_&A)(B&C);exact(conj B(YgB s u t tx msg A C)). Qed.
Lemma YgRj(s t:state 64 F)hp:RM s ->RM t ->Yo s hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YGf s t.
Proof. intros A B H D E Keep;exact(conj B(YgOU s t bs pl rows n bo arr tx log builder msg fence first hp A B H D E Keep)). Qed.
Lemma YgRk phase(s t:state 64 F)key:
RM s ->account_key_phase phase s tx key ->mapped s ->Ya s(strlit "addr")key ->
evaluate(YdX 8 "addr",s)=(None,t) ->
YGf s t/\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Phase M A Run.
destruct(YfxX bs pl rows n bo arr tx log builder msg fence first phase s t key R Phase M A Run)as((T&_) &K).
split;[split;[exact T|]|exact K].
exact(YgRg s t bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" key
R T(or_introl eq_refl) (or_introl eq_refl)M A Run).
Qed.
Local Abbreviation Q:=YGf.
Local Abbreviation Move:=YgRi.
Local Abbreviation Join:=Y1M.

Variables(root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->RM en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->Q en t.

Lemma YgRl(s t:state 64 F)key ret:
reached root start block_lookup_tail s ->RM s ->YeS s bs key ->Ya s(strlit "addr")key ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(Yph _ _ s t key ret Visit(proj1 Ms)Addr Run)
as[Frame|(mark&marked&before&done_&value&AtMark&Entry&Key&Write&Next&_&AtWitness&Read&Exit)].
- exact(Move s t Tables Frame).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Ms).
pose proof(Move s mark Tables Entry)as Start.
pose proof(proj1 Start)as Tm.
assert(Tz:RM marked).
{ destruct(Yif s mark bs key Entry Phase)as[(Linked&Lo&Hi)|Heap].
- exact(proj1(Y7g mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write)).
- exact(YdcL mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write). }
pose proof(conj Tz(YgRh mark marked bs pl rows n bo arr tx log builder msg fence first value Tm Tz Mm Write))as W.
pose proof(Move marked before Tz Next)as B.
pose proof(Witness before done_ ret AtWitness(proj1 B)Read)as End.
exact(Join s mark t Start(Join mark marked t W(Join marked before t B(Join before done_ t End(Move done_ t(proj1 End)Exit))))).
Qed.

Lemma YgRm(s t:state 64 F)key ret:
reached root start(Yh guestFn_get_account_optional)s ->RM s ->
account_key_phase true s tx key ->YeS s bs key ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Block Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=YmO(Yh guestFn_get_account_optional)).
destruct(YaD(YdX 8 "addr")tail s t ret eq_refl Run)as(u&Mark&Tail).
destruct(YgRk true s u key Tables Phase Ms Addr Mark)as(A&PhaseU).
apply(Join s u t A).
pose proof(proj1 A)as Ru.
pose proof(YZs s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YDr s u key Addr Mark)as Au.
destruct(Yx3 _ _ u t key ret AtTail(proj1 Mu)Au Tail)
as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(Move u t Ru Same).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Mu).
pose proof(Move u mark Ru Entry)as B.
pose proof(proj1 B)as Rm.
destruct(YgRk false mark marked key
Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(C&_).
pose proof(YZs mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(Yif u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
pose proof(YgRl marked last key value AtBlock(proj1 C)BlockZ
(YDr mark marked key AddrM MarkM)Read)as D.
exact(Join u mark t B(Join mark marked t C(Join marked last t D(Move last t(proj1 D)Exit)))).
Qed.
End Account.

Theorem YgRn input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YG<=w2n bs ->
forall key,account_key_phase true s tx key ->YeS s bs key ->Ya s(strlit "addr")key ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->
YGf bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(YLL input ctxt initial k(Yh guestFn_get_account)s s t ret
(YGf bs pl rows n bo arr tx log builder msg fence first s)
D Visit(reached_root _ _)(YgRi bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl)_ _ _ _ Run).
- intros u v E A;exact(Y1M bs pl rows n bo arr tx log builder msg fence first s u v A
(YgRi bs pl rows n bo arr tx log builder msg fence first u v(proj1 A)E)).
- intros u((hp&_&_&_&H&Al&Hi&B&T&Fm&Mf&End&_) &_).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next A Fr.
pose proof(YH0 u v bs pl rows n bo arr tx log builder msg fence first hp next(proj1 A)Fr)as Rv.
destruct Fr as[H _ _ _ _ _ Dom Byte Keep].
refine(Y1M bs pl rows n bo arr tx log builder msg fence first s u v A
(YgRj bs pl rows n bo arr tx log builder msg fence first u v hp(proj1 A)Rv H Dom Byte _)).
intros addr _;exact(Keep addr).
- intros en last v At Fr Ad A Opt.
refine(Y1M bs pl rows n bo arr tx log builder msg fence first s en last A _).
refine(YgRm bs pl rows n bo arr tx log builder msg fence first(Yh guestFn_get_account)s Ms _
en last key v At(proj1 A) (account_key_phase_frame true s en tx key Fr Kp)
(Yif s en bs key Fr Kb)(Ad key Ka)Opt).
intros x y rv AtW Rm Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxd input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
exact(YgRj bs pl rows n bo arr tx log builder msg fence first x y hp Rm
(YU7 input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)H Dom Be Keep).
Qed.
End QbXc.

Module QbXd.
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
Import Qbg QbXc QT QU Qan Qaj QOd QQ QbT QsN QnT Q47 Qab Qai QJ Qaa QXy QaI QMy QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




Import ListNotations.
Theorem YgRo input ctxt initial k en t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_is_account_alive)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YG<=w2n bs ->
forall key,account_key_phase true en tx key ->YeS en bs key ->Ya en(strlit "addr")key ->
Yam en bs pl rows n bo arr tx log builder msg fence first ->
YGf bs pl rows n bo arr tx log builder msg fence first en t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Addr RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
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
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
assert(Mid:YGf bs pl rows n bo arr tx log builder msg fence first en y).
{ pose proof(YgRi bs pl rows n bo arr tx log builder msg fence first en x RM eq_refl)as Ex.
refine(Y1M bs pl rows n bo arr tx log builder msg fence first en x y Ex _).
refine(YgRm bs pl rows n bo arr tx log builder msg fence first(Yh guestFn_is_account_alive)en Me _
x y key _ At(proj1 Ex) (account_key_phase_frame true en x tx key eq_refl Kp)
(Yif en x bs key eq_refl Kb)eq_refl B).
intros xx yy rv AtW Rm Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k xx D Where)as(bs' &nib&Found&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in Found;injection Found as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Whole Read)as Tl.
destruct(Yxd input ctxt initial k xx yy lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
exact(YgRj bs pl rows n bo arr tx log builder msg fence first xx yy hp Rm
(YU7 input ctxt initial k xx yy lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)H Dom Be Keep).
}
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YQ _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydk _(YbQ 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
refine(Y1M bs pl rows n bo arr tx log builder msg fence first en y _ Mid _).
pose proof(proj1 Mid)as(hp&_&_&_&Hp&_).
pose proof(YQ2 y last bs pl rows n bo arr tx log builder msg fence first(proj1 Mid)Data Dom Byte)as Tlast.
lazymatch goal with|- YGf _ _ _ _ _ _ _ _ _ _ _ _ _ ?fin=>
refine(Y1M bs pl rows n bo arr tx log builder msg fence first y last fin _
(YgRi bs pl rows n bo arr tx log builder msg fence first last fin Tlast eq_refl))end.
refine(YgRj bs pl rows n bo arr tx log builder msg fence first y _ hp(proj1 Mid)
Tlast Hp Dom Byte _).
intros loc _ _;exact(f_equal(fun d=>fst d loc)Data).
Qed.

Import QbHM QgL Qa8 Qae.
Theorem YgRp input ctxt initial k en t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_is_account_alive)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YG<=w2n bs ->
forall key,Yaj bs tx ->w2n Yz<=w2n key ->w2n key+20<=dimword 64 ->
Ya en(strlit "addr")key ->YdR en bs pl rows n bo arr tx log builder msg fence first ->
YdR t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Visit U P Run Time Sponge key Order Hi Fit Addr RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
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
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Ya6 _ _ _ _ _ _ _ _ At Whole B)as Tl.
pose proof(Yim en x bs pl rows n bo arr tx log builder msg fence first RM eq_refl eq_refl eq_refl)as(R&Cache&I).
pose proof(YfgQ input ctxt initial k x y _ key lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P ltac:(lia)Sponge R Cache I Order eq_refl Hi Fit B)as Mid.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YQ _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydk _(YbQ 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
apply(Yim y);assumption.
Qed.
End QbXd.

Module QbXe.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qeo QhY QjA Qar QJs Qe2 QT Qke QZ Qn5 QqH QSW QdX Q0Z QQ QWE QbP QeF QQZ Qfv Qqn QJ QN Qam.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Lemma YgRq {F} (s z o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b key bd ls rt v:
mapped s ->Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
QJ.entry_call s(strlit "stack_pop")[]bd ls rt ->
evaluate(bd,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b(set_var key v(set_locals(locals s)z)).
Proof.
intros Ms(N&Ix&LF&LH)Entry Body.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
assert(Se:YcH(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z).
{ destruct Ix as(Lx&Cx&Ox).
destruct(YfIp(panLang.DecCall key One(strlit "stack_pop")[]panLang.Skip)s root stack ev rec tail l bs tx msg fence first Ms N(panLang.DecCall key One(strlit "stack_pop")[]panLang.Skip)(strlit "stack_pop")[]Se(conj eq_refl eq_refl)s bd ls rt(Some(panSem.Return v))z(reached_root _ _)(conj Lx Cx)Entry Body Logic.I)as(Lz&Cz).
destruct(Yj7(panLang.DecCall key One(strlit "stack_pop")[]panLang.Skip)s o ev rec(panLang.DecCall key One(strlit "stack_pop")[]panLang.Skip)(strlit "stack_pop")[]Ms Fr Gap Se(conj eq_refl eq_refl)s bd ls rt(Some(panSem.Return v))z(reached_root _ _)(conj(proj1 Lx)Ox)Entry Body Logic.I)as(_&Oz).
exact(conj Lz(conj Cz Oz)). }
set(u:=set_var key v(set_locals(locals s)z))in*.
assert(Bind:YxA s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:YrE(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(YXy s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(YZz s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exact(conj N(conj(Yji z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma YgRr {F} (s z o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b key es bd ls rt v:
mapped s ->Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
QJ.entry_call s(strlit "to_address_masked")es bd ls rt ->
evaluate(bd,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b(set_var key v(set_locals(locals s)z)) /\v=ValWord(ev+n2w 240)%w.
Proof.
intros Ms(N&Ix&LF&LH)Entry Body.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof Entry as(vs&A&L&_).
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock s)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 LF)).
pose proof(YdFc(set_locals ls(dec_clock s))z ev v Ev Body)as ->.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YwW(set_locals ls(dec_clock s))z ev _(proj1 Ms)Ev Roof Body)as(Gl&Mem).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
pose proof(Yji s(set_locals ls(dec_clock s))o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as(Lx&Cx&Ox).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct(YfYU(set_locals ls(dec_clock s))z o root stack ev rec tail l bs tx msg fence first N Gl D B0 ltac:(intros x[X|[X|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia])Lx Cx Ox)as(Lz&Cz&Oz).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z)by exact(conj Lz(conj Cz Oz)).
set(u:=set_var key(ValWord(ev+n2w 240)%w)(set_locals(locals s)z))in*.
assert(Bind:YxA s u key(strlit "to_address_masked")es).
{ exists vs,(Yh guestFn_to_address_masked),ls,rt,(ValWord(ev+n2w 240)%w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:YrE(strlit "to_address_masked")=Some 0)by(vm_compute;reflexivity).
destruct(YXy s u key(strlit "to_address_masked")es ev rec 0 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(YZz s u key(strlit "to_address_masked")es ev 0 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
split;[|reflexivity].
exact(conj N(conj(Yji z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma YgRs {F} (s z o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b p:
Yef(effect_function YcH 2)p=true ->
mapped s ->Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(p,s)=(None,z) ->
mapped z/\Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z.
Proof.
intros C M(N&I&LF&LH)E.
destruct(YaM _ _ _ N)as((Fr&_) &_).
pose proof(Ytc s z o root stack ev rec tail l bs tx msg fence first p 2 None C M N I E Logic.I)as J.
pose proof(YqG p s z ev rec 2 None bs pl rows n bo arr tx log builder msg fence first C M Fr(conj(proj1 LF)LH)E Logic.I)as K.
pose proof(Ysc p s z ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b C M Fr LF E Logic.I)as L.
exact(conj(YQ _ _ _ _ E M)(conj N(conj J(conj L(proj2 K))))).
Qed.
End QbXe.

Module QbXf.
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
Import QmG QaB QjA QIF QbXb QbHK Qar QY QT QU QDr QcA Qap QaF QQ QbP Qbn Qac Qbz Qbo QaI QN Qas QaQ Qc0 QhR Qbt.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.

Import alignment.


Definition YgRt {F}(s t:state 64 F)tab addr:Prop:=
Yl t=Yl s \/
exists en fin rv,Yl en=Yl s/\Yl t=Yl fin/\
Ya en(strlit "t")tab/\Ya en(strlit "key")addr/\Ya en(strlit "value")(n2w 1) /\
evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin).

Lemma YgRu {F}(s t en fin:state 64 F)tab addr:
Yl en=Yl s ->Yl t=Yl fin ->
YgRt en fin tab addr ->YgRt s t tab addr.
Proof. unfold YgRt;intros E Fm;rewrite<-E,Fm;trivial. Qed.

Lemma YgRv {F}(s t:state 64 F)ev r addr ret:
YH ev ->mapped s ->YF s ev ->Yj s ev 168=Word(Yx r) ->
Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
YgRt s t(Yx r)addr.
Proof.
intros Fr M Ev S168 Addr Run.
set(tab:=Yx r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycf s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Yaa(memory s)ev 168))by apply Ybp.
assert(Tab:Yaa(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaD warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Yc1 s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Ygk 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeI s ev 168(Yaa(memory s)ev 168)Ev D(Ybp s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
right;exists en,fin,rv;exact(conj eq_refl(conj(eq_trans EndFrame Inner)(conj eq_refl(conj eq_refl(conj eq_refl SetCall))))).
Qed.

Lemma YgRw {F}(s t:state 64 F)ev r addr c ret:
YH ev ->mapped s ->YF s ev ->Yj s ev 168=Word(Yx r) ->
Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->
evaluate(Yh guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->
YgRt s t(Yx r)addr.
Proof.
intros Fr M Ev S168 Addr C Run.
change(evaluate(Seq(If YI2 YYA panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaD(If YI2 YYA panLang.Skip)_ s t ret eq_refl Run)as(u&Guard&End).
assert(EndFrame:Yl t=Yl u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YI2 eval]in Guard;unfold Ya in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(Yc1 s u None _ _ Guard)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &WCall&Inner&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in*end.
exact(YgRu s t en fin _ _ eq_refl(eq_trans EndFrame Inner)
(YgRv en fin ev r addr rv Fr M Ev S168 eq_refl WCall)).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as<-;now left.
Qed.

Lemma YgRx {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b c ck:
mapped s ->Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(YDU ck,s)=(None,t) ->
Yam t bs pl rows n bo arr tx log builder msg fence first ->
Yfu s t tx msg.
Proof.
intros M(N&Ix&LF&LH)Addr C E Post.
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
pose proof LF as((Act&_) & (hp&old&fresh&warm&Lay) & (fl&Rows) &Links).
pose proof Rows as(TA&_).
assert(S168:Yj s ev 168=Word(Yx a))by(rewrite TA;apply Ybp).
assert(S152:Yj s msg 152=Word(Yx a))by(rewrite TA,(proj1 Links);apply Ybp).
destruct(Yc1 s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YgRu s t en z _ _ eq_refl Ft
(YgRw en z ev a(ev+n2w 240)%w c rv Fr M Act S168 eq_refl eq_refl Body))
as[Frame|(entry&fin&ret&Start&End&T&K&V&SetCall)].
- exact(Ygy s t tx msg Frame).
- pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&Warm&_).
destruct(Ybl _ _ _ _(Build_record_table 152 20 24 4)Warm(or_introl eq_refl))as(pre&item&rest&Eq& ((_&Slot) &_)).
change(Yj s msg 152=Word(Yx item))in Slot.
rewrite S152 in Slot;injection Slot as Same.
rewrite Same in T.
refine(YgRf s t entry fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item _ _ ret
Lay Post _ M Start End T K V SetCall).
right;left;rewrite Eq;apply in_elt.
Qed.
End QbXf.

Module QbXg.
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
Import QjA QIF QbXb QIQ QbXf Qar QY QT QU QcA QZ QQ QbP QeI QaI Qmc QN Qas QbHJ QaQ Qbt Qae QVE QgL Qaz.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.

Import alignment.



Lemma YgRy {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b rv:
mapped s ->Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ya s(strlit "addr")(ev+n2w 240)%w ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return rv),t) ->
YdR t bs pl rows n bo arr tx log builder msg fence first/\Yfu s t tx msg/\
(forall x,w2n Yz<=w2n x ->memory t x=memory s x).
Proof.
intros M(N&Ix&LF&LH)Addr E.
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YxN s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj s ev 168=Word(Yx a))by(rewrite TA;apply Ybp).
assert(S152:Yj s msg 152=Word(Yx a))by(rewrite TA,(proj1 Links);apply Ybp).
pose proof(proj2(proj2(proj1 LH)))as Idx.
destruct(Yfft s t o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a hp(ev+n2w 240)%w rv N Fr
Ix RM M Act S168 S152 Row Hp Al Lim Bytes Hi Fit Addr Idx E)as(_&Post&It).
pose proof(YfgU s t ev bs pl rows n bo arr tx log builder msg fence first(YE bs)a _ rv
Fr RM(proj1(proj2(proj1 LH)))M Act S168 S152 Addr E)as Cache.
refine(conj(conj Post(conj Cache It))(conj _(warm_address_above s t ev a hp _ rv Fr M Act S168 Row Hp Lim Addr E))).
destruct(YgRv s t ev a _ rv Fr M Act S168 Addr E)
as[Frame|(entry&fin&ret&Start&End&T&K&V&SetCall)].
- exact(Ygy s t tx msg Frame).
- pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&Warm&_).
destruct(Ybl _ _ _ _(Build_record_table 152 20 24 4)Warm(or_introl eq_refl))as(pre&item&rest&Eq& ((_&Slot) &_)).
change(Yj s msg 152=Word(Yx item))in Slot.
rewrite S152 in Slot;injection Slot as Same.
rewrite Same in T.
refine(YgRf s t entry fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item _ _ ret
Lay Post _ M Start End T K V SetCall).
right;left;rewrite Eq;apply in_elt.
Qed.
End QbXg.

Module QbXh.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qeo QjA QIF QbXd QDo QbXe QbXg Qiz QdZ Qcv Qe2 QT QU Qfb Qzu Qan QaJ QZ QcH Qoo QQ Qeg QbP QeF Qab Qai QjV Qel Qao QJ QeI Qgr Qac Qag Qbo Qjh Qaa QaI QN Qa2 QG Qae QgL.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Import ListNotations.
Definition YgRz:=Eval cbv[Qeg.site Yh guestFn_op_selfdestruct body]in Qeg.site[right_seq;nested;nested;nested;nested;right_seq;right_seq]opcode.

Import Qbg QMM QAT Qh3 Qii QY QaF.
Lemma YgS0 {F}(m d:state 64 F)ev args:
mapped m ->YF m ev ->
evaluate(Call(Some(None,None))(strlit "charge_gas")args,m)=(None,d) ->
forall x,x<>(ev+n2w 64)%w ->x<>(ev+n2w 184)%w ->memory d x=memory m x.
Proof.
intros M A Pay x H1 H2.
destruct(Yc1 m d None _ _ Pay)as(p&ls&rt&v&z&En&Run&Eq&_).
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QAT.charge_lookup)as ->.
rewrite(f_equal(@memory 64 _)Eq:memory d=memory z).
exact(proj2(YJV(set_locals ls(dec_clock m))z ev v A Run)x H1 H2).
Qed.

Lemma YgS1 {F} (h x o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args f:
mapped h ->Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->YN site f args ->
List.In f YMe ->
exists d,mapped d/\Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b d/\
Ya d(strlit "beneficiary")(ev+n2w 240)%w/\
(forall loc,w2n loc+8<=scratchStart \/loc=(ev+n2w 112)%w ->memory d loc=memory h loc) /\reached opcode h YgRz d/\lreach YgRz d site x.
Proof.
intros M B At Here Kind.
apply YeD in At;destruct At as[[->_]|[No|(s&Stat&Pop)]];[contradiction| |].
{ exfalso;refine(YmZ _ _ _ _ _ _ _ No Here);destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity. }
lazymatch type of Stat with evaluate(?q,_)=_=>
assert(Ck:Yef(effect_function YcH 2)q=true)by(vm_compute;reflexivity);
destruct(YgRs h s o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b q Ck M B Stat)as(Ms&Bs);clear Ck end.
apply YgU in Pop;destruct Pop as[[->_]|(p&ls&rt&v&z&En&Call&Sh&Rt&Mask)].
{ destruct Here as[Bad _];destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];discriminate Bad. }
pose proof(YgRq s z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
(strlit "bv")p ls rt v Ms Bs En Call)as B1.
set(u:=set_var(strlit "bv")v(set_locals(locals s)z))in*.
assert(M1:mapped u)by exact(YQ _ _ _ _ Call Ms).
apply YgU in Mask;destruct Mask as[[->_]|(p1&ls1&rt1&v1&z1&En1&Call1&Sh1&Rt1&Read)].
{ destruct Here as[Bad _];destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];discriminate Bad. }
destruct(YgRr u z1 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
(strlit "beneficiary")_ p1 ls1 rt1 v1 M1 B1 En1 Call1)as(B2& ->).
set(w:=set_var(strlit "beneficiary")(ValWord(ev+n2w 240)%w)(set_locals(locals u)z1))in*.
assert(M2:mapped w)by exact(YQ _ _ _ _ Call1 M1).
apply YgU in Read;destruct Read as[[->_]|(p2&ls2&rt2&v2&z2&En2&Call2&Sh2&Rt2&Gas)].
{ destruct Here as[Bad _];destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];discriminate Bad. }
destruct(YBi w z2(strlit "is_warm_address")_ _ _ _ _ ltac:(vm_compute;reflexivity) (proj1 M2)En2 Call2)as(Mem&Gl).
destruct(evaluate_invariants _ _ _ _ Call2)as(D&_&Byte&_).
apply Qoo.lreach_dec in Gas;destruct Gas as[[->_]|(cost&Cost&Ax)];[contradiction|].
set(y:=set_var(strlit "gas_cost")cost(set_var(strlit "warm")v2(set_locals(locals w)z2)))in*.
assert(My:mapped y)by exact(YQ _ _ _ _ Call2 M2).
assert(Eq:Yy y=Yy w)by(change((memory z2,globals z2)=(memory w,globals w));now rewrite Mem,Gl).
pose proof(Y4z o w y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq D Byte B2)as By.
assert(Ay:Ya y(strlit "beneficiary")(ev+n2w 240)%w).
{ unfold Ya,y,w;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;repeat destruct(decide _);try reflexivity;congruence. }
apply YeD in Ax;destruct Ax as[[->_]|[No|(m&Adj&Debit)]];[contradiction| |].
{ exfalso;refine(YmZ _ _ _ _ _ _ _ No Here);destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity. }
lazymatch type of Adj with evaluate(?q,_)=_=>
assert(Ck:Yef(effect_function YcH 2)q=true)by(vm_compute;reflexivity);
destruct(YgRs y m o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b q Ck My By Adj)as(Mm&Bm);clear Ck end.
assert(Am:Ya m(strlit "beneficiary")(ev+n2w 240)%w).
{ lazymatch type of Adj with evaluate(?q,_)=_=>unfold Ya;rewrite(YeG(strlit "beneficiary")(q,y)ltac:(vm_compute;reflexivity)None m Adj(or_introl eq_refl));exact Ay end. }
apply YeD in Debit;destruct Debit as[[->_]|[No|(d&Pay&Next)]];[contradiction| |].
{ exfalso;refine(YmZ _ _ _ _ _ _ _ No Here);destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity. }
lazymatch type of Pay with evaluate(?q,_)=_=>
assert(Ck:Yef(effect_function YcH 2)q=true)by(vm_compute;reflexivity);
destruct(YgRs m d o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b q Ck Mm Bm Pay)as(Md&Bd);clear Ck end.
assert(Ad:Ya d(strlit "beneficiary")(ev+n2w 240)%w).
{ lazymatch type of Pay with evaluate(?q,_)=_=>unfold Ya;rewrite(YeG(strlit "beneficiary")(q,m)ltac:(vm_compute;reflexivity)None d Pay(or_introl eq_refl));exact Am end. }
assert(Path:reached opcode h YgRz d).
{ assert(Shape:One=shape_of cost)by(cbn[eval]in Cost;injection Cost as<-;reflexivity).
lazymatch type of Stat with evaluate(?q,_)=_=>
lazymatch type of Pay with evaluate(?p,_)=_=>
lazymatch type of Adj with evaluate(?adj,_)=_=>
set(t3:=Seq p YgRz);
set(t2:=Seq adj t3);
set(t1:=Dec(strlit "gas_cost")One(panLang.Const(n2w 5000))t2);
set(t0:=DecCall(strlit "warm")One(strlit "is_warm_address")[Var Local(strlit "beneficiary")]t1);
set(tm:=DecCall(strlit "beneficiary")One(strlit "to_address_masked")[Var Local(strlit "bv")]t0);
set(tp:=DecCall(strlit "bv")(Comb[One;One;One;One])(strlit "stack_pop")[]tm);
pose proof(lrs _ _ _ _ _ _(lr0 _ _)(l_seqr q tp h s Stat))as P0;
pose proof(lrs _ _ _ _ _ _ P0(l_cont _ _ _ _ _ _ _ _ _ _ _ En Call Sh Rt))as P1;
pose proof(lrs _ _ _ _ _ _ P1(l_cont _ _ _ _ _ _ _ _ _ _ _ En1 Call1 Sh1 Rt1))as P2;
pose proof(lrs _ _ _ _ _ _ P2(l_cont _ _ _ _ _ _ _ _ _ _ _ En2 Call2 Sh2 Rt2))as P3;
pose proof(lrs _ _ _ _ _ _ P3(l_dec _ _ _ _ _ _ Cost Shape))as P4;
pose proof(lrs _ _ _ _ _ _ P4(l_seqr adj t3 y m Adj))as P5;
exact(Yac _ _ _ _(lrs _ _ _ _ _ _ P5(l_seqr p YgRz m d Pay)))
end end end. }
exists d;refine(conj Md(conj Bd(conj Ad(conj _(conj Path Next))))).
destruct(YaM _ _ _(proj1 B))as((Fr&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Es:YF s ev)by exact(proj1(proj1(proj1(proj2(proj2 Bs))))).
assert(Eu:YF u ev)by exact(proj1(proj1(proj1(proj2(proj2 B1))))).
assert(Em:YF m ev)by exact(proj1(proj1(proj1(proj2(proj2 Bm))))).
pose proof(proj2(Y1q s ev(strlit "stack_pop") []1 _ _ _ _ _ eq_refl Ms Fr Es En Call Logic.I))as PopW.
pose proof(proj2(Y1q u ev(strlit "to_address_masked")_ 0 _ _ _ _ _ eq_refl M1 Fr Eu En1 Call1 Logic.I))as MaskW.
assert(Hs:memory s=memory h).
{ lazymatch type of Stat with evaluate(?q,_)=_=>
exact(f_equal fst(Ydk _(YbQ 8)q ltac:(vm_compute;reflexivity)h s _(proj1 M)Stat))end. }
assert(Hm:memory m=memory y).
{ lazymatch type of Adj with evaluate(?q,_)=_=>
exact(f_equal fst(Ydk _(YbQ 8)q ltac:(vm_compute;reflexivity)y m _(proj1 My)Adj))end. }
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros loc KindLoc.
assert(Away:forall i,i=16 \/i=64 \/i=184 ->loc<>(ev+n2w i)%w).
{ intros i I ->;destruct KindLoc as[Low|E];[rewrite Off in Low by lia;lia|apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]. }
assert(Unt:YLE ev loc).
{ split;[apply Away;tauto|destruct KindLoc as[Low| ->];[lia|rewrite Off by lia;lia]]. }
rewrite(YgS0 m d ev _ Mm Em Pay loc(Away 64 ltac:(tauto))(Away 184 ltac:(tauto))),Hm.
change(memory z2 loc=memory h loc);rewrite Mem.
change(memory z1 loc=memory h loc);rewrite(MaskW loc Unt).
change(memory z loc=memory h loc);rewrite(PopW loc Unt),Hs;reflexivity.
Qed.

Lemma destruct_warm_site {F} (h x o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args:
mapped h ->Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->YN site(strlit "warm_address")args ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x/\
Ya x(strlit "beneficiary")(ev+n2w 240)%w/\args=[Var Local(strlit "beneficiary")].
Proof.
intros M B At Here.
destruct(YgS1 h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args _ M B At Here(or_introl eq_refl))as(d&Md&Bd&Ad&Keep&Path&Next).
unfold YgRz in Next.
apply YeD in Next;destruct Next as[[->_]|[Branch|(later&_&No)]];[contradiction| |].
2:{ exfalso;refine(YmZ _ _ _ _ _ _ _ No Here);vm_compute;reflexivity. }
apply YFo in Branch;destruct Branch as[[->_]|(flag&_&Step)];[contradiction|].
destruct(negb _)in Step.
- destruct(call_leaf _ _ _ _ _ Step)as(-> & ->).
exact(conj Bd(conj Ad(eq_sym(proj2 Here)))).
- exfalso;refine(YmZ _ _ _ _ _ _ _ Step Here);vm_compute;reflexivity.
Qed.


Lemma YgS2 {F} (x o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b body ls rt v z:
mapped x ->Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
w2n YG<=w2n bs ->
Ya x(strlit "beneficiary")(ev+n2w 240)%w ->
QJ.entry_call x(strlit "warm_address")[Var Local(strlit "beneficiary")]body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
Ygd z/\Yfu x z tx msg/\
YdR z bs pl rows n bo arr tx log builder msg fence first/\(forall p,w2n Yz<=w2n p ->memory z p=memory x p).
Proof.
intros Mx Bx Floor Addr En Run.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(YgRy y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v Mx
(Yf6 o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
eq_refl Run)as(R&W&High).
refine(conj _(conj(YgB x y z tx msg(Ygy x y tx msg eq_refl)W)(conj R High))).
destruct(proj1 R)as(hp&_&_&_&Hp&Al&Lim&BT&TF&FM&MF&FH&_).
exists hp;split;[exact Hp|split;[change(2701132496<=w2n bs)in Floor;unfold sourceBase;lia|auto]].
Qed.

Lemma YgS3 {F} (h x o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args body ls rt v z:
mapped h ->Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
w2n YG<=w2n bs ->
lreach opcode h site x ->YN site(strlit "warm_address")args ->
QJ.entry_call x(strlit "warm_address")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
Ygd z/\Yfu x z tx msg/\
YdR z bs pl rows n bo arr tx log builder msg fence first/\(forall p,w2n Yz<=w2n p ->memory z p=memory x p).
Proof.
intros M B Floor At Here En Run.
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
exact(YgS2 x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b body ls rt v z
(path_mapped _ _ _ _ M(Yac _ _ _ _ At))Bx Floor Addr En Run).
Qed.

Theorem YgS4 {F} main(start s t:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
mapped start ->reached main start YA s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
Ycc s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
(forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->
List.In f(List.tl YMe) ->lreach opcode h site x ->YN site f args ->
Ygd x ->Yfu s x tx msg ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Ygd z/\Yfu s z tx msg) ->
evaluate(YA,s)=(None,t) ->Yfu s t tx msg.
Proof.
intros M Site Fetch B Floor Time Writers Run.
pose proof B as(N& (X&_) & (Stack&RM&_) &_).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct RM as(hp&_&_&_&Hp&Al&Lim&BT&TF&FM&MF&FH&_).
assert(Range:Ygd s).
{ exists hp;split;[exact Hp|split;[change(2701132496<=w2n bs)in Floor;unfold sourceBase;lia|auto]]. }
change(w2n hp<=scratchStart)in Lim.
refine(YgRS main start s t ev rec tx msg lower M Stack Site Fetch Fr Gap
(YcD s ev rec(proj1 X))ltac:(lia)ltac:(lia)Range Time _ Run).
intros h site f args x body ls rt v z Hit Eq[<-|Other]At Here Hx Rx En Call Bound.
- destruct(YgS3 h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args body ls rt v z
(path_mapped _ _ _ _ M Hit)(Yf6 s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)
Floor At Here En Call)as(H&R&_).
exact(conj H(YgB s x z tx msg Rx R)).
- exact(Writers h site f args x body ls rt v z Hit Eq Other At Here Hx Rx En Call Bound).
Qed.

Lemma YST {F} (h x o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args:
mapped h ->Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
w2n YG<=w2n bs ->
lreach opcode h site x ->YN site(strlit "is_account_alive")args ->
YdR x bs pl rows n bo arr tx log builder msg fence first/\Ya x(strlit "beneficiary")(ev+n2w 240)%w/\args=[Var Local(strlit "beneficiary")].
Proof.
intros M B Floor At Here.
destruct(YgS1 h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args _ M B At Here
(or_intror(or_introl eq_refl)))as(d&Md&Bd&Ad&Keep&Path&Next).
unfold YgRz in Next.
apply YeD in Next;destruct Next as[[->_]|[No|(u&Warm&Later)]];[contradiction| |].
{ exfalso;refine(YmZ _ _ _ _ _ _ _ No Here);vm_compute;reflexivity. }
assert(Post:YdR u bs pl rows n bo arr tx log builder msg fence first/\Ya u(strlit "beneficiary")(ev+n2w 240)%w).
{ destruct(YdPQ _ _ _ _ Warm)as(flag&_& [(_&Call)|(_& ->)]).
- destruct(Yc1 d u None _ _ Call)as(p&ls&rt&v&z&En&Run&Eq&Loc).
destruct(YgS2 d o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b p ls rt v z
Md Bd Floor Ad En Run)as(_&_&R&_).
split;[apply(Yim z);[exact R|exact(f_equal(@Yy _)Eq)|exact(f_equal(@memaddrs 64 _)Eq)|exact(f_equal(@be 64 _)Eq)]|].
unfold Ya;rewrite Loc;exact Ad.
- destruct Bd as(_&_& (_&R&_) &LH).
exact(conj(proj1 LH)Ad). }
apply Qoo.lreach_dec in Later;destruct Later as[[->_]|(orig&_&Alive)];[contradiction|].
apply YgU in Alive;destruct Alive as[[-> ->]|(p&ls&rt&v&z&_&_&_&_&No)].
- destruct Post as(R&Key).
split;[apply(Yim u);[exact R|reflexivity|reflexivity|reflexivity]|].
split;[|exact(eq_sym(proj2 Here))].
exact(Yffw u u(strlit "originator") (strlit "beneficiary")orig _ ltac:(discriminate)Key).
- exfalso;refine(YmZ _ _ _ _ _ _ _ No Here);vm_compute;reflexivity.
Qed.


Theorem YgS5 input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
mapped start ->reached main start YA s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
Ycc s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
(forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->
List.In f(List.tl(List.tl YMe)) ->lreach opcode h site x ->YN site f args ->
Ygd x ->Yfu s x tx msg ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Ygd z/\Yfu s z tx msg) ->
evaluate(YA,s)=(None,t) ->Yfu s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Floor Time Writers Run.
refine(YgS4 main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
M Site Fetch B Floor Time _ Run).
intros h site f args x body ls rt v z Hit Eq[<-|Other]At Here Hx Rx En Call Bound.
2:{ exact(Writers h site f args x body ls rt v z Hit Eq Other At Here Hx Rx En Call Bound). }
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
destruct(YST h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args Mh
(Yf6 s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)
Floor At Here)as((R&Cache&I) &Addr& ->).
pose proof(Yac _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ Mh Atx)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))as Visit.
destruct(YaM _ _ _(proj1 B))as(((Pf&Rf&_) &_) &_).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(YdM x y bs tx eq_refl I)as(Tx&Bl).
destruct(YgRo input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Call Bound Floor(ev+n2w 240)%w(or_introl(conj Tx(conj Hi Fit))) (or_introl(conj Bl(conj Hi Fit)))eq_refl
(Ycl x y _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R))as(Post&W).
split;[|exact(YgB s x z tx msg Rx(YgB x y z tx msg(Ygy x y tx msg eq_refl)W))].
destruct Post as(hp&_&_&_&Hp&Al&Lim&BT&TF&FM&MF&FH&_).
exists hp;split;[exact Hp|split;[change(2701132496<=w2n bs)in Floor;unfold sourceBase;lia|auto]].
Qed.
End QbXh.

Module QbXi.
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
Import QjA QDo QbXh QbVz QdZ QY QT Qah QU Qce Qzu Qan QZ QaF Qm5 QgL Qb8p Qoo QQ Qeg QbP Qbn Qao QJ Qac Qag Qbo Qjh QN Qa2 Qc0 QhR Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Definition destruct_alive:=Eval cbv[Qeg.site YgRz]in Qeg.site[right_seq;nested]YgRz.

Lemma YgS6(h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args f:
mapped h ->Yl h=Yl o ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
Yyc o ev msg bs ->w2n YG<=w2n bs ->
lreach opcode h site x ->YN site f args ->List.In f(List.tl YMe) ->
exists y key,mapped y/\YdR y bs pl rows n bo arr tx log builder msg fence first/\
Ya y(strlit "beneficiary")(ev+n2w 240)%w/\Ya y(strlit "originator")key/\
YcL bs key/\reached opcode h destruct_alive y/\lreach destruct_alive y site x.
Proof.
intros M Eq B(pm&key&Ptr&Cell&Key&Loc)Floor At Here In.
destruct(YgS1 h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args f M B At Here
(or_intror In))as(d&Md&Bd&Ad&Keep&Path&Next).
unfold YgRz in Next.
apply YeD in Next;destruct Next as[[->_]|[No|(u&Warm&Later)]];[contradiction| |].
{ exfalso;refine(YmZ _ _ _ _ _ _ _ No Here);destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity. }
pose proof(YQ _ _ _ _ Warm Md)as Mu.
pose proof Bd as(N& (_&_&Obs) & ((Act&_) &R&_) &LH).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
assert(Eu:YF u ev).
{ unfold YF in*.
lazymatch type of Warm with evaluate(?q,_)=_=>
rewrite(Yap _ _(proj1 active_writer_table)(q,d)(proj1 Md)eq_refl None u Warm);exact Act end. }
assert(Post:YdR u bs pl rows n bo arr tx log builder msg fence first/\
Ya u(strlit "beneficiary")(ev+n2w 240)%w/\Yj u msg 32=Yj d msg 32/\
(forall p,w2n Yz<=w2n p ->memory u p=memory d p)).
{ destruct(YdPQ _ _ _ _ Warm)as(flag&_& [(_&Call)|(_& ->)]).
- destruct(Yc1 d u None _ _ Call)as(p&ls&rt&v&z&En&Run&End&Locals).
destruct(YgS2 d o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b p ls rt v z
Md Bd Floor Ad En Run)as(_&W&J&High).
split;[apply(Yim z);[exact J|exact(f_equal(@Yy _)End)|exact(f_equal(@memaddrs 64 _)End)|exact(f_equal(@be 64 _)End)]|].
split;[unfold Ya;rewrite Locals;exact Ad|].
unfold Yj;rewrite(f_equal(@memory 64 _)End:memory u=memory z);exact(conj(proj1 W)High).
- exact(conj(proj1 LH)(conj Ad(conj eq_refl(fun _ _=>eq_refl)))). }
destruct Post as(J&Au&Msg&High).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Pu:Yj u ev 112=panSem.Word pm).
{ unfold Yj;rewrite High,Keep,(f_equal(@memory 64 _)Eq:memory h=memory o);[exact Ptr|now right|].
change(w2n Yz)with scratchStart;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Cu:Yj u pm 32=panSem.Word key).
{ destruct Loc as[->|Top].
- rewrite Msg;unfold Yj;rewrite Keep,(f_equal(@memory 64 _)Eq:memory h=memory o);[exact Cell|left].
destruct R as(hp&_&_&_&_&_&Lim&_&_&_&Fit&Cap&_).
change(w2n hp<=scratchStart)in Lim;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- unfold Yj;rewrite High;[rewrite Obs;[exact Cell|]|change(w2n Yz)with scratchStart;lia].
split;[now right|intro Bad;rewrite Bad,Yq in Top by(pose proof(w2n_lt ev);lia);lia]. }
apply Qoo.lreach_dec in Later;destruct Later as[[->_]|(orig&LoadOrig&Alive)];[contradiction|].
assert(Arg:orig=ValWord key).
{ refine(loaded_word u _(pm+n2w 32)%w key orig _ Cu LoadOrig).
pose proof(YeI u ev 112 pm Eu(Ycf u ev 112 Mu Fr ltac:(lia)eq_refl)Pu)as Get.
change(eval u(Op asm.Add[Ygk 112;panLang.Const(n2w 32)])=Some(ValWord(pm+n2w 32)%w)).
cbn[eval extra.OPT_MMAP];rewrite Get;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. }
subst orig.
exists(set_var(strlit "originator")(ValWord key)u),key.
split;[exact Mu|split;[apply(Yim u);[exact J|reflexivity|reflexivity|reflexivity]|]].
refine(conj _(conj _(conj Key(conj _ Alive)))).
3:{ unfold YgRz in Path.
lazymatch type of Path with reached _ _(Seq ?q(Dec ?name ?sh ?e ?tl))_=>
pose proof(reached_child _ _ _ _ _ _ Path(seq_right_run _ _ _ _ Warm))as Next;
exact(reached_child _ _ _ _ _ _ Next(dec_run name sh e tl u _ LoadOrig eq_refl))end. }
- exact(Yffw u u(strlit "originator") (strlit "beneficiary") (ValWord key)_ ltac:(discriminate)Au).
- exact(Yffv u u _ _).
Qed.
End QbXi.

Module QbXj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl QwP Qeb QaB Qaiu QT QU QbHM Qan Q1c Qaj QO4 QOs QUm Q7L QM8 QgL Qr2 QQ QbT Qa8 QMe QbOe Qab Qai QiL QJ Qaiw QeI Qgr Qac Qbo Qaa Qbj QaI QN QG Qaz QaQ Qad Qbp.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Theorem YgS7 input ctxt s0 k st last lower bs pl rows n bo arr tx log builder msg fence first buf target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start block_lookup_tail st ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in
R st ->YZo st tx ->YXn st bs target ->YfO st tx buf ->w2n bs<=w2n buf ->w2n YG<=w2n bs ->
Ya st(strlit "addr")target ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock last ->R last/\YfO last tx buf/\YbW last bs tx.
Proof.
intros D start At0 U P R Tables Acc Block Cache Low Floor Addr Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At0)as Ms.
destruct(Yph _ _ st last target rv(reached_root block_lookup_tail st) (proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- split;[eapply Ycl;[exact Eq|exact Tables]|exact(conj(Yi3 st last _ _ Eq Cache)(YdM st last _ _ Eq(conj Acc(YddW st bs target Block))))].
- pose proof(Ycl st en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Re.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
destruct(YddU en fin bs pl rows n bo arr tx log builder msg fence first target v Re(YDD st en bs target Entry Block)Me Key Mark)as(Rf&Bf).
pose proof(YddP en fin bs pl rows n bo arr tx log builder msg fence first v Re(Y2f st en tx Entry Acc)Me Mark)as Af.
pose proof(Ydbm en fin bs pl rows n bo arr tx log builder msg fence first buf v Re(Yi3 st en _ _ Entry Cache)Me Mark)as Cf.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as End.
destruct(YfgO input ctxt s0 k before done_ lower bs pl rows n bo arr tx log builder msg fence first buf rv D(Qaa.Yn _ _ _ _ _ _ At0 AtW)U P(Ycl fin before _ _ _ _ _ _ _ _ _ _ _ _ Next Rf)(YdM fin before _ _ Next(conj Af Bf))(Yi3 fin before _ _ Next Cf)Low Floor Read ltac:(lia))as(Rw&Cw&Iw).
split;[eapply Ycl;[exact Exit|exact Rw]|exact(conj(Yi3 done_ last _ _ Exit Cw)(YdM done_ last _ _ Exit Iw))].
Qed.

 
Theorem YgS8 input ctxt s0 k ex result rv target lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_get_account_optional)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock result ->w2n YG<=w2n bs ->
let buf:=YE bs in
Yam ex bs pl rows n bo arr tx log builder msg fence first ->YfO ex tx buf ->Y9z true ex tx target ->YXn ex bs target ->
Yaj bs tx ->Ya ex(strlit "addr")target ->
evaluate(Yh guestFn_get_account_optional,ex)=(Some(panSem.Return rv),result) ->
Yam result bs pl rows n bo arr tx log builder msg fence first/\YfO result tx buf/\YbW result bs tx.
Proof.
intros D start At U P Time Floor buf Tables C A B Order Addr Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof Run as Run1;rewrite(proj1 installed_account_marks)in Run1.
destruct(YaD(YdX 8 "addr")_ ex result rv eq_refl Run1)as(after&Mark&Tail).
assert(AtA:reached QG.entry_call start(YmO(Yh guestFn_get_account_optional))after).
{ eapply reached_child;[exact At|rewrite(proj1 installed_account_marks)at 2;exact(seq_right_run _ _ _ _ Mark)]. }
assert(After:reached(Yh guestFn_get_account_optional)ex(YmO(Yh guestFn_get_account_optional))after).
{ eapply reached_child;[exact(reached_root _ _)|rewrite(proj1 installed_account_marks)at 2;exact(seq_right_run _ _ _ _ Mark)]. }
set(mark:=ex).
assert(Entry:Yl mark=Yl ex)by reflexivity.
assert(Ca:YfO after tx buf).
{ exact(Y2e mark after bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32)"addr" target Tables C(or_introl eq_refl)eq_refl Me Addr Mark). }
assert(Ex:mapped ex)by exact Me.

assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
destruct(YdcP true mark after bs pl rows n bo arr tx log builder msg fence first target(Ycl ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(YJY true ex mark tx target Entry A)Mm Addr Mark)as(Ra&Aa).
pose proof(YdcM mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target(Ycl ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(YDD ex mark _ _ Entry B)(or_introl eq_refl)Mm Addr Mark)as Ba.
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Ka:Ya after(strlit "addr")target)by(destruct(Yc1 mark after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
destruct(Yx3 _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- split;[eapply Ycl;[exact Hit|exact Ra]|exact(conj(Yi3 after result _ _ Hit Ca)(YdM after result _ _ Hit(conj(YddV false after tx target Aa)(YddW after bs target Ba))))].
- assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
pose proof(Ycl after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(YdcP false m z bs pl rows n bo arr tx log builder msg fence first target Rm(YJY false after m tx target Fm Aa)M2 K2 Write)as(Rz&Az).
pose proof(Y2e m z bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(Yi3 after m _ _ Fm Ca) (or_introl eq_refl)eq_refl M2 K2 Write)as Cz.
assert(K3:Ya z(strlit "addr")target)by(destruct(Yc1 m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
pose proof(YdcM m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(YDD after m _ _ Fm Ba)(or_introl eq_refl)M2 K2 Write)as Bz.
pose proof(Ya6 _ _ _ _ _ _ _ _ Where Run Read)as Ck.
assert(TimeIn:lower<=clock last)by lia.
destruct(YgS7 input ctxt s0 k z last lower bs pl rows n bo arr tx log builder msg fence first buf target v D(Qaa.Yn _ _ _ _ _ _ At Where)U P Rz Az Bz Cz ltac:(unfold buf;pose proof(proj1 Order);lia)Floor K3 Read TimeIn)as(Rf&Cf&Ifin).
split;[eapply Ycl;[exact Final|exact Rf]|exact(conj(Yi3 last result _ _ Final Cf)(YdM last result _ _ Final Ifin))].
Qed.

 
Theorem Y9v input ctxt s0 k s t ret target lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_get_account)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock t ->w2n YG<=w2n bs ->
let buf:=YE bs in
Yam s bs pl rows n bo arr tx log builder msg fence first ->YfO s tx buf ->YbW s bs tx ->
Yaj bs tx ->Ya s(strlit "addr")target ->Yd5 s bs tx target ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
Yam t bs pl rows n bo arr tx log builder msg fence first/\YfO t tx buf/\YbW t bs tx.
Proof.
intros D start At U P Time Sponge buf Tables C Idx Order Addr Mode Run.
set(R:=fun u:state 64 HostMemory.HostMemory=>Yam u bs pl rows n bo arr tx log builder msg fence first/\YfO u tx buf/\YbW u bs tx).
change(R t).
refine(YLL input ctxt s0 k(Yh guestFn_get_account)s s t ret R D At(reached_root _ _)(conj Tables(conj C Idx))_ _ _ _ Run).
- intros u v E(Ru&Cu&Iu);split;[exact(Ycl u v _ _ _ _ _ _ _ _ _ _ _ _ E Ru)|split;[exact(Yi3 u v _ _ E Cu)|exact(YdM u v _ _ E Iu)]].
- intros u(Ru&_&_).
pose proof Ru as(hp&old&fresh&warm&H&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
exists hp;split;[exact H|split;[exact Al|split;[lia|exact Lim]]].
- intros u v hp next(Ru&Cu&Iu)HF.
pose proof Ru as(h0&old&fresh&warm&H0&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
pose proof(table_heap_before _ _ _ _ HF)as Hb.
unfold Yo in H0,Hb;rewrite Hb in H0;injection H0 as<-.
split;[exact(YH0 u v _ _ _ _ _ _ _ _ _ _ _ _ hp next Ru HF)|split].
+exact(Ydbp u v hp next tx buf Cu Hb(table_heap_after _ _ _ _ HF)(proj1(table_heap_span _ _ _ _ HF))ltac:(lia)
(table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(table_older_words _ _ _ _ HF)).
+exact(YddS u v bs pl rows n bo arr tx log builder msg fence first hp next Ru Iu Hb(table_heap_after _ _ _ _ HF)(proj1(table_heap_span _ _ _ _ HF))
(table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(fun a _ Ha=>table_older_words _ _ _ _ HF a Ha)).
- intros en last v Reach Eq AddrP(Re&Ce&Ie)OptRun.
pose proof(Ya6 _ _ _ _ _ _ _ _ Reach Run OptRun)as Ck.
destruct Mode as[(High&Fit)|(A&B)].
2:{ exact(YgS8 input ctxt s0 k en last v target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At Reach)U P ltac:(lia)Sponge Re Ce
(YJY true s en tx target Eq A)(YDD s en bs target Eq B)Order(AddrP target Addr)OptRun). }
exact(YfgQ input ctxt s0 k en last v target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At Reach)U P ltac:(lia)Sponge Re Ce Ie Order(AddrP target Addr)High Fit OptRun).
Qed.
End QbXj.

Module QbXk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA Qtz QY QjI QT QU QZ QQ Qb9 Qoh Qbj QaI QN Qaq Qas Qnw QaQ Qad Qee Qbt QlF QaW QeP QzR Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import Qbd Qb32 Qb4Y.

Definition YgS9 {F}(s:state 64 F)bs tx tab:Prop:=
Yj s bs 72=Word tab \/Yj s tx 8=Word tab \/Yj s tx 40=Word tab.

Lemma YgSA {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
YbY s tx ->Yga s tx ->YgS9 s bs tx tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yj t msg 32=Yj s msg 32/\
(forall a,scratchStart<=w2n a ->memory t a=memory s a) /\
YbY t tx/\Yga t tx.
Proof.
intros Tables Order(St&Cr)Field M T K V Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
assert(Pick:exists r,List.In r((old++fresh)++warm) /\Yx r=tab/\
(List.In r old \/exists spec,List.In spec tx_rows/\(record_offset spec=8 \/record_offset spec=40) /\
Yj s tx(record_offset spec)=Word(Yx r))).
{ destruct Field as[B|T0].
- destruct(Ybl s bs(block_rows++[YaF])old YaF Block
ltac:(apply in_or_app;right;cbn;auto))as(p&r&z&Eq& ((_&Sc) &_)).
assert(In:List.In r old)by(rewrite Eq;apply in_elt).
exists r;split;[apply in_or_app;left;apply in_or_app;auto|].
change(Yj s bs 72=Word(Yx r))in Sc;split;[congruence|auto].
- assert(Spec:exists spec,List.In spec tx_rows/\(record_offset spec=8 \/record_offset spec=40) /\Yj s tx(record_offset spec)=Word tab).
{ destruct T0 as[A|A];[exists(Build_record_table 8 20 24 32)|exists(Build_record_table 40 52 56 8)];cbn[tx_rows List.In record_offset];auto 10. }
destruct Spec as(spec&I&Off&Cell).
destruct(Ybl s tx tx_rows fresh spec Tx I)as(p&r&z&Eq& ((_&Sc) &_)).
exists r;split;[apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt|].
split;[congruence|right;exists spec;auto]. }
destruct Pick as(r&Ir& <- &Place).
destruct(proj1 Group r Ir)as(Ready&Away).
destruct(YoS s t hp ret M H Al Lim Run)as(_&stop&Hp&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Ykj s t hp r key value ret Ready H Lim M T K V Run)as W.
assert(Record:forall base len off,YS bs pl rows n bo arr tx log builder fence first base len ->off+8<=len ->Yj t base off=Yj s base off).
{ intros base len off Own Fit;destruct(Bounds base len Own)as(L&Le&End);unfold Yj.
apply(W base len _ L Le End(proj1(Yfg _ _)Away base len Own));unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
{ assert(Own:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;split;reflexivity).
destruct(Bounds _ _ Own)as(L&Le&End).
unfold Yj;apply(W _ _ _ L Le End(proj1(Yfg _ _)Away _ _ Own)).
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exact(YK2 s t hp r key value ret Ready H Lim M T K V Run)|].
assert(Fit:forall spec,List.In spec tx_rows ->record_offset spec+8<=72).
{ cbn[tx_rows List.In];intros spec[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate. }
assert(Cells:forall spec,List.In spec tx_rows ->Yj t tx(record_offset spec)=Yj s tx(record_offset spec)).
{ intros spec In;apply(Record tx 72);[left;right;auto|exact(Fit spec In)]. }
split;[exact(YhD s t tx Order Cells)|].
assert(Keep:forall spec,List.In spec tx_rows ->(record_offset spec=24 \/record_offset spec=56) ->YfW s tx spec ->YfW t tx spec).
{ intros spec Member Offset(cap&q&P&Slot&Row).
unfold Yo in P,H;rewrite H in P;injection P as<-.
exists stop,q;split;[exact Hp|split;[rewrite Cells by exact Member;exact Slot|]].
apply(Yqr t hp stop q(proj1 Span)).
apply(Yep s t hp q Row Dom Byte).
intros b len a Seg C.
destruct(Ybl s tx tx_rows fresh spec Tx Member)as(p&actual&z&Eq& ((_&Sc) &_&_)).
assert(InFresh:List.In actual fresh)by(rewrite Eq;apply in_elt).
assert(Iq:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(q=actual)by(apply(Ya7 s hp hp q actual(proj1 Row)(proj1(proj1 Group actual Iq)));congruence).
subst actual.
assert(Apart:Yav(YZ q)r).
{ destruct Place as[Old|(tag&Tag&Off&FieldR)].
- apply(proj2 Group r q Ir Iq);intro Same.
rewrite !map_app in ND;apply NoDup_app_remove_r in ND.
apply(YeuI _ _(Yx r)ND);[apply in_map;exact Old|rewrite Same;apply in_map;exact InFresh].
- refine(YeoY s bs pl rows n bo arr tx log builder msg fence first hp tag spec r q
Tables H Tag Member _ FieldR Ready Slot(proj1 Row)).
intros ->;lia. }
pose proof Row as((Base&Wi&Str&Rep) &_);destruct(YcA s hp _ _ _ _ Rep Base Str b len Seg)as(L&N&End).
exact(W b len a L N End(proj1(Yfg _ _)Apart b len Seg)C).
}
split;[refine(Keep _ _ _ St)|refine(Keep _ _ _ Cr)];cbn[tx_rows List.In record_offset];auto 10.
Qed.
End QbXk.

Module QbXl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qeb QaA QgG Qbg QaB QkP QT Q1X QU Qbf QbHL QdI Qbh QMt QaC Qr2 QQ QcI Qaw QwZ QR1 Qab QbD Qag Q5k Q0d QaI QaR QN Qaz QaQ Qad Qam QaW Qae.
Open Scope N_scope.

Import extra.
Local Opaque evaluate Yi guestAst.


Import Qas QbXk Qtz QY QZ QXy Q7w QQq Qee QlF.

Definition YgSB {F}(x y:state 64 F)tx msg:Prop:=
Yj y msg 32=Yj x msg 32/\YbY y tx/\Yga y tx.

Lemma YgSC {F}(x y z:state 64 F)tx msg:
YgSB x y tx msg ->Yy z=Yy y ->memaddrs z=memaddrs y ->be z=be y ->
YgSB x z tx msg.
Proof.
intros(E&Order&St&Cr)Data D B.
pose proof(f_equal fst Data:memory z=memory y)as W.
split;[unfold Yj;rewrite W;exact E|split].
- unfold YbY,Yj;rewrite W;exact Order.
- split;[eapply YA6;[| | |exact St]|eapply YA6;[| | |exact Cr]];assumption.
Qed.

Theorem YgSD {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
let buf:=YE bs in
Yam s bs pl rows n bo arr tx log builder msg fence first ->YfO s tx buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n log ->w2n log+YJ<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->
YbY s tx ->Yga s tx ->YgSB s t tx msg.
Proof.
intros buf Prefix Cache Lo Hi After M Buf Run Order Links.
assert(Floor:w2n buf+64<=w2n tx)by lia.
assert(BeforeLog:w2n bs+80<=w2n log)by lia.
pose proof Prefix as(hp&_&_&_&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
destruct(YNO _(YbQ 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(YgSC s s t tx msg(conj eq_refl(conj Order Links))Data D B).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
pose proof(YQ2 s en _ _ _ _ _ _ _ _ _ _ _ _ Prefix Before De Be)as Pre.
assert(Ce:YfO en tx buf)by(apply(Yw8 s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(Ye9 val(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(YPP entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yz);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(Yjp entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yz);lia)Make)as(Gz&Around).
pose proof(YQ2 en entry _ _ _ _ _ _ _ _ _ _ _ _ Pre eq_refl eq_refl eq_refl)as Re.
destruct(evaluate_invariants _ _ _ _ Make)as(Dz&_&Bz&_).
pose proof(Ydbi entry z _ _ _ _ _ _ _ _ _ _ _ _ Re Lo Floor Gz Dz Bz Around)as Ck.
destruct(YgSC s s entry tx msg(conj eq_refl(conj Order Links))Before De Be)as(MsgE&Oe&St&Cr).
assert(He:Yo entry hp)by(unfold Yo;change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp));rewrite Ge;exact Ptr).
assert(Hz:Yo z hp)by(unfold Yo;rewrite Gz;exact He).
destruct(YTo entry z bs pl rows n bo arr tx log builder msg fence first
hp hp buf 64 Re He Hz(N.le_refl _) (or_introl(active_key_region _ _ _ _ _ _ _ _ _))Floor Dz Bz
ltac:(intros a _ Out;apply Around;lia))as(Cells&Transfer).
assert(Z:YgSB s z tx msg).
{ split;[unfold Yj;rewrite Around;[exact MsgE|right;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]|split].
- apply(YhD entry z tx Oe);intros spec Member;apply Cells.
cbn[tx_rows List.In]in Member;destruct Member as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
- split;[refine(Transfer _ _ St)|refine(Transfer _ _ Cr)];cbn[tx_rows List.In];auto 10. }
assert(Centry:YfO entry tx buf)by(exact(Yw8 en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(Ydbj entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaD(YdX 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(YQ _ _ _ _ Write Mu)as Mm;pose proof(YQ _ _ _ _ Run M)as Mt.
pose proof(Ydk _(YbQ 8)YId(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yy t=Yy mid)by(rewrite Final,Close;exact LastData).
assert(Cu:YfO u tx buf)by(exact(Yw8 z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
destruct Cu as(h&item&P&Slot&Row&Size&Older).
pose proof(YQ2 z u _ _ _ _ _ _ _ _ _ _ _ _ Ck eq_refl eq_refl eq_refl)as Ru.
pose proof Ru as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(Yk9 u mid 40 "k" tx _ buf(proj1 Mu)Ts Slot Key Write)as(e&f&v&T&K&V&E&Call&Fm).
assert(Me0:mapped e)by(unfold mapped;rewrite(f_equal code E:code e=code u),(f_equal memaddrs E:memaddrs e=memaddrs u);exact Mu).
pose proof(YQ2 u e _ _ _ _ _ _ _ _ _ _ _ _ Ru
(f_equal(@Yy F)E)(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E))as R0.
destruct(YgSC s z e tx msg Z(f_equal(@Yy F)E)(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E))as(M0&O0&L0).
assert(Slot0:YgS9 e bs tx(Yx item)).
{ right;right;unfold Yj;rewrite(f_equal memory E:memory e=memory u);exact(proj2 Slot). }
destruct(YgSA e f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R0 O0 L0 Slot0 Me0 T K V Call)as(W&_&Rest).
pose proof(YgSC s f mid tx msg(conj(eq_trans W M0)Rest)
(f_equal(@Yy F)Fm)(f_equal(@memaddrs 64 _)Fm)(f_equal(@be 64 _)Fm))as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
exact(YgSC s mid t tx msg Imid All D B).
Qed.
End QbXl.

Module QbXm.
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
Import Qeb QaA Qb8x Qb8m Qar QY QT QU QrX QZ QQ QnT Qgr Qac QaI QN Qaq QaQ Qad Qxe Qbj Qag QbXl QbXk Qtz Qbd Qno Qb8n Qb9 Qas Qbt QlF Qee QaW QeP Qcp.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




Section Effects.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qar.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>Yam x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation owns:=(YS bs pl rows n bo arr tx log builder fence first).


Definition YgSE(s t:state 64 F):Prop:=
RM t/\(YbY s tx ->Yga s tx ->YgSB s t tx msg).

Lemma paid_trans(s u t:state 64 F):YgSE s u ->YgSE u t ->YgSE s t.
Proof.
intros(_&A)(T&B);split;[exact T|intros O L].
destruct(A O L)as(W&Ou&Lu);destruct(B Ou Lu)as(V&Rest);exact(conj(eq_trans V W)Rest).
Qed.

Lemma paid_frame(s t:state 64 F):RM s ->Yl t=Yl s ->YgSE s t.
Proof.
intros R E;split;[exact(Ycl s t _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros O L;exact(YgSC s s t tx msg(conj eq_refl(conj O L))
(f_equal(@Yy F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)).
Qed.

Lemma YgSF(s t:state 64 F)hp:RM s ->RM t ->Yo s hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YgSE s t.
Proof.
intros R T H D B Keep;split;[exact T|intros Order(St&Cr)].
destruct R as(q&old&fresh&warm&P&_&_&A&C&E&G&J&_&_&_&Tx&_&Group&_).
pose proof(Yc0 s hp q H P)as Eq;subst q.
destruct T as(stop&os&fs&ws&Pt&_&_&_&_&_&_&_&_&_&_&Tt&_&Gt&_).
assert(Cells:forall off,off+8<=72 ->Yj t tx off=Yj s tx off).
{ intros off Fit;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia|].
assert(Fit:forall spec,List.In spec tx_rows ->record_offset spec+8<=72).
{ cbn[tx_rows List.In];intros spec[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate. }
split;[apply(YhD s t tx Order);intros spec I;exact(Cells _(Fit spec I))|].
assert(Transfer:forall spec,List.In spec tx_rows ->YfW s tx spec ->YfW t tx spec).
{ intros spec I(h&r&Ph&Slot&Tr).
pose proof(Yc0 s hp h H Ph)as Eq;subst h.
assert(SlotT:Yj t tx(record_offset spec)=Word(Yx r))by(now rewrite Cells by exact(Fit spec I)).
exists stop,r;split;[exact Pt|split;[exact SlotT|]].
assert(Mid:YaP t hp r).
{ apply(Yep s t hp r Tr D B).
destruct(Ybl s tx tx_rows fresh spec Tx I)as(pre&item&post&Eq& ((_&S0) &_)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(item=r)by(apply(Ya7 s hp hp item r(proj1(proj1 Group item In))(proj1 Tr));congruence).
subst item;intros b len a Seg Cell.
pose proof(Yf4N s bs pl rows n bo arr tx log builder fence first hp _ r b len Group In Seg)as Low.
destruct(proj1 Tr)as(Base&_&Str&Rep).
pose proof(YcA s hp _ _ _ _ Rep Base Str b len Seg)as(_&_&End).
unfold YB in Cell;apply Keep;lia. }
destruct(Ybl t tx tx_rows fs spec Tt I)as(pre&item&post&Eq& ((_&S0) &_)).
assert(In:List.In item((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(item=r)by(apply(Ya7 t stop hp item r(proj1(proj1 Gt item In))(proj1 Mid));congruence).
subst item;exact(conj(proj1(proj1 Gt r In))(proj2 Mid)). }
split;[refine(Transfer _ _ St)|refine(Transfer _ _ Cr)];cbn[tx_rows List.In];auto 10.
Qed.

Lemma YgSG(s t e f:state 64 F)tab key rv:
RM s ->RM t ->mapped s ->Yl e=Yl s ->Yl t=Yl f ->
YgS9 s bs tx tab ->Ya e(strlit "t")tab ->Ya e(strlit "key")key ->
Ya e(strlit "value")(n2w 1) ->evaluate(Yh guestFn_htab_set,e)=(Some(panSem.Return rv),f) ->
YgSE s t.
Proof.
intros R T M E Z Slot Tab K V Run;split;[exact T|intros O L].
destruct(paid_frame s e R E)as(Re&A);destruct(A O L)as(W&Oe&Le).
assert(Me:mapped e)by(change(mapped(Yl e));rewrite E;exact M).
assert(SlotE:YgS9 e bs tx tab)by(change(YgS9(Yl e)bs tx tab);rewrite E;exact Slot).
destruct(YgSA e f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Re Oe Le SlotE Me Tab K V Run)as(U&_&Rest).
exact(YgSC s f t tx msg(conj(eq_trans U W)Rest)
(f_equal(@Yy F)Z)(f_equal(@memaddrs 64 F)Z)(f_equal(@be 64 F)Z)).
Qed.
Lemma YgSH phase(s t:state 64 F)key:
RM s ->account_key_phase phase s tx key ->mapped s ->Ya s(strlit "addr")key ->
evaluate(YdX 8 "addr",s)=(None,t) ->
YgSE s t/\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Phase M A Run.
destruct(account_mark_step phase s t bs pl rows n bo arr tx log builder msg fence first key R Phase M A Run)as(T&K).
split;[|exact K].
pose proof R as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&_&TG&_&Tx&_).
destruct(Ybl s tx tx_rows fresh(Build_record_table 8 20 24 32)Tx(or_introl eq_refl))as(pre&item&post&Eq& (Slot&_)).
destruct(Yk9 s t 8 "addr" tx(Yx item)key(proj1 M)TG Slot A Run)
as(en&fin&ret&Tab&Key&V&Entry&Body&Exit).
exact(YgSG s t en fin _ _ _ R T M Entry Exit(or_intror(or_introl(proj2 Slot)))Tab Key V Body).
Qed.

Lemma YgSI(s t:state 64 F)ret:
RM s ->RM t ->mapped s ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
YgSE s t.
Proof.
intros R T M Run.
pose proof R as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&BG&_&Block&_).
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ old YaF Block Member)as(pre&item&post&Parts& (Slot&_)).
destruct(YoQ s t bs(Yx item)ret(proj1 M)BG Slot Run)
as(en&fin&rv&key&Entry&Exit&Input&Tab&K&V&Body).
exact(YgSG s t en fin _ _ _ R T M Entry Exit(or_introl(proj2 Slot))Tab K V Body).
Qed.
End Effects.
End QbXm.

Module QbXn.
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
Import Qeb QaB QbXm Qcw Qar QUm Qg6 QMe QiL Qac Qjl QbV4 QbXl Qtz Qee QT QU Qan QrP Qaj QaC QOd QQ QbT QsN QnT Q47 Qab Qai QJ Qaa Qbj QaI QMy QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qar.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>Yam x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Q:=(@YgSE F bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Move:=(@paid_frame F bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Join:=(@paid_trans F bs pl rows n bo arr tx log builder msg fence first).

Variables(root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->RM en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->Q en t.

Lemma YgSJ(s t:state 64 F)key ret:
reached root start block_lookup_tail s ->RM s ->YeS s bs key ->Ya s(strlit "addr")key ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(Yph _ _ s t key ret Visit(proj1 Ms)Addr Run)
as[Frame|(mark&marked&before&done_&value&AtMark&Entry&Key&Write&Next&_&AtWitness&Read&Exit)].
- exact(Move s t Tables Frame).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Ms).
pose proof(Move s mark Tables Entry)as Start.
pose proof(proj1 Start)as Tm.
assert(Tz:RM marked).
{ destruct(Yif s mark bs key Entry Phase)as[(Linked&Lo&Hi)|Heap].
- exact(proj1(Y7g mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write)).
- exact(YdcL mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write). }
pose proof(YgSI bs pl rows n bo arr tx log builder msg fence first mark marked value Tm Tz Mm Write)as W.
pose proof(Move marked before Tz Next)as B.
pose proof(Witness before done_ ret AtWitness(proj1 B)Read)as End.
exact(Join s mark t Start(Join mark marked t W(Join marked before t B(Join before done_ t End(Move done_ t(proj1 End)Exit))))).
Qed.

Lemma YgSK(s t:state 64 F)key ret:
reached root start(Yh guestFn_get_account_optional)s ->RM s ->
account_key_phase true s tx key ->YeS s bs key ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Block Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=YmO(Yh guestFn_get_account_optional)).
destruct(YaD(YdX 8 "addr")tail s t ret eq_refl Run)as(u&Mark&Tail).
destruct(YgSH bs pl rows n bo arr tx log builder msg fence first true s u key Tables Phase Ms Addr Mark)as(A&PhaseU).
apply(Join s u t A).
pose proof(proj1 A)as Ru.
pose proof(YZs s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YDr s u key Addr Mark)as Au.
destruct(Yx3 _ _ u t key ret AtTail(proj1 Mu)Au Tail)
as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(Move u t Ru Same).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Mu).
pose proof(Move u mark Ru Entry)as B.
pose proof(proj1 B)as Rm.
destruct(YgSH bs pl rows n bo arr tx log builder msg fence first false mark marked key
Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(C&_).
pose proof(YZs mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(Yif u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
pose proof(YgSJ marked last key value AtBlock(proj1 C)BlockZ
(YDr mark marked key AddrM MarkM)Read)as D.
exact(Join u mark t B(Join mark marked t C(Join marked last t D(Move last t(proj1 D)Exit)))).
Qed.
End Account.
Theorem YgSL input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YG<=w2n bs ->
forall key,account_key_phase true s tx key ->YeS s bs key ->Ya s(strlit "addr")key ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->
YgSE bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(YLL input ctxt initial k(Yh guestFn_get_account)s s t ret
(YgSE bs pl rows n bo arr tx log builder msg fence first s)
D Visit(reached_root _ _)(paid_frame bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl)_ _ _ _ Run).
- intros u v E A;exact(paid_trans bs pl rows n bo arr tx log builder msg fence first s u v A
(paid_frame bs pl rows n bo arr tx log builder msg fence first u v(proj1 A)E)).
- intros u((hp&_&_&_&H&Al&Hi&B&T&Fm&Mf&End&_) &_).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next A Fr.
pose proof(YH0 u v bs pl rows n bo arr tx log builder msg fence first hp next(proj1 A)Fr)as Rv.
destruct Fr as[H _ _ _ _ _ Dom Byte Keep].
refine(paid_trans bs pl rows n bo arr tx log builder msg fence first s u v A
(YgSF bs pl rows n bo arr tx log builder msg fence first u v hp(proj1 A)Rv H Dom Byte _)).
intros addr _;exact(Keep addr).
- intros en last v At Fr Ad A Opt.
refine(paid_trans bs pl rows n bo arr tx log builder msg fence first s en last A _).
refine(YgSK bs pl rows n bo arr tx log builder msg fence first(Yh guestFn_get_account)s Ms _
en last key v At(proj1 A) (account_key_phase_frame true s en tx key Fr Kp)
(Yif s en bs key Fr Kb)(Ad key Ka)Opt).
intros x y rv AtW Rm Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxd input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
exact(YgSF bs pl rows n bo arr tx log builder msg fence first x y hp Rm
(YU7 input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)H Dom Be Keep).
Qed.
End QbXn.

Module QbXo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qeo Qbg QbVy QCx QOu QMM QNC QSF QyK QT Qa3 Qon Qd3 QcA Qap QbU QgF Qbq QqH Qyx QQ QjE Qe8 QeF Qhz Qab Qao QJ Qbw Qag Qbz Qkw Qk5 QN QEo QkM Qam QY QpW Qd8 QbM Qav QhY QZ Qmw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.



Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ykx o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:Yex ev rec a)
(Hand:YeC ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Yo2 x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x/\P x).

Lemma YgSM stmt(e:state 64 F)site f args:
mapped e ->(f=strlit "charge_gas" \/f=strlit "stack_pop") ->YN site f args ->
YcE stmt e Q site f args.
Proof.
intros M Kind Here x p ls rt r z At((Reg&Cell) &Px)Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Cell)))as Ev.
assert(Check:YcH f=true)by(destruct Kind as[->| ->];reflexivity).
assert(Heap:Yle x z).
{ destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct Kind as[->| ->].
- split;[|exact(conj D(conj B(Ye2V x z(strlit "charge_gas")args p ls rt ev r eq_refl Mx Ev Fr Enter Run)))].
destruct Enter as(vs&_&Look&_);rewrite(proj1 Mx)in Look.
apply fmap_eq_flookup;intro k;exact(Ybx k 5(strlit "charge_gas")ltac:(vm_compute;reflexivity)
vs p ls rt Look(set_locals ls(dec_clock x))z r(proj1 Mx)Run).
- destruct(Y1q x ev(strlit "stack_pop")args 1 p ls rt r z eq_refl Mx Fr Ev Enter Run Flow)as(G&W).
refine(conj G(conj D(conj B _)));intros q Low;apply W;split.
+apply Yp5;[exact Fr|lia|lia].
+pose proof(proj1 Fr)as L;change(scratchStart<=w2n ev)in L;lia. }
assert(Plain:Yo2 x z ev).
{ split;[exact Heap|split].
2:{ destruct Kind as[->| ->].
- exact(YdFC x z(strlit "charge_gas")args p ls rt ev r eq_refl Mx Ev Enter Run).
- destruct Enter as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
exact(YdFD(set_locals ls(dec_clock x))z ev r Mx Ev Fr Run Flow). }
intros i I.
pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
assert(Off:forall j,j<280 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Cls:YlN ev rec(ev+n2w i)%w).
{ split;[right;rewrite Off by lia;lia|].
intros j J Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Off in Eq by(cbn in J;intuition lia);cbn in J;intuition lia. }
assert(Ba:YtZ x ev(ev+n2w i)%w).
{ pose proof(proj1(proj1 Cell))as(_&_&_&b&sp&cap&fp&top&B&_&C&_&_&_&Fit&_).
intros base c Hb Hc;rewrite B in Hb;rewrite C in Hc;injection Hb as<-;injection Hc as<-;right;rewrite Off by lia;lia. }
exact(proj2(proj2(YB6 stmt e ev rec(ev+n2w i)%w(Yj x ev i)M Fr Gap Cls site f args Check Here x p ls rt r z At(conj(proj1 Cell)(conj Ba eq_refl))Enter Run Flow))). }
exact(conj(conj(YUZ o x z _ _ _ _ _ Heap Reg)
(YB6 stmt e ev rec a _ M Fr Gap(proj1 Clear)site f args Check Here x p ls rt r z At Cell Enter Run Flow))
(Move x z Plain Px)).
Qed.

Local Abbreviation Live:=(fun x=>Q x/\Yad x ev/\Y8 x).
Theorem YgSN(e y:state 64 F)stmt bnd extra special r:
Yj3 special(effect_function bnd 5)stmt=true ->
(forall f,bnd f=true ->Ywq f=true \/arithmetic_reader 5 f=true \/extra f=true) ->
mapped e ->
(forall site f args,(Ydr YhW f=true \/extra f=true) ->YN site f args ->
YcE stmt e Live site f args) ->
(forall q,special q=true ->Ypt q=false ->
(forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z) ->
YdW stmt e Live q) ->
Live e ->evaluate(stmt,e)=(r,y) ->YaW r ->Live y.
Proof.
intros Check Class M Writers Special Ie Run Flow.
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z).
{ intros x z E D B(((Reg&Cell) &Px) &Bf&Ga).
assert(H:Yle x z)by(refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory z=memory x)).
split;[|exact(proj2(rjbL_data x x z ev rec E(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))))].
refine(conj(conj(YUZ o x z _ _ _ _ _ H Reg)(cellP_data x z ev rec a _ E Cell))(Move x z(conj H _)Px));split;try unfold Ypg;intros;unfold Yj;now rewrite(f_equal fst E:memory z=memory x). }
refine(YAa _ e Live T _(YoW _ _ Live T bnd _ M 5)M special _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(((_&Sx&_) &Px) &Bf&Ga).
pose proof(proj1(proj1 Sx))as Ev.
destruct(Class f B)as[Base|[Rd|Ext]].
2:{ exact(reader_invocation _ e Live f Rd T M site args Here x p ls rt r0 z At Ix Enter Body Fl). }
2:{ exact(Writers site f args(or_intror Ext)Here x p ls rt r0 z At Ix Enter Body Fl). }
clear B;rename Base into B.
unfold Ywq in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YHp in Rd;apply Ymc in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Live f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;split.
*exact(YgSM _ e site f args M(or_introl Chg)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(Yvs _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YUm(set_locals ls(dec_clock x))z ev(Yaa(memory x)ev 32)rv(proj1 Mx)Ev(Ybp _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yy;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjw(p,set_locals ls(dec_clock x))(proj1 Mx)(YrU x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;split.
*exact(YgSM _ e site f args M(or_intror Pop)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(Yvs _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Ym7 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
split.
2:{ pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YwW(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
refine(proj2(rjbL_write x z x ev rec Fr Gap Gl _(conj(conj Sx(fun _ _=>eq_refl))(conj Bf Ga)))).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros q[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]. }
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgNl o bs tx msg fence first ev rec a Fr Gap Clear en z v Mx
(watch_frame o x en _ _ _ _ _ _ _ _ eq_refl(proj1(proj1 Ix)))Body)as(W&Step).
exact(conj W(Move x z Step Px)).
+exact(Writers site f args(or_introl Wr)Here x p ls rt r0 z At Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct(Ypt q)eqn:Store.
2:{ exact(Special q Sp Store T x r0 z At Ix Body Fl). }
clear Sp;rename Store into Sp;destruct q;try discriminate Sp.
destruct(setup_store o bs tx msg fence first ev rec a Fr Gap Hand x z _ _ r0 Sp(proj1(proj1 Ix))Body Fl)as(W&Step).
split;[exact(conj W(Move x z Step(proj2(proj1 Ix))))|].
exact(proj2(Yfys x z x ev rec _ _ r0 Sp Fr Gap
(conj(conj(proj1(proj2(proj1(proj1 Ix))))(fun _ _=>eq_refl))(proj2 Ix))Body Fl)).
Qed.

Theorem YgSO(e y:state 64 F)stmt bnd extra r:
Yj3 Ypt(effect_function bnd 5)stmt=true ->
(forall f,bnd f=true ->Ywq f=true \/arithmetic_reader 5 f=true \/extra f=true) ->
mapped e ->
(forall site f args,(Ydr YhW f=true \/extra f=true) ->YN site f args ->
YcE stmt e Live site f args) ->
Live e ->evaluate(stmt,e)=(r,y) ->YaW r ->Live y.
Proof.
intros Check Class M Writers.
refine(YgSN e y stmt bnd extra Ypt r Check Class M Writers _).
intros q Yes No;congruence.
Qed.

Theorem YgSP(e y:state 64 F)f0 r:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped e ->
(forall site f args,Ydr YhW f=true ->YN site f args ->
YcE(YdK(Yh f0))e Live site f args) ->
Live e ->evaluate(YdK(Yh f0),e)=(r,y) ->YaW r ->Live y.
Proof.
intros Kind M Writers.
refine(YgSO e y _ Ywq(fun _=>false)r _(fun f B=>or_introl B)M _).
- destruct Kind as[->| ->];[exact(proj1 launch_prefix_checked)|exact(proj2 launch_prefix_checked)].
- intros site f args[W|Bad]Here;[exact(Writers site f args W Here)|discriminate].
Qed.
End Prefix.
End QbXo.

Module QbXp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCx QSF QbXo QxQ QyK QT Qd3 QZ Qap QbU Qbr QbM QT3 QD5 Qbq QqH QbNF QQ QjE QeF Qab Q3O Qao Qbw QN Qam Qav.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.



Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ykx o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:Yex ev rec a)
(Hand:YeC ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Yo2 x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x/\P x).


Local Abbreviation Live:=(fun x=>Q x/\Yad x ev/\Y8 x).

Lemma setup_state_charge stmt(e:state 64 F)site args:
mapped e ->YN site(strlit "charge_state_gas")args ->
YcE stmt e Live site(strlit "charge_state_gas")args.
Proof.
intros M Here x p ls rt r z At Ix En Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(((Reg&Cell) &Px) &Bf&Ga).
pose proof(proj1(proj1(proj1 Cell)))as Ev.
pose proof(Yfz7 stmt e x ev rec site args M Fr Gap Here x p ls rt r z At
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))En Run Flow)as(_&Buf).
split;[|exact Buf].
pose proof En as(vs&_&Look&_).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)QT3.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A&K&W).
pose proof(YGl(set_locals ls(dec_clock x))z ev _ _ r(proj1 Mx)Ev A K W charge_cw Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
enough(Watch z/\Yo2 x z ev)as(Wz&Step)by exact(conj Wz(Move x z Step Px)).
refine(YgNk o bs tx msg fence first ev rec a Fr Gap x z
(YfZU(set_locals ls(dec_clock x))z r(proj1 Mx)Run)D B _ _(conj Reg Cell)).
- pose proof Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros q H;apply Keep;intros i I E;subst q.
destruct H as[L|[L|(j&J&Eq)]].
+rewrite Off in L by(cbn in I;intuition lia);lia.
+rewrite Off in L by(cbn in I;intuition lia);cbn in I;intuition lia.
+apply(f_equal(@w2n 64))in Eq;rewrite !Off in Eq by(cbn in I,J;intuition lia);cbn in I,J;intuition lia.
- apply Keep;intros i I;apply(proj1 Hand);cbn in I|-*;tauto.
Qed.

Definition funds_extra(f:mlstring):=bool_decide(f=strlit "get_account")||bool_decide(f=strlit "is_account_alive")||bool_decide(f=strlit "charge_state_gas").
Theorem YgSQ(e y:state 64 F)f0 r:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped e ->
(forall site f args,(Ydr YhW f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args ->
YcE(before_mark YbX(Yh f0))e Live site f args) ->
Live e ->evaluate(before_mark YbX(Yh f0),e)=(r,y) ->YaW r ->Live y.
Proof.
intros Kind M Writers.
assert(Check:exists bnd,Yj3 Ypt(effect_function bnd 5)(before_mark YbX(Yh f0))=true/\
forall f,bnd f=true ->YNc f=true).
{ destruct Kind as[->| ->].
- exists YNc;split;[exact call_prefix_checked|auto].
- exists cc_bnd;split;[exact cc_prefix_checked|intros f B;unfold YNc;rewrite B;reflexivity]. }
destruct Check as(bnd&Check&Inc).
refine(YgSO o bs tx msg fence first ev rec a Fr Gap Clear Hand P Move e y _ bnd funds_extra r Check _ M _).
- intros f B;apply Inc in B;unfold YNc,cc_bnd in B;unfold funds_extra;rewrite !orb_true_iff in*.
destruct B as[[[[[H|H]|H]|H]|H]|H];try tauto;
apply bool_decide_spec in H;subst f;right;left;vm_compute;reflexivity.
- intros site f args[Wr|Ext]Here;[exact(Writers site f args(or_introl Wr)Here)|].
unfold funds_extra in Ext;rewrite !orb_true_iff in Ext.
destruct Ext as[[G|A]|C].
+exact(Writers site f args(or_intror(or_introl(proj1(bool_decide_spec _)G)))Here).
+exact(Writers site f args(or_intror(or_intror(proj1(bool_decide_spec _)A)))Here).
+apply bool_decide_spec in C;subst f;exact(setup_state_charge _ e site args M Here).
Qed.
End Prefix.
End QbXp.

Module QbXq.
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
Import QMM Q5m QPb Qd3 Qfb Qet QZ QfN QgF QbP Qbm QsJ QwG QN QkM Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.


Import ListNotations.


Lemma YEg {F}(a:state 64 F)root stack ev rec tail l hp:
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Yo a hp ->w2n hp<=scratchStart ->
forall x,Yec a ev x ->scratchStart<=w2n x ->
YlN ev rec x/\YeC ev rec x/\YLE ev x/\
w2n rec<=w2n x/\cellP a ev rec x(memory a x).
Proof.
intros N Live Hp LimitHp.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcD a ev rec Sx)as Low.
pose proof Ps as(Act&Tl&_).
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->YtZ a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;rewrite C0 in Cc;injection Cc as<-;exact X. }
intros x A High.
destruct(YyB a ev rec hp x(YeK a ev rec Act)Fe Hp A)as[X|X];[lia|].
pose proof(YRj a ev rec base(w2n cap)hp(YeK a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
destruct(YfNZ ev rec x Fe Low Gap X)as(Cls&Hd&Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
refine(conj Cls(conj Hd(conj _(conj _(conj Sx(conj(Ba x Bm)eq_refl)))))).
- split.
+exact(proj2 Cls 16 ltac:(cbn;tauto)).
+destruct X as[X|[->| ->]];rewrite ?Off by lia;lia.
- destruct X as[X|[->| ->]];rewrite ?Off by lia;lia.
Qed.
End QbXq.

Module QbXr.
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
Import QkY QY Qog QU QqM Qx7 QZ Qap Qak Qt9 QiG QJ Qac QN QaZ Qkl Ql5 Qay.
Open Scope N_scope.
Import extra.
Import panLang.
Local Opaque evaluate Yi.
Lemma YgSR {F}(s:state 64 F)msg w:
Ya s(strlit "msg")msg ->eval s(fst(fst YxF))=Some(ValWord w) ->
negb(bool_decide(w=n2w 0))=true ->
exists d,Yj s msg 128=panSem.Word d/\1024<=w2n d.
Proof.
intros M E N0.
assert(Nz:w<>n2w 0)by(intros ->;discriminate N0).
change(eval s(Cmp Lower(Const(n2w 1024))(Op Add[Yadd(strlit "msg");Const(n2w 1)]))=Some(ValWord w))in E.
destruct(Qt9.lower_true _ _ _ _ E Nz)as(a&b& [= <-] &R&Lt).
change(1024<w2n b)in Lt.
cbn[eval OPT_MMAP]in R.
destruct(eval s(Yadd(strlit "msg")))as[[[d]| |]|]eqn:Read;try discriminate R.
exists d;split;[exact(Ymk _ _ _ _(QU.Ybd s _ _ _ M)Read)|].
change(Some(ValWord(d+(n2w 1+n2w 0))%w)=Some(ValWord b))in R.
injection R as<-;rewrite(proj1 WORD_ADD_0)in Lt.
destruct(N.lt_ge_cases(w2n d)1024)as[Small|Big];[|lia].
rewrite Yq in Lt by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Definition YgSS {F}(s t:state 64 F)ev flag:=
flag=ValWord(n2w 0) /\exists u last msg d,reached Ybn s YPE u/\
evaluate(YPE,u)=(Some(panSem.Return flag),last) /\Yl t=Yl last/\globals u=globals s/\
(forall a,(forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w) ->memory u a=memory s a) /\
Yj u ev 112=panSem.Word msg/\Yj u msg 128=panSem.Word d/\1024<=w2n d.

Theorem YgST {F}(s t:state 64 F)ev empty flag:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(Ybn,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->
YgSS s t ev flag.
Proof.
intros Code Ev Empty Run Nonone.
pose proof(reached_root Ybn s)as Root;rewrite begin_generic_shape in Run;change(reached Ybn s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YEG(Dec(strlit "msg")One(Yba(strlit "ev")112)YaoX)))s)in Root.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(e&z&Read&Next&End).
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as<-.
set(x:=set_var(strlit "empty")(ValWord empty)s)in*.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(Ydq _ _ _ _ _(Ymh YEG eq_refl)Next)as(y&Clear&Body).
assert(Local:Ya x(strlit "empty")empty)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcMp x y ev empty Code Local Ev Empty Clear)as(G&Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&last&V&Tail&End2).
destruct(QiG.YQU _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in*.
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Yba(strlit "ev")112)_ y(ValWord msg)V eq_refl))as D.
change(evaluate(Seq YUt(snd YxF),u)=(Some(panSem.Return flag),last))in Tail.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(YUt,u))as[[r|]mid]eqn:Guard.
2:{ exfalso;exact(Nonone(Yaoa _ _ _ Tail)). }
injection Tail as -> ->;split;[exact(Yap0 _ _ _ Guard)|].
unfold YUt in Guard;rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval u(fst(fst YxF)))as[[[w]| |]|]eqn:Test;try discriminate Guard.
destruct(negb(bool_decide(w=n2w 0)))eqn:On;[|rewrite evaluate_eqn in Guard;discriminate].
assert(Key:Ya u(strlit "msg")msg)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YgSR u msg w Key Test On)as(d&ReadD&Limit).
assert(Ey:FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
pose proof(Ymk _ _ _ _(Ydx y _ _ 112 Ey)V)as M.
exists u,last,msg,d;split.
- eapply reached_child;[eapply reached_child;[exact D|apply seq_left_run]|pose proof(branch_run(fst(fst YxF))YPE panLang.Skip u w Test)as Br;now rewrite On in Br].
- split;[exact Guard|split;[rewrite End,End2;reflexivity|exact(conj G(conj Foot(conj M(conj ReadD Limit))))]].
Qed.
End QbXr.

Module QbXs.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QOu QNC QaB QbVy QCx QbXq QbXr QPb QFZ QY QT Qa3 QqM Qet QcA QZ Qap QaK QaG QbU QfN Qak Qbh QDW Q0y QbDI QgF QpW QQ QbP Qhz Qrj QsJ Qab Qbn QJ Qac Qag Qa62 Qk5 QN Qkl Qad Qa6.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.

Section Rejection.
Context {F:Type}(h initial:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation W:=(fun x=>Ykx h x bs tx msg fence first ev rec a/\refund_path initial x).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:Yex ev rec a)
(Away:forall i,List.In i Yjv ->a<>(ev+n2w i)%w).

Lemma YgSU(s t:state 64 F):
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall x,(forall i,List.In i Yjv ->x<>(ev+n2w i)%w) ->memory t x=memory s x) ->
W s ->W t.
Proof.
intros G D B Keep((R&X&Apart&Old) &Path).
split.
2:{ refine(refund_trans initial s t Path(refund_memory s t(conj G(conj D(conj B _))))).
intros x Low;apply Keep;intros i I;apply Yp5;[exact Fr|cbn[Yjv List.In]in I;intuition lia|lia]. }
split.
- refine(YUZ h s t _ _ _ _ _(conj G(conj D(conj B _)))R).
intros x Low;apply Keep;intros i I;apply Yp5;[exact Fr|cbn[Yjv List.In]in I;intuition lia|lia].
- split;[exact(proj1(Yfyl s t s ev rec Fr Gap G Keep(conj X(fun _ _=>eq_refl))))|split].
+assert(K:forall j,List.In j[8;232] ->Yj t ev j=Yj s ev j).
{ intros j J;unfold Yj;apply Keep;intros i I Eq;apply Ydn in Eq;cbn[Yjv List.In]in*;change(dimword 64)with 18446744073709551616 in*;intuition lia. }
intros b c L8 L232;rewrite K in L8,L232 by(cbn;auto);exact(Apart b c L8 L232).
+rewrite(Keep a Away);exact Old.
Qed.

Lemma YgSV(s t:state 64 F)dst val:
Yvn Yjv dst val=true ->W s ->evaluate(panLang.Store dst val,s)=(None,t) ->W t.
Proof.
intros Safe Q Run;pose proof(proj1(proj1(proj1(proj2(proj1 Q)))))as Ev.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s dst)as[[[ptr]| |]|]eqn:A,(eval s val)as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(YAb _ _ _ s ev ptr v Safe Ev A V)as(i&scalar&In& -> & ->).
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(YgSU s t(proj2(Ybj _ _ _ _ Run))D B
(fun addr NotWritten=>proj2(proj2(YbH _ _ _ _ _ _ A V Run))addr(NotWritten i In))Q).
Qed.

Lemma YgSW(s t:state 64 F):
mapped s ->W s ->evaluate(Ypu,s)=(None,t) ->W t.
Proof.
intros M Q Run;pose proof(proj1(proj1(proj1(proj2(proj1 Q)))))as Ev.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Gl:globals t=globals s).
{ apply fmap_eq_flookup;intro k;exact(YbG k _(Ybx k 3)(Ypu)ltac:(vm_compute;reflexivity)s t None(proj1 M)Run). }
apply(YgSU s t Gl D B);[|exact Q].
rewrite evaluate_eqn in Run;cbn[Ypu evaluate_body]in Run;destruct(eval s _)as[[[w]| |]|]eqn:Test;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;injection Run as<-;reflexivity].
assert(Fn:FLOOKUP(panSem.code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(Yh guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YVp s t _ _(panLang.Const(n2w 183600))(n2w 183600)_ Fn eq_refl Run)as(out&z&Call& ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Dom:forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(Ycf s ev i M Fr);destruct I as[<-|[<-|[<-|[]]]];lia||reflexivity. }
pose proof(Yay5 entry z ev _ _ _(n2w 183600)out(proj1 M)Ev eq_refl Dom(Ybp entry ev 64)(Ybp entry ev 72)(Ybp entry ev 192)Call)as(_&_&_&Other).
intros addr Free;apply Other;apply Free;cbn[Yjv List.In];auto 8.
Qed.

Lemma watch_move(s t:state 64 F):Yl t=Yl s ->W s ->W t.
Proof.
intros E(C&Path);exact(conj(watch_frame h s t _ _ _ _ _ _ _ _ E C)(refund_trans _ _ _ Path(YBI _ _ E))).
Qed.

Theorem YgSX(s t:state 64 F)flag:
mapped s ->W s ->YgSS s t ev flag ->W t.
Proof.
intros M W0(_&x&last&cm&depth&Site&Run&End&G&K&_).
pose proof(path_mapped _ _ _ _ M Site)as Mx.
assert(Wx:W x).
{ apply(YgSU s x G);[now rewrite(proj2 Mx),(proj2 M)|exact(Qbh.reached_byte_order _ _ _ _ Site)| |exact W0].
intros addr Safe;apply K;intros i I;apply Safe;cbn[Yjv List.In]in*;tauto. }
refine(watch_move last t End _).
rewrite reject_refund_shape in Run.
destruct(YaD(Yux 64 "gas")_ _ _ _ eq_refl Run)as(u&A&Rest).
destruct(YaD(Yux 72 "reservoir")_ _ _ _ eq_refl Rest)as(v&B&Final).
destruct(YaD Ypu _ _ _ _ eq_refl Final)as(w&Cond&Push).
pose proof(YgSV x u(Yfn(strlit "ev")64)(Op asm.Add[Yba(strlit "ev")64;Var Local(strlit "gas")])eq_refl Wx A)as Wu.
pose proof(YgSV u v(Yfn(strlit "ev")72)(Op asm.Add[Yba(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Wu B)as Wv.
pose proof(YQ _ _ _ _ B(YQ _ _ _ _ A Mx))as Mv.
destruct(YgSW v w Mv Wv Cond)as(Qw&Path).
split.
2:{ refine(refund_trans initial w last Path _).
exact(refund_stack _ w last ev rec 2 _ reject_push_effect(YQ _ _ _ _ Cond Mv)Fr
(proj1(proj1(proj2 Qw)))Push Logic.I). }
exact(watch_stack YIG h w last ev rec 2 _ bs tx msg fence first a reject_push_effect
(YQ _ _ _ _ Cond Mv)Fr Gap Clear Push Logic.I Qw).
Qed.
Lemma YgSY(en mid post fin y:state 64 F)flag value:
mapped en ->W en ->YgSS en mid ev flag ->
Yl post=Yl mid ->mapped post ->
evaluate(QDW.after_started,post)=(Some(panSem.Return value),fin) ->
Yl y=Yl fin ->W y.
Proof.
intros M Q Depth Fp Mp Tail Fy.
refine(watch_move fin y Fy _).
destruct(watch_move mid post Fp(YgSX en mid flag M Q Depth))as(Qp&Path).
split.
2:{ refine(refund_trans initial post fin Path _).
exact(refund_stack _ post fin ev rec 1 _ started_tail_checked Mp Fr(proj1(proj1(proj2 Qp)))Tail Logic.I). }
exact(watch_stack _ h post fin ev rec 1 _ bs tx msg fence first a started_tail_checked Mp Fr Gap Clear Tail Logic.I
Qp).
Qed.
End Rejection.

Lemma Y5X {F}(s:state 64 F)root stack ev rec tail l hp a:
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Yo s hp ->w2n hp<=scratchStart ->
Yec s ev a ->scratchStart<=w2n a ->
Yex ev rec a/\(forall i,List.In i Yjv ->a<>(ev+n2w i)%w) /\
cellP s ev rec a(memory s a).
Proof.
intros N Live Hp Limit Own High.
destruct(YEg s root stack ev rec tail l hp N Live Hp Limit a Own High)as(C&_&O&R&P).
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
destruct(YyB s ev rec hp a(YeK s ev rec(proj1(proj1(proj2 Live))))Fe Hp Own)as[X|X];[lia|].
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Apart:forall i,i<=232 ->i<>88 ->i<>136 ->a<>(ev+n2w i)%w).
{ intros i I D E Eq;apply(f_equal(@w2n 64))in Eq;destruct X as[X|[->| ->]];rewrite !Off in Eq by lia;lia. }
split;[exact(conj C(conj O(conj R(conj(Apart 32 ltac:(lia)ltac:(lia)ltac:(lia))(Apart 40 ltac:(lia)ltac:(lia)ltac:(lia))))))|].
split;[|exact P];intros i I;apply Apart;cbn[Yjv List.In]in I;intuition lia.
Qed.

Definition YrI {F}(pre y:state 64 F)ev:Prop:=
forall origin bs tx msg fence first rec a,YH ev ->w2n rec+104<=w2n ev ->
Yex ev rec a ->(forall i,List.In i Yjv ->a<>(ev+n2w i)%w) ->
Ykx origin pre bs tx msg fence first ev rec a ->Ykx origin y bs tx msg fence first ev rec a/\refund_path pre y.

Lemma YgSZ {F}(h pre en mid post fin y:state 64 F)f ev flag value:
mapped h ->evaluate(YdK(Yh f),h)=(None,pre) ->
Yy pre=Yy en ->reached(Yh f)h Ybn en ->
YgSS en mid ev flag ->Yl post=Yl mid ->mapped post ->
evaluate(QDW.after_started,post)=(Some(panSem.Return value),fin) ->
Yl y=Yl fin ->YrI pre y ev.
Proof.
intros M Run Eq R Depth Fp Mp Tail Fy o bs tx msg fence first rec a Fr Gap Clear Away(Regions&Cell).
pose proof(path_mapped _ _ _ _ M R)as Me.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YgSY o pre bs tx msg fence first ev rec a Fr Gap Clear Away en mid post fin y flag value Me _ Depth Fp Mp Tail Fy).
assert(Heap:Yle pre en).
2:{ exact(conj(conj(YUZ o pre en _ _ _ _ _ Heap Regions)
(cellP_data pre en ev rec a _(eq_sym Eq)Cell))(refund_memory pre en Heap)). }
split;[exact(f_equal snd(eq_sym Eq))|split;[rewrite D,(proj2 M),(proj2 Me);reflexivity|split]].
- rewrite B;exact(reached_byte_order _ _ _ _ R).
- intros b _;rewrite(f_equal fst Eq:memory pre=memory en);reflexivity.
Qed.
End QbXs.

Module QbXt.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjg QCx Qar QrP QN.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Definition setup_data(x:S):Prop:=
(forall L,Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->
Ybw x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L) /\
(forall ws item kb,YbF s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
YbF x ws item kb bs pl rows n bo arr tx log builder msg fence first).

Definition Ywe ev rec a(x:S):=
Ykx s x bs tx msg fence first ev rec a/\setup_data x.
End Loss.
End QbXt.

Module QbXu.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qk3 QdH QkP Qir QZ6 QbVd QCx QbXt QDI Qo2 Qar QY Qah Qh2 QZ Qap QbM Qx6 QaC QaU QQ Qi7 QwZ Qao QJ QN QdB QG Qad Qam Qav Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.




Lemma YWF(start x t o:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf address msg fence first lo addr site args p ls rt r:
panSem.code start=Yi ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->
YH ev ->w2n rec+104<=w2n ev ->Yex ev rec addr ->
Yad x ev ->Y8 x ->
QJ.entry_call x(strlit "extend_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yaf r ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YjM x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev ->
Ywe o bs pl rows n bo arr tx log buf address msg fence first lo ev rec addr x ->
YjM t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev/\
Ywe o bs pl rows n bo arr tx log buf address msg fence first lo ev rec addr t.
Proof.
intros Cs Root Here M Fe Gap Clear Bf Ba Enter Body Fl Before After(aa&ak&Linked) ((R&Sx&Bank&Cell) &Rows0&Cache).
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yc9 u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yke _(YjP 4)Yc9 ltac:(vm_compute;reflexivity)u t _(proj1 M)Body). }
destruct(YrP start u Cs Hit)as(amount&Arg&Small).
destruct(Ypm u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(K:forall k,List.In k YlS ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros k I;apply Keys;cbn in I|-*;tauto).
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(B:forall i,i=8 \/i=232 \/i=168 \/i=176 ->Yj t ev i=Yj x ev i).
{ intros i I;apply Hz;[rewrite Off by lia;lia| |];intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia. }
split.
{ exists aa,ak;refine(YyL x t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked K Dom Be _ _).
- intros loc Bound;apply Low;change(w2n Yz)with scratchStart;lia.
- intros;apply B;tauto. }
destruct Clear as(_&_&Rx&N32&N40).
split.
2:{ split.
- intros items Input;pose proof(Rows0 items Input)as Rows.
pose proof Rows as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
refine(Yww x t hp hp bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items Rows _ _ Before After).
+constructor;[exact H| |exact A|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Be|].
*unfold Yo;rewrite(K(strlit "heap_ptr")ltac:(cbn;tauto));exact H.
*intros loc End;apply Low;exact(N.le_trans _ _ _ End Max).
+intros key I;destruct(proj1(Forall_forall _ _)expand_counter_frame key I)as(Closed&Ok).
exact(Yap key YdGs Closed(Yc9,u) (proj1 M)Ok _ t Body).
- intros ws item kb Input.
refine(YxQ ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x t K _ Dom Be _(Cache ws item kb Input)).
+exact(Yap _ _(proj1 ws_pointer_after_init) (Yc9,u) (proj1 M)eq_refl _ _ Body).
+intros loc Bound;apply Low;change(w2n Yz)with scratchStart;lia. }
split.
- refine(Yp1 o x t _ _ _ _ _ R _).
intros owns G;exists owns;split;[|auto].
pose proof G as(hp&_&_&_&H&A&Max&_).
refine(Yti x t bs tx msg fence first owns hp hp G _).
constructor;[exact H| |exact A|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Be|].
+unfold Yo;rewrite(K(strlit "heap_ptr")ltac:(cbn;tauto));exact H.
+intros q End;apply Low;exact(N.le_trans _ _ _ End Max).
- split;[exact Sz|split;[|exact(eq_trans(Hz addr Rx N32 N40)Cell)]].
intros p c P C;rewrite B in P,C by tauto;exact(Bank p c P C).
Qed.
End QbXu.

Module QbXv.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbRK QT Qpa QU Qap QQ QjE QXn QFc QbRJ Qab ReachKey Qao QJ Qk5 QN QAh QEw QbRI.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

 
Lemma YgSa {F} op(e:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=244 \/op=250) ->mapped e ->YH ev ->
YfR e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
forall site x args p ls rt,reached(YdK(Yh(Yh5 op)))e site x ->YN site(strlit "warm_address")args ->
wmark(YgJ op)site=true ->QJ.entry_call x(strlit "warm_address")args p ls rt ->
Ya(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w.
Proof.
intros Op M Fr Pe site x args p ls rt At Here Mk Enter.
destruct(YgBd wcall wcx(YgJ op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 7 Fr Fr(or_introl eq_refl)
_ _ e x site false(cut_setup op Op)(cut_donly op Op)M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(Y8G site _ args Here eq_refl))
as(z&Rz&Rs&Mz&Pz&Kz).
pose proof(proj2(YgBV(wmark(YgJ op))(wax op)(wlf op)wal(YgJ op)(Yob op)z
(fun _=>True)(ev+n2w 240)%w(fun _ _ _ _=>I)(fun _ _ _ _ _ _ _ _=>I)
ltac:(unfold YdGN;intros;exact I)(warm_closed op Op)(Yob op)(warm_check op Op)
z site x(proj1 Mz)(reached_root _ _)I(Kz(cut_scanned op Op))Rs Mk))as Key.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply YgBY in Mk;subst site;destruct Here as(_& <-).
exact(Y6u x _ _ _ _ _ Mx Key Enter).
Qed.
End QbXv.

Module QbXw.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qch QjP QkQ Qqa QT Qk4 QU QqM QCg Qs3 QQ Qwe Qe8 Qaw Qq7 QbDO Qab Qjs QJ Qag Qa7 QN Qkl QRT QnE Qav.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import ListNotations.

Lemma YgSb {F}(s t:state 64 F) (rec:word 64)err:
mapped s ->Y8 s ->child_arena s rec ->
evaluate(snd YxF,s)=(Some(Exception evm_tag err),t) ->
(forall k,k<>strlit "scratch_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
(forall a,w2n a<scratchStart \/w2n rec<=w2n a ->memory t a=memory s a).
Proof.
intros M Ga Ar Run.
destruct(YDo _ _ _ QCg.child_binding_cut _ _ _ _ _ _(reached_root _ s)Run)
as[Early|(v&last&Path&Here&Bind)].
{ pose proof(Yf5 _(@Yd53 F)_ child_prefix_is_read_only s t _(proj1 M)Early)as Same.
split;intros;[now rewrite(f_equal snd Same:globals t=globals s)|now rewrite(f_equal fst Same:memory t=memory s)]. }
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfH _ _ _ _ _ Path)as(w&Prefix&Data).
pose proof(Yf5 _(@Yd53 F)_ child_prefix_is_read_only s w None(proj1 M)Prefix)as Keep0.
pose proof(path_mapped _ _ _ _ M Here)as Mv.
assert(MGv:Yy v=Yy s)by exact(eq_trans(eq_sym Data)Keep0).

assert(Cv:code v=Yi)by(rewrite(Yll _ _ _ _ Here);exact(proj1 M)).
unfold QCg.child_msg_site,Ybn in Bind,Here;rewrite Yaox in Bind,Here.
assert(Avoid:@Y83 F(strlit "child_message")).
{ intros vs p ls rt Look x y ex Code Bad;destruct(YJa x vs p ls rt Look)as(-> &_).
exact(Yjw(Yh guestFn_child_message,x)Code ltac:(vm_compute;reflexivity)_ _ Bad ex eq_refl). }
destruct(Yd7w true _ _ _ _(strlit "cm")One(strlit "child_message")Yaow launch_tail err Cv Avoid Here Bind)
as(vs&b&ls&rt&val&mid&fin&Args&Look&R&Body&Launch&Tail&End).
rewrite Cv in Look;destruct(YJa(dec_clock v)vs b ls rt Look)as(-> &gas&bank&Typed).
destruct Ar as(fp&sp&Fp&Sp&Ofs).
assert(Gv:globals v=globals s)by exact(f_equal snd MGv).
assert(Fpv:FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Gv;exact Fp).
assert(Spv:FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Gv;exact Sp).
destruct(YP7(set_locals ls(dec_clock v))mid fp sp val Cv Spv Fpv ltac:(lia)Body)as(m& -> &Lo&Hi&Gm).
destruct(YVK(set_locals ls(dec_clock v))mid fp sp gas bank(ValWord m)Cv Spv Fpv ltac:(lia)Typed Body)as(region&Rlo&Rhi&Outside).
lazymatch type of Tail with evaluate(_,?u)=_=>set(site:=u)in*end.
assert(Cm:Ya site(strlit "cm")m)by(unfold site,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Cs:code site=Yi)by(rewrite(Yll _ _ _ _ Launch);exact(proj1 M)).
pose proof(YfSr site fin m err Cs Cm Tail)as Same.
pose proof(eq_trans Exit End)as SF.
assert(Final:Yy t=Yy mid)by(exact(eq_trans(f_equal(@Yy F)SF)Same)).
split.
- intros k Ne;cbn[set_locals dec_clock set_clock globals]in Gm;rewrite(f_equal snd Final:globals t=globals mid),Gm,Gv,FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[contradiction Ne;exact(eq_sym E)|reflexivity].
- destruct Ga as(hp&f&p& (_&Fp0&_) & (_&_&Low&_)).
rewrite Fp in Fp0;injection Fp0 as<-.
intros a A;rewrite(f_equal fst Final:memory t=memory mid),<-(f_equal fst MGv:memory v=memory s).
apply Outside;unfold Yxa;lia.
Qed.
End QbXw.

Module QbXx.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbVy QCx QOu QNC QbXs QT QqM Qx7 QbF Qap Qak Qbh QaF Q0y QbDI QgF QQ Qe8 Qrj Qab QJ Qac Qag Qk5 QN Qkl QbDM.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.

Section Rejection.
Context {F:Type}(h initial:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation W:=(fun x=>Ykx h x bs tx msg fence first ev rec a/\refund_path initial x).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:Yex ev rec a)
(Away:forall i,List.In i Yjv ->a<>(ev+n2w i)%w).


Lemma YgSc(s t:state 64 F)err:
mapped s ->W s ->evaluate(YPE,s)=(Some(Exception evm_tag err),t) ->W t.
Proof.
intros M Wx Run;rewrite reject_refund_shape in Run.
destruct(YFx(Yux 64 "gas")_ s t err(proj1 M)eq_refl Run)as(u&A&Rest).
destruct(YFx(Yux 72 "reservoir")_ u t err(proj1(YQ _ _ _ _ A M))eq_refl Rest)as(v&B&End).
destruct(YFx Ypu _ v t err(proj1(YQ _ _ _ _ B(YQ _ _ _ _ A M)))ltac:(vm_compute;reflexivity)End)as(w&Cond&Push).
pose proof(YgSV h initial bs tx msg fence first ev rec a Fr Gap Away s u
(Yfn(strlit "ev")64)(Op asm.Add[Yba(strlit "ev")64;Var Local(strlit "gas")])eq_refl Wx A)as Wu.
pose proof(YgSV h initial bs tx msg fence first ev rec a Fr Gap Away u v
(Yfn(strlit "ev")72)(Op asm.Add[Yba(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Wu B)as Wv.
pose proof(YQ _ _ _ _ B(YQ _ _ _ _ A M))as Mv.
destruct(YgSW h initial bs tx msg fence first ev rec a Fr Gap Away v w Mv Wv Cond)as(Qw&Path).
split.
2:{ refine(refund_trans initial w t Path _).
exact(refund_stack _ w t ev rec 2 _ reject_push_effect(YQ _ _ _ _ Cond Mv)Fr
(proj1(proj1(proj2 Qw)))Push eq_refl). }
exact(watch_stack YIG h w t ev rec 2 _ bs tx msg fence first a reject_push_effect
(YQ _ _ _ _ Cond Mv)Fr Gap Clear Push eq_refl Qw).
Qed.
End Rejection.

Lemma YgSd {F}(h pre en mid t:state 64 F)f prefix ev err:
mapped h ->evaluate(prefix,h)=(None,pre) ->
Yy pre=Yy en ->reached(Yh f)h Ybn en ->
YF en ev ->Ybh en ->
evaluate(Ybn,en)=(Some(Exception evm_tag err),mid) ->
Yl t=Yl mid ->
YrI pre t ev \/
(exists u last,globals u=globals en/\YrI pre u ev/\reached Ybn en(snd YxF)u/\
evaluate(snd YxF,u)=(Some(Exception evm_tag err),last) /\Yl t=Yl last).
Proof.
intros M Run Eq R Ev(empty&Empty)Throw Exit.
pose proof(path_mapped _ _ _ _ M R)as Me.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct(YfSo en mid ev empty err(proj1 Me)Ev Empty Throw)
as(u&last&branch&Cases&At&Branch&End&Gl&Mem).
pose proof(path_mapped _ _ _ _ Me At)as Mu.
assert(Heap:Yle pre en).
{ split;[exact(f_equal snd(eq_sym Eq))|split;[rewrite D,(proj2 M),(proj2 Me);reflexivity|split]].
- rewrite B;exact(reached_byte_order _ _ _ _ R).
- intros b _;rewrite(f_equal fst Eq:memory pre=memory en);reflexivity. }
assert(Head:YrI pre u ev).
{ intros o bs tx msg fence first rec a Fr Gap Cls Away(Regions&Cell).
refine(YgSU o pre bs tx msg fence first ev rec a Fr Gap Away en u Gl _ _ _ _).
- now rewrite(proj2 Me),(proj2 Mu).
- exact(Qbh.reached_byte_order _ _ _ _ At).
- intros addr Safe;apply Mem;intros i I;apply Safe;cbn[Yjv List.In]in*;tauto.
- exact(conj(conj(YUZ o pre en _ _ _ _ _ Heap Regions)
(cellP_data pre en ev rec a _(eq_sym Eq)Cell))(refund_memory pre en Heap)). }
destruct Cases as[->| ->].
- left;intros o bs tx msg fence first rec a Fr Gap Cls Away Q.
exact(watch_move o pre bs tx msg fence first ev rec a last t(eq_trans Exit End)
(YgSc o pre bs tx msg fence first ev rec a Fr Gap Cls Away u last err Mu
(Head o bs tx msg fence first rec a Fr Gap Cls Away Q)Branch)).
- right;exists u,last;exact(conj Gl(conj Head(conj At(conj Branch(eq_trans Exit End))))).
Qed.
End QbXx.

Module QbXy.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkP QNC QbXs QbXw QbXx QY QT Qk4 QZ QbF QaF QpW QQ Qe8 QwZ Qab QJ Qac Qag Qk5 QN Qkl Qad Qav.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import ListNotations.

Theorem YgSe {F}(h pre en mid t:state 64 F)f prefix ev err:
mapped h ->evaluate(prefix,h)=(None,pre) ->
Yy pre=Yy en ->reached(Yh f)h Ybn en ->
YF en ev ->Ybh en ->Y8 en ->
evaluate(Ybn,en)=(Some(Exception evm_tag err),mid) ->
Yl t=Yl mid ->YrI pre t ev.
Proof.
intros M Run Eq R Ev Empty Ga Throw Exit.
destruct(YgSd h pre en mid t f prefix ev err M Run Eq R Ev Empty Throw Exit)
as[Done|(u&last&G&Head&At&Branch&End)];[exact Done|].
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M R)At)as Mu.
assert(Gu:Y8 u)by(unfold Y8,YaL in*;rewrite G;exact Ga).
intros o bs tx msg fence first rec a Fr Gap Cls Away Q.
destruct(Head o bs tx msg fence first rec a Fr Gap Cls Away Q)as((Reg&Sx&Bank&Old) &Path).
assert(Ar:child_arena u rec).
{ destruct Sx as((_&_&_&b&sp&c&fp&top&_&_&_&_&_&_&_&T&Fp&Low&Ord&_) &
(b1&c1&t1&_&_&T1&Tr&_) &_).
rewrite T in T1;injection T1 as<-;exists fp,top;auto. }
destruct(YgSb u last rec err Mu Gu Ar Branch)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Branch)as(Dom&_&Be&_).
refine(watch_move o pre bs tx msg fence first ev rec a last t End _).
split.
2:{ refine(refund_trans pre u last Path(refund_scratch _ _ _ _ Branch Keys _));intros;apply Words;lia. }
split.
- refine(Yp1 o u last _ _ _ _ _ Reg _).
intros owns O;exists owns;split;[|auto].
pose proof O as(hp&_&_&_&Hp&Al&Max&_).
refine(Yti u last _ _ _ _ _ owns hp hp O _).
constructor;[exact Hp|unfold Yo;rewrite Keys by discriminate;exact Hp|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;discriminate|apply Keys;discriminate|exact Dom|exact Be|].
intros loc Bound;apply Words;change(w2n hp<=scratchStart)in Max;lia.
- split;[exact(proj1(Yfyx u last u ev rec err Mu Fr Gap Gu Ar(conj Sx(fun _ _=>eq_refl))Branch))|split].
+pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros base cap L8 L232;unfold Yj in L8,L232;rewrite Words in L8,L232 by(right;rewrite Off by lia;lia).
exact(Bank base cap L8 L232).
+rewrite Words;[exact Old|right;exact(proj1(proj2(proj2 Cls)))].
Qed.

Lemma YX9 {F}(s:state 64 F)ev:YrI s s ev.
Proof. intros o bs tx msg fence first rec a Fr Gap Cls Away Q;exact(conj Q(YBI s s eq_refl)). Qed.

Theorem YgSf {F}(h pre en mid t:state 64 F)f ev err:
mapped h ->evaluate(YdK(Yh f),h)=(None,pre) ->
Yy pre=Yy en ->reached(Yh f)h Ybn en ->
YF en ev ->Ybh en ->Y8 en ->
evaluate(Ybn,en)=(Some(Exception evm_tag err),mid) ->
Yl t=Yl mid ->YrI pre t ev.
Proof. exact(YgSe h pre en mid t f(YdK(Yh f))ev err). Qed.
End QbXy.

Module QTH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbK Qiq QT Qah Qau Qax QQ4 Qce Qdo QaF Qaj QQ Qai Qcz QfM QJ Qag Qk5 QJ8 QN QG Qkl Qav.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.

Definition YgSg(p:prog 64):=match p with
|Dec k _(Var Global g) (Seq(Call _ f _)_) =>
bool_decide(k=strlit "empty") &&bool_decide(g=strlit "evm_empty") &&bool_decide(f=strlit "set_retdata")
|_=>false end.

Example generic_observer:YgSg Ybn=true.
Proof. reflexivity. Qed.
Example generic_closed:forallb(YaG YgSg YlV)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example generic_init:forallb(YaG YgSg Yje)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Definition YgSh f:=bool_decide(f=strlit "frame_mem_alloc" \/f=strlit "trap_with").
Example extra_closed:forallb(Qah.entry_ok scratch_key YgSh)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YgSi f:=YgSh f||Yddx f.
Lemma YgSj {F} sp:@Yso(YlB sp)F YgSi.
Proof.
intros f Q;unfold YgSi in Q;apply orb_true_iff in Q as[Pure|Ext];[|exact(Yddy sp f Ext)].
intros vs pc ls sh L s t v M S E.
destruct(FLOOKUP Yi f)as[[args[b shape]]|]eqn:Decl;unfold lookup_code in L;rewrite Decl in L;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
unfold YlB in*;rewrite(Yap _ _ extra_closed(_,set_locals ls s)(proj1 M)(Yaz1 _ _ _ _ _ _ extra_closed Decl Pure)_ _ E);exact S.
Qed.

Definition YgSk:=Yddz++List.map strlit
["stack_pop";"st_be32";"bswap64";"st_be64";"to_address_masked";"u256_is_zero";"sat_word";"add_sat";"ceil32";"words_of";"mul64x64";"memory_gas_cost";"extend_memory_cost1";"extend_memory_cost2";"htab_has";"is_warm_address";"charge_gas";"warm_address";"ext_code_of";"is_valid_delegation";"calculate_delegation_cost";"calculate_message_call_gas";"frame_mem_alloc";"extend_memory"].
Definition YgSl:=Eval vm_compute in fold_left Yqa YgSk YgSi.
Definition YgSm f:=arena_check YgSl(YdK(Yh f)) &&
keeps_key(strlit "ev")YmA(YdK(Yh f)).
Lemma YgSn:YgSm guestFn_op_staticcall=true/\YgSm guestFn_op_delegatecall=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma Yv4 input ctxt s0 k lower en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
reached QG.entry_call start Ybn en ->lower<=clock en ->Y8 en.
Proof.
intros D start U P R Time.
refine(YkR YgSg start en Ybn lower generic_closed generic_init
_ _ _ _ _ _(Yae guestAst _ s0 D)U P generic_observer R Time).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- intros;reflexivity.
- intros;reflexivity.
- exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
Qed.

Lemma prefix_room {F} f(h pre en:state 64 F)ev(rec:word 64):
(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->mapped h ->YF h ev ->
(exists sp,FLOOKUP(globals h)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n rec) ->
evaluate(YdK(Yh f),h)=(None,pre) ->Yy pre=Yy en ->
Y8 en ->
exists fp sp,YF en ev/\FLOOKUP(globals en)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\ w2n fp<=w2n sp<=w2n rec.
Proof.
intros K M Ev(sp&Sp&Side)E Data(hp&f1&s1& (_&Fp1&Sp1) & (_&_&_&Bound&_)).
assert(Ok:YgSm f=true)by(destruct K as[->| ->];apply YgSn).
unfold YgSm in Ok;apply andb_true_iff in Ok as(A&B).
pose proof(Yoz Yqa(@Yso(YlB sp)F) (@YCx(YlB sp)(YTK sp)F)YgSk YgSi(YgSj sp))as Env.
assert(Keep:YlB sp(globals pre))by exact(YpB _(YTK sp)_ Env _ A h pre _ M Sp E Logic.I).
change(FLOOKUP(globals pre)(strlit "scratch_ptr")=Some(ValWord sp))in Keep.
rewrite(f_equal snd Data:globals pre=globals en),Sp1 in Keep;injection Keep as<-.
exists f1,s1;split;[|split;[exact Fp1|split;[exact Sp1|lia]]].
unfold YF;rewrite<-(f_equal snd Data:globals pre=globals en).
exact(eq_trans(Yap _ _(proj1 active_writer_table)(YdK(Yh f),h)(proj1 M)B _ _ E)Ev).
Qed.
End QTH.

Module QbXz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbq QbXy QbXs Q7S QDW QTH QbVo QbXr QbVt QT QU QaJ Qap QaF Qf5 QbI QaN QQ QbT QjE Qbm Qab Qai QaE QoU QbEP QJ Qac Qag Qk5 Qiu Qaa QN QG Qat Qkl QBp.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YgSo(start s y:S)op(Fail:S->word 64->Prop):Prop:=
exists h f t,(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) /\
Yh(Yaz op)=Yh f/\
(reached QG.entry_call start(Yh f)h/\reached YA s(Yh f)h) /\
Yl h=Yl(Ya0 s(n2w op)) /\
((exists exn ev0,YF s ev0/\evaluate(Yh f,h)=(Some(Exception(strlit "EvmErr")exn),t) /\
((evaluate(YdK(Yh f),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Fail t ev0) \/
exists pre en mid,evaluate(YdK(Yh f),h)=(None,pre) /\Yy pre=Yy en/\
reached(Yh f)h Ybn en/\Yl7 en/\
evaluate(Ybn,en)=(Some(Exception(strlit "EvmErr")exn),mid) /\Yl t=Yl mid/\
YrI pre t ev0/\Fail pre ev0) /\
exists z u,Yl z=Yl t/\evaluate(YvR,set_var(strlit "err")exn(set_locals(locals s)z))=(None,u) /\Yl y=Yl u) \/
(exists value en mid flag,evaluate(Yh f,h)=(Some(panSem.Return value),t) /\
Yl y=Yl t/\reached(Yh f)h Ybn en/\
evaluate(Ybn,en)=(Some(panSem.Return flag),mid) /\Yl7 en/\
(exists ev pre,YF s ev/\YF en ev/\YgSS en mid ev flag/\
evaluate(YdK(Yh f),h)=(None,pre) /\Yy pre=Yy en/\
YrI pre y ev/\Fail pre ev))).

Lemma YgSp input ctxt s0 k s u y op j ev rec lower(Fail:S->word 64->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock u ->YF s ev ->YH ev ->w2n(rec:word 64)+104<=w2n ev ->
(exists sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n rec) ->
(op=244 \/op=250) ->reached QG.entry_call start YA s ->mapped s ->
eval s Yaq=Some(ValWord(n2w op)) ->evaluate(YA,s)=(None,u) ->
source_work YI YA s=Some j ->Yl y=Yl u ->
YHh y ->(forall pre,YrI pre y ev ->Fail pre ev) ->
(forall pre t z u exn,YrI pre t ev ->mapped t ->Yl z=Yl t ->FLOOKUP(locals z)(strlit "err")=Some exn ->
evaluate(YvR,z)=(None,u) ->Yl y=Yl u ->Fail pre ev) ->YgSo start s y op Fail.
Proof.
intros D start U P Time Ev Fr Gap Scratch Op Root M Fetch Call W End Bad Loss Caught.
pose proof(YiO _ s s u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(Ya0 s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,Ya0;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(Ya0 s(n2w op))=Yi)by exact(proj1 M).
assert(B:exists f,(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) /\Yh(Yaz op)=Yh f)
by(destruct Op as[->| ->];[exists guestFn_op_delegatecall|exists guestFn_op_staticcall];auto).
destruct B as(f&Kind&Fb).
destruct(Yhj s u _ j(proj1 M)Fetch Call W)as(z&jj&J& [(rv&Run& -> &_)|(exn&hh&Run&Handler&HH&_)]).
- destruct(Yet8 _ s _ z op rv Op Cen Hop DL Run)as(h&t&value&AtH&En&HRun&HEnd).
rewrite Fb in AtH,HRun.
exists h,f,t;split;[exact Kind|split;[exact Fb|split;[exact(conj(Yn _ _ _ _ _ _ Root AtH)AtH)|split;[exact En|right]]]].
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite En;exact M).
assert(K:exists op,(op=244 \/op=250) /\fst(Ykw(Yh f))=fst(Ykw(Yot op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op0&Op0&Args).
assert(Cut:prefix_target Yg6[] (Yh f)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ykw(Yh f)))QDW.after_started))by(destruct Kind as[->| ->];reflexivity).
destruct(YfSm op0 _ h t value Op0 Args Cut Mh HRun)as(pre&en&mid&flag&post&fin&Prefix&Data&R&E&Q&One&Fp0&Mp&Tail&Exit).
assert(F:Yl y=Yl t)by(rewrite End;exact HEnd).
exists value,en,mid,flag;split;[exact HRun|split;[exact F|split;[exact R|split;[exact E|split;[exact Q|]]]]].
pose proof(Yn _ _ _ _ _ _ AtH R)as Inside.
pose proof(Yn _ _ _ _ _ _ Root Inside)as ReachG.
pose proof(Ya6 _ _ _ _ _ _ _ _ Inside Call E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(Yv4 input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
assert(G:globals h=globals s)by exact(f_equal globals En).
destruct(prefix_room f h pre en ev rec Kind Mh ltac:(unfold YF;rewrite G;exact Ev)
ltac:(rewrite G;exact Scratch)Prefix Data Ga)as(fp&sp&A&Fp&Sp&Bound).
destruct(YeE input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
exists ev,pre;split;[exact Ev|split;[exact A|]].
assert(Depth:YgSS en mid ev flag).
2:{ split;[exact Depth|split;[exact Prefix|split;[exact Data|]]].
pose proof(YgSZ h pre en mid post fin y f ev flag value Mh Prefix Data R Depth Fp0 Mp Tail(eq_trans F Exit))as Rt;exact(conj Rt(Loss pre Rt)). }
apply(YgST en mid ev empty flag(proj1(path_mapped _ _ _ _ Mh R))A Empty E).
intro H;pose proof(One H)as Eq;rewrite H in E.
refine(YgNU input ctxt s0 k en mid ev rec[]D ReachG
A Ga(ex_intro _ fp(ex_intro _ sp(conj Fp(conj Sp Bound)))) (conj Fr(conj Gap _)) (or_introl Q)E(YgNQ y mid _ Bad)).
+intros a I;inversion I.
+exact(f_equal(@Yy _)(eq_trans F Eq)).
- destruct(YfZ9 _ s _ z op exn Op Cen Hop DL Run)as(h&t&AtH&En&HRun&HEnd).
rewrite Fb in AtH,HRun.
exists h,f,t;split;[exact Kind|split;[exact Fb|split;[exact(conj(Yn _ _ _ _ _ _ Root AtH)AtH)|split;[exact En|left]]]].
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite En;exact M).
assert(Lost:forall pre,YrI pre t ev ->Fail pre ev).
{ intros pre Rt;exact(Caught pre t(set_var(strlit "err")exn(set_locals(locals s)z))u exn Rt
(YQ _ _ _ _ HRun Mh)HEnd eq_refl Handler End). }
exists exn,ev;split;[exact Ev|split;[exact HRun|split;[|exists z,u;exact(conj HEnd(conj Handler End))]]].
assert(K:exists op,(op=244 \/op=250) /\fst(Ykw(Yh f))=fst(Ykw(Yot op)))
by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op0&Op0&Args).
assert(Cut:prefix_target Yg6[] (Yh f)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ykw(Yh f)))QDW.after_started))
by(destruct Kind as[->| ->];reflexivity).
destruct(YfSn op0 _ h t exn Op0 Args Cut Mh HRun)as[Early|(pre&en&mid&Prefix&Data&R&Q&E&F)].
+left;exact(conj Early(Lost t(YX9 t ev))).
+right;exists pre,en,mid;refine(conj Prefix(conj Data(conj R(conj Q(conj E(conj F _)))))).
pose proof(Yn _ _ _ _ _ _ AtH R)as Inside.
pose proof(Yn _ _ _ _ _ _ Root Inside)as ReachG.
pose proof(Ya6 _ _ _ _ _ _ _ _ Inside Call E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(Yv4 input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
assert(G:globals h=globals s)by exact(f_equal globals En).
destruct(prefix_room f h pre en ev rec Kind Mh ltac:(unfold YF;rewrite G;exact Ev)
ltac:(rewrite G;exact Scratch)Prefix Data Ga)as(fp&sp&A&_).
destruct(YeE input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
pose proof(YgSf h pre en mid t f ev exn Mh Prefix Data R A(ex_intro _ empty Empty)Ga E F)as Rt.
exact(conj Rt(Lost pre Rt)).
Qed.

 
Lemma YgSq start s y op Fail:
YgSo start s y op Fail ->
exists h f ev pre r,(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) /\
Yh(Yaz op)=Yh f/\
(reached QG.entry_call start(Yh f)h/\reached YA s(Yh f)h) /\
Yl h=Yl(Ya0 s(n2w op)) /\YF s ev/\
evaluate(YdK(Yh f),h)=(r,pre) /\YaW r/\Fail pre ev.
Proof.
intros(h&f&t&Kind&Fn&Hit&Eq&Cases).
destruct Cases as[(exn&ev&E&_& [(Early&Bad)|(pre&en&mid&Prefix&_&_&_&_&_&_&Bad)] &_)|
(v&en&mid&flag&_&_&_&_&_&ev&pre&E&_&_&Prefix&_&_&Bad)].
- exists h,f,ev,t,(Some(Exception(strlit "EvmErr")exn)).
exact(conj Kind(conj Fn(conj Hit(conj Eq(conj E(conj Early(conj eq_refl Bad))))))).
- exists h,f,ev,pre,None;exact(conj Kind(conj Fn(conj Hit(conj Eq(conj E(conj Prefix(conj Logic.I Bad))))))).
- exists h,f,ev,pre,None;exact(conj Kind(conj Fn(conj Hit(conj Eq(conj E(conj Prefix(conj Logic.I Bad))))))).
Qed.
End QbXz.

Module QbY0.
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
Import QY QnZ QZ Qap QfN Qbm QsJ QeN QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.


Import ListNotations.

Lemma Y7M {F}(a out:state 64 F)ev rec:
YH ev ->Yct a ev rec ->
(forall x,Yec a ev x ->scratchStart<=w2n x ->memory out x=memory a x) ->
forall b len,YcI out ev b len ->YcI a ev b len.
Proof.
intros(Pf&Roof&_)Act K.
change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct Act as(tab&keys&nodes&ord&max&size&stride&Name&_& (O&NN&KK&T&Room) & (v&d&n&m&Slot&_&Hv&Lv&_) &_).
assert(Off:forall u i,w2n u+i<dimword 64 ->w2n(u+n2w i)%w=w2n u+i)by(intros;apply Yq;lia).
intros b len[Del|(q&c&P&D&Z&Rest)].
- left;refine(YBJ a out ev tab b len Name _ _ Del).
+apply K;[left;exists tab;split;[exact Name|right;now left]|rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia].
+intros i I;assert(Sm:i<88)by(cbn in I;intuition lia).
apply K;[left;exists tab;split;[exact Name|right;right;left]|];rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia.
- right;unfold Yj in P,D,Z.
rewrite K in P by(first[left;exists tab;split;[exact Name|now left]|rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia]).
unfold Yj in Slot;rewrite Slot in P;injection P as<-.
assert(Header:forall i,List.In i[0;16] ->memory out(v+n2w i)%w=memory a(v+n2w i)%w).
{ intros i I;apply K;[right;exists v;split;[exact Slot|exists i;cbn in I|-*;tauto]|].
assert(i<=16)by(cbn in I;intuition lia);rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite Header in D,Z by(cbn;auto).
exists v,c;exact(conj Slot(conj D(conj Z Rest))).
Qed.
End QbY0.

Module QbY1.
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
Import QkP Qjg QCx QbNl QbY0 QfJ Q6d QbRW QNC QbXs Qx2 Qar Qet QrP QbQA QnZ QZ Qap QaF QaC QgF QbP Qbm QsJ QeN QaR QN QbXq Qd3 Q0y.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.


Section Prefix.
Context {F:Type}(s pre:state 64 F)(ev bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Definition YCL:Prop:=
(forall rec a,YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->
YeC ev rec a ->cellP s ev rec a(memory s a) ->Ykx s pre bs tx msg fence first ev rec a) /\
(forall L,Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->
Ybw pre bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L) /\
(forall ws item kb,YbF s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
YbF pre ws item kb bs pl rows n bo arr tx log builder msg fence first).

Definition YgSr(t:state 64 F):Prop:=
forall rec a,YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->
(forall i,List.In i Yjv ->a<>(ev+n2w i)%w) ->YeC ev rec a ->
Ykx s pre bs tx msg fence first ev rec a ->
YeP s t bs tx msg fence first/\memory t a=memory s a/\YF t ev/\
(forall L,Ybw pre bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->
Ybw t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L) /\
(forall ws item kb,YbF pre ws item kb bs pl rows n bo arr tx log builder msg fence first ->
YbF t ws item kb bs pl rows n bo arr tx log builder msg fence first).

Lemma YgSs start t root stack rec tail l kb:
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Ycp s bs tx msg fence first((ev,rec)::tail) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ->
YgSr t ->YCL ->
Yfy t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Before After N X C(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Live)
((Res&Pack) &Clear&Capacity)Tail(Watch&Preserve&CacheStep).
pose proof(proj1(proj1 X))as(E&R&_).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct(proj1 Prefix)as(hp&Hp&_&Hi&_).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1(proj1(proj2 X)))as Full.
assert(Keep:forall x,Yec s ev x ->scratchStart<=w2n x ->
YeP s t bs tx msg fence first/\memory t x=memory s x/\YF t ev/\
(forall L,Ybw pre bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->
Ybw t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L) /\
(forall w q k,YbF pre w q k bs pl rows n bo arr tx log builder msg fence first ->
YbF t w q k bs pl rows n bo arr tx log builder msg fence first)).
{ intros x Own High.
destruct(Y5X s root stack ev rec tail l hp x N X Hp Hi Own High)as(Cls&Away&Cell).
destruct(YEg s root stack ev rec tail l hp N X Hp Hi x Own High)as(_&Hand&_).
exact(Tail rec x Fr Gap Cls Away Hand(Watch rec x Fr Gap Cls Hand Cell)). }
assert(Header:Yec s ev(ev+n2w 88)%w).
{ destruct Full as(tab&keys&nodes&ord&max&size&stride&Name&_).
left;exists tab;split;[exact Name|now left]. }
destruct(Keep _ Header ltac:(rewrite Off by lia;lia))as(Transfer&_&Et&Row&CacheEnd).
assert(Id:forall e,YF t e ->e=ev).
{ intros e Ae;unfold YF in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof(Y7M s t ev rec Fr Full(fun x A H=>proj1(proj2(Keep x A H))))as Stable.
pose proof(CacheEnd ws item kb(CacheStep ws item kb Prefix))as Ct.
split;[split|split].
4:{ exact(Yg0q s t ev rec E Id Capacity Fr Full(fun x A H=>proj1(proj2(Keep x A H)))). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:YcI t ev data(8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
assert(Owned:exists owns,Y7 s bs tx msg fence first owns/\owns data(8*cap)).
{ destruct Old as[Del|(q&c&S&D0&Z&Low&High&Eq)].
- destruct C as(owns&Rt&O);exists owns;exact(conj Rt(proj1(O ev rec(or_introl eq_refl)_ _ Del))).
- rewrite Eq;exact(proj2(Res ev E q data c S D0 Z Low High)). }
destruct Owned as(owns&Rt&Own).
destruct(Transfer owns Rt)as(more&T&Add).
split;[|exists more;exact(conj T(Add _ _ Own))].
destruct Old as[Del|(q&c&S&D0&Z&Low&High&Eq)].
+destruct C as(other&Ro&O);exact(proj2(O ev rec(or_introl eq_refl)_ _ Del)).
+exact(proj1(Res ev E q data c S D0 Z Low High)).
- intros e Ae;rewrite(Id e Ae).
destruct(YKR s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(items&Rows&Apart).
refine(Y3s t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items _ _).
+exact(Row items(Preserve items Rows)).
+intros r I b len c z Alloc Seg;exact(Apart r I b len c z(Stable b len Alloc)Seg).
- intros e Ae(w&q&b&len&c&z&Cache&Alloc&Seg&Rest);rewrite(Id e Ae)in Alloc.
destruct(live_cache_unique t ws item w q(proj1 Ct)Cache)as(Ew&Eq);subst w q.
apply(Clear ev E);exists ws,item,b,len,c,z;exact(conj(proj1 Prefix)(conj(Stable b len Alloc)(conj Seg Rest))).
Qed.
Lemma YgSt start t root stack rec tail l kb:
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Ycp s bs tx msg fence first((ev,rec)::tail) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ->
YrI pre t ev ->YCL ->
Yfy t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Before After N X C Live Head Tail.
refine(YgSs start t root stack rec tail l kb Before After N X C Live Head _).
intros r a Fr Gap Cls Away Hand Watch.
destruct(Tail s bs tx msg fence first r a Fr Gap Cls Away Watch)
as((Regions& ((Et&_) &_) &_&Eq) &Path).
refine(conj Regions(conj Eq(conj Et(conj _ _)))).
- intro L;exact(YGQ pre t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path).
- intros ws item key;exact(YGP pre t ws item key bs pl rows n bo arr tx log builder msg fence first Path).
Qed.
End Prefix.
End QbY1.

Module QbY2.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qeo Qbg QhY QjA QOu QMM Qar QJs QT QU Qke QZ QbM QaU QqH QSW Qyx Q0Z QQ QWE QbP QbF3 QQZ Qfv Qab Qii QjR Qqn Qel QJ Qac Qag Qkw QN Qd8 QD8 Qam.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Definition YgSu {F}(s t:state 64 F)ev:=
forall a,YLE ev a ->memory t a=memory s a.

Lemma YgSv {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b key sh q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->Yaf r ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\(YgSu s t ev/\Yle s t) /\(Yad s ev ->Yad t ev) \/
exists u last v,reached body start q u/\mapped u/\Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\
(YgSu s u ev/\Yle s u) /\(Yad s ev ->Yad u ev) /\locals u=locals s|+ (key,v) /\evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Mst Site(N&Ix&LF&LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct(Yh0 body start s t key sh _[]q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
assert(Se:YcH(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z).
{ destruct Ix as(Lx&Cx&Ox).
destruct(YfIp body start root stack ev rec tail l bs tx msg fence first Mst N(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Se(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj Lx Cx)Entry Body Fl0)as(Lz&Cz).
destruct(Yj7 body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj(proj1 Lx)Ox)Entry Body Fl0)as(_&Oz).
exact(conj Lz(conj Cz Oz)). }
pose proof(YW0 s ev(strlit "stack_pop") []1 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)as Heap.
assert(Cells:YgSu s z ev).
{ exact(proj2(Y1q s ev(strlit "stack_pop") []1 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)). }
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left].
2:{
destruct Entry as(vs&A&Look&_).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)YE2 Look)as Eb;subst bd.
pose proof(YOG(set_locals ls(dec_clock s))z tag ex(proj1 Ms)Body)as Mem.
split;[|split;[split;[intros i I;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z);exact(Cells i I)|exact(YfgA s z t Ft Heap)]|]].
2:{ exact(Yen s t ev(eq_trans(f_equal(@Yy _)Ft)Mem)). }
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
apply(Yf6 o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft).
exact(Y4z o s z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Mem D B
(conj N(conj Ix(conj LF LH)))). }
set(u:=set_var key v(set_locals(locals s)z))in*.
assert(Bind:YxA s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:YrE(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(YXy s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(YZz s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last,v;split;[exact Next|split;[exact(YRl _ _ _ _ _ Ms Bind)|split;[|split;[exact(conj Cells Heap)|exact(conj(YfbN s u key _[]ev 1 Price Ms Fr(proj1(proj1 LF))Bind) (conj eq_refl(conj Tail Ft)))]]]].
exact(conj N(conj(Yji z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma YgSw {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b key sh es q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "access_gas_cost")es q)s ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "access_gas_cost")es q,s)=(r,t) ->Yaf r ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\(YgSu s t ev/\Yle s t) /\(Yad s ev ->Yad t ev) \/
exists u last w,reached body start q u/\mapped u/\Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\
(YgSu s u ev/\Yle s u) /\(Yad s ev ->Yad u ev) /\locals u=locals s|+ (key,ValWord w) /\evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N&_).
destruct(Yh0 body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
set(Q:=Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y Ex Dx Bx;exact(Y4z o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
assert(Ar:arithmetic_reader 5(strlit "access_gas_cost")=true)by(vm_compute;reflexivity).
pose proof(reader_invocation body start Q(strlit "access_gas_cost")Ar T Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
pose proof(YfgB s _ _ bd ls rt _ z Ar Ms Entry Body)as Heap.
assert(Cells:YgSu s z ev).
{ refine(reader_invocation body start(fun u=>YgSu s u ev)(strlit "access_gas_cost")Ar _ Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site(fun _ _=>eq_refl)Entry Body Fl0).
intros x y Eq _ _ C i I;rewrite(f_equal fst Eq:memory y=memory x);exact(C i I). }
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left;split;[exact(Yf6 o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)|split;[split;[intros i I;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z);exact(Cells i I)|exact(YfgA s z t Ft Heap)]|]]].
2:{ destruct(YBi s z _ _ bd ls rt _ Ar(proj1 Ms)Entry Body)as(Mz&Gz).
apply(Yen s t ev);rewrite(f_equal(@Yy _)Ft:Yy t=Yy z).
unfold Yy;now rewrite Mz,Gz. }
assert(W:exists w,v=ValWord w).
{ pose proof Entry as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "access_gas_cost")=Some([(strlit "addr",One)],(Yh guestFn_access_gas_cost,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
destruct(Yaeb _ _ v Body)as[Ev|Ev];eexists;exact Ev. }
destruct W as(w& ->).
set(u:=set_var key(ValWord w)(set_locals(locals s)z))in*.
destruct(YBi s z _ _ bd ls rt _ Ar(proj1 Ms)Entry Body)as(Mz&Gz).
assert(Buf:Yad s ev ->Yad u ev).
{ apply(Yen s z ev);unfold Yy;now rewrite Mz,Gz. }
assert(Mu:mapped u).
{ assert(Bind:YxA s u key(strlit "access_gas_cost")es)
by(destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,(ValWord w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(YRl _ _ _ _ _ Ms Bind). }
exists u,last,w;split;[exact Next|split;[exact Mu|split;[exact(Yf6 o z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|split;[exact(conj Cells Heap)|exact(conj Buf(conj eq_refl(conj Tail Ft)))]]]].
Qed.

Lemma YgSx {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b key sh es q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "to_address_masked")es q)s ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "to_address_masked")es q,s)=(r,t) ->Yaf r ->
exists u last,reached body start q u/\mapped u/\Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\
(YgSu s u ev/\Yle s u) /\(Yad s ev ->Yad u ev) /\Ya u key(ev+n2w 240)%w/\locals u=locals s|+ (key,ValWord(ev+n2w 240)%w) /\
evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Mst Site(N&Ix&LF&LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct(Yh0 body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&A&L&_).
assert(Lg:=L);rewrite(proj1 Ms)in Lg.
pose proof(YW0 s ev(strlit "to_address_masked")es 0 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)as Heap.
assert(Cells:YgSu s z ev).
{ exact(proj2(Y1q s ev(strlit "to_address_masked")es 0 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)). }
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Sf:evm_safe_callee 4(strlit "to_address_masked")=true)by(vm_compute;reflexivity).
exact(Ym7 4(strlit "to_address_masked")Sf vs bd ls rt Lg(set_locals ls(dec_clock s))z ex(proj1 Ms)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock s)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 LF)).
pose proof(YdFc(set_locals ls(dec_clock s))z ev v Ev Body)as ->.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YwW(set_locals ls(dec_clock s))z ev _(proj1 Ms)Ev Roof Body)as(Gl&Mem).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
pose proof(Yji s(set_locals ls(dec_clock s))o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as(Lx&Cx&Ox).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct(YfYU(set_locals ls(dec_clock s))z o root stack ev rec tail l bs tx msg fence first N Gl D B0 ltac:(intros x[X|[X|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia])Lx Cx Ox)as(Lz&Cz&Oz).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z)by exact(conj Lz(conj Cz Oz)).
set(u:=set_var key(ValWord(ev+n2w 240)%w)(set_locals(locals s)z))in*.
assert(Bind:YxA s u key(strlit "to_address_masked")es).
{ exists vs,(Yh guestFn_to_address_masked),ls,rt,(ValWord(ev+n2w 240)%w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:YrE(strlit "to_address_masked")=Some 0)by(vm_compute;reflexivity).
destruct(YXy s u key(strlit "to_address_masked")es ev rec 0 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(YZz s u key(strlit "to_address_masked")es ev 0 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(YRl _ _ _ _ _ Ms Bind)|split;[|split;[exact(conj Cells Heap)|split;[exact(YfbN s u key _ es ev 0 Price Ms Fr(proj1(proj1 LF))Bind)|];split;[exact(Yffv s z key _)|split;[reflexivity|exact(conj Tail Ft)]]]]]].
exact(conj N(conj(Yji z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.
End QbY2.

Module QbY3.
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
Import Qjl QwP QjA Qar QT QU Qke QbHM QbHN Qan Qaj QgL QqH Qr2 QQ QbT Qa8 QbP Qbm Qab Qai QJ QeI Qgr Qaa Qaj5 QaI QN QkE QG Qaz Qam Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.

Import alignment.



Theorem YgSy input ctxt s0 k ex ef v lower o root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock ef ->w2n YG<=w2n bs ->
nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first ex ->
Yam ex bs pl rows n bo arr tx log builder msg fence first ->YfO ex tx(YE bs) ->YbW ex bs tx ->
Yaj bs tx ->Ya ex(strlit "addr")target ->w2n Yz<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
forall addr,w2n rec<=w2n addr ->memory ef addr=memory ex addr.
Proof.
intros D start At U P Time Sponge N Ix RM C Idx Order Addr High Fit Run addr Above.
destruct(YaM _ _ _ N)as((_&Gap&_) &_).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yh0 _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(Yji ex en o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as Ien.
destruct(YeV en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
assert(Idxen:YbW en bs tx)by exact(YdM ex en _ _ eq_refl Idx).
assert(Key:Yd5 en bs tx target)by(left;exact(conj High Fit)).
destruct(YfZ en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(Y2W input ctxt s0 k en z v1 addr sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)RMen _ Kp Kaddr Spen ltac:(lia)ltac:(lia)U P Body ltac:(lia))as Kz.
destruct(YfgR input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(Yi3 ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yam u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yh0 _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yam en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YOh input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(Yddm en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2
(proj1 Order)(proj2 Order)Me2 Sk Body2 addr ltac:(change(w2n Yz)with scratchStart;lia))as K2.
assert(E1:memory ef=memory last1)by exact(f_equal(@memory 64 _)Ft1).
assert(E2:memory last1=memory last2)by exact(f_equal(@memory 64 _)Ft2).
rewrite E1,E2.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
rewrite evaluate_eqn in Tail2;cbn[evaluate_body]in Tail2.
repeat match type of Tail2 with context[match ?x with _=>_ end]=>destruct x end;inversion Tail2;subst;
change(memory z2 addr=memory ex addr);rewrite K2;exact Kz.
Qed.
End QbY3.

Module QbY4.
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
Import Qjl QwP Qeo QjA QbY2 QbY3 QMM QIQ Qar Qe2 QY QT QU Qke Qnk QtM QVE Qan QZ Qap QcH Qaj Qn5 QgL QaU QgF Qbq QqH QdX QQ QbT Qa8 QbP Qbm QeF Qab Qai QJ QeI Qgr Qag Qaa QN QkE QG QkM Qaz Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.

Import alignment.




Lemma YgSz {F}(s t:state 64 F)ev rec x v:
YH ev ->YLE ev x ->cellP s ev rec x v ->Y0X t ev rec ->
YgSu s t ev ->cellP t ev rec x v.
Proof.
intros(_&Roof&_)A(_&Bank&E)St W;change scratchEnd with 2965299200 in Roof.
split;[exact St|split;[|rewrite W by exact A;exact E]].
assert(H:forall i,i=8 \/i=232 ->Yj t ev i=Yj s ev i).
{ intros i I;apply W.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia|rewrite Off by lia;lia]. }
intros b c B C;rewrite H in B,C by auto;exact(Bank b c B C).
Qed.

Lemma YNt {F}(s t:state 64 F)ev rec x v:
YH ev ->w2n rec+104<=w2n ev ->w2n rec<=w2n x ->cellP s ev rec x v ->Y0X t ev rec ->
(forall a,w2n rec<=w2n a ->memory t a=memory s a) ->cellP t ev rec x v.
Proof.
intros(_&Roof&_)Gap A(_&Bank&E)St W;change scratchEnd with 2965299200 in Roof.
split;[exact St|split;[|rewrite W by exact A;exact E]].
intros b c B C;unfold Yj in B,C;rewrite W in B,C by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
exact(Bank b c B C).
Qed.

Theorem YgT0(ext:bool)input ctxt s0 k fb chg T h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b x val0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq Yxz(if ext then panLang.DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]T else panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]T))))) ->
Yef(effect_function YcH 3)T=true ->
Yef(effect_function YcH 2)chg=true ->keeps_local(strlit "addr")chg=true ->keeps_local(strlit "c")chg=true ->
(ext=true ->Yaj bs tx) ->
reached QG.entry_call start fb h ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
YlN ev rec x ->YLE ev x ->w2n rec<=w2n x ->scratchStart<=w2n rec ->cellP h ev rec x val0 ->cellP t ev rec x val0.
Proof.
intros D start Shape Ct Cc Ka Kc Order Root Bh Sponge U P Run Good Low Cls Unt Rx Lo Mh.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaW r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YgSv _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(Done& (K&_) &_)|(u1&l1&_&S1&M1&B1& (K1&_) &_&_&R1&F1)].
{ exact(YgSz h t ev rec x val0 Fr Unt Mh(proj1(proj1(proj1(proj2 Done))))K). }
apply(cellP_data l1 t ev rec x val0(f_equal(@Yy _)F1)).
pose proof(YgSz h u1 ev rec x val0 Fr Unt Mh(proj1(proj1(proj1(proj2 B1))))K1)as G1.
destruct(YgSx _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2&l2&S2&M2&B2& (K2&_) &_&A2&_&R2&F2).
apply(cellP_data l2 l1 ev rec x val0(f_equal(@Yy _)F2)).
pose proof(YgSz u1 u2 ev rec x val0 Fr Unt G1(proj1(proj1(proj1(proj2 B2))))K2)as G2.
destruct(YgSw _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(Done& (K&_) &_)|(u3&l3&c&S3&M3&B3& (K3&_) &_&Loc3&R3&F3)].
{ exact(YgSz u2 l2 ev rec x val0 Fr Unt G2(proj1(proj1(proj1(proj2 Done))))K). }
apply(cellP_data l3 l2 ev rec x val0(f_equal(@Yy _)F3)).
pose proof(YgSz u2 u3 ev rec x val0 Fr Unt G2(proj1(proj1(proj1(proj2 B3))))K3)as G3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct(YkM _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(Y1v chg u3 l3 ev rec 2 _ x val0 Cc M3 Fr Gap Cls G3 E Lf). }
pose proof(Y1v chg u3 u4 ev rec 2 None x val0 Cc M3 Fr Gap Cls G3 E Logic.I)as G4.
pose proof(Ytc u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YqG chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ysc chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeG _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeG _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YkM _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YT8 u4 l3 o M4 E5 Good). }
destruct(Yfg0 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5&RM5&Idx5&Loc5).
pose proof(YgG5 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Warm.
pose proof Fr as(Floor&Top&_);change scratchEnd with 2965299200 in Top.
assert(G5:cellP u5 ev rec x val0).
{ apply(YNt u4 u5 ev rec x val0 Fr Gap Rx G4(proj1(proj1 I5))).
intros a0 A0;apply Warm;change(w2n Yz)with scratchStart;lia. }
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct ext.
- specialize(Order eq_refl).
pose proof(YfgW u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(YE bs)M4
(conj N(conj I4(conj LF4(proj2 IS4))))(proj1(proj2(proj1(proj2 IS4))))A4 C4 E5)as Cache5.
destruct(Yh0 _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YoJ(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(YhN(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(cellP_data last l3 ev rec x val0(f_equal(@Yy _)Ft)).
pose proof(Yji u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(YfgT input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first _ D
(Qaa.Yn _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge N Ien(Ycl u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
(Yi3 u5 en _ _ eq_refl Cache5)(YdM u5 en _ _ eq_refl Idx5)Order Kaddr Hi Fit Body)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
assert(Z:cellP z ev rec x val0).
{ apply(YNt en z ev rec x val0 Fr Gap Rx(cellP_data u5 en ev rec x val0 eq_refl G5) (proj1(proj1 Iz))).
intros a0 A0.
exact(YgSy input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first _ D
(Qaa.Yn _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge N Ien(Ycl u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
(Yi3 u5 en _ _ eq_refl Cache5)(YdM u5 en _ _ eq_refl Idx5)Order Kaddr Hi Fit Body a0 A0). }
pose proof(cellP_data z u6 ev rec x val0 eq_refl Z)as G6.
exact(Y1v T u6 last ev rec 3 r x val0 Ct(path_mapped _ _ _ _ Ms Next)Fr Gap Cls G6 Tail Lf).
- destruct(Yh0 _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YoJ(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(YhN(strlit "get_account")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(cellP_data last l3 ev rec x val0(f_equal(@Yy _)Ft)).
pose proof(Yji u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(YeV en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Key:Yd5 en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n Yz)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(YfZ en bs tx _(YdM u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(YNs input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(Ycl u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
assert(Z:cellP z ev rec x val0).
{ apply(YNt en z ev rec x val0 Fr Gap Rx(cellP_data u5 en ev rec x val0 eq_refl G5) (proj1(proj1 Iz))).
intros a0 A0.
exact(Y2W input ctxt s0 k en z v a0 sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ Root In)(Ycl u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
_ Kp Kaddr Spen ltac:(lia)ltac:(lia)U P Body ltac:(lia)). }
pose proof(cellP_data z u6 ev rec x val0 eq_refl Z)as G6.
exact(Y1v T u6 last ev rec 3 r x val0 Ct(path_mapped _ _ _ _ Ms Next)Fr Gap Cls G6 Tail Lf).
Qed.
End QbY4.

Module QbY5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qeo Qbg QbY4 Qxf QDf QbHo QbHj QbHY QbEh QbHZ QbEi QbHk QbBf QT Qa3 Qfb FirstDirectRows Qvz Qap QFs Qh3 QaU QgF Qoo QdH QQ Qa8 QCY Qe8 Qg7 QdW Qao QJ QhT QN Qa2 QkM Qaz Qby Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import list.
Import ListNotations.

Local Example warm_globals:
forallb(fun k=>call_global_check k(enabled(YFd k))(Yh guestFn_warm_storage_key))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.


Local Lemma storage_lookup_body:FLOOKUP Yi(strlit "get_storage")=
Some([(strlit "addr",One);(strlit "key",One)],(Yfv,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.

Lemma YgT1 {F}(x z:state 64 F)ev rec a val0:
YH ev ->w2n rec+104<=w2n ev ->w2n rec<=w2n a ->cellP x ev rec a val0 ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall loc,w2n rec<=w2n loc ->memory z loc=memory x loc) ->cellP z ev rec a val0.
Proof.
intros Fr Gap High W Keys Words.
exact(YNt x z ev rec a val0 Fr Gap High W
(YJf x z ev rec Fr Gap Keys Words(proj1 W))Words).
Qed.

Theorem YgT2 {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r watch:
mapped h ->Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
Yaj bs tx ->
YOI h rec bs pl rows n bo arr tx log builder msg fence first ev ->
Yh4 h ev rec ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yaf r ->
YlN ev rec watch ->w2n rec<=w2n watch ->cellP h ev rec watch(memory h watch) ->
cellP t ev rec watch(memory h watch).
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Live Run Good Class High Init.
pose proof(All _ _(reached_root _ _))as Sk.
pose proof(proj1 Rh)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
change(w2n Yz)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fits:w2n(YE bs)+52<=scratchStart)by(destruct Order;lia).
destruct(YfiU h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r
M Rh Ev Fr Gap Kb Lo Hi All Order Frames Live Run Good)as(_&_&Sites).
set(P:=fun x:state 64 F=>cellP x ev rec watch(memory h watch)).
assert(Calls:forall site f args,YMK f=true ->YN site f args ->
Yhx(Yh guestFn_op_sload)h P site f args).
2:{ refine(YfJd(Yh guestFn_op_sload)h P
(fun x y H _ _=>cellP_data x y ev rec watch _ H)YMK Calls M sload_checked r t Init Run _).
destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YMK in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yzb f=true \/f=strlit "charge_gas").
{ unfold YtO in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcH f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Ytg.
exact(YB6 _ h ev rec watch _ M Fr Gap Class site f args Stack Here).
- intros x b ls rt o z At W(vs&A&L&_)Body Flow.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C;rewrite C in L.
pose proof(YbQ 8 f Ch vs b ls rt L(set_locals ls(dec_clock x))z o C Body)as D.
exact(cellP_data x z ev rec watch _ D W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
destruct(YwS guestFn_op_sload h x z site args b ls rt o kb
ltac:(unfold YGH;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
apply(YgT1 x z ev rec watch _ Fr Gap High W);[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit(N.le_trans _ _ _(YcD x ev rec(proj1 W))A)))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At W En Body Flow.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeH f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcF _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
destruct Ch as[->|Writers].
+pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YKI)as ->.
pose proof(All _ _(Yac _ _ _ _ At))as K.
destruct(YLw(set_locals ls(dec_clock x))z v(YE bs)C K
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia)Body)
as(G&_&_&_&Words&_).
apply(YgT1 x z ev rec watch _ Fr Gap High W);[intros k _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits(N.le_trans _ _ _(YcD x ev rec(proj1 W))A)))).
+destruct(YfiK h x bs pl rows n bo arr tx log builder msg fence first ev kb a b0 site f args
M Rh Ev Fr Kb Lo Hi Sk Order At Here Writers)as(Mx&R& (E&K) &Links).
pose proof(YhH x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
destruct Writers as[->| ->].
*pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YwC)as ->.
apply(YgT1 x z ev rec watch _ Fr Gap High W).
-- intros k In;exact(YbG k _(@YmP F k)_(proj1(forallb_forall _ _)warm_globals k In)
(set_locals ls(dec_clock x))z _ C Body).
-- intros loc Hloc;exact(YfaN(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v
Mx R' E Fr Links K Order Body loc(N.le_trans _ _ _(YcD x ev rec(proj1 W))Hloc)).
*pose proof(Frames site x args b ls rt z v At Here En Body
(conj Mx(conj R(conj(conj E K)Links)))(Sites _ _ At))as H.
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En storage_lookup_body)as ->.
destruct(proj1(proj2(proj1 W)))as(base&cap&top&_&_&Ptr&_).
assert(Scratch:FLOOKUP(globals z)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr")).
{ rewrite Ptr;exact(YfhN(set_locals ls(dec_clock x))z top v Mx Ptr Body). }
apply(YgT1 x z ev rec watch _ Fr Gap High W).
-- exact(YfiT(set_locals ls(dec_clock x))z _ C Body Scratch).
-- exact(YfaR(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first(w2n rec)v
Mx R' K Order(YcD x ev rec(proj1 W))
(YfhX(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first(w2n rec)
Mx R' K Order(YcD x ev rec(proj1 W))H)Body).
Qed.
End QbY5.

Module QbY6.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaA QaB QkP Ql7 QGb QbXt QbY5 QDI QbN3 QbN1 Qar QY QT Q1X Qpa QU QDr Qfb QcA Qap QaC QQ QgD QR1 Qbn Qac QwC Qbz Qadj Qbo QzR QaR QN Qas Qnw QaQ Qc0 QhR Qad Qcp Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import alignment.

Import ListNotations.
Section Warm.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(o:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ywe o bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma YgT3(s t:S)ev rec a addr ret:
YH ev ->w2n rec+104<=w2n ev ->w2n rec<=w2n a ->mapped s ->
YfR s ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
YwZ s(Yaa(memory s)ev 168)addr ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Live ev rec a s ->Live ev rec a t.
Proof.
intros Fr Gap Above M Setup RelKey Addr Run Before After((R&Cell) &Rows0&Cache).
pose proof Setup as(_&_& (Ev&_) &_&r&b&Tables& (floor&Rows) & (A&B)).
destruct(YEl s bs pl rows n bo arr tx log builder msg fence first ev floor r b Tables Rows A B)
as(hp&H&Al&Lim&Pa&Pb&Wa&Wb&Row&_).
assert(S168:Yj s ev 168=Word(Yx r))by(rewrite Pa;apply Ybp).
assert(S152:Yj s msg 152=Word(Yx r))by(rewrite Pa,A;apply Ybp).
destruct RelKey as(start&Start&Rel).
rewrite<-Pa in Rel;unfold Yo in Start,H;rewrite H in Start;injection Start as<-.
pose proof(proj1 Row)as Ready;pose proof Ready as(Base&Width&Wide&Contents);pose proof Contents as(_&_&_&_&OrdEnd&_).
destruct Contents as(_&_&_&_&_&pos&next&live&slots&Lay&Header&_).
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&Order).
destruct(Header 80 _(or_intror(or_intror(or_introl eq_refl))))as(_&Cap).
unfold Yaa in Rel;unfold Yj in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia);rewrite<-Wa in Rel.
set(tab:=Yx r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycf s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Yaa(memory s)ev 168))by apply Ybp.
assert(Tab:Yaa(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaD warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Yc1 s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Ygk 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeI s ev 168(Yaa(memory s)ev 168)Ev D(Ybp s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Men:mapped en)by exact M.
assert(Ft:Yl t=Yl fin)by exact(eq_trans EndFrame Inner).
pose proof(YhG s en hp r eq_refl eq_refl eq_refl Row)as RowEn.
split;[split|split].
- refine(Yp1 o s t bs tx msg fence first R _).
intros owns Rt.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 s bs tx msg fence first O)by exact(Yqu s bs tx msg fence first owns _ Rt Tables).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
exists O;split;[|intros q len I;now left].
apply(Yg7 fin t bs tx msg fence first O Ft).
exact(proj1(YfyK en fin bs tx msg fence first r hp addr(n2w 1)rv O BsR TxR MsgR Men
(Yg7 s en bs tx msg fence first O eq_refl RO) (or_introl S152)RowEn H Rel eq_refl eq_refl eq_refl SetCall)).
- pose proof(proj1(YoS en fin hp rv Men H Al Lim SetCall))as Keys.
pose proof(YcD s ev rec(proj1 Cell))as Low.
refine(YgT1 s t ev rec a _ Fr Gap Above Cell _ _).
+intros k I;rewrite(f_equal globals Ft:globals t=globals fin);apply Keys;cbn in I|-*;tauto.
+intros loc Bound;rewrite(f_equal memory Ft:memory t=memory fin).
exact(YK2 en fin hp r addr(n2w 1)rv(proj1 RowEn)H Lim Men eq_refl eq_refl eq_refl SetCall loc
ltac:(change(w2n Yz)with scratchStart;lia)).
- intros L0 I.
apply(YcN fin t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L0 Before After Ft).
exact(YfyO en fin bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L0 r hp addr(n2w 1)rv Men After
(YcN s en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L0 Before After eq_refl(Rows0 L0 I))
(or_introl S152)RowEn H Rel eq_refl eq_refl eq_refl SetCall).
- intros ws item kb I.
refine(YcK fin t ws item kb bs pl rows n bo arr tx log builder msg fence first Ft _).
exact(Yfww en fin ws item kb bs pl rows n bo arr tx log builder msg fence first
warm_fields(Build_record_table 152 20 24 4)r hp addr(n2w 1)rv
(YcK s en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl(Cache ws item kb I))
(or_introl eq_refl)S152 RowEn H Al Lim Rel M eq_refl eq_refl eq_refl SetCall).
Qed.
End Warm.
End QbY6.

Module QbY7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QT QYd Qax QQ QbRJ Qao QJ Qk5 QN QAh QEw QbRI.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Definition YgT4 op q:=
wcall q&&negb(wmark(YgJ op)q||wmark(strlit "code_address")q).

Lemma YgT5 op:(op=244 \/op=250) ->
forallb(YaG(YgT4 op)wcx)(functions guestAst)=true/\
excludes_site(YgT4 op)wcx(YdK(Yh(Yh5 op)))=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.

Theorem YgT6 {F} op(e x:state 64 F)site args:
(op=244 \/op=250) ->mapped e ->
reached(YdK(Yh(Yh5 op)))e site x ->YN site(strlit "warm_address")args ->
wmark(YgJ op)site=false ->
site=delegated_warm/\args=[Var Local(strlit "code_address")].
Proof.
intros Op M At Here No.
destruct(YgT5 op Op)as(Closed&Scan).
pose proof(YaT _ _ Closed _ _ _ _(proj1 M)Scan At)as E.
unfold YgT4 in E;rewrite(Y8G _ _ _ Here eq_refl),No in E.
destruct(wmark(strlit "code_address")site)eqn:Hit;[|discriminate E].
apply YgBY in Hit;subst site;destruct Here as(_& <-);split;reflexivity.
Qed.
End QbY7.

Module QTC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCx QbXv QbXq QbXz QbY1 QNC QbXs QbXt QbXu QSF QbY6 QbXo Qx2 QbY7 Qar QT Qk4 Qpa QU Qkd QYd Qd3 QtM Qet QZ Qap QbU QbGy QaF Qf5 QbM QaC QaU QgF QpW Qsz QdH Qk3 QQ QbP QsJ Qab Qao QJ Qac Qag Qbz Qk5 Qadj QN QG QAh Qam QEw Q9G QbRI QajH Qav QaJ Qbq.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywe s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition Yu0 ev x:=Data x/\YjM x bs pl rows n bo arr tx log builder msg fence first ev.
Definition Yuz ev rec a x:=(Ykx s x bs tx msg fence first ev rec a/\Yu0 ev x) /\Yad x ev/\Y8 x.
Definition YE1(en:S)ev:=exists addr,Ya en(strlit "addr")addr/\
YwZ en(Yaa(memory en)ev 168)addr.

Lemma YJB(x en:S)ev rec:
Yl en=Yl x ->Y8 x ->Y0X x ev rec ->
YjM x bs pl rows n bo arr tx log builder msg fence first ev ->
YfR en ev rec ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros E Ga Sx Root.
assert(Ar:child_arena x rec).
{ destruct Sx as((_&_&_&b&sp&c&fp&top&_&_&_&_&_&_&_&T&Fp&Low&Ord&_) &
(b1&c1&t1&_&_&T1&Tr&_) &_).
rewrite T in T1;injection T1 as<-;exists fp,top;auto. }
apply(YnL x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)E)(f_equal memaddrs E)(f_equal be E)).
refine(conj Ga(conj Ar(conj(proj1 Sx)(conj _ Root)))).
destruct Root as(aa&ak&_&_&Links);exact Links.
Qed.

Lemma Y59(x:S)ev ls:
YH ev ->Y8 x ->
Ya(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w ->
YE1(set_locals ls(dec_clock x))ev.
Proof.
intros(Floor&Roof&_)(hp&fp&top& (Hp&_) &_)Addr.
exists(ev+n2w 240)%w;split;[exact Addr|exists hp;split;[exact Hp|right]].
change(scratchStart<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof.
change(scratchStart<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=18446744073709551616).
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma Y34(x z:S)ev rec a args p ls rt r:
mapped x ->YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yuz ev rec a x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
YE1(set_locals ls(dec_clock x))ev ->Yuz ev rec a z.
Proof.
intros M Fr Gap Clear Before After((Watch&DataX&Root) &Bf&Ga)Enter Body Fl(addr&Arg&Rel).
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y18 en z ex(proj1 M)Body). }
pose proof(proj1(proj2 Watch))as Sx.
pose proof(YJB x en ev rec eq_refl Ga Sx Root)as Setup.
assert(Supported:YdGI en ev)by(right;right;exists addr;auto).
destruct(YdGJ en z ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Fr Fr M Setup Supported Body)
as(Arena&_&_&_&Linked).
assert(I:LiveAt ev rec a en).
{ split;[exact(watch_frame s x en _ _ _ _ _ _ _ _ eq_refl Watch)|].
destruct DataX as(R&C);split.
- intros L Input;exact(YGQ x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(YBI x en eq_refl)(R L Input)).
- intros w q k Input;exact(YGP x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(YBI x en eq_refl)(C w q k Input)). }
destruct(YgT3 s bs pl rows n bo arr tx log buf address msg fence first lo en z ev rec a addr rv
Fr Gap(proj1(proj2(proj2 Clear)))M Setup Rel Arg Body Before After I)as(W&D).
refine(conj(conj W(conj D Linked))(conj _ Arena)).
exact(YdeD en z ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Fr Fr M Setup Supported Body Bf).
Qed.

Definition YgT7(start d:S)op:Prop:=
exists f0 h ev rec a site f args x p ls rt val z,
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) /\
Yh(Yaz op)=Yh f0/\
reached QG.entry_call start(Yh f0)h/\reached YA d(Yh f0)h/\
Yl h=Yl s/\
YF s ev/\YH ev/\w2n rec+104<=w2n ev/\
Yex ev rec a/\YeC ev rec a/\cellP s ev rec a(memory s a) /\
(f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of") /\YN site f args/\
reached(YdK(Yh f0))h site x/\Yuz ev rec a x/\
QJ.entry_call x f args p ls rt/\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
(f=strlit "warm_address" ->~YE1(set_locals ls(dec_clock x))ev) /\
(f=strlit "warm_address" ->site=delegated_warm/\args=[Var Local(strlit "code_address")]) /\~Yuz ev rec a z.

Lemma YgT8 start d op ev root stack rec tail l kb:
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped start ->Yad s ev ->Y8 s ->mapped s ->Yl d=Yl s ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YjM s bs pl rows n bo arr tx log builder msg fence first ev ->
forall h f0 pre r,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
Yh(Yaz op)=Yh f0 ->
reached QG.entry_call start(Yh f0)h ->reached YA d(Yh f0)h ->
Yl h=Yl s ->evaluate(YdK(Yh f0),h)=(r,pre) ->YaW r ->
~YCL s pre ev bs pl rows n bo arr tx log buf address msg fence first lo ->
YgT7 start d op.
Proof.
intros Before After M0 Buffer Arena M D N X(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Live)Init
h f0 pre r Kind Fn Hit LocalHit H Run Flow Bad.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact M).
pose proof(proj1(proj1 X))as(Ev&_).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YGQ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YGP x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,Yo2 x z ev ->Yu0 ev x ->Yu0 ev z).
{ intros x z(Heap&Slots&_) (DataX&aa&ak&Linked).
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YyL x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
apply NNPP;intro None0;apply Bad.
assert(Every:forall u a,YH ev ->w2n u+104<=w2n ev ->Yex ev u a ->
YeC ev u a ->cellP s ev u a(memory s a) ->LiveAt ev u a pre).
{ intros u a Fr Gap Cls Hand Cell.
enough(Yuz ev u a pre)as((Wa&Da&_) &_)by exact(conj Wa Da).
refine(YgSP s bs tx msg fence first ev u a Fr Gap Cls Hand(Yu0 ev)Move h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here x p ls rt v z Visit I0 Enter Body Good.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgI Yg6 _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as(J&Bf&Ga);split.
- destruct(YWF start x z s ev u bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
exact(conj Wa(conj Da Links)).
- exact(proj2(YFm start x z x site' ev u args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of").
{ apply Ymc in Name;cbn in Name;intuition congruence. }
apply NNPP;intro Lost;apply None0.
assert(Cold:f=strlit "warm_address" ->~YE1(set_locals ls(dec_clock x))ev).
{ intros ->Key;apply Lost.
exact(Y34 x z ev u a args p ls rt v(path_mapped _ _ _ _ Mh Visit)Fr Gap Cls Before After I0 Enter Body Good Key). }
assert(Site:f=strlit "warm_address" ->site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ intros ->.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\Yh5 opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode&Op&Fn0);rewrite<-Fn0 in Visit.
refine(YgT6 opcode h x site args Op Mh Visit Here _).
destruct(wmark(YgJ opcode)site)eqn:Mk;[|reflexivity].
exfalso;apply(Cold eq_refl);apply(Y59 x ev ls Fr(proj2(proj2 I0))).
exact(YgSa opcode h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(YJB s h ev rec H Arena(proj1 X)Init)site x args p ls rt Visit Here Mk Enter). }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct Enter as(vs&_&Found&_).
destruct Fns as[->|Other].
- assert(Fw:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fw Found)as ->.
exact(Y18(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
- rewrite(proj1 Mx)in Found.
exact(YffQ _ Other vs p ls rt Found(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
exists f0,h,ev,u,a,site,f,args,x,p,ls,rt,val,z.
repeat first[assumption|split].
- split.
2:{ exact(proj2(rjbL_data s s h ev u(f_equal(@Yy _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[apply(Refund s h(YBI s h H));split;auto|].
exact(YNR s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init). }
split;[intros u a Fr Gap Cls Hand Cell;exact(proj1(Every u a Fr Gap Cls Hand Cell))|].
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct(proj1 Prefix)as(hp&Hp&_&Hi&_).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(High:scratchStart<=w2n(ev+n2w 88)%w).
{ change(scratchStart<=w2n ev)in Pf;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Own:Yec s ev(ev+n2w 88)%w).
{ destruct(proj1(proj1(proj2 X)))as(tab&keys&nodes&ord&max&size&stride&Name&_).
left;exists tab;split;[exact Name|now left]. }
destruct(Y5X s root stack ev rec tail l hp _ N X Hp Hi Own High)as(Cls&_&Cell).
destruct(YEg s root stack ev rec tail l hp N X Hp Hi _ Own High)as(_&Hand&_).
exact(proj2(Every rec _ Fr Gap Cls Hand Cell)).
Qed.

Lemma YgT9 start d y op ev root stack rec tail l kb:
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped start ->Yad s ev ->Y8 s ->mapped s ->Yl d=Yl s ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YjM s bs pl rows n bo arr tx log builder msg fence first ev ->
YgSo start d y op(fun pre e=>~YCL s pre e bs pl rows n bo arr tx log buf address msg fence first lo) ->
YgT7 start d op.
Proof.
intros Before After M0 Buffer Arena M D N X Layout Init Loss.
destruct(YgSq _ _ _ _ _ Loss)as(h&f0&e&pre&r&Kind&Fn& (Hit&LocalHit) &Entry&E&Run&Flow&Bad).
assert(H:Yl h=Yl s)by(rewrite Entry;exact D).
pose proof(proj1(proj1 X))as(Ev&_).
unfold YF in E;rewrite(f_equal globals D:globals d=globals s)in E.
assert(e=ev)by(unfold YF in Ev;rewrite Ev in E;now injection E);subst e.
exact(YgT8 start d op ev root stack rec tail l kb Before After M0 Buffer Arena M D N X Layout Init
h f0 pre r Kind Fn Hit LocalHit H Run Flow Bad).
Qed.
End Loss.
End QTC.

Module QbY8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA Qtz QY QjI QT QU QZ QQ Qb9 Qoh Qbj QaI QN Qaq Qas Qnw QaQ Qad Qee Qbt QlF QaW QeP QzR Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Local Abbreviation getcode:=(Yh guestFn_get_code).
Lemma YgTA {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
YbY s tx ->Yga s tx ->Yj s msg 152=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yj t msg 32=Yj s msg 32/\
(forall a,scratchStart<=w2n a ->memory t a=memory s a) /\
YbY t tx/\Yga t tx.
Proof.
intros Tables Order(St&Cr)Field M T K V Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
inversion Warm as[|rw r tail siblings Bind Rest];subst.
destruct Bind as((_&Cell) &_);change(Yj s msg 152=Word(Yx r))in Cell;rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++r::siblings))by(apply in_or_app;right;cbn;auto).
destruct(proj1 Group r Ir)as(Ready&Away).
destruct(YoS s t hp ret M H Al Lim Run)as(_&stop&Hp&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Ykj s t hp r key value ret Ready H Lim M T K V Run)as W.
assert(Record:forall base len off,YS bs pl rows n bo arr tx log builder fence first base len ->off+8<=len ->Yj t base off=Yj s base off).
{ intros base len off Own Fit;destruct(Bounds base len Own)as(L&Le&End);unfold Yj.
apply(W base len _ L Le End(proj1(Yfg _ _)Away base len Own));unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
{ assert(Own:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;split;reflexivity).
destruct(Bounds _ _ Own)as(L&Le&End).
unfold Yj;apply(W _ _ _ L Le End(proj1(Yfg _ _)Away _ _ Own)).
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exact(YK2 s t hp r key value ret Ready H Lim M T K V Run)|].
assert(Fit:forall spec,List.In spec tx_rows ->record_offset spec+8<=72).
{ cbn[tx_rows List.In];intros spec[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate. }
assert(Cells:forall spec,List.In spec tx_rows ->Yj t tx(record_offset spec)=Yj s tx(record_offset spec)).
{ intros spec In;apply(Record tx 72);[left;right;auto|exact(Fit spec In)]. }
split;[exact(YhD s t tx Order Cells)|].
assert(Keep:forall spec,List.In spec tx_rows ->YfW s tx spec ->YfW t tx spec).
{ intros spec Member(cap&q&P&Slot&Row).
unfold Yo in P,H;rewrite H in P;injection P as<-.
exists stop,q;split;[exact Hp|split;[rewrite Cells by exact Member;exact Slot|]].
apply(Yqr t hp stop q(proj1 Span)).
apply(Yep s t hp q Row Dom Byte).
intros b len a Seg C.
destruct(Ybl s tx tx_rows fresh spec Tx Member)as(p&actual&z&Eq& ((_&Sc) &_&_)).
assert(I:List.In actual(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(q=actual)by(apply(Ya7 s hp hp q actual(proj1 Row)(proj1(proj1 Group actual(in_or_app _ _ _(or_introl I)))));congruence).
subst actual;rename I into Iq;clear Eq.
assert(Ne:Yx r<>Yx q).
{ rewrite map_app in ND;cbn[map]in ND;intro Eq;apply(List.NoDup_remove_2(map Yx(old++fresh))(map Yx siblings)(Yx r)ND);apply in_or_app;left;rewrite Eq;apply in_map;exact Iq. }
pose proof Row as((Base&Wi&Str&Rep) &_);destruct(YcA s hp _ _ _ _ Rep Base Str b len Seg)as(L&N&End).
exact(W b len a L N End(proj1(Yfg _ _)(proj2 Group r q Ir(in_or_app _ _ _(or_introl Iq))Ne)b len Seg)C).
}
split;[refine(Keep _ _ St)|refine(Keep _ _ Cr)];cbn[tx_rows List.In];auto 10.
Qed.
End QbY8.

Module Q7U.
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
Import QVB Q9v QaB QQ6 QbY8 Qtz Qar QY QT QU QDr QcA Qap QaH Qr2 Qk3 Qyr QQ QgD Qbn QJ QeI Qgr Qac Qag Qbz Qbo QaI QN Qaz QaQ Qc0 QhR Qee Qam QlF Qajw QWc.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.

Lemma remaining_frame {F}(s t:state 64 F)tx:Yl t=Yl s ->
Yga s tx ->Yga t tx.
Proof.
intros E(A&B);split;[eapply YA6;[| | |exact A]|eapply YA6;[| | |exact B]];
first[exact(f_equal(@Yy F)E)|exact(f_equal(@memaddrs 64 F)E)|exact(f_equal(@be 64 F)E)].
Qed.

Lemma YgTB {F}(s t:state 64 F)child tab addr ret bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yan s child 168 tab ->Yj s msg 152=Word tab ->
YjZ bs pl rows n bo arr tx log buf msg fence first s ->Ya s(strlit "addr")addr ->
Yam t bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
Yj t msg 32=Yj s msg 32/\
(forall a,scratchStart<=w2n a ->memory t a=memory s a) /\
YjZ bs pl rows n bo arr tx log buf msg fence first t.
Proof.
intros builder M Ev(D&Slot)Field0(((Rs&Cache&Idx) &Order) &Floor&Links)Addr Rt Run.
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaD warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Yc1 s mid None _ _ Write)as(pc&l&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Ygk 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeI s child 168 tab Ev D Slot)in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Read;[|discriminate];injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Tables:Yam en bs pl rows n bo arr tx log builder msg fence first)by(exact(Ycl s en bs pl rows n bo arr tx log builder msg fence first eq_refl Rs)).
assert(Field:Yj en msg 152=Word tab)by exact Field0.
unfold Ya in Addr;rewrite K in Addr;injection Addr as ->.
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
pose proof(Ydbl en fin bs pl rows n bo arr tx log builder msg fence first(YE bs)warm_fields(Build_record_table 152 20 24 4)tab addr(n2w 1)rv Tables(Yw8 s en _ _ Cache eq_refl eq_refl eq_refl eq_refl) (or_introl eq_refl)eq_refl Field M eq_refl eq_refl eq_refl SetCall)as Cf.
pose proof(Ydej en fin bs pl rows n bo arr tx log builder msg fence first tab addr(n2w 1)rv Tables(YdM s en _ _ eq_refl Idx)Field M eq_refl eq_refl eq_refl SetCall)as Ifin.
pose proof(YdfQ en fin bs pl rows n bo arr tx log builder msg fence first tab addr(n2w 1)rv Tables Order Field M eq_refl eq_refl eq_refl SetCall)as Ofin.
destruct(YgTA en fin bs pl rows n bo arr tx log builder msg fence first tab addr(n2w 1)rv
Tables Floor(remaining_frame s en tx eq_refl Links)Field M eq_refl eq_refl eq_refl SetCall)as(Msg32&High&FloorF&LinksF).
split;[unfold Yj;rewrite(f_equal memory FrT:memory t=memory fin);exact Msg32|].
split;[intros a A;rewrite(f_equal memory FrT:memory t=memory fin);exact(High a A)|].
split.
- split.
+exact(conj Rt(conj(Yw8 fin t _ _ Cf(f_equal(@globals 64 F)FrT)(f_equal(@memaddrs 64 F)FrT)(f_equal(@be 64 F)FrT)(f_equal(@memory 64 F)FrT))(YdM fin t _ _ FrT Ifin))).
+exact(YdfK fin t bs msg(f_equal(@Yy _)FrT)Ofin).
- split;[apply(YhD fin t tx FloorF)|exact(remaining_frame fin t tx FrT LinksF)].
intros;unfold Yj;now rewrite(f_equal memory FrT:memory t=memory fin).
Qed.


Lemma YgTC {F}(x z:state 64 F)ev args p ls rt rv bs pl rows n bo arr tx log buf msg fence first addr:
let builder:=BuilderKeyBuffer buf in
mapped x ->YH ev ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
YjM x bs pl rows n bo arr tx log builder msg fence first ev ->
YjM z bs pl rows n bo arr tx log builder msg fence first ev ->
YjZ bs pl rows n bo arr tx log buf msg fence first x ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return rv),z) ->
Ya(set_locals ls(dec_clock x))(strlit "addr")addr ->
Yj z msg 32=Yj x msg 32/\
(forall a,scratchStart<=w2n a ->memory z a=memory x a) /\
YjZ bs pl rows n bo arr tx log buf msg fence first z.
Proof.
intros builder M Fr Ev(aa&ak&_&_&E&_) (aa' &ak' &Rt&_)
(Ix&Floor&Links) (vs&_&Look&_)Body Arg.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
refine(YgTB en z ev(Yaa(memory x)ev 168)addr rv bs pl rows n bo arr tx log buf msg fence first
M Ev _ _ _ Arg Rt Body).
- split;[apply(Ycf x ev 168 M Fr);[lia|reflexivity]|exact(Ybp x ev 168)].
- rewrite E;exact(Ybp x msg 152).
- exact(conj(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)
(conj Floor(remaining_frame x en tx eq_refl Links))).
Qed.
End Q7U.

Module Qxg.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbY7 QxQ QbRK QT Qpa QU QYd Qax Qap Qbr Qf5 QQ QjE QXn QFc QbRJ Qab ReachKey Qao QJ QN QAh QbRI.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Definition YeA op:=before_mark YbX(Yh(Yaz op)).
Definition YKB op:=before_mark YbX(Yot op).
Definition YgTD(op:N):N:=if op=?242 then 244 else 250.
Lemma YgTE op:(op=241 \/op=242) ->
nsuffix 8(YeA op)=Some(YKB op) /\
donly wcall wcx 8(YeA op)=true/\
scanned_to(YgJ op)8(YeA op)false=true/\
rrk_check(wmark(YgJ op))(wax(YgTD op))(fun _=>true)(fun _=>true)(YgJ op)(YKB op)=true/\
excludes_site(YgT4 op)wcx(YeA op)=true.
Proof. intros[->| ->];repeat split;vm_compute;reflexivity. Qed.

Lemma YgTF {F} op(e:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->mapped e ->YH ev ->
YfR e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
forall site x args p ls rt,reached(YeA op)e site x ->YN site(strlit "warm_address")args ->
wmark(YgJ op)site=true ->QJ.entry_call x(strlit "warm_address")args p ls rt ->
Ya(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w.
Proof.
intros Op M Fr Pe site x args p ls rt At Here Mk Enter.
destruct(YgTE op Op)as(Cut&Only&Scan&Check&_).
assert(Closed:forallb(YaG(wmark(YgJ op))(wax(YgTD op)))(functions guestAst)=true).
{ destruct Op as[->| ->];[exact(warm_closed 250(or_intror eq_refl))|exact(warm_closed 244(or_introl eq_refl))]. }
destruct(YgBd wcall wcx(YgJ op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fr Fr(or_introl eq_refl)
_ _ e x site false Cut Only M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(Y8G site _ args Here eq_refl))
as(z&Rz&Rs&Mz&Pz&Kz).
pose proof(proj2(YgBV(wmark(YgJ op))(wax(YgTD op))(fun _=>true)(fun _=>true)(YgJ op)(YKB op)z
(fun _=>True)(ev+n2w 240)%w(fun _ _ _ _=>I)(fun _ _ _ _ _ _ _ _=>I)
ltac:(unfold YdGN;intros;exact I)Closed(YKB op)Check
z site x(proj1 Mz)(reached_root _ _)I(Kz Scan)Rs Mk))as Key.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply YgBY in Mk;subst site;destruct Here as(_& <-).
exact(Y6u x _ _ _ _ _ Mx Key Enter).
Qed.

Theorem YgTG {F} op(e x:state 64 F)site args:
(op=241 \/op=242) ->mapped e ->
reached(YeA op)e site x ->YN site(strlit "warm_address")args ->
wmark(YgJ op)site=false ->
site=delegated_warm/\args=[Var Local(strlit "code_address")].
Proof.
intros Op M At Here No.
destruct(YgTE op Op)as(_&_&_&_&Scan).
assert(Closed:forallb(YaG(YgT4 op)wcx)(functions guestAst)=true).
{ destruct Op as[->| ->];[exact(proj1(YgT5 250(or_intror eq_refl)))|exact(proj1(YgT5 244(or_introl eq_refl)))]. }
pose proof(YaT _ _ Closed _ _ _ _(proj1 M)Scan At)as E.
unfold YgT4 in E;rewrite(Y8G _ _ _ Here eq_refl),No in E.
destruct(wmark(strlit "code_address")site)eqn:Hit;[|discriminate E].
apply YgBY in Hit;subst site;destruct Here as(_& <-);split;reflexivity.
Qed.
End Qxg.

Module QbY9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl QwP QjA QkP QbVy QbMR QbN6 QGb Qjg QD6 QbVA QbV5 QbXj QDI Qar QT QU Qb3 QbHN Qan QrP Qaj QO4 QOs QaC QgL Qr2 QQ QbT Qa8 Qab Qai QJ Qcd QeI Qgr Qac Qaa QaI QN QG Qaz Qam Qag QbXl QbXn Qee Qtz.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Theorem YgTH input ctxt s0 k sys ex ef v lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock ef ->w2n YG<=w2n bs ->
w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
Yay ex ev rec ->
Yam ex bs pl rows n bo arr tx log builder msg fence first ->YfO ex tx(YE bs) ->YbW ex bs tx ->
Yaj bs tx ->Ya ex(strlit "addr")target ->Yd5 ex bs tx target ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
(YbY ex tx ->Yga ex tx ->YgSB ex ef tx msg) /\
YeP ex ef bs tx msg fence first/\
(forall floor kbuf address lo items,
Ybw ex bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->
Ybw ef bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items) /\
(forall ws row kb,Ya9 start ws ->
YbF ex ws row kb bs pl rows n bo arr tx log builder msg fence first ->
YbF ef ws row kb bs pl rows n bo arr tx log builder msg fence first).
Proof.
intros D start Sys Visit U P Time Sponge Gap After Prefix RM C Idx Order Addr Mode Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(Qaa.Yn _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yh0 _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Idxen:YbW en bs tx)by exact(YdM ex en _ _ eq_refl Idx).
assert(Key:Yd5 en bs tx target).
{ destruct Mode as[H|(A&B)];[now left|right].
exact(conj(YJY true ex en tx target eq_refl A)(YDD ex en bs target eq_refl B)). }
destruct(YfZ en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
destruct(Y9v input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(Yi3 ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yam u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:YfO u1 tx(YE bs))by exact(Yi3 z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yh0 _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yam en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:YfO en2 tx(YE bs))by exact(Yi3 u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YOh input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
assert(Finish:Yl ef=Yl z2)by(rewrite Ft1,Ft2,Final;reflexivity).
split.
{ intros Fields Links.
destruct(YgSL input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)Sponge target Kp Kb Kaddr RMen)
as(_&Paid).
destruct(YgSC ex ex en tx msg(conj eq_refl(conj Fields Links))eq_refl eq_refl eq_refl)as(_&Oe&Le).
destruct(YgSC en z en2 tx msg(Paid Oe Le)eq_refl eq_refl eq_refl)as(W&O2&L2').
destruct(YgSD en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 C2
(proj1 Order)Gap After Me2 Sk Body2 O2 L2')as(V&Rest).
exact(YgSC ex z2 ef tx msg(conj(eq_trans V W)Rest)
(f_equal(@Yy HostMemory.HostMemory)Finish)(f_equal(@memaddrs 64 _)Finish)(f_equal(@be 64 _)Finish)). }
split.
- apply(Yuy ex z2 ef bs tx msg fence first Finish).
pose proof(proj1(Y6y input ctxt s0 k en z v1 lower ev rec bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)
(Yer ex en ev rec eq_refl Prefix)RMen Sponge target Kp Kb Kaddr))as CacheZ.
assert(R0:YeP ex ex bs tx msg fence first)by(intros owns R;exists owns;auto).
pose proof(Yp1 ex en z _ _ _ _ _(Yuy ex ex en _ _ _ _ _ eq_refl R0)CacheZ)as PostZ.
pose proof(YgRJ en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2
C2(proj1 Order)Gap After Me2 Sk Body2)as Keep.
pose proof(Yp1 ex en2 z2 _ _ _ _ _(Yuy ex z en2 _ _ _ _ _ eq_refl PostZ)Keep)as Cache2.
exact Cache2.
- split.
+intros floor kbuf address lo items Rows.
apply(YcN z2 ef bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Finish).
pose proof(YgLm input ctxt s0 k en z v1 lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items D
(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)Sponge Before After target Kp Kb Kaddr
(YcN ex en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl Rows))as CacheZ.
pose proof(get_code_rows en2 z2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items v2(YcN z en2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl CacheZ)
C2(proj1 Order)Gap After Me2 Sk Body2)as Cache2.
exact Cache2.
+intros ws row kb Work Cache.
apply(YcK z2 ef ws row kb bs pl rows n bo arr tx log builder msg fence first Finish).
assert(Get:reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_account)en).
{ eapply Qaa.Yn;[exact Visit|rewrite Sh;exact In]. }
pose proof(Yfwx input ctxt s0 k sys en z v1 lower ws row kb bs pl rows n bo arr tx log builder msg fence first D Sys Get U P Body ltac:(lia)Work Sponge target Kp Kb Kaddr
(YcK ex en ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache))as CacheZ.
pose proof(YfyU en2 z2 ws row kb bs pl rows n bo arr tx log builder msg fence first v2(YcK z en2 ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl CacheZ)
C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Cache2.
exact Cache2.
Qed.
End QbY9.

Module QbYA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkP QCx QfJ QTC QbY9 QbY5 Qx2 Qar QT Qah QU Qfb Qaj9 QQ4 Qan Qap Qaj QaC QgL QQ Qa8 Qfv Qab Qai QJ QaV Qaa QN QbGM QbGR QG Qaz QbXl Qtz Qee Qmw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Theorem YgTI input ctxt s0 k sys ex ef v lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=Yuz o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
let Ix:=fun x=>Yet x bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->
w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yaj bs tx ->Ya ex(strlit "addr")target ->Yd5 ex bs tx target ->
C ex ->Ix ex ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
C ef/\Ix ef/\Ypg ex ef ev/\
(YbY ex tx ->Yga ex tx ->YgSB ex ef tx msg).
Proof.
intros D start main builder C Ix Sys Visit U P Time Sponge Gap After Fr Fit Clear Layout Order Addr Mode
(((Reg&Cell) & (Rows&Cache) &Links) &Bf&Ga) (Idx&Handles)Run.
pose proof(YJB bs pl rows n bo arr tx log buf msg fence first ex ex ev rec eq_refl Ga(proj1 Cell)Links)as Setup.
destruct(Yfek input ctxt s0 k sys sys ex ef target v ev rec ev lower bs pl rows n bo arr tx log builder msg fence first
D Sys(reached_root _ _)Visit U P Time Sponge Idx Order Addr Mode Fr Fr(N.le_refl _)Setup Handles Run)
as((Gf&_&_&_&Lf) &Hf&B).
pose proof(YaO _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
pose proof Idx as(RM&Code&Read).
destruct(YgTH input ctxt s0 k sys ex ef v lower ev rec bs pl rows n bo arr tx log builder msg fence first target
D Sys Visit U P ltac:(lia)Sponge Gap After(proj1 Cell)RM Code Read Order Addr Mode Run)as(Paid&R&F&K).
split.
2:{ split.
- exact(conj(Yddf input ctxt s0 k sys ex ef lower target v bs pl rows n bo arr tx log builder msg fence first
D Sys Visit U P Time Sponge Idx Order Addr Mode Run)Hf).
- split;[|exact Paid].
pose proof(proj1(proj2(proj1 Cell)))as(base&cap&top&_&_&Sp&Le&_).
pose proof(YcD ex ev rec(proj1 Cell))as Low.
intros q Bound;exact(Yfef input ctxt s0 k sys sys ex ef target v q top lower bs pl rows n bo arr tx log builder msg fence first
D Sys(reached_root _ _)Visit U P Time Sponge Idx Order Addr Mode Sp ltac:(lia)ltac:(lia)Run). }
split;[|exact(conj(B Bf)Gf)].
split.
- split;[exact(Yp1 o ex ef _ _ _ _ _ Reg R)|].
pose proof(proj1(proj2(proj1 Cell)))as(base&cap&top&_&_&Sp&Le&_).
pose proof(YcD ex ev rec(proj1 Cell))as Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
refine(YgT1 ex ef ev rec a _ Fr Fit(proj1(proj2(proj2 Clear)))Cell _ _).
+intros key In;destruct(classic(key=strlit "scratch_ptr"))as[->|Ne].
*rewrite Sp;exact(Yde1 ex ef top v M Sp Run).
*assert(I:List.In key live_keys)by(cbn in In|-*;intuition congruence).
pose proof((proj1(forallb_forall _ _))ext_live_keys key I)as Checks.
apply andb_true_iff in Checks as[Closed Check];exact(Yap _ _ Closed(_,ex)(proj1 M)Check _ _ Run).
+intros q Bound;exact(Yfef input ctxt s0 k sys sys ex ef target v q top lower bs pl rows n bo arr tx log builder msg fence first
D Sys(reached_root _ _)Visit U P Time Sponge Idx Order Addr Mode Sp ltac:(lia)ltac:(lia)Run).
- split;[|exact Lf];split.
+intros L I;exact(F _ _ _ _ _(Rows L I)).
+intros ws item key I.
destruct Layout as(w&row&L&Work&_&_&_&Original&_).
destruct(live_cache_unique o w row ws item(proj1 Original)(proj1 I))as(-> & ->).
exact(K _ _ _ Work(Cache _ _ _ I)).
Qed.
End QbYA.

Module Q6e.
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
Import Qado Qbg QaB QU QEs Qbf QQ Qaw Qab QJ Qac Qag QN Qad Qbp QeJ Qav Qae.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Local Opaque evaluate Yi guestAst.

Definition fresh_step {F}(x y:state 64 F):=
exists hp stop,table_heap_frame x y hp stop/\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) /\
(forall q,scratchStart<=w2n q ->memory y q=memory x q).

Lemma YgTJ {F}(s t:state 64 F)name src rest ret:
mapped s ->Y8 s ->evaluate(alloc_copy_twenty name src rest,s)=(Some(panSem.Return ret),t) ->
exists u last,fresh_step s u/\reached(alloc_copy_twenty name src rest)s rest u/\
evaluate(rest,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last.
Proof.
intros M Live Run;pose proof Live as(hp&fp&top& (Ptr&_) &Ord).
pose proof Ord as(_&Ceiling&_&_&_&Al&_).
pose proof(reached_root(alloc_copy_twenty name src rest)s)as Site;unfold alloc_copy_twenty in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&Args&Look&Alloc&Body&Exit).
pose proof(YSi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Alloc)as At.
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdT en z(n2w 24)val(proj1 M)eq_refl Alloc)as(p&H&Room&Limit& -> &Mem&Gl)end.
change(Yo s p)in H;unfold Yo in H;rewrite Ptr in H;injection H as<-.
specialize(Room Ceiling);change(w2n hp+24<=w2n(Yab hp(n2w 24)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(before:=st)in*end.
destruct(YaD(copy_twenty name src)rest before last ret eq_refl Body)as(u&Copy&Tail).
assert(Mb:mapped before)by exact(YQ _ _ _ _ Alloc M).
assert(K:Ya before name hp)by apply YaS.
destruct(copy_twenty_frame before u name src hp Mb K ltac:(pose proof(w2n_lt(Yab hp(n2w 24)));lia)Copy)as(Names&Globals&Kept).
set(stop:=Yab hp(n2w 24))in*.
assert(BG:globals u=globals s|+(strlit "heap_ptr",ValWord stop))by exact(eq_trans Globals Gl).
assert(S:Yo u stop)by(unfold Yo;rewrite BG,FLOOKUP_UPDATE;reflexivity).
assert(Keys:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite BG,FLOOKUP_UPDATE;destruct(decide _);congruence. }
pose proof(evaluate_invariants _ _ _ _ Alloc)as(D1&_&B1&_);pose proof(evaluate_invariants _ _ _ _ Copy)as(D2&_&B2&_).
exists u,last;split.
2:{ split;[eapply reached_child;[exact At|apply seq_right_run;exact Copy]|split;[exact Tail|now rewrite Exit]]. }
exists hp,stop;split.
- constructor.
+exact Ptr.
+exact S.
+unfold stop,Yab;apply aligned_align.
+lia.
+apply Keys;discriminate.
+apply Keys;discriminate.
+exact(eq_trans D2 D1).
+exact(eq_trans B2 B1).
+intros q B;rewrite(Kept q)by(left;exact B);exact(f_equal(fun m=>m q)Mem).
- split;[exact Keys|].
intros q B;rewrite(Kept q)by(right;change(w2n stop<=scratchStart)in Limit;lia);exact(f_equal(fun m=>m q)Mem).
Qed.

 
Lemma Y1A {F}(s t:state 64 F)ret(P:state 64 F->Prop):
mapped s ->evaluate(YiM,s)=(Some(panSem.Return ret),t) ->
(forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall x,P x ->Y8 x) ->(forall x y,fresh_step x y ->P x ->P y) ->
(forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->P z) ->P t.
Proof.
intros M Run Keep Arena Fresh Code.
assert(Same:forall x y:state 64 F,Yl y=Yl x ->P x ->P y).
{ intros x y E;exact(Keep x y(f_equal(@Yy _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)). }
assert(Read:forall p x y r,mapped x ->P x ->arithmetic_read_only(arithmetic_reader 12)p=true ->evaluate(p,x)=(r,y) ->P y).
{ intros p x y r Mx Px Check E. pose proof(Ydk _(YbQ 12)p Check x y r(proj1 Mx)E)as G.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);exact(Keep x y G D B Px). }
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]YdGV,s)=(Some(panSem.Return ret),t))in Run.
pose proof(Yao4 _ _ _ _ _ _ _ _ Run)as Tick.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&Args&Look&Call&Tail&Exit).
assert(Pz:P z)by(eapply(Code b ls rt val);[exists vs;auto|exact Call]).
apply(Same last t);[now rewrite Exit|].
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
assert(Mm:mapped mid)by exact(YQ _ _ _ _ Call M).
change(evaluate(DecCall(strlit "v")One(strlit "is_valid_delegation")[RField 0(Var Local(strlit "code"));RField 1(Var Local(strlit "code"))]YdGW,mid)=(Some(panSem.Return ret),last))in Tail.
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(ws&pc&l&ty&v&y&fin&A&L&Validate&Decision&End).
rewrite(proj1 Mm)in L.
pose proof(YbQ 12 _(proj1 delegation_readers)ws pc l ty L(set_locals l(dec_clock mid))y _(proj1 Mm)Validate)as Ec.
destruct(evaluate_invariants _ _ _ _ Validate)as(D&_&B&_).
assert(Py:P y)by(exact(Keep mid y Ec D B(Same z mid eq_refl Pz))).
apply(Same fin last);[now rewrite End|].
lazymatch type of Decision with evaluate(_,?st)=_=>set(gate:=st)in*end.
assert(Mg:mapped gate)by exact(YQ _ _ _ _ Validate Mm).
assert(Pg:P gate)by(exact(Same y gate eq_refl Py)).
change(evaluate(Seq YRx YdGX,gate)=(Some(panSem.Return ret),fin))in Decision.
rewrite evaluate_eqn in Decision;cbn[evaluate_body]in Decision;rewrite fix_clock_evaluate in Decision.
destruct(evaluate(YRx,gate))as[[r|]after]eqn:Guard in Decision.
- injection Decision as -> <-;exact(Read YRx gate after _ Mg Pg(proj1(proj2 delegation_readers))Guard).
- pose proof(Read YRx gate after _ Mg Pg(proj1(proj2 delegation_readers))Guard)as Pa.
assert(Ma:mapped after)by exact(YQ _ _ _ _ Guard Mg).
rewrite cost_buffer_shape in Decision.
destruct(YgTJ after fin(strlit "da")YdGZ YdGY ret Ma(Arena _ Pa)Decision)
as(u&out&Step&R&Q&Eq).
apply(Same out fin Eq);exact(Read YdGY u out _(path_mapped _ _ _ _ Ma R) (Fresh _ _ Step Pa) (proj2(proj2 delegation_readers))Q).
Qed.
End Q6e.

Module QbYB.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkP QcM QCx Q6e QTC QbY5 QDI Qar QT QYd QEs Qd3 Qfb QZ Qap Qadm QaF Qf5 QaC QgF Qd5 QQ QwZ Qab Qao QJ Qac Qag Qk5 QN Qaq QG Qd8 Qad Qam QaJ.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation C:=(Yuz s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma YgTK ev rec a(x y:S):
YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
fresh_step x y ->C ev rec a x ->C ev rec a y.
Proof.
intros Fr Gap Clear Before After(hp&stop&Frame&Keys&Hi) (((Regions&Cell) & (Rows&Cache) &Links) &Bf&Ga).
pose proof(YJB bs pl rows n bo arr tx log buf msg fence first x x ev rec eq_refl Ga(proj1 Cell)Links)as Setup.
destruct(YdGR x y ev rec ev bs pl rows n bo arr tx log builder msg fence first hp stop Fr Fr Frame Keys Hi Setup)
as(Gy&_&_&_&Ly).
split.
2:{ split;[|exact Gy];apply(YiL x y ev);[apply Keys;discriminate| |exact Bf].
intros i I;apply Hi;pose proof Fr as(Floor&Roof&_).
change(scratchStart<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof;unfold YmJ in I.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- split.
+refine(Yp1 s x y _ _ _ _ _ Regions _).
intros owns O;exists owns;split;[exact(Yti x y _ _ _ _ _ _ _ _ O Frame)|auto].
+pose proof(YcD x ev rec(proj1 Cell))as Low.
refine(YgT1 x y ev rec a _ Fr Gap(proj1(proj2(proj2 Clear)))Cell _ _).
*intros k I;apply Keys;cbn in I;intuition congruence.
*intros;apply Hi;lia.
- split;[|exact Ly];split.
+intros L I;refine(Yww x y hp stop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(Rows L I)Frame _ Before After).
intros k[<-|[<-|[<-|[]]]];apply Keys;discriminate.
+intros ws item kb I;pose proof(Cache ws item kb I)as C0.
destruct Frame as[H Ptr Al Bounds _ _ D B Keep].
pose proof C0 as((h&H0&_&_&Low&Ready) &Apart&KeyBuf&top&old&fresh&warm&Layout&Sep).
pose proof Layout as(Ht&_&_&BT&TF&FM&MF&FH&_).
unfold Yo in H,H0,Ht;rewrite H in H0,Ht;injection H0 as<-;injection Ht as<-.
split.
*exists stop;refine(conj Ptr(conj Al(conj(proj2 Bounds)(conj Low _)))).
refine(Yis x y hp stop ws item Ready(proj1 Bounds) (Keys(strlit "ws")ltac:(discriminate))D B _).
intros base len q R W;apply Keep.
pose proof(YkU x hp ws item Low Ready base len R);unfold YB in W;lia.
*split;[exact Apart|split;[exact KeyBuf|exists stop,old,fresh,warm;split;[|exact Sep]]].
refine(YqN x y bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
Layout Ptr Al Bounds(Keys(strlit "bs")ltac:(discriminate)) (Keys(strlit "ts")ltac:(discriminate))D B _).
intros q Read;apply Keep;exact(Ys0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout q Read).
Qed.
Lemma YgTL ev rec a:
YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->C ev rec a u ->C ev rec a v.
Proof.
intros Fr Gap Cls Before After.
intros u v E D B I;apply(YgTK ev rec a u v Fr Gap Cls Before After);[|exact I].
pose proof(proj2(proj2 I))as(hp&fp&sp& (H&_) &_&Max&_&_&_&Al&_).
pose proof(f_equal fst E:memory v=memory u)as Mem.
pose proof(f_equal snd E:globals v=globals u)as G.
exists hp,hp;split.
- constructor;[exact H|unfold Yo;now rewrite G|exact Al|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|exact D|exact B|intros;now rewrite Mem].
- split;intros;[now rewrite G|now rewrite Mem].
Qed.

Lemma YgTM ev rec a(x y:S)ret:
YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped x ->evaluate(YiM,x)=(Some(panSem.Return ret),y) ->
(forall b ls rt val z,QJ.entry_call x(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->C ev rec a z) ->C ev rec a y.
Proof.
intros Fr Gap Cls Before After M Body Code.
refine(Y1A x y ret(C ev rec a)M Body _(fun u I=>proj2(proj2 I))
(fun u v=>YgTK ev rec a u v Fr Gap Cls Before After)Code).
exact(YgTL ev rec a Fr Gap Cls Before After).
Qed.
Definition YgTN(start d:S)op:Prop:=
exists f0 h ev rec a site f args x p ls rt val z,
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) /\
Yh(Yaz op)=Yh f0/\
reached QG.entry_call start(Yh f0)h/\reached YA d(Yh f0)h/\
Yl h=Yl s/\
YF s ev/\YH ev/\w2n rec+104<=w2n ev/\
Yex ev rec a/\YeC ev rec a/\cellP s ev rec a(memory s a) /\
(f=strlit "warm_address" \/f=strlit "ext_code_of") /\YN site f args/\
reached(YdK(Yh f0))h site x/\C ev rec a x/\
QJ.entry_call x f args p ls rt/\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
(f=strlit "warm_address" ->~YE1(set_locals ls(dec_clock x))ev) /\
(f=strlit "warm_address" ->site=delegated_warm/\args=[Var Local(strlit "code_address")]) /\~C ev rec a z.

Theorem YgTO start d op:
mapped s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YgT7 s bs pl rows n bo arr tx log buf address msg fence first lo start d op ->
YgTN start d op.
Proof.
intros M Before After(f0&h&ev&rec&a&site&f&args&x&p&ls&rt&val&z&
Kind&Fn&Hit&LocalHit&E&Ev&Fr&Gap&Clear&Hand&Cell&Names&Here&At&Live&Enter&Run&Cold&Site&Lost).
destruct(classic(f=strlit "calculate_delegation_cost"))as[->|Other].
2:{ assert(N:f=strlit "warm_address" \/f=strlit "ext_code_of")by tauto.
exists f0,h,ev,rec,a,site,f,args,x,p,ls,rt,val,z;repeat first[assumption|split]. }
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite E;exact M).
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiM,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(YdK(Yh f0))h YiM en).
{ eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
apply NNPP;intro None0;apply Lost.
refine(YgTM ev rec a en z val Fr Gap Clear Before After Mx Run _).
intros b l ty v y Ent Body;apply NNPP;intro Bad;apply None0.
assert(AtEn:C ev rec a en)by exact(YgTL ev rec a Fr Gap Clear Before After x en eq_refl eq_refl eq_refl Live).
exists f0,h,ev,rec,a,YiM,(strlit "ext_code_of"),[Var Local(strlit "addr")],en,b,l,ty,v,y.
assert(W:strlit "ext_code_of"=strlit "warm_address" \/strlit "ext_code_of"=strlit "ext_code_of")by(now right).
assert(Call:YN YiM(strlit "ext_code_of")[Var Local(strlit "addr")])by(split;reflexivity).
assert(NK:strlit "ext_code_of"=strlit "warm_address" ->~YE1(set_locals l(dec_clock en))ev)by discriminate.
assert(NS:strlit "ext_code_of"=strlit "warm_address" ->YiM=delegated_warm/\([Var Local(strlit "addr")]:list(exp 64))=[Var Local(strlit "code_address")])by discriminate.
repeat first[assumption|split].
Qed.
End Loss.
End QbYB.

Module QPx.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCx QSF QbXo QxQ QyK QT Qd3 QZ Qap QbU Qbr QbM QT3 QD5 Qbq QqH QbNF QQ QjE QeF Qab Q3O Qao Qbw QN Qam Qav Qbg Qb1I Qxg Qax QbRI Qbl QJ Qag Qf5.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Definition sender_site(q:prog 64):bool:=
match q with
|DecCall k _ f _ _=>bool_decide(k=strlit "sender") &&bool_decide(f=strlit "get_account")
|_=>false end.
Definition YgTP:=Eval vm_compute in grow_bad sender_site[]20.
Definition YgTQ f:=negb(Ydr YgTP f).
Example sender_closed:forallb(YaG sender_site YgTQ)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Definition YgTR(q:prog 64):bool:=
Ypt q||match q with
|DecCall _ _ _ _ tail=>if sender_site q then arithmetic_read_only(arithmetic_reader 12)tail else false
|_=>false end.
Definition YgTS f:=YNc f&&negb(bool_decide(f=strlit "get_account")).

Lemma sender_check op:(op=241 \/op=242) ->
checked_binding_spine sender_site YgTQ(YeA op)=true/\
Yj3 YgTR(effect_function YgTS 5)(YeA op)=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.
End QPx.

Module QbYC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCx QSF QbXo QxQ QyK QT Qd3 QZ Qap QbU Qbr QbM QT3 QD5 Qbq QqH QbNF QQ QjE QeF Qab Q3O Qao Qbw QN Qam Qav Qbg Qb1I Qxg Qax QbRI Qbl QJ Qag Qf5.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.
Import QPx.
Lemma sender_leaf {F} root(start:state 64 F) (P:state 64 F->Prop)q:
mapped start ->YgTR q=true ->Ypt q=false ->
(forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->P x ->P z) ->
(forall args,sender_site q=true ->YN q(strlit "get_account")args ->
YcE root start P q(strlit "get_account")args) ->
YdW root start P q.
Proof.
intros M Special No Same Writer.
unfold YgTR in Special;rewrite No in Special;cbn[orb]in Special.
destruct q;try discriminate Special.
lazymatch goal with|-YdW _ _ _(DecCall ?k ?sh ?f ?args ?p)=>
destruct(sender_site(DecCall k sh f args p))eqn:Site in Special;[|discriminate];
pose proof Site as Check;cbn[sender_site]in Check;apply andb_true_iff in Check as[_ Eq];apply bool_decide_spec in Eq;subst f;
pose proof(Writer args Site(conj eq_refl eq_refl))as Fn
end.
intros st0 r t0 At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as<- <-;contradiction].
destruct(clock st0=?0)eqn:Tick in E;[injection E as<- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
lazymatch type of A with extra.OPT_MMAP _ ?args=_=>
assert(Enter:QJ.entry_call st0(strlit "get_account")args b ls rt)by(exists vs;auto)end.
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag exn|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool eqn:Sh in E;[|injection E as<- <-;contradiction].
pose proof(Fn _ _ _ _ _ _ At Live Enter B I)as Before.
lazymatch type of E with context[evaluate(?p,?st)]=>set(en:=st)in E;destruct(evaluate(p,en))as[o z]eqn:Tail in E end.
injection E as<- <-.
pose proof(YQ _ _ _ _ B(path_mapped _ _ _ _ M At))as Mu.
pose proof(Ydk _(YbQ 12)_ Special en z o(proj1 Mu)Tail)as Data.
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&Byte&_).
apply(Same u);assumption.
- injection E as<- <-;exact(Same u(empty_locals u)eq_refl eq_refl eq_refl(Fn _ _ _ _ _ _ At Live Enter B Flow)).
Qed.
End QbYC.

Module QbYD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCx QSF QbXo QxQ QyK QT Qd3 QZ Qap QbU Qbr QbM QT3 QD5 Qbq QqH QbNF QQ QjE QeF Qab Q3O Qao Qbw QN Qam Qav QbXp QPx QbYC.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.



Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ykx o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:Yex ev rec a)
(Hand:YeC ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Yo2 x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x/\P x).


Local Abbreviation Live:=(fun x=>Q x/\Yad x ev/\Y8 x).


Theorem YgTT(e y:state 64 F)f0 r:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped e ->
(forall site f args,(Ydr YhW f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args ->
(f=strlit "get_account" ->sender_site site=true) ->
YcE(before_mark YbX(Yh f0))e Live site f args) ->
Live e ->evaluate(before_mark YbX(Yh f0),e)=(r,y) ->YaW r ->Live y.
Proof.
intros Kind M Writers.
set(extra:=fun f=>bool_decide(f=strlit "is_account_alive")||bool_decide(f=strlit "charge_state_gas")).
refine(YgSN o bs tx msg fence first ev rec a Fr Gap Clear Hand P Move e y _ YgTS extra YgTR r _ _ M _ _).
- destruct Kind as[->| ->];[exact(proj2(sender_check 241(or_introl eq_refl)))|exact(proj2(sender_check 242(or_intror eq_refl)))].
- intros f B;unfold YgTS in B;apply andb_true_iff in B as[B Ne].
unfold YNc,cc_bnd in B;unfold extra;rewrite !orb_true_iff in*.
destruct B as[[[[[H|H]|H]|H]|H]|H];try tauto.
1,2:apply bool_decide_spec in H;subst f;right;left;vm_compute;reflexivity.
+apply bool_decide_spec in H;subst f;discriminate Ne.
- intros site f args[Wr|Ext]Here.
+refine(Writers site f args(or_introl Wr)Here _);intros ->;discriminate Wr.
+unfold extra in Ext;apply orb_true_iff in Ext as[A|C].
*apply bool_decide_spec in A;subst f;refine(Writers site _ args(or_intror(or_intror eq_refl))Here _);discriminate.
*apply bool_decide_spec in C;subst f;exact(setup_state_charge o bs tx msg fence first ev rec a Fr Gap Hand P Move _ e site args M Here).
- intros q Sp No T;refine(sender_leaf _ e Live q M Sp No T _).
intros args Site Here;exact(Writers q _ args(or_intror(or_introl eq_refl))Here(fun _=>Site)).
Qed.
End Prefix.
End QbYD.

Module Q0S.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCx QbXp QbXq QQ6 QNC QbXs QbXt QbXu QTC QSF Qx2 Qar QxQ QT Qkd Qd3 Qet QZ Qap QbU Qbr QbM QaC QgF Qbq QpW QdH Qk3 QQ QbP Qe8 QsJ Qab Qao QJ Qac Qag QN QG Qav QY QbVz QbY1 Q7U Qxg Qf5 QYd QbRI QAh Qam Qaa Qai QU QgL Qa8 QbYA QbYB Qan Qaj Qyr Qaz QbXl QPx QbYD.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywe s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yuz s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu0 s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjZ bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Definition Ye4 ev u a(x:S):=
(Ykx s x bs tx msg fence first ev u a/\(Links ev x/\Tables x/\Yln s x ev msg)) /\Yad x ev/\Y8 x.

Definition YEO(en:S):Prop:=
exists target,Ya en(strlit "addr")target/\Yd5 en bs tx target.

Definition YgTU(h:S)f0 ev:Prop:=
forall u a site args x p ls rt val z,
YH ev ->w2n u+104<=w2n ev ->Yex ev u a ->
YN site(strlit "ext_code_of")args ->reached(before_mark YbX(Yh f0))h site x ->
Ye4 ev u a x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
YEO(set_locals ls(dec_clock x)) ->Ye4 ev u a z.

Lemma YNF input ctxt s0 k sys h f0 ev lower kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->
w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
Yaj bs tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YgTU h f0 ev.
Proof.
intros D start main Sys Handler U P Time Sponge KeyGap After Order Layout
rec a site args x p ls rt val z Fr Gap Clear Here At
((Wa&Lx& (Idx&O&L) &Saved) &Bf&Ga)Enter Run(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgI YbX _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
destruct(YgTI input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Sponge KeyGap After Fr Gap Clear Layout Order Addr Mode
(YgTL s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a Fr Gap Clear Before After x en eq_refl eq_refl eq_refl
(conj(conj Wa Lx)(conj Bf Ga)))
(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Idx eq_refl eq_refl eq_refl)Run)
as(((Wz&Lz) &Bg) &Iz&High&Paid).
destruct(Paid O(remaining_frame x en tx eq_refl L))as(Low&Rest).
exact(conj(conj Wz(conj Lz(conj(conj Iz Rest)(Yp8 s x z ev msg Saved(conj Low High)))))Bg).
Qed.

Definition YgTV(h:S)f0 ev:Prop:=
exists u a site f args x p ls rt val z,
YH ev/\w2n u+104<=w2n ev/\
Yex ev u a/\YeC ev u a/\cellP s ev u a(memory s a) /\
(f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/
f=strlit "get_account" \/f=strlit "is_account_alive") /\YN site f args/\
reached(before_mark YbX(Yh f0))h site x/\Ye4 ev u a x/\
QJ.entry_call x f args p ls rt/\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
(f=strlit "warm_address" ->~YE1(set_locals ls(dec_clock x))ev) /\
(f=strlit "warm_address" ->site=delegated_warm/\args=[Var Local(strlit "code_address")]) /\
(f=strlit "ext_code_of" ->~YEO(set_locals ls(dec_clock x))) /\(f=strlit "get_account" ->sender_site site=true) /\
~Ye4 ev u a z.

Lemma YgTW start h pre f0 r ev root stack rec tail l kb:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->
reached QG.entry_call start(Yh f0)h ->Yl h=Yl s ->
evaluate(before_mark YbX(Yh f0),h)=(r,pre) ->YaW r ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped start ->Yad s ev ->Y8 s ->mapped s ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YjM s bs pl rows n bo arr tx log builder msg fence first ev ->
YgTU h f0 ev ->Tables s ->~(Tables pre/\ Yln s pre ev msg/\ YCL s pre ev bs pl rows n bo arr tx log buf address msg fence first lo) ->
YgTV h f0 ev.
Proof.
intros Kind Hit H Run Flow Before After M0 Buffer Arena M N X(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Live)Init Safe Seed Bad.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact M).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YGQ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YGP x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,Yo2 x z ev ->(Links ev x/\Tables x/\Yln s x ev msg) ->(Links ev z/\Tables z/\Yln s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yp8 s x z ev msg Saved(YPR x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yxn _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YyL x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
apply NNPP;intro None0;apply Bad.
assert(Every:forall u a,YH ev ->w2n u+104<=w2n ev ->Yex ev u a ->
YeC ev u a ->cellP s ev u a(memory s a) ->Ye4 ev u a pre).
{ intros u a Fr Gap Cls Hand Cell.
refine(YgTT s bs tx msg fence first ev u a Fr Gap Cls Hand(fun x=>Links ev x/\Tables x/\Yln s x ev msg)Move h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here Sender x p ls rt v z Visit I0 Enter Body Good.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgI YbX _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;split.
- destruct(YWF start x z s ev u bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y3t _ _ _ _ _ _ _ _ _ _ _ _ start x z ev u site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(Yp8 s x z ev msg Saved(conj Low High))).
- exact(proj2(YFm start x z x site' ev u args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/f=strlit "is_account_alive").
{ destruct Name as[Name|Name];[apply Ymc in Name;cbn in Name|];intuition congruence. }
apply NNPP;intro Lost;apply None0.
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeH f=true)by(destruct Fns as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
exact(Yjw(p,set_locals ls(dec_clock x))(proj1 Mx)(YrU x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
assert(Cold:f=strlit "warm_address" ->~YE1(set_locals ls(dec_clock x))ev).
{ intros ->Key;apply Lost.
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct(Y34 s bs pl rows n bo arr tx log buf address msg fence first lo x z ev u a args p ls rt _ Mx Fr Gap Cls Before After
(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
destruct Key as(addr&Arg&_).
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
destruct(YgTC x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
refine(conj TableZ(Yp8 s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia. }
assert(Site:f=strlit "warm_address" ->site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ intros ->.
assert(Handler:exists op,(op=241 \/op=242) /\Yaz op=f0).
{ destruct Kind as[->| ->];[exists 241;split;[now left|reflexivity]|exists 242;split;[now right|reflexivity]]. }
destruct Handler as(op&Op&Fn);rewrite<-Fn in Visit.
refine(YgTG op h x site args Op Mh Visit Here _).
destruct(wmark(YgJ op)site)eqn:Mk;[|reflexivity].
exfalso;apply(Cold eq_refl);apply(Y59 x ev ls Fr(proj2(proj2 I0))).
exact(YgTF op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(YJB bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena(proj1 X)Init)site x args p ls rt Visit Here Mk Enter). }
assert(Ext:f=strlit "ext_code_of" ->~YEO(set_locals ls(dec_clock x))).
{ intros ->Arg;apply Lost;exact(Safe u a site args x p ls rt val z Fr Gap Cls Here Visit I0 Enter Body Arg). }
exists u,a,site,f,args,x,p,ls,rt,val,z.
repeat first[assumption|split].
- split.
2:{ exact(proj2(rjbL_data s s h ev u(f_equal(@Yy _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yxn _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun k _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YBI s h H));split;auto|].
exact(YNR s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init). }
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct(proj1 Prefix)as(hp&Hp&_&Hi&_).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(High:scratchStart<=w2n(ev+n2w 88)%w).
{ change(scratchStart<=w2n ev)in Pf;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Own:Yec s ev(ev+n2w 88)%w).
{ destruct(proj1(proj1(proj2 X)))as(tab&keys&nodes&ord&max&size&stride&Name&_).
left;exists tab;split;[exact Name|now left]. }
destruct(Y5X s root stack ev rec tail l hp _ N X Hp Hi Own High)as(Cls&_&Cell).
destruct(YEg s root stack ev rec tail l hp N X Hp Hi _ Own High)as(_&Hand&_).
destruct(Every rec _ Fr Gap Cls Hand Cell)as((_& (DataPre&_) &Tx&Saved) &_).
refine(conj Tx(conj Saved(conj _ DataPre))).
intros u a Fr0 Gap1 Cls0 Hand0 Cell0;exact(proj1(proj1(Every u a Fr0 Gap1 Cls0 Hand0 Cell0))).
Qed.
End Loss.
End Q0S.

Module QHK.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl QbEq QkP QbMR QCx QbV5 QfJ QbXn QbVz Q0S QbY5 Qx2 Qar QY QT QU Qan QZ Qap QSs Qaj QaC QgL QQ Qa8 Qab Qai QJ QaV Qaa QN QkE QG Qd8 Qad Qbs QaA QjI Qbt Qb9 Qaij Qas QaW Qbd QaQ QaH Qbb Qcp.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Theorem YgTX input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=Ye4 o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yaj bs tx ->Ya en(strlit "addr")target ->Yd5 en bs tx target ->
C en ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->C z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode
(((Reg&Cell) & ((Rows&Cache) &aa&ak&Linked) & (Ix&Ord&Links) &Saved) &Bf&Ga)Run.
pose proof(YaO _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
assert(T:lower<=clock z)by lia.
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(YeV en ev rec(proj1 Cell))as(sp&Sp&Low&Cap).
pose proof(proj1 Ix)as(RM&Code&Read).
destruct(YfZ en bs tx target Read Mode)as(Kp&Kb).
destruct(Yfas input ctxt s0 k sys en z target ret ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Visit U P Time Sponge Order Ix Addr Mode Fr Linked Sp ltac:(lia)Run)as(Iz&Lz).
destruct(Y6y input ctxt s0 k en z ret lower ev rec bs pl rows n bo arr tx log builder msg fence first
D At U P Run T(proj1 Cell)RM Sponge target Kp Kb Addr)as(R&High).
destruct(proj2(YgSL input ctxt s0 k en z ret lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run T Sponge target Kp Kb Addr RM)Ord Links)as(W&Rest).
pose proof(YsV en z _(proj1 M)Run)as Keys.
pose proof(YKC en z sp ret M Sp Run)as Sz.
split.
- split.
+split;[exact(Yp1 o en z _ _ _ _ _ Reg R)|].
refine(YgT1 en z ev rec a _ Fr Fit(proj1(proj2(proj2 Clear)))Cell _ High).
intros key I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try solve[apply Keys;auto].
rewrite Sp;exact Sz.
+split.
2:{ refine(conj(conj Iz Rest)(Yp8 o en z ev msg Saved(conj W _))).
intros q Bound;apply High;lia. }
split;[|exists aa,ak;exact Lz];split.
*intros L I;exact(YgLm input ctxt s0 k en z ret lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
D At U P Run T Sponge Before After target Kp Kb Addr(Rows L I)).
*intros ws item key I.
destruct Layout as(w&row&L&Work&_&_&_&Original&_).
destruct(live_cache_unique o w row ws item(proj1 Original)(proj1 I))as(-> & ->).
exact(Yfwx input ctxt s0 k sys en z ret lower _ _ key bs pl rows n bo arr tx log builder msg fence first
D Sys Visit U P Run T Work Sponge target Kp Kb Addr(Cache _ _ _ I)).
- split.
+refine(YiL en z ev(Keys _(or_intror(or_intror(or_intror eq_refl))))_ Bf).
intros i Off;unfold Yj;apply High;pose proof Fr as(_&Roof&_).
change(w2n ev+280<=2965299200)in Roof;unfold YmJ in Off.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+destruct Ga as(hp&fp&top& (H&Fp&St) &Base&Hi&L&Le&Up&_&Af&As).
rewrite Sp in St;injection St as<-.
destruct(proj1(proj1 Iz))as(stop&_&_&_&Hz&Al&Lim&_).
destruct(Yfa2 en z(w2n hp)ret(proj1 M)(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))Run)
as(next&Ptr&Grow&_).
unfold Yo in Hz;rewrite Hz in Ptr;injection Ptr as<-.
exists stop,fp,sp;split.
*split;[exact Hz|split;[rewrite Keys by auto;exact Fp|exact Sz]].
*exact(conj(N.le_trans _ _ _ Base Grow)(conj Lim(conj L(conj Le(conj Up(conj Al(conj Af As))))))).
Qed.

Lemma YoN {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
YdR s bs pl rows n bo arr tx log builder msg fence first ->w2n key+27<=w2n bs+80 ->Yd5 s bs tx key.
Proof.
intros((hp&old&fresh&warm&H&Al&Lim&BT&Th&Fm&Msg&Top&BG&TG&Block&Tx&Warm&Group&ND&Bounds) &_& (ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb)Low.
unfold Yo in Ha,Hb;rewrite H in Ha,Hb;injection Ha as<-;injection Hb as<-.
assert(O:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold Ybq;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_&Len&_).
assert(Carry:forall base specs items spec q,(forall r,List.In r items ->List.In r((old++fresh)++warm)) ->List.Forall2(YaR s base)specs items ->List.In spec specs ->
Yan s base(record_offset spec)(Yx q) ->YaP s hp q ->Yau q=20 ->Y69 hp q key).
{ intros base specs items spec q Side Re In Slot R Width;destruct(Ybl s base specs items spec Re In)as(pr&actual&po&Eq&Sa0&_).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready&Away).
assert(Same:q=actual)by(apply(Ya7 s hp hp q actual(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sa0);congruence).
subst actual;left;rewrite Width;destruct(Away _ _ _ _ O(or_introl(conj eq_refl eq_refl)))as[Sep|Sep];change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia. }
right;split.
- exists hp,a;split;[exact H|split;[exact Sa|split;[exact Ra|split;[exact Wa|]]]].
apply(Carry tx tx_rows fresh(Build_record_table 8 20 24 32)a);[intros;apply in_or_app;left;apply in_or_app;auto|exact Tx|left;reflexivity|exact Sa|exact Ra|exact Wa].
- exists hp,b;split;[exact H|split;[exact Sb|split;[exact Rb|split;[exact Wb|]]]].
apply(Carry bs(block_rows++[YaF])old YaF b);[intros;apply in_or_app;left;apply in_or_app;auto|exact Block|apply in_or_app;right;left;reflexivity|exact Sb|exact Rb|exact Wb].
Qed.
End QHK.

Module QbYE.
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
Import Qjl QjA QbXc QIF QbXd QDo QbXi QbXj QHK QbVz Qiz Qcv QT QU Qb0t Qan QZ Qm5 QgL QQ Qeg Qa8 QbP Qab Qai QjV Qao QJ Qac Qaa QN Qa2 QG Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Definition Y2R:=Eval cbv[Qeg.site destruct_alive]in Qeg.site[nested]destruct_alive.

Theorem YgTY input ctxt initial k(h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args f lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot opcode h ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
mapped h ->Yl h=Yl o ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
Yyc o ev msg bs ->w2n YG<=w2n bs ->Yaj bs tx ->
lreach opcode h site x ->YN site f args ->List.In f(List.tl(List.tl YMe)) ->lower<=clock x ->
exists z key,mapped z/\YdR z bs pl rows n bo arr tx log builder msg fence first/\
Ya z(strlit "beneficiary")(ev+n2w 240)%w/\Ya z(strlit "originator")key/\
YcL bs key/\reached opcode h Y2R z/\lreach Y2R z site x.
Proof.
intros D boot Visit U P M Eq B Loc Floor Order At Here In Time.
destruct(YgS6 h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args f
M Eq B Loc Floor At Here(or_intror In))as(y&key&My&I&Addr&Orig&Key&Path&Next).
unfold destruct_alive in Next,Path.
apply YgU in Next;destruct Next as[[->_]|(p&ls&rt&v&u&En&Call&Sh&Shape&Later)].
{ destruct Here as[Bad _];destruct In as[<-|[<-|[<-|[<-|[]]]]];discriminate Bad. }
set(z:=set_var(strlit "alive")v(set_locals(locals y)u))in*.
assert(PathZ:reached opcode h Y2R z).
{ exact(reached_child _ _ _ _ _ _ Path(Yvb _ _ _ _(l_cont _ _ _ _ _ _ _ _ _ _ _ En Call Sh Shape))). }
assert(Bound:lower<=clock u)by(exact(N.le_trans _ _ _ Time(Y5S _ _ _ _(Yac _ _ _ _ Later)))).
pose proof(YeU _ _ _ _(strlit "is_account_alive")_ _ _ _ Path(conj eq_refl eq_refl)En)as Into.
pose proof En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 My),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in*end.
destruct(YaM _ _ _(proj1 B))as(((Pf&Rf&_) &_) &_).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof(YgRp input ctxt initial k c u v lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Order Hi Fit eq_refl
(Yim y c _ _ _ _ _ _ _ _ _ _ _ _ I eq_refl eq_refl eq_refl))as Iu.
exists z,key;split;[exact(path_mapped _ _ _ _ M PathZ)|].
refine(conj(Yim u z _ _ _ _ _ _ _ _ _ _ _ _ Iu eq_refl eq_refl eq_refl)
(conj _(conj _(conj Key(conj PathZ Later))))).
- exact(Yffw y u(strlit "alive") (strlit "beneficiary")v _ ltac:(discriminate)Addr).
- exact(Yffw y u(strlit "alive") (strlit "originator")v _ ltac:(discriminate)Orig).
Qed.

Lemma YgTZ input ctxt initial k(x z:S)key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot site x ->YN site(strlit "get_account")[Var Local(strlit "originator")] ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
mapped x ->YdR x bs pl rows n bo arr tx log builder msg fence first ->
Ya x(strlit "originator")key ->YcL bs key ->
w2n YG<=w2n bs ->Yaj bs tx ->
QJ.entry_call x(strlit "get_account")[Var Local(strlit "originator")]body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
YdR z bs pl rows n bo arr tx log builder msg fence first/\Ygd z/\Yfu x z tx msg.
Proof.
intros D boot Visit Here U P M I Orig Key Floor Order En Call Time.
pose proof(YeU _ _ _ _ _ _ _ _ _ Visit Here En)as Into.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Orig;rewrite Orig in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in*end.
pose proof(Yim x c bs pl rows n bo arr tx log builder msg fence first I eq_refl eq_refl eq_refl)as Ic.
assert(Mode:Yd5 c bs tx key).
{ destruct Key as[Low|Hi];[exact(YoN c bs pl rows n bo arr tx log builder msg fence first key Ic Low)|now left]. }
destruct Ic as(R&Cache&Ix).
split;[exact(Y9v input ctxt initial k c z v key lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Time Floor R Cache Ix Order eq_refl Mode Call)|].
destruct(YfZ c bs tx key Ix Mode)as(Tx&Bl).
destruct(YgRn input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Call Time Floor key Tx Bl eq_refl R)as(Post&Records).
split;[|exact(YgB x c z tx msg(Ygy x c tx msg eq_refl)Records)].
destruct Post as(hp&_&_&_&Hp&Al&Lim&BT&TF&FM&MF&FH&_).
exists hp;split;[exact Hp|split;[change(2701132496<=w2n bs)in Floor;unfold sourceBase;lia|auto]].
Qed.
End QbYE.

Module QbYF.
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
Import Qbg QjA QIF QOJ QDo QbYE QbXh QOu QbVz QanM QbU7 QdZ Qcv QT Qah QU QtS Qce Qzu Qb0t Qan QaJ Qap QbU Q1c QaF Qm5 QgL QeA QAA QQ Qeg Qa8 QbP Qab Qai QjV QQ5 Qao QJ Qaiw Qac Qag Qjh Qaa Qbj QN Qa2 QG Qad.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Definition YgTa:=Eval cbv[Qeg.site Y2R]in Qeg.site[nested]Y2R.
Definition YgTb(p:prog 64):=match p with
|Seq(Call _ f _)_=>bool_decide(f=strlit "get_account")
|_=>false end.
Definition YgTc f:=arithmetic_reader 8 f||
Ydr(List.map strlit["stack_pop";"charge_gas";"pc_add";"credit_state_gas_refund";"charge_state_gas"])f.
Definition YgTd:=Eval vm_compute in match first_mark_before_call YgTb(strlit "get_account")
YgTa with Some p=>p|None=>Skip end.
Local Example second_checked:contextual_prefix_check(fun _=>false)YgTb YgTc YgTa=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YgTe {F}(x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Yle x z ->YdR x bs pl rows n bo arr tx log builder msg fence first ->
YdR z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(G&D&B&W)(R&C&I).
pose proof R as(hp&_&_&_&H&A&Cap&BT&TF&FM&MF&FH&_).
assert(Hz:Yo z hp)by(unfold Yo;now rewrite G).
assert(Keep:forall p,w2n p+8<=w2n hp ->memory z p=memory x p)by(intros p E;apply W;exact(N.le_trans _ _ _ E Cap)).
split;[exact(YVb x z _ _ _ _ _ _ _ _ _ _ _ _ hp hp R H Hz A(conj(N.le_refl _)Cap)
ltac:(now rewrite G)ltac:(now rewrite G)D B Keep)|].
split;[exact(Ydbp x z hp hp tx _ C H Hz(N.le_refl _)ltac:(lia)D B Keep)|].
exact(YddS x z bs pl rows n bo arr tx log builder msg fence first hp hp R I H Hz
(N.le_refl _)D B(fun p _=>Keep p)).
Qed.

Lemma YgTf(y x:S)ev bs pl rows n bo arr tx log builder msg fence first key site args:
mapped y ->YH ev ->YF y ev ->
YdR y bs pl rows n bo arr tx log builder msg fence first ->
Ya y(strlit "originator")key ->lreach YgTa y site x ->YN site(strlit "get_account")args ->
YdR x bs pl rows n bo arr tx log builder msg fence first/\
Ya x(strlit "originator")key/\args=[Var Local(strlit "originator")].
Proof.
intros M Fr Ev I Orig At Here.
set(P:=fun u:S=>YdR u bs pl rows n bo arr tx log builder msg fence first).
assert(Move:forall s t:S,Yl t=Yl s ->P s ->P t).
{ intros s t E Is;exact(Yim s t _ _ _ _ _ _ _ _ _ _ _ _ Is
(f_equal(@Yy _)E)(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)). }
assert(K:keeps_key(strlit "ev")YmA YgTa=true)by(vm_compute;reflexivity).
assert(Calls:YlC YgTa y P YgTc).
{ intros q u f argv p ls rt Hit H Name En z v Run Pre.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Hit))as Mu.
apply(Move z(Yl z)eq_refl).
refine(YgTe u z _ _ _ _ _ _ _ _ _ _ _ _ _(Move(Yl u)u eq_refl Pre)).
apply orb_true_iff in Name as[Read|Gas].
- destruct En as(vs&_&Lk&_);rewrite(proj1 Mu)in Lk.
pose proof(YbQ 8 f Read vs p ls rt Lk(set_locals ls(dec_clock u))z _(proj1 Mu)Run)as Eq.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory z=memory u).
- pose proof(eq_trans(proj2(YpC _ _(proj1 active_writer_table)_ _ _ _(proj1 M)K Hit))Ev)as Eu.
exact(Y36 u z ev f argv p ls rt _ Mu Fr Eu Gas En Run Logic.I). }
destruct(Yyh YgTb(strlit "get_account")YgTa
YgTd y x site args eq_refl At Here)as(mid&Prefix&Rest).
pose proof(Ydte _ y P(fun _=>false)YgTb YgTc _ _ _ _(proj1 M)
ltac:(intros p Bad;discriminate)Calls Prefix second_checked(lr0 _ _) (Move y(Yl y)eq_refl I))as Ready.
assert(Keep:Ya x(strlit "originator")key).
{ unfold Ya;rewrite(YiH(strlit "originator")YgTa y site x ltac:(vm_compute;reflexivity)At);exact Orig. }
unfold YgTd in Rest.
apply YeD in Rest;destruct Rest as[[->_]|[Branch|(z&_&Later)]].
- contradiction.
- destruct(QQ5.call_leaf _ _ _ _ _ _ Branch Logic.I)as(-> & ->).
split;[exact(Move(Yl mid)mid eq_refl Ready)|exact(conj Keep(eq_sym(proj2 Here)))].
- exfalso;refine(YmZ _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity.
Qed.

Theorem YgTg input ctxt initial k(h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot opcode h ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
mapped h ->Yl h=Yl o ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
Yyc o ev msg bs ->w2n YG<=w2n bs ->Yaj bs tx ->
lreach opcode h site x ->YN site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
exists key,YcL bs key/\
YdR x bs pl rows n bo arr tx log builder msg fence first/\
Ya x(strlit "originator")key/\args=[Var Local(strlit "originator")].
Proof.
intros D boot Visit U P M Eq B Loc Floor Order At Here En Call Time.
assert(Tx:lower<=clock x).
{ pose proof(evaluate_clock _ _ _ _ Call)as T;change(clock z<=clock x-1)in T;lia. }
destruct(YgTY input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args _ lower
D Visit U P M Eq B Loc Floor Order At Here(or_introl eq_refl)Tx)as(y&key&My&I&Addr&Orig&Key&Path&Next).
assert(Ready:YdR x bs pl rows n bo arr tx log builder msg fence first/\
Ya x(strlit "originator")key/\args=[Var Local(strlit "originator")]).
{ unfold Y2R in Next,Path.
apply YgU in Next;destruct Next as[[-> ->]|(p&l0&ret&val&u&E&Run&Sh&Shape&Later)].
- exact(conj I(conj Orig(eq_sym(proj2 Here)))).
- set(w:=set_var(strlit "oa")val(set_locals(locals y)u))in*.
assert(Rw:reached opcode h YgTa w).
{ exact(reached_child _ _ _ _ _ _ Path(Yvb _ _ _ _(l_cont _ _ _ _ _ _ _ _ _ _ _ E Run Sh Shape))). }
assert(Tu:lower<=clock u)by(exact(N.le_trans _ _ _ Tx(Y5S _ _ _ _(Yac _ _ _ _ Later)))).
pose proof(proj1(YgTZ input ctxt initial k y u key lower bs pl rows n bo arr tx log builder msg fence first
_ p l0 ret val D(Yn _ _ _ _ _ _ Visit Path) (conj eq_refl eq_refl)U P My I Orig Key Floor Order E Run Tu))as Iu.
destruct(YaM _ _ _(proj1 B))as((Fr&_) &_).
assert(Ev:YF w ev).
{ unfold YF;rewrite(proj2(Yak _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YvP Rw)).
exact(proj1(proj1(proj1(proj2(proj2 B))))). }
exact(YgTf w x ev bs pl rows n bo arr tx log builder msg fence first key site args
(path_mapped _ _ _ _ M Rw)Fr Ev(Yim u w _ _ _ _ _ _ _ _ _ _ _ _ Iu eq_refl eq_refl eq_refl)
(Yffw y u(strlit "oa")(strlit "originator")val _ ltac:(discriminate)Orig)Later Here). }
exists key;exact(conj Key Ready).
Qed.

Theorem YgTh input ctxt initial k(h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot opcode h ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
mapped h ->Yl h=Yl o ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
Yyc o ev msg bs ->w2n YG<=w2n bs ->Yaj bs tx ->
lreach opcode h site x ->YN site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
YdR z bs pl rows n bo arr tx log builder msg fence first/\Ygd z/\Yfu x z tx msg.
Proof.
intros D boot Visit U P M Eq B Loc Floor Order At Here En Call Time.
assert(Where:reached QG.entry_call boot site x)by(exact(Yn _ _ _ _ _ _ Visit(Yac _ _ _ _ At))).
destruct(YgTg input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D Visit U P M Eq B Loc Floor Order At Here En Call Time)as(key&Key&Ix&Ax& ->).
exact(YgTZ input ctxt initial k x z key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v
D Where Here U P(path_mapped _ _ _ _ M(Yac _ _ _ _ At))Ix Ax Key Floor Order En Call Time).
Qed.

Theorem YgTi input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
mapped start ->reached main start YA s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
Ycc s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Yyc s ev msg bs ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
(forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->
List.In f(List.map strlit["move_ether";"emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->YN site f args ->
Ygd x ->Yfu s x tx msg ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Ygd z/\Yfu s z tx msg) ->
evaluate(YA,s)=(None,t) ->Yfu s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Writers Run.
refine(YgS5 input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Floor Time _ Run).
intros h site f args x body ls rt v z Hit Eq[<-|Other]At Here Hx Rx En Call Bound.
2:{ exact(Writers h site f args x body ls rt v z Hit Eq Other At Here Hx Rx En Call Bound). }
destruct(YgTh input ctxt initial k h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D(Yn _ _ _ _ _ _ Sys Hit)U P(path_mapped _ _ _ _ M Hit)Eq
(Yf6 s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)
Loc Floor Order At Here En Call Bound)as(_&Range&Records).
exact(conj Range(YgB s x z tx msg Rx Records)).
Qed.
End QbYF.

Module QbYG.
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
Import Qbg QOJ QDo QbYF QOu QanM QbU7 QT QtS Qce Qzu Qap QbU QaF Qu4 QeA QAA QQ Qab QQ5 Qao QJ Qac Qag Qjh QN QdF Qa2 Qad.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Definition move_mark(p:prog 64):=match p with
|Seq(Call _ f _)_=>bool_decide(f=strlit "move_ether")
|_=>false end.
Definition YgTj:=List.map strlit["warm_address";"is_account_alive";"get_account"].
Definition YgTk f:=YgTc f||bool_decide(f=strlit "to_address_masked") ||Ydr YgTj f.
Definition YgTl:=Eval vm_compute in match first_mark_before_call move_mark(strlit "move_ether")
opcode with Some p=>p|None=>Skip end.
Local Example YgTm:contextual_prefix_check(fun _=>false)move_mark YgTk opcode=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YgTn(x z:S)bs pl rows n bo arr tx log builder msg fence first:
Yle x z ->Ybu x bs pl rows n bo arr tx log builder msg fence first ->
Ybu z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(G&D&B&W)(R&I&Floor&Links).
pose proof R as(hp&_&_&_&H&A&Cap&_).
refine(Yr0 x z bs pl rows n bo arr tx log builder msg fence first hp hp R I Floor Links _).
constructor;try assumption;try now rewrite G.
- unfold Yo;now rewrite G.
- split;[apply N.le_refl|exact Cap].
- intros p E;apply W;exact(N.le_trans _ _ _ E Cap).
Qed.

Lemma YgTo(h x:S)ev bs pl rows n bo arr tx log builder msg fence first site args:
mapped h ->YF h ev ->YH ev ->
Ybu h bs pl rows n bo arr tx log builder msg fence first ->
(forall q u f argv p ls rt z v,lreach opcode h q u ->YN q f argv ->
List.In f YgTj ->QJ.entry_call u f argv p ls rt ->
evaluate(p,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->
Ybu u bs pl rows n bo arr tx log builder msg fence first ->
Ybu z bs pl rows n bo arr tx log builder msg fence first) ->
lreach opcode h site x ->YN site(strlit "move_ether")args ->
Ybu x bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Ev Fr I Writers At Here.
set(P:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first).
assert(Move:forall s t:S,Yl t=Yl s ->P s ->P t).
{ intros s t E;exact(Yel s t _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)E)(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)). }
assert(Calls:YlC opcode h P YgTk).
{ intros q u f argv p ls rt Hit H Name En z v Run Pre.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Hit))as Mu.
pose proof(eq_trans(proj2(YpC _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YvP Hit))Ev)as Eu.
apply(Move z(Yl z)eq_refl).
pose proof(Move(Yl u)u eq_refl Pre)as Pu.
apply orb_true_iff in Name as[Other|W].
2:{ exact(Writers q u f argv p ls rt z v Hit H(Ymc _ _ W)En Run Pu). }
refine(YgTn u z _ _ _ _ _ _ _ _ _ _ _ _ _ Pu).
apply orb_true_iff in Other as[Std|Mask].
2:{ apply bool_decide_spec in Mask;subst f.
exact(YW0 u ev(strlit "to_address_masked")argv 0 p ls rt _ z eq_refl Mu Fr Eu En Run Logic.I). }
apply orb_true_iff in Std as[Read|Gas].
- destruct En as(vs&_&Lk&_);rewrite(proj1 Mu)in Lk.
pose proof(YbQ 8 f Read vs p ls rt Lk(set_locals ls(dec_clock u))z _(proj1 Mu)Run)as Eq.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory z=memory u).
- exact(Y36 u z ev f argv p ls rt _ Mu Fr Eu Gas En Run Logic.I). }
destruct(Yyh move_mark(strlit "move_ether")opcode
YgTl h x site args eq_refl At Here)as(mid&Prefix&Rest).
pose proof(Ydte _ h P(fun _=>false)move_mark YgTk _ _ _ _(proj1 M)
ltac:(intros p Bad;discriminate)Calls Prefix YgTm(lr0 _ _) (Move h(Yl h)eq_refl I))as Ready.
unfold YgTl in Rest.
apply YeD in Rest;destruct Rest as[[->_]|[Branch|(z&_&Later)]].
- contradiction.
- destruct(QQ5.call_leaf _ _ _ _ _ _ Branch Logic.I)as(-> & ->).
exact(Move(Yl mid)mid eq_refl Ready).
- exfalso;refine(YmZ _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity.
Qed.
End QbYG.

Module QbYH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbg QhY QbYF QT QAT QZ Qap QbU Qbu QaF Qh3 QT3 QQ QkF Q3O QJ QN QeV Qam.
Open Scope N_scope.
Import Parameters.
Import lemmas.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Lemma YgTp {F}(x z:state 64 F)ev f args p ls rt v a:
mapped x ->YH ev ->YF x ev ->
(YgTc f||bool_decide(f=strlit "to_address_masked"))=true ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
(w2n a+8<=w2n ev \/a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w) ->memory z a=memory x a.
Proof.
intros M Fr Ev Name En Run Place.
pose proof(proj1 M)as C.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Far:forall i,i<=280 ->i<>88 ->i<>136 ->a<>(ev+n2w i)%w).
{ intros i Bound Diff D136 Eq;destruct Place as[Low|[->| ->]].
- rewrite Eq,Off in Low by lia;lia.
- apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia.
- apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia. }
apply orb_true_iff in Name as[Std|Mask].
2:{ apply bool_decide_spec in Mask;subst f.
pose proof En as(vs&A&L&_).
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as Eb;subst p.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YwW(set_locals ls(dec_clock x))z ev _ C Ev Roof Run)as(_&Mem).
apply Mem;left;destruct Place as[Low|[->| ->]];try rewrite Off by lia;lia. }
apply orb_true_iff in Std as[Read|Gas].
{ destruct En as(vs&_&Lk&_);rewrite C in Lk.
pose proof(YbQ 8 f Read vs p ls rt Lk(set_locals ls(dec_clock x))z _ C Run)as Eq.
now rewrite(f_equal fst Eq:memory z=memory x). }
assert(Slots:forall i,List.In i[64;72;192] ->a<>(ev+n2w i)%w).
{ intros i I;apply Far;cbn in I;intuition lia. }
assert(Regular:Ydr Y7C f=true ->memory z a=memory x a).
{ intro CheckName;set(en:=set_locals ls(dec_clock x))in*.
destruct mark_slot_programs as(Calls&Globals).
pose proof En as(vs&A&L&_);rewrite C in L.
pose proof(Ywf _ _ Calls f vs p ls rt CheckName L)as Check.
assert(Away:forall i,List.In i Y5y ->a<>(ev+n2w i)%w).
{ intros i I;apply Far;cbn[Y5y List.In]in I;intuition lia. }
pose proof(YBA p en ev _ _ a C Ev(YyU _ _ Globals) (Ywf _ _ Calls)Check Away)as Safe.
exact(YgR p en a C Safe(p,en)(reached_root _ _) (Qbu.checked_callee _ _ _ _ _ _ C En)_ z Run). }
apply Ymc in Gas;cbn[List.map List.In]in Gas.
destruct Gas as[<-|[<-|[<-|[<-|[<-|[]]]]]].
- pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En QAT.YeXf)as ->.
destruct(YCi x ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp&Sp).
destruct(YEq(set_locals ls(dec_clock x))z ev sp v Ev Sp Run)as(_&_&Words).
apply Words;apply Far;lia.
- exact(Regular eq_refl).
- exact(Regular eq_refl).
- pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YfZT)as ->.
destruct credit_writes_checked as(A&G&W).
exact(YGl(set_locals ls(dec_clock x))z ev _ _ _ C Ev A G W credit_cw Run a Slots).
- pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En QT3.charge_lookup)as ->.
destruct state_charge_writes_checked as(A&G&W).
exact(YGl(set_locals ls(dec_clock x))z ev _ _ _ C Ev A G W charge_cw Run a Slots).
Qed.
End QbYH.

Module QbYI.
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
Import Qbg QOJ QDo QbYF QbYG QOu QanM QbU7 QT QtS Qce Qzu Qap QbU QaF QeA QAA QQ Qab QQ5 Qao QJ Qac Qjh QN Qa2 QbYH QaN.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).


Definition emit_mark(p:prog 64):=match p with
|Seq(If _(Call _ f _)_)_=>bool_decide(f=strlit "emit_transfer_log")
|_=>false end.
Definition YgTq:=strlit "move_ether"::YgTj.
Definition emit_calls f:=YgTc f||bool_decide(f=strlit "to_address_masked") ||Ydr YgTq f.
Definition YgTr:=Eval vm_compute in match first_mark_before_call emit_mark(strlit "emit_transfer_log")
opcode with Some p=>p|None=>Skip end.
Local Example emit_checked:contextual_prefix_check(fun _=>false)emit_mark emit_calls opcode=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YgTs(h x:S)ev(P:S->Prop):
mapped h ->YF h ev ->YH ev ->P h ->
(forall s t:S,Yl t=Yl s ->P s ->P t) ->
(forall s t:S,Yle s t ->(forall a,w2n a+8<=w2n ev \/a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w ->memory t a=memory s a) ->P s ->P t) ->
(forall q u f argv p ls rt z v,lreach opcode h q u ->YN q f argv ->
List.In f YgTq ->QJ.entry_call u f argv p ls rt ->
evaluate(p,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->P u ->P z) ->
caller_path emit_mark YgTr x opcode h ->P x.
Proof.
intros M Ev Fr I Move Operand Writers Prefix.
assert(Calls:YlC opcode h P emit_calls).
{ intros q u f argv p ls rt Hit H Name En z v Run Pre.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Hit))as Mu.
pose proof(eq_trans(proj2(YpC _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YvP Hit))Ev)as Eu.
apply(Move z(Yl z)eq_refl).
pose proof(Move(Yl u)u eq_refl Pre)as Pu.
apply orb_true_iff in Name as[Other|W].
2:{ exact(Writers q u f argv p ls rt z v Hit H(Ymc _ _ W)En Run Pu). }
refine(Operand u z _(fun a=>YgTp u z ev f argv p ls rt v a Mu Fr Eu Other En Run)Pu).
apply orb_true_iff in Other as[Std|Mask].
2:{ apply bool_decide_spec in Mask;subst f.
exact(YW0 u ev(strlit "to_address_masked")argv 0 p ls rt _ z eq_refl Mu Fr Eu En Run Logic.I). }
apply orb_true_iff in Std as[Read|Gas].
- destruct En as(vs&_&Lk&_);rewrite(proj1 Mu)in Lk.
pose proof(YbQ 8 f Read vs p ls rt Lk(set_locals ls(dec_clock u))z _(proj1 Mu)Run)as Eq.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory z=memory u).
- exact(Y36 u z ev f argv p ls rt _ Mu Fr Eu Gas En Run Logic.I). }
pose proof(Ydte _ h P(fun _=>false)emit_mark emit_calls _ _ _ _(proj1 M)
ltac:(intros p Bad;discriminate)Calls Prefix emit_checked(lr0 _ _) (Move h(Yl h)eq_refl I))as Ready.
exact(Move(Yl x)x eq_refl Ready).
Qed.

Lemma YCw(h x:S)site args:
lreach opcode h site x ->YN site(strlit "emit_transfer_log")args ->
caller_path emit_mark YgTr x opcode h.
Proof.
intros At Here.
destruct(Yyh emit_mark(strlit "emit_transfer_log")opcode
YgTr h x site args eq_refl At Here)as(mid&Prefix&Rest).
unfold YgTr in Rest.
apply YeD in Rest;destruct Rest as[[->_]|[Branch|(z&_&Later)]];[contradiction| |].
2:{ exfalso;refine(YmZ _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity. }
apply YFo in Branch;destruct Branch as[[->_]|(flag&_&Step)];[contradiction|].
destruct(negb _)in Step.
- destruct(QQ5.call_leaf _ _ _ _ _ _ Step Logic.I)as(-> & ->).
exact Prefix.
- exfalso;refine(YmZ _ _ _ _ _ _ _ Step Here);vm_compute;reflexivity.
Qed.
End QbYI.

Module QbYJ.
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
Import Qbg QOJ QbYI QanM QT QtS Qzu QeA QaN QQ Qab QQ5 Qao QJ Qac Qag Qjh QN Qa2.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).


Definition YgTt(p:prog 64):=match p with
|Seq(If _(Call _ f _)_)_=>bool_decide(f=strlit "htab_set")
|_=>false end.
Definition YgTu f:=arithmetic_reader 8 f||bool_decide(f=strlit "emit_transfer_log").
Definition YgTv:=Eval vm_compute in match first_mark_before_call YgTt(strlit "htab_set")
YgTr with Some p=>p|None=>Skip end.
Local Example deletion_checked:contextual_prefix_check(fun _=>false)YgTt YgTu YgTr=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YgTw(h x:S)site args(P:S->Prop):
mapped h ->
(forall s t:S,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t) ->
(forall mid,caller_path emit_mark YgTr mid opcode h ->P mid) ->
(forall q u argv p ls rt z v,lreach opcode h q u ->YN q(strlit "emit_transfer_log")argv ->
QJ.entry_call u(strlit "emit_transfer_log")argv p ls rt ->
evaluate(p,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->P u ->P z) ->
lreach opcode h site x ->YN site(strlit "htab_set")args ->P x.
Proof.
intros M Move Prefix Emit At Here.
assert(Calls:YlC opcode h P YgTu).
{ intros q u f argv p ls rt Hit H Name En z v Run Pre.
apply(Move z(Yl z)eq_refl eq_refl eq_refl).
pose proof(Move(Yl u)u eq_refl eq_refl eq_refl Pre)as Pu.
apply orb_true_iff in Name as[Read|Log].
2:{ apply bool_decide_spec in Log;subst f;exact(Emit q u argv p ls rt z v Hit H En Run Pu). }
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Hit))as Mu.
destruct En as(vs&_&Lk&_);rewrite(proj1 Mu)in Lk.
pose proof(YbQ 8 f Read vs p ls rt Lk(set_locals ls(dec_clock u))z _(proj1 Mu)Run)as Eq.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(Move u z Eq D B Pu). }
destruct(Yyh emit_mark(strlit "htab_set")opcode YgTr h x site args eq_refl At Here)as(mid&Cut&Tail).
destruct(Yyh YgTt(strlit "htab_set")YgTr YgTv mid x site args eq_refl Tail Here)as(last&Path&Rest).
pose proof(Ydte _ h P(fun _=>false)YgTt YgTu _ _ _ _(proj1 M)
ltac:(intros p Bad;discriminate)Calls Path deletion_checked(YCp _ _ _ _ _ Cut)
(Move mid(Yl mid)eq_refl eq_refl eq_refl(Prefix mid Cut)))as Ready.
unfold YgTv in Rest.
apply YeD in Rest;destruct Rest as[[->_]|[Branch|(z&_&Later)]];[contradiction| |].
2:{ exfalso;refine(YmZ _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity. }
apply YFo in Branch;destruct Branch as[[->_]|(flag&_&Step)];[contradiction|].
destruct(negb _)in Step.
- destruct(QQ5.call_leaf _ _ _ _ _ _ Step Logic.I)as(-> & ->).
exact(Move(Yl last)last eq_refl eq_refl eq_refl Ready).
- exfalso;refine(YmZ _ _ _ _ _ _ _ Step Here);vm_compute;reflexivity.
Qed.
End QbYJ.

Module QbYK.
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
Import QbXL QbWU QY QWH QzA QAw QrX QeN Qkm Qyy Qad Qae.
Open Scope N_scope.


 
Lemma YgTx {F}(s:state 64 F)ev rec tail bs tx msg fence first hp tab ok on oo oc size stride a:
Ycp s bs tx msg fence first((ev,rec)::tail) ->
Yo s hp ->Yj s ev 136=Word tab ->
YrM tab ok on oo ev stride oc ->
YmQ s tab ok on oo oc size stride ->
w2n a+8<=scratchStart ->
(record_word s tx msg a \/w2n hp<=w2n a) ->
YNn s tab stride a.
Proof.
intros(owns&Rt&Res)Ptr Pub(Lo&ON&NK&KT&_)R Low Case keys nodes ord cap K N O C Small.
pose proof R as(keys' &nodes' &ord' &pos&next&root&tag&cap' & (O' &Head&Lay&Rs) &KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place).
pose proof Lay as(_&_&_&_&_&_&_&_&Ks&Ns&_&Os).
assert(V80:Yj s tab 80=panSem.Word(n2w cap'))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite V80 in C;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in*;lia);subst cap.
rewrite(proj2 Ks)in K;injection K as<-.
rewrite(proj2 Ns)in N;injection N as<-.
rewrite(proj2 Os)in O;injection O as<-.
change(w2n Yz)with scratchStart in*.
destruct Place as[(Ek&En&Eo&Ec&Hn&_)|(Sk&KE&NO&top&Pt&End&Limit)].
- subst ok on oo oc;unfold Ys3;repeat split;left;lia.
- change(w2n top<=scratchStart)in Limit.
pose proof(Yc0 s hp top Ptr Pt)as Id;subst top.
assert(Seg:Yev s ev keys'(w2n ord'+(cap'+1)*8-w2n keys')).
{ exists tab,keys',nodes',ord',cap'.
refine(conj Pub(conj(proj2 Ks)(conj(proj2 Ns)(conj(proj2 Os)(conj V80(conj Cb(conj _(conj eq_refl _))))))));lia. }
destruct(Res ev rec(or_introl eq_refl)_ _ Seg)as(Own&Above).
assert(Outside:w2n a+8<=w2n keys' \/w2n ord'+(cap'+1)*8<=w2n a).
{ destruct Case as[Old|Fresh];[|right;lia].
destruct(YgR0 s bs tx msg fence first owns keys' _ Rt Own Above a Old);[left|right];lia. }
unfold Ys3;repeat split;lia.
Qed.
End QbYK.

Module QbYL.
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
Import QIF QbXP QbYK QbWU QEk Qcv QY QT QU Qb9v Qae QzA QAw QrX QZ QQ QeN QN Qyy Qib Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YgTy {F}(s x t:state 64 F)ev rec tail bs tx msg fence first hp tab ok on oo oc size stride key value ret:
Ycp s bs tx msg fence first((ev,rec)::tail) ->
Yo s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
Yj s ev 136=Word tab ->YrM tab ok on oo ev stride oc ->
YmQ s tab ok on oo oc size stride ->
covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall a,YP2 s tab a ->memory x a=memory s a) ->
mapped x ->Ygd x ->
Ya x(strlit "t")tab ->Ya x(strlit "key")key ->FLOOKUP(locals x)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_set,x)=(Some(panSem.Return ret),t) ->
Ygd t/\Yfu x t tx msg/\
(forall a,w2n ev<=w2n a ->memory t a=memory x a).
Proof.
intros Res H Msg Tx Pub Order R Step Dom Keep M(h&P&Lo&Max&A)T K V Run.
destruct(Step hp H)as(z&Z&Le&Cover).
pose proof(Yc0 x h z P Z)as Id;subst z.
assert(Rx:YmQ x tab ok on oo oc size stride).
{ apply(YUb s x tab ok on oo oc size stride R Dom);[|exact Keep].
intros low(q&Q&Bound&_);pose proof(Yc0 s hp q H Q)as Eq;subst q.
exists h;exact(conj P(conj(N.le_trans _ _ _ Bound Le)Max)). }
destruct(YGk(w2n h)x t _ M(ex_intro _ h(conj P(conj(N.le_refl _)Max)))Run Logic.I)as(top&Pt&More&Cap).
destruct(YYn x t _ M(ex_intro _ h(conj P A))Run Logic.I)as(q&Q&Al);rewrite Pt in Q;injection Q as<-.
split;[exists top;exact(conj Pt(conj(N.le_trans _ _ _ Lo More)(conj Cap Al)))|].
split.
2:{ intros a High.
apply(Yf7j x t tab ok on oo key a oc size stride value ret Rx M T K V Run).
- change(w2n Yz)with scratchStart;destruct Order as(Floor&O&N&Kt&Tab);lia.
- destruct Order as(Floor&O&N&Kt&Tab);unfold YE6,Ys3;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(YgOY x t tx msg h top P Pt More D Byte).
intros a W.
assert(Bound:w2n a+8<=w2n h)by(apply(YgOX x tx msg h P);[lia|lia|exact W]).
apply(Yf9L x t tab ok on oo key a oc size stride value ret Rx M T K V Run).
- exists h;exact(conj P(conj Bound Max)).
- assert(Hd:forall off,off<88 ->Yj x tab off=Yj s tab off).
{ intros off Small;unfold Yj;apply Keep;left.
pose proof Order as(_&_&_&_&Room);pose proof(w2n_lt ev).
rewrite Yq by lia;lia. }
intros keys nodes ord cap A1 A2 A3 A4 Small.
rewrite Hd in A1,A2,A3,A4 by lia.
refine(YgTx s ev rec tail bs tx msg fence first hp tab ok on oo oc size stride a
Res H Pub Order R(N.le_trans _ _ _ Bound Max)_ keys nodes ord cap A1 A2 A3 A4 Small).
destruct(Cover a W)as[Old|Fresh];[now left|right;lia].
Qed.
End QbYL.

Module QbYM.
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
Import QIF QbXP QbYL QDo QdZ Qcv QY QT QDa Qce Qap QfN QaF QAA QQ Qih Qab Qbn Qao QJ QeN QN Qa2 Qc0 QhR Qad Qam.
Open Scope N_scope.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Opaque evaluate Yi guestAst.

Example deletion_arguments:allcalls(strlit "htab_set")opcode=
[[Ygk 136;Var Local(strlit "originator");panLang.Const(n2w 1)]].
Proof. vm_compute;reflexivity. Qed.

Theorem YgTz {F}(s h x t:state 64 F)ev rec tail bs tx msg fence first hp site args body ls rt ret:
mapped h ->YF h ev ->YH ev ->
Ycp s bs tx msg fence first((ev,rec)::tail) ->
Yo s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
Yct s ev rec ->
covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall tab,Yj s ev 136=Word tab ->
forall a,YxS s tab ev a ->memory x a=memory s a) ->
Ygd x ->
lreach opcode h site x ->YN site(strlit "htab_set")args ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->
Ygd t/\Yfu x t tx msg/\
(forall a,w2n ev<=w2n a ->memory t a=memory x a).
Proof.
intros M Ev Fr Res H Msg Tx(tab&ok&on&oo&oc&size&stride&Pub&R&Order&_)
Step Dom Keep Heap At Here(vs&Args&Look&Tick)Run.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(YpC _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YvP At))Ev)as Eu.
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(YZ7 _ _ _ Look)as(d&key&val& -> &T&K&V).
pose proof(YfB _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(QdZ.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w& [= <-] &Arg).
assert(Slot:Yj x ev 136=Word tab).
{ unfold Yj;rewrite(Keep tab Pub _(or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(Ygk 136)=Some(ValWord d))in Arg.
rewrite(YeI x ev 136 tab Eu(Ycf x ev 136 Mu Fr ltac:(lia)eq_refl)Slot)in Arg.
injection Arg as<-.
set(y:=set_locals ls(dec_clock x)).
pose proof(YFU s x y tx msg Step(YMc x y tx msg eq_refl eq_refl eq_refl))as Sy.
destruct(YgTy s y t ev rec tail bs tx msg fence first hp tab ok on oo oc size stride key(Word val)ret
Res H Msg Tx Pub Order R Sy Dom(fun a D=>Keep tab Pub a(or_intror(or_intror D)))Mu Heap T K V Run)as(Post&KeepR&High).
exact(conj Post(conj(YgB x y t tx msg(Ygy x y tx msg eq_refl)KeepR)High)).
Qed.
End QbYM.

Module Q9z.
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
Import Qbg QT QU Qan Qaj Qm5 QQ QbT Qab Qai QJ Qaa QN QdF QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.

Theorem YgU0 input ctxt initial k en t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_is_account_alive)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YG<=w2n bs ->
forall key,YcL bs key ->
Ya en(strlit "addr")key ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->
Ybu t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Visit U P Run Time Sponge key Sep Addr RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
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
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Ya6 _ _ _ _ _ _ _ _ At Whole B)as Tl.
pose proof(Yel en x bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl RM)as Tables.
pose proof(YfvC input ctxt initial k x y _ lower bs pl rows n bo arr tx log builder msg fence first key
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P ltac:(lia)Tables Sponge eq_refl Sep B)as Mid.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YQ _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydk _(YbQ 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
apply(Yel y);assumption.
Qed.
End Q9z.

Module QbYN.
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
Import QaA QbXf QY QT QU QZ Qap QaF Qd5 QQ QeI Qac Qag Qb9 Qoh Qb8A Qbj QaI QN Qaq QdF Qas QaQ Qad Qee Qbt QaW QeP.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

 
Lemma YgU1 {F}(s t en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key value ret:
Ygl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
Yam t bs pl rows n bo arr tx log builder msg fence first ->
List.In item warm ->
mapped s ->Yl en=Yl s ->Yl t=Yl fin ->
Ya en(strlit "t")(Yx item) ->Ya en(strlit "key")key ->Ya en(strlit "value")value ->
evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return ret),fin) ->
YbW t bs tx ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
Ybu t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(H&Al&Lim&BT&TF&FM&Top&Fit&BG&TG&Block&Tx&Warm&Group&ND&Bounds)
Post Where M Entry Exit T K V Body Reads(_&_&Floor&Links).
assert(In:List.In item((old++fresh)++warm)).
{ apply in_or_app;auto. }
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Ptr:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
assert(Re:Ybe en hp item).
{ pose proof(YkD s en hp hp _ _ Group(N.le_refl _)
(f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry)
(fun r b n a _ _ _=>f_equal(fun st:state 64 F=>memory st a)Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
pose proof(Ykj en fin hp item key value ret Re Ptr Lim Me T K V Body)as Keep.
set(O:=YS bs pl rows n bo arr tx log builder fence first).
assert(Owned:forall b len a,O b len ->YB b len a ->memory t a=memory s a).
{ intros b len a Ob Cell;destruct(Bounds b len Ob)as(Low&Size&End).
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(Keep b len a Low Size End(proj1(Yfg _ _)(proj2(proj1 Group item In))b len Ob)Cell). }
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
assert(Dom:memaddrs t=memaddrs s)by(change(memaddrs(Yl t)=memaddrs(Yl s));rewrite Exit,<-Entry;exact D).
assert(Byte:be t=be s)by(change(be(Yl t)=be(Yl s));rewrite Exit,<-Entry;exact B).
assert(Slots:forall spec,List.In spec tx_rows ->Yj t tx(record_offset spec)=Yj s tx(record_offset spec)).
{ intros spec Kind;assert(Small:record_offset spec<=64)by
(destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];cbn;lia).
unfold Yj;apply(Owned tx 72);[left;right;split;reflexivity|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
refine(conj Post(conj Reads(conj(YhD s t tx Floor Slots)_))).
intros spec Member;destruct(Links spec Member)as(h&r&Ph&Slot&Tr).
assert(PeerKeep:forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a).
{ intros b len a Seg Cell.
destruct(Ybl _ _ _ _ spec Tx Member)as(pre&q&rest&Eq&Binding).
assert(Iq:List.In q fresh)by(rewrite Eq;apply in_elt).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(Ya7 s h hp r q(proj1 Tr) (proj1(proj1 Group q I))Same)as Id;subst r.
assert(Ne:Yx item<>Yx q).
{ intro E;apply(Yf2T(old++fresh)warm q item ND(in_or_app _ _ _(or_intror Iq))Where);symmetry;exact E. }
pose proof(proj2 Group item q In I Ne)as Peer.
destruct(proj1(proj1 Group q I))as(Base&_&Str&Rep).
destruct(YcA s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(Keep b len a Low Size End(proj1(Yfg _ _)Peer b len Seg)Cell).
}
destruct Post as(top&old' &fresh' &warm' &Stop&_&_&_&_&_&_&_&_&_&_&Tx' &_&Group' &_).
pose proof(Yep s t h r Tr Dom Byte PeerKeep)as New.
destruct(Ybl _ _ _ _ spec Tx' Member)as(pre&q&rest&Eq&Binding).
assert(I:List.In q((old'++fresh')++warm'))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read.
rewrite(Slots spec Member),Slot in Read;injection Read as Same.
pose proof(proj1(proj1 Group' q I))as Ready.
pose proof(Ya7 t h top r q(proj1 New)Ready Same)as Id;subst q.
exists top,r;split;[exact Stop|rewrite Slots by assumption;exact(conj Slot(conj Ready(proj2 New)))].
Qed.

Lemma YgU2 {F}(s t:state 64 F)ev r addr ret bs pl rows n bo arr tx log builder msg fence first:
YH ev ->mapped s ->YF s ev ->Yj s ev 168=Word(Yx r) ->
Yj s msg 152=Word(Yx r) ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
Yam t bs pl rows n bo arr tx log builder msg fence first ->
YbW t bs tx ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
Ybu t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr M Act S168 S152 Addr E Post Reads Tables.
destruct(YgRv s t ev r addr ret Fr M Act S168 Addr E)
as[Frame|(entry&fin&rv&Start&End&T&K&V&SetCall)].
- exact(Yel s t bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yy _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame)Tables).
- destruct(proj1 Tables)as(hp&old&fresh&warm&Lay).
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&Warm&_).
destruct(Ybl _ _ _ _(Build_record_table 152 20 24 4)Warm(or_introl eq_refl))as(pre&item&rest&Eq& ((_&Slot) &_)).
change(Yj s msg 152=Word(Yx item))in Slot.
rewrite S152 in Slot;injection Slot as Same.
rewrite Same in T.
refine(YgU1 s t entry fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item _ _ rv
Lay Post _ M Start End T K V SetCall Reads Tables).
rewrite Eq;apply in_elt.
Qed.
End QbYN.

Module QbYO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjA QbXh QbYN QY QT QU Qan QcA QQ QbP QJ Qmc QN QdF Qas.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Lemma YgU3 {F} (x o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b body ls rt v z:
mapped x ->Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
w2n YG<=w2n bs ->
Ya x(strlit "beneficiary")(ev+n2w 240)%w ->
QJ.entry_call x(strlit "warm_address")[Var Local(strlit "beneficiary")]body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
Ybu x bs pl rows n bo arr tx log builder msg fence first ->
Ybu z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Mx Bx Floor Addr En Run Tables.
destruct(YgS2 x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b body ls rt v z
Mx Bx Floor Addr En Run)as(_&_& (Post&_&Reads) &_).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct Bx as(N&Ix&LF&LH).
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YxN x bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj x ev 168=Word(Yx a))by(rewrite TA;apply Ybp).
assert(S152:Yj x msg 152=Word(Yx a))by(rewrite TA,(proj1 Links);apply Ybp).
refine(YgU2 y z ev a(ev+n2w 240)%w v bs pl rows n bo arr tx log builder msg fence first
Fr Mx Act S168 S152 eq_refl Run Post Reads _).
exact(Yel x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables).
Qed.
End QbYO.

Module QbYP.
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
Import Qjl Qiz QT QU Qan Qu4 Qm5 QQ QbT Qai Qao QJ Qag Qaa QN QdF QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:= (state 64 HostMemory).
Lemma YgU4 input ctxt initial k(x z:S)key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot site x ->YN site(strlit "get_account")[Var Local(strlit "originator")] ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
mapped x ->Ybu x bs pl rows n bo arr tx log builder msg fence first ->
Ya x(strlit "originator")key ->YcL bs key ->
w2n YG<=w2n bs ->
QJ.entry_call x(strlit "get_account")[Var Local(strlit "originator")]body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Ybu z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D boot Visit Here U P M I Orig Key Floor En Call Time.
pose proof(YeU _ _ _ _ _ _ _ _ _ Visit Here En)as Into.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Orig;rewrite Orig in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in*end.
set(R:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first).
refine(YLL input ctxt initial k(Yh guestFn_get_account)c c z v R D Into
(reached_root _ _)(Yel x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl I)
_ _ _ _ Call).
- intros u w Frame;exact(Yel u w bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yy HostMemory)Frame)(f_equal(@memaddrs 64 HostMemory)Frame)(f_equal(@be 64 HostMemory)Frame)).
- intros u((hp&_&_&_&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_) &_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next(Tables&Indexes&Ord&Links).
exact(Yr0 u w bs pl rows n bo arr tx log builder msg fence first hp next Tables Indexes Ord Links).
- intros en last rv At Fr Ad A Opt.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Call Opt)as Tl.
exact(YfvC input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first key
D(Qaa.Yn _ _ _ _ _ _ Into At)U P ltac:(lia)A Floor(Ad key eq_refl)Key Opt).
Qed.
End QbYP.

Module QbYQ.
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
Import QjA Q9z QbYE QbXh QbYO QbYP QbYG QbVz Qiz QdZ QT QU Qan QZ Qm5 QQ QbT Qa8 QbP Qab Qai Qao QJ Qac Qaa QN QdF Qa2 QG Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Theorem YgU5 input ctxt initial k main start(h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->reached main start opcode h ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
mapped h ->Yl h=Yl o ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
Yyc o ev msg bs ->w2n YG<=w2n bs ->Yaj bs tx ->
lower<=clock(snd(evaluate(main,start))) ->
Ybu h bs pl rows n bo arr tx log builder msg fence first ->
lreach opcode h site x ->YN site(strlit "move_ether")args ->
Ybu x bs pl rows n bo arr tx log builder msg fence first/\
exists key,Ya x(strlit "originator")key/\YcL bs key/\
Ya x(strlit "beneficiary")(ev+n2w 240)%w/\YcL bs(ev+n2w 240)%w/\
args=[Var Local(strlit "originator");Var Local(strlit "beneficiary");Var Local(strlit "bal")].
Proof.
intros D boot Sys Hit U P M Eq B Loc Floor Order Time Init At Here.
pose proof(Yn _ _ _ _ _ _ Sys Hit)as Visit.
destruct(YaM _ _ _(proj1 B))as((Fr&_) &_).
assert(Sep:YcL bs(ev+n2w 240)%w).
{ destruct Fr as(Pf&Rf&_).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Early:forall q u,lreach opcode h q u ->lower<=clock u).
{ intros q u Trail.
pose proof(Yn _ _ _ _ _ _ Hit(Yac _ _ _ _ Trail))as T.
destruct(evaluate(main,start))as[r last]eqn:R;cbn in Time.
destruct(evaluate(q,u))as[v z]eqn:E.
exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(Ya6 _ _ _ _ _ _ _ _ T R E)(evaluate_clock _ _ _ _ E))). }
split.
2:{ destruct(YgTY input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args _ lower
D Visit U P M Eq B Loc Floor Order At Here(or_intror(or_introl eq_refl)) (Early _ _ At))
as(y&key&_&_&Addr&Orig&Key&_&Next).
exists key;refine(conj _(conj Key(conj _(conj Sep _)))).
- unfold Ya;rewrite(YiH(strlit "originator")Y2R y site x ltac:(vm_compute;reflexivity)Next);exact Orig.
- unfold Ya;rewrite(YiH(strlit "beneficiary")Y2R y site x ltac:(vm_compute;reflexivity)Next);exact Addr.
- pose proof(YfB _ _ _ _ _ _ At Here)as Arg.
destruct Arg as[<-|[]];reflexivity. }
refine(YgTo h x ev bs pl rows n bo arr tx log builder msg fence first site args M
(proj1(proj1(proj1(proj2(proj2 B)))))Fr Init _ At Here).
clear At Here x site args.
intros site x f args body ls rt z v At Here Name En Call Tables.
pose proof(Yac _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
assert(Bound:lower<=clock z).
{ destruct(evaluate(main,start))as[r last]eqn:R.
exact(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Hit Into)R Call)). }
destruct Name as[<-|[<-|[<-|[]]]].
- destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
exact(YgU3 x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b body ls rt v z Mx Bx Floor Addr En Call Tables).
- destruct(YST h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(_&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
exact(YgU0 input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Sep eq_refl
(Yel x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)).
- destruct(YgTY input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args _ lower
D Visit U P M Eq B Loc Floor Order At Here(or_introl eq_refl) (Early _ _ At))
as(y&key&_&_&Addr&Orig&Key&_&Next).
assert(Ax:Ya x(strlit "originator")key).
{ unfold Ya;rewrite(YiH(strlit "originator")Y2R y site x ltac:(vm_compute;reflexivity)Next);exact Orig. }
assert(Args:args=[Var Local(strlit "originator")]).
{ pose proof(YfB _ _ _ _ _ _ At Here)as Arg;destruct Arg as[<-|[<-|[]]];reflexivity. }
subst args.
exact(YgU4 input ctxt initial k x z key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v
D(Yn _ _ _ _ _ _ Visit Atx)Here U P Mx Tables Ax Key Floor En Call Bound).
Qed.
End QbYQ.

Module QOL.
Import Ast.
Import QT Qbk Qs5 Qa9.
Example move_initialized:
Ye7 Yd3 ProofBatch0087.Qs5.Y1b ProofBatch0087.Qs5.Yfjf(Yh guestFn_move_ether)=false.
Proof. vm_compute;reflexivity. Qed.
End QOL.

Module QbYR.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.

Import QT QEP QCB QU QaC QQ Qa8 Qab QJ QeI QbLk QaI Qaq QdF Qaz Qby Qee QlF QaW QB9 QbLm.
Open Scope N_scope.

Local Abbreviation move_body:= (Yh guestFn_move_ether).
Local Abbreviation copy_body:= (Yh guestFn_acct_copy).
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).

Import Parameters.

Theorem YgU6 {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret address:
let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbW en bs tx ->YbY en tx ->
(forall spec,List.In spec tx_rows ->YfW en tx spec) ->
Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Ya en(strlit "addr")address ->Yow tx address ->
evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->
R t/\YbW t bs tx/\YbY t tx/\
(forall spec,List.In spec tx_rows ->YfW t tx spec) /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a) /\
(forall a,YB msg 176 a ->memory t a=memory en a).
Proof.
intros R Map Layout Indexes Floor Links Order Buffer Before After Log Cap Addr Bounds Run.
refine(Yful en t bs pl rows n bo arr tx log builder msg fence first ret
Map Layout Indexes Floor Links Order Buffer Before After Log Cap _ Run).
intros from z hp row k At Key _ _ _ _ _ Width Lower.
pose proof(Yx1 en from address(proj1 Map)Addr At)as Exact.
change(FLOOKUP(locals from)(strlit "key")=Some(ValWord address))in Exact.
assert(Eq:k=address)by(unfold Ya in Key;rewrite Exact in Key;now injection Key).
subst k;left;rewrite Width.
destruct Bounds as[Low|High].
- left;left;lia.
- right;exact High.
Qed.

Theorem YgU7 {F}(en z t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first sender recipient ret:
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R z ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
Yow tx sender ->Yow tx recipient ->
Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t/\ forall a,YB msg 176 a ->memory t a=memory z a.
Proof.
intros R Map Live Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run.
pose proof(path_mapped _ _ _ _ Map Entered)as Ms.
destruct Live as(Layout&Indexes&Floor&Links).
pose proof(Ym3 en z move_body commit
(or_intror(or_intror eq_refl))(proj1 Map)Entered)as Bind.
assert(B:FLOOKUP(globals z)sk_key=Some(ValWord(YE bs)))
by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbE)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(Key:exists address,Ya z(strlit "addr")address/\Yow tx address).
{ destruct(YMQ en z sender recipient(proj1 Map)Sender Recipient Entered)as[From|To].
- exists sender;auto.
- exists recipient;auto. }
destruct Key as(address&Addr&Range).
destruct(YgU6 z t bs pl rows n bo arr tx log builder msg fence first
ret address Ms Layout Indexes Floor Links Order B Before After J C Addr Range Run)
as(New&NewIndexes&NewFloor&NewLinks&_&Message).
exact(conj(conj New(conj NewIndexes(conj NewFloor NewLinks)))Message).
Qed.
End QbYR.

Module QbYS.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.

Import QaA Qbd QY QT QCB QU Qan Qaj Qm5 QaH QQ Qab Qai Qbs QJ Qb9 QaI Qaq QdF Qas QG QaQ Qad Qbt Qcp.
Open Scope N_scope.

Local Abbreviation optional:= (Yh guestFn_get_account_optional).

Local Lemma block_read_table_after_record {F}(s:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp row:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->Yan s bs 72(Yx row) ->YaP s hp row ->
w2n bs+80<=w2n(Yx row).
Proof.
intros(h&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&Block&_&_&Group&_&Bounds)
Heap Slot Linked.
unfold Yo in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as<-.
assert(Member:List.In YaF(block_rows++[YaF]))
by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ old YaF Block Member)
as(pre&chosen&post&Old& ((_&Cell) &_)).
assert(InRow:List.In chosen((old++fresh)++warm))
by(apply in_or_app;left;apply in_or_app;left;rewrite Old;apply in_elt).
destruct(proj1 Group chosen InRow)as(Ready&Apart).
assert(Same:chosen=row).
{ apply(Ya7 s hp hp chosen row Ready(proj1 Linked));change(Yj s bs 72=Word(Yx chosen))in Cell;
pose proof(proj2 Slot)as Field;congruence. }
subst chosen.
assert(Gap:YS bs pl rows n bo arr tx log builder fence first(n2w 88) (w2n bs+80-88)).
{ left;left;unfold Ybq;right;right;right;right;right;auto. }
assert(Head:YZ row(Yx row)88)by(left;split;reflexivity).
pose proof(Apart _ _ _ _ Gap Head)as BoundsHead.
pose proof(proj1(Bounds bs 80 ltac:(left;left;left;split;reflexivity)))as Low.
pose proof(proj1 Ready)as Source.
unfold YU in BoundsHead;change(w2n(n2w 88:word 64))with 88 in BoundsHead;unfold sourceBase in Source;lia.
Qed.

Theorem YgU8 input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start optional s ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->lower<=clock t ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
w2n YG<=w2n bs ->Ya s(strlit "addr")addr ->YcL bs addr ->
evaluate(optional,s)=(Some(panSem.Return ret),t) ->
Ybu t bs pl rows n bo arr tx log builder msg fence first/\
forall a,YB msg 176 a ->memory t a=memory s a.
Proof.
intros D start At Releases Saved Low Live Sponge Key KeyRange Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map At)as Ms.
pose proof(proj1 Live)as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&_).
assert(TxRange:Yow tx addr).
{ destruct KeyRange as[Older|High];[left;lia|right;exact High]. }
refine(YfvD input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first addr
D At Releases Saved Low Live Sponge Key _ _ Run).
- intros u cap row Ready _ Slot _ Width;left;rewrite Width.
destruct TxRange as[Older|High];[left;left|right;exact High].
pose proof(proj1(proj2(proj2 Ready)) (Build_record_table 8 20 24 32)
(Yx row)(or_introl eq_refl)(proj2 Slot));lia.
- intros u cap row _ Ready Heap Slot Linked Width.
left;rewrite Width.
destruct KeyRange as[Older|High];[left;left|right;exact High].
pose proof(block_read_table_after_record u bs pl rows n bo arr tx log builder msg fence first cap row
(proj1 Ready)Heap Slot Linked);lia.
Qed.
End QbYS.

Module QbYT.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import QPD QbYR QbYS QT QCB QU QcR QrX Qan Qaj Qu4 Qm5 QaC QQ QbT Qa8 Qe8 QbLw Qab Qai QdW Qaf QJ Qaa QN Qaq QdF QG Qaz Qby Qbp Qam Q1R.
Open Scope N_scope.

Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).

Local Example get_declaration:
FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeH get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate Yi guestAst.

Import Parameters.
Theorem YgU9 input ctxt initial k en fin value lower a
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start move en ->R en ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
w2n YG<=w2n bs ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
YcL bs sender ->YcL bs recipient ->
Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
YB msg 176 a ->R fin/\memory fin a=memory en a.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap Cell.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>R x/\ memory x a=memory en a).
assert(Range:forall addr,YcL bs addr ->Yow tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
apply(YfvX en fin P value M(conj Live eq_refl));[| | | | |exact Whole].
- intros x y Same Domain Byte(Tables&Word);split.
+exact(Yel x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+now rewrite(f_equal fst Same:memory y=memory x).
- intros x((Tables&_) &_);destruct Tables as(hp&old&fresh&warm&Ptr&Al&Max&_);exists hp;auto.
- intros x y hp top Mx My((Tables&Idx&Floor&Links) &Word)Frame Upper _ _;split.
+exact(Yr0 x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+destruct Tables as(h&_&_&_&Ptr&_&_&_&_&_&End&Limit&_).
pose proof(Yc0 x hp h(table_heap_before _ _ _ _ Frame)Ptr)as Eq;subst h.
rewrite(table_older_words _ _ _ _ Frame a);[exact Word|unfold YB in Cell;lia].
- intros site args Here x body ls rt r y At(Tables&Word)Enter Run Flow.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YcF x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs&_&Lookup&_);pose proof(Yai x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in*.
assert(Out:R y/\forall p,YB msg 176 p ->memory y p=memory z p).
{ refine(Yf5o input ctxt initial k move en z y v bs pl rows n bo arr tx log builder msg fence first
D Root(YbK _ _ _ _ _ _ _ _ _ At Here Enter)
(Yel x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)Sponge _ Run).
intros u t val Visit Ready Read.
pose proof(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Visit Whole Read))as Time.
destruct(YfvS en u sender recipient(proj1 M)Visit Sender Recipient)as[From|To].
- exact(YgU8 input ctxt initial k u t val lower bs pl rows n bo arr tx log builder msg fence first sender
D(Yn _ _ _ _ _ _ Root Visit)Releases Saved Time Ready Sponge From SenderRange Read).
- exact(YgU8 input ctxt initial k u t val lower bs pl rows n bo arr tx log builder msg fence first recipient
D(Yn _ _ _ _ _ _ Root Visit)Releases Saved Time Ready Sponge To RecipientRange Read). }
exact(conj(proj1 Out)(eq_trans(proj2 Out a Cell)Word)).
- intros u last rv Seen(Ready&Word)Run.
destruct(YgU7 en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient(Range _ SenderRange)(Range _ RecipientRange)Order Buffer Before After Log Cap Seen Run)as(New&Upper).
exact(conj New(eq_trans(Upper a Cell)Word)).
Qed.
End QbYT.

Module QbYU.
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
Import Qjl Qeb QaB QbMa QbXO QbXQ Qcw Qar QT QU Qan Qaj QUm Qg6 QOd QQ QbT QsN QnT QMe Q47 Qab Qai QiL QJ Qac Qaa Qbj QaI QMy QN QG QaQ Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qar.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>Yam x bs pl rows n bo arr tx log builder msg fence first).

Definition YgUA(s t:state 64 F):=RM t/\YgR8 s t tx msg.
Lemma YgUB(s t:state 64 F):RM s ->Yl t=Yl s ->YgUA s t.
Proof. intros R E;exact(conj(proj1(YfxU bs pl rows n bo arr tx log builder msg fence first s t R E))(YgRA s t tx msg E)). Qed.
Lemma YgUC(s u t:state 64 F):YgUA s u ->YgUA u t ->YgUA s t.
Proof. intros(_&A)(B&C);exact(conj B(YgR9 s u t tx msg A C)). Qed.
Lemma YgUD(s t:state 64 F)hp:RM s ->RM t ->Yo s hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YgUA s t.
Proof. intros A B H D E Keep;exact(conj B(YgRC s t bs pl rows n bo arr tx log builder msg fence first hp A B H D E Keep)). Qed.
Lemma YgUE phase(s t:state 64 F)key:
RM s ->account_key_phase phase s tx key ->mapped s ->Ya s(strlit "addr")key ->
evaluate(YdX 8 "addr",s)=(None,t) ->
YgUA s t/\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Phase M A Run.
destruct(YfxX bs pl rows n bo arr tx log builder msg fence first phase s t key R Phase M A Run)as((T&_) &K).
split;[split;[exact T|]|exact K].
exact(YgRF s t bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" key
R T(or_introl eq_refl) (or_introl eq_refl)M A Run).
Qed.
Local Abbreviation Q:=YgUA.
Local Abbreviation Move:=YgUB.
Local Abbreviation Join:=YgUC.

Variables(root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->RM en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->Q en t.

Lemma YgUF(s t:state 64 F)key ret:
reached root start block_lookup_tail s ->RM s ->YeS s bs key ->Ya s(strlit "addr")key ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(Yph _ _ s t key ret Visit(proj1 Ms)Addr Run)
as[Frame|(mark&marked&before&done_&value&AtMark&Entry&Key&Write&Next&_&AtWitness&Read&Exit)].
- exact(Move s t Tables Frame).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Ms).
pose proof(Move s mark Tables Entry)as Start.
pose proof(proj1 Start)as Tm.
assert(Tz:RM marked).
{ destruct(Yif s mark bs key Entry Phase)as[(Linked&Lo&Hi)|Heap].
- exact(proj1(Y7g mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write)).
- exact(YdcL mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write). }
pose proof(conj Tz(YgRG mark marked bs pl rows n bo arr tx log builder msg fence first value Tm Tz Mm Write))as W.
pose proof(Move marked before Tz Next)as B.
pose proof(Witness before done_ ret AtWitness(proj1 B)Read)as End.
exact(Join s mark t Start(Join mark marked t W(Join marked before t B(Join before done_ t End(Move done_ t(proj1 End)Exit))))).
Qed.

Lemma YgUG(s t:state 64 F)key ret:
reached root start(Yh guestFn_get_account_optional)s ->RM s ->
account_key_phase true s tx key ->YeS s bs key ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Block Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=YmO(Yh guestFn_get_account_optional)).
destruct(YaD(YdX 8 "addr")tail s t ret eq_refl Run)as(u&Mark&Tail).
destruct(YgUE true s u key Tables Phase Ms Addr Mark)as(A&PhaseU).
apply(Join s u t A).
pose proof(proj1 A)as Ru.
pose proof(YZs s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YDr s u key Addr Mark)as Au.
destruct(Yx3 _ _ u t key ret AtTail(proj1 Mu)Au Tail)
as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(Move u t Ru Same).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Mu).
pose proof(Move u mark Ru Entry)as B.
pose proof(proj1 B)as Rm.
destruct(YgUE false mark marked key
Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(C&_).
pose proof(YZs mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(Yif u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
pose proof(YgUF marked last key value AtBlock(proj1 C)BlockZ
(YDr mark marked key AddrM MarkM)Read)as D.
exact(Join u mark t B(Join mark marked t C(Join marked last t D(Move last t(proj1 D)Exit)))).
Qed.
End Account.

Theorem YgUH input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YG<=w2n bs ->
forall key,account_key_phase true s tx key ->YeS s bs key ->Ya s(strlit "addr")key ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->
YgUA bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(YLL input ctxt initial k(Yh guestFn_get_account)s s t ret
(YgUA bs pl rows n bo arr tx log builder msg fence first s)
D Visit(reached_root _ _)(YgUB bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl)_ _ _ _ Run).
- intros u v E A;exact(YgUC bs pl rows n bo arr tx log builder msg fence first s u v A
(YgUB bs pl rows n bo arr tx log builder msg fence first u v(proj1 A)E)).
- intros u((hp&_&_&_&H&Al&Hi&B&T&Fm&Mf&End&_) &_).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next A Fr.
pose proof(YH0 u v bs pl rows n bo arr tx log builder msg fence first hp next(proj1 A)Fr)as Rv.
destruct Fr as[H _ _ _ _ _ Dom Byte Keep].
refine(YgUC bs pl rows n bo arr tx log builder msg fence first s u v A
(YgUD bs pl rows n bo arr tx log builder msg fence first u v hp(proj1 A)Rv H Dom Byte _)).
intros addr _;exact(Keep addr).
- intros en last v At Fr Ad A Opt.
refine(YgUC bs pl rows n bo arr tx log builder msg fence first s en last A _).
refine(YgUG bs pl rows n bo arr tx log builder msg fence first(Yh guestFn_get_account)s Ms _
en last key v At(proj1 A) (account_key_phase_frame true s en tx key Fr Kp)
(Yif s en bs key Fr Kb)(Ad key Ka)Opt).
intros x y rv AtW Rm Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxd input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
exact(YgUD bs pl rows n bo arr tx log builder msg fence first x y hp Rm
(YU7 input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)H Dom Be Keep).
Qed.
End QbYU.

Module QbYV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl QaA QbXS QbXP QbYU Qbd QT QU Qax Qan Qcs QbN Qm5 QgL QaH Qbb Qft Qai QfO Qbs Qaf QJ QeI Qb9 Qcq Qaij QaI QN QdF Qas QG QaQ Qad Qbt QaW Qcp.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.
Lemma transfer_low_key {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
Yam s bs pl rows n bo arr tx log builder msg fence first ->YbW s bs tx ->w2n key+27<=w2n bs+80 ->Yd5 s bs tx key.
Proof.
intros(hp&old&fresh&warm&H&Al&Lim&BT&Th&Fm&Msg&Top&BG&TG&Block&Tx&Warm&Group&ND&Bounds)((ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb)Low.
unfold Yo in Ha,Hb;rewrite H in Ha,Hb;injection Ha as<-;injection Hb as<-.
assert(O:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold Ybq;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_&Len&_).
assert(Carry:forall base specs items spec q,(forall r,List.In r items ->List.In r((old++fresh)++warm)) ->List.Forall2(YaR s base)specs items ->List.In spec specs ->
Yan s base(record_offset spec)(Yx q) ->YaP s hp q ->Yau q=20 ->Y69 hp q key).
{ intros base specs items spec q Side Re In Slot R Width;destruct(Ybl s base specs items spec Re In)as(pr&actual&po&Eq&Sa0&_).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready&Away).
assert(Same:q=actual)by(apply(Ya7 s hp hp q actual(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sa0);congruence).
subst actual;left;rewrite Width;destruct(Away _ _ _ _ O(or_introl(conj eq_refl eq_refl)))as[Sep|Sep];change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia. }
right;split.
- exists hp,a;split;[exact H|split;[exact Sa|split;[exact Ra|split;[exact Wa|]]]].
apply(Carry tx tx_rows fresh(Build_record_table 8 20 24 32)a);[intros;apply in_or_app;left;apply in_or_app;auto|exact Tx|left;reflexivity|exact Sa|exact Ra|exact Wa].
- exists hp,b;split;[exact H|split;[exact Sb|split;[exact Rb|split;[exact Wb|]]]].
apply(Carry bs(block_rows++[YaF])old YaF b);[intros;apply in_or_app;left;apply in_or_app;auto|exact Block|apply in_or_app;right;left;reflexivity|exact Sb|exact Rb|exact Wb].
Qed.

Local Abbreviation account:=(Yh guestFn_get_account).
Local Example account_heap_checked:YjS[]account=true/\YhI account=true/\
excludes_site YlQ Yl2 account=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem YgUI input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start account s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YG<=w2n bs ->Ya s(strlit "addr")key ->YcL bs key ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
covered_step s t tx msg.
Proof.
intros D start At U P Run Time Floor Addr Range(R&Ix&_&Links).
assert(Mode:Yd5 s bs tx key).
{ destruct Range as[Low|Hi];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first key R Ix Low)|now left]. }
destruct(YfZ s bs tx key Ix Mode)as(Tx&Bl).
destruct(YgUH input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run Time Floor key Tx Bl Addr R)as(_&Frame).
destruct R as(hp&_&_&_&H&_&Hi&_).
destruct account_heap_checked as(Marks&Pure&No).
pose proof(YP _ start(evaluate_decls_functions _ guestAst initial D)_ _ At)as C.
destruct(Yho account s t(w2n hp)ret C Marks Pure No
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))Run)as(top&Pt&Le&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Y4R s t tx msg hp top H Pt Le Dom Byte(marked_links s tx Links)Frame).
Qed.
End QbYV.

Module QbYW.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.

Import QbXP QbXO Qtz QY QT QU QrX QZ QoX QQ QgD Qbb Qb9 Qkk Qfi QlP QaI QbLg Qb32 QN Qaq Qas QaQ Qad QaW Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import finite_map.
Theorem YgUJ {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp spec r ret:
let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in
R s ->List.In spec tx_rows ->Yj s tx(record_offset spec)=Word(Yx r) ->
YaP s hp r ->Yo s hp ->
mapped s ->Ya s(strlit "t")(Yx r) ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
record_offset spec<>24 ->record_offset spec<>56 ->Yga s tx ->covered_step s t tx msg.
Proof.
intros R Layout Member Slot Linked Ptr Map T Run Diff24 Diff56 Links.
pose proof(proj1 Map)as Code.
destruct(Yfud s t bs pl rows n bo arr tx log builder msg fence first
hp spec r ret Layout Member Slot Linked Ptr Map T Run)as(Post&Cells&_).
assert(Stop:Yo t hp)
by(unfold Yo;rewrite(delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;auto)Code Run);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
refine(Y4R s t tx msg hp hp Ptr Stop(N.le_refl _)Domain Byte Links _).
refine(YgRB s t bs pl rows n bo arr tx log builder msg fence first Post Domain Byte _ _ _).
- destruct(Yd5u s t hp r ret(proj1 Linked)(proj2 Linked)Code T Run)as(Deleted&_).
assert(Contents:ret=ValWord(n2w 1) ->forall frontier row,Yo s frontier ->
YaR s tx spec row ->Ybe s frontier row ->
YYd t frontier(Yx row)(Yau row)(table_stride row)(table_arrays_at row)).
{ intros _ frontier row Heap Bind Ready.
pose proof(Yc0 s hp frontier Ptr Heap)as Id;subst frontier.
destruct Bind as((_&Cell) &_&_).
assert(Eq:row=r)by(apply(Ya7 s hp hp row r Ready(proj1 Linked));congruence).
now subst row. }
destruct(Yd4x s t bs pl rows n bo arr tx log builder msg fence first
transaction_fields spec(Yx r)ret Layout Member Slot Map T Run Contents)as(_&Keep&_).
destruct Layout as(h&old&fresh&warm&_&_&_&_&_&Floor&Top&Fit&_).
unfold Yj;apply(Keep fence(w2n first-w2n fence));[right;auto|].
unfold YB;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
- intros peer Kind;apply Cells;destruct Kind as[->| ->];cbn;lia.
- intros peer Kind cap other Heap Other Row b len a Seg Cell.
pose proof(Yc0 s hp cap Ptr Heap)as Id;subst cap.
assert(InPeer:List.In peer tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
assert(Different:peer<>spec)by(intro Eq;subst spec;destruct Kind as[->| ->];[apply Diff24|apply Diff56];reflexivity).
assert(Apart:Yav(YZ other)r).
{ exact(YeoY s bs pl rows n bo arr tx log builder msg fence first
hp spec peer r other Layout Ptr Member InPeer(not_eq_sym Different)Slot(proj1 Linked)Other(proj1 Row)). }
apply(YvG s t r hp ret(proj1 Linked)Code T Run).
intros(addr&size&Target&CellIn).
pose proof(Apart b len addr size Seg Target)as Disjoint.
unfold YU in Disjoint;unfold YB in*;lia.
Qed.
End QbYW.

Module QbYX.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.

Import QaA QbXS QbYW QbXP QbXR QY QT QSg QaC QgO QQ QQq Qab Qbs QJ QeI Qag Qb9 Qazx QaI QTr Qas QaQ Qad Qee QlF QaW Qcp.
Open Scope N_scope.

Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.

Theorem YgUK {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->YbW s bs tx ->YbY s tx ->
(forall spec,List.In spec tx_rows ->YfW s tx spec) ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
Yj s tx 32=Yj en tx 32 ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
reached clear_storage en journal_del s ->
evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->
covered_step s t tx msg.
Proof.
intros R Map Layout Indexes Floor Links Ts Outer Before After Log Cap Visit Run.
destruct(YW7 en s tx(proj1 Map)Visit Ts)as(tab&key&_&Field&Table&Operand).
destruct(Yect clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap Table Operand Visit Run)
as[Early|(z&last&value&Seen&Eval&Exit&Tables&T&K&Fields&Keep&
hp&stop&Ptr&Stop&Align&Span&Bs&Tx&Domain&Byte&Writes)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(YMc s t tx msg Early Domain Byte).
- assert(Frame:Yxi s z hp log).
{ intros a Low Away;exact(Writes a(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YJ).
{ left;left;unfold Ybq;right;right;right;left;right;split;reflexivity. }
destruct(YTo s z bs pl rows n bo arr tx log builder msg fence first
hp stop log YJ Layout Ptr Stop(proj1 Span)Own After Domain Byte(fun a Low Outside=>Frame a Low ltac:(lia)))as(Old&RowFrame).
assert(Slot:Yj z tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Field).
assert(Member:List.In storage_outer_row tx_rows)by(right;right;right;left;reflexivity).
destruct(YyS z bs pl rows n bo arr tx log builder msg fence first
storage_outer_row tab Tables Member Slot)as(h&row&Hp&Hi&Address&_&Ready&Apart).
unfold Yo in Stop,Hp;rewrite Stop in Hp;injection Hp as<-;subst tab.
assert(Selected:YaP z stop row).
{ destruct(RowFrame storage_outer_row Member(Links storage_outer_row Member))
as(h&current&H&Current&Linked).
change(Yj z tx 32=Word(Yx current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya7 z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
pose proof(path_mapped _ _ _ _ Map Seen)as M.
refine(YFU s z t tx msg _(YFU z last t tx msg _
(YMc last t tx msg(f_equal(@Yy F)Exit)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)))).
+refine(Y4R s z tx msg hp stop Ptr Stop(proj1 Span)Domain Byte(marked_links s tx Links)_).
exact(YgRH s z bs pl rows n bo arr tx log builder msg fence first hp log YJ
Layout Tables Ptr Own After Domain Byte(fun a Low Outside=>Frame a Low ltac:(lia))).
+exact(YgUJ z last bs pl rows n bo arr tx log builder msg fence first stop storage_outer_row row value
Tables Member Slot Selected Stop M T Eval ltac:(discriminate)ltac:(discriminate)
(marked_links z tx(fun spec I=>RowFrame spec I(Links spec I)))).
Qed.
End QbYX.

Module QKq.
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
Import QD6 QrX QwZ Qac Qag QaR Qaq Qbp QbXP QCe.
Open Scope N_scope.

Definition YK9 {F}(s t:state 64 F)bs tx msg fence first:=
covered_step s t tx msg/\YrJ s t bs tx msg fence first.

Lemma YuP {F}(s t:state 64 F)bs tx msg fence first:
Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->
YK9 s t bs tx msg fence first.
Proof.
intros D A B;exact(conj(YMc s t tx msg D A B)(YgRK s t bs tx msg fence first D A B)).
Qed.

Lemma YDp {F}(s x t:state 64 F)bs tx msg fence first:
YK9 s x bs tx msg fence first ->YK9 x t bs tx msg fence first ->
YK9 s t bs tx msg fence first.
Proof.
intros(C&R)(E&S);exact(conj(YFU s x t tx msg C E)(Yp2 s x t bs tx msg fence first R S)).
Qed.
End QKq.

Module QYh.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.


Import QaA QCe Qb6 QY QT QFr QU QrX QaC QgO QQ QgD QQq QR1 Qab Qbs QJ QeI Qb9 QiD Qb2w QiX Q0j QaI QJI QTr Qaq Qas QaQ Qad Qee QlF QaW Qcp Qae.
Open Scope N_scope.


Lemma YgUL {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->Yxi s t hp log ->
YrJ s t bs tx msg fence first.
Proof.
intros R H T Al Span Before After BG TG D B Write X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yid s bs tx msg fence first base X R RX)as Tables.
assert(J:O log YJ).
{ left;unfold base;left;left;unfold Ybq;right;right;right;left;right;split;reflexivity. }
split.
- apply(Yd0 t bs tx msg fence first O X(fun ptr len I=>or_intror I)).
exact(YU4 s t bs tx msg fence first hp stop O log Tables H T Al Span Before After J BG TG D B Write).
- intros b len I L p W.
destruct RX as(h&_&_&_&Ptr&_&_&_&TF&FM&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(Yc0 s hp h H Ptr)as Eq;subst h.
destruct(Bounds b len I)as(_&_&End);unfold YB in W;apply Write;lia.
Qed.

Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Import panProps.
Local Opaque evaluate.
Theorem YgUM {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->YbW s bs tx ->YbY s tx ->
(forall spec,List.In spec tx_rows ->YfW s tx spec) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
reached commit en jset s ->
(forall z hp row key,Ya s(strlit "key")key ->reached jset s(Yh guestFn_htab_set)z ->
Yo z hp ->Yj z tx 16=Word(Yx row) ->Ybe z hp row ->
Ya z(strlit "key")key ->Yau row=20 ->w2n tx+72<=w2n(Yx row) ->
YMI z hp row key) ->
evaluate(jset,s)=(Some(panSem.Return ret),t) ->
YrJ s t bs tx msg fence first.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Supported Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Limit&BsTx&TxFence&Fence&Msg&First&Block&Ts&_).
destruct(YyE en s tx(proj1 Map)Visit Ts)as(tab&key&value&_&Field&T&K&V).
destruct(YDf jset s s t hp log tab key value ret
(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V(reached_root _ _)Run)
as(z&last&rv&stop&count&At&Eval&End&_&Tab&Key&Value&Align&Span&_&
Names&Domain&Byte&Write).
assert(Stop:Yo z stop)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z/\YbW z bs tx).
{ apply(Yfua s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YJ).
{ left;left;unfold Ybq;right;right;right;left;right;split;reflexivity. }
destruct(YTo s z bs pl rows n bo arr tx log builder msg fence first
hp stop log YJ Tables Ptr Stop(proj1 Span)Own After Domain Byte
(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells&RowFrame).
assert(Slot:Yj z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(YyS z bs pl rows n bo arr tx log builder msg fence first
account_row tab(proj1 Layout)Member Slot)as(h&row&Hp&Hi&Address&RowBinding&Ready&Apart).
unfold Yo in Stop,Hp;rewrite Stop in Hp;injection Hp as<-;subst tab.
assert(Size:Yau row=20)by(exact(proj1(proj2 RowBinding))).
assert(Lower:w2n tx+72<=w2n(Yx row))by(exact(Floor account_row _ Member Field)).
pose proof(Supported z stop row key K At Stop Slot Ready Key Size Lower)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:YaP z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))
as(h&current&H&Current&Linked).
change(Yj z tx 16=Word(Yx current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya7 z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
refine(Yp2 s z t bs tx msg fence first _(Yp2 z last t bs tx msg fence first _
(YvF last t _ _ _ _ _ End))).
- refine(YgUL s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _).
+rewrite Names,!FLOOKUP_UPDATE;reflexivity.
+rewrite Names,!FLOOKUP_UPDATE;reflexivity.
+intros addr Low Away;exact(Write addr(or_introl Low)Away).
- intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yid z bs tx msg fence first base X(proj1 Layout)RX)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct Query as[Q|Q].
+destruct(Yf5c z last bs pl rows n bo arr tx log builder msg fence first O
transaction_fields account_row row stop key value rv Group BsR TxR MsgR Member Slot Row Stop Align Hi
Q MapZ Tab Key Value Eval)as(_&_&_&_&_&_&_&Post&Keep).
split;[exact(Yd0 last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Keep ptr len p(or_intror I)W).
+destruct(Yf5b false z last bs pl rows n bo arr tx log builder msg fence first O
transaction_fields account_row row stop key value rv Group BsR TxR MsgR Member Slot Row Stop Align Hi
Q MapZ Tab Key Value Eval)as(_&_&_&_&_&_&_&_&Post&Keep).
split;[exact(Yd0 last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Keep ptr len p(or_intror I)W).
Qed.
End QYh.

Module QbYY.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.

Import QaA QYh QCe Qb6 QY QT QSg QaC QgO QQ QgD QQq Qab Qbs QJ QeI Qb9 QiD Qb85 Qazx QaI QTr Qas QaQ Qad Qee QlF QaW Qcp.
Open Scope N_scope.

Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.

Theorem YgUN {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->YbW s bs tx ->YbY s tx ->
(forall spec,List.In spec tx_rows ->YfW s tx spec) ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
Yj s tx 32=Yj en tx 32 ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
reached clear_storage en journal_del s ->
evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->
YrJ s t bs tx msg fence first.
Proof.
intros R Map Layout Indexes Floor Links Ts Outer Before After Log Cap Visit Run.
destruct(YW7 en s tx(proj1 Map)Visit Ts)as(tab&key&_&Field&Table&Operand).
destruct(Yect clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap Table Operand Visit Run)
as[Early|(z&last&value&Seen&Eval&Exit&Tables&T&K&Fields&Keep&
hp&stop&Ptr&Stop&Align&Span&Bs&Tx&Domain&Byte&Writes)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(YgRK s t bs tx msg fence first Early Domain Byte).
- assert(Frame:Yxi s z hp log).
{ intros a Low Away;exact(Writes a(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YJ).
{ left;left;unfold Ybq;right;right;right;left;right;split;reflexivity. }
destruct(YTo s z bs pl rows n bo arr tx log builder msg fence first
hp stop log YJ Layout Ptr Stop(proj1 Span)Own After Domain Byte(fun a Low Outside=>Frame a Low ltac:(lia)))as(Old&RowFrame).
assert(Slot:Yj z tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Field).
assert(Member:List.In storage_outer_row tx_rows)by(right;right;right;left;reflexivity).
destruct(YyS z bs pl rows n bo arr tx log builder msg fence first
storage_outer_row tab Tables Member Slot)as(h&row&Hp&Hi&Address&_&Ready&Apart).
unfold Yo in Stop,Hp;rewrite Stop in Hp;injection Hp as<-;subst tab.
assert(Selected:YaP z stop row).
{ destruct(RowFrame storage_outer_row Member(Links storage_outer_row Member))
as(h&current&H&Current&Linked).
change(Yj z tx 32=Word(Yx current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya7 z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
pose proof(path_mapped _ _ _ _ Map Seen)as M.
refine(Yp2 s z t bs tx msg fence first
(YgUL s z bs pl rows n bo arr tx log builder msg fence first hp stop
Layout Ptr Stop Align Span Before After Bs Tx Domain Byte Frame)
(Yp2 z last t bs tx msg fence first _(YvF last t _ _ _ _ _ Exit))).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yid z bs tx msg fence first base X Tables RX)as Group.
destruct(Yf2D z last bs pl rows n bo arr tx log builder msg fence first
transaction_fields storage_outer_row(Yx row)value O(fun b len I=>or_introl I)
Group Member Slot M T Eval)as(Post&Saved&_).
+intros _ h r H Bind ReadyR.
destruct Bind as((_&Cell) &_&_).
change(Yj z tx 32=Word(Yx r))in Cell.
rewrite Slot in Cell;injection Cell as Id.
assert(Eq:r=row)by(exact(Ya7 z h stop r row ReadyR Ready(eq_sym Id))).
subst r;exact(proj2 Selected).
+split;[exact(Yd0 last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Saved ptr len p(or_intror I)W).
Qed.
End QbYY.

Module QbYZ.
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
Import Qjl QaA QbYV QCe Qb6 QT QU Qan Qaj Qm5 QgL QOd QQ QbT QsN QnT QVn Qab Qai QJ QiD Qaa QMI QaI QaR QMy QN Qaq QdF QG Qxe.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.



Theorem YgUO input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account_optional)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YG<=w2n bs ->
forall key,account_key_phase true s tx key ->YeS s bs key ->Ya s(strlit "addr")key ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->
YrJ s t bs tx msg fence first.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yid s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(W:YGj(Yh guestFn_get_account_optional)s
(fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first O/\frozen O bs s u)).
{ intros en last v AtW(Rm&Ro&Fz)Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxd input ctxt initial k en last lower bs hp nib v D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(Y1U en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
split;[exact(Yf5w en last bs tx msg fence first O hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep)|].
intros a T;rewrite(Keep a(proj1 T)(tracked_below en bs tx msg fence first O hp a Ro H T));exact(Fz a T). }
destruct(tri_optional_account_tables(Yh guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O
Ms(reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run)
as(Post&Own&Keep).
split;[exact(Yd0 t bs tx msg fence first O X(fun ptr len I=>or_intror I)Own)|].
intros b len I After a Word;apply Keep;split.
- pose proof RX as(_&_&_&_&_&_&_&BT&TF&FM&_);unfold YB in Word;lia.
- exists b,len;exact(conj(or_intror I)Word).
Qed.

Theorem YgUP input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YG<=w2n bs ->
forall key,account_key_phase true s tx key ->YeS s bs key ->Ya s(strlit "addr")key ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->
YrJ s t bs tx msg fence first.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yid s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
destruct(tri_account_tables_k input ctxt initial k(Yh guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O
D Visit(reached_root _ _)RM Tables BsR TxR MsgR Sponge key Kp Kb Ka
(witness_tri input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first O s D Visit U P Run Time Sponge P88)Run)
as(Post&Own&Keep).
split;[exact(Yd0 t bs tx msg fence first O X(fun ptr len I=>or_intror I)Own)|].
intros b len I After a Word;apply Keep;split.
- pose proof RX as(_&_&_&_&_&_&_&BT&TF&FM&_);unfold YB in Word;lia.
- exists b,len;exact(conj(or_intror I)Word).
Qed.

Theorem YgUQ input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YG<=w2n bs ->Ya s(strlit "addr")key ->YcL bs key ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
YrJ s t bs tx msg fence first.
Proof.
intros D start At U P Run Time Floor Addr Range(R&Ix&_&Links).
assert(Mode:Yd5 s bs tx key).
{ destruct Range as[Low|Hi];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first key R Ix Low)|now left]. }
destruct(YfZ s bs tx key Ix Mode)as(Tx&Bl).
exact(YgUP input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run Time Floor key Tx Bl Addr R).
Qed.
End QbYZ.

Module QbYa.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.

Import QbXS QbYX QbXP QY QT QbLd QaC QQ Qa8 QGU QeI Qac Qag QaI Qaz QbLi Qby QaQ Qee QlF QaW QB9 QKq QCe QbYY QYh QbYZ.
Open Scope N_scope.

Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yh guestFn_jdel).

Theorem YgUR {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbW en bs tx ->YbY en tx ->
(forall spec,List.In spec tx_rows ->YfW en tx spec) ->
Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->
YK9 en t bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Run.
set(P:=fun st=>R st/\YbW st bs tx/\YbY st tx/\
(forall spec,List.In spec tx_rows ->YfW st tx spec)).
assert(Same:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked);split.
- exact(YzE u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YEj u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(YhD u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*intros spec Member;exact(YA6 u v tx spec Data Dom Byte(Linked spec Member)). }
destruct(Yfuj en t ret(proj1 Map)Run)
as[Early|(caller&z&last&value&At&Seen&Entry&Eval&Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(YuP en t bs tx msg fence first Early Domain Byte).
- destruct(YS9 en caller(YH5)(strlit "jdel")Y6f
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))
as(Tables&Indexes&Ordered&Linked&Whole&Scratch&Message).
destruct(Same caller z(f_equal(@Yy F)Entry)(f_equal(@memaddrs 64 F)Entry)
(f_equal(@be 64 F)Entry)(conj Tables(conj Indexes(conj Ordered Linked))))as(TablesZ&IndexesZ&OrderedZ&LinkedZ).
assert(Outer:Yj z tx 32=Yj en tx 32).
{ change(Yj(Yl z)tx 32=Yj en tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof Ready as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Ts&_).
pose proof(Ym3 en z clear_storage journal_del
(or_intror(or_introl eq_refl))(proj1 Map)Seen)as Binding.
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))
by(rewrite Binding;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbE)))
by(rewrite Binding;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
refine(YDp en caller t bs tx msg fence first _(YDp caller z t bs tx msg fence first _
(YDp z last t bs tx msg fence first _(YuP last t bs tx msg fence first(f_equal(@Yy F)Exit)
(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit))))).
+exact(YgRL en caller YH5(strlit "jdel")Y6f
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity)).
+exact(YuP caller z bs tx msg fence first(f_equal(@Yy F)Entry)
(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)).
+exact(conj(YgUK en z last bs pl rows n bo arr tx log builder msg fence first value
Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval)
(YgUN en z last bs pl rows n bo arr tx log builder msg fence first value
Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval)).
Qed.
End QbYa.

Module QbYb.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.


Import QaA QbXS QbXP QbXR QY QT QFr QU QaC QQ QgD QQq Qab Qbs QJ QeI Qag Qb9 QiX Q0j QaI QJI QTr Qas QaQ Qad Qee QlF QaW Qcp.
Open Scope N_scope.

Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Import panProps.
Local Opaque evaluate.
Theorem YgUS {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->YbW s bs tx ->YbY s tx ->
(forall spec,List.In spec tx_rows ->YfW s tx spec) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
reached commit en jset s ->
(forall z hp row key,Ya s(strlit "key")key ->reached jset s(Yh guestFn_htab_set)z ->
Yo z hp ->Yj z tx 16=Word(Yx row) ->Ybe z hp row ->
Ya z(strlit "key")key ->Yau row=20 ->w2n tx+72<=w2n(Yx row) ->
YMI z hp row key) ->
evaluate(jset,s)=(Some(panSem.Return ret),t) ->
covered_step s t tx msg.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Supported Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Limit&BsTx&TxFence&Fence&Msg&First&Block&Ts&_).
destruct(YyE en s tx(proj1 Map)Visit Ts)as(tab&key&value&_&Field&T&K&V).
destruct(YDf jset s s t hp log tab key value ret
(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V(reached_root _ _)Run)
as(z&last&rv&stop&count&At&Eval&End&_&Tab&Key&Value&Align&Span&_&
Names&Domain&Byte&Write).
assert(Stop:Yo z stop)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z/\YbW z bs tx).
{ apply(Yfua s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YJ).
{ left;left;unfold Ybq;right;right;right;left;right;split;reflexivity. }
destruct(YTo s z bs pl rows n bo arr tx log builder msg fence first
hp stop log YJ Tables Ptr Stop(proj1 Span)Own After Domain Byte
(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells&RowFrame).
assert(Slot:Yj z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(YyS z bs pl rows n bo arr tx log builder msg fence first
account_row tab(proj1 Layout)Member Slot)as(h&row&Hp&Hi&Address&RowBinding&Ready&Apart).
unfold Yo in Stop,Hp;rewrite Stop in Hp;injection Hp as<-;subst tab.
assert(Size:Yau row=20)by(exact(proj1(proj2 RowBinding))).
assert(Lower:w2n tx+72<=w2n(Yx row))by(exact(Floor account_row _ Member Field)).
pose proof(Supported z stop row key K At Stop Slot Ready Key Size Lower)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:YaP z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))
as(h&current&H&Current&Linked).
change(Yj z tx 16=Word(Yx current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya7 z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
destruct(YeYX z last bs pl rows n bo arr tx log builder msg fence first
transaction_fields account_row row stop key value rv(proj1 Layout)Member Slot Row Stop Align Hi
Query MapZ Tab Key Value Eval)as(top&target&Pt&Le&_&_&_&TablesLast&_).
refine(YFU s z t tx msg _(YFU z last t tx msg _
(YMc last t tx msg(f_equal(@Yy F)End)(f_equal(@memaddrs 64 F)End)(f_equal(@be 64 F)End)))).
- refine(Y4R s z tx msg hp stop Ptr Stop(proj1 Span)Domain Byte(marked_links s tx Links)_).
exact(YgRH s z bs pl rows n bo arr tx log builder msg fence first hp log YJ
Tables(proj1 Layout)Ptr Own After Domain Byte(fun a Low Outside=>Write a(or_introl Low)ltac:(lia))).
- destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_).
refine(Y4R z last tx msg stop top Stop Pt(proj1 Le)D B
(marked_links z tx(fun spec I=>RowFrame spec I(Links spec I)))_).
exact(YgRI z last bs pl rows n bo arr tx log builder msg fence first account_row _ key value rv
(proj1 Layout)TablesLast Member ltac:(discriminate)ltac:(discriminate)Slot MapZ Tab Key Value Eval).
Qed.
End QbYb.

Module QbYc.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qbg QbYa QbYb QbXP QY QT QbLe QU QaC QQ Qa8 Qab QGU QJ QeI Qac Qag Qeu QbLk QbLj QaI QJI QN Qas Qaz Qby QaQ Qad Qee QlF QaW QB9 QKq QCe QbYY QYh QbYZ.
Open Scope N_scope.

Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).

Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:
FLOOKUP Yi(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate Yi arithmetic_reader.


Theorem YgUT {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbW en bs tx ->YbY en tx ->
(forall spec,List.In spec tx_rows ->YfW en tx spec) ->
Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
(forall before z hp row key,reached commit en jset before ->Ya before(strlit "key")key ->
reached jset before(Yh guestFn_htab_set)z ->
Yo z hp ->Yj z tx 16=Word(Yx row) ->Ybe z hp row ->
Ya z(strlit "key")key ->Yau row=20 ->w2n tx+72<=w2n(Yx row) ->YMI z hp row key) ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
YK9 en t bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st/\YbW st bs tx/\YbY st tx/\
(forall spec,List.In spec tx_rows ->YfW st tx spec) /\
YK9 en st bs tx msg fence first).
assert(Same:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked&Cov).
refine(conj(YzE u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables)
(conj(YEj u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data))
(conj _(conj _(YDp en u v bs tx msg fence first Cov(YuP u v bs tx msg fence first Data Dom Byte)))))).
- apply(YhD u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
- intros spec Member;exact(YA6 u v tx spec Data Dom Byte(Linked spec Member)). }
assert(Writers:Yxc commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yl u)u eq_refl eq_refl eq_refl Inv)as(Tables&Indexes&Ordered&Linked&Cov).
pose proof(Ym3 en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbE)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct(Yfub en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit(fun z hp row key=>Supported u z hp row key Visit)Eval)
as(New&NewIndexes&NewOrder&NewLinks&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(YDp en u v bs tx msg fence first Cov _))))).
exact(conj(YgUS en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit(fun z hp row key=>Supported u z hp row key Visit)Eval)
(YgUM en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit(fun z hp row key=>Supported u z hp row key Visit)Eval)).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))
by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(Y3O u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)
as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(YDp en u v bs tx msg fence first Cov _))))).
exact(YgUR u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval). }
destruct(YZV en t ret P Code Same Writers Run
(conj Ready(conj Reads(conj Floor(conj Links(YuP en en bs tx msg fence first eq_refl eq_refl eq_refl))))))
as(_&_&_&_&Cov);exact Cov.
Qed.
End QbYc.

Module QbYd.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.

Import QbYc QbXP QbYR QT QEP QCB QU QaC QQ Qa8 Qab QJ QeI QaI QdF Qaz Qby Qee QlF QaW QB9 QbLm QKq QCe QbYY QYh QbYZ.
Open Scope N_scope.

Local Abbreviation move_body:= (Yh guestFn_move_ether).
Local Abbreviation copy_body:= (Yh guestFn_acct_copy).
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).

Import Parameters.

Theorem YgUU {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret address:
let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbW en bs tx ->YbY en tx ->
(forall spec,List.In spec tx_rows ->YfW en tx spec) ->
Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Ya en(strlit "addr")address ->Yow tx address ->
evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->
YK9 en t bs tx msg fence first.
Proof.
intros R Map Layout Indexes Floor Links Order Buffer Before After Log Cap Addr Bounds Run.
refine(YgUT en t bs pl rows n bo arr tx log builder msg fence first ret
Map Layout Indexes Floor Links Order Buffer Before After Log Cap _ Run).
intros from z hp row k At Key _ _ _ _ _ Width Lower.
pose proof(Yx1 en from address(proj1 Map)Addr At)as Exact.
change(FLOOKUP(locals from)(strlit "key")=Some(ValWord address))in Exact.
assert(Eq:k=address)by(unfold Ya in Key;rewrite Exact in Key;now injection Key).
subst k;left;rewrite Width.
destruct Bounds as[Low|High].
- left;left;lia.
- right;exact High.
Qed.

Theorem YgUV {F}(en z t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first sender recipient ret:
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R z ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
Yow tx sender ->Yow tx recipient ->
Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t/\ YK9 z t bs tx msg fence first.
Proof.
intros R Map Live Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run.
pose proof(path_mapped _ _ _ _ Map Entered)as Ms.
destruct Live as(Layout&Indexes&Floor&Links).
pose proof(Ym3 en z move_body commit
(or_intror(or_intror eq_refl))(proj1 Map)Entered)as Bind.
assert(B:FLOOKUP(globals z)sk_key=Some(ValWord(YE bs)))
by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbE)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(Key:exists address,Ya z(strlit "addr")address/\Yow tx address).
{ destruct(YMQ en z sender recipient(proj1 Map)Sender Recipient Entered)as[From|To].
- exists sender;auto.
- exists recipient;auto. }
destruct Key as(address&Addr&Range).
destruct(YgU6 z t bs pl rows n bo arr tx log builder msg fence first
ret address Ms Layout Indexes Floor Links Order B Before After J C Addr Range Run)
as(New&NewIndexes&NewFloor&NewLinks&_&Message).
exact(conj(conj New(conj NewIndexes(conj NewFloor NewLinks)))
(YgUU z t bs pl rows n bo arr tx log builder msg fence first
ret address Ms Layout Indexes Floor Links Order B Before After J C Addr Range Run)).
Qed.
End QbYd.

Module QbYe.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import QbXS QbYV QbXP QbYd QbXO QT QCB QU QcR Qan Qaj Qu4 Qm5 QaC QbLu QQ QbT Qa8 Qe8 QbLw Qab Qai QdW Qaf QJ Qaa QN QdF QG Qaz Qby Qam Q1R QKq QCe QbYY QYh QbYZ.
Open Scope N_scope.

Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).

Local Example get_declaration:
FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeH get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate Yi guestAst.

Import Parameters.
Theorem YgUW input ctxt initial k en fin value lower
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start move en ->R en ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
w2n YG<=w2n bs ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
YcL bs sender ->YcL bs recipient ->
Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
R fin/\YK9 en fin bs tx msg fence first.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>R x/\ YK9 en x bs tx msg fence first).
assert(Range:forall addr,YcL bs addr ->Yow tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
apply(YfvX en fin P value M(conj Live(YuP en en bs tx msg fence first eq_refl eq_refl eq_refl)));[| | | | |exact Whole].
- intros x y Same Domain Byte(Tables&Word);split.
+exact(Yel x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+exact(YDp en x y bs tx msg fence first Word(YuP x y bs tx msg fence first Same Domain Byte)).
- intros x((Tables&_) &_);destruct Tables as(hp&old&fresh&warm&Ptr&Al&Max&_);exists hp;auto.
- intros x y hp top Mx My((Tables&Idx&Floor&Links) &Word)Frame Upper _ _;split.
+exact(Yr0 x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+pose proof(Yr0 x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame)as Post.
refine(YDp en x y bs tx msg fence first Word(conj _(Yxt x y bs tx msg fence first hp top Frame))).
destruct Frame as[Ptr Pt Al Span _ _ Dom Byte Old].
refine(Y4R x y tx msg hp top Ptr Pt(proj1 Span)
Dom Byte(marked_links x tx Links)_).
exact(YgRC x y bs pl rows n bo arr tx log builder msg fence first hp Tables(proj1 Post)
Ptr Dom Byte(fun a _=>Old a)).
- intros site args Here x body ls rt r y At(Tables&Word)Enter Run Flow.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YcF x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs&_&Lookup&_);pose proof(Yai x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in*.
split.
+exact(YfvT input ctxt initial k en fin _ lower site args
bs pl rows n bo arr tx log builder msg fence first sender recipient D Root Releases Saved Whole Low
Sponge Sender Recipient SenderRange RecipientRange Here x _ ls rt _ y At Tables Enter Run Flow).
+assert(Seen:reached move en account z)by exact(YbK _ _ _ _ _ _ _ _ _ At Here Enter).
assert(Key:exists key,Ya z(strlit "addr")key/\YcL bs key).
{ destruct(YQ9 en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;auto.
- exists recipient;auto. }
destruct Key as(key&Addr&Range0).
refine(YDp en x y bs tx msg fence first Word(YDp x z y bs tx msg fence first(YuP x z bs tx msg fence first eq_refl eq_refl eq_refl)_)).
exact(conj(YgUI input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D(Yn _ _ _ _ _ _ Root Seen)Releases Saved Run
(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Seen Whole Run))Sponge Addr Range0
(Yel x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables))
(YgUQ input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D(Yn _ _ _ _ _ _ Root Seen)Releases Saved Run
(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Seen Whole Run))Sponge Addr Range0
(Yel x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables))).
- intros u last rv Seen(Ready&Word)Run.
destruct(YgUV en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient(Range _ SenderRange)(Range _ RecipientRange)Order Buffer Before After Log Cap Seen Run)as(New&Upper).
exact(conj New(YDp en u last bs tx msg fence first Word Upper)).
Qed.
End QbYe.

Module QbYf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import QEh QIF QOL QbYT QgZ QeE Qcv QT Qah QU Qau QZ QaT Qaj Qa9 Qm5 QaC QxE Qca Qbk QQ Qa8 Qai Qc8 Qaf Qs5 QJ QN Qaq QdF QG Qaz Qby QaW QbXP QbYe Q98 QnT QKq.
Open Scope N_scope.

Local Abbreviation move:= (Yh guestFn_move_ether).

Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.


Theorem YgUX input ctxt s0 k lower en v t bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start move en ->evaluate(move,en)=(Some(panSem.Return v),t) ->lower<=clock t ->
Ybu en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
YcL bs sender ->YcL bs recipient ->
Ygd t/\Ybu t bs pl rows n bo arr tx log builder msg fence first/\YK9 en t bs tx msg fence first/\Yfu en t tx msg/\
(forall p,scratchStart<=w2n p ->YSj move en p ->memory t p=memory en p).
Proof.
intros D start U P Pro Whole Cut Live Journal Sender Recipient SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct ProofBatch0087.Qs5.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Good move_initialized Pro)as(q&st&Q&Init&Path).
pose proof(Yc5 Yd3 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YP _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YCd input ctxt s0 k st move en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yak _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YHN input ctxt s0 k st D Init)as(buf&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(YAH start st M(Yae _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YE block))by(apply YlF;lia).
assert(Order:Yaj block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yak _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yak _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)))by(rewrite(proj2(Yak _ _ CK _ _ _ _ C CapStable Path));exact Cap).
assert(Cell:YB msg 176(msg+n2w 32)%w).
{ unfold YB;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
destruct(YgU9 input ctxt s0 k en t v lower _ block pl rows n bo arr tx j builder msg fence first
sender recipient D Pro Live U P Whole Cut Sponge Sender Recipient SR RR Order Buf Before BeforeTx Log Cap0 Cell)
as((Post&_&_&Fields) &Same).
split.
- destruct Post as(hp&_&_&_&H&A&L&BT&TF&FM&MF&FH&_).
exists hp;split;[exact H|split;[change(2701132496<=w2n block)in Sponge;unfold sourceBase;lia|auto]].
- destruct(YgUW input ctxt s0 k en t v lower block pl rows n bo arr tx j builder msg fence first
sender recipient D Pro Live U P Whole Cut Sponge Sender Recipient SR RR Order Buf Before BeforeTx Log Cap0)as(Tables&Cov).
split;[exact Tables|split;[exact Cov|]].
split.
2:{ intros p High Witness.
exact(proj2(YfvY input ctxt s0 k en t v lower p block pl rows n bo arr tx j builder msg fence first
sender recipient D Pro Live U P Whole Cut Sponge Sender Recipient SR RR Order Buf Before BeforeTx Log Cap0 High Witness)). }
split;[exact Same|intros _;split;apply Fields;cbn[QaW.tx_rows List.In];tauto].
Qed.
End QbYf.

Module QbYg.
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
Import QjA QIF QbYF Qb7z QbYQ QbYf QbVz Qx2 Qtz Qiz QeE Qar Qcv QT Qah QU Qan QaJ Qa9 QQ Qa8 Qab Qai Qao QJ Qac Qag Qaa QN QdF Qa2 QG QbXP QnT QKq.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem destruct_move_site input ctxt initial k main start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
mapped start ->reached main start YA s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
Ycc s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Yyc s ev msg bs ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YN site(strlit "move_ether")args ->
QJ.entry_call x(strlit "move_ether")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Ygd z/\Ybu z bs pl rows n bo arr tx log builder msg fence first/\YK9 x z bs tx msg fence first/\Yfu x z tx msg/\
(forall p,scratchStart<=w2n p ->YSj body(set_locals ls(dec_clock x))p ->memory z p=memory x p).
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yel s h bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)as Ih.
destruct(YgU5 input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower
D Sys Hit U P Mh Eq(Yf6 s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)
Loc Floor Order Time Ih At Here)as(Ix&key&Sender&SR&Recipient&RR& ->).
pose proof(Yac _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")Ydj opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(Yak _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 Mh)Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))as Visit.
destruct(YgUX input ctxt initial k lower y v z bs pl rows n bo arr tx log builder msg fence first key(ev+n2w 240)%w
D U P Visit Call Bound(Yel x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)
Jx eq_refl eq_refl SR RR)as(Range&Tables&Cov&Records&High).
exact(conj Range(conj Tables(conj(YDp x y z bs tx msg fence first(YuP x y bs tx msg fence first eq_refl eq_refl eq_refl)Cov)
(conj(YgB x y z tx msg(Ygy x y tx msg eq_refl)Records)High)))).
Qed.

Theorem YgUY input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
mapped start ->reached main start YA s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
Ycc s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Yyc s ev msg bs ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
(forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->
List.In f(List.map strlit["emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->YN site f args ->
Ygd x ->Yfu s x tx msg ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Ygd z/\Yfu s z tx msg) ->
evaluate(YA,s)=(None,t) ->Yfu s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Writers Run.
refine(YgTi input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time _ Run).
intros h site f args x body ls rt v z Hit Eq[<-|Other]At Here Hx Rx En Call Bound.
2:{ exact(Writers h site f args x body ls rt v z Hit Eq Other At Here Hx Rx En Call Bound). }
destruct(destruct_move_site input ctxt initial k main start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound)as(Range&_&_&Records&_).
exact(conj Range(YgB s x z tx msg Rx Records)).
Qed.

Theorem YgUZ input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
mapped start ->reached main start YA s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
Ycc s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->
Yyc s ev msg bs ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yru msg tx s ->Yga s tx ->
(forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->
List.In f(List.map strlit["emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->YN site f args ->
Ygd x ->Yfu s x tx msg ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Ygd z/\Yfu s z tx msg) ->
evaluate(YA,s)=(None,t) ->Yfu s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links.
destruct(Y7d base s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout(proj1(proj2(proj2(proj2 B))))Orders Links)as(Init&Journal).
exact(YgUY input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal).
Qed.
End QbYg.

Module QbYh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import QIF QDo QbWU Qiz Ql3 Qcv QT Qah Qax Qce QrX Qap QaF Qaj Qcs QbN QcG QQ Qft Qy0 Qab QfO Qao QJ Qaa QN Qa2 QG Qad Qcp Qae.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).

Local Opaque evaluate Yi guestAst.


Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Definition emit_site(q:prog 64):=match q with
|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "emit_transfer_log")|_=>false end.
Local Example heap_checks:forallb(YaG emit_site QcG.writer_family)(functions guestAst)=true/\
YjS[]opcode=true/\YhI opcode=true/\excludes_site YlQ Yl2 opcode=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma YgUa {F}(h x:state 64 F)hp q args:
mapped h ->Yo h hp ->w2n hp<=w2n Yz ->
lreach opcode h q x ->YN q(strlit "emit_transfer_log")args ->
forall stop,Yo x stop ->w2n hp<=w2n stop.
Proof.
intros M H Hi Trail Here stop Stop.
destruct heap_checks as(Table&Marks&Pure&NoInit).
assert(NoReset:forall p y argv,reached opcode h p y ->YN p(strlit "mem_init")argv ->False).
{ intros p y argv Visit In;pose proof(YaT _ _(proj1 permanent_sponge_checks)_ _ _ _(proj1 M)NoInit Visit)as Off.
destruct p;cbn[YN]in In;try contradiction;destruct In as[->_];discriminate Off. }
assert(Mark:emit_site q=true)by(destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
destruct(Ym9 opcode h(w2n hp)(proj1 M)NoReset emit_site Table Marks Pure
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))q x(Yac _ _ _ _ Trail)Mark)as(u&Ptr&Bound).
rewrite(Yc0 x u stop Ptr Stop);exact(proj1 Bound).
Qed.

Lemma YgUb input ctxt s0 k h x z hp ev tx msg q args body ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start opcode h ->YH ev ->YF h ev ->
Yo h hp ->w2n hp<=w2n Yz ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
lreach opcode h q x ->YN q(strlit "emit_transfer_log")args ->
Ygd x ->
YiX x ev(fun p=>record_word x tx msg p \/p=(ev+n2w 88)%w) ->
QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
Ygd z/\Yfu x z tx msg.
Proof.
intros D start Root Fr Ev H Max Msg Tx Trail Here Range Layout En Call.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Mh.
pose proof(Yac _ _ _ _ Trail)as At.
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ At Here En)as Into.
pose proof(eq_trans(proj2(Yak _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)YvP At))Ev)as Ex.
pose proof(YgUa h x hp q args Mh H Max Trail Here)as Floor.
destruct En as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(emitter,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
assert(Fit:forall top,Yo y top ->w2n msg+176<=w2n top/\w2n tx+72<=w2n top).
{ intros top Ptr;specialize(Floor top Ptr);lia. }
assert(Back:forall p,record_word y tx msg p ->record_word x tx msg p).
{ intros p[A|(spec&Kind& [Slot|(top&r&base&len&Hp&Slot&Tr&Seg&Cell)])].
- now left.
- right;exists spec;auto.
- right;exists spec;split;[exact Kind|right].
exists top,r,base,len;exact(conj Hp(conj Slot(conj(YhG y x top r eq_refl eq_refl eq_refl Tr)(conj Seg Cell)))). }
assert(Ly:YiX y ev(fun p=>record_word y tx msg p \/p=(ev+n2w 88)%w)).
{ destruct Layout as(l&data&n&cap&Slot&Vec&Low&Gap&Pos&Size&End&Clear).
exists l,data,n,cap;refine(conj Slot(conj Vec(conj Low(conj Gap(conj Pos(conj Size(conj End _))))))).
intros p[W|R];apply Clear;auto. }
destruct(YgOZ input ctxt s0 k y z ev tx msg v D M(Yn _ _ _ _ _ _ Root Into)
Fr Ex Range Fit Ly Call)as(Post&Keep).
exact(conj Post(YgB x y z tx msg(Ygy x y tx msg eq_refl)Keep)).
Qed.
End QbYh.

Module QbYi.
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
Import QbXS QbXP QbXO QT Qax Qcs QbN QQ Qft QfO Qac Qcq QN QdF Qad.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Local Abbreviation warm:=(Yh guestFn_warm_address).
Local Abbreviation alive:=(Yh guestFn_is_account_alive).
Local Example checks:forall p,p=warm \/p=alive ->
YjS[]p=true/\YhI p=true/\excludes_site YlQ Yl2 p=true.
Proof. intros p[->| ->];vm_compute;repeat split;reflexivity. Qed.

Lemma YgUc(x y z:S)p v bs pl rows n bo arr tx log builder msg fence first:
p=warm \/p=alive ->mapped x ->Yl y=Yl x ->
Ybu x bs pl rows n bo arr tx log builder msg fence first ->
evaluate(p,y)=(Some(panSem.Return v),z) ->YgR8 y z tx msg ->covered_step x z tx msg.
Proof.
intros Name M E((hp&_&_&_&H&_&Hi&_) &_&_&Links)Run Fr.
destruct(checks p Name)as(Marks&Pure&No).
assert(C:code y=Yi)by(change(code(Yl y)=Yi);rewrite E;exact(proj1 M)).
assert(Ptr:Yo y hp)by(change(Yo(Yl y)hp);rewrite E;exact H).
destruct(Yho p y z(w2n hp)v C Marks Pure No
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Hi)))Run)as(top&Pt&Le&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Y4R x z tx msg hp top H Pt Le
(eq_trans Dom(f_equal(@memaddrs 64 _)E))(eq_trans Byte(f_equal(@be 64 _)E))
(marked_links x tx Links)(YgR9 x y z tx msg(YgRA x y tx msg E)Fr)).
Qed.
End QbYi.

Module QbYj.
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
Import QbXS QbXP QbYI QbYG QbXO QT Qap QaF QQ Qao QJ Qag QN QdF Qa2 QaN Qad.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).



Lemma YgUd(h x:S)ev bs pl rows n bo arr tx log builder msg fence first addr:
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
mapped h ->YF h ev ->YH ev ->R h ->(w2n addr+8<=w2n ev \/addr=(ev+n2w 88)%w \/addr=(ev+n2w 136)%w) ->
(forall q u f argv p ls rt z v,lreach opcode h q u ->YN q f argv ->
List.In f YgTq ->QJ.entry_call u f argv p ls rt ->
evaluate(p,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->
R u ->R z/\covered_step u z tx msg/\memory z addr=memory u addr) ->
caller_path emit_mark YgTr x opcode h ->
R x/\covered_step h x tx msg/\memory x addr=memory h addr.
Proof.
intros R M Ev Fr I Place Writers At.
set(P:=fun u:S=>R u/\covered_step h u tx msg/\memory u addr=memory h addr).
refine(YgTs h x ev P M Ev Fr
(conj I(conj(YMc h h tx msg eq_refl eq_refl eq_refl)eq_refl))_ _ _ At).
- intros s t E(T&A&Word).
pose proof(f_equal(@Yy _)E:Yy t=Yy s)as Data.
pose proof(f_equal(@memaddrs 64 _)E:memaddrs t=memaddrs s)as Dom.
pose proof(f_equal(@be 64 _)E:be t=be s)as Byte.
exact(conj(Yel s t _ _ _ _ _ _ _ _ _ _ _ _ Data Dom Byte T)
(conj(YFU h s t tx msg A(YMc s t tx msg Data Dom Byte))
(eq_trans(f_equal(fun d=>fst d addr)Data)Word))).
- intros s t Op Keep(T&A&Word).
pose proof(YgTn s t bs pl rows n bo arr tx log builder msg fence first Op T)as Post.
split;[exact Post|split;[|exact(eq_trans(Keep addr Place)Word)]].
destruct Op as(G&D&B&W).
destruct T as(Tables&_&_&Links).
pose proof Tables as(hp&_&_&_&H&_&Hi&_).
assert(Stop:Yo t hp)by(unfold Yo;now rewrite G).
refine(YFU h s t tx msg A(Y4R s t tx msg hp hp H Stop(N.le_refl _)D B(marked_links s tx Links)_)).
exact(YgRC s t bs pl rows n bo arr tx log builder msg fence first hp Tables(proj1 Post)
H D B(fun a _ E=>W a(N.le_trans _ _ _ E Hi))).
- intros q u f argv p ls rt z v Hit H Name En Run(T&A&Word).
destruct(Writers q u f argv p ls rt z v Hit H Name En Run T)as(Post&Cov&Keep).
exact(conj Post(conj(YFU h u z tx msg A Cov) (eq_trans Keep Word))).
Qed.
End QbYj.

Module QbYk.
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
Import Qbg QbYU QT QU Qan Qaj QOd QQ QbT QsN QnT Q47 Qab Qai QJ Qaa QXy QaI QMy QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




Import ListNotations.
Theorem YgUe input ctxt initial k en t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_is_account_alive)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YG<=w2n bs ->
forall key,account_key_phase true en tx key ->YeS en bs key ->Ya en(strlit "addr")key ->
Yam en bs pl rows n bo arr tx log builder msg fence first ->
YgUA bs pl rows n bo arr tx log builder msg fence first en t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Addr RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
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
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
assert(Mid:YgUA bs pl rows n bo arr tx log builder msg fence first en y).
{ pose proof(YgUB bs pl rows n bo arr tx log builder msg fence first en x RM eq_refl)as Ex.
refine(YgUC bs pl rows n bo arr tx log builder msg fence first en x y Ex _).
refine(YgUG bs pl rows n bo arr tx log builder msg fence first(Yh guestFn_is_account_alive)en Me _
x y key _ At(proj1 Ex) (account_key_phase_frame true en x tx key eq_refl Kp)
(Yif en x bs key eq_refl Kb)eq_refl B).
intros xx yy rv AtW Rm Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k xx D Where)as(bs' &nib&Found&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in Found;injection Found as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Whole Read)as Tl.
destruct(Yxd input ctxt initial k xx yy lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
exact(YgUD bs pl rows n bo arr tx log builder msg fence first xx yy hp Rm
(YU7 input ctxt initial k xx yy lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)H Dom Be Keep).
}
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YQ _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydk _(YbQ 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
refine(YgUC bs pl rows n bo arr tx log builder msg fence first en y _ Mid _).
pose proof(proj1 Mid)as(hp&_&_&_&Hp&_).
pose proof(YQ2 y last bs pl rows n bo arr tx log builder msg fence first(proj1 Mid)Data Dom Byte)as Tlast.
lazymatch goal with|- YgUA _ _ _ _ _ _ _ _ _ _ _ _ _ ?fin=>
refine(YgUC bs pl rows n bo arr tx log builder msg fence first y last fin _
(YgUB bs pl rows n bo arr tx log builder msg fence first last fin Tlast eq_refl))end.
refine(YgUD bs pl rows n bo arr tx log builder msg fence first y _ hp(proj1 Mid)
Tlast Hp Dom Byte _).
intros loc _ _;exact(f_equal(fun d=>fst d loc)Data).
Qed.
End QbYk.

Module QbYl.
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
Import QjA QbXO QbXQ QIQ QbXf Qar QY QT QU QVE QcA QZ QgL QQ QbP Qmc QN Qas QbHJ Qaz QaQ Qbt Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.

Import alignment.



Lemma YgUf {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b rv:
mapped s ->Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ya s(strlit "addr")(ev+n2w 240)%w ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return rv),t) ->
YdR t bs pl rows n bo arr tx log builder msg fence first/\YgR8 s t tx msg/\
(forall x,w2n Yz<=w2n x ->memory t x=memory s x).
Proof.
intros M(N&Ix&LF&LH)Addr E.
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YxN s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj s ev 168=Word(Yx a))by(rewrite TA;apply Ybp).
assert(S152:Yj s msg 152=Word(Yx a))by(rewrite TA,(proj1 Links);apply Ybp).
pose proof(proj2(proj2(proj1 LH)))as Idx.
destruct(Yfft s t o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a hp(ev+n2w 240)%w rv N Fr
Ix RM M Act S168 S152 Row Hp Al Lim Bytes Hi Fit Addr Idx E)as(_&Post&It).
pose proof(YfgU s t ev bs pl rows n bo arr tx log builder msg fence first(YE bs)a _ rv
Fr RM(proj1(proj2(proj1 LH)))M Act S168 S152 Addr E)as Cache.
refine(conj(conj Post(conj Cache It))(conj _(warm_address_above s t ev a hp _ rv Fr M Act S168 Row Hp Lim Addr E))).
destruct(YgRv s t ev a _ rv Fr M Act S168 Addr E)
as[Frame|(entry&fin&ret&Start&End&T&K&V&SetCall)].
- exact(YgRA s t tx msg Frame).
- pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&Warm&_).
destruct(Ybl _ _ _ _(Build_record_table 152 20 24 4)Warm(or_introl eq_refl))as(pre&item&rest&Eq& ((_&Slot) &_)).
change(Yj s msg 152=Word(Yx item))in Slot.
rewrite S152 in Slot;injection Slot as Same.
rewrite Same in T.
refine(YgRE s t entry fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item _ _ ret
Lay Post _ M Start End T K V SetCall).
right;left;rewrite Eq;apply in_elt.
Qed.
End QbYl.

Module QbYm.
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
Import Qjl QbJ Qbg QT QU Qaj QQ QbT QnT Qc5 Qab Qaf QOh QJ Qgr QgB Qaa QaI QN Qqd QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




Import ListNotations.
Theorem YgUg input ctxt s0 k s t ret addr bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_get_account)s ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->
forall key,account_key_phase true s tx key ->Ya s(strlit "addr")key ->
scratchStart<=w2n addr ->YSj(Yh guestFn_get_account)s addr ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
memory t addr=memory s addr.
Proof.
intros D start Root R key Kp Ka Floor Witness Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ C _ _ Root)as Cs.
destruct(Yd9N input ctxt s0 k s t ret D Root Run)as(args&ls&result&z&A&L&Get&HighK).
pose proof Run as Run1;rewrite YvS in Run1.
assert(R0:reached(Yh guestFn_get_account)s(DecCall(strlit "a")One(strlit "get_account_optional")[loc "addr"]
(Seq(If Yqn Ygf panLang.Skip)(panLang.Return(loc "a"))))s)by(rewrite<-YvS;exact(reached_root _ _)).
destruct(YJS _ _ _ _ _ _ _ _ _ _ R0 Run1)as(vs&b&ls1&rt&v&mid&last&A1&L1&Visit&Get1&_&_&_).
rewrite A in A1;injection A1 as<-.
rewrite Cs,L in L1;injection L1 as Eb Els _;subst b ls1.
assert(Same:(Some(panSem.Return v),mid)=(Some(panSem.Return result),z))by(rewrite<-Get1,<-Get;reflexivity).
injection Same as<- <-.
set(en:=set_locals ls(dec_clock s))in*.
pose proof(Ya6 _ _ _ _ _ _ _ _ Visit Run Get)as Tz.
pose proof L as L0;destruct(Yd1 _ _ _ _ _ _ _ _ optional_decl_k L0)as(m0& -> &Lm&_).
assert(Em:m0=key).
{ cbn[extra.OPT_MMAP eval]in A;unfold Ya in Ka;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Ka;rewrite Ka in A;injection A as E;exact(eq_sym E). }
subst m0.
pose proof(account_key_phase_frame true s en tx key eq_refl Kp)as Phase.
assert(Key:Ya en(strlit "addr")key)by(unfold Ya,en;cbn[set_locals locals];exact Lm).
assert(Ren:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R).
pose proof(Qaa.Yn _ _ _ _ _ _ Root Visit)as Ven.
rewrite(HighK addr Floor).
exact(Yf5W(Yh guestFn_get_account)s en mid key v addr bs pl rows n bo arr tx log builder msg fence first
(path_mapped _ _ _ _ Map Root)Visit Ren Phase Key Floor Witness Get).
Qed.

Lemma YgUh {F}(en t:state 64 F)ret a key bs pl rows n bo arr tx log builder msg fence first:
mapped en ->Yam en bs pl rows n bo arr tx log builder msg fence first ->
account_key_phase true en tx key ->Ya en(strlit "addr")key ->
scratchStart<=w2n a ->YSj(Yh guestFn_is_account_alive)en a ->
evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),t) ->
memory t a=memory en a.
Proof.
intros Me RM Kp Addr High Witness Run.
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
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
assert(Mid:memory y a=memory en a).
{ exact(Yf5W(Yh guestFn_is_account_alive)en x y key _ a bs pl rows n bo arr tx log builder msg fence first
Me At(Ycl en x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
(account_key_phase_frame true en x tx key eq_refl Kp)eq_refl High Witness B). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YQ _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydk _(YbQ 12)_ Check u last _(proj1 My)Rest)as Data.
exact(eq_trans(f_equal(fun d=>fst d a)Data)Mid).
Qed.
End QbYm.

Module QbYn.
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
Import Qjl QjA Q9z QbYi QbYV QbYj QbXP QbYE QbYg QbXh QbYO QbYP QbVz QbYk QbYl Qiz QdZ QT QU Qan QaJ QZ Qm5 QgL QQ QbT Qa8 QbP Qab Qai Qao QJ Qac Qag Qaa QN QdF Qa2 QG Qae QbXZ QbYm QbYI QaN.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Theorem YgUi input ctxt initial k main start(h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->reached main start opcode h ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
mapped start ->reached main start YA o ->eval o Yaq=Some(ValWord(n2w 255)) ->Yl h=Yl o ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
Yyc o ev msg bs ->w2n YG<=w2n bs ->Yaj bs tx ->
lower<=clock(snd(evaluate(main,start))) ->
Ybu o bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->
caller_path emit_mark YgTr x opcode h ->
forall addr,YgRc ev rec l addr ->Ybu x bs pl rows n bo arr tx log builder msg fence first/\covered_step o x tx msg/\memory x addr=memory o addr.
Proof.
intros D boot Sys Hit U P Map Site Fetch Eq Bo Loc Floor Order Time Io Journal At addr Watch.
destruct(YgRd input ctxt initial k main start h o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P Site Eq Bo Time addr Watch)as(High&Place&Witness).
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(Yf6 o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(Yel o h bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Io)as Init.
pose proof(Yn _ _ _ _ _ _ Sys Hit)as Visit.
destruct(YaM _ _ _(proj1 B))as((Fr&_) &_).
assert(Sep:YcL bs(ev+n2w 240)%w).
{ destruct Fr as(Pf&Rf&_).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Early:forall q u,lreach opcode h q u ->lower<=clock u).
{ intros q u Trail.
pose proof(Yn _ _ _ _ _ _ Hit(Yac _ _ _ _ Trail))as T.
destruct(evaluate(main,start))as[r last]eqn:R;cbn in Time.
destruct(evaluate(q,u))as[v z]eqn:E.
exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(Ya6 _ _ _ _ _ _ _ _ T R E)(evaluate_clock _ _ _ _ E))). }
enough(Both:Ybu x bs pl rows n bo arr tx log builder msg fence first/\covered_step h x tx msg/\memory x addr=memory h addr).
{ destruct Both as(Rx&Cov&Kept);split;[exact Rx|split].
- exact(YFU o h x tx msg(YMc o h tx msg(f_equal(@Yy _)Eq)
(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq))Cov).
- exact(eq_trans Kept(f_equal(fun u:S=>memory u addr)Eq)). }
refine(YgUd h x ev bs pl rows n bo arr tx log builder msg fence first addr M
(proj1(proj1(proj1(proj2(proj2 B)))))Fr Init Place _ At).
clear At x.
intros site x f args body ls rt z v At Here Name En Call Tables.
pose proof(Yac _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
assert(Bound:lower<=clock z).
{ destruct(evaluate(main,start))as[r last]eqn:R.
exact(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Hit Into)R Call)). }
pose proof(Witness _ _ _ _ Into Call Bound)as Safe.
destruct Name as[<-|Name].
{ destruct(destruct_move_site input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_&T&Cov&_&Keep).
exact(conj T(conj(proj1 Cov) (Keep addr High Safe))). }
destruct Name as[<-|[<-|[<-|[]]]].
- destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
split;[exact(YgU3 x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b body ls rt v z Mx Bx Floor Addr En Call Tables)|].
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(YgUf y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v
Mx(Yf6 o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
eq_refl Call)as(_&Frame&Keep).
split;[|exact(Keep addr High)].
exact(YgUc x y z _ v bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)Mx eq_refl Tables Call Frame).
- destruct(YST h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(_&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
split.
+exact(YgU0 input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Sep eq_refl
(Yel x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)).
+pose proof(Yel x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Ty.
assert(Mode:Yd5 y bs tx(ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(transfer_low_key y bs pl rows n bo arr tx log builder msg fence first _(proj1 Ty) (proj1(proj2 Ty))Low)|now left]. }
destruct(YfZ y bs tx _(proj1(proj2 Ty))Mode)as(Tx&Bl).
destruct(YgUe input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Tx Bl eq_refl(proj1 Ty))as(_&Frame).
split;[|exact(YgUh y z v addr _ bs pl rows n bo arr tx log builder msg fence first
Mx(proj1 Ty)Tx eq_refl High Safe Call)].
exact(YgUc x y z _ v bs pl rows n bo arr tx log builder msg fence first(or_intror eq_refl)Mx eq_refl Tables Call Frame).
- destruct(YgTY input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args _ lower
D Visit U P M Eq B Loc Floor Order At Here(or_introl eq_refl) (Early _ _ At))
as(y&key&_&_&Addr&Orig&Key&_&Next).
assert(Ax:Ya x(strlit "originator")key).
{ unfold Ya;rewrite(YiH(strlit "originator")Y2R y site x ltac:(vm_compute;reflexivity)Next);exact Orig. }
assert(Args:args=[Var Local(strlit "originator")]).
{ pose proof(YfB _ _ _ _ _ _ At Here)as Arg;destruct Arg as[<-|[<-|[]]];reflexivity. }
subst args.
split.
+exact(YgU4 input ctxt initial k x z key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v
D(Yn _ _ _ _ _ _ Visit Atx)Here U P Mx Tables Ax Key Floor En Call Bound).
+destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Ax;rewrite Ax in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in*end.
split.
2:{ pose proof(Yel x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc.
assert(Mode:Yd5 c bs tx key).
{ destruct Key as[Low|Hi];[exact(transfer_low_key c bs pl rows n bo arr tx log builder msg fence first _(proj1 Tc) (proj1(proj2 Tc))Low)|now left]. }
destruct(YfZ c bs tx _(proj1(proj2 Tc))Mode)as(Tx&Bl).
exact(YgUg input ctxt initial k c z v addr bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Into) (proj1 Tc)key Tx eq_refl High Safe Call). }
refine(YFU x c z tx msg(YMc x c tx msg eq_refl eq_refl eq_refl)_).
exact(YgUI input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first key
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor eq_refl Key
(Yel x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)).
Qed.

Theorem YgUj input ctxt initial k main start(h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->reached main start opcode h ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
mapped start ->reached main start YA o ->eval o Yaq=Some(ValWord(n2w 255)) ->Yl h=Yl o ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
Yyc o ev msg bs ->w2n YG<=w2n bs ->Yaj bs tx ->
lower<=clock(snd(evaluate(main,start))) ->
Ybu o bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->
lreach opcode h site x ->YN site(strlit "emit_transfer_log")args ->
forall addr,YgRb ev l addr ->covered_step o x tx msg/\memory x addr=memory o addr.
Proof.
intros D boot Sys Hit U P Map Site Fetch Eq Bo Loc Floor Order Time Io Journal At Here addr Watch.
exact(proj2(YgUi input ctxt initial k main start h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P Map Site Fetch Eq Bo Loc Floor Order Time Io Journal(YCw h x site args At Here)addr(or_introl Watch))).
Qed.
End QbYn.

Module QbYo.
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
Import QjA QIF QbYg QbYh QbXM QbXL QbWU Qb7z QbVz QHg Qx2 Qtz Qar Qcv QT Qan QaJ QfN Qbh QaF QQ Qa8 QbP Qai Qao QJ Qac Qaa QN Qa2 QG Qad Qbi QbYn QbXZ QY.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem YgUk input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
mapped start ->reached main start YA s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
Ycc s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->
Yyc s ev msg bs ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yru msg tx s ->Yga s tx ->
Yct s ev rec ->YjH s bs tx msg fence first ev ->
(forall h site args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YN site(strlit "htab_set")args ->
Ygd x ->Yfu s x tx msg ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Ygd z/\Yfu s z tx msg) ->
evaluate(YA,s)=(None,t) ->Yfu s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Packet Res Setter.
refine(YgUZ input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links _).
intros h site f args x body ls rt v z Hit Eq[<-|[<-|[]]]At Here Hx Rx En Call Bound.
2:{ exact(Setter h site args x body ls rt v z Hit Eq At Here Hx Rx En Call Bound). }
destruct(YaM _ _ _(proj1 B))as((Fr&_) &_).
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
assert(Msg:w2n msg+176<=w2n hp)by lia.
assert(Tx:w2n tx+72<=w2n hp)by lia.
pose proof(YgR1 s ev rec bs tx msg fence first hp Fr Packet Res Ptr Hi Msg Tx)as Seed.
destruct(Y7d base s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout(proj1(proj2(proj2(proj2 B))))Orders Links)as(Init&Journal).
pose proof(YgUj input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b site args lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time
Init Journal At Here)as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YFK s x ev l Slot(fun p Watch=>proj2(Prefix p Watch)))as Header.
destruct(proj1(Prefix _(or_introl eq_refl))hp Ptr)as(top&_&_&Words).
pose proof(YgR5 s x ev tx msg hp rec Fr Packet Ptr Seed Header Words)as Live.
assert(G:globals h=globals s)by exact(f_equal(@globals 64 _)Eq).
assert(Eh:YF h ev)by(unfold YF;rewrite G;exact Ev).
assert(Ph:Yo h hp)by(unfold Yo;rewrite G;exact Ptr).
destruct(YgUb input ctxt initial k h x z hp ev tx msg site args body ls rt v D
(Yn _ _ _ _ _ _ Sys Hit)Fr Eh Ph Hi Msg Tx At Here Hx Live En Call)as(Post&Keep).
exact(conj Post(YgB s x z tx msg Rx Keep)).
Qed.
End QbYo.

Module QbYp.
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
Import QjA QIF QbXP QbYM QbYo Qb7z Q6d QbVz Qx2 Qtz Qar Qcv QY QT QDa Qan QaJ QfN QaF QQ Qa8 QbP Qab Qai Qao QJ Qac QN Qa2 QG QHg.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem YgUl input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
mapped start ->reached main start YA s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
Ycc s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->
Yyc s ev msg bs ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yru msg tx s ->Yga s tx ->
YjH s bs tx msg fence first ev ->
(forall h site args x,reached main start opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YN site(strlit "htab_set")args ->
Ygd x ->Yfu s x tx msg ->
covered_step s x tx msg/\ (forall tab,Yj s ev 136=Word tab ->
forall p,YxS s tab ev p ->memory x p=memory s p)) ->
evaluate(YA,s)=(None,t) ->Yfu s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Prefix.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Yct s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
refine(YgUk input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Packet Log _).
intros h site args x body ls rt v z Hit Eq At Here Hx Rx En Call Bound.
destruct(YaM _ _ _(proj1 B))as((Fr&_) &_).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
assert(Msg:w2n msg+176<=w2n hp)by lia.
assert(Tx:w2n tx+72<=w2n hp)by lia.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(G:globals h=globals s)by exact(f_equal(@globals 64 _)Eq).
assert(Eh:YF h ev)by(unfold YF;rewrite G;exact Ev).
destruct(Prefix h site args x Hit Eq At Here Hx Rx)as(Cov&Cells).
destruct(YgTz s h x z ev rec tail bs tx msg fence first hp site args body ls rt v
Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr Msg Tx Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call)as(Post&Keep&_).
exact(conj Post(YgB s x z tx msg Rx Keep)).
Qed.
End QbYp.

Module QbYq.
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
Import Qbg QbYZ QCe QT QU Qan Qaj QQ QbT QsN QnT Q47 Qab Qai QJ Qaa QXy QaI QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




Import ListNotations.
Theorem YgUm input ctxt initial k en t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_is_account_alive)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YG<=w2n bs ->
forall key,account_key_phase true en tx key ->YeS en bs key ->Ya en(strlit "addr")key ->
Yam en bs pl rows n bo arr tx log builder msg fence first ->
YrJ en t bs tx msg fence first.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Addr RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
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
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
assert(Mid:YrJ en y bs tx msg fence first).
{ refine(Yp2 en x y bs tx msg fence first(YvF en x _ _ _ _ _ eq_refl)_).
pose proof(Ya6 _ _ _ _ _ _ _ _ At Whole B)as Tl.
exact(YgUO input ctxt initial k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P B ltac:(lia)Sponge key
(account_key_phase_frame true en x tx key eq_refl Kp)
(Yif en x bs key eq_refl Kb)eq_refl
(YQ2 en x bs pl rows n bo arr tx log builder msg fence first RM eq_refl eq_refl eq_refl)). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YQ _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydk _(YbQ 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
refine(Yp2 en y _ bs tx msg fence first Mid _).
lazymatch goal with|- YrJ y ?fin _ _ _ _ _=>
exact(YgRK y fin bs tx msg fence first Data Dom Byte)end.
Qed.
End QbYq.

Module QbYr.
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
Import QaA QjA QCe Qb6 QbXf QbN1 Qar QY QT QU QcA QZ QQ QbP QR1 Qac QiD Qmc QN Qas Qad Qcp Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.

Import alignment.



Lemma YgUn {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b rv:
mapped s ->Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ya s(strlit "addr")(ev+n2w 240)%w ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return rv),t) ->
YrJ s t bs tx msg fence first.
Proof.
intros M(N&Ix&LF&LH)Addr E.
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YxN s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj s ev 168=Word(Yx a))by(rewrite TA;apply Ybp).
assert(S152:Yj s msg 152=Word(Yx a))by(rewrite TA,(proj1 Links);apply Ybp).
destruct(YgRv s t ev a _ rv Fr M Act S168 Addr E)
as[Frame|(entry&fin&ret&Start&End&T&K&V&SetCall)].
- exact(YvF s t bs tx msg fence first Frame).
- refine(Yp2 s entry t bs tx msg fence first(YvF s entry _ _ _ _ _ Start)_).
refine(Yp2 entry fin t bs tx msg fence first _(YvF fin t _ _ _ _ _ End)).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yid entry bs tx msg fence first base X(Yg7 s entry bs tx msg fence first base Start RM)RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(Me:mapped entry)by(change(mapped(Yl entry));rewrite Start;exact M).
assert(Pe:Yo entry hp)by(change(Yo(Yl entry)hp);rewrite Start;exact Hp).
assert(Slot:Yj entry msg 152=Word(Yx a))by(change(Yj(Yl entry)msg 152=Word(Yx a));rewrite Start;exact S152).
pose proof(YhG s entry hp a(f_equal(@memory 64 _)Start)(f_equal(@memaddrs 64 _)Start)(f_equal(@be 64 _)Start)Row)as Re.
assert(Width:w2n(ev+n2w 240)%w+Yau a<=dimword 64)by(now rewrite Bytes).
destruct(YfyK entry fin bs tx msg fence first a hp(ev+n2w 240)%w(n2w 1)ret O BsR TxR MsgR Me Tables
(or_introl Slot)Re Pe(or_intror(conj Hi Width))T K V SetCall)as(Post&Keep&_).
split;[exact(Yd0 fin bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Keep ptr len p(or_intror I)W).
Qed.
End QbYr.

Module QbYs.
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
Import Qjl QjA Q9z QbYV QbYE QbYg QbXh QbYO QbYI QbYP QbYG QbVz QbYZ QbYq QCe QbYr Qiz QdZ QT QU Qan QaJ QZ Qm5 QgL QaN QQ QbT Qa8 QbP Qab Qai Qao QJ Qac Qag Qkm Qaa QN Qaq QdF Qa2 QG Qad Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Theorem YgUo input ctxt initial k main start(h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->reached main start opcode h ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
mapped start ->reached main start YA o ->eval o Yaq=Some(ValWord(n2w 255)) ->Yl h=Yl o ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
Yyc o ev msg bs ->w2n YG<=w2n bs ->Yaj bs tx ->
lower<=clock(snd(evaluate(main,start))) ->
Ybu o bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->
caller_path emit_mark YgTr x opcode h ->
forall base len,Yev o ev base len ->forall p,YB base len p ->memory x p=memory o p.
Proof.
intros D boot Sys Hit U P Map Site Fetch Eq Bo Loc Floor Order Time Io Journal At base len Seg p Cell.
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(Yf6 o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(Yel o h bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Io)as Init.
pose proof(Yn _ _ _ _ _ _ Sys Hit)as Visit.
destruct(YaM _ _ _(proj1 B))as((Fr&_) &_).
assert(Sep:YcL bs(ev+n2w 240)%w).
{ destruct Fr as(Pf&Rf&_).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Early:forall q u,lreach opcode h q u ->lower<=clock u).
{ intros q u Trail.
pose proof(Yn _ _ _ _ _ _ Hit(Yac _ _ _ _ Trail))as T.
destruct(evaluate(main,start))as[r last]eqn:R;cbn in Time.
destruct(evaluate(q,u))as[v z]eqn:E.
exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(Ya6 _ _ _ _ _ _ _ _ T R E)(evaluate_clock _ _ _ _ E))). }
destruct(proj1(proj2(proj1(proj2 Bo))))as(owns&Rt&Res).
destruct(Res ev rec(or_introl eq_refl)base len Seg)as(I&Above).
enough(Step:YrJ o x bs tx msg fence first)by exact(proj2(Step owns Rt)base len I Above p Cell).
clear I Above Cell Seg base len p Res owns Rt.
set(Pred:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first).
set(J:=fun u:S=>Pred u/\YrJ o u bs tx msg fence first).
refine(proj2(YgTs h x ev J M(proj1(proj1(proj1(proj2(proj2 B)))))Fr
(conj Init(YvF o h _ _ _ _ _ Eq))_ _ _ At)).
- intros u z E(T&A);split.
*exact(Yel u z _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)E)
(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)T).
*exact(Yp2 o u z _ _ _ _ _ A(YvF u z _ _ _ _ _ E)).
- intros u z Op _(T&A);split;[exact(YgTn u z _ _ _ _ _ _ _ _ _ _ _ _ Op T)|].
destruct Op as(G&Dm&Byte&W).
pose proof(proj1 T)as(hp&_&_&_&H&Al&Cap&_).
refine(Yp2 o u z _ _ _ _ _ A(Yxt u z _ _ _ _ _ hp hp _)).
constructor;try assumption;try now rewrite G.
*unfold Yo;now rewrite G.
*split;[apply N.le_refl|exact Cap].
*intros p E;apply W;exact(N.le_trans _ _ _ E Cap).
- clear At x.

intros site x f args body ls rt z v At Here Name En Call(Tables&Prev).
enough(Both:Pred z/\YrJ x z bs tx msg fence first)
by exact(conj(proj1 Both)(Yp2 o x z _ _ _ _ _ Prev(proj2 Both))).
pose proof(Yac _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
assert(Bound:lower<=clock z).
{ destruct(evaluate(main,start))as[r last]eqn:R.
exact(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Hit Into)R Call)). }
destruct Name as[<-|Name].
{ destruct(destruct_move_site input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_&T&Cov&_&Keep).
exact(conj T(proj2 Cov)). }
destruct Name as[<-|[<-|[<-|[]]]].
+destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
split;[exact(YgU3 x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b body ls rt v z Mx Bx Floor Addr En Call Tables)|].
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
refine(Yp2 x y z _ _ _ _ _(YvF x y _ _ _ _ _ eq_refl)_).
exact(YgUn y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v
Mx(Yf6 o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
eq_refl Call).
+destruct(YST h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(_&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
split.
*exact(YgU0 input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Sep eq_refl
(Yel x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)).
*pose proof(Yel x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Ty.
assert(Mode:Yd5 y bs tx(ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(transfer_low_key y bs pl rows n bo arr tx log builder msg fence first _(proj1 Ty) (proj1(proj2 Ty))Low)|now left]. }
destruct(YfZ y bs tx _(proj1(proj2 Ty))Mode)as(Tx&Bl).
refine(Yp2 x y z _ _ _ _ _(YvF x y _ _ _ _ _ eq_refl)_).
exact(YgUm input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Tx Bl eq_refl(proj1 Ty)).
+destruct(YgTY input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args _ lower
D Visit U P M Eq B Loc Floor Order At Here(or_introl eq_refl) (Early _ _ At))
as(y&key&_&_&Addr&Orig&Key&_&Next).
assert(Ax:Ya x(strlit "originator")key).
{ unfold Ya;rewrite(YiH(strlit "originator")Y2R y site x ltac:(vm_compute;reflexivity)Next);exact Orig. }
assert(Args:args=[Var Local(strlit "originator")]).
{ pose proof(YfB _ _ _ _ _ _ At Here)as Arg;destruct Arg as[<-|[<-|[]]];reflexivity. }
subst args.
split.
*exact(YgU4 input ctxt initial k x z key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v
D(Yn _ _ _ _ _ _ Visit Atx)Here U P Mx Tables Ax Key Floor En Call Bound).
*destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Ax;rewrite Ax in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in*end.
refine(Yp2 x c z _ _ _ _ _(YvF x c _ _ _ _ _ eq_refl)_).
exact(YgUQ input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first key
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor eq_refl Key
(Yel x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)).
Qed.
End QbYs.

Module QbYt.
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
Import QjA QIF QbXX QbXa QbYJ QbYp QbYn QbXL QbYI QbXZ Qb7z Q6d QbVz Qx2 Qtz Qar QY QT Qan QaJ QfN QaF QaN QQ Qa8 QbP Qab Qai QJ Qac Qkm Qaa QN Qaq QG QbYs Qcv Qcs Qa2 Qao QHg.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem YgUp input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
mapped start ->reached main start YA s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
Ycc s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->
Yyc s ev msg bs ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yru msg tx s ->Yga s tx ->
YjH s bs tx msg fence first ev ->
(forall h mid,reached main start opcode h ->Yl h=Yl s ->
caller_path emit_mark YgTr mid opcode h ->
forall b len,Yev s ev b len ->forall p,YB b len p ->
memory mid p=memory s p) ->
forall h site args x,reached main start opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YN site(strlit "htab_set")args ->
Ygd x/\YgRV s x ev tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log HeapKeep.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Yct s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
intros h site args x Hit Eq At Here.
destruct(YaM _ _ _(proj1 B))as((Fr&_) &_).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
assert(Msg:w2n msg+176<=w2n hp)by lia.
assert(Tx:w2n tx+72<=w2n hp)by lia.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
destruct(Y7d base s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout(proj1(proj2(proj2(proj2 B))))Orders Links)as(Init&Journal).
refine(YgTw h x site args(fun u=>Ygd u/\YgRV s u ev tx msg)Mh
_ _ _ At Here).
- intros u v Data Dom Be(Range&Pre).
split;[apply(Yb28 u v);[now rewrite(f_equal snd Data:globals v=globals u)|exact Range]|].
exact(YgRW s u v ev tx msg Data Dom Be Pre).
- intros mid Path.
pose proof(YgUi input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path)as Prefix.
split.
{ destruct(proj1(proj1(Prefix _(or_introl(or_introl eq_refl)))))as(top&_&_&_&Hp&Al&Max&BT' &TF' &FM' &MF' &FH' &_).
exists top;split;[exact Hp|split;[change(2701132496<=w2n bs)in Floor;unfold sourceBase;lia|exact(conj Max Al)]]. }
split;[exact(proj1(proj2(Prefix _(or_introl(or_introl eq_refl)))))|].
intros tab Pub p Cell.
destruct(YgRe s ev rec l hp tab p Packet Fr Ptr Slot Pub Cell)as[Watch|(base' &len&Seg&Word)].
+exact(proj2(proj2(Prefix p Watch))).
+exact(HeapKeep h mid Hit Eq Path base' len Seg p Word).
- intros q u argv body ls rt z v Trail Name En Call(_&Pre).
pose proof(YgUi input ctxt initial k main start h u s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(YCw h u q argv Trail Name))as Prefix.
pose proof(YFK s u ev l Slot(fun p Watch=>proj2(proj2(Prefix p(or_introl Watch)))))as Header.
pose proof(YgR1 s ev rec bs tx msg fence first hp Fr Packet Log Ptr Hi Msg Tx)as Seed.
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
exact(YgRX input ctxt initial k s h u z hp ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first q argv body ls rt v
D(Yn _ _ _ _ _ _ Sys Hit)Fr Eh Ptr Msg Tx Packet Seed Header
(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor)
(proj1(Prefix _(or_introl(or_introl eq_refl))))Trail Name En Call Pre).
Qed.

Theorem YgUq input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
mapped start ->reached main start YA s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
Ycc s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->
Yyc s ev msg bs ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yru msg tx s ->Yga s tx ->
YjH s bs tx msg fence first ev ->
(forall h mid,reached main start opcode h ->Yl h=Yl s ->
caller_path emit_mark YgTr mid opcode h ->
forall b len,Yev s ev b len ->forall p,YB b len p ->
memory mid p=memory s p) ->
evaluate(YA,s)=(None,t) ->Yfu s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log HeapKeep.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Yct s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
refine(YgUl input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log _).
intros h site args x Hit Eq At Here Hx Rx.
exact(proj2(YgUp input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log HeapKeep h site args x Hit Eq At Here)).
Qed.

Theorem YgUr input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
mapped start ->reached main start YA s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
Ycc s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->
Yyc s ev msg bs ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yru msg tx s ->Yga s tx ->
YjH s bs tx msg fence first ev ->
evaluate(YA,s)=(None,t) ->Yfu s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log.
refine(YgUq input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log _).
intros h mid Hit Eq Path.
destruct(Y7d base s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout(proj1(proj2(proj2(proj2 B))))Orders Links)as(Init&Journal).
exact(YgUo input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path).
Qed.
End QbYt.

Module QbYu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiV QT Qa3 QAT Qap QbU Qbu QaF Qh3 QaU QT3 QQ Qbm QkF Q3O QjR QJ QN QeV.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Definition YKi(ev a:word 64):=
forall i,List.In i[0;16;64;72;96;104;184;192] ->a<>(ev+n2w i)%w.

Lemma pop_word {F}(s t:state 64 F)ev r:
mapped s ->YH ev ->YF s ev ->evaluate(Yh guestFn_stack_pop,s)=(r,t) ->Yaf r ->
forall a,YKi ev a ->memory t a=memory s a.
Proof.
intros M Fr Ev Run Flow;destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(YCi s ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp&Sp).
destruct(YEq s t ev sp rv Ev Sp Run)as(_&_&Words).
intros a Low;apply Words;apply Low;cbn;auto.
- pose proof(YOG s t tag exn(proj1 M)Run)as Eq;intros;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma slot_word {F}(s t:state 64 F)f args p ls rt ev r:
Ydr Y7C f=true ->mapped s ->YF s ev ->YH ev ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
forall a,YKi ev a ->memory t a=memory s a.
Proof.
intros Name M Ev Fr Enter Run;set(en:=set_locals ls(dec_clock s))in*.
destruct mark_slot_programs as(Calls&Globals).
pose proof Enter as(vs&A&L&_);rewrite(proj1 M)in L.
pose proof(Ywf _ _ Calls f vs p ls rt Name L)as Check.
intros a Low;assert(Away:forall i,List.In i Y5y ->a<>(ev+n2w i)%w).
{ intros i I;apply Low;cbn in I|-*;tauto. }
pose proof(YBA p en ev _ _ a(proj1 M)Ev(YyU _ _ Globals) (Ywf _ _ Calls)Check Away)as Safe.
exact(YgR p en a(proj1 M)Safe(p,en)(reached_root _ _) (Qbu.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run).
Qed.

Lemma YgUs {F}(x z:state 64 F)ev f args p ls rt r:
mapped x ->YH ev ->YF x ev ->
Ydr(List.map strlit["stack_pop";"charge_gas";"pc_add";"credit_state_gas_refund";"charge_state_gas"])f=true ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
Yaf r ->forall a,YKi ev a ->memory z a=memory x a.
Proof.
intros M Fr Ev Name En Run Good a Away.
pose proof(proj1 M)as C.
assert(Far:forall i,List.In i[64;72;192] ->a<>(ev+n2w i)%w).
{ intros i I;apply Away;cbn in I|-*;tauto. }
apply Ymc in Name;cbn[List.map List.In]in Name.
destruct Name as[<-|[<-|[<-|[<-|[<-|[]]]]]].
- pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En QAT.YeXf)as ->.
exact(pop_word(set_locals ls(dec_clock x))z ev r M Fr Ev Run Good a Away).
- exact(slot_word x z(strlit "charge_gas")args p ls rt ev r eq_refl M Ev Fr En Run a Away).
- exact(slot_word x z(strlit "pc_add")args p ls rt ev r eq_refl M Ev Fr En Run a Away).
- pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YfZT)as ->.
destruct credit_writes_checked as(A&K&W).
exact(YGl(set_locals ls(dec_clock x))z ev _ _ r C Ev A K W credit_cw Run a Far).
- pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En QT3.charge_lookup)as ->.
destruct state_charge_writes_checked as(A&K&W).
exact(YGl(set_locals ls(dec_clock x))z ev _ _ r C Ev A K W charge_cw Run a Far).
Qed.
End QbYu.

Module QbYv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qbg QhY QDo QbXI QbYu Qiz QY QT Qce QaJ QZ Qap QaG QbU QaF QaU QAA QpP QQ QbT Qab QdW Qcg Qao QJ QaV Qac Qag Qkw QhT QN Qa2 Qam.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).


Lemma YgUt ev a:
YH ev ->Y4Z ev a ->YKi ev a/\(w2n a+8<=w2n ev+240 \/w2n ev+260<=w2n a).
Proof.
intros(_&Roof&_)Loc;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n a=w2n ev+112 \/w2n ev+280<=w2n a)by(destruct Loc as[->|A];[left;apply Off;lia|now right]).
split;[|lia].
intros i I E;apply(f_equal w2n)in E;cbn in I;rewrite Off in E by lia;lia.
Qed.

Theorem YgUu {F}(h t:state 64 F)ev r lower a:
mapped h ->YF h ev ->YH ev ->Y4Z ev a ->
(forall site f args x body ls rt v z,List.In f YMe ->
lreach opcode h site x ->YN site f args ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->memory z a=memory x a) ->
evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->memory t a=memory h a.
Proof.
intros M Ev Fr Watch Write Run Good Time.
destruct(YgUt ev a Fr Watch)as(Slots&MaskRange).
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(YpC _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YvP L))Ev). }
refine(YEc opcode h(fun u=>memory u a=memory h a)YOe YCt M _ _ _ destruct_checked r t eq_refl Run _).
- intros x y _ Eq _ _;now rewrite(f_equal fst Eq:memory y=memory x).
- intros q Check x o z L Px Body Flow.
refine(eq_trans _ Px).
pose proof(proj1 M)as C.
specialize(Active q x L).
apply orb_true_iff in Check as[Check|Sq].
+assert(Read:Ylx(fun _=>false)q=true).
{ destruct q;cbn[Ysu]in Check;try discriminate Check;
cbn[Qag.Ylx Qac.Ylx];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(Yf5 _ NoCalls q Read x z o(Yc2 _ _ _ _ C L)Body)as Eq.
rewrite(f_equal fst Eq:memory z=memory x);reflexivity.
+destruct q;try discriminate Sq.
lazymatch type of Sq with Yvn _ ?a ?e=true=>rename a into dstExp;rename e into valExp end.
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dstExp)as[[[dst]| |]|]eqn:A,(eval x valExp)as[v|]eqn:V;
try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YAb _ _ _ x ev dst v Sq Active A V)as(i&wv&In& -> & ->).
apply(proj2(proj2(YbH _ _ _ _ _ _ A V Body)));destruct In as[<-|[]];apply Slots;cbn;tauto.
- intros site f args Check Here x body ls rt o z L Px En Body Flow.
refine(eq_trans _ Px).
pose proof(Yac _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YCt in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[[Read|Gas]|Mask]|W].
+destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
pose proof(YbQ 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
rewrite(f_equal fst Eq:memory z=memory x);reflexivity.
+exact(YgUs x z ev f args body ls rt o Mx Fr(Active site x L)Gas En Body Flow a Slots).
+apply bool_decide_spec in Mask;subst f.
destruct En as(vs&_&Look&_);set(en:=set_locals ls(dec_clock x))in*.
destruct o as[[| | | |v|tag ex|evt]|];try contradiction Flow.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;rewrite(proj1 Mx)in Look.
exact(Ym7 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs body ls rt Look en z ex(proj1 Mx)Body). }
assert(D:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
apply(proj2(YwW en z ev v(proj1 Mx)(Active site x L)ltac:(lia)Body));lia.
+apply Ymc in W.
pose proof((proj1(List.forallb_forall _ _))YgRQ f W)as Quiet.
destruct(YcF _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
pose proof(YeU _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya6 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
exact(Write site f args x body ls rt v z W L Here En Body ltac:(lia)).
- destruct r;exact Good||contradiction.
Qed.

Theorem YgUv {F} main(start s t:state 64 F)ev rec lower:
Ya3 s ev rec ->reached main start YA s ->
eval s Yaq=Some(ValWord(n2w 255)) ->mapped start ->
YH ev ->w2n rec+104<=w2n ev ->lower<=clock(snd(evaluate(main,start))) ->
(forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->
List.In f YMe ->lreach opcode h site x ->YN site f args ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall a,Y4Z ev a ->memory z a=memory x a) ->
evaluate(YA,s)=(None,t) ->
YF t ev/\Yj t ev 112=Yj s ev 112/\
(forall x,w2n ev+280<=w2n x ->memory t x=memory s x).
Proof.
intros St Site Fetch M Fr Gap Time Write Call.
refine(YgQu main start s t ev rec St Site Fetch(path_mapped _ _ _ _ M Site)Fr Gap _ Call).
intros h y r Hit Eq Eval Good a Watch.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Hit))as End;rewrite Eval in End.
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1 St)).
rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s).
refine(YgUu h y ev r lower a(path_mapped _ _ _ _ M Hit)Ev Fr Watch _ Eval Good End).
intros site f args x body ls rt v z W L Here En Body Bound.
exact(Write h site f args x body ls rt v z Hit Eq W L Here En Body Bound a Watch).
Qed.
End QbYv.

Module QbYw.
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
Import Qjl QjA QbYg QbXh QbYF QbXY QbXI QbYv QbYm QHK QbVz QbYl Qiz QY QT QU Qus Qau Qan QaJ QZ QaF Qaj Qm5 QgL QQ QbT Qa8 QbP QnT Qab Qai Qao QJ Qac Qaa QN QdF Qa2 QG Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Lemma YgUw input ctxt initial k main start(h o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->reached main start opcode h ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
reached main start YA o ->Yl h=Yl o ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
lower<=clock(snd(evaluate(main,start))) ->
forall p,Y4Z ev p ->scratchStart<=w2n p/\w2n ev<=w2n p/\
forall q x y r,reached opcode h q x ->evaluate(q,x)=(r,y) ->lower<=clock y ->
YSj q x p.
Proof.
intros D boot Sys Hit U P Site Eq(N& ((Exec&Packet&Bank&Slot) &_) &_)Time p Watch.
assert(M:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)
(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))initial D)).
assert(Cut:lower<=clock o).
{ destruct(evaluate(main,start))as[r last]eqn:R;cbn in Time.
destruct(evaluate(YA,o))as[v z]eqn:E.
exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(Ya6 _ _ _ _ _ _ _ _ Site R E)(evaluate_clock _ _ _ _ E))). }
destruct(YyG boot o lower M(Yae _ _ _ D)U P
(Yn _ _ _ _ _ _ Sys Site)Cut)as(hp&fp&sp& (_&Fp&Sp) &_&_&_&Ord&_).
destruct Exec as(_& (base&cap&top&_&_&T&Le&_) &_).
rewrite Sp in T;injection T as<-.
destruct(YaM _ _ _ N)as(((Pf&Roof&_) &Gap&_) &_).
change scratchEnd with 2965299200 in Roof.
assert(Above:w2n ev<=w2n p).
{ destruct Watch as[->|Hi];[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia)|];lia. }
assert(Hi:scratchStart<=w2n p)by lia.
assert(Below:w2n sp<=w2n p)by lia.
split;[exact Hi|split;[exact Above|]].
apply(YgRa input ctxt initial k h p lower D U P(Yn _ _ _ _ _ _ Sys Hit)Hi).
rewrite(f_equal(@globals 64 _)Eq:globals h=globals o);exists fp,sp;auto.
Qed.

Theorem YgUx input ctxt initial k main start(o t:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
mapped start ->reached main start YA o ->eval o Yaq=Some(ValWord(n2w 255)) ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
Yyc o ev msg bs ->w2n YG<=w2n bs ->Yaj bs tx ->
lower<=clock(snd(evaluate(main,start))) ->
Ybu o bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->
(forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl o ->
List.In f(List.map strlit["emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->YN site f args ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall p,Y4Z ev p ->memory z p=memory x p) ->
evaluate(YA,o)=(None,t) ->
YF t ev/\Yj t ev 112=Yj o ev 112/\
(forall x,w2n ev+280<=w2n x ->memory t x=memory o x).
Proof.
intros D boot Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal Last Run.
destruct(YaM _ _ _(proj1 Bo))as((Fr&Gap&_) &_).
refine(YgUv main start o t ev rec lower(proj1(proj1(proj1(proj1(proj2 Bo)))))Site Fetch Map Fr Gap Time _ Run).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound addr Watch.
destruct(YgUw input ctxt initial k main start h o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P Site Eq Bo Time addr Watch)as(High&Place&Witness).
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(Yf6 o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(Yn _ _ _ _ _ _ Sys Hit)as Visit.
pose proof(Yac _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
pose proof(Witness _ _ _ _ Into Call Bound)as Safe.
destruct Name as[<-|[<-|[<-|[<-|Other]]]].
- destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(YgUf y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v
Mx(Yf6 o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
eq_refl Call)as(_&Frame&Keep).
exact(Keep addr High).
- destruct(YST h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(Ix&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Yim x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Ty.
assert(Sep:YcL bs(ev+n2w 240)%w).
{ destruct Fr as(Pf&Rf&_).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Mode:Yd5 y bs tx(ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(YoN y bs pl rows n bo arr tx log builder msg fence first _ Ty Low)|now left]. }
destruct(YfZ y bs tx _(proj2(proj2 Ty))Mode)as(Tx&Bl).
exact(YgUh y z v addr _ bs pl rows n bo arr tx log builder msg fence first
Mx(proj1 Ty)Tx eq_refl High Safe Call).
- destruct(YgTg input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D Visit U P M Eq B Loc Floor Order At Here En Call Bound)as(key&Key&Ix&Ax& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Ax;rewrite Ax in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in*end.
pose proof(Yim x c bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Tc.
assert(Mode:Yd5 c bs tx key).
{ destruct Key as[Low|Hi];[exact(YoN c bs pl rows n bo arr tx log builder msg fence first _ Tc Low)|now left]. }
destruct(YfZ c bs tx _(proj2(proj2 Tc))Mode)as(Tx&Bl).
exact(YgUg input ctxt initial k c z v addr bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Into) (proj1 Tc)key Tx eq_refl High Safe Call).
- destruct(destruct_move_site input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_&T&Cov&_&Keep).
exact(Keep addr High Safe).
- exact(Last h site f args x body ls rt v z Hit Eq Other At Here En Call Bound addr Watch).
Qed.
End QbYw.

Module QbYx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import QDo QbXM QbXV Qiz QT Qah Qce QZ Qap QfN QaF Qaj QQ Qy0 Qab Qf0 Qao QJ Qaa QN QdF Qa2 QG.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).

Local Opaque evaluate Yi guestAst.


Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Lemma YgUy {F}(s x:state 64 F)ev rec a:
Yct s ev rec ->YH ev ->YgR3 s x ev ->w2n ev<=w2n a ->
YiX x ev(fun p=>p=a \/p=(ev+n2w 88)%w).
Proof.
intros(tab&keys&nodes&ord&max&size&stride&_&_&_&
(l&data&n&cap&Slot& (Ptr&Len&Cap) &Floor&Gap&Pos&Fit&Top&_) &_)
(_&Roof&_) (Pub&Head)Above.
change scratchEnd with 2965299200 in Roof.
specialize(Head l Slot).
exists l,data,n,cap;split;[exact(eq_trans Pub Slot)|].
split;[unfold Yfa;repeat split;rewrite Head by(cbn;auto);assumption|].
refine(conj Floor(conj Gap(conj Pos(conj Fit(conj Top _))))).
intros p Choice Cell.
assert(High:w2n ev<=w2n p).
{ destruct Choice as[->| ->];[exact Above|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia]. }
destruct Cell as[(i&I& ->)|Range];[|lia].
assert(Bd:i<=16)by(cbn in I;lia).
rewrite Yq in High by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma YgUz input ctxt s0 k s h x z ev rec bs pl rows n bo arr tx log builder msg fence first q args body ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start opcode h ->YH ev ->YF h ev ->
Yct s ev rec ->YgR3 s x ev ->
Ybu x bs pl rows n bo arr tx log builder msg fence first ->
lreach opcode h q x ->YN q(strlit "emit_transfer_log")args ->
QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
forall a,w2n ev<=w2n a ->memory z a=memory x a.
Proof.
intros D start Root Fr Ev Packet Header Tables Trail Here En Call a Above.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Mh.
pose proof(Yac _ _ _ _ Trail)as At.
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ At Here En)as Into.
pose proof(eq_trans(proj2(Yak _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)YvP At))Ev)as Ex.
destruct En as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(emitter,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct Tables as((top&old&fresh&warm&Ptr&A&Hi&BT&TF&FM&MF&FH&_) &_&_&Links).
pose proof Fr as(Pf&_).
assert(High:scratchStart<=w2n a)by lia.
exact(YgRT input ctxt s0 k y z ev top v a D M
(Yn _ _ _ _ _ _ Root Into)Fr Ex Ptr Hi(or_intror High)
(YgUy s x ev rec a Packet Fr Header Above)Call).
Qed.
End QbYx.

Module QbYy.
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
Import QjA QIF QbXX QbXa QbYJ QbYp QbYn QbXL QbYI QbXZ Qb7z Q6d QbVz Qx2 Qtz Qar QY QT Qan QaJ QfN QaF QaN QQ Qa8 QbP Qab Qai QJ Qac Qkm Qaa QN Qaq QG QbYs Qcv Qcs Qa2 Qao QbYt QbYw QbYx QbYM QZ QHg.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem YgV0 input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
mapped start ->reached main start YA s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
Ycc s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->
Yyc s ev msg bs ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yru msg tx s ->Yga s tx ->
YjH s bs tx msg fence first ev ->
evaluate(YA,s)=(None,t) ->Yfu s t tx msg/\
YF t ev/\Yj t ev 112=Yj s ev 112/\
(forall x,w2n ev+280<=w2n x ->memory t x=memory s x).
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Run.
split;[exact(YgUr input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Run)|].
destruct(Y7d base s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout(proj1(proj2(proj2(proj2 B))))Orders Links)as(Init&Journal).
refine(YgUx input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower
D Sys U P M Site Fetch B Loc Floor Order Time Init Journal _ Run).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound p Watch.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Yct s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaM _ _ _(proj1 B))as((Fr&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
assert(Above:w2n ev<=w2n p).
{ destruct Watch as[->|Hi];[|lia].
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Name as[<-|[<-|[]]].
- pose proof(YgUi input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(YCw h x site args At Here))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YFK s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
exact(YgUz input ctxt initial k s h x z ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first site args body ls rt v
D(Yn _ _ _ _ _ _ Sys Hit)Fr Eh Packet Header
(proj1(Prefix _(or_introl(or_introl eq_refl))))At Here En Call p Above).
- destruct(YgUp input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log
(fun h' mid H E Path=>YgUo input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YgTz s h x z ev rec tail bs tx msg fence first hp site args body ls rt v
Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call)as(_&_&Keep).
exact(Keep p Above).
Qed.
End QbYy.

Module QbYz.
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
Import QGb Qjg QbSR QbND QbTB Qb9E QT Qa3 QU FirstDirectRows QQ QsN Q47 Qab Qai Qg7 Q2b QJ QaV Qcd Qac QJ8 Qaa QaI QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation original:=(Yh guestFn_get_storage_original).



Theorem YgV1 input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first
addr value v ws item kb sp watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->
reached main sys Yco before ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ya9 start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yz ->
YlB sp(globals mark) ->scratchStart<=w2n watch ->w2n sp<=w2n watch ->mapped mark ->
Yam mark bs pl rows n bo arr tx log builder msg fence first ->
YbF mark ws item kb bs pl rows n bo arr tx log builder msg fence first ->
YeS mark bs addr ->Ya mark(strlit "addr")addr ->
evaluate(Yh guestFn_record_pre_state_read,mark)=(Some(panSem.Return value),marked) ->
Yl before=Yl marked ->
evaluate(Yco,before)=(Some(panSem.Return v),done_) ->lower<=clock done_ ->
memory done_ watch=memory mark watch.
Proof.
intros D start main Map Base Sys Visit U P Work Bs Limit Ptr High Bound Mk Tk Cache Key K Write Next Read End.
assert(PtrB:YlB sp(globals before)).
{ rewrite(f_equal(@globals 64 _)Next:globals before=globals marked).
unfold YlB,scratch_key.
rewrite(YbG(strlit "scratch_ptr")_(@YmP HostMemory(strlit "scratch_ptr"))
(Yh guestFn_record_pre_state_read)ltac:(vm_compute;reflexivity)mark marked _(proj1 Mk)Write).
exact Ptr. }
pose proof(Yfyi mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
Cache Key Mk K Write)as Ck.
pose proof(YcK marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
pose proof(proj1 Cb)as(hp&Heap&_&Lim&_&WC).
rewrite(YgIt input ctxt s0 k sys before hp lower ws item done_ v sp(w2n watch)bs
D Map Base Sys Visit U P Work Heap Lim WC Bs Limit PtrB High Bound Read End watch(N.le_refl _)).
rewrite(f_equal(@memory 64 _)Next:memory before=memory marked).
exact(Yf5U mark marked bs pl rows n bo arr tx log builder msg fence first value Tk Mk Write watch High).
Qed.

Theorem YgV2 input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first
addr v ws item kb sp watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->
reached main sys original c ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ya9 start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yz ->
YlB sp(globals c) ->scratchStart<=w2n watch ->w2n sp<=w2n watch ->
Yam c bs pl rows n bo arr tx log builder msg fence first ->
YbF c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
YeS c bs addr ->Ya c(strlit "addr")addr ->
evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->memory t watch=memory c watch.
Proof.
intros D start main Map Base Sys At U P Work Bs Limit Ptr High Below R Cache Key Addr Run Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys At))as M.
destruct(YZB original c c t addr v(reached_root _ _) (proj1 M)Addr Run)
as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- now rewrite(f_equal(@memory 64 _)Frame:memory t=memory c).
- rewrite(f_equal(@memory 64 _)Exit:memory t=memory done_),<-(f_equal(@memory 64 _)Entry:memory mark=memory c).
pose proof(YaO _ _ _ _ AtWitness)as Bound;rewrite Run,Read in Bound;cbn[snd]in Bound.
refine(YgV1 input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first
addr value v ws item kb sp watch D Map Base Sys(Yn _ _ _ _ _ _ At AtWitness)U P Work Bs Limit
ltac:(rewrite(f_equal(@globals 64 _)Entry:globals mark=globals c);exact Ptr)High Below(path_mapped _ _ _ _ M AtMark)_
(YcK c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
(Yif c mark bs addr Entry Key)K Write Next Read ltac:(lia)).
exact(YhH c mark _ _ _ _ _ _ _ _ _ _ _ _ R(f_equal(@memory 64 _)Entry)(f_equal(@globals 64 _)Entry)
(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry)).
Qed.
End QbYz.

Module QbZ0.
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
Import QbN6 QGb Qjg QbMc QbMb QvS Qqp QDI QbN5 QbND QbMu QbEh QbNC QbEi QbEg Qar QT QBn QU Qbf QdI FirstDirectRows Qvz QrP Qh3 QaC Qsz QQ Qa8 QsN Q47 Qab QJ Qac QJ8 QN Qa2 Qaz Qby QFg Qay Qamn Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Theorem YgV3 {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb:
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped c ->Ya c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
YbF c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
YeS c bs addr ->G c ->R c ->evaluate(Yfv,c)=(Some(panSem.Return v),t) ->
exists mid last,lreach Yfv c YBh mid/\
evaluate(YBh,mid)=(Some(panSem.Return v),last) /\Yl t=Yl last/\
((forall sp,YlB sp(globals c) ->YlB sp(globals mid)) /\
(forall a,scratchStart<=w2n a ->memory mid a=memory c a)) /\
Ya mid(strlit "addr")addr/\YeS mid bs addr/\YbF mid ws cache kb bs pl rows n bo arr tx log builder msg fence first/\G mid/\R mid.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run.
pose proof(proj1 M)as C.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[Yfv Yh guestFn_get_storage body]in Run.
destruct(Ywr Yfv c c t _ _ _ _ _ v(lr0 _ _)Run)
as(b&ls&rt&val&z1&last&En&Run1&L&Tail& ->).
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YDP)as ->.
set(c1:=set_locals ls(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YEU c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(Yjp c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in*.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid&Mark&End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
-
pose proof(YjV bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof Rc0 as(hp&_&_&_&_&_&Lim&_&TF&FM&MF&FH&_).
assert(Bound:w2n(YE bs)+52<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;destruct Order;lia).
pose proof(lrs _ _ _ _ _ _ L(l_seql _ _ _))as Site.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Site))as Mx.
destruct(YbC _ _ x1 mid None Mark Logic.I)as(vs&b2&ls2&rt2&rv&y&A&D&E&_& ->).
lazymatch type of Mark with evaluate(panLang.Call _ _ ?xs,_)=_=>
assert(Enter:QJ.entry_call x1(strlit "htab_set")xs b2 ls2 rt2)end.
{ exists vs;exact(conj A(conj D(Y2u _ _ _ _ _ Mark))). }
pose proof(YeXs c x1 _ _ _ b2 ls2 rt2 bs pl rows n bo arr tx log builder msg fence first _ _
M Rc0 Sk Order(N.le_refl _) (N.le_refl _)Site(conj eq_refl eq_refl)(or_introl eq_refl)Enter)as Ready.
split.
+intros sp Ptr;unfold YlB,scratch_key.
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)Enter Qvz.YeYw)as ->.
change(FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord sp)).
rewrite(eq_trans(YV4(set_locals ls2(dec_clock x1))y _(proj1 Mx)E(strlit "scratch_ptr")ltac:(cbn;tauto))
(f_equal(fun gs=>FLOOKUP gs(strlit "scratch_ptr"))G1));exact Ptr.
+intros a High;exact(eq_trans(YfaL x1 y _ b2 ls2 rt2 rv _ _ Mx Enter Ready E a High)
(U1 a(or_intror(N.le_trans _ _ _ Bound High)))).
- split.
+destruct(YbC _ _ x1 mid None Mark Logic.I)as(vs&p2&ls2&rt2&v2&u2&_&_&_&_& ->).
change(Ya x1(strlit "addr")addr);apply Yat;[discriminate|exact Addr].
+split.
{ pose proof(YjV bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(YhH c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHm c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(YfyQ c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1
(Yif c c1 bs addr eq_refl Key))as Kz.
exact(YfyR x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YE bs)
(YhH z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)
(Yif z1 x1 bs addr eq_refl Kz) (YQ _ _ _ _ Run1 M) (YaS _ _ _)Mark). }
assert(Mx:mapped x1)by exact(YQ _ _ _ _ Run1 M).
assert(Gx:G x1).
{ apply(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(YXt head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M
(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)
PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
split.
*pose proof(Y2t c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(YcK c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
exact(Yfyh head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ws cache kb Gx
(YcK z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)Order Mx(YaS _ _ _)Mark).
*refine(Yfyf head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items
Mx After Order Gx _(YaS _ _ _)Mark).
apply(YcN z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YEa c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1
(YcN c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)).
Qed.
End QbZ0.

Module QbZ1.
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
Import QGb Qjg QbMb QbYz QvS QbZ0 Qqp QbEi QbNI Qar QT QU QrP QaC QQ Qa8 QsN Q47 Qab Qai QJ QaV Qcd QJ8 Qaa QN Qa2 QG Qaz Qby Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.


Theorem YgV4 input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb sp watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->
reached main sys Yfv c ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ya9 start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yz ->
YlB sp(globals c) ->scratchStart<=w2n watch ->w2n sp<=w2n watch ->
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
Ya c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
YbF c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
YeS c bs addr ->
G c ->R c ->evaluate(Yfv,c)=(Some(panSem.Return v),t) ->lower<=clock t ->memory t watch=memory c watch.
Proof.
intros D start main Map Base Sys At U P Work Bs Limit Ptr High Below builder G R Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys At))as M.
destruct(YgV3 head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb
M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run)as(mid&last&L&End&Close& (Sp&Mem) &A&Km&Cm&Gm&Rm).
rewrite(f_equal(@memory 64 _)Close:memory t=memory last),<-(Mem watch High).
pose proof(Yac _ _ _ _ L)as Visit.
destruct(Yfze Yfv c mid last addr v Visit(proj1(path_mapped _ _ _ _ M Visit))A End)
as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- now rewrite(f_equal(@memory 64 _)Frame:memory last=memory mid).
- rewrite(f_equal(@memory 64 _)Exit:memory last=memory done_),<-(f_equal(@memory 64 _)Entry:memory mark=memory mid).
pose proof(YaO _ _ _ _ AtWitness)as Bound;rewrite Run,Read in Bound;cbn[snd]in Bound.
exact(YgV1 input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first
addr value v ws cache kb sp watch D Map Base Sys(Yn _ _ _ _ _ _ At AtWitness)U P Work Bs Limit
ltac:(rewrite(f_equal(@globals 64 _)Entry:globals mark=globals mid);exact(Sp sp Ptr))High Below(path_mapped _ _ _ _ M AtMark)
(YjV bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head mark
(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop mid mark Entry Gm))
(YcK mid mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cm)
(Yif mid mark bs addr Entry Km)K Write Next Read ltac:(lia)).
Qed.
End QbZ1.

Module QbZ2.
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
Import Qbg Q0R QHK QbVz QbMx QbTk QdZ QY QT QU Qzu QAT QZ Qap QlI QgL QQ QjV Qag Qjh QN Qa2 Qay Qzw.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

 
Definition Yq4(ev cm kb:word 64):Prop:=
(w2n(cm+n2w 32)%w+8<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) /\
w2n kb+32<=w2n(cm+n2w 32)%w.

Lemma YgV5(s:state 64 HostMemory.HostMemory)ev bs pl rows n bo arr tx log builder msg fence first kb:
YH ev ->w2n kb+32<=w2n bs ->
YdR s bs pl rows n bo arr tx log builder msg fence first ->
Yyc s ev msg bs ->
exists cm target,Yj s ev 112=Word cm/\Yj s cm 32=Word target/\
Yq4 ev cm kb/\Yd5 s bs tx target.
Proof.
intros(Lo&_&_)Low Ix(cm&target&Ptr&Cell&Key&Place).
exists cm,target;split;[exact Ptr|split;[exact Cell|split]].
- change(scratchStart<=w2n ev)in Lo.
pose proof(proj1 Ix)as(hp&_&_&_&_&_&Max&BT&TF&FM&MF&FH&_).
change(w2n hp<=scratchStart)in Max.
destruct Place as[->|High];unfold Yq4;[rewrite Yq by(pose proof(w2n_lt hp);lia)|];lia.
- destruct Key as[Before|High];[exact(YoN s bs pl rows n bo arr tx log builder msg fence first target Ix Before)|now left].
Qed.

Lemma YgV6 {F}(h x:state 64 F)ev cm target kb:
mapped h ->YH ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
Yq4 ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
lreach(Yh guestFn_op_sload)h YfyA x ->
Ya x(strlit "target")target.
Proof.
intros M Fr Ev Kb Fit(Top&Away)Ptr Cell L.
pose proof(proj1 M)as C.
pose proof(Ytu ev Fr)as(End&Lo).
change scratchEnd with 2965299200 in End.
assert(Small:scratchStart<dimword 64)by(vm_compute;reflexivity).
cbn[Yh guestFn_op_sload body]in L.
apply YgU in L;destruct L as[[E0 _]|(b1&ls1&rt1&v1&z1&En1&Run1&_&_&L)];[discriminate E0|].
destruct(YeXg h b1 ls1 rt1 v1 z1 ev C Ev En1 Run1)as(G1&D1&B1&C1&M1).
set(x1:=set_var(strlit "kv")v1(set_locals(locals h)z1))in L.
apply YlP in L;destruct L as[[E0 _]|(v2&Ev2&_&L)];[discriminate E0|].
cbn[eval]in Ev2;change(FLOOKUP(globals z1)(strlit "evm_key_buf")=Some v2)in Ev2;rewrite G1,Kb in Ev2;injection Ev2 as<-.
set(x2:=set_var(strlit "key")(ValWord kb)x1)in L.
apply YeD in L;destruct L as[[E0 _]|[L|(x3&E3&L)]];[discriminate E0|destruct(call_leaf _ _ _ _ _ L)as(E0&_);discriminate E0|].
destruct(YeXi x2 x3 _ _ kb(eq_trans C1 C)ltac:(unfold x2;lk;reflexivity)ltac:(lia)E3)as(G3&D3&B3&C3&L3&M3).
assert(Mx:mapped x3).
{ split;[exact(eq_trans C3(eq_trans C1 C))|rewrite D3;change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]. }
assert(Ex:FLOOKUP(globals x3)(strlit "ev")=Some(ValWord ev))by(rewrite G3;change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));now rewrite G1).
assert(Off:forall i,i<=112 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Px:Yj x3 ev 112=Word cm).
{ unfold Yj;rewrite M3 by(right;rewrite Off by lia;lia);change(memory z1(ev+n2w 112)%w=Word cm).
rewrite M1;[exact Ptr|intros E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia]. }
assert(Cx:Yj x3 cm 32=Word target).
{ unfold Yj;rewrite M3 by(now right);change(memory z1(cm+n2w 32)%w=Word target).
rewrite M1;[exact Cell|intros E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia]. }
apply YlP in L;destruct L as[[E0 _]|(v4&Val&_&L)];[discriminate E0|].
assert(V:[v4]=[ValWord target]).
{ apply(Yfau x3 ev cm target _ Mx Fr Ex Px Cx).
change(eval x3 YHy=Some v4)in Val;cbn[OPT_MMAP];now rewrite Val. }
injection V as ->.
unfold Ya;lazymatch type of L with lreach ?root _ _ _=>
rewrite(YiH(strlit "target")root _ _ _ ltac:(vm_compute;reflexivity)L)end.
lk;reflexivity.
Qed.

Lemma YVj {F}(h x:state 64 F)ev cm target kb:
mapped h ->YH ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
Yq4 ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
lreach(Yh guestFn_op_sstore)h YoM x ->
Ya x(strlit "target")target.
Proof.
intros M Fr Ev Kb Fit(Top&Away)Ptr Cell L.
pose proof(proj1 M)as C.
pose proof(Ytu ev Fr)as(End&Lo).
change scratchEnd with 2965299200 in End.
assert(Small:scratchStart<dimword 64)by(vm_compute;reflexivity).
cbn[Yh guestFn_op_sstore body]in L.
apply YeD in L;destruct L as[[E0 _]|[L|(u&Require&L)]];[discriminate E0|destruct(call_leaf _ _ _ _ _ L)as(E0&_);discriminate E0|].
assert(Data:Yy u=Yy h).
{ destruct(YbC _ _ _ _ _ Require Logic.I)as(vs&pc&ls&rt&val&mid&Args&Look&Call&_& ->).
rewrite C in Look.
exact(YbQ 8(strlit "require_not_static")ltac:(vm_compute;reflexivity)vs pc ls rt Look(set_locals ls(dec_clock h))mid _ C Call). }
pose proof(f_equal fst Data:memory u=memory h)as Mu.
pose proof(f_equal snd Data:globals u=globals h)as Gu.
pose proof(evaluate_code_invariant _ _ _ _ Require)as Cu.
pose proof(proj1(evaluate_invariants _ _ _ _ Require))as Du.
apply YgU in L;destruct L as[[E0 _]|(b0&ls0&rt0&v0&z0&En0&Run0&_&_&L)];[discriminate E0|].
destruct(YeXg u b0 ls0 rt0 v0 z0 ev(eq_trans Cu C)ltac:(now rewrite Gu)En0 Run0)as(G0&D0&B0&C0&M0).
set(x0:=set_var(strlit "kv")v0(set_locals(locals u)z0))in L.
apply YgU in L;destruct L as[[E0 _]|(b1&ls1&rt1&v1&z1&En1&Run1&_&_&L)];[discriminate E0|].
destruct(YeXg x0 b1 ls1 rt1 v1 z1 ev(eq_trans C0(eq_trans Cu C))
ltac:(change(FLOOKUP(globals z0)(strlit "ev")=Some(ValWord ev));now rewrite G0,Gu)En1 Run1)as(G1&D1&B1&C1&M1).
change(globals z1=globals z0)in G1;rewrite G0,Gu in G1.
change(memaddrs z1=memaddrs z0)in D1;rewrite D0,Du in D1.
change(code z1=code z0)in C1;rewrite C0,Cu in C1.
assert(Keep:forall a,a<>(ev+n2w 16)%w ->memory z1 a=memory h a).
{ intros a A;rewrite M1 by exact A;change(memory z0 a=memory h a);now rewrite M0,Mu. }
set(x1:=set_var(strlit "new_value")v1(set_locals(locals x0)z1))in L.
apply YlP in L;destruct L as[[E0 _]|(v2&Ev2&_&L)];[discriminate E0|].
cbn[eval]in Ev2;change(FLOOKUP(globals z1)(strlit "evm_key_buf")=Some v2)in Ev2;rewrite G1,Kb in Ev2;injection Ev2 as<-.
set(x2:=set_var(strlit "key")(ValWord kb)x1)in L.
apply YeD in L;destruct L as[[E0 _]|[L|(x3&E3&L)]];[discriminate E0|destruct(call_leaf _ _ _ _ _ L)as(E0&_);discriminate E0|].
destruct(YeXi x2 x3 _ _ kb(eq_trans C1 C)ltac:(unfold x2;lk;reflexivity)ltac:(lia)E3)as(G3&D3&B3&C3&L3&M3).
assert(Mx:mapped x3).
{ split;[exact(eq_trans C3(eq_trans C1 C))|rewrite D3;change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]. }
assert(Ex:FLOOKUP(globals x3)(strlit "ev")=Some(ValWord ev))by(rewrite G3;change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));now rewrite G1).
assert(Off:forall i,i<=112 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Px:Yj x3 ev 112=Word cm).
{ unfold Yj;rewrite M3 by(right;rewrite Off by lia;lia);change(memory z1(ev+n2w 112)%w=Word cm).
rewrite Keep;[exact Ptr|intros E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia]. }
assert(Cx:Yj x3 cm 32=Word target).
{ unfold Yj;rewrite M3 by(now right);change(memory z1(cm+n2w 32)%w=Word target).
rewrite Keep;[exact Cell|intros E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia]. }
apply YlP in L;destruct L as[[E0 _]|(v4&Val&_&L)];[discriminate E0|].
assert(V:[v4]=[ValWord target]).
{ apply(Yfau x3 ev cm target _ Mx Fr Ex Px Cx).
change(eval x3 YHy=Some v4)in Val;cbn[OPT_MMAP];now rewrite Val. }
injection V as ->.
unfold Ya;lazymatch type of L with lreach ?root _ _ _=>
rewrite(YiH(strlit "target")root _ _ _ ltac:(vm_compute;reflexivity)L)end.
lk;reflexivity.
Qed.
End QbZ2.

Module QbZ3.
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
Import QaA QgG QIF QY QZ Qbc Qb9 QaI Q7w QN Qaq Qaz QaQ Qbt QaW.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.




Lemma YgV7 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
let buf:=YE bs in
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
YdH s t(w2n buf)52 ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yfu s t tx msg.
Proof.
intros buf Low High G D B W RM.
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&A&Max&_&TF&FM&Top&Fit&_&_&_&Tx&_&Group&_).
pose proof(Ydbi s t bs pl rows n bo arr tx log builder msg fence first RM Low High G D B W)as Rt.
refine(YgOT s t bs pl rows n bo arr tx log builder msg fence first Rt D B _ _ _).
- unfold Yj;apply W;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold Yj;apply W;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind h r Ph Slot Tr b len a Seg Cell.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybl _ _ _ _ spec Tx Member)as(pre&q&rest&Eq&Binding).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(Ya7 s h hp r q(proj1 Tr) (proj1(proj1 Group q I))Same)as Id;subst q.
assert(Buf:YS bs pl rows n bo arr tx log builder fence first buf 64).
{ left;apply active_key_region. }
pose proof(proj2(proj1 Group r I)buf 64 b len Buf Seg)as Away.
unfold YU in Away;unfold YB in Cell;apply W;lia.
Qed.
End QbZ3.

Module QbZ4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qeb QGb Qjg QbMU QbMV Qb8Z QbND Qtz QY QU QQ Qa8 Qac Qb9 QaI QN Qas Qaz QaQ Qad Qee Qbt QaW Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YgV8 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws cache kb:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
YbY s tx ->Yga s tx ->
YbF s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Yaj bs tx ->mapped s ->Ya s(strlit "k")(YE bs) ->
evaluate(YdX 24 "k",s)=(None,t) ->
YbF t ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Tables Fields((h&q&P&Q&R) &_)Prefix Order M K Run.
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp&os&fs&warm&H&A&Lim&_&_&_&_&_&_&Tsg&_&Tx&_&Group&_).
destruct(Ybl s tx _ _ spec Tx Member)as(pre&item&post&Parts&Slot&Width&_).
set(tab:=Yx item).
set(key:=YE bs).
destruct(Yk9 s t 24 "k" tx tab key(proj1 M)Tsg Slot K Run)
as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx 24=Word tab)by(change(Yj(Yl en)tx 24=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(Mark:YfxH en bs tx tab)by(right;exists spec;split;[exact Member|split;[cbn;tauto|exact SlotE]]).
apply(YcK fin t ws cache kb bs pl rows n bo arr tx log builder msg fence first Exit).
refine(Yfyg en fin ws cache kb bs pl rows n bo arr tx log builder msg fence first tab key(n2w 1)ret
(YcK s en ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Prefix)Mark _ Me T Key V Body).
apply YfxD.
assert(In:List.In item((os++fs)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Parts;apply in_elt).
pose proof(proj2 Slot)as Read;change(Yj s tx 24=Word(Yx item))in Read.
change(Yj s tx 24=Word(Yx q))in Q;rewrite Q in Read;injection Read as Eq.
pose proof(Ya7 s h hp q item(proj1 R)(proj1(proj1 Group item In))Eq)as Id.
subst q;unfold Yo in H,P;rewrite H in P;injection P as<-.
exists hp,item;split;[change(Yo(Yl en)hp);rewrite Entry;exact H|].
split;[reflexivity|split;[exact(Yh3 s en hp item Entry R)|]].
apply(Yf3i true s hp item key R A).
pose proof(Fields spec _ Member Q)as Floor.
left;rewrite Width;change(record_key_size spec)with 52;unfold key;destruct Order;lia.
Qed.
End QbZ4.

Module QbZ5.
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
Import Qeb Qtz QY QU QFX QZ QaH Q25 QQ Qac Qb9 Qoh QajC Qbj QaI QN Qaq Qas Qb8w QaQ Qad Qee Qbt QaW QeP Qcp.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




 
Lemma YgV9 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
YbY s tx ->Yga s tx ->
w2n key+64<=w2n tx ->mapped s ->Ya s(strlit "k")key ->
evaluate(YdX 24 "k",s)=(None,t) ->
Yam t bs pl rows n bo arr tx log builder msg fence first/\
Yj t msg 32=Yj s msg 32/\Yga t tx.
Proof.
intros R Fields((hp&item&H&I&Tr) & (h&q&Hq&Q&Tq))Early M K Run.
set(sp:=Build_record_table 24 52 56 32)in*.
set(spec:=Build_record_table 56 20 24 8)in*.
pose proof R as(top&old&fresh&warm&Ptr&_&Max&_&TF&FM&MF&FH&_&Ts&_&Tx&_&Group&ND&_).
unfold Yo in H,Hq,Ptr;rewrite H in Ptr,Hq;injection Ptr as<-;injection Hq as<-.
assert(Sp:List.In sp tx_rows)by(unfold sp,tx_rows;cbn[List.In];tauto).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
assert(Bind:forall row r,List.In row tx_rows ->Yj s tx(record_offset row)=Word(Yx r) ->
YaP s hp r ->List.In r fresh/\Yan s tx(record_offset row)(Yx r) /\
Yau r=record_key_size row).
{ intros row r Mem Slot Ready.
destruct(Ybl _ _ _ _ row Tx Mem)as(pre&actual&rest&E&Sl&Width&_).
assert(In:List.In actual fresh)by(rewrite E;apply in_elt).
assert(InG:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj2 Sl)as Read;rewrite Slot in Read;injection Read as Eq.
pose proof(Ya7 s hp hp r actual(proj1 Ready)(proj1(proj1 Group actual InG))Eq)as Id.
subst actual;auto. }
destruct(Bind sp item Sp I Tr)as(It&Sl&Width).
destruct(Bind spec q Member Q Tq)as(Iq&Sq&_).
pose proof(Fields sp _ Sp I)as Floor.
destruct(Ydbh s t bs pl rows n bo arr tx log builder msg fence first sp "k" key item hp
R Sp Sl H Tr ltac:(left;left;rewrite Width;cbn;lia)M K Run)as(Post& (stop&target&Hp&Grow&Addr&_&Tt) &Kept).
split;[exact Post|].
assert(Same:forall i,i<=56 ->Yj t tx i=Yj s tx i).
{ intros i Small;unfold Yj;apply(Kept tx 72);[left;right;split;reflexivity|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
- unfold Yj;apply(Kept fence(w2n first-w2n fence));[right;split;reflexivity|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split.
+exists stop,target;split;[exact Hp|split;[rewrite Same,Addr by(cbn;lia);exact I|exact Tt]].
+exists stop,q;split;[exact Hp|split;[rewrite Same by(cbn;lia);exact Q|]].
apply(YWL t hp stop q);[|exact(proj1 Grow)].
destruct(Yk9 s t _ "k" tx(Yx item)key(proj1 M)Ts Sl K Run)
as(en&fin&ret&T&Key&V&Entry&Body&Exit).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
refine(Yep s t hp q Tq _ _ _).
*change(memaddrs(Yl t)=memaddrs(Yl s));rewrite Exit,<-Entry;exact D.
*change(be(Yl t)=be(Yl s));rewrite Exit,<-Entry;exact B.
*intros b len a Seg Cell.
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(Qin:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
rewrite map_app in ND;pose proof(proj1(YOz _ _ ND))as Dist;rewrite map_app in Dist.
pose proof(Yf56 s tx _ _ Tx(proj2(YOz _ _ Dist))sp spec _ _ Sp Member ltac:(discriminate)Sl Sq)as Ne.
pose proof(proj2 Group item q In Qin Ne)as Peer.
destruct(proj1 Tq)as(Base&_&Str&Rep).
destruct(YcA s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(Ykj en fin hp item key(n2w 1)ret
(proj1(Yh3 s en hp item Entry Tr))
ltac:(change(Yo(Yl en)hp);rewrite Entry;exact H)Max
ltac:(change(mapped(Yl en));rewrite Entry;exact M)T Key V Body
b len a Low Size End(proj1(Yfg _ _)Peer b len Seg)Cell).
Qed.
End QbZ5.

Module QbZ6.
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
Import QbN6 QGb Qjg QbZ3 QbZ4 QbN5 QbEi QbZ5 Qtz QbEg QY QT QBn QU Qbf QdI FirstDirectRows Qvz QZ Qh3 QQ Qa8 QsN Q47 Qac QaI QN Qa2 Qaz Qby QFg QaQ Qee QaW Qay.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Theorem YgVA {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr v ws cache kb:
mapped c ->Ya c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->
Yam c bs pl rows n bo arr tx log builder msg fence first ->
YbY c tx ->Yga c tx ->
YbF c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
YeS c bs addr ->evaluate(Yfv,c)=(Some(panSem.Return v),t) ->
exists mid last,lreach Yfv c YBh mid/\
evaluate(YBh,mid)=(Some(panSem.Return v),last) /\Yl t=Yl last/\
Ya mid(strlit "addr")addr/\YeS mid bs addr/\
YbF mid ws cache kb bs pl rows n bo arr tx log builder msg fence first/\
Yam mid bs pl rows n bo arr tx log builder msg fence first/\
Yj mid msg 32=Yj c msg 32/\Yga mid tx.
Proof.
intros M Addr Sk Order Rc0 Fields Links Cache Key Run.
pose proof(proj1 M)as C.
cbn[Yfv Yh guestFn_get_storage body]in Run.
destruct(Ywr Yfv c c t _ _ _ _ _ v(lr0 _ _)Run)
as(b&ls&rt&val&z1&last&En&Run1&L&Tail& ->).
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YDP)as ->.
set(c1:=set_locals ls(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YEU c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(Yjp c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in*.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid&Mark&End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- destruct(YbC _ _ x1 mid None Mark Logic.I)as(vs&p2&ls2&rt2&v2&u2&_&_&_&_& ->).
change(Ya x1(strlit "addr")addr);apply Yat;[discriminate|exact Addr].
- pose proof(YhH c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHm c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(YhH z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)as Rx.
pose proof(YfyQ c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1
(Yif c c1 bs addr eq_refl Key))as Kz.
assert(Mx:mapped x1)by exact(YQ _ _ _ _ Run1 M).
split;[exact(YfyR x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YE bs)
Rx(Yif z1 x1 bs addr eq_refl Kz)Mx(YaS _ _ _)Mark)|].
pose proof(YgV7 c x1 bs pl rows n bo arr tx log builder msg fence first(proj1 Order)(proj2 Order)
G1 D1 B1 U1 Rc0)as Keep.
pose proof(proj2 Keep Links)as Lx.
assert(Fx:YbY x1 tx).
{ apply(YhD c x1 tx Fields).
intros spec In.
assert(Off:record_offset spec<=64)by(unfold tx_rows in In;cbn[List.In]in In;repeat destruct In as[<-|In];cbn;lia).
pose proof Rc0 as(hp&_&_&_&_&_&_&_&TF&FM&Top&Fit0&_).
unfold Yj;apply U1;right;rewrite Yq by(pose proof(w2n_lt hp);lia);destruct Order;lia. }
pose proof(Y2t c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(YcK c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
split;[exact(YgV8 x1 mid bs pl rows n bo arr tx log builder msg fence first ws cache kb Rx Fx Lx
(YcK z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)Order Mx(YaS _ _ _)Mark)|].
destruct(YgV9 x1 mid bs pl rows n bo arr tx log builder msg fence first(YE bs)
Rx Fx Lx(proj2 Order)Mx(YaS _ _ _)Mark)as(Rm&Same&Lm).
exact(conj Rm(conj(eq_trans Same(proj1 Keep))Lm)).
Qed.
End QbZ6.

Module QbZ7.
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
Import Qjg QIF QY QT Qb8n Qan QZ Qaj QlK QQ Qab Qai Q2b QJ Qcd Qb9 Qcq Qaa QajC Qbj QN Qaq Qas QG QbNN Qb9B Qarp QaQ Qad Qbt QlF QaW QeP Qd0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YgVB input ctxt s0 k sys s t bs pl rows n bo arr tx log builder msg fence first ws item kb lower ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yco s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->Ybc start pl ->Ya9 start ws ->
YbF s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Yav(fun b n=>(b=tx/\n=72) \/(b=msg/\n=176))item ->
evaluate(Yco,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yfu s t tx msg.
Proof.
intros D start Sys At U Pair Sponge PL Order Work((h&Ptr&_&_&_&Ready) &_&_&hp&old&fresh&warm&Lay&Sep)Gap Run Time.
pose proof Lay as(H&Al&Limit&BT&TF&FM&MF&FH&_&_&_&Tx&_&Group&_).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
set(X:=fun b len=>(b=tx/\len=72) \/(b=msg/\len=176) \/
exists r,List.In r fresh/\YZ r b len).
assert(Sites:YEr s X).
{ refine(YFR input ctxt s0 k sys s hp ws item lower X D Sys At U Pair H Limit Work Ready _ _).
- intros b len c count[A|[A|(r&In&Seg)]]Other;try solve[apply(Gap b len c count);auto].
assert(I:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
apply(YDt item r);[intros a sz d l E F;apply(Sep r I a sz d l);[now right|exact F]|exact Seg|exact Other].
- rewrite Run;exact Time. }
destruct Work as(_&_&_&nib&Nib&_).
pose proof(Ykc input ctxt s0 k sys Yco s D Sys At)as Eq.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(Yho Yco s t(w2n hp)ret(proj1 Ms)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top&P&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(W:forall b len a,X b len ->YB b len a ->w2n bs<=w2n b ->24<=len ->w2n b+len<=w2n hp ->memory t a=memory s a).
{ intros b len a I C Lo Size End.
assert(Low:88<=w2n pl)by(change(2701132496<=w2n pl)in Sponge;lia).
pose proof(Order nib Nib)as N;pose proof C as Bounds;unfold YB in Bounds.
apply(Yf5Q input ctxt s0 k sys s t ret nib hp a lower X D Sys At U Pair H Limit(eq_trans Eq Nib)ltac:(lia)ltac:(lia)).
- exists b,len;repeat first[assumption|split|lia].
- exact Sites.
- exact Run.
- exact Time. }
pose proof(w2n_lt hp)as Max.
split.
- unfold Yj;apply(W msg 176);[right;left;auto|unfold YB;rewrite Yq by lia;lia|lia|lia|lia].
- assert(Pass:forall spec,call_mark spec ->YfW s tx spec ->YfW t tx spec).
{ intros spec Kind(q&r&Hq&Slot&Tr).
unfold Yo in Hq;rewrite H in Hq;injection Hq as<-.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybl _ _ _ _ spec Tx Member)as(pre&actual&rest&E&Sl&_).
assert(In:List.In actual fresh)by(rewrite E;apply in_elt).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj2 Sl)as Read;rewrite Slot in Read;injection Read as Id.
pose proof(Ya7 s hp hp r actual(proj1 Tr)(proj1(proj1 Group actual I))Id)as Same;subst actual.
exists top,r;split;[exact P|split].
- assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
rewrite<-Slot;unfold Yj;apply(W tx 72);[left;auto|unfold YB;rewrite Yq by lia;lia|lia|lia|lia].
- apply(YWL t hp top r);[|exact(proj1 Span)].
refine(Yep s t hp r Tr Dom Byte _).
intros b len a Seg Cell.
destruct(proj1 Tr)as(Base&_&Str&Rep).
destruct(YcA s hp _ _ _ _ Rep Base Str b len Seg)as(_&Size&End).
pose proof(Yf4N s bs pl rows n bo arr tx log builder fence first hp _ r b len Group I Seg)as Lo.
apply(W b len a);[right;right;exists r;auto|exact Cell|lia|exact Size|exact End]. }
intros(A&B);split;[exact(Pass _(or_introl eq_refl)A)|exact(Pass _(or_intror eq_refl)B)].
Qed.
End QbZ7.

Module QbZ8.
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
Import QGb Qjg QIF QbXb QbZ6 QbZ7 QbND QbEi QbNI Qtz QT QU Qan Qaj QQ Qa8 QsN Q47 Qab Qai Q2b QfW QJ Qcd Qgr Qaa QaI QN Qas Qa2 QG Qaz Qby Qee Qd0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YgVC input ctxt s0 k sys c t bs pl rows n bo arr tx log builder msg fence first addr ws item kb lower v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yfv c ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->Ybc start pl ->Ya9 start ws ->
YbF c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Yav(fun b n=>(b=tx/\n=72) \/(b=msg/\n=176))item ->
Ya c(strlit "addr")addr ->YeS c bs addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->
YbY c tx ->Yga c tx ->
evaluate(Yfv,c)=(Some(panSem.Return v),t) ->lower<=clock t ->
Yfu c t tx msg.
Proof.
intros D start Sys At U Pair Sponge PL Order Work Cache Gap Addr Key Sk Ord Fields Links Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Mc.
assert(R:Yam c bs pl rows n bo arr tx log builder msg fence first).
{ destruct Cache as(_&_&_&hp&o&f&w&Lay&_);exists hp,o,f,w;exact Lay. }
destruct(YgVA c t bs pl rows n bo arr tx log builder msg fence first addr v ws item kb Mc Addr Sk Ord R Fields Links Cache Key Run)
as(mid&last&L&End&Close&A&Km&Cm&Rm&Same&Lm).
refine(YgB c mid t tx msg(conj Same(fun _=>Lm))_).
refine(YgB mid last t tx msg _(Ygy last t tx msg Close)).
pose proof(Yac _ _ _ _ L)as Visit.
destruct(Yfze Yfv c mid last addr v Visit(proj1(path_mapped _ _ _ _ Mc Visit))A End)
as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(Ygy mid last tx msg Frame).
- pose proof(path_mapped _ _ _ _ Mc AtMark)as Mm.
pose proof(Yfyi mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
(YcK mid mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cm)
(Yif mid mark bs addr Entry Km)Mm K Write)as Ck.
assert(Rk:Yam marked bs pl rows n bo arr tx log builder msg fence first).
{ destruct Ck as(_&_&_&h&o&f&w&Lay&_);exists h,o,f,w;exact Lay. }
refine(YgB mid mark last tx msg(Ygy mid mark tx msg Entry)_).
refine(YgB mark marked last tx msg(YgRh mark marked bs pl rows n bo arr tx log builder msg fence first value
(Ycl mid mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Rm)Rk Mm Write)_).
refine(YgB marked before last tx msg(Ygy marked before tx msg Next)_).
refine(YgB before done_ last tx msg _(Ygy done_ last tx msg Exit)).
refine(YgVB input ctxt s0 k sys before done_ bs pl rows n bo arr tx log builder msg fence first ws item kb lower v
D Sys(Yn _ _ _ _ _ _ At AtWitness)U Pair Sponge PL Order Work
(YcK marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)Gap Read _).
assert(Bound:clock(snd(evaluate(Yfv,c)))<=clock(snd(evaluate(Yco,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YD2 _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact(N.le_trans _ _ _ Time Bound).
Qed.
End QbZ8.

Module QbZ9.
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
Import QGb Qjg QIF QbXb QbZ7 QbSR QbND QT QU Qan Qaj QQ QsN Q47 Qab Qai Q2b QfW QJ Qcd Qgr Qaa QaI QN Qas QG Qd0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation original:=(Yh guestFn_get_storage_original).

Theorem YgVD input ctxt s0 k sys c t bs pl rows n bo arr tx log builder msg fence first addr ws item kb lower v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys original c ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->Ybc start pl ->Ya9 start ws ->
YbF c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Yav(fun b n=>(b=tx/\n=72) \/(b=msg/\n=176))item ->
Ya c(strlit "addr")addr ->YeS c bs addr ->
evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->
Yfu c t tx msg.
Proof.
intros D start Sys At U Pair Sponge PL Order Work Cache Gap Addr Key Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Mc.
assert(R:Yam c bs pl rows n bo arr tx log builder msg fence first).
{ destruct Cache as(_&_&_&hp&o&f&w&Lay&_);exists hp,o,f,w;exact Lay. }
destruct(YZB original c c t addr v(reached_root _ _) (proj1 Mc)Addr Run)
as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(Ygy c t tx msg Frame).
- pose proof(path_mapped _ _ _ _ Mc AtMark)as Mm.
pose proof(Yfyi mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
(YcK c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
(Yif c mark bs addr Entry Key)Mm K Write)as Ck.
assert(Rk:Yam marked bs pl rows n bo arr tx log builder msg fence first).
{ destruct Ck as(_&_&_&h&o&f&w&Lay&_);exists h,o,f,w;exact Lay. }
refine(YgB c mark t tx msg(Ygy c mark tx msg Entry)_).
refine(YgB mark marked t tx msg(YgRh mark marked bs pl rows n bo arr tx log builder msg fence first value
(Ycl c mark _ _ _ _ _ _ _ _ _ _ _ _ Entry R)Rk Mm Write)_).
refine(YgB marked before t tx msg(Ygy marked before tx msg Next)_).
refine(YgB before done_ t tx msg _(Ygy done_ t tx msg Exit)).
refine(YgVB input ctxt s0 k sys before done_ bs pl rows n bo arr tx log builder msg fence first ws item kb lower v
D Sys(Yn _ _ _ _ _ _ At AtWitness)U Pair Sponge PL Order Work
(YcK marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)Gap Read _).
assert(Bound:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(Yco,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YD2 _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact(N.le_trans _ _ _ Time Bound).
Qed.
End QbZ9.

Module QbZA.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qac QJ QT QN QfF Qeu Qa2 Qaa Qaf.
 
Lemma YgVE {F}(x:state 64 F):Yl(dec_clock x)=Yl x.
Proof. destruct x;reflexivity. Qed.
Lemma frame_set_var {F}(x:state 64 F)k v:Yl(set_var k v x)=Yl x.
Proof. destruct x;reflexivity. Qed.
Lemma YgVF {F}(x:state 64 F)l:Yl(set_locals l x)=Yl x.
Proof. destruct x;reflexivity. Qed.
Section Sites.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis Code:code start=Yi.
Variables(special:prog 64->bool)(allow:mlstring->bool).
Hypothesis Env:Yxc root start P allow.
Hypothesis Special:forall p,special p=true ->YFp root start P p.


End Sites.

Import QeA.
 
Section LexicalSites.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis Code:code start=Yi.
Variables(special:prog 64->bool)(allow:mlstring->bool).
Hypothesis Env:YlC root start P allow.
Hypothesis Special:forall p,special p=true ->YdtZ root start P p.


End LexicalSites.

Import Qax Qao.
 
End QbZA.

Module QbZB.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QOJ QbZA QeA Qac Qeu QN Qa2.
Open Scope N_scope.

 
Section Cut.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis Code:code start=Yi.
Variables(mark:prog 64->bool)(allow:mlstring->bool).
Hypothesis Env:YlC root start P allow.
Local Abbreviation clean:= (checked_frame_control(fun _=>false)allow).
Local Abbreviation pre:= (contextual_prefix_check(fun _=>false)mark allow).

Theorem YgVG:pre root=true ->P(Yl start) ->
forall q x,lreach root start q x ->
P(Yl x) \/exists p y,mark p=true/\lreach p y q x.
Proof.
intros Check Pin q x L.
assert(A:(P(Yl x) /\ (clean q=true \/pre q=true)) \/exists p y,mark p=true/\lreach p y q x).
2:{ tauto. }
induction L as[|q x q' x' L IH Step];[left;auto|].
destruct IH as[(Px&Test)|(p&y&Hit&R)].
2:{ right;exists p,y;split;[exact Hit|econstructor;eassumption]. }
destruct(mark q)eqn:Cut.
{ right;exists q,x;split;[exact Cut|econstructor;[constructor|exact Step]]. }
left.
assert(Full:forall a,clean a=true ->YdtZ root start P a).
{ exact(Y2x root start P Code(fun _=>false)allow Env
ltac:(intros p Bad;discriminate)). }
destruct Step;cbn[checked_frame_control contextual_prefix_check]in Test;rewrite Cut in Test;
repeat rewrite Bool.andb_true_iff in Test;try rewrite frame_set_var;try rewrite YgVF;try rewrite YgVE.
- tauto.
- tauto.
- split;[apply(Full p ltac:(tauto)s u None(lrs _ _ _ _ _ _ L(l_seql _ _ _))H I Px)|tauto].
- destruct(negb _);intuition discriminate.
- intuition discriminate.
- assert(C:clean p=true)by intuition discriminate.
pose proof(Full p C _ _ _(lrs _ _ _ _ _ _ L(l_wbody _ _ _ _ H H0 H1))H2)as Keep.
split;[|left;exact C].
destruct H3 as[->| ->];refine(Keep I _);rewrite YgVE;exact Px.
- destruct dst as[[[] ?]|];intuition discriminate.
- split;[exact(Env _ _ _ _ _ _ _ L(conj eq_refl eq_refl)ltac:(tauto)H _ val H0 Px)|tauto].
Qed.
End Cut.
End QbZB.

Module QbZC.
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
Import Qjg QIF QbZ3 QbMz QY QZ Qa8 QmF Qbc QsN QaI Qaz QaQ Qee QaW Qae.
Open Scope N_scope.

Lemma YgVH {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws cache kb:
88<=w2n kb ->w2n kb+128<=w2n bs ->Yaj bs tx ->
YbF x ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ybz x msg ->YbY x tx ->
globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->
((forall a,w2n a+8<=w2n Yz ->memory y a=memory x a) \/
YdH x y(w2n kb)32 \/YdH x y(w2n(YE bs))52) ->
Yfu x y tx msg/\Ybz y msg/\YbY y tx/\
(forall addr,YeS x bs addr ->YeS y bs addr) /\
YbF y ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Low High Ord Cache Warm Fields G D B Foot.
assert(W:forall a,w2n a+8<=w2n Yz ->(w2n a+8<=w2n kb \/w2n kb+32<=w2n a) ->
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->memory y a=memory x a).
{ intros a A K S;destruct Foot as[H|[H|H]];[exact(H a A)|exact(H a K)|exact(H a S)]. }
pose proof(Yfag x y ws cache kb bs pl rows n bo arr tx log builder msg fence first Cache Low High Ord G D B W)as Post.
assert(Rx:Yam x bs pl rows n bo arr tx log builder msg fence first).
{ destruct Cache as(_&_&_&h&o&f&w&Lay&_);exists h,o,f,w;exact Lay. }
assert(Ry:Yam y bs pl rows n bo arr tx log builder msg fence first).
{ destruct Post as(_&_&_&h&o&f&w&Lay&_);exists h,o,f,w;exact Lay. }
pose proof Rx as(hp&_&_&_&H&_&Lim&BT&TF&FM&MF&FH&_).
pose proof(w2n_lt hp)as Max.
pose proof(proj2 Ord)as Gap.
split.
- destruct Foot as[A|[A|A]].
+apply(YgOU x y bs pl rows n bo arr tx log builder msg fence first hp Rx Ry H D B);intros;apply A;lia.
+apply(YgOU x y bs pl rows n bo arr tx log builder msg fence first hp Rx Ry H D B);intros;apply A;right;lia.
+exact(YgV7 x y bs pl rows n bo arr tx log builder msg fence first(proj1 Ord)Gap G D B A Rx).
- split;[|split;[|split]].
+apply(Yrj x y msg ltac:(lia));[intros a[Start End];apply W;lia|exact Warm].
+apply(YhD x y tx Fields);intros spec In.
assert(Off:record_offset spec<=64)by(unfold tx_rows in In;cbn[List.In]in In;repeat destruct In as[<-|In];cbn;lia).
unfold Yj;apply W;rewrite Yq by lia;lia.
+intros addr;exact(YfyE x y bs pl rows n bo arr tx log builder msg fence first addr kb Rx Low High Ord G D B W).
+exact Post.
Qed.
End QbZC.

Module QbZD.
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
Import QaA QbN6 Ql7 QGb Qjg QIF QbXb QbZ3 QbN5 QbN4 QBM QhE Qb8 QY QT QBn Qun QdI FirstDirectRows Qvz QB8 QZ Qap QFG QQ Qa8 QgD QmF Qaw QsN Q47 QaD Qac Qbz Qoh QaI QN Qaq Qas Qaz Qby QFg QaQ QuD Qa5 Qee QaW Qay.
Import Qzw.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.

Lemma YgVI {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb:
mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->
YeT c fl ev a b ->Ybg c ev msg ->Yaj bs tx ->
YbF c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ybz c msg ->YbY c tx ->
evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
Yfu c t tx msg/\Ybz t msg/\YbY t tx/\
(forall addr,YeS c bs addr ->YeS t bs addr) /\
YbF t ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ev Sk Car Links Order Prefix Warm0 Fields Run.
pose proof(proj1 M)as C.
pose proof Car as(_&_&_&Wb0&_).
assert(Rx:Yam c bs pl rows n bo arr tx log builder msg fence first).
{ destruct Prefix as(_&_&_&h&o&f&w&Lay&_);exists h,o,f,w;exact Lay. }
cbn[Yh guestFn_warm_storage_key body]in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs1&b1&ls1&rt1&v1&z1&u1&_&L1&Run1&Tail& ->).
assert(Cc:code c=Yi)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=Yi)by exact C;rewrite Cst,YDP in L1 end;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY|++list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YEU c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(Yjp c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
assert(C1:code z1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(YhH c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHm c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(YdD3 c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(Yit c c1 fl ev a b eq_refl Car)Links Fr Order D1 B1 U1)as(Car1&Lz1).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m&Em&Er).
destruct(YbC _ _ x1 m None Em Logic.I)as(vs2&p2&ls2&rt2&v2&u2&A2&Lk2&Run2&_& ->).
assert(Cx1:code x1=Yi)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(YE bs)))by(unfold x1;lk;reflexivity).
destruct(YeYy x1 ev(YE bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab& -> &Slot&T&K&V).
set(e:=set_locals ls2(dec_clock x1))in*.
pose proof Car1 as(_&Pb1&_).
assert(Tb:Yx b=tab)by(rewrite Pb1;unfold Yaa;change(memory z1)with(memory x1);unfold Yj in Slot;rewrite Slot;reflexivity).
assert(Field:Yj e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(Yx b)).
{ unfold Yj in*;cbn[owner_record record_offset];rewrite Tb;exact(Y8t x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:Yam e bs pl rows n bo arr tx log builder msg fence first)
by exact(YhH z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp&old&fresh&warm&Layout).
pose proof Layout as(Hp&Al&Lim&_&_&_&_&_&_&_&_&_&Wm&Gr&_&Bounds).
destruct(YTG e hp fl ev msg old fresh warm a b _ Wm Gr(Yit z1 e fl ev a b eq_refl Car1)Lz1)as(Warm&_&Tb2).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
change(Yj e msg 160=Word(Yx b))in Field.
pose proof Layout as(_&_&_&_&TF&FM&MF&FH&_).
pose proof(w2n_lt hp)as Max.
pose proof(proj2 Order)as Gap.
assert(WarmOrder:Ybz e msg).
{ apply(Yrj c e msg ltac:(lia));[intros ptr Cptr;apply U1;right;unfold YB in Cptr;lia|exact Warm0]. }
assert(Q:YJF(Yx b)(array_order(table_arrays_at b))(YcZ(table_arrays_at b))
(YE bs)hp(Yau b)).
{ destruct WarmOrder as(A&B).
unfold Yaa in B;unfold Yj in Field;rewrite Field in B.
change(w2n(Yaa(memory e)msg 152)+88<=w2n(Yx b))in B.
left;left;rewrite Wb0;lia. }
rewrite<-Tb in T.
assert(Final:Yl(YcQ c u1(strlit "k"))=Yl u2).
{ change(Yl u1=Yl u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _<-;reflexivity. }
assert(Post:YbF u2 ws cache kb bs pl rows n bo arr tx log builder msg fence first).
{ pose proof(Y2t c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(YcK c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix)Order G1 D1 B1 U1)as Cz.
exact(Yfww e u2 ws cache kb bs pl rows n bo arr tx log builder msg fence first warm_fields
(Build_record_table 160 52 56 4)b hp _ _ v2
(YcK z1 e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)
(or_intror(or_introl eq_refl))Field Tb2 Hp Al Lim Q Me T K V Run2).
}
assert(Ru:Yam u2 bs pl rows n bo arr tx log builder msg fence first).
{ destruct Post as(_&_&_&h&o&f&w&Lay&_);exists h,o,f,w;exact Lay. }
split.
- refine(YgB c e _ tx msg(YgV7 c e bs pl rows n bo arr tx log builder msg fence first
(proj1 Order)Gap G1 D1 B1 U1 Rx)_).
refine(YgB e u2 _ tx msg _(Ygy u2 _ tx msg Final)).
assert(Bwarm:List.In b warm)by(rewrite Warm;right;now left).
exact(YgRf e u2 e u2 bs pl rows n bo arr tx log builder msg fence first hp old fresh warm b _ _ v2
Layout Ru(or_intror(or_introl Bwarm))Me eq_refl eq_refl T K V Run2).
- split.
{ apply(Yrj e _ msg ltac:(lia));[|exact WarmOrder].
intros ptr Cell.
change(memory(Yl(YcQ c u1(strlit "k")))ptr=memory e ptr);rewrite Final.
assert(Own:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;auto).
destruct(Bounds _ _ Own)as(Lb&Sz&Top).
assert(I:List.In b((old++fresh)++warm))by(apply in_or_app;right;rewrite Warm;right;now left).
destruct(proj1 Gr b I)as(Rd&Sep).
exact(Ykj e u2 hp b _ _ v2 Rd Hp Lim Me T K V Run2 _ _ ptr Lb Sz Top
(proj1(Yfg _ _)Sep _ _ Own)ltac:(unfold YB in*;lia)). }
split;[|split].
+apply(YhD c _ tx Fields).
intros spec In.
assert(Off:record_offset spec<=64)by(unfold tx_rows in In;cbn[List.In]in In;repeat destruct In as[<-|In];cbn;lia).
change(Yj(Yl(YcQ c u1(strlit "k")))tx(record_offset spec)=Yj c tx(record_offset spec));rewrite Final.
assert(Own:YS bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;auto).
destruct(Bounds _ _ Own)as(Lb&Sz&Top).
assert(I:List.In b((old++fresh)++warm))by(apply in_or_app;right;rewrite Warm;right;now left).
destruct(proj1 Gr b I)as(Rd&Sep).
change(Yj u2 tx(record_offset spec)=Yj c tx(record_offset spec));unfold Yj.
rewrite(Ykj e u2 hp b _ _ v2 Rd Hp Lim Me T K V Run2 _ _(tx+n2w(record_offset spec))%w Lb Sz Top
(proj1(Yfg _ _)Sep _ _ Own)ltac:(unfold YB;rewrite Yq by lia;lia)).
apply U1;right;rewrite Yq by lia;lia.
+intros addr Key.
pose proof(YfyQ c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1
(Yif c c1 bs addr eq_refl Key))as Kz.
apply(Yif u2 _ bs addr Final).
exact(YfyP e u2 bs pl rows n bo arr tx log builder msg fence first addr hp old fresh warm b _ _ v2
Layout ltac:(rewrite Warm;right;now left) (Yif z1 e bs addr eq_refl Kz)Me T K V Run2).
+exact(YcK u2 _ ws cache kb bs pl rows n bo arr tx log builder msg fence first Final Post).
Qed.
End QbZD.

Module QbZE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QGb Qjg QIF QOJ QbZB QbTk QbTn QbTo QbZC QbZD QT Qa3 Qun Qci Qzu Qvz Qap Qh3 QeA QdH QQ Qa8 QmF QsN Q47 Qab Qao QJ Qac Qag QaI QN Qa2 Qaz Qby Qee Qae.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.


Import ListNotations.
Local Example warm_ev:call_global_check(strlit "ev")(preserves_key(strlit "ev")8)(Yh guestFn_warm_storage_key)=true.
Proof. vm_compute;reflexivity. Qed.

Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Theorem YgVJ {F}(h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache:
mapped h ->Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yaj bs tx ->w2n pl+64<=w2n bs ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YbF h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ybz h msg ->YbY h tx ->
(forall x site args,lreach opcode h site x ->YN site(strlit "get_storage_original")args ->
Yfu h x tx msg/\Ybz x msg/\YbY x tx/\
YbF x ws cache kb bs pl rows n bo arr tx log builder msg fence first/\
(forall addr,YeS h bs addr ->YeS x bs addr) /\site=YoM) /\
(forall x site args body ls rt v z,lreach opcode h site x ->YN site(strlit "warm_storage_key")args ->
QJ.entry_call x(strlit "warm_storage_key")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Yfu h z tx msg) /\
(forall x site f args body ls rt v z,lreach opcode h site x ->YN site f args ->
(f=strlit "u256_to_be32" \/f=strlit "is_warm_storage_key") ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
Yfu h z tx msg/\globals z=globals x).
Proof.
intros M Links Ev Fr Kb K88 Kpl Order PL All Ch Wh Fh.
set(P:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\Yfu h u tx msg/\
Ybz u msg/\YbY u tx/\YbF u ws cache kb bs pl rows n bo arr tx log builder msg fence first/\
forall addr,YeS h bs addr ->YeS u bs addr).
assert(Move:forall u z,Yl z=Yl u ->P u ->P z).
{ intros u z Eq(E&R&W&Fld&Cu&K).
split;[rewrite(f_equal(@globals 64 _)Eq:globals z=globals u);exact E|].
split;[exact(YgB h u z tx msg R(Ygy u z tx msg Eq))|].
split;[change(Ybz(Yl z)msg);rewrite Eq;exact W|].
split;[change(YbY(Yl z)tx);rewrite Eq;exact Fld|].
split;[exact(YcK u z ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Cu)|].
intros addr A;exact(Yif u z bs addr Eq(K addr A)). }
assert(Initial:P h)by exact(conj Ev(conj(Ygy h h tx msg eq_refl)(conj Wh(conj Fh(conj Ch(fun addr A=>A)))))).
set(Q:=fun u:state 64 F=>P u/\exists c d,Ydb u bs pl rows n bo arr tx log builder msg fence first ev c d).
assert(MoveQ:forall u z,Yl z=Yl u ->Q u ->Q z).
{ intros u z Eq(Prior&c&d&L).
split;[exact(Move u z Eq Prior)|exists c,d].
exact(YoB u z bs pl rows n bo arr tx log builder msg fence first ev c d
(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)L). }
assert(Qh:Q h)by(split;[exact Initial|now exists a,b]).
assert(KB:w2n kb+128<=w2n bs)by lia.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
assert(Buff:forall q u f argv bdy ls rt z v,lreach opcode h q u ->YN q f argv ->
prefix_call f=true ->QJ.entry_call u f argv bdy ls rt ->
evaluate(bdy,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->P u ->
P z/\(forall c d,Ydb u bs pl rows n bo arr tx log builder msg fence first ev c d ->
exists c' d',Ydb z bs pl rows n bo arr tx log builder msg fence first ev c' d')).
{ intros q u f argv bdy ls rt z v Visit Call Allowed En Run(E&R&W&Fld&Cu&K).
destruct(YIC h u z ev kb bs q f argv bdy ls rt v M Kb Fit ltac:(destruct Order;pose proof(w2n_lt tx);lia)
Visit Call Allowed En Run E(All q u Visit))as(Gl&Eff).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct(YgVH u z bs pl rows n bo arr tx log builder msg fence first ws cache kb K88 KB Order Cu W Fld Gl D B)
as(Rz&Wz&Fz&Kz&Cz).
- destruct Eff as[S|W0];[left|now right].
intros ptr High;apply S;intro Bad;pose proof(YuB ev ptr Fr Bad);lia.
- split.
+exact(conj(eq_trans(f_equal(fun gs=>FLOOKUP gs(strlit "ev"))Gl)E)
(conj(YgB h u z tx msg R Rz)(conj Wz(conj Fz(conj Cz(fun addr A=>Kz addr(K addr A))))))).
+intros c d Lu.
assert(Tables:Yam z bs pl rows n bo arr tx log builder msg fence first).
{ destruct Cz as(_&_&_&top&o&f' &w&Lay&_);exists top,o,f',w;exact Lay. }
exact(YgJx u z bs pl rows n bo arr tx log builder msg fence first ev kb c d Fr K88 KB Order Lu Tables D B Eff). }
assert(Calls:YlC opcode h Q prefix_call).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(MoveQ(Yl u)u eq_refl Pre)as(Pu&c&d&Lu).
destruct(Buff q u f argv bdy ls rt z v Visit Call Allowed En Run Pu)as(Pz&Lz).
exact(MoveQ z(Yl z)eq_refl(conj Pz(Lz c d Lu))). }
assert(Whole:YlC opcode h P Y3o).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
pose proof(Move(Yl u)u eq_refl Pre)as Pu.
unfold Y3o in Allowed;apply orb_true_iff in Allowed as[Prefix|Warm].
- exact(Move z(Yl z)eq_refl(proj1(Buff q u f argv bdy ls rt z v Visit Call Prefix En Run Pu))).
- apply bool_decide_spec in Warm;subst f.
destruct Pu as(E&R&W&Fld&Cu&K).
pose proof(YgJp h u Q q argv(proj1 M)(MoveQ h(Yl h)eq_refl Qh)Calls Visit Call)as Ready.
destruct(MoveQ(Yl u)u eq_refl Ready)as(_&c&d&_& (fl&Car) &L).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Visit))as Mu.
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mu)En YwC)as ->.
set(en:=set_locals ls(dec_clock u))in*.
destruct(YgVI en z bs pl rows n bo arr tx log builder msg fence first ev fl c d v ws cache kb
Mu Fr E(All q u Visit) (Yit u en fl ev c d eq_refl Car)L Order
(YcK u en ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)W Fld Run)
as(Rz&Wz&Fz&Kz&Cz).
apply(Move z(Yl z)eq_refl).
split;[exact(eq_trans(YbG(strlit "ev")_(Ybx _ 8)_ warm_ev en z _(proj1 Mu)Run)E)|].
refine(conj(YgB h u z tx msg R(YgB u en z tx msg(Ygy u en tx msg eq_refl)Rz))
(conj Wz(conj Fz(conj Cz _)))).
intros addr A;exact(Kz addr(Yif u en bs addr eq_refl(K addr A))). }
split.
2:{ split.
2:{ intros u q f argv bdy ls rt v z Visit Call Kind En Run.
set(cut:=fun p=>forallb(fun stmt=>negb(Y1a f stmt))(subs p)).
assert(Test:contextual_prefix_check(fun _=>false)cut prefix_call opcode=true).
{ unfold cut;destruct Kind as[->| ->];vm_compute;reflexivity. }
destruct(YgVG opcode h Q(proj1 M)cut prefix_call Calls Test
(MoveQ h(Yl h)eq_refl Qh)q u Visit)as[End|(p&y&Hit&Tail)].
2:{ exfalso;exact(YmZ _ _ _ _ _ _ Hit Tail Call). }
pose proof(proj1(MoveQ(Yl u)u eq_refl End))as Pu.
assert(Allowed:prefix_call f=true)by(destruct Kind as[->| ->];reflexivity).
destruct(Buff q u f argv bdy ls rt z v Visit Call Allowed En Run Pu)as((_&Post&_) &_).
split;[exact Post|].
exact(proj1(YIC h u z ev kb bs q f argv bdy ls rt v M Kb
Fit ltac:(destruct Order;pose proof(w2n_lt tx);lia)
Visit Call Allowed En Run(proj1 Pu) (All q u Visit))). }
intros u q argv bdy ls rt v z Visit Call En Run.
pose proof(YgJp h u Q q argv(proj1 M)(MoveQ h(Yl h)eq_refl Qh)Calls Visit Call)as Ready.
pose proof(Whole q u(strlit "warm_storage_key")argv bdy ls rt Visit Call eq_refl En z v Run(proj1 Ready))as Post.
exact(proj1(proj2(Move(Yl z)z eq_refl Post))). }
intros x site args At Here.
destruct(YgJr h x P site args(proj1 M)(Move h(Yl h)eq_refl Initial)Whole At Here)as(End&Shape).
destruct(Move(Yl x)x eq_refl End)as(_&Rx&Wx&Fx&Cx&Kx).
exact(conj Rx(conj Wx(conj Fx(conj Cx(conj Kx Shape))))).
Qed.
End QbZE.

Module QbZF.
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
Import QGb Qjg QIF QbZ9 QbZ2 QbZE QbTs Qiz QY QT Qan Qap QdH QQ Qa8 QmF QsN Q47 Qab Qai Qao QJ Qcd Qaa QN Qas Qa2 QG Qaz Qby Qee Qd0 Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YgVK input ctxt s0 k lower sys h x t bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n pl ->Ybc start pl ->Ya9 start ws ->
Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yaj bs tx ->w2n pl+64<=w2n bs ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
Yq4 ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeS h bs target ->
YbF h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Yav(fun base len=>(base=tx/\len=72) \/(base=msg/\len=176))cache ->
Ybz h msg ->YbY h tx ->
lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "get_storage_original")args ->
QJ.entry_call x(strlit "get_storage_original")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->
Yfu h t tx msg.
Proof.
intros D start main Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL All
Safe Ptr Cell Key Cache Sep Warm Fields At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(proj1(YgVJ h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb K88 Kpl Order PL All Cache Warm Fields)x site args At Here)
as(Rx&_&_&Cx&Keys&Shape).
subst site.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
pose proof(YVj h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At)as T.
destruct(YLO x target args p ls rt(Yc2 _ _ _ _(proj1 M)At)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Body.
refine(YgB h x t tx msg Rx _).
refine(YgB x c t tx msg(Ygy x c tx msg eq_refl)_).
exact(YgVD input ctxt s0 k sys c t bs pl rows n bo arr tx log builder msg fence first target ws cache kb lower v
D Sys(Yn _ _ _ _ _ _ Hit Body)U P Sponge PL Nib Work
(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep Addr
(Yif x c bs target eq_refl(Keys target Key))Run Time).
Qed.
End QbZF.

Module QbZG.
Import Qb9D QcB QdE.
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
Import QaA QGb Qjg QIF QbTx QhF QbZ8 QbZ2 Qw3 QbTm QvS Qqp QbNV QbTk QbTl QbZF QbTr QbTs QDI QbNA QbNO Qtz Qiz Qbd Qar QY QT QU Qan QrP Qap Qg6 QaC QaH QdH QQ Qa8 QsN Qbb Q47 Qab Qai Qbs Qao QJ Qcd QeI Qac Qb9 Qaa Qaij QaI QN Qas Qa2 QG Qaz Qby QaQ Qad Qee Qbt Qcp Qd0 Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Lemma YgVL {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
YcG s bs ->
(w2n key+27<=w2n bs+80 \/ (w2n Yz<=w2n key/\ w2n key+20<=dimword 64)) ->
YeS s bs key.
Proof.
intros RM Index[Low|High];[right|left;exact(conj Index High)].
destruct RM as(hp&old&fresh&warm&H&Al&Lim&BT&Th&Fm&Msg&Top&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
destruct Index as(hb&b&Hb&Sb&Rb&Wb).
unfold Yo in Hb;rewrite H in Hb;injection Hb as<-.
assert(O:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold Ybq;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_&Len&_).
assert(Carry:forall base specs items spec q,(forall r,List.In r items ->List.In r((old++fresh)++warm)) ->List.Forall2(YaR s base)specs items ->List.In spec specs ->
Yan s base(record_offset spec)(Yx q) ->YaP s hp q ->Yau q=20 ->Y69 hp q key).
{ intros base specs items spec q Side Re In Slot R Width;destruct(Ybl s base specs items spec Re In)as(pr&actual&po&Eq&Sa0&_).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready&Away).
assert(Same:q=actual)by(apply(Ya7 s hp hp q actual(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sa0);congruence).
subst actual;left;rewrite Width;destruct(Away _ _ _ _ O(or_introl(conj eq_refl eq_refl)))as[Sep|Sep];change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia. }
exists hp,b;split;[exact H|split;[exact Sb|split;[exact Rb|split;[exact Wb|]]]].
apply(Carry bs(block_rows++[YaF])old YaF b);[intros;apply in_or_app;left;apply in_or_app;auto|exact Block|apply in_or_app;right;left;reflexivity|exact Sb|exact Rb|exact Wb].
Qed.

Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).

Theorem YgVM input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Ya9 start ws ->
Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
Yq4 ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeS h bs target ->
YbF h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygx bs pl bo tx log msg fence items cache ->
w2n pl+64<=w2n ws ->Ycd h ws bs ->Ykl pl bs msg cache ->
(w2n target+27<=w2n bs+80 \/ (w2n Yz<=w2n target/\ w2n target+20<=dimword 64)) ->
G h ->R h ->
lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->
YbW x bs tx ->Yga h tx ->(G t/\R t) /\YbW t bs tx/\Yfu h t tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Run Time Ix Marks.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(YMM h x site args At Here)as(-> &u&op&ol&ort&value&z&Visit&Called&Enter&Read&Resume).
assert(Close:Yl x=Yl z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
destruct(YgK2 head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b YoM read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab&Gu&Ru&Cu&Keys&_).
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
pose proof(YVj h u ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell Visit)as Tu.
destruct(YLO u target read_args op ol ort(Yc2 _ _ _ _(proj1 M)Visit)Tu Called Enter)as(-> &Addr).
set(e:=set_locals ol(dec_clock u))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Visit)Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(proj1 Links)as(hp0&_&_&_&_&_&Lim0&BT0&TF0&FM0&MF0&FH0&_).
pose proof(YAA pl bs msg cache ltac:(lia)ltac:(lia)Loc)as InputGap.
destruct(YgJu input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Original)
U P Sponge Nib Work Addr(All _ _ Visit)Order PL Gap After O BA Low
(Yif u e bs target eq_refl(Keys target Key))
(YcK u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep OriginHead InputGap
(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(YcN u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)
Read Tz)as(Gz&Rz).
pose proof(Yhb h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed
(fun a L H=>Slab a ltac:(lia)H))as Pe.
destruct(YgIS input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Original)
U P Sponge Nib Work Addr Order PL Gap After O BA Low
(Yif u e bs target eq_refl(Keys target Key))
(YcK u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep K88 ltac:(lia)PW Pe Loc
(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(YcN u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)
Read Tz)as(Pz&next&Cz&GapZ&LocZ&First).
pose proof Rz as(_& (_&_&_&_&_&RMz&_) &_).
pose proof(YgVL z bs pl rows n bo arr tx log builder msg fence first target RMz
(proj2(YdM x z bs tx(eq_sym Close)Ix))Position)as Kz.
assert(Tx:Ya x(strlit "target")target)by(rewrite Resume;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(YgJs x target args p ls rt(Yc2 _ _ _ _(proj1 M)At)Tx Here En)as(-> &Ax).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Body.
split.
{ exact(Yfzi input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Ax(All _ _ At)Order PL Gap After O BA Low
(Yif z c bs target Close Kz)
(YcK z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)GapZ OriginHead(YAA pl bs msg next ltac:(lia)ltac:(lia)LocZ)
(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(YcN z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
Run Time). }
split.
{
exact(YgK8 input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Ax(All _ _ At)Order PL Gap After O BA Low
(Yif z c bs target Close Kz)
(YcK z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)GapZ
(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(YcN z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
(YdM x c bs tx eq_refl Ix)Run Time). }
pose proof(Yif z c bs target Close Kz)as Kc.
pose proof(proj2(proj1(proj2 Gh)))as Fh.
pose proof(YgVK input ctxt s0 k lower sys h u z bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target YoM read_args _ ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL All Safe Ptr Cell Key Cache
ltac:(intros base len r l I;apply(Sep base len r l);tauto) (proj1(proj1(proj2 Gh)))Fh
Visit Called Enter Read Tz)as Orig.
assert(Prev:Yfu h c tx msg)by exact(YgB h z c tx msg Orig(Ygy z c tx msg Close)).
refine(YgB h c t tx msg Prev _).
refine(YgVC input ctxt s0 k sys c t bs pl rows n bo arr tx log builder msg fence first target ws next kb lower v
D Sys(Yn _ _ _ _ _ _ Hit Body)U P Sponge PL Nib Work
(YcK z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)
_ Ax Kc(All _ _ At)Order _(proj2 Prev Marks)Run Time).
- intros base len r l I;apply(GapZ base len r l);tauto.
- change(YbY(Yl x)tx);rewrite Close;exact(proj2(proj1(proj2 Gz))).
Qed.
End QbZG.

Module QbZH.
Import QcB QdE Qas Qb9C.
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
Import QGb Qjg QbZ2 QbTu QbTm QvS Qqp QbTk QbTr QbTs QDI QbNA Qiz QdZ Qar QY QT QU QT7 QtS Qan QrP Qap QaC QAA QdH QQ Qa8 QsN Q47 Qab Qai Qao QJ Qcd QeI Qjh Qaa Q8O QN Qa2 QG QbUV Qaz Qby Qd0 Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Lemma YRV {F}(h x:state 64 F)ev cm target kb site args p ls rt:
mapped h ->YH ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
Yq4 ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
lreach opcode h site x ->YN site(strlit "set_storage")args ->
QJ.entry_call x(strlit "set_storage")args p ls rt ->
p=Yh guestFn_set_storage/\
Ya(set_locals ls(dec_clock x))(strlit "addr")target/\
Ya(set_locals ls(dec_clock x))(strlit "key")kb.
Proof.
intros M Fr Ev Kb Fit Safe Ptr Cell At Here En.
assert(T:Ya x(strlit "target")target).
{ destruct(Yyh YgJq(strlit "set_storage")opcode
YoM h x site args eq_refl At Here)as(mid&Prefix&Rest).
pose proof(YVj h mid ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell
(YCp _ _ _ _ _ Prefix))as T.
unfold Ya;rewrite(YiH(strlit "target")YoM _ _ _ ltac:(vm_compute;reflexivity)Rest);exact T. }
assert(K:Ya x(strlit "key")kb).
{ destruct(Yyh YgKn(strlit "set_storage")opcode
(Dec(strlit "key")One(Var Global Yee)YgKo)h x site args eq_refl At Here)as(mid&Prefix&Rest).
destruct evm_startup_checks as(_&_&Closed&_).
pose proof(proj2(YpC _ _ Closed _ _ _ _(proj1 M)(proj2(proj2 YgKs))
(YCp _ _ _ _ _ Prefix)))as G.
apply YlP in Rest;destruct Rest as[[->_]|(v&E&_&Next)];[contradiction|].
change(FLOOKUP(globals mid)Yee=Some v)in E;rewrite G in E;unfold Yee in E;rewrite Kb in E;injection E as<-.
unfold Ya;rewrite(YiH(strlit "key")YgKo _ _ _ ltac:(vm_compute;reflexivity)Next).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(YfB _ _ _ _ _ _ At Here)as Args.
change(List.In args[YgKq])in Args;destruct Args as[<-|[]].
destruct En as(vs&A&Look&_).
unfold Ya in T,K;cbn[YgKq OPT_MMAP eval]in A;rewrite T,K in A.
destruct(FLOOKUP(locals x)(strlit "new_value"))as[value|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "set_storage")=Some([(strlit "addr",One);(strlit "key",One);(strlit "value",Comb[One;One;One;One])],(Yh guestFn_set_storage,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(Yc2 _ _ _ _(proj1 M)At),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
repeat split;reflexivity.
Qed.

Theorem YgVN input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n pl ->Ybc start pl ->Ya9 start ws ->
Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
Yq4 ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeS h bs target ->
YbF h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygx bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->
FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->
Yav(YIS pl)cache ->
G h ->R h ->
lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "get_storage_original")args ->
QJ.entry_call x(strlit "get_storage_original")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t/\R t) /\(YbW x bs tx ->YbW t bs tx).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(YgK2 head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache At Here)as(_&Gx&Rx&Cx&Keys&Shape).
subst site.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
pose proof(YVj h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At)as T.
destruct(YLO x target args p ls rt(Yc2 _ _ _ _(proj1 M)At)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
split.
- exact(YgJu input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low
(Yif x c bs target eq_refl(Keys target Key))
(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep HeadNib InputGap
(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(YcN x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
Run Time).
- intros Ix.
exact(YgK5 input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low
(Yif x c bs target eq_refl(Keys target Key))
(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep
(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(YcN x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
(YdM x c bs tx eq_refl Ix)Run Time).
Qed.
End QbZH.

Module QbZI.
Import Qb9D QcB QdE.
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
Import QGb Qjg QbTy QbZ1 QhF QbZ2 Qw3 QvS Qqp QbNV QbTk QbZG QbTl QbZH QbTr QbTs QDI QbNA Qiz Qar QY QT QU Qan QrP Qap QaC QdH QQ Qa8 QsN Q47 Qab Qai Qcg Qao QJ Qcd QeI Qac QJ8 Qaa QN Qa2 QG Qaz Qby Qd0 Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).

Theorem YgVO input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v sp watch rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Ya9 start ws ->
Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
Yq4 ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeS h bs target ->
YbF h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygx bs pl bo tx log msg fence items cache ->
w2n pl+64<=w2n ws ->Ycd h ws bs ->Ykl pl bs msg cache ->
(w2n target+27<=w2n bs+80 \/ (w2n Yz<=w2n target/\ w2n target+20<=dimword 64)) ->
G h ->R h ->
lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->
YbW x bs tx ->base_addr start=n2w sourceBase ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
YlB sp(globals x) ->scratchStart<=w2n watch ->w2n sp<=w2n watch ->
Ya3 x ev rec ->Ya3 t ev rec/\memory t watch=memory x watch.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Run Time Ix Base Bs HighPtr High Below Live.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(YMM h x site args At Here)as(-> &u&op&ol&ort&value&z&Visit&Called&Enter&Read&Resume).
assert(Close:Yl x=Yl z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
destruct(YgVN input ctxt s0 k lower sys head h u z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target YoM read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead(YAA pl bs msg cache ltac:(lia)ltac:(pose proof(proj1 Links)as(gp&_&_&_&_&_&gtop&gbt&gtf&gfm&gmf&gfh&_);lia)Loc)Gh Rh Visit Called Enter Read Tz)
as((Gz&Rz) &_).
destruct(YgK2 head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b YoM read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab&Gu&Ru&Cu&Keys&_).
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
pose proof(YVj h u ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell Visit)as Tu.
destruct(YLO u target read_args op ol ort(Yc2 _ _ _ _(proj1 M)Visit)Tu Called Enter)as(-> &Addr).
set(e:=set_locals ol(dec_clock u))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Visit)Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(Yhb h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed
(fun a L H=>Slab a ltac:(lia)H))as Pe.
destruct(YgIS input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Original)
U P Sponge Nib Work Addr Order PL Gap After O BA Low
(Yif u e bs target eq_refl(Keys target Key))
(YcK u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep K88 ltac:(lia)PW Pe Loc
(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(YcN u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)
Read Tz)as(Pz&next&Cz&GapZ&LocZ&_).
pose proof Rz as(_& (_&_&_&_&_&RMz&_) &_).
pose proof(YgVL z bs pl rows n bo arr tx log builder msg fence first target RMz
(proj2(YdM x z bs tx(eq_sym Close)Ix))Position)as Kz.
assert(Tx:Ya x(strlit "target")target)by(rewrite Resume;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(YgJs x target args p ls rt(Yc2 _ _ _ _(proj1 M)At)Tx Here En)as(-> &Ax).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Body.
split.
- exact(YgK9 input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb ev rec D Map Base Sys(Yn _ _ _ _ _ _ Hit Body)
U P Work Bs ltac:(lia)Fr(YhZ x c ev rec eq_refl Live)
Ax(All _ _ At)Order PL Gap After O BA Low
(YcK z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)
(Yif z c bs target Close Kz)
(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(YcN z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
Run Time).
- exact(YgV4 input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb sp watch D Map Base Sys(Yn _ _ _ _ _ _ Hit Body)
U P Work Bs ltac:(lia)HighPtr High Below Ax(All _ _ At)Order PL Gap After O BA Low
(YcK z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)
(Yif z c bs target Close Kz)
(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(YcN z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
Run Time).
Qed.
End QbZI.

Module QbZJ.
Import QcB QdE.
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
Import QbTg QvS Qqp QDI Qar QT QU Qan QrP QaC QQ QbT QsN QnT Q47 Qab Qai QJ Qac Qaa QN QG Qawo Qawq Qd0 QbTC QbTh QbMb Qcg Qap QbTD QbEX QJ8.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation body:=(Yh guestFn_set_storage).

Theorem YgVP input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->
account_key_phase true s tx target ->YeS s bs target ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists en fin,(YEL s ->YEL en) /\(forall ev rec,YH ev ->Ya3 s ev rec ->Ya3 en ev rec) /\(forall sp watch,YlB sp(globals s) ->w2n sp<=w2n watch ->scratchStart<=w2n watch ->memory en watch=memory s watch) /\
mapped en/\G en/\R en/\Ya en(strlit "addr")target/\
Ya en(strlit "key")kb/\Ya en(strlit "outer")address/\
evaluate(YeKp,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Phase Block Addr Key Run Time.
pose proof(path_mapped _ _ _ _ Map(Qaa.Yn _ _ _ _ _ _ Sys Path))as M.
destruct(YgIx s t target kb ret M Addr Key Run)
as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose(MoveG:=Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,Yl y=Yl x ->R x ->R y).
{ intros x y;exact(YcN x y bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items B L). }
destruct(YgJh input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Qaa.Yn _ _ _ _ _ _ Path At)U P(MoveG s account Entry Tables)
(MoveR s account Entry Rows)PL B L O BA Low Sponge Order OriginHead
(account_key_phase_frame true s account tx target Entry Phase)
(Yif s account bs target Entry Block)Arg Read ltac:(lia))as(Ga&Ra).
exists en,fin;split;[exact Width|split].
{ intros ev rec Fr Live.
apply(Yqi after en ev rec Frame).
exact(YgJi input ctxt s0 k account after target v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev rec
D Map(Qaa.Yn _ _ _ _ _ _(Qaa.Yn _ _ _ _ _ _ Sys Path)At)
(YjV bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))
(account_key_phase_frame true s account tx target Entry Phase)Arg Fr
(Yqi s account ev rec Entry Live)U P Read ltac:(lia)). }
split.
{ intros sp watch Ptr Below High.
rewrite(f_equal(@memory 64 _)Frame:memory en=memory after),<-(f_equal(@memory 64 _)Entry:memory account=memory s).
exact(Yfa1 input ctxt s0 k account after target v watch sp lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D(Qaa.Yn _ _ _ _ _ _(Qaa.Yn _ _ _ _ _ _ Sys Path)At)
(YjV bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))
(account_key_phase_frame true s account tx target Entry Phase)Arg
ltac:(rewrite(f_equal(@globals 64 _)Entry:globals account=globals s);exact Ptr)Below High U P Read ltac:(lia)). }
refine(conj _(conj(MoveG after en Frame Ga)(conj(MoveR after en Frame Ra)
(conj Ad(conj K(conj _(conj Tail Exit))))))).
- pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|
exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))].
- destruct Ra as(reg& (rn&_&_& (hp&outer&members&_&_&Id& (Ts&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts Slot).
Qed.
End QbZJ.

Module QbZK.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbTC QbNE QbTE QbTD QT QU Qap QaC Qsz QQ Qab Qcg QJ QzR QiH QPP QIw QajC QN Qaq Qas QzD QGV Qad QeP Qcp QazX Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import ListNotations.

Theorem journal_word {F}(s t:state 64 F)hp log inner key value ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->YaP s hp inner ->
w2n log+YJ<=w2n(Yx inner) ->w2n log+YJ<=w2n hp ->

FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Ya s(strlit "t")(Yx inner) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->forall a,scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros M H Lim Row Far Room J Cap T K V Run.
pose proof(w2n_lt hp)as Dim.
destruct(YecO _ s s t hp log inner key value ret Row M H Lim ltac:(lia)J Cap T K V(reached_root _ _)Run)
as(en&fin&rv&count&At&Ev&Fr&_&Te&Ke&Ve&Al&Span&_&Ge&De&Be&Jf).
set(top:=Yab hp(n2w(Yau inner)))in*.
assert(Hen:Yo en top).
{ unfold Yo;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(R:YaP en top inner).
{ apply(YWL en hp top inner);[|exact(proj1 Span)].
apply(Yep s en hp inner Row De Be).
intros b len a Seg C.
pose proof(YiI s hp inner b len Row Seg).
pose proof(YIx s hp log inner Row Far log YJ b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold YB,YU in*;lia. }
intros a High;rewrite(f_equal(@memory 64 _)Fr:memory t=memory fin).
change scratchStart with(w2n Yz)in High.
rewrite(YK2 en fin top inner key value rv(proj1 R)Hen(proj2 Span)
(path_mapped _ _ _ _ M At)Te Ke Ve Ev a High).
apply Jf;lia.
Qed.

Theorem YgVQ {F}(s t:state 64 F)hp log target key ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->YaP s hp target ->
w2n log+YJ<=w2n(Yx target) ->w2n log+YJ<=w2n hp ->
YEL s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Ya s(strlit "inner")(Yx target) ->Ya s(strlit "key")key ->
evaluate(YHt,s)=(Some(panSem.Return ret),t) ->forall a,scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros M H Fit Tr Far Room Width J Cap T K Run.
destruct(YgIz s t hp target key ret Width M H Fit T K Run)as(en&fin&rv&Site&Ev&Exit&Me&Tab&Key&Val&Gl&Span&Dom&Byte&Old).
set(h:=Yab hp(n2w 32))in*.
assert(He:Yo en h)by(unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Gl,FLOOKUP_UPDATE;exact J).
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)))by(rewrite Gl,FLOOKUP_UPDATE;exact Cap).
assert(Re:YaP en h target).
{ apply(YqI en hp h target);[apply(Yep s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;left;pose proof(YBL s hp target b len Tr Seg);unfold YB in W;lia. }
intros a High;rewrite(f_equal(@memory 64 _)Exit:memory t=memory fin).
rewrite(journal_word en fin h log target key hp rv Me He(proj2 Span)Re Far ltac:(lia)Je C Tab Key Val Ev a High).
apply Old;right;change scratchStart with(w2n Yz)in High;lia.
Qed.
End QbZK.

Module QbZL.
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
Import QbNE QT Qah Qap QFs Qbu QNs QfV Qpr QQ QJG Qaw Qcg QJ Qac Qbo QN Qad QbX Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.


Theorem YbKS {F}(s t:state 64 F)name hp:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->
evaluate(YeIZ name,s)=(None,t) ->forall a,scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros M H Fit Run.
destruct(Yc1 s t(Some name)_ _ Run)as(body&ls&rt&rv&mid& (vs&Args&Lookup&Tick) &Body&Frame&Loc).
pose proof(Ybp6(dec_clock s)vs ls rt body(proj1 M)Lookup)as Lex.
pose proof(table_decl)as D.
unfold lookup_code in Lookup;rewrite(proj1 M),D in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
intros a High;change(memory(Yl t)a=memory s a);rewrite Frame.
change(Yh guestFn_htab_new)with(DecCall(strlit "t")One(strlit "alloc")[panLang.Const(n2w 88)]table_fields)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(av&pc&ll&sh&val&u&last&A&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;injection A as<-.
assert(C:code en=Yi)by exact(proj1 M).
unfold lookup_code in Look;rewrite C,Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(YdT st u(n2w 88)val C eq_refl Call)as(p&Ptr&Room&Lim& -> &Mem&G)end.
change(Yo s p)in Ptr;unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
specialize(Room Fit);change(w2n hp+88<=w2n(Yab hp(n2w 88)))in Room.
lazymatch type of Tail with evaluate(_,?st)=_=>set(bound:=st)in*end.
pose proof(proj1(YQ _ _ _ _ Call M))as Cu.
assert(W:YeW table_fields bound a).
{ apply(Ybp2 bound hp a);[exact Cu|reflexivity| |change scratchStart with(w2n Yz)in High;lia].
intros key shape Known;assert(Ne:key<>strlit "t")by(intro Eq;subst key;discriminate Known).
unfold YIQ;unfold bound;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE.
repeat match goal with|-context[if ?d then _ else _]=>destruct d end;try congruence;exact(Lex key shape Known). }
change(memory last a=memory s a).
rewrite(YgR table_fields bound a Cu W(table_fields,bound)(reached_root _ _)ltac:(vm_compute;reflexivity)_ _ Tail).
change(memory u a=memory s a);rewrite Mem;reflexivity.
Qed.
End QbZL.
