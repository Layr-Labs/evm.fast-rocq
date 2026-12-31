From Candidate Require Import ProofBatch0000 ProofBatch0004 ProofBatch0007 ProofBatch0006 ProofBatch0008 ProofBatch0010 ProofBatch0014 ProofBatch0011 ProofBatch0005 ProofBatch0017 ProofBatch0015 ProofBatch0001 ProofBatch0003 ProofBatch0019 ProofBatch0018 ProofBatch0002 ProofBatch0013 ProofBatch0009 ProofBatch0012.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast GasLimit HostMemory.
From Galette.HOL.src.list.src.list Require extra.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE SubmissionModel Observations.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.compiler.backend.semantics Require targetSem.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.coretypes Require option.
Module QjX.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qbe QQ QN QbY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import Qmb QJ.
Import ffi.
Import GasLimit HostMemory.
Import Challenge NatE SubmissionModel Observations.
Import Submission.
Import targetSem.
Import Qdf Qa3f Qmo Qa50 Qas Qa4z QA2.
Import list.
Import QuM Qe7.
Lemma YasG {F} root(start:state 64 F)name args body sh ticks:FLOOKUP Yi name=Some(args,(body,sh)) ->ALL_DISTINCT(List.map fst args)=true -> @YamY F name ticks -> (forall s,reached root start body s ->mapped s ->Y7 s) ->Yb0 root start body(Ym9 body ticks).
Proof.
intros D Dist Paid Layout s r t k Site M E Nt W.
set(vs:=List.map(fun arg:mlstring*shape=>shape_argument(snd arg))args).
assert(L:lookup_code Yi name vs=Some(body,(FEMPTY|++ZIP(List.map fst args,vs),sh))).
{ unfold lookup_code;rewrite D,Dist.
match goal with|-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;unfold vs;clear;induction args;constructor;auto;symmetry;apply YaKD);rewrite B end;reflexivity. }
pose proof(Paid vs _ _ sh L s r t M(fun _=>Layout s Site M)E Nt)as T.
pose proof(Yaj4 body s k(proj1(Yaj0 _ _ _ _ D)) (proj1 M)W)as B.
rewrite E in B;cbn[snd]in B;unfold Ym9;lia.
Qed.
Definition YasH:=Ym9(Yh guestFn_decode_witness_to_mpt) (Yamf(strlit "decode_witness_to_mpt")).
Definition YasI f:=if bool_decide(f=strlit "decode_witness_to_mpt")then Some YasH else Yamy f.
Definition YasJ:=Ydr YasI(Yh guestFn_mpt_from_witness).
Definition YasK:=29856989740528143166085383970818076481050440906619598180584523609119833.
Example from_witness_checked:YasJ=Some YasK.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yamy.
Theorem YasL {F} root(start:state 64 F): (forall s,reached root start(Yh guestFn_decode_witness_to_mpt)s ->mapped s ->Y7 s) ->Yb0 root start(Yh guestFn_mpt_from_witness)YasK.
Proof.
intro Layout;refine(YND root start _ YasI _ _ _(YSo _)from_witness_checked).
intros f ps p sh n D;unfold YasI;destruct(bool_decide _)eqn:E.
- apply bool_decide_spec in E;subst f. intro P;apply(f_equal(fun x:option N=>match x with Some v=>v|None=>0 end))in P;cbn beta iota in P;subst n.
assert(Decl:FLOOKUP Yi(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(Yh guestFn_decode_witness_to_mpt,One)))by(vm_compute;reflexivity).
rewrite Decl in D;injection D as _<- _.
exact(YasG root start(strlit "decode_witness_to_mpt") [(strlit "db",One);(strlit "root_hash",One)] (Yh guestFn_decode_witness_to_mpt)One(Yamf(strlit "decode_witness_to_mpt"))Decl eq_refl(@Yamo F)Layout).
- intros V;apply YdP;exact(@Yan2 F f ps p sh n D V).
Qed.
Definition YasM:=128277744259533510708656699793290913515729684217665829217322936570491410600141210.
End QjX.
Module Qa5W.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qas QtE Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q8U.
Import Ast.
Import Parameters.
Import Qgn Qa0X Qa0Y QfC Qa1J Qbu Qap QaA.
Section RowPrice.
Context {F:Type}.
Variable price:N.
Hypothesis Paid:@Yb9 F YF(snd Yis)price.
Definition scan_cost_from_row n:=YF witness_scan+ (YF witness_scan+price)*n.
Theorem ranked_scan_from_row(s:state 64 F)rank:Y2K s rank ->forall r t k,evaluate(witness_scan,s)=(r,t) ->r<>Some TimeOut ->source_work YF witness_scan s=Some k ->k<=scan_cost_from_row rank.
Proof.
intros Start r t k E Nt W. refine(YnU YF _ _ Y2K price _ rank s r t Start E Nt k W).
intros z n v res u I Guard NZ Clock Body Good.
destruct I as[(-> &Stopped)|(hp&fp&sp&root&frames&mode&Config& ->)].
- change(eval z(Cmp NotEqual(Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v))in Guard.
cbn[eval]in Guard;rewrite Stopped in Guard;injection Guard as<-;contradiction.
- split.
+intros j J. exact(Paid(dec_clock z)res u j(proj1 Config)Body Good J).
+destruct res as[exit|].
*destruct exit;try(unfold YoK;lia);exfalso;exact(YaHw _ _ Body).
*exact(YaHz(dec_clock z)u hp fp sp root frames mode Config Body).
Qed.
Theorem ordered_scan_from_row(s:state 64 F)hp fp sp:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->after_declarations s(Yh guestFn__decode_witness_node_body) (fun u=>forall r t k,evaluate(witness_scan,u)=(r,t) ->r<>Some TimeOut ->source_work YF witness_scan u=Some k ->k<=scan_cost_from_row(scratchEnd-scratchStart+2)).
Proof.
intros M P O;cbn[Yh guestFn__decode_witness_node_body body after_declarations].
intros top[= <-]result[= <-]curp Pval curn Nval mode[= <-]slot[= <-]go[= <-].
match goal with|- forall _ _ _,evaluate(_,?st)=_ ->_=>set(entry:=st)end.
assert(Rank:Y2K entry(YoK(w2n sp-w2n fp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold Ysa;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry Ybv(n2w 0) /\ Ya entry YeK(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }
intros r t k E Nt W;pose proof(ranked_scan_from_row entry _ Rank r t k E Nt W)as Price.
assert(Bound:YoK(w2n sp-w2n fp) []1<=scratchEnd-scratchStart+2).
{ unfold YoK;cbn[chain_work];destruct O as(_&_&Low&Ord&High&_);lia. }
eapply N.le_trans;[exact Price|];unfold scan_cost_from_row;apply N.add_le_mono_l,N.mul_le_mono_l,Bound.
Qed.
End RowPrice.
End Qa5W.
Module Qa5X.
Import Base.
Import string.
Import mlstring.
Import Q4c Qmb QbQ QAT Qa0X Qbe Qbu Qap.
Open Scope N_scope.
Definition YasN:=Yalv++map strlit["_decode_step";"_resolve_step"].
Definition YasO:=fold_left Yalt YasN(Yalr(affine_prices 2)).
Lemma YasP {F}:@Ydp F(YaN YasO).
Proof.
apply(Yahv Yalt(fun m=>@Ydp F(YaN m))YasN); [intros;apply Yalu;assumption|intros;assumption|apply Yals,YWg].
Qed.
Definition YasQ:=Ydr(YaN YasO) (snd Yis).
Definition YasR:=5334572230366779640103550790730713866209484616862376.
Example checked_byte_witness:YasQ=Some YasR.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YasO YaN Ydr YasR.
Lemma YasS {F}:@Yb9 F YF(snd Yis)YasR.
Proof. exact(@YeF F(YaN YasO) (@YasP F) (snd Yis)YasR checked_byte_witness). Qed.
Import words.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qa5W Qb5 QT Qas Qa0Y QQ QaA QPl.
Definition decoder_from_row price:=declaration_work(Yh guestFn__decode_witness_node_body) (1+scan_cost_from_row price(scratchEnd-scratchStart+2)+(1+operand_steps(Var Local(strlit "result")))).
Lemma decoder_from_row_sound {F} price(s:state 64 F)hp fp sp: @Yb9 F YF(snd Yis)price ->mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Qb5.Ybr s(Yh guestFn__decode_witness_node_body) (decoder_from_row price).
Proof.
intros Paid M P O;apply YTJ.
eapply Ya9u;[|exact(ordered_scan_from_row price Paid s hp fp sp M P O)].
intros u bound r t k;exact(YaIX witness_scan(Var Local(strlit "result"))u t r k _ bound).
Qed.
Definition YasT:=66731156260092894739068376101697575665193558036470247822701.
Example checked_witness_body:decoder_from_row YasR=YasT.
Proof. vm_compute;reflexivity. Qed.
Theorem YasU {F} (s:state 64 F)hp fp sp:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Qb5.Ybr s(Yh guestFn__decode_witness_node_body)YasT.
Proof. rewrite<-checked_witness_body;apply decoder_from_row_sound,YasS. Qed.
End Qa5X.
Module Qa5Y.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaA QbY QT QN QQ.
Open Scope N_scope.
Import Qas Qb5 Qbe QsX.
Import Ast.
Import Qq5 QbQ Qmz QPl.
Section Decoder.
Context {F:Type} (body_price:N).
Hypothesis Decoder:forall(s:state 64 F)hp fp sp,mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ybr s(Yh guestFn__decode_witness_node_body)body_price.
Definition YasV:=2+(2+(1+(4+(body_price+YaKm))+2)).
Lemma YasW(s:state 64 F)hp fp sp:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ybr s(Yh guestFn__decode_witness_node_mpt)YasV.
Proof.
intros M P O r t k E ok W;unfold YasV.
refine(YpU _ _ _ _ _ _ _ _ _ _ E ok W);intros e V u o h U G H.
refine(YpU _ _ _ _ _ _ _ _ _ _ U G H);intros nd V' z res j Z G' J.
refine(YaIX _ _ _ _ _ _ _ _ Z G' J).
intros res' z' j';apply YaKj.
- exact M.
- intros ps p sh ls L.
assert(D:FLOOKUP Yi(strlit "_decode_witness_node_body")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_witness_node_body,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _<- _. match goal with|- Ybr ?entry _ _=>exact(Decoder entry hp fp sp M P O)end.
- exact(YeF(YaN Y8t)YaKl(YaKk(strlit "MptErr"))YaKm YaKn).
Qed.
Definition Y1Y:=1+(2+(2+(2+(1+((5+(YasV+10))+10))))).
Lemma YasX(s:state 64 F) :mapped s ->Y7 s ->Ybr s(Yh guestFn__decode_witness_node)Y1Y.
Proof.
intros M A. unfold Y1Y.
cbn[Yh guestFn__decode_witness_node body].
match goal with|- Ybr _(DecCall ?key ?sh ?f ?args ?q)_=>refine(YaKq key sh f args q 2(2+(2+(1+((5+(YasV+10))+10))))s(@Y7 F)_ _ _)end;[exact M| |].
- intros ps p ret ls L.
assert(D:FLOOKUP Yi(strlit "scratch_mark")=Some([], (Yh guestFn_scratch_mark,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _<- _;cbn zeta;split.
+intros r t k;exact(YeF(YaN Y8t)YaKl(Yh guestFn_scratch_mark)2 eq_refl(set_locals ls(dec_clock s))r t k M).
+intros v u E;rewrite evaluate_eqn in E;cbn[Yh guestFn_scratch_mark body evaluate_body]in E.
destruct(eval _ _);[destruct(_<=?_)|];injection E as _<-;exact A.
- intros u ls Mu(hp&fp&sp&P&O)r t k E ok W.
refine(YpU _ _ _ _ _ _ _ _ _ _ E ok W);intros e V z o h U G H.
refine(YpU _ _ _ _ _ _ _ _ _ _ U G H);intros nd V' z' o' j Z G' J.
lazymatch type of Z with evaluate(Seq ?p ?q,?entry)=_=>eapply(YGP p q(5+(YasV+10))10 entry)end;[exact Mu| | |exact Z|exact G'|exact J].
+apply YaKj;[exact Mu| |].
*intros ps p sh ls' L.
assert(D:FLOOKUP Yi(strlit "_decode_witness_node_mpt")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],(Yh guestFn__decode_witness_node_mpt,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _<- _. match goal with|- Ybr ?entry _ _=>exact(YasW entry hp fp sp Mu P O)end.
*apply(YeF(YaN Y8t)YaKl(YaKk(strlit "RlpErr"))10);vm_compute;reflexivity.
+apply(YeF(YaN Y8t)YaKl release_return 10);vm_compute;reflexivity.
Qed.
End Decoder.
End Qa5Y.
Module Qa5Z.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qa5X Qa5Y Qv2 Qa3J QBN QbQ Qbe Qa0Y Qb5 QT QN.
Open Scope N_scope.
Local Opaque Yi.
Definition YasY(f:mlstring):=match FLOOKUP Yi f with Some(_,(p,_))=>Some p|None=>None end.
Lemma YasZ {F} f p n:YasY f=Some p ->@Y1M F p n ->@Y79 F f n.
Proof. intros Fn Price ps body sh D;unfold YasY in Fn;rewrite D in Fn;injection Fn as ->;exact Price. Qed.
Definition Yasa ordinary price:=ordered_quote ordinary(YafK ordinary(strlit "_decode_witness_node")price)lookup_effects(Bind(Sequence Plain(Bind(Sequence Plain LastBind)))) (Yh guestFn_decode_witness_to_mpt).
Definition Yasb ordinary price:=ordered_quote ordinary(YafK ordinary(strlit "decode_witness_to_mpt")price)lookup_effects(Bind(Sequence Plain LastBind)) (drop_declarations storage_body).
Definition Yasc ordinary price:=ordered_quote ordinary(YafK ordinary(strlit "ws_storage_trie")price)Yafx(Bind(Bind(Sequence Plain LastBind))) (Yh guestFn_ws_get_storage).
Import Q4c QAT.
Definition Yasd:=map strlit["decode_account_from_leaf";"ws_get_account_optional";"ws_storage_root_of";
"get_pre_state_account_optional";"get_pre_tx_account";"idx_start_account"].
Definition Yase:=fold_left Yalt Yasd YasO.
Lemma Yasf {F}:@Ydp F(YaN Yase).
Proof.
apply(Yahv Yalt(fun m=>@Ydp F(YaN m))Yasd); [intros;apply Yalu;assumption|intros;assumption|apply YasP].
Qed.
Definition Yasg:=let ordinary:=YaN Yase in match Yasa ordinary(Y1Y YasT)with|Some public=>match Yasb ordinary public with|Some inner=>match Yasc ordinary(declaration_work storage_body inner)with|Some rd=>Some(public,inner,rd)|None=>None end|None=>None end|None=>None end.
Local Opaque Yase YasO YaN declaration_work Y1Y YasT.
Theorem Yash {F} pub inner rd:Yasg=Some(pub,inner,rd) -> @Y1M F(Yh guestFn_ws_get_storage)rd.
Proof.
unfold Yasg.
destruct(Yasa _ _)as[a|]eqn:Pub;[|discriminate].
destruct(Yasb _ _)as[b|]eqn:Storage;[|discriminate].
destruct(Yasc _ _)as[c|]eqn:Read;[|discriminate];intros[= <- <- <-].
assert(Node:@Y79 F(strlit "_decode_witness_node") (Y1Y YasT)).
{ apply(YasZ _(Yh guestFn__decode_witness_node));[vm_compute;reflexivity|].
exact(@YasX F YasT(@YasU F)). }
assert(Public:@Y79 F(strlit "decode_witness_to_mpt")a).
{ apply(YasZ _(Yh guestFn_decode_witness_to_mpt));[vm_compute;reflexivity|].
exact(YafD _ _ _(@Yasf F) (YafL _ _ _(@Yasf F)Node)Yaf5 _ _ _ Pub). }
assert(Trie:@Y79 F(strlit "ws_storage_trie") (declaration_work storage_body b)).
{ apply(YasZ _ storage_body);[vm_compute;reflexivity|];apply YafJ.
exact(YafD _ _ _(@Yasf F) (YafL _ _ _(@Yasf F)Public)Yaf5 _ _ _ Storage). }
exact(YafD _ _ _(@Yasf F) (YafL _ _ _(@Yasf F)Trie)Yafy _ _ _ Read).
Qed.
End Qa5Z.
Module Qa5a.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbY QT QN.
Open Scope N_scope.
Import Ast.
Import Qv2.
Local Opaque Yi.
Import Qa3L QDd.
Definition Yasi:=19906518464874900118980764669613737840758.
Lemma Yasj:Yag7 "ws_get_storage" 0 guestFn_get_pre_tx_storage=Some Yasi.
Proof. vm_compute;reflexivity. Qed.
Definition Yask:=Yasi+Yag0.
End Qa5a.
Module Qa5b.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbY QT QN.
Open Scope N_scope.
Import Ast.
Import Qbq Qmb QbQ Qv2.
Local Opaque Yi.
Import QDd Qa5a.
Definition Yasl:=YqS(YqS Yag5(strlit "st_le32")) (strlit "st_le64").
Definition Yasm:=Yag3(YaN(affine_prices 2))Yasl(strlit "get_pre_tx_storage")0(Yh guestFn_idx_start_storage).
Definition Yasn:=19906518464874900118187554684646653322836.
Example checked_index_quote:Yasm=Some Yasn.
Proof. vm_compute;reflexivity. Qed.
Lemma Yaso {F} : @YPZ F Yasl.
Proof. apply YaD9,YaD9,Yag6. Qed.
Definition Yasp:=Yasn+Yask.
End Qa5b.
Module Qa5c.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import Ast.
Import Qa5Z Qa5b Qa5a QDd Qv2 Qmb QbQ QT QN.
Open Scope N_scope.
Definition Yasq:=66731173110567081228068151496003115873348566579585942645787.
Example checked_storage_path:Yasg=Some(66731156260092894739068376101697575665986768045668094570380,66731156260092894758974894566572475784174322715011108590394,Yasq).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yasq Yi affine_prices Yag3 YaN.
Lemma Yasr {F}:@Y79 F(strlit "ws_get_storage")Yasq.
Proof.
apply(YasZ _(Yh guestFn_ws_get_storage));[vm_compute;reflexivity|].
exact(@Yash F _ _ _ checked_storage_path).
Qed.
Definition Yass:=Yasn+(Yasi+Yasq).
Lemma Yast {F}:@Y79 F(strlit "idx_start_storage")Yass.
Proof.
assert(Pre:@Y79 F(strlit "get_pre_tx_storage") (Yasi+Yasq)).
{ apply(YasZ _(Yh guestFn_get_pre_tx_storage));[vm_compute;reflexivity|].
exact(YagD _ _ _ _(@Yasr F)Yasj). }
apply(YasZ _(Yh guestFn_idx_start_storage));[vm_compute;reflexivity|].
apply(Yag4 _ _ _ _(YWg 2)Yaso Pre).
exact(Yag9 _ _ _ _ _ checked_index_quote _).
Qed.
End Qa5c.
Module Qa5d.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import Qa2l Q64 QU QhI QO9 QaO Qbu QQ QT QcZ Qfy QaB QfV Qbe Qap.
Open Scope N_scope.
Definition Yasu {F} base key scale off b:=forall(s u:state 64 F),mapped s ->evaluate(b,s)=(None,u) ->exists p i,Ya s base p/\ Ya s key i/\ sourceBase<=w2n(YgW p i scale+n2w off)%w<heapEnd.
Lemma Yasv {F} base key scale off g b price:0<scale<=32 -> (forall(s:state 64 F)v,eval s g=Some(ValWord v) ->v<>n2w 0 ->exists i,Ya s key i) ->framed base b=true -> @acts F key b(fun w=>(w+n2w 1)%w) -> @Yasu F base key scale off b -> @Yb9 F YF b price ->let loop:=While g b in @Yb9 F YF loop(YF loop+(YF loop+price)*YjW scale).
Proof.
intros Range Guard Frame Step Probe Price loop s r t k M E Good W.
set(rank:=fun st:state 64 F=>1+match eval st(indexed_address base key scale)with|Some(Val(Word w))=>Yxg(w+n2w off)%w scale|_=>0 end).
assert(K:k<=YF loop+(YF loop+price)*rank s).
{ eapply(YnU YF g b(fun st n=>mapped st/\ n=rank st)price); [|split;[exact M|reflexivity]|exact E|exact Good|exact W].
intros st j v res u[Map ->]G nz fuel Run Ok;split;[intros h H;exact(Price(dec_clock st)res u h Map Run Ok H)|].
destruct res as[res|];[destruct res|];try solve[unfold rank;lia].
- exfalso;destruct(Guard st v G nz)as(i&I);pose proof(Step(dec_clock st)i I)as No;rewrite Run in No;exact No.
- destruct(Probe(dec_clock st)u Map Run)as(p&i&P&I&Bounds).
pose proof(Step(dec_clock st)i I)as Inc;rewrite Run in Inc.
assert(Pu:Ya u base p)by(unfold Ya;rewrite(Ybf _ _ Frame _ _ _ Run Logic.I);exact P).
exists(rank u);split;[|split;[exact(YI _ _ _ _ Run Map)|reflexivity]].
unfold rank;rewrite(Yvc u _ _ _ _ scale Pu Inc),(Yvc st _ _ _ _ scale P I),Ya9i.
change(1+Yxg((YgW p i scale+n2w(1*scale))+n2w off)%w scale<1+Yxg(YgW p i scale+n2w off)%w scale).
rewrite N.mul_1_l,<-WORD_ADD_ASSOC,(WORD_ADD_COMM(n2w scale)),WORD_ADD_ASSOC.
apply N.add_lt_mono_l,Ya25;assumption. }
eapply N.le_trans;[exact K|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold rank,YjW;destruct(eval s _)as[[[w]| | ]|];try lia;unfold Yxg.
apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.
Import QfC Qa5 FrameIterationWork QdP.
Definition Yasw:=snd(YaVm guestFn_encode_logs).
Definition Yasx:=snd(YaVm guestFn_tx_put_access_list).
Lemma Yasy {F}:@Yasu F(strlit "p") (strlit "i")8 0 Yasw.
Proof.
intros s u M E;destruct(Ya9h Yasw(indexed_address(strlit "p") (strlit "i")8)false _ _ _ eq_refl E(or_introl eq_refl))as(v&V).
destruct(Ya7L _ _ s _(proj2 M)V)as(w&A&B).
destruct(Ya7J _ _ _ _ _ A)as(p&i&P&I&Eq);injection Eq as ->.
exists p,i;rewrite(proj1 WORD_ADD_0);auto.
Qed.
Lemma Yasz {F}:@Yasu F(strlit "recs") (strlit "i")24 16 Yasx.
Proof.
intros s u M E;destruct(YdV _ _ _ _ _ _ E)as(rec&t&A&Tail&_).
destruct(Ya7J s(strlit "recs") (strlit "i")24 _ A)as(p&i&P&I& ->).
destruct(YdV _ _ _ _ _ _ Tail)as(v&z&V&_).
set(entry:=set_var(strlit "rec")(ValWord(YgW p i 24))s)in*.
assert(Rec:Ya entry(strlit "rec") (YgW p i 24))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ya7L false(increment(strlit "rec")(n2w 16))entry v(proj2 M)V)as(w&Addr&Bounds).
rewrite(Ybh entry _ _(n2w 16)Rec)in Addr;injection Addr as<-;exists p,i;auto.
Qed.
Lemma Yat0 {F}:@acts F(strlit "i")Yasw(fun w=>(w+n2w 1)%w).
Proof. unfold Yasw;cbn[YaVm first_loop Yh guestFn_encode_logs body snd];counter_tail. Qed.
Lemma Yat1 {F}:@acts F(strlit "i")Yasx(fun w=>(w+n2w 1)%w).
Proof. unfold Yasx;cbn[YaVm first_loop Yh guestFn_tx_put_access_list body snd];counter_tail. Qed.
Definition Yat2 scale c(g:exp 64)b:=option_map(fun n=>(YF(While g b)+n)*YjW scale) (YmK c 1 b).
Definition Yat3 scale c:=normal_quote_using(Yat2 scale c)c.
Lemma Yat4 {F} name key scale off g b c: @Ydp F c ->0<scale<=32 -> (forall(s:state 64 F)v,eval s g=Some(ValWord v) ->v<>n2w 0 ->exists i,Ya s key i) ->framed name b=true -> @acts F key b(fun w=>(w+n2w 1)%w) -> @Yasu F name key scale off b -> @loop_obligations(Yat2 scale c)F(While g b).
Proof.
intros Env R G Fr Step Probe extra Q;unfold Yat2 in Q.
destruct(YmK c 1 b)as[n|]eqn:L;[|discriminate Q].
injection Q as<-;exact(Yasv _ _ _ _ _ _ _ R G Fr Step Probe(Y9o _ 1 Env _ _ L)).
Qed.
Lemma Yat5 {F} c n: @Ydp F c ->Yat3 24 c(Yh guestFn_tx_put_access_list)=Some n -> @Yb9 F YF(Yh guestFn_tx_put_access_list)n.
Proof.
intros Env Q;refine(YBz _ _ Env _ _ _ Q).
unfold Yh;cbn[guestFn_tx_put_access_list body loop_obligations];repeat split.
apply(Yat4(strlit "recs") (strlit "i")24 16 _ Yasx c Env); [split;reflexivity||discriminate| |reflexivity|apply Yat1|apply Yasz].
intros s v G NZ;destruct(lower_true _ _ _ _ G NZ)as(i&limit&I&_);exists i;exact I.
Qed.
Lemma Yat6 {F} c n: @Ydp F c ->Yat3 8 c(Yh guestFn_encode_logs)=Some n -> @Yb9 F YF(Yh guestFn_encode_logs)n.
Proof.
intros Env Q;refine(YBz _ _ Env _ _ _ Q).
unfold Yh;cbn[guestFn_encode_logs body loop_obligations];repeat split.
apply(Yat4(strlit "p") (strlit "i")8 0 _ Yasw c Env); [split;reflexivity||discriminate| |reflexivity|apply Yat0|apply Yasy].
intros s v G NZ;destruct(Ya0S _ _ _ _ G NZ)as(i&I&_);exists i;exact I.
Qed.
End Qa5d.
Module Qa5e.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qa5d Qmb QbQ QbP Qbe QoO Qbq QN QT Qap Qbu.
Open Scope N_scope.
Definition Yat7:=map strlit[
"logs_encoded_bound";"trap_with";"alloc";"rlp_be_len";"rlp_put_be";
"rlp_encode_word";"memzero";"heap_mark";"keccak_f1600";"keccak_absorb_block";
"memcpy";"keccak256";"heap_release";"add_to_bloom";"logs_bloom";
"rlp_write_header";"rlp_encode_bytes";"rlp_header_len";"rlp_list_header_len";"rlp_encode_list_header";
"rlp_finish_list";"access_list_payload_len";"bit_length64";"u256_bit_length";"u256_byte_length";
"tx_u256_encoded_len";"rlp_word_encoded_len";"auth_payload_len";"auth_list_payload_len";"tx_encode_bound";
"u256_limb";"u256_to_be_min";"tx_put_u256";"tx_put_to";"tx_put_blob_hashes";
"tx_put_authorizations"].
Definition Yat8:=fold_left YuV Yat7(affine_prices 1).
Definition Yat9(table:YoP)f d width:=match Yat3 width(YaN table) (Yh d)with|Some n=>table|+ (strlit f,n)|None=>table end.
Definition log_table:=Yat9 Yat8 "encode_logs" guestFn_encode_logs 8.
Definition YatA:=Yat9 log_table
"tx_put_access_list" guestFn_tx_put_access_list 24.
Definition YatB:=map strlit["encode_receipt";"tx_encode_generic";"encode_transaction"].
Definition YatC:=fold_left YuV YatB YatA.
Lemma YatD {F}:@Ydp F(YaN Yat8).
Proof. apply(Ypf YuV(fun m=>@Ydp F(YaN m)) (@YKp F)),YWg. Qed.
Lemma YatE {F} table f d width ps sh: @Ydp F(YaN table) ->FLOOKUP Yi(strlit f)=Some(ps,(Yh d,sh)) -> (forall n,Yat3 width(YaN table) (Yh d)=Some n -> @Yb9 F YF(Yh d)n) -> @Ydp F(YaN(Yat9 table f d width)).
Proof.
intros Env Decl Bound;unfold Yat9;destruct(Yat3 _ _ _)as[n|]eqn:Price;[|exact Env].
exact(YlN _ _ _ _ _ _ Env Decl(Bound n eq_refl)).
Qed.
Definition log_decl:FLOOKUP Yi(strlit "encode_logs")=Some([(strlit "dst",One);(strlit "logs",One)],(Yh guestFn_encode_logs,One)).
Proof. vm_compute;reflexivity. Qed.
Definition access_decl:FLOOKUP Yi(strlit "tx_put_access_list")=Some([(strlit "dst",One);(strlit "recs",One);(strlit "n",One)],(Yh guestFn_tx_put_access_list,One)).
Proof. vm_compute;reflexivity. Qed.
Definition YatF {F}:@Ydp F(YaN log_table):= @YatE F Yat8 "encode_logs" guestFn_encode_logs 8 _ _(@YatD F)log_decl(fun n=>Yat6 _ n(@YatD F)).
Definition YatG {F}:@Ydp F(YaN YatA):= @YatE F log_table "tx_put_access_list" guestFn_tx_put_access_list 24 _ _(@YatF F)access_decl(fun n=>Yat5 _ n(@YatF F)).
Definition YatH {F}:@Ydp F(YaN YatC):=Ypf YuV(fun m=>@Ydp F(YaN m)) (@YKp F)YatB YatA(@YatG F).
Definition receipt_price:=370039900350725829074299542736655584117228283399293201755731620083791.
Definition YatI:=8379371279692469871749504969089240480138718271064.
Example reflected_encoding_prices:(let m:=YatC in map(YaN m) (map strlit["encode_receipt";"encode_transaction"]))=[Some receipt_price;Some YatI].
Proof. vm_compute;reflexivity. Qed.
Local Opaque YatC YaN.
Lemma receipt_budget {F}:@Yb9 F YF(Yh guestFn_encode_receipt)receipt_price.
Proof.
eapply(@YatH F(strlit "encode_receipt") [(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)]_(Comb[One;One])receipt_price);[vm_compute;reflexivity|].
exact(f_equal(fun xs=>List.hd None xs)reflected_encoding_prices).
Qed.
End Qa5e.
Module Q8f.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qmb QbQ Qbe Qbq QT QN.
Open Scope N_scope.
Import QfV Qa5b QJ.
Definition YatJ:=map strlit["htab_item";"st_le32";"st_le64";"memcpy";"htab_find_leaf";"memeq";
"htab_get";"trap_with";"alloc";"htab_grow";"htab_new_node";"htab_new_leaf";
"htab_first_diff";"htab_new_internal";"htab_set";"record_pre_state_read";"heap_mark";"memzero";
"keccak_f1600";"keccak_absorb_block";"keccak256";"key_to_nibbles";"mpt_fail";"trie_walk";
"trie_lookup";"heap_release";"ws_account_leaf";"rlp_fail";"rlp_read_length";"rlp_item_header";
"scratch_mark";"scratch_release";"rlp_validate_items";"rlp_item_total";"rlp_list_count";"rlp_item_total_unchecked";
"rlp_list_to_slices";"rlp_item";"decode_account_from_leaf";"ws_get_account_optional";"get_pre_tx_account";"idx_start_account";
"u256_eq";"htab_new";"lst_new";"bal_ensure_account";"lst_push";"lst_upsert_idx";
"add_balance_change";"bal_list_remove_idx";"bal_remove_change";"add_nonce_change";"sk_make";"nodedb_lookup";
"ws_get_code";"get_code";"add_code_change";"add_storage_write";"htab_del";"remove_storage_write"].
Definition builder_table:=fold_left YuV YatJ(affine_prices 2).
Definition YatK f:=if decide(f=strlit "idx_start_storage")then Some Yasp else YaN builder_table f.
Definition YatL:=YmK YatK 2(Yh guestFn_update_builder_from_tx).
Import panSem.
Import Qv2.
Definition builder_work:=13466609398749234128129069229985577902073243865605993752136188641582344820794635952624760536883848892487390.
Example checked_builder_work:YatL=Some builder_work.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi YmK YaN builder_table builder_work Yasp.
Definition YatM {F}:@Ydp F(YaN builder_table):=Ypf YuV(fun m=>@Ydp F(YaN m)) (@YKp F)YatJ(affine_prices 2) (@YWg F 2).
End Q8f.
Module Qgl.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbp QY QaN QJ QXh Qa4 Qba QT QN Qap QaA QbY QfC QcE Qej QQ.
Open Scope N_scope.
Definition merge_call:prog 64:=Call(Some(None,None)) (strlit "incorporate_tx_into_block") [].
Definition Yih:=Yh guestFn_incorporate_tx_into_block.
Definition merge_mark(p:prog 64):=match p with Seq(Call _ f _)_=>bool_decide(f=strlit "incorporate_tx_into_block")|_=>false end.
Definition YDc:=match prefix_target merge_mark[]Yand with Some(Seq _ b)=>b|_=>Skip end.
Definition YatN:=before_mark merge_mark Yand.
Example YatO:prefix_target merge_mark[]Yand=Some(Seq merge_call YDc).
Proof. reflexivity. Qed.
Definition YatP {F} (settlement entry:state 64 F):=reached Yand settlement Yih entry/\ exists caller,caller_path merge_mark(Seq merge_call YDc)caller Yand settlement/\ globals entry=globals caller.
Lemma YatQ {F} (s t:state 64 F)k:mapped s ->evaluate(merge_call,s)=(None,t) ->source_work YF merge_call s=Some k ->exists(entry z:state 64 F)ret j,mapped entry/\ evaluate(Yih,entry)=(Some(panSem.Return ret),z) /\ source_work YF Yih entry=Some j/\ globals entry=globals s/\ reached merge_call s Yih entry/\ k=1+j.
Proof.
intros M E W;assert(Fn:FLOOKUP Yi(strlit "incorporate_tx_into_block")=Some([],(Yih,One)))by(vm_compute;reflexivity).
unfold merge_call in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W;cbn[extra.OPT_MMAP]in W.
unfold lookup_code in E,W;rewrite(proj1 M),Fn in E,W;cbn[list.ALL_DISTINCT list.ZIP list.LENGTH List.map fst snd]in E,W.
lazymatch type of E with context[bool_decide ?P]=>assert(Ok:bool_decide P=true)by(apply bool_decide_spec;constructor);rewrite Ok in E,W end;cbn[andb]in E,W.
destruct(clock s=?0)eqn:Clock;[discriminate E|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?entry)]=>set(start:=entry)in*end.
destruct(evaluate(Yih,start))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(YaD YF Yih start)as(j&J);rewrite J in W.
assert(Enter:entry_call s(strlit "incorporate_tx_into_block") []Yih FEMPTY One).
{ exists[];split;[reflexivity|split;[unfold lookup_code;rewrite(proj1 M),Fn;cbn[list.ALL_DISTINCT list.ZIP list.LENGTH List.map fst snd];rewrite Ok;reflexivity|apply N.eqb_neq,Clock]]. }
assert(R:reached merge_call s Yih start)by(eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Enter)]).
exists start,z,v,j;split;[exact M|];split;[exact B|];split;[exact J|];split;[reflexivity|];split;[exact R|];injection W as<-;change(1+(j+0)=1+j);lia.
Qed.
Theorem transaction_merge_work {F} (s t:state 64 F)ret k:mapped s ->evaluate(Yand,s)=(Some(panSem.Return ret),t) ->source_work YF Yand s=Some k ->exists(cut entry done_ tail last:state 64 F)result pre merge post,evaluate(YatN,s)=(None,cut) /\ source_work YF YatN s=Some pre/\ mapped entry/\ evaluate(Yih,entry)=(Some(panSem.Return result),done_) /\ source_work YF Yih entry=Some merge/\ mapped tail/\ evaluate(YDc,tail)=(Some(panSem.Return ret),last) /\ source_work YF YDc tail=Some post/\ YatP s entry/\ k=pre+1+merge+post.
Proof.
intros M Run W;destruct(Yg9 _ _ _ _ YatO _ _ _ _ _(reached_root _ s)Run)as(caller&last&Path&R&_&E).
destruct(YaD YF(Seq merge_call YDc)caller)as(suffix&S).
destruct(Yao6 _ _ _ _ _ Path k suffix W S)as(cut&pre&Cut&Pre&Sum).
assert(Mc:mapped caller)by(split;[rewrite(Ymf _ _ _ _ R);exact(proj1 M)|rewrite(YbJ _ _ _ _ R);exact(proj2 M)]).
destruct(YaaU merge_call YDc caller last ret suffix(fun a b v Run=>YiI merge_call eq_refl a b _ Run)E S)as(tail&j&h&Call&J&End&H&Eq).
destruct(YatQ _ _ _ Mc Call J)as(entry&z&result&m&Me&B&Cost&Gl&RM& ->).
assert(Origin:YatP s entry)by(split;[eapply QY.reached_trans;[eapply reached_child;[exact R|apply seq_left_run]|exact RM]|exists caller;auto]).
exists cut,entry,z,tail,last,result,pre,m,h;repeat first[assumption|exact(YI _ _ _ _ Call Mc)|split];lia.
Qed.
End Qgl.
Module Q6o.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qa5e Qa2k Qmb QbQ Qbe QbP Qbq QT.
Open Scope N_scope.
Definition YatR:=261336857795280741362244793799120674793211.
Definition YatS:=YatC|+ (strlit "secp256k1_recover",YatR).
Definition YatT:=map strlit["tx_signing_hash_mode";"signing_hash_pre155";"signing_hash_155";"signing_hash_2930";
"signing_hash_1559";"signing_hash_4844";"signing_hash_7702";"signature_recovery_parameters";"recover_transaction_public_key";
"sender_address_from_public_key";"recover_sender_with_chain_id"].
Definition YatU:=fold_left YuV YatT YatS.
Example recovery_lookup:YaN YaVk(strlit "secp256k1_recover")=Some YatR.
Proof. vm_compute;reflexivity. Qed.
Lemma YatV {F} (m donor:YoP)key value: @Ydp F(YaN m) -> @Ydp F(YaN donor) ->YaN donor key=Some value -> @Ydp F(YaN(m|+ (key,value))).
Proof.
intros M D V f ps p sh n Decl Q;unfold YaN in Q;rewrite FLOOKUP_UPDATE in Q.
destruct(decide _)as[->|];[injection Q as<-;exact(D _ _ _ _ _ Decl V)|exact(M _ _ _ _ _ Decl Q)].
Qed.
Definition YatW {F}:@Ydp F(YaN YatS):= @YatV F YatC YaVk(strlit "secp256k1_recover")YatR(@YatH F) (@YaVl F)recovery_lookup.
Definition YatX {F}:@Ydp F(YaN YatU):=Ypf YuV(fun m=>@Ydp F(YaN m)) (@YKp F)YatT YatS(@YatW F).
End Q6o.
Module Q5J.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qgl Q6o QSX QbQ Qbe QbP Qak QXh QbX QQ Qap QaA QT QJ.
Open Scope N_scope.
Definition YatY(first second:YoP)f:=match YaN first f with|Some n=>Some n|None=>YaN second f end.
Definition YatZ:=28116707968251753412722821994031952502502221301507882013254952.
Definition settle_price:=105255009181132128823045249672994747969344837156524801492451429387648609943807322.
Definition Yata:=YatZ+settle_price+32.
Lemma Yatb {F} a b:@Ydp F(YaN a) -> @Ydp F(YaN b) -> @Ydp F(YatY a b).
Proof. intros A B f ps p sh n D Q;unfold YatY in Q;destruct(YaN a f)eqn:L; [injection Q as<-;exact(A _ _ _ _ _ D L)|exact(B _ _ _ _ _ D Q)]. Qed.
Local Opaque YatU Y1l YaN.
Definition Yatc {F}:=@Yatb F _ _(@YatX F) (@YaOW F).
Import QU QZ.
Definition Yatd {F} (s:state 64 F) (message merge:N):Prop:=exists(entry done_ settlement combine final:state 64 F)out gas left bank result,reached Yag s(Yh guestFn_process_message_call)entry/\ mapped entry/\ evaluate(Yh guestFn_process_message_call,entry)=(Some(panSem.Return(ValWord out)),done_) /\ source_work YF(Yh guestFn_process_message_call)entry=Some message/\ Ya settlement(strlit "gas")gas/\ Yj done_ out 0=panSem.Word left/\ Yj done_ out 56=panSem.Word bank/\ eval settlement Yanb=Some(ValWord(gas-left-bank)%w) /\ reached Yag s Yand settlement/\ globals settlement=globals done_/\ YatP settlement combine/\ mapped settlement/\ mapped combine/\ evaluate(Yih,combine)=(Some(panSem.Return result),final) /\ source_work YF Yih combine=Some merge.
Definition Yate {F} message merge:=exists s:state 64 F,Yatd s message merge.
End Q5J.
Module Qa5f.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbY QT QN QQ.
Open Scope N_scope.
Import Qas.
Import Ast.
Import Qbq Qv2.
Local Opaque Yi.
Import QJ.
Lemma Yatf {F} allow p(s:state 64 F)q u: @YPZ F allow ->arena_check allow p=true ->mapped s ->Y7 s ->child_run p s q u ->Y7 u.
Proof.
intros Env Check M A Child;destruct Child;try exact A.
- cbn[arena_check]in Check;apply Bool.andb_true_iff in Check as[Left Right].
eapply(YvQ _ Env _ Left);[exact M|exact A|eassumption|exact I].
- cbn[arena_check]in Check. eapply(YvQ _ Env _ Check(dec_clock s));[exact M|exact A|eassumption|].
destruct H3 as[->| ->];exact I.
- destruct dst as[[kind name]|];discriminate Check.
- cbn[arena_check]in Check;apply Bool.andb_true_iff in Check as[Head Tail].
destruct H as(vs&Args&Lookup&Clock);rewrite(proj1 M)in Lookup.
exact(Env _ Head _ _ _ _ Lookup(dec_clock s)u val M A H0).
Qed.
End Qa5f.
Module Qa5g.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbY Qap QT QN QkF.
Open Scope N_scope.
Import Qas Qbe.
Import Ast.
Import Qbq Qv2.
Local Opaque Yi.
Import QJ Qxz Qa5f QfV.
Section OrderedCounter.
Context {F:Type}.
Variable allow:mlstring->bool.
Hypothesis effects:@YPZ F allow.
Definition Yatg(_:prog 64) (s:state 64 F) :=Y7 s.
Lemma Yath(valid:prog 64->state 64 F->Prop)loop(loops:forall g b,arena_check allow b=true ->forall extra,loop g b=Some extra ->YCN valid(While g b) (YF(While g b)+extra)):forall p,arena_check allow p=true ->context_checks valid(arena_check allow)loop p.
Proof.
fix IH 1;intros p Safe;destruct p;split;try exact Safe;cbn[arena_check]in Safe;try exact I;try solve[apply IH,Safe|apply Bool.andb_true_iff in Safe as[L R];split;apply IH;assumption|apply Bool.andb_true_iff in Safe as[L R];apply IH,R|apply loops,Safe].
destruct o as[[dst[[tag[key h]]|]]|];try exact I;destruct dst as[[kind slot]|];discriminate Safe.
Qed.
Lemma Yati callee d:YaN1 Yatg callee ->forall p n,arena_check allow p=true ->YmK callee d p=Some n -> @Y1M F p n.
Proof.
intros env;induction d as[|d IH];intros p n Safe Q s M A r t k E ok W.
all:eapply(@YaN4 F Yatg(arena_check allow)_ _ _ env p n _ Q s r t k A M E ok W).
Unshelve.
all:try exact(fun p s q u=>@Yatf F allow p s q u effects).
all:apply Yath;[|exact Safe].
- intros g b H extra Price st res u j _ Map Run Good Work.
exact(YaEE _ _ _ _ st j Price(proj1 Map)Work).
- intros g b H extra Price;cbn[counted_loop_extra]in Price.
destruct(normal_quote_using _ _ b)as[v|]eqn:B in Price;[|discriminate].
eapply(Yapl Yatg);[|exact Price|].
+intros st q u Map Order Step;exact(@Yatf F allow(While g b)st q u effects H Map Order Step).
+intros st res u j Order Map;exact(IH _ _ H B st Map Order res u j).
Qed.
End OrderedCounter.
End Qa5g.
Module QpM.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import QU QdB QQ Qbe Qap.
Open Scope N_scope.
Import QJ.
Import string.
Import mlstring.
Definition scan_keys(g:exp 64) :=match g with|Cmp Less(Var Local i) (Var Local upper)=>Some(i,upper) |_=>None end.
Fixpoint scan_extra(limit:mlstring->mlstring->option N)callee depth g b:option N:=match depth with|O=>None|S d=>match scan_keys g,normal_quote_using(scan_extra limit callee d)callee b with|Some(i,upper),Some n=>match limit i upper,nested_stride i b with|Some cap,Some 1=>if cap<? dimword 64 then Some((YF(While g b)+n)*cap)else None|_,_=>None end|_,_=>None end end.
Definition scan_quote limit callee depth:=normal_quote_using(scan_extra limit callee depth)callee.
Definition Yatj {F} (valid:prog 64->state 64 F->Prop)limit g b:=forall i upper cap,scan_keys g=Some(i,upper) ->limit i upper=Some cap ->forall s v,mapped s ->valid(While g b)s ->eval s g=Some(ValWord v) ->v<>n2w 0 ->exists w,Ya s i w/\ w2n w<cap.
Import Qas.
Definition YOz {F} root(start:state 64 F)p s:=reached root start p s/\ Y7 s.
Fixpoint program_ranges {F} (valid:prog 64 ->state 64 F ->Prop)limit(p:prog 64) :Prop:=match p with|While g b=>Yatj valid limit g b/\ program_ranges valid limit b|Seq a b|If _ a b=>program_ranges valid limit a/\ program_ranges valid limit b|Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>program_ranges valid limit b|_=>True end.
End QpM.
Module Qa5h.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qbq QT.
Open Scope N_scope.
Import QJ Qa3M QIL Q8f.
Definition YVi:=fold_left Yafd(YatJ++map strlit["get_pre_tx_storage";"idx_start_storage";"update_builder_from_tx";
"htab_union_into";"merge_tx_into_block"])YagI.
Lemma Yatk {F} : @YPZ F YVi.
Proof. exact(@Yaff F _ _(@YagJ F)). Qed.
Example incorporation_arena_checks: (arena_check YVi(Yh guestFn_update_builder_from_tx),arena_check YVi(Yh guestFn_incorporate_tx_into_block))=(true,true).
Proof. vm_compute;reflexivity. Qed.
End Qa5h.
Module QVH.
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
Import QQ QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdP QaR QdG Qab Qe3 QbY QqB Qao Qbb Qgv Qa6 QuP Qfy.
Import Parameters SourceSemantics.
Definition YCl stride:= (2952790016-2701131776-88)/(stride+40)-1.
Lemma Yatl {F} (s:state 64 F)tab keys nodes order pos size stride cap:mapped s ->YdT s tab keys nodes order pos size stride cap ->cap<=YCl stride/\ w2n pos<=YCl stride.
Proof.
intros(_&Dom) ((A&B&C) &D&E&Pos&_& (Valid&_) &_).
rewrite(proj1 WORD_ADD_0),Dom in Valid;destruct(YCt _ Valid)as[Low _].
change(2701131776<=w2n tab)in Low;change(w2n order+(cap+1)*8<=2952790016)in C.
assert(Fits:(cap+1)*(stride+40)<=2952790016-2701131776-88)by nia.
assert(Q:cap+1<=(2952790016-2701131776-88)/(stride+40)).
{ apply N.div_le_lower_bound;[lia|rewrite N.mul_comm;exact Fits]. }
unfold YCl;lia.
Qed.
End QVH.
Module QTI.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbY QT QN.
Open Scope N_scope.
Import Ast.
Import Qbq QbQ Qv2.
Local Opaque Yi.
Import QpM Q8f.
Definition Yatm(outer inner:N)i upper:=if decide((i,upper)=(strlit "i",strlit "cap"))then Some outer else if decide((i,upper)=(strlit "j",strlit "icap"))then Some inner else None.
Definition Yatn outer inner:=scan_quote(Yatm outer inner)YatK 2(Yh guestFn_update_builder_from_tx).
Import Qa5h Qa5b QJ.
Local Opaque scan_quote program_ranges Yi builder_table YaN Yasp arena_check YVi.
Definition Yato:=543911243972329305311567121819378407443896819840524141007344080031659094824853110.
End QTI.
Module Q5m.
Import Base.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qa5c Qa5Z Q8f Q5J QJ Qv2 QT.
Open Scope N_scope.
Definition Yatp:=YatY Yase builder_table.
Definition Yatq:=Qa3J.YafK Yatp(strlit "idx_start_storage")Yass.
Local Opaque Yase builder_table Yass.
Definition Yatr:=293486803080831472088749006331653570459802966806224825713756573228073000.
End Q5m.
Module QT6.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qmb QbQ Qbe Qap Qbu Qbq QT.
Open Scope N_scope.
Import QfV.
Definition merge_helpers:=map strlit["htab_new";"htab_item";"htab_union_into"].
Definition Yats:=fold_left YuV merge_helpers(affine_prices 2).
Definition Yatt:=YmK(YaN Yats)2(Yh guestFn_merge_tx_into_block).
Definition Yatu:=6773837220382997435376652345478208597461006057695486526214165273378887374388769.
Example block_merge_quote:Yatt=Some Yatu.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yats affine_prices YuV YaN YmK.
Definition Yatv {F}:@Ydp F(YaN Yats):=Ypf YuV(fun m=>@Ydp F(YaN m)) (@YKp F)merge_helpers(affine_prices 2) (@YWg F 2).
Theorem Yatw {F}:@Yb9 F YF(Yh guestFn_merge_tx_into_block)Yatu.
Proof. exact(@Y9o F(YaN Yats)2(@Yatv F) (Yh guestFn_merge_tx_into_block)Yatu block_merge_quote). Qed.
End QT6.
Module Q51.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qmo QT QJ QuM.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qjf QbX Qe7 Q5m QT6.
Definition Yatx:=6+Yatr+Yatu.
End Q51.
Module Qkw.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qbe QN QbQ QbY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QAT.
Import list.
Import QJ QfV QuM Qp5 Qjf Qe7 Qoa Qe9 QCJ QVC.
Definition Yaty:=List.map strlit["lst_new";"bal_ensure_account";"add_storage_read";"add_touched_account";"htab_keys";"u256_from_be";"bal_sort_gt"].
Definition Yatz:=fold_left YQ2 Yaty Yarj.
Definition YtB f:=match YaN Yatz f with Some n=>Some n|None=>YasB f end.
Definition Yau0(sort:N)f:=if bool_decide(f=strlit "sort_elems")then Some sort else YtB f.
Definition Yau1 sort:=Ydr(Yau0 sort)(Yh guestFn_sorted_keys32).
Definition Yau2 sort f:=if bool_decide(f=strlit "sorted_keys32")then Yau1 sort else Yau0 sort f.
Definition Yau3 sort:=Yas3(Yau2 sort)2(Yh guestFn_bal_encode_account).
Definition Yau4 sort f:=if bool_decide(f=strlit "bal_encode_account")then Yau3 sort else Yau2 sort f.
Definition Yau5 sort:=Yas3(Yau4 sort)2(Yh guestFn_build_block_access_list_rlp).
Import QoO.
Local Opaque Yarj YasB.
Lemma Yau6 {F}:@Ydp F(YaN Yatz).
Proof.
unfold Yatz;refine(Yahv YQ2(fun m=>@Ydp F(YaN m))Yaty _ Yaty Yarj(fun b H=>H)Yarq).
intros m f Env _;unfold YQ2;destruct(FLOOKUP Yi f)as[[ps[b sh]]|]eqn:D;[|exact Env].
destruct(YmK _ _ _)as[j|]eqn:Q;[|exact Env].
exact(YlN m f ps b sh j Env D(Y9o _ 2 Env b j Q)).
Qed.
Lemma Yau7 {F}:@Ydp F YtB.
Proof.
intros f ps p sh n D;unfold YtB;destruct(YaN Yatz f)eqn:B;[intros[= <-];exact(Yau6 _ _ _ _ _ D B)|exact(YasE _ _ _ _ _ D)].
Qed.
Local Opaque YtB.
Lemma Yau8 {F} root(start:state 64 F)rest name ps p sh quote:Yik root start rest ->FLOOKUP Yi name=Some(ps,(p,sh)) -> (forall n,quote=Some n ->Yb0 root start p n) ->Yik root start(fun f=>if bool_decide(f=name)then quote else rest f).
Proof.
intros Env Decl Body f args b ret n D;destruct(bool_decide(f=name))eqn:C;[|exact(Env _ _ _ _ _ D)].
apply bool_decide_spec in C;subst f;rewrite Decl in D;injection D as _<- _;exact(Body _).
Qed.
Theorem Yau9 {F} root(start:state 64 F)sort n:Yb0 root start(Yh guestFn_sort_elems)sort ->Yau5 sort=Some n ->Yb0 root start(Yh guestFn_build_block_access_list_rlp)n.
Proof.
intros Sort Q.
assert(E:Yik root start(Yau0 sort)).
{ unfold Yau0;refine(Yau8 root start YtB(strlit "sort_elems") [(strlit "p",One);(strlit "n",One);(strlit "esz",One);(strlit "kind",One);(strlit "tmp",One)] (Yh guestFn_sort_elems)One _ _ _ _).
- intros f ps p sh k D P;apply YdP;exact(Yau7 _ _ _ _ _ D P).
- vm_compute;reflexivity.
- intros k[= <-];exact Sort. }
assert(K:Yik root start(Yau2 sort)).
{ unfold Yau2;refine(Yau8 root start _(strlit "sorted_keys32") [(strlit "t",One);(strlit "tmp",One)] (Yh guestFn_sorted_keys32) (Comb[One;One])_ E _ _).
- vm_compute;reflexivity.
- intros k P;exact(YND root start _ _ E _ _(YSo _)P). }
assert(A:Yik root start(Yau4 sort)).
{ unfold Yau4;refine(Yau8 root start _(strlit "bal_encode_account") [(strlit "dst",One);(strlit "addr",One);(strlit "ad",One);(strlit "tmp",One)] (Yh guestFn_bal_encode_account)One _ K _ _).
- vm_compute;reflexivity.
- intros k P;exact(Yas6 root start _ 2 K _ _ P). }
exact(Yas6 root start _ 2 A _ _ Q).
Qed.
End Qkw.
Module Qa5i.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qbq QSX Qa3S Qmb QoO Qbe QbQ QN QT Qbu Qap.
Open Scope N_scope.
Definition YauA:=Y1l|+ (strlit "compute_jumpdests",Yagx).
Definition YauB:=List.map strlit["get_pre_state_account";"acct_is_empty";"is_account_alive";"get_delegated_code_address"].
Definition ready_table:=List.fold_left YuV YauB YauA.
Definition YauC:=Ydr(YaN ready_table) (Yh guestFn_prepare_dispatch).
Definition YauD:=19885858311591827617579760673718272046076810437319864443564883.
Example checked_dispatch_prep:YauC=Some YauD.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Y1l YaN YuV.
Lemma YauE {F}:@Ydp F(YaN ready_table).
Proof.
assert(JD:FLOOKUP Yi(strlit "compute_jumpdests")=Some([(strlit "code",panLang.One);(strlit "n",panLang.One)],(Yh guestFn_compute_jumpdests,panLang.One)))by(vm_compute;reflexivity).
pose proof(@YlN F _ _ _ _ _ _ YaOW JD Yagy)as Seed.
exact(Ypf YuV(fun t=>@Ydp F(YaN t)) (@YKp F)YauB YauA Seed).
Qed.
Theorem YauF {F}:@Yb9 F YF(Yh guestFn_prepare_dispatch)YauD.
Proof. exact(@YeF F(YaN ready_table)YauE _ _ checked_dispatch_prep). Qed.
End Qa5i.
Module Qa5j.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QcZ QQ QdB.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import Qfy QaB QhI.
Import QO9 Qaa Qbu Qap QaA.
Import string.
Import mlstring.
Import Ast.
Import Qbu Qap QaA QYB QT.
Definition YLk:=match QYB.first_while(Yh guestFn_set_delegation)with|Some(g,b)=>While g b|None=>Skip end.
Definition Yza:=match YLk with While _ b=>b|_=>Skip end.
Definition YauG:=indexed_address(strlit "auths")(strlit "i")120.
Local Opaque evaluate.
Lemma YauH {F} (s t:state 64 F):mapped s ->evaluate(Yza,s)=(None,t) ->exists w,eval s YauG=Some(ValWord w) /\ sourceBase<=w2n w<heapEnd.
Proof.
intros M E;destruct(YdV _ _ _ _ _ _ E)as(v&u&A&Next&_).
change(eval s YauG=Some v)in A.
destruct(Ya7J s(strlit "auths") (strlit "i")120 v A)as(p&i&P&I& ->).
destruct(YdV _ _ _ _ _ _ Next)as(z&u1&_&Next1&_).
destruct(YdV _ _ _ _ _ _ Next1)as(cid&u2&Read&_).
exists(YgW p i 120);split;[exact A|].
cbn[eval is_wf_shape extra.OPT_MMAP set_var set_locals locals]in Read;rewrite !FLOOKUP_UPDATE in Read.
cbn in Read;rewrite ?(proj1 WORD_ADD_0)in Read;unfold mem_load in Read;cbn[mem_load_f]in Read.
destruct(classical_dec _)as[D|]in Read;[|discriminate Read].
change(memaddrs s(YgW p i 120))in D;rewrite(proj2 M)in D;destruct(YCt _ D);lia.
Qed.
Lemma YauI w:sourceBase<=w2n w<heapEnd ->Yxg(w+n2w 120)%w 120<Yxg w 120.
Proof.
intro Room;unfold Yxg;rewrite Yo by(change(dimword 64)with 18446744073709551616;change(2701131776<=w2n w<33806089704)in Room;lia).
rewrite !N.max_r by lia;lia.
Qed.
Lemma YauJ {F} price:@Yb9 F YF Yza price -> @Yb9 F YF YLk(YF YLk+(YF YLk+price)*YjW 120).
Proof.
intros Price s r t k M E Good W.
set(rank:=fun st:state 64 F=>1+match eval st YauG with Some(Val(Word w))=>Yxg w 120|_=>0 end).
set(g:=Cmp Less(Var Local(strlit "i")) (Var Local(strlit "n")):exp 64).
change(evaluate(While g Yza,s)=(r,t))in E;change(source_work YF(While g Yza)s=Some k)in W.
assert(C:k<=YF YLk+(YF YLk+price)*rank s).
{ eapply(YnU YF g Yza(fun st n=>mapped st/\ n=rank st)price); [|exact(conj M eq_refl)|exact E|exact Good|exact W].
intros st n v res u[Map ->]G NZ Cl Run Ok;split;[intros h H;exact(Price(dec_clock st)_ _ h Map Run Ok H)|].
destruct(Ya0S _ _ _ _ G NZ)as(i&I&Rng).
pose proof(YhZ(strlit "i")Yza 1 eq_refl(dec_clock st)i I)as Delta;rewrite Run in Delta.
destruct res as[rr|];[destruct rr|];try solve[unfold rank;lia|contradiction].
destruct(YauH(dec_clock st)u Map Run)as(w&A&Room).
destruct(Ya7J(dec_clock st) (strlit "auths") (strlit "i")120 _ A)as(p&idx&P&Ix&Eq);injection Eq as ->.
change(Ya st(strlit "i")idx)in Ix;unfold Ya in Ix;rewrite I in Ix;injection Ix as<-.
pose proof(YhZ(strlit "auths")Yza 0 eq_refl(dec_clock st)p P)as Same;rewrite Run,(proj1 WORD_ADD_0)in Same.
exists(rank u);split;[|split;[exact(YI _ _ _ _ Run Map)|reflexivity]].
unfold rank,YauG;rewrite(Yvc u _ _ _ _ 120 Same Delta),Ya9i.
change(1*120)with 120;unfold dec_clock in A;rewrite eval_set_clock in A;unfold YauG in A;rewrite A;apply N.add_lt_mono_l,YauI,Room. }
eapply N.le_trans;[exact C|];apply N.add_le_mono_l,N.mul_le_mono_l;unfold rank,YjW.
destruct(eval s _)as[[[w]| |]|];try lia;unfold Yxg;apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.
Local Lemma signed_auth_guard {F} (s:state 64 F)i n w:Ya s(strlit "i")i ->Ya s(strlit "n")n ->eval s(Cmp Less(Var Local(strlit "i")) (Var Local(strlit "n")))=Some(ValWord w) ->w<>n2w 0 ->Ye6 i<Ye6 n.
Proof.
intros I N;cbn[eval];rewrite I,N;cbn[word_cmp ValWord];rewrite word_lt_Zs.
destruct(Z.ltb_spec(Zs i)(Zs n));intros[= <-]NZ;[pose proof(signed_index_Z i);pose proof(signed_index_Z n);lia|contradiction].
Qed.
  End Qa5j.
Module Qa5k.
Import Base.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import Qa5i Qa5j Q6o Qbq QbQ Qmb QoO Qbe QN QT Qbu Qap Qfy.
Open Scope N_scope.
Definition YauK:=261336857797455640426627111701187798234936.
Example recover_authority_quote:Ydr(YaN YatU)(Yh guestFn_recover_authority)=Some YauK.
Proof. vm_compute;reflexivity. Qed.
Definition YauL:=ready_table|+ (strlit "recover_authority",YauK).
Definition YauM:=List.map strlit["is_valid_delegation";"validate_authorization_checks";"account_exists";"set_code";"increment_nonce"].
Definition YauN:=fold_left YuV YauM YauL.
Local Opaque YaN ready_table YatU YuV.
Lemma YauO {F}:@Ydp F(YaN YauN).
Proof.
assert(Fn:FLOOKUP Yi(strlit "recover_authority")=Some([(strlit "auth",One)],(Yh guestFn_recover_authority,One)))by(vm_compute;reflexivity).
pose proof(@YeF F _ YatX _ _ recover_authority_quote)as R.
pose proof(@YlN F _ _ _ _ _ _ YauE Fn R)as S.
exact(Ypf YuV(fun t=>@Ydp F(YaN t)) (@YKp F)YauM YauL S).
Qed.
Definition item_quote:=Ydr(YaN YauN)Yza.
Definition YauP(price:N) (g:exp 64) (b:prog 64):=Some((YF(While g b)+price)*YjW 120).
Definition YauQ price:=normal_quote_using(YauP price)(YaN YauN)(Yh guestFn_set_delegation).
Definition item_price:=25591743792530026171871010946008750840926254800628651894652906.
Definition YauR:=6633584315506222343477922255396674188764548999776063479588905761232936.
Example checked_authorizations:(item_quote,YauQ item_price)=(Some item_price,Some YauR).
Proof. vm_compute;reflexivity. Qed.
Theorem YauS {F}:@Yb9 F YF(Yh guestFn_set_delegation)YauR.
Proof.
pose proof(f_equal fst checked_authorizations)as Quote;change(item_quote=Some item_price)in Quote.
pose proof(@YeF F(YaN YauN)YauO Yza item_price Quote)as Item.
refine(@YBz _ _ _ YauO _ _ _(f_equal snd checked_authorizations)).
unfold Yh;cbn[guestFn_set_delegation body loop_obligations].
repeat split;intros extra[= <-];exact(YauJ item_price Item).
Qed.
End Qa5k.
Module QTx.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT Qe3.
Import Ast.
Import QdP Qax Qa12 Qa1 Qgn QdA.
Lemma YauT {F} origin base size(s:state 64 F) :size+32<dimword 64 ->YBP(YBP 0 size 32)size 8=size ->YaGj origin base size 0 s ->w2n base+size<=dimword 64 ->YIi(Seq(chunk(strlit "i") (strlit "n")32(wide_block zero_parts)) (chunk(strlit "i") (strlit "n")8(word_block zero_parts)))s(YaGj origin base size size).
Proof.
intros Fit End[C R]room;apply YaGV;eapply YaGc.
- exact(YaGW _ _ 32(wide_block zero_parts)size(YaGX origin base size) (fun st H=>H)ltac:(lia)ltac:(lia) (fun x st more cur region=>YaGf origin base size st x cur region more room)0 s ltac:(lia)C R).
- intros u[Cur Region];change(cursor u(strlit "i") (strlit "n") (YBP 0 size 32)size)in Cur.
pose proof(YaGW _ _ 8(word_block zero_parts)size(YaGX origin base size) (fun st H=>H)ltac:(lia)ltac:(lia) (fun x st more cur region=>YaGg origin base size st x cur region more room) (YBP 0 size 32)u ltac:(apply Ya0X;lia)Cur Region)as Done.
rewrite End in Done;exact Done.
Qed.
Lemma YauU {F} (s t:state 64 F)size base value:size+32<dimword 64 ->YBP(YBP 0 size 32)size 8=size ->Ya s(strlit "dst")base ->Ya s(strlit "n") (n2w size) ->aligned 3 base ->w2n base+size<=dimword 64 ->evaluate(Yh guestFn_memzero,s)=(Some(panSem.Return value),t) ->value=ValWord(n2w 0) /\ globals t=globals s/\ forall a,Yx2 base size a ->memory t a=memory s a.
Proof.
intros Fit End D N A room E;change(Yh guestFn_memzero)with(Y6l(strlit "i") (strlit "n")zero_parts)in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v&u& [= <-] &B& ->).
set(entry:=set_var(strlit "i") (ValWord(n2w 0))s)in B.
assert(start:YaGj s base size 0 entry)by(unfold YaGj,cursor,YaGX,entry,Ya;cbn[set_var set_locals locals memory globals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity).
pose proof(YauT s base size entry Fit End start room)as passes.
destruct(YaGh(If(alignment_test zero_parts) (Seq(chunk(strlit "i") (strlit "n")32(wide_block zero_parts)) (chunk(strlit "i") (strlit "n")8(word_block zero_parts)))panLang.Skip)_ entry _ _(YaGj s base size size)ltac:(unfold YIi;rewrite Yrb;[exact passes|apply YaGl with(base:=base);[exact(proj1(proj2 start))|exact A]])B)as(mid& [cur[dst[glob same]]] &tail).
unfold scan_suffix in tail;do 2(rewrite(evaluate_eqn(Seq _ _))in tail;cbn[evaluate_body]in tail;rewrite fix_clock_evaluate in tail;match type of tail with context[evaluate(?lp,mid)] =>let skip:=fresh in assert(skip:evaluate(lp,mid)=(None,mid))by(apply YaGi;first[rewrite(Y0R mid _ _ 8 true size size cur ltac:(lia)ltac:(lia)ltac:(discriminate))|rewrite(Y0R mid _ _ 1 false size size cur ltac:(lia)ltac:(lia)ltac:(reflexivity))];match goal with|- context[?a<=? ?b]=>destruct(N.leb_spec a b);[lia|reflexivity]end);rewrite skip in tail end).
rewrite evaluate_eqn in tail;cbn[result_expr zero_parts Y58 guestFn_memzero body evaluate_body eval]in tail;destruct(_<=?_)in tail;[injection tail as<- <-;repeat split;assumption|discriminate].
Qed.
Lemma Y65 {F} (s z:state 64 F)size base pc ls sh value:size+32<dimword 64 ->YBP(YBP 0 size 32)size 8=size ->code s=Yi ->lookup_code(code s) (strlit "memzero") [ValWord base;ValWord(n2w size)]=Some(pc,(ls,sh)) ->aligned 3 base ->w2n base+size<=dimword 64 ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),z) ->globals z=globals s/\ forall a,Yx2 base size a ->memory z a=memory s a.
Proof.
intros Fit End C L A room E;unfold lookup_code in L;rewrite C,YYs in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate].
apply(YauU _ _ size base _)in E;[exact(proj2 E)|exact Fit|exact End| | |exact A|exact room].
all:unfold Ya;change(locals(set_locals _ _))with(FEMPTY|+ (strlit "dst",ValWord base) |+ (strlit "n",ValWord(n2w size)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QTx.
Module Qa5l.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qa12 QaM QaH QaZ QbB.
Open Scope N_scope.
Local Opaque evaluate.
Definition YauV {F} (s:state 64 F) (base:word 64)count:=forall j,j<count ->memory s(base+n2w(8*j))%w=panSem.Word(n2w 0).
Definition YauW offset:exp 64:=Op Add([Var Local(strlit "dst");Var Local(strlit "i")]++if offset=?0 then[]else[Const(n2w offset)]).
Definition YauX offset:prog 64:=Store(YauW offset)(Const(n2w 0)).
Lemma YauY {F} (s:state 64 F)base x off:Ya s(strlit "dst")base ->Ya s(strlit "i")(n2w x) ->eval s(YauW off)=Some(ValWord(base+n2w(x+off))%w).
Proof.
intros D I;unfold YauW;destruct(N.eqb_spec off 0)as[->|NZ];cbn[app eval extra.OPT_MMAP];rewrite D,I.
- rewrite N.add_0_r;change(Some(ValWord(base+(n2w x+n2w 0))%w)=Some(ValWord(base+n2w x)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
- change(Some(ValWord(base+(n2w x+(n2w off+n2w 0)))%w)=Some(ValWord(base+n2w(x+off))%w));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity.
Qed.
Lemma YauZ {F} (s t:state 64 F)base j off:Ya s(strlit "dst")base ->Ya s(strlit "i")(n2w(8*j)) ->YauV s base(j+off) ->evaluate(YauX(8*off),s)=(None,t) ->Ya t(strlit "dst")base/\Ya t(strlit "i")(n2w(8*j)) /\ YauV t base(j+off+1).
Proof.
intros D I Z E;pose proof(YauY s base(8*j)(8*off)D I)as Addr.
rewrite<-N.mul_add_distr_l in Addr.
destruct(YbS s t _(Const(n2w 0))_(n2w 0)Addr eq_refl E)as(_&New&Old).
pose proof(proj1(Ybl _ _ _ _ E))as L;split;[unfold Ya;rewrite L;exact D|split;[unfold Ya;rewrite L;exact I|]].
intros k K;destruct(decide((base+n2w(8*k))%w=(base+n2w(8*(j+off)))%w))as[Eq|Diff];[rewrite Eq;exact New|].
rewrite Old by exact Diff;apply Z;destruct(N.eq_dec k(j+off));[subst;contradiction|lia].
Qed.
Definition Yaua:prog 64:=Seq(YauX 0)(Seq(YauX 8)(Seq(YauX 16)(Seq(YauX 24) (Assign Local(strlit "i")(increment(strlit "i")(n2w 32)))))).
Example reflected_wide_zero:wide_block Qa12.zero_parts=Yaua.
Proof. reflexivity. Qed.
Lemma Yaub {F} (s t:state 64 F)base j:Ya s(strlit "dst")base ->Ya s(strlit "i")(n2w(8*j)) ->YauV s base j ->evaluate(Yaua,s)=(None,t) ->YauV t base(j+4).
Proof.
intros D I Z E;unfold Yaua in E.
replace j with(j+0)in Z at 1 by lia.
let rec stores n:=lazymatch type of E with evaluate(Seq(YauX ?offset)_,?st)=(None,t)=>let mid:=fresh "mid" in let Step:=fresh "Step" in let More:=fresh "More" in destruct(Ya1 _ _ _ _ E)as(mid&Step&More);clear E;rename More into E;let Next:=fresh "Next" in assert(Next:YauV st base(j+n))by(replace(j+n)with ltac:(lazymatch type of Z with YauV _ _ ?k=>exact k end)by lia;exact Z);pose proof(YauZ st mid base j n D I Next Step)as[D' [I' Z']];clear D I Z Next Step;rename D' into D,I' into I,Z' into Z;let m:=eval vm_compute in(n+1)in stores m|_=>idtac end in stores 0.
destruct(YcZ _ _ _ _ E)as(v&_& ->);replace(j+4)with(j+3+1)by lia;exact Z.
Qed.
End Qa5l.
Module Qa5m.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qa12 QaZ QbB.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa5l Qa1 QdA Qgn.
Definition Yauc {F} origin base size(s:state 64 F):=YaGX origin base size s/\ exists j,8*j<=size/\Ya s(strlit "i")(n2w(8*j)) /\YauV s base j.
Lemma Yaud {F} origin base size x width(s:state 64 F)body:0<width ->size+32<dimword 64 ->x+8*width<=size ->cursor s(strlit "i")(strlit "n")x size ->Yauc origin base size s ->YIi body s(fun u=>cursor u(strlit "i")(strlit "n")(x+8*width)size/\YaGX origin base size u) -> (forall j u,Ya s(strlit "dst")base ->Ya s(strlit "i")(n2w(8*j)) ->YauV s base j ->evaluate(body,s)=(None,u) ->YauV u base(j+width)) ->YIi body s(fun u=>cursor u(strlit "i")(strlit "n")(x+8*width)size/\Yauc origin base size u).
Proof.
intros Width Fits More Cur(Region&j&Small&Index&Z)Step Values.
assert(Eq:x=8*j).
{ pose proof(proj1 Cur)as I;unfold Ya in Index,I;rewrite Index in I;injection I as G.
change((8*j)mod dimword 64=x mod dimword 64)in G;rewrite !N.mod_small in G by lia;lia. }
unfold YIi in*;destruct(evaluate(body,s))as[[res|]u]eqn:E;[destruct res;exact Step|].
destruct Step as(C&R);split;[exact C|split;[exact R|exists(j+width);split;[lia|split]]].
- replace(8*(j+width))with(x+8*width)by lia;exact(proj1 C).
- exact(Values j u(proj1 Region)Index Z eq_refl).
Qed.
Lemma Yaue {F} (s t:state 64 F)base j:Ya s(strlit "dst")base ->Ya s(strlit "i")(n2w(8*j)) ->YauV s base j ->evaluate(word_block zero_parts,s)=(None,t) ->YauV t base(j+1).
Proof.
intros D I Z E;change(evaluate(Seq(YauX 0)(Assign Local(strlit "i") (increment(strlit "i")(n2w 8))),s)=(None,t))in E.
destruct(Ya1 _ _ _ _ E)as(u&Store&Assign).
replace j with(j+0)in Z at 1 by lia.
destruct(YauZ s u base j 0 D I Z Store)as(_&_&More).
destruct(YcZ _ _ _ _ Assign)as(v&_& ->);rewrite N.add_0_r in More;exact More.
Qed.
Lemma Yauf {F} origin base size(s:state 64 F):size+32<dimword 64 ->YBP(YBP 0 size 32)size 8=size ->cursor s(strlit "i")(strlit "n")0 size ->Yauc origin base size s ->w2n base+size<=dimword 64 ->YIi(Seq(chunk(strlit "i")(strlit "n")32(wide_block zero_parts))(chunk(strlit "i")(strlit "n")8(word_block zero_parts)))s(fun u=>cursor u(strlit "i")(strlit "n")size size/\Yauc origin base size u).
Proof.
intros Fit End C Before Room;apply YaGV;eapply YaGc.
- refine(YaGW _ _ 32 _ size(Yauc origin base size) (fun st H=>H)ltac:(lia)Fit _ 0 s ltac:(lia)C Before).
intros x st Cap Cur Z;eapply(Yaud _ _ _ _ 4);[lia|exact Fit|exact Cap|exact Cur|exact Z| |].
+exact(YaGf origin base size st x Cur(proj1 Z)Cap Room).
+intros;rewrite reflected_wide_zero in*;eapply Yaub;eassumption.
- intros u[Cur Z];pose proof(YaGW _ _ 8(word_block zero_parts)size(Yauc origin base size) (fun st H=>H)ltac:(lia)ltac:(lia)ltac:(intros x st Cap Cx Out;eapply(Yaud _ _ _ _ 1); [lia|exact Fit|exact Cap|exact Cx|exact Out|exact(YaGg origin base size st x Cx(proj1 Out)Cap Room)|exact(fun j u=>Yaue st u base j)]) (YBP 0 size 32)u ltac:(apply Ya0X;lia)Cur Z)as Done;rewrite End in Done;exact Done.
Qed.
Theorem Yaug {F} size(s t:state 64 F)base v:size+32<dimword 64 ->YBP(YBP 0 size 32)size 8=size ->Ya s(strlit "dst")base ->Ya s(strlit "n")(n2w size) ->aligned 3 base ->w2n base+size<=dimword 64 ->evaluate(Yh guestFn_memzero,s)=(Some(panSem.Return v),t) ->YauV t base(size/8).
Proof.
intros Fit End D N A Room E;change(Yh guestFn_memzero)with(Y6l(strlit "i")(strlit "n")Qa12.zero_parts)in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v0&u& [= <-] &Body& ->).
set(entry:=set_var(strlit "i")(ValWord(n2w 0))s)in Body.
assert(C:cursor entry(strlit "i")(strlit "n")0 size)by(unfold cursor,entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Dst:Ya entry(strlit "dst")base)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Zero:Yauc s base size entry).
{ split;[split;[exact Dst|split;reflexivity]|exists 0;split;[lia|split;[exact(proj1 C)|intros j J;lia]]]. }
pose proof(Yauf s base size entry Fit End C Zero Room)as Pass.
destruct(YaGh(If(alignment_test Qa12.zero_parts)(Seq(chunk(strlit "i")(strlit "n")32(wide_block Qa12.zero_parts))(chunk(strlit "i")(strlit "n")8(word_block Qa12.zero_parts)))panLang.Skip)_ entry _ _(fun u=>cursor u(strlit "i")(strlit "n")size size/\Yauc s base size u)ltac:(unfold YIi;rewrite Yrb;[exact Pass|apply YaGl with(base:=base);assumption])Body)as(mid& [Cur Data] &Tail).
unfold scan_suffix in Tail;do 2(rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail;match type of Tail with context[evaluate(?lp,mid)]=>let Sk:=fresh in assert(Sk:evaluate(lp,mid)=(None,mid))by(apply YaGi;first[rewrite(Y0R mid _ _ 8 true size size Cur ltac:(lia)ltac:(lia)ltac:(discriminate))|rewrite(Y0R mid _ _ 1 false size size Cur ltac:(lia)ltac:(lia)ltac:(reflexivity))];match goal with|-context[?a<=? ?b]=>destruct(N.leb_spec a b);[lia|reflexivity]end);rewrite Sk in Tail end).
rewrite evaluate_eqn in Tail;cbn[result_expr Qa12.zero_parts Y58 guestFn_memzero body evaluate_body eval]in Tail.
destruct(_<=?_)in Tail;[injection Tail as<- <-|discriminate Tail].
destruct Data as(_&j&Small&Index&Z);pose proof(proj1 Cur)as I.
unfold Ya in I;rewrite Index in I;injection I as Eq;change((8*j)mod dimword 64=size mod dimword 64)in Eq.
rewrite !N.mod_small in Eq by lia;replace(size/8)with j by lia;exact Z.
Qed.
End Qa5m.
Module Qb7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import option.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QJ QaN QbX.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition YtA:prog 64:=Call(Some(Some(Global,strlit "bo"),None))(strlit "alloc")[Const(n2w 88)].
Definition Yqt:prog 64:=Call(Some(None,None))(strlit "memzero")[Var Global(strlit "bo");Const(n2w 88)].
Definition YsF:=match Yi5 with Dec _ _ _(Dec _ _ _(Seq _(Seq _ q)))=>q|_=>Skip end.
Definition Yas:=Seq YtA(Seq Yqt YsF).
Definition Yig(p:prog 64):=match p with Seq(Call(Some(Some(Global,k),None))f _)_=>bool_decide(k=strlit "bo" /\ f=strlit "alloc")|_=>false end.
End Qb7.
Module QUo.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast GasLimit.
Import QU Qa3D QrT QT Qa3E.
Open Scope N_scope.
Definition Ykf key off:exp 64:=panLang.Load One(increment key(n2w off)).
Lemma Yauh {F} (s:state 64 F)a b left:eval s a=Some(ValWord left) ->eval s(Cmp NotEqual a b)=Some(ValWord(n2w 0)) ->eval s b=Some(ValWord left).
Proof.
intros A;cbn[eval];rewrite A;destruct(eval s b)as[[[right]| | ]|];try discriminate.
cbn[word_cmp];destruct(decide(left=right))as[->|D];[reflexivity|].
cbn[ValWord];destruct(bool_decide(left=right))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|discriminate].
Qed.
  End QUo.
