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
Module QjK.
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
Import QT Qbf QQ QN QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import Qmf QJ.
Import ffi.
Import GasLimit HostMemory.
Import Challenge NatE SubmissionModel Observations.
Import Submission.
Import targetSem.
Import Qdd Qa3f QmJ Qa50 Qar Qa4z QAX.
Import list.
Import QuK Qe4.
Lemma Yasl {F} root(start:state 64 F)name args body sh ticks:FLOOKUP Yi name=Some(args,(body,sh)) ->ALL_DISTINCT(List.map fst args)=true -> @Yan4 F name ticks -> (forall s,reached root start body s ->mapped s ->YZ s) ->YbY root start body(Yne body ticks).
Proof.
intros D Dist Paid Layout s r t k Site M E Nt W.
set(vs:=List.map(fun arg:mlstring*shape=>shape_argument(snd arg))args).
assert(L:lookup_code Yi name vs=Some(body,(FEMPTY|++ZIP(List.map fst args,vs),sh))).
{ unfold lookup_code;rewrite D,Dist.
match goal with|-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;unfold vs;clear;induction args;constructor;auto;symmetry;apply YaKC);rewrite B end;reflexivity. }
pose proof(Paid vs _ _ sh L s r t M(fun _=>Layout s Site M)E Nt)as T.
pose proof(Yaja body s k(proj1(YajW _ _ _ _ D)) (proj1 M)W)as B.
rewrite E in B;cbn[snd]in B;unfold Yne;lia.
Qed.
Definition Yasm:=Yne(Yh guestFn_decode_witness_to_mpt) (YanB(strlit "decode_witness_to_mpt")).
Definition Yasn f:=if bool_decide(f=strlit "decode_witness_to_mpt")then Some Yasm else YanU f.
Definition Yaso:=Ydp Yasn(Yh guestFn_mpt_from_witness).
Definition Yasp:=29856989740528143166085383970818076481050440906619598180584523609119833.
Example from_witness_checked:Yaso=Some Yasp.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YanU.
Theorem Yasq {F} root(start:state 64 F): (forall s,reached root start(Yh guestFn_decode_witness_to_mpt)s ->mapped s ->YZ s) ->YbY root start(Yh guestFn_mpt_from_witness)Yasp.
Proof.
intro Layout;refine(YMW root start _ Yasn _ _ _(YSz _)from_witness_checked).
intros f ps p sh n D;unfold Yasn;destruct(bool_decide _)eqn:E.
- apply bool_decide_spec in E;subst f. intro P;apply(f_equal(fun x:option N=>match x with Some v=>v|None=>0 end))in P;cbn beta iota in P;subst n.
assert(Decl:FLOOKUP Yi(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(Yh guestFn_decode_witness_to_mpt,One)))by(vm_compute;reflexivity).
rewrite Decl in D;injection D as _<- _.
exact(Yasl root start(strlit "decode_witness_to_mpt") [(strlit "db",One);(strlit "root_hash",One)] (Yh guestFn_decode_witness_to_mpt)One(YanB(strlit "decode_witness_to_mpt"))Decl eq_refl(@YanK F)Layout).
- intros V;apply Ydz;exact(@YanY F f ps p sh n D V).
Qed.
Definition Yasr:=128277744259533510708656699793290913515729684217665829217322936570491410600141210.
End QjK.
Module Qa5W.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qar QtJ Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q9h.
Import Ast.
Import Parameters.
Import QgE Qa0X Qa0Y QfR Qa1J Qbt Qap Qaz.
Section RowPrice.
Context {F:Type}.
Variable price:N.
Hypothesis Paid:@Yb9 F YE(snd Yiy)price.
Definition scan_cost_from_row n:=YE witness_scan+ (YE witness_scan+price)*n.
Theorem ranked_scan_from_row(s:state 64 F)rank:Y24 s rank ->forall r t k,evaluate(witness_scan,s)=(r,t) ->r<>Some TimeOut ->source_work YE witness_scan s=Some k ->k<=scan_cost_from_row rank.
Proof.
intros Start r t k E Nt W. refine(Yn7 YE _ _ Y24 price _ rank s r t Start E Nt k W).
intros z n v res u I Guard NZ Clock Body Good.
destruct I as[(-> &Stopped)|(hp&fp&sp&root&frames&mode&Config& ->)].
- change(eval z(Cmp NotEqual(Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v))in Guard.
cbn[eval]in Guard;rewrite Stopped in Guard;injection Guard as<-;contradiction.
- split.
+intros j J. exact(Paid(dec_clock z)res u j(proj1 Config)Body Good J).
+destruct res as[exit|].
*destruct exit;try(unfold YoQ;lia);exfalso;exact(YaHv _ _ Body).
*exact(YaHy(dec_clock z)u hp fp sp root frames mode Config Body).
Qed.
Theorem ordered_scan_from_row(s:state 64 F)hp fp sp:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->after_declarations s(Yh guestFn__decode_witness_node_body) (fun u=>forall r t k,evaluate(witness_scan,u)=(r,t) ->r<>Some TimeOut ->source_work YE witness_scan u=Some k ->k<=scan_cost_from_row(scratchEnd-scratchStart+2)).
Proof.
intros M P O;cbn[Yh guestFn__decode_witness_node_body body after_declarations].
intros top[= <-]result[= <-]curp Pval curn Nval mode[= <-]slot[= <-]go[= <-].
match goal with|- forall _ _ _,evaluate(_,?st)=_ ->_=>set(entry:=st)end.
assert(Rank:Y24 entry(YoQ(w2n sp-w2n fp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold Ysi;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry Ybw(n2w 0) /\ Ya entry YeS(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }
intros r t k E Nt W;pose proof(ranked_scan_from_row entry _ Rank r t k E Nt W)as Price.
assert(Bound:YoQ(w2n sp-w2n fp) []1<=scratchEnd-scratchStart+2).
{ unfold YoQ;cbn[chain_work];destruct O as(_&_&Low&Ord&High&_);lia. }
eapply N.le_trans;[exact Price|];unfold scan_cost_from_row;apply N.add_le_mono_l,N.mul_le_mono_l,Bound.
Qed.
End RowPrice.
End Qa5W.
Module Qa5X.
Import Base.
Import string.
Import mlstring.
Import Q4p Qmf QbQ QAH Qa0X Qbf Qbt Qap.
Open Scope N_scope.
Definition Yass:=YamR++map strlit["_decode_step";"_resolve_step"].
Definition Yast:=fold_left YamP Yass(YamN(affine_prices 2)).
Lemma Yasu {F}:@Yds F(YaN Yast).
Proof.
apply(YaiR YamP(fun m=>@Yds F(YaN m))Yass); [intros;apply YamQ;assumption|intros;assumption|apply YamO,YWz].
Qed.
Definition Yasv:=Ydp(YaN Yast) (snd Yiy).
Definition Yasw:=5334572230366779640103550790730713866209484616862376.
Example checked_byte_witness:Yasv=Some Yasw.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yast YaN Ydp Yasw.
Lemma Yasx {F}:@Yb9 F YE(snd Yiy)Yasw.
Proof. exact(@Yeg F(YaN Yast) (@Yasu F) (snd Yiy)Yasw checked_byte_witness). Qed.
Import words.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qa5W Qb4 QT Qar Qa0Y QQ Qaz QO8.
Definition decoder_from_row price:=declaration_work(Yh guestFn__decode_witness_node_body) (1+scan_cost_from_row price(scratchEnd-scratchStart+2)+(1+operand_steps(Var Local(strlit "result")))).
Lemma decoder_from_row_sound {F} price(s:state 64 F)hp fp sp: @Yb9 F YE(snd Yiy)price ->mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Qb4.Ybr s(Yh guestFn__decode_witness_node_body) (decoder_from_row price).
Proof.
intros Paid M P O;apply YTY.
eapply Ya9t;[|exact(ordered_scan_from_row price Paid s hp fp sp M P O)].
intros u bound r t k;exact(YaIW witness_scan(Var Local(strlit "result"))u t r k _ bound).
Qed.
Definition Yasy:=66731156260092894739068376101697575665193558036470247822701.
Example checked_witness_body:decoder_from_row Yasw=Yasy.
Proof. vm_compute;reflexivity. Qed.
Theorem Yasz {F} (s:state 64 F)hp fp sp:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Qb4.Ybr s(Yh guestFn__decode_witness_node_body)Yasy.
Proof. rewrite<-checked_witness_body;apply decoder_from_row_sound,Yasx. Qed.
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
Import Qaz QbZ QT QN QQ.
Open Scope N_scope.
Import Qar Qb4 Qbf QsI.
Import Ast.
Import QqJ QbQ Qmv QO8.
Section Decoder.
Context {F:Type} (body_price:N).
Hypothesis Decoder:forall(s:state 64 F)hp fp sp,mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ybr s(Yh guestFn__decode_witness_node_body)body_price.
Definition Yat0:=2+(2+(1+(4+(body_price+YaKl))+2)).
Lemma Yat1(s:state 64 F)hp fp sp:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ybr s(Yh guestFn__decode_witness_node_mpt)Yat0.
Proof.
intros M P O r t k E ok W;unfold Yat0.
refine(Yps _ _ _ _ _ _ _ _ _ _ E ok W);intros e V u o h U G H.
refine(Yps _ _ _ _ _ _ _ _ _ _ U G H);intros nd V' z res j Z G' J.
refine(YaIW _ _ _ _ _ _ _ _ Z G' J).
intros res' z' j';apply YaKi.
- exact M.
- intros ps p sh ls L.
assert(D:FLOOKUP Yi(strlit "_decode_witness_node_body")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_witness_node_body,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _<- _. match goal with|- Ybr ?entry _ _=>exact(Decoder entry hp fp sp M P O)end.
- exact(Yeg(YaN Y8O)YaKk(YaKj(strlit "MptErr"))YaKl YaKm).
Qed.
Definition Y2k:=1+(2+(2+(2+(1+((5+(Yat0+10))+10))))).
Lemma Yat2(s:state 64 F) :mapped s ->YZ s ->Ybr s(Yh guestFn__decode_witness_node)Y2k.
Proof.
intros M A. unfold Y2k.
cbn[Yh guestFn__decode_witness_node body].
match goal with|- Ybr _(DecCall ?key ?sh ?f ?args ?q)_=>refine(YaKp key sh f args q 2(2+(2+(1+((5+(Yat0+10))+10))))s(@YZ F)_ _ _)end;[exact M| |].
- intros ps p ret ls L.
assert(D:FLOOKUP Yi(strlit "scratch_mark")=Some([], (Yh guestFn_scratch_mark,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _<- _;cbn zeta;split.
+intros r t k;exact(Yeg(YaN Y8O)YaKk(Yh guestFn_scratch_mark)2 eq_refl(set_locals ls(dec_clock s))r t k M).
+intros v u E;rewrite evaluate_eqn in E;cbn[Yh guestFn_scratch_mark body evaluate_body]in E.
destruct(eval _ _);[destruct(_<=?_)|];injection E as _<-;exact A.
- intros u ls Mu(hp&fp&sp&P&O)r t k E ok W.
refine(Yps _ _ _ _ _ _ _ _ _ _ E ok W);intros e V z o h U G H.
refine(Yps _ _ _ _ _ _ _ _ _ _ U G H);intros nd V' z' o' j Z G' J.
lazymatch type of Z with evaluate(Seq ?p ?q,?entry)=_=>eapply(YGq p q(5+(Yat0+10))10 entry)end;[exact Mu| | |exact Z|exact G'|exact J].
+apply YaKi;[exact Mu| |].
*intros ps p sh ls' L.
assert(D:FLOOKUP Yi(strlit "_decode_witness_node_mpt")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],(Yh guestFn__decode_witness_node_mpt,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _<- _. match goal with|- Ybr ?entry _ _=>exact(Yat1 entry hp fp sp Mu P O)end.
*apply(Yeg(YaN Y8O)YaKk(YaKj(strlit "RlpErr"))10);vm_compute;reflexivity.
+apply(Yeg(YaN Y8O)YaKk release_return 10);vm_compute;reflexivity.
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
Import Qa5X Qa5Y Qva Qa3J QBr QbQ Qbf Qa0Y Qb4 QT QN.
Open Scope N_scope.
Local Opaque Yi.
Definition Yat3(f:mlstring):=match FLOOKUP Yi f with Some(_,(p,_))=>Some p|None=>None end.
Lemma Yat4 {F} f p n:Yat3 f=Some p ->@Y17 F p n ->@Y8x F f n.
Proof. intros Fn Price ps body sh D;unfold Yat3 in Fn;rewrite D in Fn;injection Fn as ->;exact Price. Qed.
Definition Yat5 ordinary price:=ordered_quote ordinary(Yafq ordinary(strlit "_decode_witness_node")price)lookup_effects(Bind(Sequence Plain(Bind(Sequence Plain LastBind)))) (Yh guestFn_decode_witness_to_mpt).
Definition Yat6 ordinary price:=ordered_quote ordinary(Yafq ordinary(strlit "decode_witness_to_mpt")price)lookup_effects(Bind(Sequence Plain LastBind)) (drop_declarations storage_body).
Definition Yat7 ordinary price:=ordered_quote ordinary(Yafq ordinary(strlit "ws_storage_trie")price)YagT(Bind(Bind(Sequence Plain LastBind))) (Yh guestFn_ws_get_storage).
Import Q4p QAH.
Definition Yat8:=map strlit["decode_account_from_leaf";"ws_get_account_optional";"ws_storage_root_of";
"get_pre_state_account_optional";"get_pre_tx_account";"idx_start_account"].
Definition Yat9:=fold_left YamP Yat8 Yast.
Lemma YatA {F}:@Yds F(YaN Yat9).
Proof.
apply(YaiR YamP(fun m=>@Yds F(YaN m))Yat8); [intros;apply YamQ;assumption|intros;assumption|apply Yasu].
Qed.
Definition YatB:=let ordinary:=YaN Yat9 in match Yat5 ordinary(Y2k Yasy)with|Some public=>match Yat6 ordinary public with|Some inner=>match Yat7 ordinary(declaration_work storage_body inner)with|Some rd=>Some(public,inner,rd)|None=>None end|None=>None end|None=>None end.
Local Opaque Yat9 Yast YaN declaration_work Y2k Yasy.
Theorem YatC {F} pub inner rd:YatB=Some(pub,inner,rd) -> @Y17 F(Yh guestFn_ws_get_storage)rd.
Proof.
unfold YatB.
destruct(Yat5 _ _)as[a|]eqn:Pub;[|discriminate].
destruct(Yat6 _ _)as[b|]eqn:Storage;[|discriminate].
destruct(Yat7 _ _)as[c|]eqn:Read;[|discriminate];intros[= <- <- <-].
assert(Node:@Y8x F(strlit "_decode_witness_node") (Y2k Yasy)).
{ apply(Yat4 _(Yh guestFn__decode_witness_node));[vm_compute;reflexivity|].
exact(@Yat2 F Yasy(@Yasz F)). }
assert(Public:@Y8x F(strlit "decode_witness_to_mpt")a).
{ apply(Yat4 _(Yh guestFn_decode_witness_to_mpt));[vm_compute;reflexivity|].
exact(Yafj _ _ _(@YatA F) (Yafr _ _ _(@YatA F)Node)Yafb _ _ _ Pub). }
assert(Trie:@Y8x F(strlit "ws_storage_trie") (declaration_work storage_body b)).
{ apply(Yat4 _ storage_body);[vm_compute;reflexivity|];apply Yafp.
exact(Yafj _ _ _(@YatA F) (Yafr _ _ _(@YatA F)Public)Yafb _ _ _ Storage). }
exact(Yafj _ _ _(@YatA F) (Yafr _ _ _(@YatA F)Trie)YagU _ _ _ Read).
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
Import QbZ QT QN.
Open Scope N_scope.
Import Ast.
Import Qva.
Local Opaque Yi.
Import Qa3L QCH.
Definition YatD:=19906518464874900118980764669613737840758.
Lemma YatE:Yagd "ws_get_storage" 0 guestFn_get_pre_tx_storage=Some YatD.
Proof. vm_compute;reflexivity. Qed.
Definition YatF:=YatD+YagW.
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
Import QbZ QT QN.
Open Scope N_scope.
Import Ast.
Import Qbr Qmf QbQ Qva.
Local Opaque Yi.
Import QCH Qa5a.
Definition YatG:=YqW(YqW Yagb(strlit "st_le32")) (strlit "st_le64").
Definition YatH:=YagZ(YaN(affine_prices 2))YatG(strlit "get_pre_tx_storage")0(Yh guestFn_idx_start_storage).
Definition YatI:=19906518464874900118187554684646653322836.
Example checked_index_quote:YatH=Some YatI.
Proof. vm_compute;reflexivity. Qed.
Lemma YatJ {F} : @YQh F YatG.
Proof. apply YaD8,YaD8,Yagc. Qed.
Definition YatK:=YatI+YatF.
End Qa5b.
Module Qa5c.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import Ast.
Import Qa5Z Qa5b Qa5a QCH Qva Qmf QbQ QT QN.
Open Scope N_scope.
Definition YatL:=66731173110567081228068151496003115873348566579585942645787.
Example checked_storage_path:YatB=Some(66731156260092894739068376101697575665986768045668094570380,66731156260092894758974894566572475784174322715011108590394,YatL).
Proof. vm_compute;reflexivity. Qed.
Local Opaque YatL Yi affine_prices YagZ YaN.
Lemma YatM {F}:@Y8x F(strlit "ws_get_storage")YatL.
Proof.
apply(Yat4 _(Yh guestFn_ws_get_storage));[vm_compute;reflexivity|].
exact(@YatC F _ _ _ checked_storage_path).
Qed.
Definition YatN:=YatI+(YatD+YatL).
Lemma YatO {F}:@Y8x F(strlit "idx_start_storage")YatN.
Proof.
assert(Pre:@Y8x F(strlit "get_pre_tx_storage") (YatD+YatL)).
{ apply(Yat4 _(Yh guestFn_get_pre_tx_storage));[vm_compute;reflexivity|].
exact(Yagj _ _ _ _(@YatM F)YatE). }
apply(Yat4 _(Yh guestFn_idx_start_storage));[vm_compute;reflexivity|].
apply(Yaga _ _ _ _(YWz 2)YatJ Pre).
exact(Yagf _ _ _ _ _ checked_index_quote _).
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
Import Qa2l Q7n QU QhE QOd QaO Qbt QQ QT QcW QfC QaB QfP Qbf Qap.
Open Scope N_scope.
Definition YatP {F} base key scale off b:=forall(s u:state 64 F),mapped s ->evaluate(b,s)=(None,u) ->exists p i,Ya s base p/\ Ya s key i/\ sourceBase<=w2n(YgU p i scale+n2w off)%w<heapEnd.
Lemma YatQ {F} base key scale off g b price:0<scale<=32 -> (forall(s:state 64 F)v,eval s g=Some(ValWord v) ->v<>n2w 0 ->exists i,Ya s key i) ->framed base b=true -> @acts F key b(fun w=>(w+n2w 1)%w) -> @YatP F base key scale off b -> @Yb9 F YE b price ->let loop:=While g b in @Yb9 F YE loop(YE loop+(YE loop+price)*Yj3 scale).
Proof.
intros Range Guard Frame Step Probe Price loop s r t k M E Good W.
set(rank:=fun st:state 64 F=>1+match eval st(indexed_address base key scale)with|Some(Val(Word w))=>Yxq(w+n2w off)%w scale|_=>0 end).
assert(K:k<=YE loop+(YE loop+price)*rank s).
{ eapply(Yn7 YE g b(fun st n=>mapped st/\ n=rank st)price); [|split;[exact M|reflexivity]|exact E|exact Good|exact W].
intros st j v res u[Map ->]G nz fuel Run Ok;split;[intros h H;exact(Price(dec_clock st)res u h Map Run Ok H)|].
destruct res as[res|];[destruct res|];try solve[unfold rank;lia].
- exfalso;destruct(Guard st v G nz)as(i&I);pose proof(Step(dec_clock st)i I)as No;rewrite Run in No;exact No.
- destruct(Probe(dec_clock st)u Map Run)as(p&i&P&I&Bounds).
pose proof(Step(dec_clock st)i I)as Inc;rewrite Run in Inc.
assert(Pu:Ya u base p)by(unfold Ya;rewrite(Ybf _ _ Frame _ _ _ Run Logic.I);exact P).
exists(rank u);split;[|split;[exact(YI _ _ _ _ Run Map)|reflexivity]].
unfold rank;rewrite(YuY u _ _ _ _ scale Pu Inc),(YuY st _ _ _ _ scale P I),Ya9h.
change(1+Yxq((YgU p i scale+n2w(1*scale))+n2w off)%w scale<1+Yxq(YgU p i scale+n2w off)%w scale).
rewrite N.mul_1_l,<-WORD_ADD_ASSOC,(WORD_ADD_COMM(n2w scale)),WORD_ADD_ASSOC.
apply N.add_lt_mono_l,Ya25;assumption. }
eapply N.le_trans;[exact K|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold rank,Yj3;destruct(eval s _)as[[[w]| | ]|];try lia;unfold Yxq.
apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.
Import QfR Qa4 FrameIterationWork QdL.
Definition YatR:=snd(YaVm guestFn_encode_logs).
Definition YatS:=snd(YaVm guestFn_tx_put_access_list).
Lemma YatT {F}:@YatP F(strlit "p") (strlit "i")8 0 YatR.
Proof.
intros s u M E;destruct(Ya9g YatR(indexed_address(strlit "p") (strlit "i")8)false _ _ _ eq_refl E(or_introl eq_refl))as(v&V).
destruct(Ya7K _ _ s _(proj2 M)V)as(w&A&B).
destruct(Ya7I _ _ _ _ _ A)as(p&i&P&I&Eq);injection Eq as ->.
exists p,i;rewrite(proj1 WORD_ADD_0);auto.
Qed.
Lemma YatU {F}:@YatP F(strlit "recs") (strlit "i")24 16 YatS.
Proof.
intros s u M E;destruct(YdW _ _ _ _ _ _ E)as(rec&t&A&Tail&_).
destruct(Ya7I s(strlit "recs") (strlit "i")24 _ A)as(p&i&P&I& ->).
destruct(YdW _ _ _ _ _ _ Tail)as(v&z&V&_).
set(entry:=set_var(strlit "rec")(ValWord(YgU p i 24))s)in*.
assert(Rec:Ya entry(strlit "rec") (YgU p i 24))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ya7K false(increment(strlit "rec")(n2w 16))entry v(proj2 M)V)as(w&Addr&Bounds).
rewrite(Ybg entry _ _(n2w 16)Rec)in Addr;injection Addr as<-;exists p,i;auto.
Qed.
Lemma YatV {F}:@acts F(strlit "i")YatR(fun w=>(w+n2w 1)%w).
Proof. unfold YatR;cbn[YaVm first_loop Yh guestFn_encode_logs body snd];counter_tail. Qed.
Lemma YatW {F}:@acts F(strlit "i")YatS(fun w=>(w+n2w 1)%w).
Proof. unfold YatS;cbn[YaVm first_loop Yh guestFn_tx_put_access_list body snd];counter_tail. Qed.
Definition YatX scale c(g:exp 64)b:=option_map(fun n=>(YE(While g b)+n)*Yj3 scale) (YmK c 1 b).
Definition YatY scale c:=normal_quote_using(YatX scale c)c.
Lemma YatZ {F} name key scale off g b c: @Yds F c ->0<scale<=32 -> (forall(s:state 64 F)v,eval s g=Some(ValWord v) ->v<>n2w 0 ->exists i,Ya s key i) ->framed name b=true -> @acts F key b(fun w=>(w+n2w 1)%w) -> @YatP F name key scale off b -> @loop_obligations(YatX scale c)F(While g b).
Proof.
intros Env R G Fr Step Probe extra Q;unfold YatX in Q.
destruct(YmK c 1 b)as[n|]eqn:L;[|discriminate Q].
injection Q as<-;exact(YatQ _ _ _ _ _ _ _ R G Fr Step Probe(Y9J _ 1 Env _ _ L)).
Qed.
Lemma Yata {F} c n: @Yds F c ->YatY 24 c(Yh guestFn_tx_put_access_list)=Some n -> @Yb9 F YE(Yh guestFn_tx_put_access_list)n.
Proof.
intros Env Q;refine(YBK _ _ Env _ _ _ Q).
unfold Yh;cbn[guestFn_tx_put_access_list body loop_obligations];repeat split.
apply(YatZ(strlit "recs") (strlit "i")24 16 _ YatS c Env); [split;reflexivity||discriminate| |reflexivity|apply YatW|apply YatU].
intros s v G NZ;destruct(lower_true _ _ _ _ G NZ)as(i&limit&I&_);exists i;exact I.
Qed.
Lemma Yatb {F} c n: @Yds F c ->YatY 8 c(Yh guestFn_encode_logs)=Some n -> @Yb9 F YE(Yh guestFn_encode_logs)n.
Proof.
intros Env Q;refine(YBK _ _ Env _ _ _ Q).
unfold Yh;cbn[guestFn_encode_logs body loop_obligations];repeat split.
apply(YatZ(strlit "p") (strlit "i")8 0 _ YatR c Env); [split;reflexivity||discriminate| |reflexivity|apply YatV|apply YatT].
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
Import Qa5d Qmf QbQ QbR Qbf Qpn Qbr QN QT Qap Qbt.
Open Scope N_scope.
Definition Yatc:=map strlit[
"logs_encoded_bound";"trap_with";"alloc";"rlp_be_len";"rlp_put_be";
"rlp_encode_word";"memzero";"heap_mark";"keccak_f1600";"keccak_absorb_block";
"memcpy";"keccak256";"heap_release";"add_to_bloom";"logs_bloom";
"rlp_write_header";"rlp_encode_bytes";"rlp_header_len";"rlp_list_header_len";"rlp_encode_list_header";
"rlp_finish_list";"access_list_payload_len";"bit_length64";"u256_bit_length";"u256_byte_length";
"tx_u256_encoded_len";"rlp_word_encoded_len";"auth_payload_len";"auth_list_payload_len";"tx_encode_bound";
"u256_limb";"u256_to_be_min";"tx_put_u256";"tx_put_to";"tx_put_blob_hashes";
"tx_put_authorizations"].
Definition Yatd:=fold_left Yu5 Yatc(affine_prices 1).
Definition Yate(table:YoJ)f d width:=match YatY width(YaN table) (Yh d)with|Some n=>table|+ (strlit f,n)|None=>table end.
Definition log_table:=Yate Yatd "encode_logs" guestFn_encode_logs 8.
Definition Yatf:=Yate log_table
"tx_put_access_list" guestFn_tx_put_access_list 24.
Definition Yatg:=map strlit["encode_receipt";"tx_encode_generic";"encode_transaction"].
Definition Yath:=fold_left Yu5 Yatg Yatf.
Lemma Yati {F}:@Yds F(YaN Yatd).
Proof. apply(Ypm Yu5(fun m=>@Yds F(YaN m)) (@YKD F)),YWz. Qed.
Lemma Yatj {F} table f d width ps sh: @Yds F(YaN table) ->FLOOKUP Yi(strlit f)=Some(ps,(Yh d,sh)) -> (forall n,YatY width(YaN table) (Yh d)=Some n -> @Yb9 F YE(Yh d)n) -> @Yds F(YaN(Yate table f d width)).
Proof.
intros Env Decl Bound;unfold Yate;destruct(YatY _ _ _)as[n|]eqn:Price;[|exact Env].
exact(YlM _ _ _ _ _ _ Env Decl(Bound n eq_refl)).
Qed.
Definition log_decl:FLOOKUP Yi(strlit "encode_logs")=Some([(strlit "dst",One);(strlit "logs",One)],(Yh guestFn_encode_logs,One)).
Proof. vm_compute;reflexivity. Qed.
Definition access_decl:FLOOKUP Yi(strlit "tx_put_access_list")=Some([(strlit "dst",One);(strlit "recs",One);(strlit "n",One)],(Yh guestFn_tx_put_access_list,One)).
Proof. vm_compute;reflexivity. Qed.
Definition Yatk {F}:@Yds F(YaN log_table):= @Yatj F Yatd "encode_logs" guestFn_encode_logs 8 _ _(@Yati F)log_decl(fun n=>Yatb _ n(@Yati F)).
Definition Yatl {F}:@Yds F(YaN Yatf):= @Yatj F log_table "tx_put_access_list" guestFn_tx_put_access_list 24 _ _(@Yatk F)access_decl(fun n=>Yata _ n(@Yatk F)).
Definition Yatm {F}:@Yds F(YaN Yath):=Ypm Yu5(fun m=>@Yds F(YaN m)) (@YKD F)Yatg Yatf(@Yatl F).
Definition receipt_price:=370039900350725829074299542736655584117228283399293201755731620083791.
Definition Yatn:=8379371279692469871749504969089240480138718271064.
Example reflected_encoding_prices:(let m:=Yath in map(YaN m) (map strlit["encode_receipt";"encode_transaction"]))=[Some receipt_price;Some Yatn].
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yath YaN.
Lemma receipt_budget {F}:@Yb9 F YE(Yh guestFn_encode_receipt)receipt_price.
Proof.
eapply(@Yatm F(strlit "encode_receipt") [(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)]_(Comb[One;One])receipt_price);[vm_compute;reflexivity|].
exact(f_equal(fun xs=>List.hd None xs)reflected_encoding_prices).
Qed.
End Qa5e.
Module Q50.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qmf QbQ Qbf Qbr QT QN.
Open Scope N_scope.
Import QfP Qa5b QJ.
Definition Yato:=map strlit["htab_item";"st_le32";"st_le64";"memcpy";"htab_find_leaf";"memeq";
"htab_get";"trap_with";"alloc";"htab_grow";"htab_new_node";"htab_new_leaf";
"htab_first_diff";"htab_new_internal";"htab_set";"record_pre_state_read";"heap_mark";"memzero";
"keccak_f1600";"keccak_absorb_block";"keccak256";"key_to_nibbles";"mpt_fail";"trie_walk";
"trie_lookup";"heap_release";"ws_account_leaf";"rlp_fail";"rlp_read_length";"rlp_item_header";
"scratch_mark";"scratch_release";"rlp_validate_items";"rlp_item_total";"rlp_list_count";"rlp_item_total_unchecked";
"rlp_list_to_slices";"rlp_item";"decode_account_from_leaf";"ws_get_account_optional";"get_pre_tx_account";"idx_start_account";
"u256_eq";"htab_new";"lst_new";"bal_ensure_account";"lst_push";"lst_upsert_idx";
"add_balance_change";"bal_list_remove_idx";"bal_remove_change";"add_nonce_change";"sk_make";"nodedb_lookup";
"ws_get_code";"get_code";"add_code_change";"add_storage_write";"htab_del";"remove_storage_write"].
Definition builder_table:=fold_left Yu5 Yato(affine_prices 2).
Definition Yatp f:=if decide(f=strlit "idx_start_storage")then Some YatK else YaN builder_table f.
Definition Yatq:=YmK Yatp 2(Yh guestFn_update_builder_from_tx).
Import panSem.
Import Qva.
Definition builder_work:=13466609398749234128129069229985577902073243865605993752136188641582344820794635952624760536883848892487390.
Example checked_builder_work:Yatq=Some builder_work.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi YmK YaN builder_table builder_work YatK.
Definition Yatr {F}:@Yds F(YaN builder_table):=Ypm Yu5(fun m=>@Yds F(YaN m)) (@YKD F)Yato(affine_prices 2) (@YWz F 2).
End Q50.
Module Qf4.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbo QY QaM QJ QWs Qa5 Qba QT QN Qap Qaz QbZ QfR QcG Qek QQ.
Open Scope N_scope.
Definition merge_call:prog 64:=Call(Some(None,None)) (strlit "incorporate_tx_into_block") [].
Definition Yin:=Yh guestFn_incorporate_tx_into_block.
Definition merge_mark(p:prog 64):=match p with Seq(Call _ f _)_=>bool_decide(f=strlit "incorporate_tx_into_block")|_=>false end.
Definition YDg:=match prefix_target merge_mark[]Yao9 with Some(Seq _ b)=>b|_=>Skip end.
Definition Yats:=before_mark merge_mark Yao9.
Example Yatt:prefix_target merge_mark[]Yao9=Some(Seq merge_call YDg).
Proof. reflexivity. Qed.
Definition Yatu {F} (settlement entry:state 64 F):=reached Yao9 settlement Yin entry/\ exists caller,caller_path merge_mark(Seq merge_call YDg)caller Yao9 settlement/\ globals entry=globals caller.
Lemma Yatv {F} (s t:state 64 F)k:mapped s ->evaluate(merge_call,s)=(None,t) ->source_work YE merge_call s=Some k ->exists(entry z:state 64 F)ret j,mapped entry/\ evaluate(Yin,entry)=(Some(panSem.Return ret),z) /\ source_work YE Yin entry=Some j/\ globals entry=globals s/\ reached merge_call s Yin entry/\ k=1+j.
Proof.
intros M E W;assert(Fn:FLOOKUP Yi(strlit "incorporate_tx_into_block")=Some([],(Yin,One)))by(vm_compute;reflexivity).
unfold merge_call in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
rewrite YaS in W;cbn[work_layer]in W;unfold YgT in W;cbn[extra.OPT_MMAP]in W.
unfold lookup_code in E,W;rewrite(proj1 M),Fn in E,W;cbn[list.ALL_DISTINCT list.ZIP list.LENGTH List.map fst snd]in E,W.
lazymatch type of E with context[bool_decide ?P]=>assert(Ok:bool_decide P=true)by(apply bool_decide_spec;constructor);rewrite Ok in E,W end;cbn[andb]in E,W.
destruct(clock s=?0)eqn:Clock;[discriminate E|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?entry)]=>set(start:=entry)in*end.
destruct(evaluate(Yin,start))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(YaC YE Yin start)as(j&J);rewrite J in W.
assert(Enter:entry_call s(strlit "incorporate_tx_into_block") []Yin FEMPTY One).
{ exists[];split;[reflexivity|split;[unfold lookup_code;rewrite(proj1 M),Fn;cbn[list.ALL_DISTINCT list.ZIP list.LENGTH List.map fst snd];rewrite Ok;reflexivity|apply N.eqb_neq,Clock]]. }
assert(R:reached merge_call s Yin start)by(eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Enter)]).
exists start,z,v,j;split;[exact M|];split;[exact B|];split;[exact J|];split;[reflexivity|];split;[exact R|];injection W as<-;change(1+(j+0)=1+j);lia.
Qed.
Theorem transaction_merge_work {F} (s t:state 64 F)ret k:mapped s ->evaluate(Yao9,s)=(Some(panSem.Return ret),t) ->source_work YE Yao9 s=Some k ->exists(cut entry done_ tail last:state 64 F)result pre merge post,evaluate(Yats,s)=(None,cut) /\ source_work YE Yats s=Some pre/\ mapped entry/\ evaluate(Yin,entry)=(Some(panSem.Return result),done_) /\ source_work YE Yin entry=Some merge/\ mapped tail/\ evaluate(YDg,tail)=(Some(panSem.Return ret),last) /\ source_work YE YDg tail=Some post/\ Yatu s entry/\ k=pre+1+merge+post.
Proof.
intros M Run W;destruct(Yhc _ _ _ _ Yatt _ _ _ _ _(reached_root _ s)Run)as(caller&last&Path&R&_&E).
destruct(YaC YE(Seq merge_call YDg)caller)as(suffix&S).
destruct(Yaoc _ _ _ _ _ Path k suffix W S)as(cut&pre&Cut&Pre&Sum).
assert(Mc:mapped caller)by(split;[rewrite(YlT _ _ _ _ R);exact(proj1 M)|rewrite(YbJ _ _ _ _ R);exact(proj2 M)]).
destruct(YaaY merge_call YDg caller last ret suffix(fun a b v Run=>YiD merge_call eq_refl a b _ Run)E S)as(tail&j&h&Call&J&End&H&Eq).
destruct(Yatv _ _ _ Mc Call J)as(entry&z&result&m&Me&B&Cost&Gl&RM& ->).
assert(Origin:Yatu s entry)by(split;[eapply QY.reached_trans;[eapply reached_child;[exact R|apply seq_left_run]|exact RM]|exists caller;auto]).
exists cut,entry,z,tail,last,result,pre,m,h;repeat first[assumption|exact(YI _ _ _ _ Call Mc)|split];lia.
Qed.
End Qf4.
Module Q6m.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qa5e Qa2k Qmf QbQ Qbf QbR Qbr QT.
Open Scope N_scope.
Definition Yatw:=261336857795280741362244793799120674793211.
Definition Yatx:=Yath|+ (strlit "secp256k1_recover",Yatw).
Definition Yaty:=map strlit["tx_signing_hash_mode";"signing_hash_pre155";"signing_hash_155";"signing_hash_2930";
"signing_hash_1559";"signing_hash_4844";"signing_hash_7702";"signature_recovery_parameters";"recover_transaction_public_key";
"sender_address_from_public_key";"recover_sender_with_chain_id"].
Definition Yatz:=fold_left Yu5 Yaty Yatx.
Example recovery_lookup:YaN YaVk(strlit "secp256k1_recover")=Some Yatw.
Proof. vm_compute;reflexivity. Qed.
Lemma Yau0 {F} (m donor:YoJ)key value: @Yds F(YaN m) -> @Yds F(YaN donor) ->YaN donor key=Some value -> @Yds F(YaN(m|+ (key,value))).
Proof.
intros M D V f ps p sh n Decl Q;unfold YaN in Q;rewrite FLOOKUP_UPDATE in Q.
destruct(decide _)as[->|];[injection Q as<-;exact(D _ _ _ _ _ Decl V)|exact(M _ _ _ _ _ Decl Q)].
Qed.
Definition Yau1 {F}:@Yds F(YaN Yatx):= @Yau0 F Yath YaVk(strlit "secp256k1_recover")Yatw(@Yatm F) (@YaVl F)recovery_lookup.
Definition Yau2 {F}:@Yds F(YaN Yatz):=Ypm Yu5(fun m=>@Yds F(YaN m)) (@YKD F)Yaty Yatx(@Yau1 F).
End Q6m.
Module Q5I.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qf4 Q6m QSV QbQ Qbf QbR Qak QWs QbY QQ Qap Qaz QT QJ.
Open Scope N_scope.
Definition Yau3(first second:YoJ)f:=match YaN first f with|Some n=>Some n|None=>YaN second f end.
Definition Yau4:=28116707968251753412722821994031952502502221301507882013254952.
Definition settle_price:=105255009181132128823045249672994747969344837156524801492451429387648609943807322.
Definition Yau5:=Yau4+settle_price+32.
Lemma Yau6 {F} a b:@Yds F(YaN a) -> @Yds F(YaN b) -> @Yds F(Yau3 a b).
Proof. intros A B f ps p sh n D Q;unfold Yau3 in Q;destruct(YaN a f)eqn:L; [injection Q as<-;exact(A _ _ _ _ _ D L)|exact(B _ _ _ _ _ D Q)]. Qed.
Local Opaque Yatz Y1G YaN.
Definition Yau7 {F}:=@Yau6 F _ _(@Yau2 F) (@YaOX F).
Import QU QZ.
Definition Yau8 {F} (s:state 64 F) (message merge:N):Prop:=exists(entry done_ settlement combine final:state 64 F)out gas left bank result,reached Yaf s(Yh guestFn_process_message_call)entry/\ mapped entry/\ evaluate(Yh guestFn_process_message_call,entry)=(Some(panSem.Return(ValWord out)),done_) /\ source_work YE(Yh guestFn_process_message_call)entry=Some message/\ Ya settlement(strlit "gas")gas/\ Yl done_ out 0=panSem.Word left/\ Yl done_ out 56=panSem.Word bank/\ eval settlement Yao7=Some(ValWord(gas-left-bank)%w) /\ reached Yaf s Yao9 settlement/\ globals settlement=globals done_/\ Yatu settlement combine/\ mapped settlement/\ mapped combine/\ evaluate(Yin,combine)=(Some(panSem.Return result),final) /\ source_work YE Yin combine=Some merge.
Definition Yau9 {F} message merge:=exists s:state 64 F,Yau8 s message merge.
End Q5I.
Module Qa5f.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbZ QT QN QQ.
Open Scope N_scope.
Import Qar.
Import Ast.
Import Qbr Qva.
Local Opaque Yi.
Import QJ.
Lemma YauA {F} allow p(s:state 64 F)q u: @YQh F allow ->arena_check allow p=true ->mapped s ->YZ s ->child_run p s q u ->YZ u.
Proof.
intros Env Check M A Child;destruct Child;try exact A.
- cbn[arena_check]in Check;apply Bool.andb_true_iff in Check as[Left Right].
eapply(Yv0 _ Env _ Left);[exact M|exact A|eassumption|exact I].
- cbn[arena_check]in Check. eapply(Yv0 _ Env _ Check(dec_clock s));[exact M|exact A|eassumption|].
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
Import QbZ Qap QT QN QkR.
Open Scope N_scope.
Import Qar Qbf.
Import Ast.
Import Qbr Qva.
Local Opaque Yi.
Import QJ Qxf Qa5f QfP.
Section OrderedCounter.
Context {F:Type}.
Variable allow:mlstring->bool.
Hypothesis effects:@YQh F allow.
Definition YauB(_:prog 64) (s:state 64 F) :=YZ s.
Lemma YauC(valid:prog 64->state 64 F->Prop)loop(loops:forall g b,arena_check allow b=true ->forall extra,loop g b=Some extra ->YCU valid(While g b) (YE(While g b)+extra)):forall p,arena_check allow p=true ->context_checks valid(arena_check allow)loop p.
Proof.
fix IH 1;intros p Safe;destruct p;split;try exact Safe;cbn[arena_check]in Safe;try exact I;try solve[apply IH,Safe|apply Bool.andb_true_iff in Safe as[L R];split;apply IH;assumption|apply Bool.andb_true_iff in Safe as[L R];apply IH,R|apply loops,Safe].
destruct o as[[dst[[tag[key h]]|]]|];try exact I;destruct dst as[[kind slot]|];discriminate Safe.
Qed.
Lemma YauD callee d:YaN1 YauB callee ->forall p n,arena_check allow p=true ->YmK callee d p=Some n -> @Y17 F p n.
Proof.
intros env;induction d as[|d IH];intros p n Safe Q s M A r t k E ok W.
all:eapply(@YaN4 F YauB(arena_check allow)_ _ _ env p n _ Q s r t k A M E ok W).
Unshelve.
all:try exact(fun p s q u=>@YauA F allow p s q u effects).
all:apply YauC;[|exact Safe].
- intros g b H extra Price st res u j _ Map Run Good Work.
exact(YaED _ _ _ _ st j Price(proj1 Map)Work).
- intros g b H extra Price;cbn[counted_loop_extra]in Price.
destruct(normal_quote_using _ _ b)as[v|]eqn:B in Price;[|discriminate].
eapply(YaqH YauB);[|exact Price|].
+intros st q u Map Order Step;exact(@YauA F allow(While g b)st q u effects H Map Order Step).
+intros st res u j Order Map;exact(IH _ _ H B st Map Order res u j).
Qed.
End OrderedCounter.
End Qa5g.
Module QpJ.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import QU Qdx QQ Qbf Qap.
Open Scope N_scope.
Import QJ.
Import string.
Import mlstring.
Definition scan_keys(g:exp 64) :=match g with|Cmp Less(Var Local i) (Var Local upper)=>Some(i,upper) |_=>None end.
Fixpoint scan_extra(limit:mlstring->mlstring->option N)callee depth g b:option N:=match depth with|O=>None|S d=>match scan_keys g,normal_quote_using(scan_extra limit callee d)callee b with|Some(i,upper),Some n=>match limit i upper,nested_stride i b with|Some cap,Some 1=>if cap<? dimword 64 then Some((YE(While g b)+n)*cap)else None|_,_=>None end|_,_=>None end end.
Definition scan_quote limit callee depth:=normal_quote_using(scan_extra limit callee depth)callee.
Definition YauE {F} (valid:prog 64->state 64 F->Prop)limit g b:=forall i upper cap,scan_keys g=Some(i,upper) ->limit i upper=Some cap ->forall s v,mapped s ->valid(While g b)s ->eval s g=Some(ValWord v) ->v<>n2w 0 ->exists w,Ya s i w/\ w2n w<cap.
Import Qar.
Definition YOS {F} root(start:state 64 F)p s:=reached root start p s/\ YZ s.
Fixpoint program_ranges {F} (valid:prog 64 ->state 64 F ->Prop)limit(p:prog 64) :Prop:=match p with|While g b=>YauE valid limit g b/\ program_ranges valid limit b|Seq a b|If _ a b=>program_ranges valid limit a/\ program_ranges valid limit b|Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>program_ranges valid limit b|_=>True end.
End QpJ.
Module Qa5h.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qbr QT.
Open Scope N_scope.
Import QJ Qa3M QH4 Q50.
Definition YVA:=fold_left Yag9(Yato++map strlit["get_pre_tx_storage";"idx_start_storage";"update_builder_from_tx";
"htab_union_into";"merge_tx_into_block"])Yago.
Lemma YauF {F} : @YQh F YVA.
Proof. exact(@YagB F _ _(@Yagp F)). Qed.
Example incorporation_arena_checks: (arena_check YVA(Yh guestFn_update_builder_from_tx),arena_check YVA(Yh guestFn_incorporate_tx_into_block))=(true,true).
Proof. vm_compute;reflexivity. Qed.
End Qa5h.
Module QTU.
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
Import QdL QaR QdN Qab Qe9 QbZ Qrl Qao Qbb Qgn Qa6 QuX QfC.
Import Parameters SourceSemantics.
Definition YCv stride:= (2952790016-2701131776-88)/(stride+40)-1.
Lemma YauG {F} (s:state 64 F)tab keys nodes order pos size stride cap:mapped s ->YdQ s tab keys nodes order pos size stride cap ->cap<=YCv stride/\ w2n pos<=YCv stride.
Proof.
intros(_&Dom) ((A&B&C) &D&E&Pos&_& (Valid&_) &_).
rewrite(proj1 WORD_ADD_0),Dom in Valid;destruct(YCC _ Valid)as[Low _].
change(2701131776<=w2n tab)in Low;change(w2n order+(cap+1)*8<=2952790016)in C.
assert(Fits:(cap+1)*(stride+40)<=2952790016-2701131776-88)by nia.
assert(Q:cap+1<=(2952790016-2701131776-88)/(stride+40)).
{ apply N.div_le_lower_bound;[lia|rewrite N.mul_comm;exact Fits]. }
unfold YCv;lia.
Qed.
End QTU.
Module QTa.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbZ QT QN.
Open Scope N_scope.
Import Ast.
Import Qbr QbQ Qva.
Local Opaque Yi.
Import QpJ Q50.
Definition YauH(outer inner:N)i upper:=if decide((i,upper)=(strlit "i",strlit "cap"))then Some outer else if decide((i,upper)=(strlit "j",strlit "icap"))then Some inner else None.
Definition YauI outer inner:=scan_quote(YauH outer inner)Yatp 2(Yh guestFn_update_builder_from_tx).
Import Qa5h Qa5b QJ.
Local Opaque scan_quote program_ranges Yi builder_table YaN YatK arena_check YVA.
Definition YauJ:=543911243972329305311567121819378407443896819840524141007344080031659094824853110.
End QTa.
Module Q5o.
Import Base.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qa5c Qa5Z Q50 Q5I QJ Qva QT.
Open Scope N_scope.
Definition YauK:=Yau3 Yat9 builder_table.
Definition YauL:=Qa3J.Yafq YauK(strlit "idx_start_storage")YatN.
Local Opaque Yat9 builder_table YatN.
Definition YauM:=293486803080831472088749006331653570459802966806224825713756573228073000.
End Q5o.
Module QTu.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qmf QbQ Qbf Qap Qbt Qbr QT.
Open Scope N_scope.
Import QfP.
Definition merge_helpers:=map strlit["htab_new";"htab_item";"htab_union_into"].
Definition YauN:=fold_left Yu5 merge_helpers(affine_prices 2).
Definition YauO:=YmK(YaN YauN)2(Yh guestFn_merge_tx_into_block).
Definition YauP:=6773837220382997435376652345478208597461006057695486526214165273378887374388769.
Example block_merge_quote:YauO=Some YauP.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YauN affine_prices Yu5 YaN YmK.
Definition YauQ {F}:@Yds F(YaN YauN):=Ypm Yu5(fun m=>@Yds F(YaN m)) (@YKD F)merge_helpers(affine_prices 2) (@YWz F 2).
Theorem YauR {F}:@Yb9 F YE(Yh guestFn_merge_tx_into_block)YauP.
Proof. exact(@Y9J F(YaN YauN)2(@YauQ F) (Yh guestFn_merge_tx_into_block)YauP block_merge_quote). Qed.
End QTu.
Module Q6a.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmJ QT QJ QuK.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qi2 QbY Qe4 Q5o QTu.
Definition YauS:=6+YauM+YauP.
End Q6a.
Module Qkk.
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
Import QT Qbf QN QbQ QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QAH.
Import list.
Import QJ QfP QuK Qqo Qi2 Qe4 QoB Qe5 QCo QUP.
Definition YauT:=List.map strlit["lst_new";"bal_ensure_account";"add_storage_read";"add_touched_account";"htab_keys";"u256_from_be";"bal_sort_gt"].
Definition YauU:=fold_left YRi YauT YasF.
Definition YtL f:=match YaN YauU f with Some n=>Some n|None=>Yasg f end.
Definition YauV(sort:N)f:=if bool_decide(f=strlit "sort_elems")then Some sort else YtL f.
Definition YauW sort:=Ydp(YauV sort)(Yh guestFn_sorted_keys32).
Definition YauX sort f:=if bool_decide(f=strlit "sorted_keys32")then YauW sort else YauV sort f.
Definition YauY sort:=YasY(YauX sort)2(Yh guestFn_bal_encode_account).
Definition YauZ sort f:=if bool_decide(f=strlit "bal_encode_account")then YauY sort else YauX sort f.
Definition Yaua sort:=YasY(YauZ sort)2(Yh guestFn_build_block_access_list_rlp).
Import Qpn.
Local Opaque YasF Yasg.
Lemma Yaub {F}:@Yds F(YaN YauU).
Proof.
unfold YauU;refine(YaiR YRi(fun m=>@Yds F(YaN m))YauT _ YauT YasF(fun b H=>H)YasM).
intros m f Env _;unfold YRi;destruct(FLOOKUP Yi f)as[[ps[b sh]]|]eqn:D;[|exact Env].
destruct(YmK _ _ _)as[j|]eqn:Q;[|exact Env].
exact(YlM m f ps b sh j Env D(Y9J _ 2 Env b j Q)).
Qed.
Lemma Yauc {F}:@Yds F YtL.
Proof.
intros f ps p sh n D;unfold YtL;destruct(YaN YauU f)eqn:B;[intros[= <-];exact(Yaub _ _ _ _ _ D B)|exact(Yasj _ _ _ _ _ D)].
Qed.
Local Opaque YtL.
Lemma Yaud {F} root(start:state 64 F)rest name ps p sh quote:Yh1 root start rest ->FLOOKUP Yi name=Some(ps,(p,sh)) -> (forall n,quote=Some n ->YbY root start p n) ->Yh1 root start(fun f=>if bool_decide(f=name)then quote else rest f).
Proof.
intros Env Decl Body f args b ret n D;destruct(bool_decide(f=name))eqn:C;[|exact(Env _ _ _ _ _ D)].
apply bool_decide_spec in C;subst f;rewrite Decl in D;injection D as _<- _;exact(Body _).
Qed.
Theorem Yaue {F} root(start:state 64 F)sort n:YbY root start(Yh guestFn_sort_elems)sort ->Yaua sort=Some n ->YbY root start(Yh guestFn_build_block_access_list_rlp)n.
Proof.
intros Sort Q.
assert(E:Yh1 root start(YauV sort)).
{ unfold YauV;refine(Yaud root start YtL(strlit "sort_elems") [(strlit "p",One);(strlit "n",One);(strlit "esz",One);(strlit "kind",One);(strlit "tmp",One)] (Yh guestFn_sort_elems)One _ _ _ _).
- intros f ps p sh k D P;apply Ydz;exact(Yauc _ _ _ _ _ D P).
- vm_compute;reflexivity.
- intros k[= <-];exact Sort. }
assert(K:Yh1 root start(YauX sort)).
{ unfold YauX;refine(Yaud root start _(strlit "sorted_keys32") [(strlit "t",One);(strlit "tmp",One)] (Yh guestFn_sorted_keys32) (Comb[One;One])_ E _ _).
- vm_compute;reflexivity.
- intros k P;exact(YMW root start _ _ E _ _(YSz _)P). }
assert(A:Yh1 root start(YauZ sort)).
{ unfold YauZ;refine(Yaud root start _(strlit "bal_encode_account") [(strlit "dst",One);(strlit "addr",One);(strlit "ad",One);(strlit "tmp",One)] (Yh guestFn_bal_encode_account)One _ K _ _).
- vm_compute;reflexivity.
- intros k P;exact(Yasb root start _ 2 K _ _ P). }
exact(Yasb root start _ 2 A _ _ Q).
Qed.
End Qkk.
Module Qa5i.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qbr QSV Qa3S Qmf Qpn Qbf QbQ QN QT Qbt Qap.
Open Scope N_scope.
Definition Yauf:=Y1G|+ (strlit "compute_jumpdests",YahT).
Definition Yaug:=List.map strlit["get_pre_state_account";"acct_is_empty";"is_account_alive";"get_delegated_code_address"].
Definition ready_table:=List.fold_left Yu5 Yaug Yauf.
Definition Yauh:=Ydp(YaN ready_table) (Yh guestFn_prepare_dispatch).
Definition Yaui:=19885858311591827617579760673718272046076810437319864443564883.
Example checked_dispatch_prep:Yauh=Some Yaui.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Y1G YaN Yu5.
Lemma Yauj {F}:@Yds F(YaN ready_table).
Proof.
assert(JD:FLOOKUP Yi(strlit "compute_jumpdests")=Some([(strlit "code",panLang.One);(strlit "n",panLang.One)],(Yh guestFn_compute_jumpdests,panLang.One)))by(vm_compute;reflexivity).
pose proof(@YlM F _ _ _ _ _ _ YaOX JD YahU)as Seed.
exact(Ypm Yu5(fun t=>@Yds F(YaN t)) (@YKD F)Yaug Yauf Seed).
Qed.
Theorem Yauk {F}:@Yb9 F YE(Yh guestFn_prepare_dispatch)Yaui.
Proof. exact(@Yeg F(YaN ready_table)Yauj _ _ checked_dispatch_prep). Qed.
End Qa5i.
Module Qa5j.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QcW QQ Qdx.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import QfC QaB QhE.
Import QOd Qaa Qbt Qap Qaz.
Import string.
Import mlstring.
Import Ast.
Import Qbt Qap Qaz QYm QT.
Definition YLC:=match QYm.first_while(Yh guestFn_set_delegation)with|Some(g,b)=>While g b|None=>Skip end.
Definition Yzo:=match YLC with While _ b=>b|_=>Skip end.
Definition Yaul:=indexed_address(strlit "auths")(strlit "i")120.
Local Opaque evaluate.
Lemma Yaum {F} (s t:state 64 F):mapped s ->evaluate(Yzo,s)=(None,t) ->exists w,eval s Yaul=Some(ValWord w) /\ sourceBase<=w2n w<heapEnd.
Proof.
intros M E;destruct(YdW _ _ _ _ _ _ E)as(v&u&A&Next&_).
change(eval s Yaul=Some v)in A.
destruct(Ya7I s(strlit "auths") (strlit "i")120 v A)as(p&i&P&I& ->).
destruct(YdW _ _ _ _ _ _ Next)as(z&u1&_&Next1&_).
destruct(YdW _ _ _ _ _ _ Next1)as(cid&u2&Read&_).
exists(YgU p i 120);split;[exact A|].
cbn[eval is_wf_shape extra.OPT_MMAP set_var set_locals locals]in Read;rewrite !FLOOKUP_UPDATE in Read.
cbn in Read;rewrite ?(proj1 WORD_ADD_0)in Read;unfold mem_load in Read;cbn[mem_load_f]in Read.
destruct(classical_dec _)as[D|]in Read;[|discriminate Read].
change(memaddrs s(YgU p i 120))in D;rewrite(proj2 M)in D;destruct(YCC _ D);lia.
Qed.
Lemma Yaun w:sourceBase<=w2n w<heapEnd ->Yxq(w+n2w 120)%w 120<Yxq w 120.
Proof.
intro Room;unfold Yxq;rewrite Yo by(change(dimword 64)with 18446744073709551616;change(2701131776<=w2n w<33806089704)in Room;lia).
rewrite !N.max_r by lia;lia.
Qed.
Lemma Yauo {F} price:@Yb9 F YE Yzo price -> @Yb9 F YE YLC(YE YLC+(YE YLC+price)*Yj3 120).
Proof.
intros Price s r t k M E Good W.
set(rank:=fun st:state 64 F=>1+match eval st Yaul with Some(Val(Word w))=>Yxq w 120|_=>0 end).
set(g:=Cmp Less(Var Local(strlit "i")) (Var Local(strlit "n")):exp 64).
change(evaluate(While g Yzo,s)=(r,t))in E;change(source_work YE(While g Yzo)s=Some k)in W.
assert(C:k<=YE YLC+(YE YLC+price)*rank s).
{ eapply(Yn7 YE g Yzo(fun st n=>mapped st/\ n=rank st)price); [|exact(conj M eq_refl)|exact E|exact Good|exact W].
intros st n v res u[Map ->]G NZ Cl Run Ok;split;[intros h H;exact(Price(dec_clock st)_ _ h Map Run Ok H)|].
destruct(Ya0S _ _ _ _ G NZ)as(i&I&Rng).
pose proof(Yhy(strlit "i")Yzo 1 eq_refl(dec_clock st)i I)as Delta;rewrite Run in Delta.
destruct res as[rr|];[destruct rr|];try solve[unfold rank;lia|contradiction].
destruct(Yaum(dec_clock st)u Map Run)as(w&A&Room).
destruct(Ya7I(dec_clock st) (strlit "auths") (strlit "i")120 _ A)as(p&idx&P&Ix&Eq);injection Eq as ->.
change(Ya st(strlit "i")idx)in Ix;unfold Ya in Ix;rewrite I in Ix;injection Ix as<-.
pose proof(Yhy(strlit "auths")Yzo 0 eq_refl(dec_clock st)p P)as Same;rewrite Run,(proj1 WORD_ADD_0)in Same.
exists(rank u);split;[|split;[exact(YI _ _ _ _ Run Map)|reflexivity]].
unfold rank,Yaul;rewrite(YuY u _ _ _ _ 120 Same Delta),Ya9h.
change(1*120)with 120;unfold dec_clock in A;rewrite eval_set_clock in A;unfold Yaul in A;rewrite A;apply N.add_lt_mono_l,Yaun,Room. }
eapply N.le_trans;[exact C|];apply N.add_le_mono_l,N.mul_le_mono_l;unfold rank,Yj3.
destruct(eval s _)as[[[w]| |]|];try lia;unfold Yxq;apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.
Local Lemma signed_auth_guard {F} (s:state 64 F)i n w:Ya s(strlit "i")i ->Ya s(strlit "n")n ->eval s(Cmp Less(Var Local(strlit "i")) (Var Local(strlit "n")))=Some(ValWord w) ->w<>n2w 0 ->YeQ i<YeQ n.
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
Import Qa5i Qa5j Q6m Qbr QbQ Qmf Qpn Qbf QN QT Qbt Qap QfC.
Open Scope N_scope.
Definition Yaup:=261336857797455640426627111701187798234936.
Example recover_authority_quote:Ydp(YaN Yatz)(Yh guestFn_recover_authority)=Some Yaup.
Proof. vm_compute;reflexivity. Qed.
Definition Yauq:=ready_table|+ (strlit "recover_authority",Yaup).
Definition Yaur:=List.map strlit["is_valid_delegation";"validate_authorization_checks";"account_exists";"set_code";"increment_nonce"].
Definition Yaus:=fold_left Yu5 Yaur Yauq.
Local Opaque YaN ready_table Yatz Yu5.
Lemma Yaut {F}:@Yds F(YaN Yaus).
Proof.
assert(Fn:FLOOKUP Yi(strlit "recover_authority")=Some([(strlit "auth",One)],(Yh guestFn_recover_authority,One)))by(vm_compute;reflexivity).
pose proof(@Yeg F _ Yau2 _ _ recover_authority_quote)as R.
pose proof(@YlM F _ _ _ _ _ _ Yauj Fn R)as S.
exact(Ypm Yu5(fun t=>@Yds F(YaN t)) (@YKD F)Yaur Yauq S).
Qed.
Definition item_quote:=Ydp(YaN Yaus)Yzo.
Definition Yauu(price:N) (g:exp 64) (b:prog 64):=Some((YE(While g b)+price)*Yj3 120).
Definition Yauv price:=normal_quote_using(Yauu price)(YaN Yaus)(Yh guestFn_set_delegation).
Definition item_price:=25591743792530026171871010946008750840926254800628651894652906.
Definition Yauw:=6633584315506222343477922255396674188764548999776063479588905761232936.
Example checked_authorizations:(item_quote,Yauv item_price)=(Some item_price,Some Yauw).
Proof. vm_compute;reflexivity. Qed.
Theorem Yaux {F}:@Yb9 F YE(Yh guestFn_set_delegation)Yauw.
Proof.
pose proof(f_equal fst checked_authorizations)as Quote;change(item_quote=Some item_price)in Quote.
pose proof(@Yeg F(YaN Yaus)Yaut Yzo item_price Quote)as Item.
refine(@YBK _ _ _ Yaut _ _ _(f_equal snd checked_authorizations)).
unfold Yh;cbn[guestFn_set_delegation body loop_obligations].
repeat split;intros extra[= <-];exact(Yauo item_price Item).
Qed.
End Qa5k.
Module QTL.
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
Import QN QT Qe9.
Import Ast.
Import QdL Qax Qa12 Qa1 QgE QdF.
Lemma Yauy {F} origin base size(s:state 64 F) :size+32<dimword 64 ->YBZ(YBZ 0 size 32)size 8=size ->YaGi origin base size 0 s ->w2n base+size<=dimword 64 ->YIq(Seq(chunk(strlit "i") (strlit "n")32(wide_block zero_parts)) (chunk(strlit "i") (strlit "n")8(word_block zero_parts)))s(YaGi origin base size size).
Proof.
intros Fit End[C R]room;apply YaGU;eapply YaGb.
- exact(YaGV _ _ 32(wide_block zero_parts)size(YaGW origin base size) (fun st H=>H)ltac:(lia)ltac:(lia) (fun x st more cur region=>YaGe origin base size st x cur region more room)0 s ltac:(lia)C R).
- intros u[Cur Region];change(cursor u(strlit "i") (strlit "n") (YBZ 0 size 32)size)in Cur.
pose proof(YaGV _ _ 8(word_block zero_parts)size(YaGW origin base size) (fun st H=>H)ltac:(lia)ltac:(lia) (fun x st more cur region=>YaGf origin base size st x cur region more room) (YBZ 0 size 32)u ltac:(apply Ya0X;lia)Cur Region)as Done.
rewrite End in Done;exact Done.
Qed.
Lemma Yauz {F} (s t:state 64 F)size base value:size+32<dimword 64 ->YBZ(YBZ 0 size 32)size 8=size ->Ya s(strlit "dst")base ->Ya s(strlit "n") (n2w size) ->aligned 3 base ->w2n base+size<=dimword 64 ->evaluate(Yh guestFn_memzero,s)=(Some(panSem.Return value),t) ->value=ValWord(n2w 0) /\ globals t=globals s/\ forall a,Yye base size a ->memory t a=memory s a.
Proof.
intros Fit End D N A room E;change(Yh guestFn_memzero)with(Y6F(strlit "i") (strlit "n")zero_parts)in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v&u& [= <-] &B& ->).
set(entry:=set_var(strlit "i") (ValWord(n2w 0))s)in B.
assert(start:YaGi s base size 0 entry)by(unfold YaGi,cursor,YaGW,entry,Ya;cbn[set_var set_locals locals memory globals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity).
pose proof(Yauy s base size entry Fit End start room)as passes.
destruct(YaGg(If(alignment_test zero_parts) (Seq(chunk(strlit "i") (strlit "n")32(wide_block zero_parts)) (chunk(strlit "i") (strlit "n")8(word_block zero_parts)))panLang.Skip)_ entry _ _(YaGi s base size size)ltac:(unfold YIq;rewrite Yri;[exact passes|apply YaGk with(base:=base);[exact(proj1(proj2 start))|exact A]])B)as(mid& [cur[dst[glob same]]] &tail).
unfold scan_suffix in tail;do 2(rewrite(evaluate_eqn(Seq _ _))in tail;cbn[evaluate_body]in tail;rewrite fix_clock_evaluate in tail;match type of tail with context[evaluate(?lp,mid)] =>let skip:=fresh in assert(skip:evaluate(lp,mid)=(None,mid))by(apply YaGh;first[rewrite(Y1b mid _ _ 8 true size size cur ltac:(lia)ltac:(lia)ltac:(discriminate))|rewrite(Y1b mid _ _ 1 false size size cur ltac:(lia)ltac:(lia)ltac:(reflexivity))];match goal with|- context[?a<=? ?b]=>destruct(N.leb_spec a b);[lia|reflexivity]end);rewrite skip in tail end).
rewrite evaluate_eqn in tail;cbn[result_expr zero_parts Y6u guestFn_memzero body evaluate_body eval]in tail;destruct(_<=?_)in tail;[injection tail as<- <-;repeat split;assumption|discriminate].
Qed.
Lemma Y7s {F} (s z:state 64 F)size base pc ls sh value:size+32<dimword 64 ->YBZ(YBZ 0 size 32)size 8=size ->code s=Yi ->lookup_code(code s) (strlit "memzero") [ValWord base;ValWord(n2w size)]=Some(pc,(ls,sh)) ->aligned 3 base ->w2n base+size<=dimword 64 ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),z) ->globals z=globals s/\ forall a,Yye base size a ->memory z a=memory s a.
Proof.
intros Fit End C L A room E;unfold lookup_code in L;rewrite C,YYE in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate].
apply(Yauz _ _ size base _)in E;[exact(proj2 E)|exact Fit|exact End| | |exact A|exact room].
all:unfold Ya;change(locals(set_locals _ _))with(FEMPTY|+ (strlit "dst",ValWord base) |+ (strlit "n",ValWord(n2w size)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QTL.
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
Import QT QU Qa12 QaN QaI QaZ QbB.
Open Scope N_scope.
Local Opaque evaluate.
Definition Yav0 {F} (s:state 64 F) (base:word 64)count:=forall j,j<count ->memory s(base+n2w(8*j))%w=panSem.Word(n2w 0).
Definition Yav1 offset:exp 64:=Op Add([Var Local(strlit "dst");Var Local(strlit "i")]++if offset=?0 then[]else[Const(n2w offset)]).
Definition Yav2 offset:prog 64:=Store(Yav1 offset)(Const(n2w 0)).
Lemma Yav3 {F} (s:state 64 F)base x off:Ya s(strlit "dst")base ->Ya s(strlit "i")(n2w x) ->eval s(Yav1 off)=Some(ValWord(base+n2w(x+off))%w).
Proof.
intros D I;unfold Yav1;destruct(N.eqb_spec off 0)as[->|NZ];cbn[app eval extra.OPT_MMAP];rewrite D,I.
- rewrite N.add_0_r;change(Some(ValWord(base+(n2w x+n2w 0))%w)=Some(ValWord(base+n2w x)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
- change(Some(ValWord(base+(n2w x+(n2w off+n2w 0)))%w)=Some(ValWord(base+n2w(x+off))%w));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity.
Qed.
Lemma Yav4 {F} (s t:state 64 F)base j off:Ya s(strlit "dst")base ->Ya s(strlit "i")(n2w(8*j)) ->Yav0 s base(j+off) ->evaluate(Yav2(8*off),s)=(None,t) ->Ya t(strlit "dst")base/\Ya t(strlit "i")(n2w(8*j)) /\ Yav0 t base(j+off+1).
Proof.
intros D I Z E;pose proof(Yav3 s base(8*j)(8*off)D I)as Addr.
rewrite<-N.mul_add_distr_l in Addr.
destruct(YbQ s t _(Const(n2w 0))_(n2w 0)Addr eq_refl E)as(_&New&Old).
pose proof(proj1(Ybm _ _ _ _ E))as L;split;[unfold Ya;rewrite L;exact D|split;[unfold Ya;rewrite L;exact I|]].
intros k K;destruct(decide((base+n2w(8*k))%w=(base+n2w(8*(j+off)))%w))as[Eq|Diff];[rewrite Eq;exact New|].
rewrite Old by exact Diff;apply Z;destruct(N.eq_dec k(j+off));[subst;contradiction|lia].
Qed.
Definition Yav5:prog 64:=Seq(Yav2 0)(Seq(Yav2 8)(Seq(Yav2 16)(Seq(Yav2 24) (Assign Local(strlit "i")(increment(strlit "i")(n2w 32)))))).
Example reflected_wide_zero:wide_block Qa12.zero_parts=Yav5.
Proof. reflexivity. Qed.
Lemma Yav6 {F} (s t:state 64 F)base j:Ya s(strlit "dst")base ->Ya s(strlit "i")(n2w(8*j)) ->Yav0 s base j ->evaluate(Yav5,s)=(None,t) ->Yav0 t base(j+4).
Proof.
intros D I Z E;unfold Yav5 in E.
replace j with(j+0)in Z at 1 by lia.
let rec stores n:=lazymatch type of E with evaluate(Seq(Yav2 ?offset)_,?st)=(None,t)=>let mid:=fresh "mid" in let Step:=fresh "Step" in let More:=fresh "More" in destruct(Ya2 _ _ _ _ E)as(mid&Step&More);clear E;rename More into E;let Next:=fresh "Next" in assert(Next:Yav0 st base(j+n))by(replace(j+n)with ltac:(lazymatch type of Z with Yav0 _ _ ?k=>exact k end)by lia;exact Z);pose proof(Yav4 st mid base j n D I Next Step)as[D' [I' Z']];clear D I Z Next Step;rename D' into D,I' into I,Z' into Z;let m:=eval vm_compute in(n+1)in stores m|_=>idtac end in stores 0.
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
Import Qa5l Qa1 QdF QgE.
Definition Yav7 {F} origin base size(s:state 64 F):=YaGW origin base size s/\ exists j,8*j<=size/\Ya s(strlit "i")(n2w(8*j)) /\Yav0 s base j.
Lemma Yav8 {F} origin base size x width(s:state 64 F)body:0<width ->size+32<dimword 64 ->x+8*width<=size ->cursor s(strlit "i")(strlit "n")x size ->Yav7 origin base size s ->YIq body s(fun u=>cursor u(strlit "i")(strlit "n")(x+8*width)size/\YaGW origin base size u) -> (forall j u,Ya s(strlit "dst")base ->Ya s(strlit "i")(n2w(8*j)) ->Yav0 s base j ->evaluate(body,s)=(None,u) ->Yav0 u base(j+width)) ->YIq body s(fun u=>cursor u(strlit "i")(strlit "n")(x+8*width)size/\Yav7 origin base size u).
Proof.
intros Width Fits More Cur(Region&j&Small&Index&Z)Step Values.
assert(Eq:x=8*j).
{ pose proof(proj1 Cur)as I;unfold Ya in Index,I;rewrite Index in I;injection I as G.
change((8*j)mod dimword 64=x mod dimword 64)in G;rewrite !N.mod_small in G by lia;lia. }
unfold YIq in*;destruct(evaluate(body,s))as[[res|]u]eqn:E;[destruct res;exact Step|].
destruct Step as(C&R);split;[exact C|split;[exact R|exists(j+width);split;[lia|split]]].
- replace(8*(j+width))with(x+8*width)by lia;exact(proj1 C).
- exact(Values j u(proj1 Region)Index Z eq_refl).
Qed.
Lemma Yav9 {F} (s t:state 64 F)base j:Ya s(strlit "dst")base ->Ya s(strlit "i")(n2w(8*j)) ->Yav0 s base j ->evaluate(word_block zero_parts,s)=(None,t) ->Yav0 t base(j+1).
Proof.
intros D I Z E;change(evaluate(Seq(Yav2 0)(Assign Local(strlit "i") (increment(strlit "i")(n2w 8))),s)=(None,t))in E.
destruct(Ya2 _ _ _ _ E)as(u&Store&Assign).
replace j with(j+0)in Z at 1 by lia.
destruct(Yav4 s u base j 0 D I Z Store)as(_&_&More).
destruct(YcZ _ _ _ _ Assign)as(v&_& ->);rewrite N.add_0_r in More;exact More.
Qed.
Lemma YavA {F} origin base size(s:state 64 F):size+32<dimword 64 ->YBZ(YBZ 0 size 32)size 8=size ->cursor s(strlit "i")(strlit "n")0 size ->Yav7 origin base size s ->w2n base+size<=dimword 64 ->YIq(Seq(chunk(strlit "i")(strlit "n")32(wide_block zero_parts))(chunk(strlit "i")(strlit "n")8(word_block zero_parts)))s(fun u=>cursor u(strlit "i")(strlit "n")size size/\Yav7 origin base size u).
Proof.
intros Fit End C Before Room;apply YaGU;eapply YaGb.
- refine(YaGV _ _ 32 _ size(Yav7 origin base size) (fun st H=>H)ltac:(lia)Fit _ 0 s ltac:(lia)C Before).
intros x st Cap Cur Z;eapply(Yav8 _ _ _ _ 4);[lia|exact Fit|exact Cap|exact Cur|exact Z| |].
+exact(YaGe origin base size st x Cur(proj1 Z)Cap Room).
+intros;rewrite reflected_wide_zero in*;eapply Yav6;eassumption.
- intros u[Cur Z];pose proof(YaGV _ _ 8(word_block zero_parts)size(Yav7 origin base size) (fun st H=>H)ltac:(lia)ltac:(lia)ltac:(intros x st Cap Cx Out;eapply(Yav8 _ _ _ _ 1); [lia|exact Fit|exact Cap|exact Cx|exact Out|exact(YaGf origin base size st x Cx(proj1 Out)Cap Room)|exact(fun j u=>Yav9 st u base j)]) (YBZ 0 size 32)u ltac:(apply Ya0X;lia)Cur Z)as Done;rewrite End in Done;exact Done.
Qed.
Theorem YavB {F} size(s t:state 64 F)base v:size+32<dimword 64 ->YBZ(YBZ 0 size 32)size 8=size ->Ya s(strlit "dst")base ->Ya s(strlit "n")(n2w size) ->aligned 3 base ->w2n base+size<=dimword 64 ->evaluate(Yh guestFn_memzero,s)=(Some(panSem.Return v),t) ->Yav0 t base(size/8).
Proof.
intros Fit End D N A Room E;change(Yh guestFn_memzero)with(Y6F(strlit "i")(strlit "n")Qa12.zero_parts)in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v0&u& [= <-] &Body& ->).
set(entry:=set_var(strlit "i")(ValWord(n2w 0))s)in Body.
assert(C:cursor entry(strlit "i")(strlit "n")0 size)by(unfold cursor,entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Dst:Ya entry(strlit "dst")base)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Zero:Yav7 s base size entry).
{ split;[split;[exact Dst|split;reflexivity]|exists 0;split;[lia|split;[exact(proj1 C)|intros j J;lia]]]. }
pose proof(YavA s base size entry Fit End C Zero Room)as Pass.
destruct(YaGg(If(alignment_test Qa12.zero_parts)(Seq(chunk(strlit "i")(strlit "n")32(wide_block Qa12.zero_parts))(chunk(strlit "i")(strlit "n")8(word_block Qa12.zero_parts)))panLang.Skip)_ entry _ _(fun u=>cursor u(strlit "i")(strlit "n")size size/\Yav7 s base size u)ltac:(unfold YIq;rewrite Yri;[exact Pass|apply YaGk with(base:=base);assumption])Body)as(mid& [Cur Data] &Tail).
unfold scan_suffix in Tail;do 2(rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail;match type of Tail with context[evaluate(?lp,mid)]=>let Sk:=fresh in assert(Sk:evaluate(lp,mid)=(None,mid))by(apply YaGh;first[rewrite(Y1b mid _ _ 8 true size size Cur ltac:(lia)ltac:(lia)ltac:(discriminate))|rewrite(Y1b mid _ _ 1 false size size Cur ltac:(lia)ltac:(lia)ltac:(reflexivity))];match goal with|-context[?a<=? ?b]=>destruct(N.leb_spec a b);[lia|reflexivity]end);rewrite Sk in Tail end).
rewrite evaluate_eqn in Tail;cbn[result_expr Qa12.zero_parts Y6u guestFn_memzero body evaluate_body eval]in Tail.
destruct(_<=?_)in Tail;[injection Tail as<- <-|discriminate Tail].
destruct Data as(_&j&Small&Index&Z);pose proof(proj1 Cur)as I.
unfold Ya in I;rewrite Index in I;injection I as Eq;change((8*j)mod dimword 64=size mod dimword 64)in Eq.
rewrite !N.mod_small in Eq by lia;replace(size/8)with j by lia;exact Z.
Qed.
End Qa5m.
Module Qcb.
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
Import QT QN QJ QaM QbY.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition YtK:prog 64:=Call(Some(Some(Global,strlit "bo"),None))(strlit "alloc")[Const(n2w 88)].
Definition Yqv:prog 64:=Call(Some(None,None))(strlit "memzero")[Var Global(strlit "bo");Const(n2w 88)].
Definition YsO:=match Yi8 with Dec _ _ _(Dec _ _ _(Seq _(Seq _ q)))=>q|_=>Skip end.
Definition Yas:=Seq YtK(Seq Yqv YsO).
Definition Yim(p:prog 64):=match p with Seq(Call(Some(Some(Global,k),None))f _)_=>bool_decide(k=strlit "bo" /\ f=strlit "alloc")|_=>false end.
End Qcb.
Module QUA.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast GasLimit.
Import QU Qa3D QsC QT Qa3E.
Open Scope N_scope.
Definition Yj8 key off:exp 64:=panLang.Load One(increment key(n2w off)).
Lemma YavC {F} (s:state 64 F)a b left:eval s a=Some(ValWord left) ->eval s(Cmp NotEqual a b)=Some(ValWord(n2w 0)) ->eval s b=Some(ValWord left).
Proof.
intros A;cbn[eval];rewrite A;destruct(eval s b)as[[[right]| | ]|];try discriminate.
cbn[word_cmp];destruct(decide(left=right))as[->|D];[reflexivity|].
cbn[ValWord];destruct(bool_decide(left=right))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|discriminate].
Qed.
  End QUA.
