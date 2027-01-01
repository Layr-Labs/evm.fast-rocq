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
Module Qh3.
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
Import QT Qa8 QQ QN QbM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import Qk7 QJ.
Import ffi.
Import GasLimit HostMemory.
Import Challenge NatE SubmissionModel Observations.
Import Submission.
Import targetSem.
Import QcV Qa3e QmN Qa4z Qar Qa4y QxV.
Import list.
Import Qsx Qem.
Lemma Yash {F} root(start:state 64 F)name args body sh ticks:FLOOKUP Yi name=Some(args,(body,sh)) ->ALL_DISTINCT(List.map fst args)=true -> @Yamz F name ticks -> (forall s,reached root start body s ->mapped s ->YZ s) ->YbZ root start body(YnH body ticks).
Proof.
intros D Dist Paid Layout s r t k Site M E Nt W.
set(vs:=List.map(fun arg:mlstring*shape=>shape_argument(snd arg))args).
assert(L:lookup_code Yi name vs=Some(body,(FEMPTY|++ZIP(List.map fst args,vs),sh))).
{ unfold lookup_code;rewrite D,Dist.
match goal with|-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;unfold vs;clear;induction args;constructor;auto;symmetry;apply YaK8);rewrite B end;reflexivity. }
pose proof(Paid vs _ _ sh L s r t M(fun _=>Layout s Site M)E Nt)as T.
pose proof(YajW body s k(proj1(YajS _ _ _ _ D)) (proj1 M)W)as B.
rewrite E in B;cbn[snd]in B;unfold YnH;lia.
Qed.
Definition Yasi:=YnH(Yh guestFn_decode_witness_to_mpt) (Yan6(strlit "decode_witness_to_mpt")).
Definition Yasj f:=if bool_decide(f=strlit "decode_witness_to_mpt")then Some Yasi else YanP f.
Definition Yask:=Yda Yasj(Yh guestFn_mpt_from_witness).
Definition Yasl:=29856989740528143166085383970818076481050440906619598180584523609119833.
Example from_witness_checked:Yask=Some Yasl.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YanP.
Theorem Yasm {F} root(start:state 64 F): (forall s,reached root start(Yh guestFn_decode_witness_to_mpt)s ->mapped s ->YZ s) ->YbZ root start(Yh guestFn_mpt_from_witness)Yasl.
Proof.
intro Layout;refine(YMu root start _ Yasj _ _ _(YSG _)from_witness_checked).
intros f ps p sh n D;unfold Yasj;destruct(bool_decide _)eqn:E.
- apply bool_decide_spec in E;subst f. intro P;apply(f_equal(fun x:option N=>match x with Some v=>v|None=>0 end))in P;cbn beta iota in P;subst n.
assert(Decl:FLOOKUP Yi(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(Yh guestFn_decode_witness_to_mpt,One)))by(vm_compute;reflexivity).
rewrite Decl in D;injection D as _<- _.
exact(Yash root start(strlit "decode_witness_to_mpt") [(strlit "db",One);(strlit "root_hash",One)] (Yh guestFn_decode_witness_to_mpt)One(Yan6(strlit "decode_witness_to_mpt"))Decl eq_refl(@YanF F)Layout).
- intros V;apply Ydr;exact(@YanT F f ps p sh n D V).
Qed.
Definition Yasn:=128277744259533510708656699793290913515729684217665829217322936570491410600141210.
End Qh3.
Module Qa5V.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qar QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import QgX Q7F Qa0X Qf0 Qa1I Qbn Qao Qay.
Section RowPrice.
Context {F:Type}.
Variable price:N.
Hypothesis Paid:@Yb1 F YA(snd YhK)price.
Definition Yaso n:=YA witness_scan+ (YA witness_scan+price)*n.
Theorem Yasp(s:state 64 F)rank:Y4O s rank ->forall r t k,evaluate(witness_scan,s)=(r,t) ->r<>Some TimeOut ->source_work YA witness_scan s=Some k ->k<=Yaso rank.
Proof.
intros Start r t k E Nt W. refine(Yos YA _ _ Y4O price _ rank s r t Start E Nt k W).
intros z n v res u I Guard NZ Clock Body Good.
destruct I as[(-> &Stopped)|(hp&fp&sp&root&frames&mode&Config& ->)].
- change(eval z(Cmp NotEqual(Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v))in Guard.
cbn[eval]in Guard;rewrite Stopped in Guard;injection Guard as<-;contradiction.
- split.
+intros j J. exact(Paid(dec_clock z)res u j(proj1 Config)Body Good J).
+destruct res as[exit|].
*destruct exit;try(unfold Yph;lia);exfalso;exact(YaHq _ _ Body).
*exact(YaHt(dec_clock z)u hp fp sp root frames mode Config Body).
Qed.
Theorem Yasq(s:state 64 F)hp fp sp:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->after_declarations s(Yh guestFn__decode_witness_node_body) (fun u=>forall r t k,evaluate(witness_scan,u)=(r,t) ->r<>Some TimeOut ->source_work YA witness_scan u=Some k ->k<=Yaso(scratchEnd-scratchStart+2)).
Proof.
intros M P O;cbn[Yh guestFn__decode_witness_node_body body after_declarations].
intros top[= <-]result[= <-]curp Pval curn Nval mode[= <-]slot[= <-]go[= <-].
match goal with|- forall _ _ _,evaluate(_,?st)=_ ->_=>set(entry:=st)end.
assert(Rank:Y4O entry(Yph(w2n sp-w2n fp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold Yro;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry YbB(n2w 0) /\ Ya entry YeL(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }
intros r t k E Nt W;pose proof(Yasp entry _ Rank r t k E Nt W)as Price.
assert(Bound:Yph(w2n sp-w2n fp) []1<=scratchEnd-scratchStart+2).
{ unfold Yph;cbn[chain_work];destruct O as(_&_&Low&Ord&High&_);lia. }
eapply N.le_trans;[exact Price|];unfold Yaso;apply N.add_le_mono_l,N.mul_le_mono_l,Bound.
Qed.
End RowPrice.
End Qa5V.
Module Qa5W.
Import Base.
Import string.
Import mlstring.
Import Q3V Qk7 Qbx QxO Q7F Qa8 Qbn Qao.
Open Scope N_scope.
Definition Yasr:=YamM++map strlit["_decode_step";"_resolve_step"].
Definition Yass:=fold_left YamK Yasr(YamI(affine_prices 2)).
Lemma Yast {F}:@Ydq F(YaI Yass).
Proof.
apply(YaiN YamK(fun m=>@Ydq F(YaI m))Yasr); [intros;apply YamL;assumption|intros;assumption|apply YamJ,YSt].
Qed.
Definition Yasu:=Yda(YaI Yass) (snd YhK).
Definition Yasv:=5334572230366779640103550790730713866209484616862376.
Example checked_byte_witness:Yasu=Some Yasv.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yass YaI Yda Yasv.
Lemma Yasw {F}:@Yb1 F YA(snd YhK)Yasv.
Proof. exact(@YdY F(YaI Yass) (@Yast F) (snd YhK)Yasv checked_byte_witness). Qed.
Import words.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qa5V QbT QT Qar Qa0X QQ Qay QMo.
Definition YYJ price:=declaration_work(Yh guestFn__decode_witness_node_body) (1+Yaso price(scratchEnd-scratchStart+2)+(1+operand_steps(Var Local(strlit "result")))).
Lemma Yasx {F} price(s:state 64 F)hp fp sp: @Yb1 F YA(snd YhK)price ->mapped s ->YaH s hp fp sp ->YbD hp fp sp ->QbT.Ybq s(Yh guestFn__decode_witness_node_body) (YYJ price).
Proof.
intros Paid M P O;apply YWZ.
eapply Ya9q;[|exact(Yasq price Paid s hp fp sp M P O)].
intros u bound r t k;exact(YaIR witness_scan(Var Local(strlit "result"))u t r k _ bound).
Qed.
Definition Yasy:=66731156260092894739068376101697575665193558036470247822701.
Example checked_witness_body:YYJ Yasv=Yasy.
Proof. vm_compute;reflexivity. Qed.
Theorem Yasz {F} (s:state 64 F)hp fp sp:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->QbT.Ybq s(Yh guestFn__decode_witness_node_body)Yasy.
Proof. rewrite<-checked_witness_body;apply Yasx,Yasw. Qed.
End Qa5W.
Module Qa5X.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qay QbM QT QN QQ.
Open Scope N_scope.
Import Qar QbT Qa8 Qo4.
Import Ast.
Import QnS Qbx Qlw QMo.
Section Decoder.
Context {F:Type} (body_price:N).
Hypothesis Decoder:forall(s:state 64 F)hp fp sp,mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ybq s(Yh guestFn__decode_witness_node_body)body_price.
Definition Yat0:=2+(2+(1+(4+(body_price+YaKg))+2)).
Lemma Yat1(s:state 64 F)hp fp sp:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ybq s(Yh guestFn__decode_witness_node_mpt)Yat0.
Proof.
intros M P O r t k E ok W;unfold Yat0.
refine(Ypt _ _ _ _ _ _ _ _ _ _ E ok W);intros e V u o h U G H.
refine(Ypt _ _ _ _ _ _ _ _ _ _ U G H);intros nd V' z res j Z G' J.
refine(YaIR _ _ _ _ _ _ _ _ Z G' J).
intros res' z' j';apply YaKe.
- exact M.
- intros ps p sh ls L.
assert(D:FLOOKUP Yi(strlit "_decode_witness_node_body")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_witness_node_body,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _<- _. match goal with|- Ybq ?entry _ _=>exact(Decoder entry hp fp sp M P O)end.
- exact(YdY(YaI Y39)Y8B(YaKf(strlit "MptErr"))YaKg YaKh).
Qed.
Definition Y31:=1+(2+(2+(2+(1+((5+(Yat0+10))+10))))).
Lemma Yat2(s:state 64 F) :mapped s ->YZ s ->Ybq s(Yh guestFn__decode_witness_node)Y31.
Proof.
intros M A. unfold Y31.
cbn[Yh guestFn__decode_witness_node body].
match goal with|- Ybq _(DecCall ?key ?sh ?f ?args ?q)_=>refine(YaKk key sh f args q 2(2+(2+(1+((5+(Yat0+10))+10))))s(@YZ F)_ _ _)end;[exact M| |].
- intros ps p ret ls L.
assert(D:FLOOKUP Yi(strlit "scratch_mark")=Some([], (Yh guestFn_scratch_mark,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _<- _;cbn zeta;split.
+intros r t k;exact(YdY(YaI Y39)Y8B(Yh guestFn_scratch_mark)2 eq_refl(set_locals ls(dec_clock s))r t k M).
+intros v u E;rewrite evaluate_eqn in E;cbn[Yh guestFn_scratch_mark body evaluate_body]in E.
destruct(eval _ _);[destruct(_<=?_)|];injection E as _<-;exact A.
- intros u ls Mu(hp&fp&sp&P&O)r t k E ok W.
refine(Ypt _ _ _ _ _ _ _ _ _ _ E ok W);intros e V z o h U G H.
refine(Ypt _ _ _ _ _ _ _ _ _ _ U G H);intros nd V' z' o' j Z G' J.
lazymatch type of Z with evaluate(Seq ?p ?q,?entry)=_=>eapply(YGO p q(5+(Yat0+10))10 entry)end;[exact Mu| | |exact Z|exact G'|exact J].
+apply YaKe;[exact Mu| |].
*intros ps p sh ls' L.
assert(D:FLOOKUP Yi(strlit "_decode_witness_node_mpt")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],(Yh guestFn__decode_witness_node_mpt,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _<- _. match goal with|- Ybq ?entry _ _=>exact(Yat1 entry hp fp sp Mu P O)end.
*apply(YdY(YaI Y39)Y8B(YaKf(strlit "RlpErr"))10);vm_compute;reflexivity.
+apply(YdY(YaI Y39)Y8B release_return 10);vm_compute;reflexivity.
Qed.
End Decoder.
End Qa5X.
Module Qa5Y.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qa5W Qa5X Qsy Qa3I QAE Qbx Qa8 Qa0X QbT QT QN.
Open Scope N_scope.
Local Opaque Yi.
Definition Yat3(f:mlstring):=match FLOOKUP Yi f with Some(_,(p,_))=>Some p|None=>None end.
Lemma Yat4 {F} f p n:Yat3 f=Some p ->@Y3M F p n ->@YafX F f n.
Proof. intros Fn Price ps body sh D;unfold Yat3 in Fn;rewrite D in Fn;injection Fn as ->;exact Price. Qed.
Definition Yat5 ordinary price:=ordered_quote ordinary(Yafm ordinary(strlit "_decode_witness_node")price)lookup_effects(Bind(Sequence Plain(Bind(Sequence Plain LastBind)))) (Yh guestFn_decode_witness_to_mpt).
Definition Yat6 ordinary price:=ordered_quote ordinary(Yafm ordinary(strlit "decode_witness_to_mpt")price)lookup_effects(Bind(Sequence Plain LastBind)) (drop_declarations storage_body).
Definition Yat7 ordinary price:=ordered_quote ordinary(Yafm ordinary(strlit "ws_storage_trie")price)YagP(Bind(Bind(Sequence Plain LastBind))) (Yh guestFn_ws_get_storage).
Import Q3V QxO.
Definition Yat8:=map strlit["decode_account_from_leaf";"ws_get_account_optional";"ws_storage_root_of";
"get_pre_state_account_optional";"get_pre_tx_account";"idx_start_account"].
Definition Yat9:=fold_left YamK Yat8 Yass.
Lemma YatA {F}:@Ydq F(YaI Yat9).
Proof.
apply(YaiN YamK(fun m=>@Ydq F(YaI m))Yat8); [intros;apply YamL;assumption|intros;assumption|apply Yast].
Qed.
Definition YatB:=let ordinary:=YaI Yat9 in match Yat5 ordinary(Y31 Yasy)with|Some public=>match Yat6 ordinary public with|Some inner=>match Yat7 ordinary(declaration_work storage_body inner)with|Some rd=>Some(public,inner,rd)|None=>None end|None=>None end|None=>None end.
Local Opaque Yat9 Yass YaI declaration_work Y31 Yasy.
Theorem YatC {F} pub inner rd:YatB=Some(pub,inner,rd) -> @Y3M F(Yh guestFn_ws_get_storage)rd.
Proof.
unfold YatB.
destruct(Yat5 _ _)as[a|]eqn:Pub;[|discriminate].
destruct(Yat6 _ _)as[b|]eqn:Storage;[|discriminate].
destruct(Yat7 _ _)as[c|]eqn:Read;[|discriminate];intros[= <- <- <-].
assert(Node:@YafX F(strlit "_decode_witness_node") (Y31 Yasy)).
{ apply(Yat4 _(Yh guestFn__decode_witness_node));[vm_compute;reflexivity|].
exact(@Yat2 F Yasy(@Yasz F)). }
assert(Public:@YafX F(strlit "decode_witness_to_mpt")a).
{ apply(Yat4 _(Yh guestFn_decode_witness_to_mpt));[vm_compute;reflexivity|].
exact(Yaff _ _ _(@YatA F) (Yafn _ _ _(@YatA F)Node)YafW _ _ _ Pub). }
assert(Trie:@YafX F(strlit "ws_storage_trie") (declaration_work storage_body b)).
{ apply(Yat4 _ storage_body);[vm_compute;reflexivity|];apply Yafl.
exact(Yaff _ _ _(@YatA F) (Yafn _ _ _(@YatA F)Public)YafW _ _ _ Storage). }
exact(Yaff _ _ _(@YatA F) (Yafn _ _ _(@YatA F)Trie)YagQ _ _ _ Read).
Qed.
End Qa5Y.
Module Qa5Z.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbM QT QN.
Open Scope N_scope.
Import Ast.
Import Qsy.
Local Opaque Yi.
Import Qa3K QBJ.
Definition YatD:=19906518464874900118980764669613737840758.
Lemma YatE:YagZ "ws_get_storage" 0 guestFn_get_pre_tx_storage=Some YatD.
Proof. vm_compute;reflexivity. Qed.
Definition YatF:=YatD+YagS.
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
Import QbM QT QN.
Open Scope N_scope.
Import Ast.
Import Qbq Qk7 Qbx Qsy.
Local Opaque Yi.
Import QBJ Qa5Z.
Definition YatG:=YrI(YrI YagX(strlit "st_le32")) (strlit "st_le64").
Definition YatH:=YagV(YaI(affine_prices 2))YatG(strlit "get_pre_tx_storage")0(Yh guestFn_idx_start_storage).
Definition YatI:=19906518464874900118187554684646653322836.
Example checked_index_quote:YatH=Some YatI.
Proof. vm_compute;reflexivity. Qed.
Lemma YatJ {F} : @YRi F YatG.
Proof. apply YaD5,YaD5,YagY. Qed.
Definition YatK:=YatI+YatF.
End Qa5a.
Module Qa5b.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import Ast.
Import Qa5Y Qa5a Qa5Z QBJ Qsy Qk7 Qbx QT QN.
Open Scope N_scope.
Definition YatL:=66731173110567081228068151496003115873348566579585942645787.
Example checked_storage_path:YatB=Some(66731156260092894739068376101697575665986768045668094570380,66731156260092894758974894566572475784174322715011108590394,YatL).
Proof. vm_compute;reflexivity. Qed.
Local Opaque YatL Yi affine_prices YagV YaI.
Lemma YatM {F}:@YafX F(strlit "ws_get_storage")YatL.
Proof.
apply(Yat4 _(Yh guestFn_ws_get_storage));[vm_compute;reflexivity|].
exact(@YatC F _ _ _ checked_storage_path).
Qed.
Definition YatN:=YatI+(YatD+YatL).
Lemma YatO {F}:@YafX F(strlit "idx_start_storage")YatN.
Proof.
assert(Pre:@YafX F(strlit "get_pre_tx_storage") (YatD+YatL)).
{ apply(Yat4 _(Yh guestFn_get_pre_tx_storage));[vm_compute;reflexivity|].
exact(Yagf _ _ _ _(@YatM F)YatE). }
apply(Yat4 _(Yh guestFn_idx_start_storage));[vm_compute;reflexivity|].
apply(YagW _ _ _ _(YSt 2)YatJ Pre).
exact(Yagb _ _ _ _ _ checked_index_quote _).
Qed.
End Qa5b.
Module Qa5c.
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
Import Qa2k Q8F QU QhC QJP QaN Qbn QQ QT QcQ Qfj QaC Qe4 Qa8 Qao.
Open Scope N_scope.
Definition YatP {F} base key scale off b:=forall(s u:state 64 F),mapped s ->evaluate(b,s)=(None,u) ->exists p i,Ya s base p/\ Ya s key i/\ sourceBase<=w2n(Yg1 p i scale+n2w off)%w<heapEnd.
Lemma YatQ {F} base key scale off g b price:0<scale<=32 -> (forall(s:state 64 F)v,eval s g=Some(ValWord v) ->v<>n2w 0 ->exists i,Ya s key i) ->framed base b=true -> @acts F key b(fun w=>(w+n2w 1)%w) -> @YatP F base key scale off b -> @Yb1 F YA b price ->let loop:=While g b in @Yb1 F YA loop(YA loop+(YA loop+price)*Yko scale).
Proof.
intros Range Guard Frame Step Probe Price loop s r t k M E Good W.
set(rank:=fun st:state 64 F=>1+match eval st(indexed_address base key scale)with|Some(Val(Word w))=>Yye(w+n2w off)%w scale|_=>0 end).
assert(K:k<=YA loop+(YA loop+price)*rank s).
{ eapply(Yos YA g b(fun st n=>mapped st/\ n=rank st)price); [|split;[exact M|reflexivity]|exact E|exact Good|exact W].
intros st j v res u[Map ->]G nz fuel Run Ok;split;[intros h H;exact(Price(dec_clock st)res u h Map Run Ok H)|].
destruct res as[res|];[destruct res|];try solve[unfold rank;lia].
- exfalso;destruct(Guard st v G nz)as(i&I);pose proof(Step(dec_clock st)i I)as No;rewrite Run in No;exact No.
- destruct(Probe(dec_clock st)u Map Run)as(p&i&P&I&Bounds).
pose proof(Step(dec_clock st)i I)as Inc;rewrite Run in Inc.
assert(Pu:Ya u base p)by(unfold Ya;rewrite(Ybg _ _ Frame _ _ _ Run Logic.I);exact P).
exists(rank u);split;[|split;[exact(YI _ _ _ _ Run Map)|reflexivity]].
unfold rank;rewrite(Yvy u _ _ _ _ scale Pu Inc),(Yvy st _ _ _ _ scale P I),Ya9f.
change(1+Yye((Yg1 p i scale+n2w(1*scale))+n2w off)%w scale<1+Yye(Yg1 p i scale+n2w off)%w scale).
rewrite N.mul_1_l,<-WORD_ADD_ASSOC,(WORD_ADD_COMM(n2w scale)),WORD_ADD_ASSOC.
apply N.add_lt_mono_l,Ya26;assumption. }
eapply N.le_trans;[exact K|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold rank,Yko;destruct(eval s _)as[[[w]| | ]|];try lia;unfold Yye.
apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.
Import Qf0 Qa3 FrameIterationWork QdH.
Definition YatR:=snd(YaVe guestFn_encode_logs).
Definition YatS:=snd(YaVe guestFn_tx_put_access_list).
Lemma YatT {F}:@YatP F(strlit "p") (strlit "i")8 0 YatR.
Proof.
intros s u M E;destruct(Ya9e YatR(indexed_address(strlit "p") (strlit "i")8)false _ _ _ eq_refl E(or_introl eq_refl))as(v&V).
destruct(Ya7I _ _ s _(proj2 M)V)as(w&A&B).
destruct(Ya7G _ _ _ _ _ A)as(p&i&P&I&Eq);injection Eq as ->.
exists p,i;rewrite(proj1 WORD_ADD_0);auto.
Qed.
Lemma YatU {F}:@YatP F(strlit "recs") (strlit "i")24 16 YatS.
Proof.
intros s u M E;destruct(Yd3 _ _ _ _ _ _ E)as(rec&t&A&Tail&_).
destruct(Ya7G s(strlit "recs") (strlit "i")24 _ A)as(p&i&P&I& ->).
destruct(Yd3 _ _ _ _ _ _ Tail)as(v&z&V&_).
set(entry:=set_var(strlit "rec")(ValWord(Yg1 p i 24))s)in*.
assert(Rec:Ya entry(strlit "rec") (Yg1 p i 24))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ya7I false(increment(strlit "rec")(n2w 16))entry v(proj2 M)V)as(w&Addr&Bounds).
rewrite(Ybj entry _ _(n2w 16)Rec)in Addr;injection Addr as<-;exists p,i;auto.
Qed.
Lemma YatV {F}:@acts F(strlit "i")YatR(fun w=>(w+n2w 1)%w).
Proof. unfold YatR;cbn[YaVe first_loop Yh guestFn_encode_logs body snd];counter_tail. Qed.
Lemma YatW {F}:@acts F(strlit "i")YatS(fun w=>(w+n2w 1)%w).
Proof. unfold YatS;cbn[YaVe first_loop Yh guestFn_tx_put_access_list body snd];counter_tail. Qed.
Definition YatX scale c(g:exp 64)b:=option_map(fun n=>(YA(While g b)+n)*Yko scale) (Ym4 c 1 b).
Definition YatY scale c:=normal_quote_using(YatX scale c)c.
Lemma YatZ {F} name key scale off g b c: @Ydq F c ->0<scale<=32 -> (forall(s:state 64 F)v,eval s g=Some(ValWord v) ->v<>n2w 0 ->exists i,Ya s key i) ->framed name b=true -> @acts F key b(fun w=>(w+n2w 1)%w) -> @YatP F name key scale off b -> @loop_obligations(YatX scale c)F(While g b).
Proof.
intros Env R G Fr Step Probe extra Q;unfold YatX in Q.
destruct(Ym4 c 1 b)as[n|]eqn:L;[|discriminate Q].
injection Q as<-;exact(YatQ _ _ _ _ _ _ _ R G Fr Step Probe(YaIV _ 1 Env _ _ L)).
Qed.
Lemma Yata {F} c n: @Ydq F c ->YatY 24 c(Yh guestFn_tx_put_access_list)=Some n -> @Yb1 F YA(Yh guestFn_tx_put_access_list)n.
Proof.
intros Env Q;refine(YCj _ _ Env _ _ _ Q).
unfold Yh;cbn[guestFn_tx_put_access_list body loop_obligations];repeat split.
apply(YatZ(strlit "recs") (strlit "i")24 16 _ YatS c Env); [split;reflexivity||discriminate| |reflexivity|apply YatW|apply YatU].
intros s v G NZ;destruct(lower_true _ _ _ _ G NZ)as(i&limit&I&_);exists i;exact I.
Qed.
Lemma Yatb {F} c n: @Ydq F c ->YatY 8 c(Yh guestFn_encode_logs)=Some n -> @Yb1 F YA(Yh guestFn_encode_logs)n.
Proof.
intros Env Q;refine(YCj _ _ Env _ _ _ Q).
unfold Yh;cbn[guestFn_encode_logs body loop_obligations];repeat split.
apply(YatZ(strlit "p") (strlit "i")8 0 _ YatR c Env); [split;reflexivity||discriminate| |reflexivity|apply YatV|apply YatT].
intros s v G NZ;destruct(Ya0T _ _ _ _ G NZ)as(i&I&_);exists i;exact I.
Qed.
End Qa5c.
Module Qa5d.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qa5c Qk7 Qbx QbA Qa8 Qpk Qbq QN QT Qao Qbn.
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
Definition Yatd:=fold_left YvT Yatc(affine_prices 1).
Definition Yate(table:YoP)f d width:=match YatY width(YaI table) (Yh d)with|Some n=>table|+ (strlit f,n)|None=>table end.
Definition log_table:=Yate Yatd "encode_logs" guestFn_encode_logs 8.
Definition Yatf:=Yate log_table
"tx_put_access_list" guestFn_tx_put_access_list 24.
Definition Yatg:=map strlit["encode_receipt";"tx_encode_generic";"encode_transaction"].
Definition Yath:=fold_left YvT Yatg Yatf.
Lemma Yati {F}:@Ydq F(YaI Yatd).
Proof. apply(Yp4 YvT(fun m=>@Ydq F(YaI m)) (@YLU F)),YSt. Qed.
Lemma Yatj {F} table f d width ps sh: @Ydq F(YaI table) ->FLOOKUP Yi(strlit f)=Some(ps,(Yh d,sh)) -> (forall n,YatY width(YaI table) (Yh d)=Some n -> @Yb1 F YA(Yh d)n) -> @Ydq F(YaI(Yate table f d width)).
Proof.
intros Env Decl Bound;unfold Yate;destruct(YatY _ _ _)as[n|]eqn:Price;[|exact Env].
exact(YlX _ _ _ _ _ _ Env Decl(Bound n eq_refl)).
Qed.
Definition log_decl:FLOOKUP Yi(strlit "encode_logs")=Some([(strlit "dst",One);(strlit "logs",One)],(Yh guestFn_encode_logs,One)).
Proof. vm_compute;reflexivity. Qed.
Definition access_decl:FLOOKUP Yi(strlit "tx_put_access_list")=Some([(strlit "dst",One);(strlit "recs",One);(strlit "n",One)],(Yh guestFn_tx_put_access_list,One)).
Proof. vm_compute;reflexivity. Qed.
Definition Yatk {F}:@Ydq F(YaI log_table):= @Yatj F Yatd "encode_logs" guestFn_encode_logs 8 _ _(@Yati F)log_decl(fun n=>Yatb _ n(@Yati F)).
Definition Yatl {F}:@Ydq F(YaI Yatf):= @Yatj F log_table "tx_put_access_list" guestFn_tx_put_access_list 24 _ _(@Yatk F)access_decl(fun n=>Yata _ n(@Yatk F)).
Definition Yatm {F}:@Ydq F(YaI Yath):=Yp4 YvT(fun m=>@Ydq F(YaI m)) (@YLU F)Yatg Yatf(@Yatl F).
Definition receipt_price:=370039900350725829074299542736655584117228283399293201755731620083791.
Definition Yatn:=8379371279692469871749504969089240480138718271064.
Example reflected_encoding_prices:(let m:=Yath in map(YaI m) (map strlit["encode_receipt";"encode_transaction"]))=[Some receipt_price;Some Yatn].
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yath YaI.
Lemma receipt_budget {F}:@Yb1 F YA(Yh guestFn_encode_receipt)receipt_price.
Proof.
eapply(@Yatm F(strlit "encode_receipt") [(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)]_(Comb[One;One])receipt_price);[vm_compute;reflexivity|].
exact(f_equal(fun xs=>List.hd None xs)reflected_encoding_prices).
Qed.
End Qa5d.
Module QTS.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qk7 Qbx Qa8 Qbq QT QN.
Open Scope N_scope.
Import Qe4 Qa5a QJ.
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
Definition builder_table:=fold_left YvT Yato(affine_prices 2).
Definition Yatp f:=if decide(f=strlit "idx_start_storage")then Some YatK else YaI builder_table f.
Definition Yatq:=Ym4 Yatp 2(Yh guestFn_update_builder_from_tx).
Import panSem.
Import Qsy.
Definition builder_work:=13466609398749234128129069229985577902073243865605993752136188641582344820794635952624760536883848892487390.
Example checked_builder_work:Yatq=Some builder_work.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi Ym4 YaI builder_table builder_work YatK.
Definition Yatr {F}:@Ydq F(YaI builder_table):=Yp4 YvT(fun m=>@Ydq F(YaI m)) (@YLU F)Yato(affine_prices 2) (@YSt F 2).
End QTS.
Module Qfk.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbl QY QaM QJ QRq Qa5 Qbb QT QN Qao Qay QbM Qf0 QcL Qd1 QQ.
Open Scope N_scope.
Definition merge_call:prog 64:=Call(Some(None,None)) (strlit "incorporate_tx_into_block") [].
Definition Yid:=Yh guestFn_incorporate_tx_into_block.
Definition merge_mark(p:prog 64):=match p with Seq(Call _ f _)_=>bool_decide(f=strlit "incorporate_tx_into_block")|_=>false end.
Definition YEk:=match prefix_target merge_mark[]Yao5 with Some(Seq _ b)=>b|_=>Skip end.
Definition Yats:=before_mark merge_mark Yao5.
Example Yatt:prefix_target merge_mark[]Yao5=Some(Seq merge_call YEk).
Proof. reflexivity. Qed.
Definition Yatu {F} (settlement entry:state 64 F):=reached Yao5 settlement Yid entry/\ exists caller,caller_path merge_mark(Seq merge_call YEk)caller Yao5 settlement/\ globals entry=globals caller.
Lemma Yatv {F} (s t:state 64 F)k:mapped s ->evaluate(merge_call,s)=(None,t) ->source_work YA merge_call s=Some k ->exists(entry z:state 64 F)ret j,mapped entry/\ evaluate(Yid,entry)=(Some(panSem.Return ret),z) /\ source_work YA Yid entry=Some j/\ globals entry=globals s/\ reached merge_call s Yid entry/\ k=1+j.
Proof.
intros M E W;assert(Fn:FLOOKUP Yi(strlit "incorporate_tx_into_block")=Some([],(Yid,One)))by(vm_compute;reflexivity).
unfold merge_call in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W;cbn[extra.OPT_MMAP]in W.
unfold lookup_code in E,W;rewrite(proj1 M),Fn in E,W;cbn[list.ALL_DISTINCT list.ZIP list.LENGTH List.map fst snd]in E,W.
lazymatch type of E with context[bool_decide ?P]=>assert(Ok:bool_decide P=true)by(apply bool_decide_spec;constructor);rewrite Ok in E,W end;cbn[andb]in E,W.
destruct(clock s=?0)eqn:Clock;[discriminate E|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?entry)]=>set(start:=entry)in*end.
destruct(evaluate(Yid,start))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(Yaz YA Yid start)as(j&J);rewrite J in W.
assert(Enter:entry_call s(strlit "incorporate_tx_into_block") []Yid FEMPTY One).
{ exists[];split;[reflexivity|split;[unfold lookup_code;rewrite(proj1 M),Fn;cbn[list.ALL_DISTINCT list.ZIP list.LENGTH List.map fst snd];rewrite Ok;reflexivity|apply N.eqb_neq,Clock]]. }
assert(R:reached merge_call s Yid start)by(eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Enter)]).
exists start,z,v,j;split;[exact M|];split;[exact B|];split;[exact J|];split;[reflexivity|];split;[exact R|];injection W as<-;change(1+(j+0)=1+j);lia.
Qed.
Theorem transaction_merge_work {F} (s t:state 64 F)ret k:mapped s ->evaluate(Yao5,s)=(Some(panSem.Return ret),t) ->source_work YA Yao5 s=Some k ->exists(cut entry done_ tail last:state 64 F)result pre merge post,evaluate(Yats,s)=(None,cut) /\ source_work YA Yats s=Some pre/\ mapped entry/\ evaluate(Yid,entry)=(Some(panSem.Return result),done_) /\ source_work YA Yid entry=Some merge/\ mapped tail/\ evaluate(YEk,tail)=(Some(panSem.Return ret),last) /\ source_work YA YEk tail=Some post/\ Yatu s entry/\ k=pre+1+merge+post.
Proof.
intros M Run W;destruct(Yhh _ _ _ _ Yatt _ _ _ _ _(reached_root _ s)Run)as(caller&last&Path&R&_&E).
destruct(Yaz YA(Seq merge_call YEk)caller)as(suffix&S).
destruct(YaoY _ _ _ _ _ Path k suffix W S)as(cut&pre&Cut&Pre&Sum).
assert(Mc:mapped caller)by(split;[rewrite(YlT _ _ _ _ R);exact(proj1 M)|rewrite(YbH _ _ _ _ R);exact(proj2 M)]).
destruct(YaaS merge_call YEk caller last ret suffix(fun a b v Run=>YiM merge_call eq_refl a b _ Run)E S)as(tail&j&h&Call&J&End&H&Eq).
destruct(Yatv _ _ _ Mc Call J)as(entry&z&result&m&Me&B&Cost&Gl&RM& ->).
assert(Origin:Yatu s entry)by(split;[eapply QY.reached_trans;[eapply reached_child;[exact R|apply seq_left_run]|exact RM]|exists caller;auto]).
exists cut,entry,z,tail,last,result,pre,m,h;repeat first[assumption|exact(YI _ _ _ _ Call Mc)|split];lia.
Qed.
End Qfk.
Module Q6e.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qa5d Qa2j Qk7 Qbx Qa8 QbA Qbq QT.
Open Scope N_scope.
Definition Yatw:=261336857795280741362244793799120674793211.
Definition Yatx:=Yath|+ (strlit "secp256k1_recover",Yatw).
Definition Yaty:=map strlit["tx_signing_hash_mode";"signing_hash_pre155";"signing_hash_155";"signing_hash_2930";
"signing_hash_1559";"signing_hash_4844";"signing_hash_7702";"signature_recovery_parameters";"recover_transaction_public_key";
"sender_address_from_public_key";"recover_sender_with_chain_id"].
Definition Yatz:=fold_left YvT Yaty Yatx.
Example recovery_lookup:YaI YaVc(strlit "secp256k1_recover")=Some Yatw.
Proof. vm_compute;reflexivity. Qed.
Lemma Yau0 {F} (m donor:YoP)key value: @Ydq F(YaI m) -> @Ydq F(YaI donor) ->YaI donor key=Some value -> @Ydq F(YaI(m|+ (key,value))).
Proof.
intros M D V f ps p sh n Decl Q;unfold YaI in Q;rewrite FLOOKUP_UPDATE in Q.
destruct(decide _)as[->|];[injection Q as<-;exact(D _ _ _ _ _ Decl V)|exact(M _ _ _ _ _ Decl Q)].
Qed.
Definition Yau1 {F}:@Ydq F(YaI Yatx):= @Yau0 F Yath YaVc(strlit "secp256k1_recover")Yatw(@Yatm F) (@YaVd F)recovery_lookup.
Definition Yau2 {F}:@Ydq F(YaI Yatz):=Yp4 YvT(fun m=>@Ydq F(YaI m)) (@YLU F)Yaty Yatx(@Yau1 F).
End Q6e.
Module Q5f.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qfk Q6e QSF Qbx Qa8 QbA Qak QRq QbY QQ Qao Qay QT QJ.
Open Scope N_scope.
Definition Yau3(first second:YoP)f:=match YaI first f with|Some n=>Some n|None=>YaI second f end.
Definition Yau4:=28116707968251753412722821994031952502502221301507882013254952.
Definition settle_price:=105255009181132128823045249672994747969344837156524801492451429387648609943807322.
Definition Yau5:=Yau4+settle_price+32.
Lemma Yau6 {F} a b:@Ydq F(YaI a) -> @Ydq F(YaI b) -> @Ydq F(Yau3 a b).
Proof. intros A B f ps p sh n D Q;unfold Yau3 in Q;destruct(YaI a f)eqn:L; [injection Q as<-;exact(A _ _ _ _ _ D L)|exact(B _ _ _ _ _ D Q)]. Qed.
Local Opaque Yatz Y3p YaI.
Definition Yau7 {F}:=@Yau6 F _ _(@Yau2 F) (@YaOQ F).
Import QU QZ.
Definition Yau8 {F} (s:state 64 F) (message merge:N):Prop:=exists(entry done_ settlement combine final:state 64 F)out gas left bank result,reached Yae s(Yh guestFn_process_message_call)entry/\ mapped entry/\ evaluate(Yh guestFn_process_message_call,entry)=(Some(panSem.Return(ValWord out)),done_) /\ source_work YA(Yh guestFn_process_message_call)entry=Some message/\ Ya settlement(strlit "gas")gas/\ Yl done_ out 0=panSem.Word left/\ Yl done_ out 56=panSem.Word bank/\ eval settlement Yao3=Some(ValWord(gas-left-bank)%w) /\ reached Yae s Yao5 settlement/\ globals settlement=globals done_/\ Yatu settlement combine/\ mapped settlement/\ mapped combine/\ evaluate(Yid,combine)=(Some(panSem.Return result),final) /\ source_work YA Yid combine=Some merge.
Definition Yau9 {F} message merge:=exists s:state 64 F,Yau8 s message merge.
End Q5f.
Module Qa5e.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbM QT QN QQ.
Open Scope N_scope.
Import Qar.
Import Ast.
Import Qbq Qsy.
Local Opaque Yi.
Import QJ.
Lemma YauA {F} allow p(s:state 64 F)q u: @YRi F allow ->arena_check allow p=true ->mapped s ->YZ s ->child_run p s q u ->YZ u.
Proof.
intros Env Check M A Child;destruct Child;try exact A.
- cbn[arena_check]in Check;apply Bool.andb_true_iff in Check as[Left Right].
eapply(YwS _ Env _ Left);[exact M|exact A|eassumption|exact I].
- cbn[arena_check]in Check. eapply(YwS _ Env _ Check(dec_clock s));[exact M|exact A|eassumption|].
destruct H3 as[->| ->];exact I.
- destruct dst as[[kind name]|];discriminate Check.
- cbn[arena_check]in Check;apply Bool.andb_true_iff in Check as[Head Tail].
destruct H as(vs&Args&Lookup&Clock);rewrite(proj1 M)in Lookup.
exact(Env _ Head _ _ _ _ Lookup(dec_clock s)u val M A H0).
Qed.
End Qa5e.
Module Qa5f.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbM Qao QT QN Qkn.
Open Scope N_scope.
Import Qar Qa8.
Import Ast.
Import Qbq Qsy.
Local Opaque Yi.
Import QJ Quq Qa5e Qe4.
Section OrderedCounter.
Context {F:Type}.
Variable allow:mlstring->bool.
Hypothesis effects:@YRi F allow.
Definition ordered_entry(_:prog 64) (s:state 64 F) :=YZ s.
Lemma YauB(valid:prog 64->state 64 F->Prop)loop(loops:forall g b,arena_check allow b=true ->forall extra,loop g b=Some extra ->YDP valid(While g b) (YA(While g b)+extra)):forall p,arena_check allow p=true ->context_checks valid(arena_check allow)loop p.
Proof.
fix IH 1;intros p Safe;destruct p;split;try exact Safe;cbn[arena_check]in Safe;try exact I;try solve[apply IH,Safe|apply Bool.andb_true_iff in Safe as[L R];split;apply IH;assumption|apply Bool.andb_true_iff in Safe as[L R];apply IH,R|apply loops,Safe].
destruct o as[[dst[[tag[key h]]|]]|];try exact I;destruct dst as[[kind slot]|];discriminate Safe.
Qed.
Lemma YauC callee d:YaMu ordered_entry callee ->forall p n,arena_check allow p=true ->Ym4 callee d p=Some n -> @Y3M F p n.
Proof.
intros env;induction d as[|d IH];intros p n Safe Q s M A r t k E ok W.
all:eapply(@YaMx F ordered_entry(arena_check allow)_ _ _ env p n _ Q s r t k A M E ok W).
Unshelve.
all:try exact(fun p s q u=>@YauA F allow p s q u effects).
all:apply YauB;[|exact Safe].
- intros g b H extra Price st res u j _ Map Run Good Work.
exact(YaEA _ _ _ _ st j Price(proj1 Map)Work).
- intros g b H extra Price;cbn[counted_loop_extra]in Price.
destruct(normal_quote_using _ _ b)as[v|]eqn:B in Price;[|discriminate].
eapply(YaqC ordered_entry);[|exact Price|].
+intros st q u Map Order Step;exact(@YauA F allow(While g b)st q u effects H Map Order Step).
+intros st res u j Order Map;exact(IH _ _ H B st Map Order res u j).
Qed.
End OrderedCounter.
End Qa5f.
Module Qni.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import QU Qdo QQ Qa8 Qao.
Open Scope N_scope.
Import QJ.
Import string.
Import mlstring.
Definition scan_keys(g:exp 64) :=match g with|Cmp Less(Var Local i) (Var Local upper)=>Some(i,upper) |_=>None end.
Fixpoint scan_extra(limit:mlstring->mlstring->option N)callee depth g b:option N:=match depth with|O=>None|S d=>match scan_keys g,normal_quote_using(scan_extra limit callee d)callee b with|Some(i,upper),Some n=>match limit i upper,nested_stride i b with|Some cap,Some 1=>if cap<? dimword 64 then Some((YA(While g b)+n)*cap)else None|_,_=>None end|_,_=>None end end.
Definition scan_quote limit callee depth:=normal_quote_using(scan_extra limit callee depth)callee.
Definition YauD {F} (valid:prog 64->state 64 F->Prop)limit g b:=forall i upper cap,scan_keys g=Some(i,upper) ->limit i upper=Some cap ->forall s v,mapped s ->valid(While g b)s ->eval s g=Some(ValWord v) ->v<>n2w 0 ->exists w,Ya s i w/\ w2n w<cap.
Import Qar.
Definition YPZ {F} root(start:state 64 F)p s:=reached root start p s/\ YZ s.
Fixpoint program_ranges {F} (valid:prog 64 ->state 64 F ->Prop)limit(p:prog 64) :Prop:=match p with|While g b=>YauD valid limit g b/\ program_ranges valid limit b|Seq a b|If _ a b=>program_ranges valid limit a/\ program_ranges valid limit b|Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>program_ranges valid limit b|_=>True end.
End Qni.
Module Qa5g.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qbq QT.
Open Scope N_scope.
Import QJ Qa3L QJD QTS.
Definition YXe:=fold_left Yag5(Yato++map strlit["get_pre_tx_storage";"idx_start_storage";"update_builder_from_tx";
"htab_union_into";"merge_tx_into_block"])Yagk.
Lemma YauE {F} : @YRi F YXe.
Proof. exact(@Yag7 F _ _(@Yagl F)). Qed.
Example incorporation_arena_checks: (arena_check YXe(Yh guestFn_update_builder_from_tx),arena_check YXe(Yh guestFn_incorporate_tx_into_block))=(true,true).
Proof. vm_compute;reflexivity. Qed.
End Qa5g.
Module QKR.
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
Import QdH QaP QdQ Qab QeQ QbM Qr7 Qap Qbe QgI Qa7 Qum Qfj.
Import Parameters SourceSemantics.
Definition YDs stride:= (2952790016-2701131776-88)/(stride+40)-1.
Lemma YauF {F} (s:state 64 F)tab keys nodes order pos size stride cap:mapped s ->YdN s tab keys nodes order pos size stride cap ->cap<=YDs stride/\ w2n pos<=YDs stride.
Proof.
intros(_&Dom) ((A&B&C) &D&E&Pos&_& (Valid&_) &_).
rewrite(proj1 WORD_ADD_0),Dom in Valid;destruct(YDy _ Valid)as[Low _].
change(2701131776<=w2n tab)in Low;change(w2n order+(cap+1)*8<=2952790016)in C.
assert(Fits:(cap+1)*(stride+40)<=2952790016-2701131776-88)by nia.
assert(Q:cap+1<=(2952790016-2701131776-88)/(stride+40)).
{ apply N.div_le_lower_bound;[lia|rewrite N.mul_comm;exact Fits]. }
unfold YDs;lia.
Qed.
End QKR.
Module QO3.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbM QT QN.
Open Scope N_scope.
Import Ast.
Import Qbq Qbx Qsy.
Local Opaque Yi.
Import Qni QTS.
Definition YauG(outer inner:N)i upper:=if decide((i,upper)=(strlit "i",strlit "cap"))then Some outer else if decide((i,upper)=(strlit "j",strlit "icap"))then Some inner else None.
Definition YauH outer inner:=scan_quote(YauG outer inner)Yatp 2(Yh guestFn_update_builder_from_tx).
Import Qa5g Qa5a QJ.
Local Opaque scan_quote program_ranges Yi builder_table YaI YatK arena_check YXe.
Definition YauI:=543911243972329305311567121819378407443896819840524141007344080031659094824853110.
End QO3.
Module Q5g.
Import Base.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qa5b Qa5Y QTS Q5f QJ Qsy QT.
Open Scope N_scope.
Definition YauJ:=Yau3 Yat9 builder_table.
Definition YauK:=Qa3I.Yafm YauJ(strlit "idx_start_storage")YatN.
Local Opaque Yat9 builder_table YatN.
Definition YauL:=293486803080831472088749006331653570459802966806224825713756573228073000.
End Q5g.
Module QPr.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qk7 Qbx Qa8 Qao Qbn Qbq QT.
Open Scope N_scope.
Import Qe4.
Definition merge_helpers:=map strlit["htab_new";"htab_item";"htab_union_into"].
Definition YauM:=fold_left YvT merge_helpers(affine_prices 2).
Definition YauN:=Ym4(YaI YauM)2(Yh guestFn_merge_tx_into_block).
Definition YauO:=6773837220382997435376652345478208597461006057695486526214165273378887374388769.
Example block_merge_quote:YauN=Some YauO.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YauM affine_prices YvT YaI Ym4.
Definition YauP {F}:@Ydq F(YaI YauM):=Yp4 YvT(fun m=>@Ydq F(YaI m)) (@YLU F)merge_helpers(affine_prices 2) (@YSt F 2).
Theorem YauQ {F}:@Yb1 F YA(Yh guestFn_merge_tx_into_block)YauO.
Proof. exact(@YaIV F(YaI YauM)2(@YauP F) (Yh guestFn_merge_tx_into_block)YauO block_merge_quote). Qed.
End QPr.
Module Q6j.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmN QT QJ Qsx.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qhj QbY Qem Q5g QPr.
Definition YauR:=6+YauL+YauO.
End Q6j.
Module QjE.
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
Import QT Qa8 QN Qbx QbM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QxO.
Import list.
Import QJ Qe4 Qsx QoT Qhj Qem Qm3 Qeo Qzm QVi.
Definition YauS:=List.map strlit["lst_new";"bal_ensure_account";"add_storage_read";"add_touched_account";"htab_keys";"u256_from_be";"bal_sort_gt"].
Definition YauT:=fold_left YQm YauS YasA.
Definition Yuq f:=match YaI YauT f with Some n=>Some n|None=>Yasc f end.
Definition YauU(sort:N)f:=if bool_decide(f=strlit "sort_elems")then Some sort else Yuq f.
Definition YauV sort:=Yda(YauU sort)(Yh guestFn_sorted_keys32).
Definition YauW sort f:=if bool_decide(f=strlit "sorted_keys32")then YauV sort else YauU sort f.
Definition YauX sort:=YasU(YauW sort)2(Yh guestFn_bal_encode_account).
Definition YauY sort f:=if bool_decide(f=strlit "bal_encode_account")then YauX sort else YauW sort f.
Definition YauZ sort:=YasU(YauY sort)2(Yh guestFn_build_block_access_list_rlp).
Import Qpk.
Local Opaque YasA Yasc.
Lemma Yaua {F}:@Ydq F(YaI YauT).
Proof.
unfold YauT;refine(YaiN YQm(fun m=>@Ydq F(YaI m))YauS _ YauS YasA(fun b H=>H)YasH).
intros m f Env _;unfold YQm;destruct(FLOOKUP Yi f)as[[ps[b sh]]|]eqn:D;[|exact Env].
destruct(Ym4 _ _ _)as[j|]eqn:Q;[|exact Env].
exact(YlX m f ps b sh j Env D(YaIV _ 2 Env b j Q)).
Qed.
Lemma Yaub {F}:@Ydq F Yuq.
Proof.
intros f ps p sh n D;unfold Yuq;destruct(YaI YauT f)eqn:B;[intros[= <-];exact(Yaua _ _ _ _ _ D B)|exact(Yasf _ _ _ _ _ D)].
Qed.
Local Opaque Yuq.
Lemma Yauc {F} root(start:state 64 F)rest name ps p sh quote:Yhi root start rest ->FLOOKUP Yi name=Some(ps,(p,sh)) -> (forall n,quote=Some n ->YbZ root start p n) ->Yhi root start(fun f=>if bool_decide(f=name)then quote else rest f).
Proof.
intros Env Decl Body f args b ret n D;destruct(bool_decide(f=name))eqn:C;[|exact(Env _ _ _ _ _ D)].
apply bool_decide_spec in C;subst f;rewrite Decl in D;injection D as _<- _;exact(Body _).
Qed.
Theorem Yaud {F} root(start:state 64 F)sort n:YbZ root start(Yh guestFn_sort_elems)sort ->YauZ sort=Some n ->YbZ root start(Yh guestFn_build_block_access_list_rlp)n.
Proof.
intros Sort Q.
assert(E:Yhi root start(YauU sort)).
{ unfold YauU;refine(Yauc root start Yuq(strlit "sort_elems") [(strlit "p",One);(strlit "n",One);(strlit "esz",One);(strlit "kind",One);(strlit "tmp",One)] (Yh guestFn_sort_elems)One _ _ _ _).
- intros f ps p sh k D P;apply Ydr;exact(Yaub _ _ _ _ _ D P).
- vm_compute;reflexivity.
- intros k[= <-];exact Sort. }
assert(K:Yhi root start(YauW sort)).
{ unfold YauW;refine(Yauc root start _(strlit "sorted_keys32") [(strlit "t",One);(strlit "tmp",One)] (Yh guestFn_sorted_keys32) (Comb[One;One])_ E _ _).
- vm_compute;reflexivity.
- intros k P;exact(YMu root start _ _ E _ _(YSG _)P). }
assert(A:Yhi root start(YauY sort)).
{ unfold YauY;refine(Yauc root start _(strlit "bal_encode_account") [(strlit "dst",One);(strlit "addr",One);(strlit "ad",One);(strlit "tmp",One)] (Yh guestFn_bal_encode_account)One _ K _ _).
- vm_compute;reflexivity.
- intros k P;exact(YasX root start _ 2 K _ _ P). }
exact(YasX root start _ 2 A _ _ Q).
Qed.
End QjE.
Module Qa5h.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qbq QSF Qa3R Qk7 Qpk Qa8 Qbx QN QT Qbn Qao.
Open Scope N_scope.
Definition Yaue:=Y3p|+ (strlit "compute_jumpdests",YahP).
Definition Yauf:=List.map strlit["get_pre_state_account";"acct_is_empty";"is_account_alive";"get_delegated_code_address"].
Definition ready_table:=List.fold_left YvT Yauf Yaue.
Definition Yaug:=Yda(YaI ready_table) (Yh guestFn_prepare_dispatch).
Definition Yauh:=19885858311591827617579760673718272046076810437319864443564883.
Example checked_dispatch_prep:Yaug=Some Yauh.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Y3p YaI YvT.
Lemma Yaui {F}:@Ydq F(YaI ready_table).
Proof.
assert(JD:FLOOKUP Yi(strlit "compute_jumpdests")=Some([(strlit "code",panLang.One);(strlit "n",panLang.One)],(Yh guestFn_compute_jumpdests,panLang.One)))by(vm_compute;reflexivity).
pose proof(@YlX F _ _ _ _ _ _ YaOQ JD YahQ)as Seed.
exact(Yp4 YvT(fun t=>@Ydq F(YaI t)) (@YLU F)Yauf Yaue Seed).
Qed.
Theorem Yauj {F}:@Yb1 F YA(Yh guestFn_prepare_dispatch)Yauh.
Proof. exact(@YdY F(YaI ready_table)Yaui _ _ checked_dispatch_prep). Qed.
End Qa5h.
Module Qa5i.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QcQ QQ Qdo.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import Qfj QaC QhC.
Import QJP Qaa Qbn Qao Qay.
Import string.
Import mlstring.
Import Ast.
Import Qbn Qao Qay QVa QT.
Definition YMS:=match QVa.first_while(Yh guestFn_set_delegation)with|Some(g,b)=>While g b|None=>Skip end.
Definition YAf:=match YMS with While _ b=>b|_=>Skip end.
Definition Yauk:=indexed_address(strlit "auths")(strlit "i")120.
Local Opaque evaluate.
Lemma Yaul {F} (s t:state 64 F):mapped s ->evaluate(YAf,s)=(None,t) ->exists w,eval s Yauk=Some(ValWord w) /\ sourceBase<=w2n w<heapEnd.
Proof.
intros M E;destruct(Yd3 _ _ _ _ _ _ E)as(v&u&A&Next&_).
change(eval s Yauk=Some v)in A.
destruct(Ya7G s(strlit "auths") (strlit "i")120 v A)as(p&i&P&I& ->).
destruct(Yd3 _ _ _ _ _ _ Next)as(z&u1&_&Next1&_).
destruct(Yd3 _ _ _ _ _ _ Next1)as(cid&u2&Read&_).
exists(Yg1 p i 120);split;[exact A|].
cbn[eval is_wf_shape extra.OPT_MMAP set_var set_locals locals]in Read;rewrite !FLOOKUP_UPDATE in Read.
cbn in Read;rewrite ?(proj1 WORD_ADD_0)in Read;unfold mem_load in Read;cbn[mem_load_f]in Read.
destruct(classical_dec _)as[D|]in Read;[|discriminate Read].
change(memaddrs s(Yg1 p i 120))in D;rewrite(proj2 M)in D;destruct(YDy _ D);lia.
Qed.
Lemma Yaum w:sourceBase<=w2n w<heapEnd ->Yye(w+n2w 120)%w 120<Yye w 120.
Proof.
intro Room;unfold Yye;rewrite Yq by(change(dimword 64)with 18446744073709551616;change(2701131776<=w2n w<33806089704)in Room;lia).
rewrite !N.max_r by lia;lia.
Qed.
Lemma Yaun {F} price:@Yb1 F YA YAf price -> @Yb1 F YA YMS(YA YMS+(YA YMS+price)*Yko 120).
Proof.
intros Price s r t k M E Good W.
set(rank:=fun st:state 64 F=>1+match eval st Yauk with Some(Val(Word w))=>Yye w 120|_=>0 end).
set(g:=Cmp Less(Var Local(strlit "i")) (Var Local(strlit "n")):exp 64).
change(evaluate(While g YAf,s)=(r,t))in E;change(source_work YA(While g YAf)s=Some k)in W.
assert(C:k<=YA YMS+(YA YMS+price)*rank s).
{ eapply(Yos YA g YAf(fun st n=>mapped st/\ n=rank st)price); [|exact(conj M eq_refl)|exact E|exact Good|exact W].
intros st n v res u[Map ->]G NZ Cl Run Ok;split;[intros h H;exact(Price(dec_clock st)_ _ h Map Run Ok H)|].
destruct(Ya0T _ _ _ _ G NZ)as(i&I&Rng).
pose proof(YhI(strlit "i")YAf 1 eq_refl(dec_clock st)i I)as Delta;rewrite Run in Delta.
destruct res as[rr|];[destruct rr|];try solve[unfold rank;lia|contradiction].
destruct(Yaul(dec_clock st)u Map Run)as(w&A&Room).
destruct(Ya7G(dec_clock st) (strlit "auths") (strlit "i")120 _ A)as(p&idx&P&Ix&Eq);injection Eq as ->.
change(Ya st(strlit "i")idx)in Ix;unfold Ya in Ix;rewrite I in Ix;injection Ix as<-.
pose proof(YhI(strlit "auths")YAf 0 eq_refl(dec_clock st)p P)as Same;rewrite Run,(proj1 WORD_ADD_0)in Same.
exists(rank u);split;[|split;[exact(YI _ _ _ _ Run Map)|reflexivity]].
unfold rank,Yauk;rewrite(Yvy u _ _ _ _ 120 Same Delta),Ya9f.
change(1*120)with 120;unfold dec_clock in A;rewrite eval_set_clock in A;unfold Yauk in A;rewrite A;apply N.add_lt_mono_l,Yaum,Room. }
eapply N.le_trans;[exact C|];apply N.add_le_mono_l,N.mul_le_mono_l;unfold rank,Yko.
destruct(eval s _)as[[[w]| |]|];try lia;unfold Yye;apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.
Local Lemma signed_auth_guard {F} (s:state 64 F)i n w:Ya s(strlit "i")i ->Ya s(strlit "n")n ->eval s(Cmp Less(Var Local(strlit "i")) (Var Local(strlit "n")))=Some(ValWord w) ->w<>n2w 0 ->YeS i<YeS n.
Proof.
intros I N;cbn[eval];rewrite I,N;cbn[word_cmp ValWord];rewrite word_lt_Zs.
destruct(Z.ltb_spec(Zs i)(Zs n));intros[= <-]NZ;[pose proof(signed_index_Z i);pose proof(signed_index_Z n);lia|contradiction].
Qed.
  End Qa5i.
Module Qa5j.
Import Base.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import Qa5h Qa5i Q6e Qbq Qbx Qk7 Qpk Qa8 QN QT Qbn Qao Qfj.
Open Scope N_scope.
Definition Yauo:=261336857797455640426627111701187798234936.
Example recover_authority_quote:Yda(YaI Yatz)(Yh guestFn_recover_authority)=Some Yauo.
Proof. vm_compute;reflexivity. Qed.
Definition Yaup:=ready_table|+ (strlit "recover_authority",Yauo).
Definition Yauq:=List.map strlit["is_valid_delegation";"validate_authorization_checks";"account_exists";"set_code";"increment_nonce"].
Definition Yaur:=fold_left YvT Yauq Yaup.
Local Opaque YaI ready_table Yatz YvT.
Lemma Yaus {F}:@Ydq F(YaI Yaur).
Proof.
assert(Fn:FLOOKUP Yi(strlit "recover_authority")=Some([(strlit "auth",One)],(Yh guestFn_recover_authority,One)))by(vm_compute;reflexivity).
pose proof(@YdY F _ Yau2 _ _ recover_authority_quote)as R.
pose proof(@YlX F _ _ _ _ _ _ Yaui Fn R)as S.
exact(Yp4 YvT(fun t=>@Ydq F(YaI t)) (@YLU F)Yauq Yaup S).
Qed.
Definition item_quote:=Yda(YaI Yaur)YAf.
Definition Yaut(price:N) (g:exp 64) (b:prog 64):=Some((YA(While g b)+price)*Yko 120).
Definition Yauu price:=normal_quote_using(Yaut price)(YaI Yaur)(Yh guestFn_set_delegation).
Definition item_price:=25591743792530026171871010946008750840926254800628651894652906.
Definition Yauv:=6633584315506222343477922255396674188764548999776063479588905761232936.
Example checked_authorizations:(item_quote,Yauu item_price)=(Some item_price,Some Yauv).
Proof. vm_compute;reflexivity. Qed.
Theorem Yauw {F}:@Yb1 F YA(Yh guestFn_set_delegation)Yauv.
Proof.
pose proof(f_equal fst checked_authorizations)as Quote;change(item_quote=Some item_price)in Quote.
pose proof(@YdY F(YaI Yaur)Yaus YAf item_price Quote)as Item.
refine(@YCj _ _ _ Yaus _ _ _(f_equal snd checked_authorizations)).
unfold Yh;cbn[guestFn_set_delegation body loop_obligations].
repeat split;intros extra[= <-];exact(Yaun item_price Item).
Qed.
End Qa5j.
Module QUi.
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
Import QN QT QeQ.
Import Ast.
Import QdH Qax Qa11 Qa1 QgX QdS.
Lemma Yaux {F} origin base size(s:state 64 F) :size+32<dimword 64 ->YC1(YC1 0 size 32)size 8=size ->YaGe origin base size 0 s ->w2n base+size<=dimword 64 ->YJI(Seq(chunk(strlit "i") (strlit "n")32(wide_block zero_parts)) (chunk(strlit "i") (strlit "n")8(word_block zero_parts)))s(YaGe origin base size size).
Proof.
intros Fit End[C R]room;apply YaGQ;eapply YaGX.
- exact(YaGR _ _ 32(wide_block zero_parts)size(YaGS origin base size) (fun st H=>H)ltac:(lia)ltac:(lia) (fun x st more cur region=>YaGa origin base size st x cur region more room)0 s ltac:(lia)C R).
- intros u[Cur Region];change(cursor u(strlit "i") (strlit "n") (YC1 0 size 32)size)in Cur.
pose proof(YaGR _ _ 8(word_block zero_parts)size(YaGS origin base size) (fun st H=>H)ltac:(lia)ltac:(lia) (fun x st more cur region=>YaGb origin base size st x cur region more room) (YC1 0 size 32)u ltac:(apply Ya0Y;lia)Cur Region)as Done.
rewrite End in Done;exact Done.
Qed.
Lemma Yauy {F} (s t:state 64 F)size base value:size+32<dimword 64 ->YC1(YC1 0 size 32)size 8=size ->Ya s(strlit "dst")base ->Ya s(strlit "n") (n2w size) ->aligned 3 base ->w2n base+size<=dimword 64 ->evaluate(Yh guestFn_memzero,s)=(Some(panSem.Return value),t) ->value=ValWord(n2w 0) /\ globals t=globals s/\ forall a,Yym base size a ->memory t a=memory s a.
Proof.
intros Fit End D N A room E;change(Yh guestFn_memzero)with(Y8L(strlit "i") (strlit "n")zero_parts)in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v&u& [= <-] &B& ->).
set(entry:=set_var(strlit "i") (ValWord(n2w 0))s)in B.
assert(start:YaGe s base size 0 entry)by(unfold YaGe,cursor,YaGS,entry,Ya;cbn[set_var set_locals locals memory globals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity).
pose proof(Yaux s base size entry Fit End start room)as passes.
destruct(YaGc(If(alignment_test zero_parts) (Seq(chunk(strlit "i") (strlit "n")32(wide_block zero_parts)) (chunk(strlit "i") (strlit "n")8(word_block zero_parts)))panLang.Skip)_ entry _ _(YaGe s base size size)ltac:(unfold YJI;rewrite Yrw;[exact passes|apply YaGg with(base:=base);[exact(proj1(proj2 start))|exact A]])B)as(mid& [cur[dst[glob same]]] &tail).
unfold scan_suffix in tail;do 2(rewrite(evaluate_eqn(Seq _ _))in tail;cbn[evaluate_body]in tail;rewrite fix_clock_evaluate in tail;match type of tail with context[evaluate(?lp,mid)] =>let skip:=fresh in assert(skip:evaluate(lp,mid)=(None,mid))by(apply YaGd;first[rewrite(Y2T mid _ _ 8 true size size cur ltac:(lia)ltac:(lia)ltac:(discriminate))|rewrite(Y2T mid _ _ 1 false size size cur ltac:(lia)ltac:(lia)ltac:(reflexivity))];match goal with|- context[?a<=? ?b]=>destruct(N.leb_spec a b);[lia|reflexivity]end);rewrite skip in tail end).
rewrite evaluate_eqn in tail;cbn[result_expr zero_parts Y8A guestFn_memzero body evaluate_body eval]in tail;destruct(_<=?_)in tail;[injection tail as<- <-;repeat split;assumption|discriminate].
Qed.
Lemma Y9D {F} (s z:state 64 F)size base pc ls sh value:size+32<dimword 64 ->YC1(YC1 0 size 32)size 8=size ->code s=Yi ->lookup_code(code s) (strlit "memzero") [ValWord base;ValWord(n2w size)]=Some(pc,(ls,sh)) ->aligned 3 base ->w2n base+size<=dimword 64 ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),z) ->globals z=globals s/\ forall a,Yym base size a ->memory z a=memory s a.
Proof.
intros Fit End C L A room E;unfold lookup_code in L;rewrite C,Y0m in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate].
apply(Yauy _ _ size base _)in E;[exact(proj2 E)|exact Fit|exact End| | |exact A|exact room].
all:unfold Ya;change(locals(set_locals _ _))with(FEMPTY|+ (strlit "dst",ValWord base) |+ (strlit "n",ValWord(n2w size)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QUi.
Module Qa5k.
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
Import QT QU Qa11 QaO QaK QaZ QbC.
Open Scope N_scope.
Local Opaque evaluate.
Definition Yauz {F} (s:state 64 F) (base:word 64)count:=forall j,j<count ->memory s(base+n2w(8*j))%w=panSem.Word(n2w 0).
Definition Yav0 offset:exp 64:=Op Add([Var Local(strlit "dst");Var Local(strlit "i")]++if offset=?0 then[]else[Const(n2w offset)]).
Definition Yav1 offset:prog 64:=Store(Yav0 offset)(Const(n2w 0)).
Lemma Yav2 {F} (s:state 64 F)base x off:Ya s(strlit "dst")base ->Ya s(strlit "i")(n2w x) ->eval s(Yav0 off)=Some(ValWord(base+n2w(x+off))%w).
Proof.
intros D I;unfold Yav0;destruct(N.eqb_spec off 0)as[->|NZ];cbn[app eval extra.OPT_MMAP];rewrite D,I.
- rewrite N.add_0_r;change(Some(ValWord(base+(n2w x+n2w 0))%w)=Some(ValWord(base+n2w x)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
- change(Some(ValWord(base+(n2w x+(n2w off+n2w 0)))%w)=Some(ValWord(base+n2w(x+off))%w));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity.
Qed.
Lemma Yav3 {F} (s t:state 64 F)base j off:Ya s(strlit "dst")base ->Ya s(strlit "i")(n2w(8*j)) ->Yauz s base(j+off) ->evaluate(Yav1(8*off),s)=(None,t) ->Ya t(strlit "dst")base/\Ya t(strlit "i")(n2w(8*j)) /\ Yauz t base(j+off+1).
Proof.
intros D I Z E;pose proof(Yav2 s base(8*j)(8*off)D I)as Addr.
rewrite<-N.mul_add_distr_l in Addr.
destruct(YbT s t _(Const(n2w 0))_(n2w 0)Addr eq_refl E)as(_&New&Old).
pose proof(proj1(Ybr _ _ _ _ E))as L;split;[unfold Ya;rewrite L;exact D|split;[unfold Ya;rewrite L;exact I|]].
intros k K;destruct(decide((base+n2w(8*k))%w=(base+n2w(8*(j+off)))%w))as[Eq|Diff];[rewrite Eq;exact New|].
rewrite Old by exact Diff;apply Z;destruct(N.eq_dec k(j+off));[subst;contradiction|lia].
Qed.
Definition Yav4:prog 64:=Seq(Yav1 0)(Seq(Yav1 8)(Seq(Yav1 16)(Seq(Yav1 24) (Assign Local(strlit "i")(increment(strlit "i")(n2w 32)))))).
Example reflected_wide_zero:wide_block Qa11.zero_parts=Yav4.
Proof. reflexivity. Qed.
Lemma Yav5 {F} (s t:state 64 F)base j:Ya s(strlit "dst")base ->Ya s(strlit "i")(n2w(8*j)) ->Yauz s base j ->evaluate(Yav4,s)=(None,t) ->Yauz t base(j+4).
Proof.
intros D I Z E;unfold Yav4 in E.
replace j with(j+0)in Z at 1 by lia.
let rec stores n:=lazymatch type of E with evaluate(Seq(Yav1 ?offset)_,?st)=(None,t)=>let mid:=fresh "mid" in let Step:=fresh "Step" in let More:=fresh "More" in destruct(Ya5 _ _ _ _ E)as(mid&Step&More);clear E;rename More into E;let Next:=fresh "Next" in assert(Next:Yauz st base(j+n))by(replace(j+n)with ltac:(lazymatch type of Z with Yauz _ _ ?k=>exact k end)by lia;exact Z);pose proof(Yav3 st mid base j n D I Next Step)as[D' [I' Z']];clear D I Z Next Step;rename D' into D,I' into I,Z' into Z;let m:=eval vm_compute in(n+1)in stores m|_=>idtac end in stores 0.
destruct(Yc5 _ _ _ _ E)as(v&_& ->);replace(j+4)with(j+3+1)by lia;exact Z.
Qed.
End Qa5k.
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
Import QT QU Qa11 QaZ QbC.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa5k Qa1 QdS QgX.
Definition Yav6 {F} origin base size(s:state 64 F):=YaGS origin base size s/\ exists j,8*j<=size/\Ya s(strlit "i")(n2w(8*j)) /\Yauz s base j.
Lemma Yav7 {F} origin base size x width(s:state 64 F)body:0<width ->size+32<dimword 64 ->x+8*width<=size ->cursor s(strlit "i")(strlit "n")x size ->Yav6 origin base size s ->YJI body s(fun u=>cursor u(strlit "i")(strlit "n")(x+8*width)size/\YaGS origin base size u) -> (forall j u,Ya s(strlit "dst")base ->Ya s(strlit "i")(n2w(8*j)) ->Yauz s base j ->evaluate(body,s)=(None,u) ->Yauz u base(j+width)) ->YJI body s(fun u=>cursor u(strlit "i")(strlit "n")(x+8*width)size/\Yav6 origin base size u).
Proof.
intros Width Fits More Cur(Region&j&Small&Index&Z)Step Values.
assert(Eq:x=8*j).
{ pose proof(proj1 Cur)as I;unfold Ya in Index,I;rewrite Index in I;injection I as G.
change((8*j)mod dimword 64=x mod dimword 64)in G;rewrite !N.mod_small in G by lia;lia. }
unfold YJI in*;destruct(evaluate(body,s))as[[res|]u]eqn:E;[destruct res;exact Step|].
destruct Step as(C&R);split;[exact C|split;[exact R|exists(j+width);split;[lia|split]]].
- replace(8*(j+width))with(x+8*width)by lia;exact(proj1 C).
- exact(Values j u(proj1 Region)Index Z eq_refl).
Qed.
Lemma Yav8 {F} (s t:state 64 F)base j:Ya s(strlit "dst")base ->Ya s(strlit "i")(n2w(8*j)) ->Yauz s base j ->evaluate(word_block zero_parts,s)=(None,t) ->Yauz t base(j+1).
Proof.
intros D I Z E;change(evaluate(Seq(Yav1 0)(Assign Local(strlit "i") (increment(strlit "i")(n2w 8))),s)=(None,t))in E.
destruct(Ya5 _ _ _ _ E)as(u&Store&Assign).
replace j with(j+0)in Z at 1 by lia.
destruct(Yav3 s u base j 0 D I Z Store)as(_&_&More).
destruct(Yc5 _ _ _ _ Assign)as(v&_& ->);rewrite N.add_0_r in More;exact More.
Qed.
Lemma Yav9 {F} origin base size(s:state 64 F):size+32<dimword 64 ->YC1(YC1 0 size 32)size 8=size ->cursor s(strlit "i")(strlit "n")0 size ->Yav6 origin base size s ->w2n base+size<=dimword 64 ->YJI(Seq(chunk(strlit "i")(strlit "n")32(wide_block zero_parts))(chunk(strlit "i")(strlit "n")8(word_block zero_parts)))s(fun u=>cursor u(strlit "i")(strlit "n")size size/\Yav6 origin base size u).
Proof.
intros Fit End C Before Room;apply YaGQ;eapply YaGX.
- refine(YaGR _ _ 32 _ size(Yav6 origin base size) (fun st H=>H)ltac:(lia)Fit _ 0 s ltac:(lia)C Before).
intros x st Cap Cur Z;eapply(Yav7 _ _ _ _ 4);[lia|exact Fit|exact Cap|exact Cur|exact Z| |].
+exact(YaGa origin base size st x Cur(proj1 Z)Cap Room).
+intros;rewrite reflected_wide_zero in*;eapply Yav5;eassumption.
- intros u[Cur Z];pose proof(YaGR _ _ 8(word_block zero_parts)size(Yav6 origin base size) (fun st H=>H)ltac:(lia)ltac:(lia)ltac:(intros x st Cap Cx Out;eapply(Yav7 _ _ _ _ 1); [lia|exact Fit|exact Cap|exact Cx|exact Out|exact(YaGb origin base size st x Cx(proj1 Out)Cap Room)|exact(fun j u=>Yav8 st u base j)]) (YC1 0 size 32)u ltac:(apply Ya0Y;lia)Cur Z)as Done;rewrite End in Done;exact Done.
Qed.
Theorem YavA {F} size(s t:state 64 F)base v:size+32<dimword 64 ->YC1(YC1 0 size 32)size 8=size ->Ya s(strlit "dst")base ->Ya s(strlit "n")(n2w size) ->aligned 3 base ->w2n base+size<=dimword 64 ->evaluate(Yh guestFn_memzero,s)=(Some(panSem.Return v),t) ->Yauz t base(size/8).
Proof.
intros Fit End D N A Room E;change(Yh guestFn_memzero)with(Y8L(strlit "i")(strlit "n")Qa11.zero_parts)in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v0&u& [= <-] &Body& ->).
set(entry:=set_var(strlit "i")(ValWord(n2w 0))s)in Body.
assert(C:cursor entry(strlit "i")(strlit "n")0 size)by(unfold cursor,entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Dst:Ya entry(strlit "dst")base)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Zero:Yav6 s base size entry).
{ split;[split;[exact Dst|split;reflexivity]|exists 0;split;[lia|split;[exact(proj1 C)|intros j J;lia]]]. }
pose proof(Yav9 s base size entry Fit End C Zero Room)as Pass.
destruct(YaGc(If(alignment_test Qa11.zero_parts)(Seq(chunk(strlit "i")(strlit "n")32(wide_block Qa11.zero_parts))(chunk(strlit "i")(strlit "n")8(word_block Qa11.zero_parts)))panLang.Skip)_ entry _ _(fun u=>cursor u(strlit "i")(strlit "n")size size/\Yav6 s base size u)ltac:(unfold YJI;rewrite Yrw;[exact Pass|apply YaGg with(base:=base);assumption])Body)as(mid& [Cur Data] &Tail).
unfold scan_suffix in Tail;do 2(rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail;match type of Tail with context[evaluate(?lp,mid)]=>let Sk:=fresh in assert(Sk:evaluate(lp,mid)=(None,mid))by(apply YaGd;first[rewrite(Y2T mid _ _ 8 true size size Cur ltac:(lia)ltac:(lia)ltac:(discriminate))|rewrite(Y2T mid _ _ 1 false size size Cur ltac:(lia)ltac:(lia)ltac:(reflexivity))];match goal with|-context[?a<=? ?b]=>destruct(N.leb_spec a b);[lia|reflexivity]end);rewrite Sk in Tail end).
rewrite evaluate_eqn in Tail;cbn[result_expr Qa11.zero_parts Y8A guestFn_memzero body evaluate_body eval]in Tail.
destruct(_<=?_)in Tail;[injection Tail as<- <-|discriminate Tail].
destruct Data as(_&j&Small&Index&Z);pose proof(proj1 Cur)as I.
unfold Ya in I;rewrite Index in I;injection I as Eq;change((8*j)mod dimword 64=size mod dimword 64)in Eq.
rewrite !N.mod_small in Eq by lia;replace(size/8)with j by lia;exact Z.
Qed.
End Qa5l.
Module Qb9.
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
Definition Yup:prog 64:=Call(Some(Some(Global,strlit "bo"),None))(strlit "alloc")[Const(n2w 88)].
Definition Yq9:prog 64:=Call(Some(None,None))(strlit "memzero")[Var Global(strlit "bo");Const(n2w 88)].
Definition Ytm:=match Yjs with Dec _ _ _(Dec _ _ _(Seq _(Seq _ q)))=>q|_=>Skip end.
Definition Yaq:=Seq Yup(Seq Yq9 Ytm).
Definition YiI(p:prog 64):=match p with Seq(Call(Some(Some(Global,k),None))f _)_=>bool_decide(k=strlit "bo" /\ f=strlit "alloc")|_=>false end.
End Qb9.
Module QTP.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast GasLimit.
Import QU Qa3C QtK QT Qa3D.
Open Scope N_scope.
Definition YjY key off:exp 64:=panLang.Load One(increment key(n2w off)).
Lemma YavB {F} (s:state 64 F)a b left:eval s a=Some(ValWord left) ->eval s(Cmp NotEqual a b)=Some(ValWord(n2w 0)) ->eval s b=Some(ValWord left).
Proof.
intros A;cbn[eval];rewrite A;destruct(eval s b)as[[[right]| | ]|];try discriminate.
cbn[word_cmp];destruct(decide(left=right))as[->|D];[reflexivity|].
cbn[ValWord];destruct(bool_decide(left=right))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|discriminate].
Qed.
  End QTP.
