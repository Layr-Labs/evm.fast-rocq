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
Module Qnn.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import extra.
Import SourceSemantics Parameters.
Import QMg QJl Qoe QKj QyA QL1 QoQ QeP QoP QJ Qtb QfK Qa3d.
Import ffi.
Import GasLimit HostMemory.
Import Challenge NatE SubmissionModel Observations.
Import Submission.
Import targetSem.
Import Qd1 Qa3f QyN Qa4v Qpn QG Qaj Q0B QmX QrO QqL Qa50 Qau Qa4z QLa.
Import list.
Import Qyr QOs Qis.
Lemma YasC {F} root(start:state 64 F)name args body sh ticks:FLOOKUP Yh name=Some(args,(body,sh)) ->ALL_DISTINCT(List.map fst args)=true ->
@YamU F name ticks ->
(forall s,reached root start body s ->mapped s ->Y8 s) ->Yb2 root start body(Ymm body ticks).
Proof.
intros D Dist Paid Layout s r t k Site M E Nt W.
set(vs:=List.map(fun arg:mlstring*shape=>shape_argument(snd arg))args).
assert(L:lookup_code Yh name vs=Some(body,(FEMPTY|++ZIP(List.map fst args,vs),sh))).
{ unfold lookup_code;rewrite D,Dist.
match goal with|-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;unfold vs;clear;induction args;constructor;auto;symmetry;apply YaKD);rewrite B end;reflexivity. }
pose proof(Paid vs _ _ sh L s r t M(fun _=>Layout s Site M)E Nt)as T.
pose proof(Yaiz body s k(proj1(Yaiv _ _ _ _ D)) (proj1 M)W)as B.
rewrite E in B;cbn[snd]in B;unfold Ymm;lia.
Qed.
Definition YasD:=Ymm(Yi guestFn_decode_witness_to_mpt)
(Yamb(strlit "decode_witness_to_mpt")).
Definition YasE f:=if bool_decide(f=strlit "decode_witness_to_mpt")then Some YasD else Yamu f.
Definition YasF:=YdL YasE(Yi guestFn_mpt_from_witness).
Definition YasG:=29856989740528143166085383970818076481050440906619598180584523609119833.
Example from_witness_checked:YasF=Some YasG.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yamu.
Theorem YasH {F} root(start:state 64 F):
(forall s,reached root start(Yi guestFn_decode_witness_to_mpt)s ->mapped s ->Y8 s) ->Yb2 root start(Yi guestFn_mpt_from_witness)YasG.
Proof.
intro Layout;refine(YN6 root start _ YasE _ _ _(YTu _)from_witness_checked).
intros f ps p sh n D;unfold YasE;destruct(bool_decide _)eqn:E.
- apply bool_decide_spec in E;subst f. intro P;apply(f_equal(fun x:option N=>match x with Some v=>v|None=>0 end))in P;cbn beta iota in P;subst n.
assert(Decl:FLOOKUP Yh(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(Yi guestFn_decode_witness_to_mpt,One)))by(vm_compute;reflexivity).
rewrite Decl in D;injection D as _<- _.
exact(YasC root start(strlit "decode_witness_to_mpt") [(strlit "db",One);(strlit "root_hash",One)]
(Yi guestFn_decode_witness_to_mpt)One(Yamb(strlit "decode_witness_to_mpt"))Decl eq_refl(@Yamk F)Layout).
- intros V;apply Ye1;exact(@Yamy F f ps p sh n D V).
Qed.
Import Qa5V.
Definition YasI:=128277744259533510708656699793290913515729684217665829217322936570491410600141210.
End Qnn.
Module Qa5W.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qau Qad Qaw Qa0x Qpc Qay QJO QrU Qa13 Qa14.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import asm.
Import QT Qa15 Qak QZ QaL QaG Q6K Qa16 Q78.
Import Ast.
Import Parameters.
Import QaY Qa1B Qa1A Qa0b Qa10 QbJ Qa1D Qa1I Qa1E Qa18 QfT Qa0Z Qa0X Qa19 QnG Qa0Y Qa0 QfN Qa1J QbR Qat QaE Qoe QbM QcB.
Section RowPrice.
Context {F:Type}.
Variable price:N.
Hypothesis Paid:@Yci F YI(snd YkK)price.
Definition scan_cost_from_row n:=YI witness_scan+ (YI witness_scan+price)*n.
Theorem ranked_scan_from_row(s:state 64 F)rank:Y4I s rank ->forall r t k,evaluate(witness_scan,s)=(r,t) ->r<>Some TimeOut ->source_work YI witness_scan s=Some k ->k<=scan_cost_from_row rank.
Proof.
intros Start r t k E Nt W. refine(Ynt YI _ _ Y4I price _ rank s r t Start E Nt k W).
intros z n v res u I Guard NZ Clock Body Good.
destruct I as[(-> &Stopped)|(hp&fp&sp&root&frames&mode&Config& ->)].
- change(eval z(Cmp NotEqual(Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v))in Guard.
cbn[eval]in Guard;rewrite Stopped in Guard;injection Guard as<-;contradiction.
- split.
+intros j J. exact(Paid(dec_clock z)res u j(proj1 Config)Body Good J).
+destruct res as[exit|].
*destruct exit;try(unfold Yoj;lia);exfalso;exact(YaHv _ _ Body).
*exact(YaHy(dec_clock z)u hp fp sp root frames mode Config Body).
Qed.
Theorem ordered_scan_from_row(s:state 64 F)hp fp sp:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->after_declarations s(Yi guestFn__decode_witness_node_body) (fun u=>forall r t k,evaluate(witness_scan,u)=(r,t) ->r<>Some TimeOut ->source_work YI witness_scan u=Some k ->k<=scan_cost_from_row(scratchEnd-scratchStart+2)).
Proof.
intros M P O;cbn[Yi guestFn__decode_witness_node_body body after_declarations].
intros top[= <-]result[= <-]curp Pval curn Nval mode[= <-]slot[= <-]go[= <-].
match goal with|- forall _ _ _,evaluate(_,?st)=_ ->_=>set(entry:=st)end.
assert(Rank:Y4I entry(Yoj(w2n sp-w2n fp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold Yw8;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry YbL(n2w 0) /\ Ya entry Ygn(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }
intros r t k E Nt W;pose proof(ranked_scan_from_row entry _ Rank r t k E Nt W)as Price.
assert(Bound:Yoj(w2n sp-w2n fp) []1<=scratchEnd-scratchStart+2).
{ unfold Yoj;cbn[chain_work];destruct O as(_&_&Low&Ord&High&_);lia. }
eapply N.le_trans;[exact Price|];unfold scan_cost_from_row;apply N.add_le_mono_l,N.mul_le_mono_l,Bound.
Qed.
End RowPrice.
End Qa5W.
Module Qa5X.
Import Base.
Import string.
Import mlstring.
Import Q3m Qoe QcB QKj Qa1Y Qa0X QjZ QbM QbR Qat.
Open Scope N_scope.
Definition YasJ:=Yalq++map strlit["_decode_step";"_resolve_step"].
Definition YasK:=fold_left Yalo YasJ(Yalm(affine_prices 2)).
Lemma YasL {F}:@Ydt F(YaW YasK).
Proof.
apply(Yahq Yalo(fun m=>@Ydt F(YaW m))YasJ);
[intros;apply Yalp;assumption|intros;assumption|apply Yaln,Y9j].
Qed.
Definition YasM:=YdL(YaW YasK) (snd YkK).
Definition YasN:=5334572230366779640103550790730713866209484616862376.
Example checked_byte_witness:YasM=Some YasN.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YasK YaW YdL YasN.
Lemma YasO {F}:@Yci F YI(snd YkK)YasN.
Proof. exact(@Ye8 F(YaW YasK) (@YasL F) (snd YkK)YasN checked_byte_witness). Qed.
Import words.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qa5W QcT QT Qau Qa0Y QQ QoP QaE QPk.
Definition decoder_from_row price:=declaration_work(Yi guestFn__decode_witness_node_body)
(1+scan_cost_from_row price(scratchEnd-scratchStart+2)+(1+operand_steps(Var Local(strlit "result")))).
Lemma decoder_from_row_sound {F} price(s:state 64 F)hp fp sp:
@Yci F YI(snd YkK)price ->mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->QcT.YbM s(Yi guestFn__decode_witness_node_body) (decoder_from_row price).
Proof.
intros Paid M P O;apply YWn.
eapply Ya9s;[|exact(ordered_scan_from_row price Paid s hp fp sp M P O)].
intros u bound r t k;exact(YaIW witness_scan(Var Local(strlit "result"))u t r k _ bound).
Qed.
Definition YasP:=66731156260092894739068376101697575665193558036470247822701.
Example checked_witness_body:decoder_from_row YasN=YasP.
Proof. vm_compute;reflexivity. Qed.
Theorem YasQ {F} (s:state 64 F)hp fp sp:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->QcT.YbM s(Yi guestFn__decode_witness_node_body)YasP.
Proof. rewrite<-checked_witness_body;apply decoder_from_row_sound,YasO. Qed.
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
Import QaE QcS Qat QcL QT QN QQ QbR QmB.
Open Scope N_scope.
Import Qau QcT QbM QyA.
Import Ast.
Import Qv8 QcB QoP QPk.
Section Decoder.
Context {F:Type} (body_price:N).
Hypothesis Decoder:forall(s:state 64 F)hp fp sp,mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->YbM s(Yi guestFn__decode_witness_node_body)body_price.
Definition YasR:=2+(2+(1+(4+(body_price+YaKn))+2)).
Lemma YasS(s:state 64 F)hp fp sp:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->YbM s(Yi guestFn__decode_witness_node_mpt)YasR.
Proof.
intros M P O r t k E ok W;unfold YasR.
refine(Yq4 _ _ _ _ _ _ _ _ _ _ E ok W);intros e V u o h U G H.
refine(Yq4 _ _ _ _ _ _ _ _ _ _ U G H);intros nd V' z res j Z G' J.
refine(YaIW _ _ _ _ _ _ _ _ Z G' J).
intros res' z' j';apply YaKj.
- exact M.
- intros ps p sh ls L.
assert(D:FLOOKUP Yh(strlit "_decode_witness_node_body")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yi guestFn__decode_witness_node_body,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _<- _. match goal with|- YbM ?entry _ _=>exact(Decoder entry hp fp sp M P O)end.
- exact(Ye8(YaW YaKl)YaKm(YaKk(strlit "MptErr"))YaKn YaKo).
Qed.
Definition YasT:=1+(2+(2+(2+(1+((5+(YasR+10))+10))))).
Lemma YasU(s:state 64 F) :mapped s ->Y8 s ->YbM s(Yi guestFn__decode_witness_node)YasT.
Proof.
intros M A. unfold YasT.
cbn[Yi guestFn__decode_witness_node body].
match goal with|- YbM _(DecCall ?key ?sh ?f ?args ?q)_=>refine(YaKr key sh f args q 2(2+(2+(1+((5+(YasR+10))+10))))s(@Y8 F)_ _ _)end;[exact M| |].
- intros ps p ret ls L.
assert(D:FLOOKUP Yh(strlit "scratch_mark")=Some([], (Yi guestFn_scratch_mark,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _<- _;cbn zeta;split.
+intros r t k;exact(Ye8(YaW YaKl)YaKm(Yi guestFn_scratch_mark)2 eq_refl(set_locals ls(dec_clock s))r t k M).
+intros v u E;rewrite evaluate_eqn in E;cbn[Yi guestFn_scratch_mark body evaluate_body]in E.
destruct(eval _ _);[destruct(_<=?_)|];injection E as _<-;exact A.
- intros u ls Mu(hp&fp&sp&P&O)r t k E ok W.
refine(Yq4 _ _ _ _ _ _ _ _ _ _ E ok W);intros e V z o h U G H.
refine(Yq4 _ _ _ _ _ _ _ _ _ _ U G H);intros nd V' z' o' j Z G' J.
lazymatch type of Z with evaluate(Seq ?p ?q,?entry)=_=>eapply(YHh p q(5+(YasR+10))10 entry)end;[exact Mu| | |exact Z|exact G'|exact J].
+apply YaKj;[exact Mu| |].
*intros ps p sh ls' L.
assert(D:FLOOKUP Yh(strlit "_decode_witness_node_mpt")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],(Yi guestFn__decode_witness_node_mpt,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _<- _. match goal with|- YbM ?entry _ _=>exact(YasS entry hp fp sp Mu P O)end.
*apply(Ye8(YaW YaKl)YaKm(YaKk(strlit "RlpErr"))10);vm_compute;reflexivity.
+apply(Ye8(YaW YaKl)YaKm release_return 10);vm_compute;reflexivity.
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
Import Qa5X Qa5Y QAb Qa3I Qa3L QzH QcB QbM Qa0Y QcT Qau QT QN.
Open Scope N_scope.
Local Opaque Yh.
Definition YasV(f:mlstring):=match FLOOKUP Yh f with Some(_,(p,_))=>Some p|None=>None end.
Lemma YasW {F} f p n:YasV f=Some p ->@Y3J F p n ->@Yaf0 F f n.
Proof. intros Fn Price ps body sh D;unfold YasV in Fn;rewrite D in Fn;injection Fn as ->;exact Price. Qed.
Definition YasX ordinary price:=ordered_quote ordinary(YafF ordinary(strlit "_decode_witness_node")price)lookup_effects(Bind(Sequence Plain(Bind(Sequence Plain LastBind)))) (Yi guestFn_decode_witness_to_mpt).
Definition YasY ordinary price:=ordered_quote ordinary(YafF ordinary(strlit "decode_witness_to_mpt")price)lookup_effects(Bind(Sequence Plain LastBind)) (drop_declarations storage_body).
Definition YasZ ordinary price:=ordered_quote ordinary(YafF ordinary(strlit "ws_storage_trie")price)Yafs(Bind(Bind(Sequence Plain LastBind))) (Yi guestFn_ws_get_storage).
Import Q3m QKj.
Definition Yasa:=map strlit["decode_account_from_leaf";"ws_get_account_optional";"ws_storage_root_of";
"get_pre_state_account_optional";"get_pre_tx_account";"idx_start_account"].
Definition Yasb:=fold_left Yalo Yasa YasK.
Lemma Yasc {F}:@Ydt F(YaW Yasb).
Proof.
apply(Yahq Yalo(fun m=>@Ydt F(YaW m))Yasa);
[intros;apply Yalp;assumption|intros;assumption|apply YasL].
Qed.
Definition Yasd:=let ordinary:=YaW Yasb in
match YasX ordinary(YasT YasP)with|Some public=>match YasY ordinary public with|Some inner=>match YasZ ordinary(declaration_work storage_body inner)with|Some rd=>Some(public,inner,rd)|None=>None end|None=>None end|None=>None end.
Local Opaque Yasb YasK YaW
declaration_work YasT YasP.
Theorem Yase {F} pub inner rd:Yasd=Some(pub,inner,rd) ->
@Y3J F(Yi guestFn_ws_get_storage)rd.
Proof.
unfold Yasd.
destruct(YasX _ _)as[a|]eqn:Pub;[|discriminate].
destruct(YasY _ _)as[b|]eqn:Storage;[|discriminate].
destruct(YasZ _ _)as[c|]eqn:Read;[|discriminate];intros[= <- <- <-].
assert(Node:@Yaf0 F(strlit "_decode_witness_node") (YasT YasP)).
{ apply(YasW _(Yi guestFn__decode_witness_node));[vm_compute;reflexivity|].
exact(@YasU F YasP(@YasQ F)). }
assert(Public:@Yaf0 F(strlit "decode_witness_to_mpt")a).
{ apply(YasW _(Yi guestFn_decode_witness_to_mpt));[vm_compute;reflexivity|].
exact(Yaf8 _ _ _(@Yasc F) (YafG _ _ _(@Yasc F)Node)Yaez _ _ _ Pub). }
assert(Trie:@Yaf0 F(strlit "ws_storage_trie") (declaration_work storage_body b)).
{ apply(YasW _ storage_body);[vm_compute;reflexivity|];apply YafE.
exact(Yaf8 _ _ _(@Yasc F) (YafG _ _ _(@Yasc F)Public)Yaez _ _ _ Storage). }
exact(Yaf8 _ _ _(@Yasc F) (YafG _ _ _(@Yasc F)Trie)Yaft _ _ _ Read).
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
Import QaE QcS Qat QcL QT QN QQ QbR QmB.
Open Scope N_scope.
Import Qau QcT QbM QyA.
Import Ast.
Import Qv8 QbH Qoe QcB QAb Qa0Y QoP.
Local Opaque Yh.
Import Qa3I QzH Qa3L QBJ.
Definition Yasf:=19906518464874900118980764669613737840758.
Lemma Yasg:Yag2 "ws_get_storage" 0 guestFn_get_pre_tx_storage=Some Yasf.
Proof. vm_compute;reflexivity. Qed.
Definition Yash:=Yasf+Yafv.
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
Import QaE QcS Qat QcL QT QN QQ QbR QmB.
Open Scope N_scope.
Import Qau QcT QbM QyA.
Import Ast.
Import Qv8 QbH Qoe QcB QAb Qa0Y QoP.
Local Opaque Yh.
Import Qa3I QzH Qa3L QBJ Qa5a.
Definition Yasi:=Yqn(Yqn Yag0(strlit "st_le32")) (strlit "st_le64").
Definition Yasj:=Yafy(YaW(affine_prices 2))Yasi(strlit "get_pre_tx_storage")0(Yi guestFn_idx_start_storage).
Definition Yask:=19906518464874900118187554684646653322836.
Example checked_index_quote:Yasj=Some Yask.
Proof. vm_compute;reflexivity. Qed.
Lemma Yasl {F} : @YOp F Yasi.
Proof. apply YaD8,YaD8,Yag1. Qed.
Definition Yasm:=Yask+Yash.
End Qa5b.
Module Qa5c.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import Ast.
Import Qa5Z Qa5b Qa5a QBJ QAb Qa3I QzH Qa3L Qa5X Qoe QcB QT QN.
Open Scope N_scope.
Definition Yasn:=66731173110567081228068151496003115873348566579585942645787.
Example checked_storage_path:Yasd=Some(66731156260092894739068376101697575665986768045668094570380,66731156260092894758974894566572475784174322715011108590394,Yasn).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yasn Yh affine_prices Yafy YaW.
Lemma Yaso {F}:@Yaf0 F(strlit "ws_get_storage")Yasn.
Proof.
apply(YasW _(Yi guestFn_ws_get_storage));[vm_compute;reflexivity|].
exact(@Yase F _ _ _ checked_storage_path).
Qed.
Definition Yasp:=Yask+(Yasf+Yasn).
Lemma Yasq {F}:@Yaf0 F(strlit "idx_start_storage")Yasp.
Proof.
assert(Pre:@Yaf0 F(strlit "get_pre_tx_storage") (Yasf+Yasn)).
{ apply(YasW _(Yi guestFn_get_pre_tx_storage));[vm_compute;reflexivity|].
exact(Yag8 _ _ _ _(@Yaso F)Yasg). }
apply(YasW _(Yi guestFn_idx_start_storage));[vm_compute;reflexivity|].
apply(Yafz _ _ _ _(Y9j 2)Yasl Pre).
exact(Yag4 _ _ _ _ _ checked_index_quote _).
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
Import Qa2l Q26 QU Qg5 QRN QYL QaO QbR QQ QT Qdf QN Qh0 QaC QjZ QbM Qat QaE.
Open Scope N_scope.
Definition Yasr {F} base key scale off b:=forall(s u:state 64 F),mapped s ->evaluate(b,s)=(None,u) ->exists p i,Ya s base p/\ Ya s key i/\
sourceBase<=w2n(Ygr p i scale+n2w off)%w<heapEnd.
Lemma Yass {F} base key scale off g b price:0<scale<=32 -> (forall(s:state 64 F)v,eval s g=Some(ValWord v) ->v<>n2w 0 ->exists i,Ya s key i) ->framed base b=true -> @acts F key b(fun w=>(w+n2w 1)%w) ->
@Yasr F base key scale off b -> @Yci F YI b price ->let loop:=While g b in @Yci F YI loop(YI loop+(YI loop+price)*Yjt scale).
Proof.
intros Range Guard Frame Step Probe Price loop s r t k M E Good W.
set(rank:=fun st:state 64 F=>1+match eval st(indexed_address base key scale)with|Some(Val(Word w))=>Ywv(w+n2w off)%w scale|_=>0 end).
assert(K:k<=YI loop+(YI loop+price)*rank s).
{ eapply(Ynt YI g b(fun st n=>mapped st/\ n=rank st)price);
[|split;[exact M|reflexivity]|exact E|exact Good|exact W].
intros st j v res u[Map ->]G nz fuel Run Ok;split;[intros h H;exact(Price(dec_clock st)res u h Map Run Ok H)|].
destruct res as[res|];[destruct res|];try solve[unfold rank;lia].
- exfalso;destruct(Guard st v G nz)as(i&I);pose proof(Step(dec_clock st)i I)as No;rewrite Run in No;exact No.
- destruct(Probe(dec_clock st)u Map Run)as(p&i&P&I&Bounds).
pose proof(Step(dec_clock st)i I)as Inc;rewrite Run in Inc.
assert(Pu:Ya u base p)by(unfold Ya;rewrite(Ybi _ _ Frame _ _ _ Run Logic.I);exact P).
exists(rank u);split;[|split;[exact(YQ _ _ _ _ Run Map)|reflexivity]].
unfold rank;rewrite(YuA u _ _ _ _ scale Pu Inc),(YuA st _ _ _ _ scale P I),Ya9g.
change(1+Ywv((Ygr p i scale+n2w(1*scale))+n2w off)%w scale<1+Ywv(Ygr p i scale+n2w off)%w scale).
rewrite N.mul_1_l,<-WORD_ADD_ASSOC,(WORD_ADD_COMM(n2w scale)),WORD_ADD_ASSOC.
apply N.add_lt_mono_l,Ya24;assumption. }
eapply N.le_trans;[exact K|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold rank,Yjt;destruct(eval s _)as[[[w]| | ]|];try lia;unfold Ywv.
apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.
Import QfN Qba FrameIterationWork Qhm Qec.
Definition Yast:=snd(YaVm guestFn_encode_logs).
Definition Yasu:=snd(YaVm guestFn_tx_put_access_list).
Lemma Yasv {F}:@Yasr F(strlit "p") (strlit "i")8 0 Yast.
Proof.
intros s u M E;destruct(Ya9f Yast(indexed_address(strlit "p") (strlit "i")8)false _ _ _ eq_refl E(or_introl eq_refl))as(v&V).
destruct(Y7U _ _ s _(proj2 M)V)as(w&A&B).
destruct(Ya7G _ _ _ _ _ A)as(p&i&P&I&Eq);injection Eq as ->.
exists p,i;rewrite(proj1 WORD_ADD_0);auto.
Qed.
Lemma Yasw {F}:@Yasr F(strlit "recs") (strlit "i")24 16 Yasu.
Proof.
intros s u M E;destruct(YdV _ _ _ _ _ _ E)as(rec&t&A&Tail&_).
destruct(Ya7G s(strlit "recs") (strlit "i")24 _ A)as(p&i&P&I& ->).
destruct(YdV _ _ _ _ _ _ Tail)as(v&z&V&_).
set(entry:=set_var(strlit "rec")(ValWord(Ygr p i 24))s)in*.
assert(Rec:Ya entry(strlit "rec") (Ygr p i 24))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y7U false(increment(strlit "rec")(n2w 16))entry v(proj2 M)V)as(w&Addr&Bounds).
rewrite(Ybe entry _ _(n2w 16)Rec)in Addr;injection Addr as<-;exists p,i;auto.
Qed.
Lemma Yasx {F}:@acts F(strlit "i")Yast(fun w=>(w+n2w 1)%w).
Proof. unfold Yast;cbn[YaVm first_loop Yi guestFn_encode_logs body snd];counter_tail. Qed.
Lemma Yasy {F}:@acts F(strlit "i")Yasu(fun w=>(w+n2w 1)%w).
Proof. unfold Yasu;cbn[YaVm first_loop Yi guestFn_tx_put_access_list body snd];counter_tail. Qed.
Definition Yasz scale c(g:exp 64)b:=option_map(fun n=>(YI(While g b)+n)*Yjt scale) (YmC c 1 b).
Definition Yat0 scale c:=normal_quote_using(Yasz scale c)c.
Lemma Yat1 {F} name key scale off g b c:
@Ydt F c ->0<scale<=32 ->
(forall(s:state 64 F)v,eval s g=Some(ValWord v) ->v<>n2w 0 ->exists i,Ya s key i) ->framed name b=true -> @acts F key b(fun w=>(w+n2w 1)%w) -> @Yasr F name key scale off b ->
@loop_obligations(Yasz scale c)F(While g b).
Proof.
intros Env R G Fr Step Probe extra Q;unfold Yasz in Q.
destruct(YmC c 1 b)as[n|]eqn:L;[|discriminate Q].
injection Q as<-;exact(Yass _ _ _ _ _ _ _ R G Fr Step Probe(YaIa _ 1 Env _ _ L)).
Qed.
Lemma Yat2 {F} c n: @Ydt F c ->Yat0 24 c(Yi guestFn_tx_put_access_list)=Some n ->
@Yci F YI(Yi guestFn_tx_put_access_list)n.
Proof.
intros Env Q;refine(YBq _ _ Env _ _ _ Q).
unfold Yi;cbn[guestFn_tx_put_access_list body loop_obligations];repeat split.
apply(Yat1(strlit "recs") (strlit "i")24 16 _ Yasu c Env);
[split;reflexivity||discriminate| |reflexivity|apply Yasy|apply Yasw].
intros s v G NZ;destruct(lower_true _ _ _ _ G NZ)as(i&limit&I&_);exists i;exact I.
Qed.
Lemma Yat3 {F} c n: @Ydt F c ->Yat0 8 c(Yi guestFn_encode_logs)=Some n ->
@Yci F YI(Yi guestFn_encode_logs)n.
Proof.
intros Env Q;refine(YBq _ _ Env _ _ _ Q).
unfold Yi;cbn[guestFn_encode_logs body loop_obligations];repeat split.
apply(Yat1(strlit "p") (strlit "i")8 0 _ Yast c Env);
[split;reflexivity||discriminate| |reflexivity|apply Yasx|apply Yasv].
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
Import Qa5d Qoe QcB QcL QbM Qqd QbH QN QT Qat QbR.
Open Scope N_scope.
Definition Yat4:=map strlit[
"logs_encoded_bound";"trap_with";"alloc";"rlp_be_len";"rlp_put_be";
"rlp_encode_word";"memzero";"heap_mark";"keccak_f1600";"keccak_absorb_block";
"memcpy";"keccak256";"heap_release";"add_to_bloom";"logs_bloom";
"rlp_write_header";"rlp_encode_bytes";"rlp_header_len";"rlp_list_header_len";"rlp_encode_list_header";
"rlp_finish_list";"access_list_payload_len";"bit_length64";"u256_bit_length";"u256_byte_length";
"tx_u256_encoded_len";"rlp_word_encoded_len";"auth_payload_len";"auth_list_payload_len";"tx_encode_bound";
"u256_limb";"u256_to_be_min";"tx_put_u256";"tx_put_to";"tx_put_blob_hashes";
"tx_put_authorizations"].
Definition Yat5:=fold_left Yul Yat4(affine_prices 1).
Definition Yat6(table:Yos)f d width:=match Yat0 width(YaW table) (Yi d)with|Some n=>table|+ (strlit f,n)|None=>table end.
Definition log_table:=Yat6 Yat5 "encode_logs" guestFn_encode_logs 8.
Definition Yat7:=Yat6 log_table
"tx_put_access_list" guestFn_tx_put_access_list 24.
Definition Yat8:=map strlit["encode_receipt";"tx_encode_generic";"encode_transaction"].
Definition Yat9:=fold_left Yul Yat8 Yat7.
Lemma YatA {F}:@Ydt F(YaW Yat5).
Proof. apply(YoE Yul(fun m=>@Ydt F(YaW m)) (@YJn F)),Y9j. Qed.
Lemma YatB {F} table f d width ps sh:
@Ydt F(YaW table) ->FLOOKUP Yh(strlit f)=Some(ps,(Yi d,sh)) ->
(forall n,Yat0 width(YaW table) (Yi d)=Some n ->
@Yci F YI(Yi d)n) ->
@Ydt F(YaW(Yat6 table f d width)).
Proof.
intros Env Decl Bound;unfold Yat6;destruct(Yat0 _ _ _)as[n|]eqn:Price;[|exact Env].
exact(Ymx _ _ _ _ _ _ Env Decl(Bound n eq_refl)).
Qed.
Definition log_decl:FLOOKUP Yh(strlit "encode_logs")=Some([(strlit "dst",One);(strlit "logs",One)],(Yi guestFn_encode_logs,One)).
Proof. vm_compute;reflexivity. Qed.
Definition access_decl:FLOOKUP Yh(strlit "tx_put_access_list")=Some([(strlit "dst",One);(strlit "recs",One);(strlit "n",One)],(Yi guestFn_tx_put_access_list,One)).
Proof. vm_compute;reflexivity. Qed.
Definition YatC {F}:@Ydt F(YaW log_table):=
@YatB F Yat5 "encode_logs" guestFn_encode_logs 8 _ _(@YatA F)log_decl(fun n=>Yat3 _ n(@YatA F)).
Definition YatD {F}:@Ydt F(YaW Yat7):=
@YatB F log_table "tx_put_access_list" guestFn_tx_put_access_list 24 _ _(@YatC F)access_decl(fun n=>Yat2 _ n(@YatC F)).
Definition YatE {F}:@Ydt F(YaW Yat9):=YoE Yul(fun m=>@Ydt F(YaW m)) (@YJn F)Yat8 Yat7(@YatD F).
Definition receipt_price:=370039900350725829074299542736655584117228283399293201755731620083791.
Definition YatF:=8379371279692469871749504969089240480138718271064.
Example reflected_encoding_prices:(let m:=Yat9 in map(YaW m)
(map strlit["encode_receipt";"encode_transaction"]))=[Some receipt_price;Some YatF].
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yat9 YaW.
Lemma receipt_budget {F}:@Yci F YI(Yi guestFn_encode_receipt)receipt_price.
Proof.
eapply(@YatE F(strlit "encode_receipt") [(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)]_(Comb[One;One])receipt_price);[vm_compute;reflexivity|].
exact(f_equal(fun xs=>List.hd None xs)reflected_encoding_prices).
Qed.
End Qa5e.
Module Qa5f.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qa5e Qa2k Qoe QcB QbM QcL Qqd Qat QbR QbH QT QN.
Open Scope N_scope.
Import QjZ Qa5b QJ QCt.
Definition YatG:=map strlit["htab_item";"st_le32";"st_le64";"memcpy";"htab_find_leaf";"memeq";
"htab_get";"trap_with";"alloc";"htab_grow";"htab_new_node";"htab_new_leaf";
"htab_first_diff";"htab_new_internal";"htab_set";"record_pre_state_read";"heap_mark";"memzero";
"keccak_f1600";"keccak_absorb_block";"keccak256";"key_to_nibbles";"mpt_fail";"trie_walk";
"trie_lookup";"heap_release";"ws_account_leaf";"rlp_fail";"rlp_read_length";"rlp_item_header";
"scratch_mark";"scratch_release";"rlp_validate_items";"rlp_item_total";"rlp_list_count";"rlp_item_total_unchecked";
"rlp_list_to_slices";"rlp_item";"decode_account_from_leaf";"ws_get_account_optional";"get_pre_tx_account";"idx_start_account";
"u256_eq";"htab_new";"lst_new";"bal_ensure_account";"lst_push";"lst_upsert_idx";
"add_balance_change";"bal_list_remove_idx";"bal_remove_change";"add_nonce_change";"sk_make";"nodedb_lookup";
"ws_get_code";"get_code";"add_code_change";"add_storage_write";"htab_del";"remove_storage_write"].
Definition builder_table:=fold_left Yul YatG(affine_prices 2).
Definition YatH f:=if decide(f=strlit "idx_start_storage")then Some Yasm else YaW builder_table f.
Definition YatI:=YmC YatH 2(Yi guestFn_update_builder_from_tx).
Import panSem.
Import Qau QAb QQ.
Definition YatJ:=13466609398749234128129069229985577902073243865605993752136188641582344820794635952624760536883848892487390.
Example checked_builder_work:YatI=Some YatJ.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh YmC YaW builder_table YatJ Yasm.
Definition YatK {F}:@Ydt F(YaW builder_table):=YoE Yul(fun m=>@Ydt F(YaW m)) (@YJn F)YatG(affine_prices 2) (@Y9j F 2).
End Qa5f.
Module Qi9.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbp Qaa QaN QJ Qam QZA QeD Qa4 Qbf QT QN Qat QaE QcS QfN QcJ QeP QQ.
Open Scope N_scope.
Definition merge_call:prog 64:=Call(Some(None,None)) (strlit "incorporate_tx_into_block") [].
Definition YhS:=Yi guestFn_incorporate_tx_into_block.
Definition merge_mark(p:prog 64):=match p with Seq(Call _ f _)_=>bool_decide(f=strlit "incorporate_tx_into_block")|_=>false end.
Definition YGP:=match prefix_target merge_mark[]YanZ with Some(Seq _ b)=>b|_=>Skip end.
Definition YatL:=before_mark merge_mark YanZ.
Example YatM:prefix_target merge_mark[]YanZ=Some(Seq merge_call YGP).
Proof. reflexivity. Qed.
Definition YatN {F} (settlement entry:state 64 F):=reached YanZ settlement YhS entry/\ exists caller,caller_path merge_mark(Seq merge_call YGP)caller YanZ settlement/\
globals entry=globals caller.
Lemma YatO {F} (s t:state 64 F)k:mapped s ->evaluate(merge_call,s)=(None,t) ->source_work YI merge_call s=Some k ->exists(entry z:state 64 F)ret j,mapped entry/\
evaluate(YhS,entry)=(Some(panSem.Return ret),z) /\ source_work YI YhS entry=Some j/\ globals entry=globals s/\ reached merge_call s YhS entry/\ k=1+j.
Proof.
intros M E W;assert(Fn:FLOOKUP Yh(strlit "incorporate_tx_into_block")=Some([],(YhS,One)))by(vm_compute;reflexivity).
unfold merge_call in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
rewrite Ya7 in W;cbn[work_layer]in W;unfold YhX in W;cbn[extra.OPT_MMAP]in W.
unfold lookup_code in E,W;rewrite(proj1 M),Fn in E,W;cbn[list.ALL_DISTINCT list.ZIP list.LENGTH List.map fst snd]in E,W.
lazymatch type of E with context[bool_decide ?P]=>assert(Ok:bool_decide P=true)by(apply bool_decide_spec;constructor);rewrite Ok in E,W end;cbn[andb]in E,W.
destruct(clock s=?0)eqn:Clock;[discriminate E|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?entry)]=>set(start:=entry)in*end.
destruct(evaluate(YhS,start))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(YaL YI YhS start)as(j&J);rewrite J in W.
assert(Enter:entry_call s(strlit "incorporate_tx_into_block") []YhS FEMPTY One).
{ exists[];split;[reflexivity|split;[unfold lookup_code;rewrite(proj1 M),Fn;cbn[list.ALL_DISTINCT list.ZIP list.LENGTH List.map fst snd];rewrite Ok;reflexivity|apply N.eqb_neq,Clock]]. }
assert(R:reached merge_call s YhS start)by(eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Enter)]).
exists start,z,v,j;split;[exact M|];split;[exact B|];split;[exact J|];split;[reflexivity|];split;[exact R|];injection W as<-;change(1+(j+0)=1+j);lia.
Qed.
Theorem transaction_merge_work {F} (s t:state 64 F)ret k:mapped s ->evaluate(YanZ,s)=(Some(panSem.Return ret),t) ->source_work YI YanZ s=Some k ->exists(cut entry done_ tail last:state 64 F)result pre merge post,evaluate(YatL,s)=(None,cut) /\ source_work YI YatL s=Some pre/\
mapped entry/\ evaluate(YhS,entry)=(Some(panSem.Return result),done_) /\ source_work YI YhS entry=Some merge/\
mapped tail/\ evaluate(YGP,tail)=(Some(panSem.Return ret),last) /\ source_work YI YGP tail=Some post/\
YatN s entry/\ k=pre+1+merge+post.
Proof.
intros M Run W;destruct(YgK _ _ _ _ YatM _ _ _ _ _(reached_root _ s)Run)as(caller&last&Path&R&_&E).
destruct(YaL YI(Seq merge_call YGP)caller)as(suffix&S).
destruct(Yao2 _ _ _ _ _ Path k suffix W S)as(cut&pre&Cut&Pre&Sum).
assert(Mc:mapped caller)by(split;[rewrite(Ylt _ _ _ _ R);exact(proj1 M)|rewrite(YbD _ _ _ _ R);exact(proj2 M)]).
destruct(YaaS merge_call YGP caller last ret suffix(fun a b v Run=>Yiq merge_call eq_refl a b _ Run)E S)as(tail&j&h&Call&J&End&H&Eq).
destruct(YatO _ _ _ Mc Call J)as(entry&z&result&m&Me&B&Cost&Gl&RM& ->).
assert(Origin:YatN s entry)by(split;[eapply Qaa.Yn;[eapply reached_child;[exact R|apply seq_left_run]|exact RM]|exists caller;auto]).
exists cut,entry,z,tail,last,result,pre,m,h;repeat first[assumption|exact(YQ _ _ _ _ Call Mc)|split];lia.
Qed.
End Qi9.
Module Q5X.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qa5e Qa2k Qoe QcB QbM QcL Qqd Qat QbR QbH QT QN.
Open Scope N_scope.
Definition YatP:=261336857795280741362244793799120674793211.
Definition YatQ:=Yat9|+ (strlit "secp256k1_recover",YatP).
Definition YatR:=map strlit["tx_signing_hash_mode";"signing_hash_pre155";"signing_hash_155";"signing_hash_2930";
"signing_hash_1559";"signing_hash_4844";"signing_hash_7702";"signature_recovery_parameters";"recover_transaction_public_key";
"sender_address_from_public_key";"recover_sender_with_chain_id"].
Definition YatS:=fold_left Yul YatR YatQ.
Example recovery_lookup:YaW YaVk(strlit "secp256k1_recover")=Some YatP.
Proof. vm_compute;reflexivity. Qed.
Lemma YatT {F} (m donor:Yos)key value:
@Ydt F(YaW m) -> @Ydt F(YaW donor) ->YaW donor key=Some value ->
@Ydt F(YaW(m|+ (key,value))).
Proof.
intros M D V f ps p sh n Decl Q;unfold YaW in Q;rewrite FLOOKUP_UPDATE in Q.
destruct(decide _)as[->|];[injection Q as<-;exact(D _ _ _ _ _ Decl V)|exact(M _ _ _ _ _ Decl Q)].
Qed.
Definition YatU {F}:@Ydt F(YaW YatQ):=
@YatT F Yat9 YaVk(strlit "secp256k1_recover")YatP(@YatE F) (@YaVl F)recovery_lookup.
Definition YatV {F}:@Ydt F(YaW YatS):=YoE Yul(fun m=>@Ydt F(YaW m)) (@YJn F)YatR YatQ(@YatU F).
End Q5X.
Module Q4X.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QeD Qi9 Q5X QP6 QcB QjZ QbM QcL Qam QZA QbW Qbf QQ Qat QaE QT Qa4 QJ.
Open Scope N_scope.
Definition YatW(first second:Yos)f:=match YaW first f with|Some n=>Some n|None=>YaW second f end.
Definition YatX:=28116707968251753412722821994031952502502221301507882013254952.
Definition YatY:=105255009181132128823045249672994747969344837156524801492451429387648609943807322.
Definition YatZ:=YatX+YatY+32.
Lemma Yata {F} a b:@Ydt F(YaW a) -> @Ydt F(YaW b) ->
@Ydt F(YatW a b).
Proof. intros A B f ps p sh n D Q;unfold YatW in Q;destruct(YaW a f)eqn:L;
[injection Q as<-;exact(A _ _ _ _ _ D L)|exact(B _ _ _ _ _ D Q)]. Qed.
Local Opaque YatS YZB YaW.
Definition Yatb {F}:=@Yata F _ _(@YatV F) (@YaOW F).
Import QbR QU QY.
Definition Yatc {F} (s:state 64 F) (message merge:N):Prop:=exists(entry done_ settlement combine final:state 64 F)out gas left bank result,reached Yai s(Yi guestFn_process_message_call)entry/\ mapped entry/\ evaluate(Yi guestFn_process_message_call,entry)=(Some(panSem.Return(ValWord out)),done_) /\
source_work YI(Yi guestFn_process_message_call)entry=Some message/\
Ya settlement(strlit "gas")gas/\ Yj done_ out 0=panSem.Word left/\
Yj done_ out 56=panSem.Word bank/\ eval settlement YanX=Some(ValWord(gas-left-bank)%w) /\
reached Yai s YanZ settlement/\ globals settlement=globals done_/\ YatN settlement combine/\ mapped settlement/\ mapped combine/\ evaluate(YhS,combine)=(Some(panSem.Return result),final) /\ source_work YI YhS combine=Some merge.
Definition Yatd {F} message merge:=exists s:state 64 F,Yatc s message merge.
End Q4X.
Module Qa5g.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaE QcS Qat QcL QT QN QQ QbR QmB.
Open Scope N_scope.
Import Qau QcT QbM QyA.
Import Ast.
Import Qv8 QbH Qoe QcB QAb Qa0Y QoP.
Local Opaque Yh.
Import Qa3I QzH Qa3L QBJ QJ.
Lemma Yate {F} allow p(s:state 64 F)q u:
@YOp F allow ->arena_check allow p=true ->mapped s ->Y8 s ->child_run p s q u ->Y8 u.
Proof.
intros Env Check M A Child;destruct Child;try exact A.
- cbn[arena_check]in Check;apply Bool.andb_true_iff in Check as[Left Right].
eapply(Yv9 _ Env _ Left);[exact M|exact A|eassumption|exact I].
- cbn[arena_check]in Check. eapply(Yv9 _ Env _ Check(dec_clock s));[exact M|exact A|eassumption|].
destruct H3 as[->| ->];exact I.
- destruct dst as[[kind name]|];discriminate Check.
- cbn[arena_check]in Check;apply Bool.andb_true_iff in Check as[Head Tail].
destruct H as(vs&Args&Lookup&Clock);rewrite(proj1 M)in Lookup.
exact(Env _ Head _ _ _ _ Lookup(dec_clock s)u val M A H0).
Qed.
End Qa5g.
Module Qa5h.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaE QcS Qat QcL QT QN QQ QbR QmB.
Open Scope N_scope.
Import Qau QcT QbM QyA.
Import Ast.
Import Qv8 QbH Qoe QcB QAb Qa0Y QoP.
Local Opaque Yh.
Import Qa3I QzH Qa3L QBJ QJ QCt Qa5g QjZ.
Section OrderedCounter.
Context {F:Type}.
Variable allow:mlstring->bool.
Hypothesis effects:@YOp F allow.
Definition Yatf(_:prog 64) (s:state 64 F) :=Y8 s.
Lemma Yatg(valid:prog 64->state 64 F->Prop)loop(loops:forall g b,arena_check allow b=true ->forall extra,loop g b=Some extra ->YBK valid(While g b) (YI(While g b)+extra)):forall p,arena_check allow p=true ->context_checks valid(arena_check allow)loop p.
Proof.
fix IH 1;intros p Safe;destruct p;split;try exact Safe;cbn[arena_check]in Safe;try exact I;try solve[apply IH,Safe|apply Bool.andb_true_iff in Safe as[L R];split;apply IH;assumption|apply Bool.andb_true_iff in Safe as[L R];apply IH,R|apply loops,Safe].
destruct o as[[dst[[tag[key h]]|]]|];try exact I;destruct dst as[[kind slot]|];discriminate Safe.
Qed.
Lemma Yath callee d:YaN1 Yatf callee ->forall p n,arena_check allow p=true ->YmC callee d p=Some n -> @Y3J F p n.
Proof.
intros env;induction d as[|d IH];intros p n Safe Q s M A r t k E ok W.
all:eapply(@YaN4 F Yatf(arena_check allow)_ _ _ env p n _ Q s r t k A M E ok W).
Unshelve.
all:try exact(fun p s q u=>@Yate F allow p s q u effects).
all:apply Yatg;[|exact Safe].
- intros g b H extra Price st res u j _ Map Run Good Work.
exact(YaED _ _ _ _ st j Price(proj1 Map)Work).
- intros g b H extra Price;cbn[counted_loop_extra]in Price.
destruct(normal_quote_using _ _ b)as[v|]eqn:B in Price;[|discriminate].
eapply(Yaph Yatf);[|exact Price|].
+intros st q u Map Order Step;exact(@Yate F allow(While g b)st q u effects H Map Order Step).
+intros st res u j Order Map;exact(IH _ _ H B st Map Order res u j).
Qed.
End OrderedCounter.
End Qa5h.
Module Qtc.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import QcL QU Qdf QdP Qsw Qa0I Qa0t QbR QQ QbM QaE Qat QmB.
Open Scope N_scope.
Import QJ QCt QjZ.
Import string.
Import mlstring.
Definition scan_keys(g:exp 64) :=match g with|Cmp Less(Var Local i) (Var Local upper)=>Some(i,upper)
|_=>None end.
Fixpoint scan_extra(limit:mlstring->mlstring->option N)callee depth g b:option N:=match depth with|O=>None|S d=>match scan_keys g,normal_quote_using(scan_extra limit callee d)callee b with|Some(i,upper),Some n=>match limit i upper,nested_stride i b with|Some cap,Some 1=>if cap<? dimword 64 then Some((YI(While g b)+n)*cap)else None|_,_=>None end|_,_=>None end end.
Definition scan_quote limit callee depth:=normal_quote_using(scan_extra limit callee depth)callee.
Definition Yati {F} (valid:prog 64->state 64 F->Prop)limit g b:=forall i upper cap,scan_keys g=Some(i,upper) ->limit i upper=Some cap ->forall s v,mapped s ->valid(While g b)s ->eval s g=Some(ValWord v) ->v<>n2w 0 ->exists w,Ya s i w/\ w2n w<cap.
Import Qa5h Qa5g Qau QbH.
Definition YM4 {F} root(start:state 64 F)p s:=reached root start p s/\ Y8 s.
Fixpoint program_ranges {F} (valid:prog 64 ->state 64 F ->Prop)limit(p:prog 64) :Prop:=match p with|While g b=>Yati valid limit g b/\ program_ranges valid limit b|Seq a b|If _ a b=>program_ranges valid limit a/\ program_ranges valid limit b|Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>program_ranges valid limit b|_=>True end.
End Qtc.
Module Qa5i.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qa5e Qa2k Qoe QcB QbM QcL Qqd Qat QbR QbH QT QN.
Open Scope N_scope.
Import QjZ Qa5b QJ QCt Qa3M QF0 QBJ Qa5f.
Definition YTJ:=fold_left YafY(YatG++map strlit["get_pre_tx_storage";"idx_start_storage";"update_builder_from_tx";
"htab_union_into";"merge_tx_into_block"])YagD.
Lemma Yatj {F} : @YOp F YTJ.
Proof. exact(@Yafa F _ _(@YagE F)). Qed.
Example incorporation_arena_checks:
(arena_check YTJ(Yi guestFn_update_builder_from_tx),arena_check YTJ(Yi guestFn_incorporate_tx_into_block))=(true,true).
Proof. vm_compute;reflexivity. Qed.
End Qa5i.
Module Q4J.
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
Import QaZ Q26 QbR QcB QQ Qfi Qat QaE QT QU QoP Qsz QaC QN QYL QaL QcT.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qec QJk Qsw Qa1 QaY Qdf Qa34 QAQ QgZ Qbc QwP Qvk Qa35 Qdi QdO Qae QaH Qaw QaG QaO Qac QZv Qph Qad Qak QgQ Qos QY Qa37 Qa2x Qou Qa0B QbM Ql2 Qgu QcS QMB Qef QiO Qxa QuW QlC QeP QnU Qa38 QdI Qeo Qpm QgA Qa0 QcJ Qap Qmf Qbb Qgy Qa5 Qih Qa2z Qa3F QZ QcY QxO Qh0.
Import Parameters SourceSemantics.
Definition YCT stride:= (2952790016-2701131776-88)/(stride+40)-1.
Lemma Yatk {F} (s:state 64 F)tab keys nodes order pos size stride cap:mapped s ->YdI s tab keys nodes order pos size stride cap ->cap<=YCT stride/\ w2n pos<=YCT stride.
Proof.
intros(_&Dom) ((A&B&C) &D&E&Pos&_& (Valid&_) &_).
rewrite(proj1 WORD_ADD_0),Dom in Valid;destruct(YCp _ Valid)as[Low _].
change(2701131776<=w2n tab)in Low;change(w2n order+(cap+1)*8<=2952790016)in C.
assert(Fits:(cap+1)*(stride+40)<=2952790016-2701131776-88)by nia.
assert(Q:cap+1<=(2952790016-2701131776-88)/(stride+40)).
{ apply N.div_le_lower_bound;[lia|rewrite N.mul_comm;exact Fits]. }
unfold YCT;lia.
Qed.
End Q4J.
Module QT4.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaE QcS Qat QcL QT QN QQ QbR QmB.
Open Scope N_scope.
Import Qau QcT QbM QyA.
Import Ast.
Import Qv8 QbH Qoe QcB QAb Qa0Y QoP.
Local Opaque Yh.
Import Qa3I QzH Qa3L QBJ Qtc Q4J Qa5f.
Definition Yatl(outer inner:N)i upper:=if decide((i,upper)=(strlit "i",strlit "cap"))then Some outer else
if decide((i,upper)=(strlit "j",strlit "icap"))then Some inner else None.
Definition Yatm outer inner:=scan_quote(Yatl outer inner)YatH 2(Yi guestFn_update_builder_from_tx).
Import Qa5i Qa5b QJ.
Local Opaque scan_quote program_ranges Yh builder_table YaW Yasm arena_check YTJ.
Definition Yatn:=543911243972329305311567121819378407443896819840524141007344080031659094824853110.
End QT4.
Module Q4e.
Import Base.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qa5c Qa5Z Qa5f Q4X Qtc Qa5i QT4 QcB QJ QQ QAb QT Qat QbM.
Open Scope N_scope.
Definition Yato:=YatW Yasb builder_table.
Definition Yatp:=Qa3I.YafF Yato(strlit "idx_start_storage")Yasp.
Local Opaque Yasb builder_table Yasp.
Definition Yatq:=293486803080831472088749006331653570459802966806224825713756573228073000.
End Q4e.
Module QUy.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qa5e Qa2k Qoe QcB QbM QcL Qqd Qat QbR QbH QT QN.
Open Scope N_scope.
Import QjZ.
Definition merge_helpers:=map strlit["htab_new";"htab_item";"htab_union_into"].
Definition Yatr:=fold_left Yul merge_helpers(affine_prices 2).
Definition Yats:=YmC(YaW Yatr)2(Yi guestFn_merge_tx_into_block).
Definition Yatt:=6773837220382997435376652345478208597461006057695486526214165273378887374388769.
Example block_merge_quote:Yats=Some Yatt.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yatr affine_prices Yul YaW YmC.
Definition Yatu {F}:@Ydt F(YaW Yatr):=YoE Yul(fun m=>@Ydt F(YaW m)) (@YJn F)merge_helpers(affine_prices 2) (@Y9j F 2).
Theorem Yatv {F}:@Yci F YI(Yi guestFn_merge_tx_into_block)Yatt.
Proof. exact(@YaIa F(YaW Yatr)2(@Yatu F) (Yi guestFn_merge_tx_into_block)Yatt block_merge_quote). Qed.
End QUy.
Module Q5r.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmX QG QT QQ Qau QJ Q0B QrO Qq4 Qnd Qyr.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import QvD QlY QbW QKE Qzy Q3m QxI QN QwD Qis Qit QwE QlE Qnn Q4e QT4 QUy Qtc Qi9.
Definition Yatw:=6+Yatq+Yatt.
End Q5r.
Module Qnx.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import extra.
Import SourceSemantics Parameters.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QJ QqL QBz QjZ Qyr QsR Qo8 QbH Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs Qa5V QTO.
Definition Yatx:=List.map strlit["lst_new";"bal_ensure_account";"add_storage_read";"add_touched_account";"htab_keys";"u256_from_be";"bal_sort_gt"].
Definition Yaty:=fold_left YPk Yatx Yarf.
Definition Yvy f:=match YaW Yaty f with Some n=>Some n|None=>Yas7 f end.
Definition Yatz(sort:N)f:=if bool_decide(f=strlit "sort_elems")then Some sort else Yvy f.
Definition Yau0 sort:=YdL(Yatz sort)(Yi guestFn_sorted_keys32).
Definition Yau1 sort f:=if bool_decide(f=strlit "sorted_keys32")then Yau0 sort else Yatz sort f.
Definition Yau2 sort:=Yarz(Yau1 sort)2(Yi guestFn_bal_encode_account).
Definition Yau3 sort f:=if bool_decide(f=strlit "bal_encode_account")then Yau2 sort else Yau1 sort f.
Definition Yau4 sort:=Yarz(Yau3 sort)2(Yi guestFn_build_block_access_list_rlp).
Import Qqd.
Local Opaque Yarf Yas7.
Lemma Yau5 {F}:@Ydt F(YaW Yaty).
Proof.
unfold Yaty;refine(Yahq YPk(fun m=>@Ydt F(YaW m))Yatx _ Yatx Yarf(fun b H=>H)Yarm).
intros m f Env _;unfold YPk;destruct(FLOOKUP Yh f)as[[ps[b sh]]|]eqn:D;[|exact Env].
destruct(YmC _ _ _)as[j|]eqn:Q;[|exact Env].
exact(Ymx m f ps b sh j Env D(YaIa _ 2 Env b j Q)).
Qed.
Lemma Yau6 {F}:@Ydt F Yvy.
Proof.
intros f ps p sh n D;unfold Yvy;destruct(YaW Yaty f)eqn:B;[intros[= <-];exact(Yau5 _ _ _ _ _ D B)|exact(YasA _ _ _ _ _ D)].
Qed.
Local Opaque Yvy.
Lemma Yau7 {F} root(start:state 64 F)rest name ps p sh quote:YiD root start rest ->FLOOKUP Yh name=Some(ps,(p,sh)) ->
(forall n,quote=Some n ->Yb2 root start p n) ->YiD root start(fun f=>if bool_decide(f=name)then quote else rest f).
Proof.
intros Env Decl Body f args b ret n D;destruct(bool_decide(f=name))eqn:C;[|exact(Env _ _ _ _ _ D)].
apply bool_decide_spec in C;subst f;rewrite Decl in D;injection D as _<- _;exact(Body _).
Qed.
Theorem Yau8 {F} root(start:state 64 F)sort n:Yb2 root start(Yi guestFn_sort_elems)sort ->Yau4 sort=Some n ->Yb2 root start(Yi guestFn_build_block_access_list_rlp)n.
Proof.
intros Sort Q.
assert(E:YiD root start(Yatz sort)).
{ unfold Yatz;refine(Yau7 root start Yvy(strlit "sort_elems")
[(strlit "p",One);(strlit "n",One);(strlit "esz",One);(strlit "kind",One);(strlit "tmp",One)]
(Yi guestFn_sort_elems)One _ _ _ _).
- intros f ps p sh k D P;apply Ye1;exact(Yau6 _ _ _ _ _ D P).
- vm_compute;reflexivity.
- intros k[= <-];exact Sort. }
assert(K:YiD root start(Yau1 sort)).
{ unfold Yau1;refine(Yau7 root start _(strlit "sorted_keys32") [(strlit "t",One);(strlit "tmp",One)]
(Yi guestFn_sorted_keys32) (Comb[One;One])_ E _ _).
- vm_compute;reflexivity.
- intros k P;exact(YN6 root start _ _ E _ _(YTu _)P). }
assert(A:YiD root start(Yau3 sort)).
{ unfold Yau3;refine(Yau7 root start _(strlit "bal_encode_account") [(strlit "dst",One);(strlit "addr",One);(strlit "ad",One);(strlit "tmp",One)]
(Yi guestFn_bal_encode_account)One _ K _ _).
- vm_compute;reflexivity.
- intros k P;exact(Yas2 root start _ 2 K _ _ P). }
exact(Yas2 root start _ 2 A _ _ Q).
Qed.
End Qnx.
Module Qa5j.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QbH QP6 Qa3S Qoe Qqd QcL QbM QcB QN QT QbR QQ Qat QaE.
Open Scope N_scope.
Definition Yau9:=YZB|+ (strlit "compute_jumpdests",Yags).
Definition YauA:=List.map strlit["get_pre_state_account";"acct_is_empty";"is_account_alive";"get_delegated_code_address"].
Definition ready_table:=List.fold_left Yul YauA Yau9.
Definition YauB:=YdL(YaW ready_table) (Yi guestFn_prepare_dispatch).
Definition YauC:=19885858311591827617579760673718272046076810437319864443564883.
Example checked_dispatch_prep:YauB=Some YauC.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YZB YaW Yul.
Lemma YauD {F}:@Ydt F(YaW ready_table).
Proof.
assert(JD:FLOOKUP Yh(strlit "compute_jumpdests")=Some([(strlit "code",panLang.One);(strlit "n",panLang.One)],(Yi guestFn_compute_jumpdests,panLang.One)))by(vm_compute;reflexivity).
pose proof(@Ymx F _ _ _ _ _ _ YaOW JD Yagt)as Seed.
exact(YoE Yul(fun t=>@Ydt F(YaW t)) (@YJn F)YauA Yau9 Seed).
Qed.
Theorem YauE {F}:@Yci F YI(Yi guestFn_prepare_dispatch)YauC.
Proof. exact(@Ye8 F(YaW ready_table)YauD _ _ checked_dispatch_prep). Qed.
End Qa5j.
Module Qa5k.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdf QcL QQ Qfi QoA QyX QdP QnG.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import Qh0 QYL QaC Qg5 Qo8.
Import QaO QRN QZ QV0 QbR Qat QaE.
Import string.
Import mlstring.
Import Ast.
Import QV0 QbR Qat QaE Q5N QT Qsw.
Definition YOs:=match Q5N.first_while(Yi guestFn_set_delegation)with|Some(g,b)=>While g b|None=>Skip end.
Definition YEl:=match YOs with While _ b=>b|_=>Skip end.
Definition YauF:=indexed_address(strlit "auths")(strlit "i")120.
Local Opaque evaluate.
Lemma YauG {F} (s t:state 64 F):mapped s ->evaluate(YEl,s)=(None,t) ->exists w,eval s YauF=Some(ValWord w) /\ sourceBase<=w2n w<heapEnd.
Proof.
intros M E;destruct(YdV _ _ _ _ _ _ E)as(v&u&A&Next&_).
change(eval s YauF=Some v)in A.
destruct(Ya7G s(strlit "auths") (strlit "i")120 v A)as(p&i&P&I& ->).
destruct(YdV _ _ _ _ _ _ Next)as(z&u1&_&Next1&_).
destruct(YdV _ _ _ _ _ _ Next1)as(cid&u2&Read&_).
exists(Ygr p i 120);split;[exact A|].
cbn[eval is_wf_shape extra.OPT_MMAP set_var set_locals locals]in Read;rewrite !FLOOKUP_UPDATE in Read.
cbn in Read;rewrite ?(proj1 WORD_ADD_0)in Read;unfold mem_load in Read;cbn[mem_load_f]in Read.
destruct(classical_dec _)as[D|]in Read;[|discriminate Read].
change(memaddrs s(Ygr p i 120))in D;rewrite(proj2 M)in D;destruct(YCp _ D);lia.
Qed.
Lemma YauH w:sourceBase<=w2n w<heapEnd ->Ywv(w+n2w 120)%w 120<Ywv w 120.
Proof.
intro Room;unfold Ywv;rewrite Yq by(change(dimword 64)with 18446744073709551616;change(2701131776<=w2n w<33806089704)in Room;lia).
rewrite !N.max_r by lia;lia.
Qed.
Lemma YauI {F} price:@Yci F YI YEl price ->
@Yci F YI YOs(YI YOs+(YI YOs+price)*Yjt 120).
Proof.
intros Price s r t k M E Good W.
set(rank:=fun st:state 64 F=>1+match eval st YauF with Some(Val(Word w))=>Ywv w 120|_=>0 end).
set(g:=Cmp Less(Var Local(strlit "i")) (Var Local(strlit "n")):exp 64).
change(evaluate(While g YEl,s)=(r,t))in E;change(source_work YI(While g YEl)s=Some k)in W.
assert(C:k<=YI YOs+(YI YOs+price)*rank s).
{ eapply(Ynt YI g YEl(fun st n=>mapped st/\ n=rank st)price);
[|exact(conj M eq_refl)|exact E|exact Good|exact W].
intros st n v res u[Map ->]G NZ Cl Run Ok;split;[intros h H;exact(Price(dec_clock st)_ _ h Map Run Ok H)|].
destruct(Ya0S _ _ _ _ G NZ)as(i&I&Rng).
pose proof(YhO(strlit "i")YEl 1 eq_refl(dec_clock st)i I)as Delta;rewrite Run in Delta.
destruct res as[rr|];[destruct rr|];try solve[unfold rank;lia|contradiction].
destruct(YauG(dec_clock st)u Map Run)as(w&A&Room).
destruct(Ya7G(dec_clock st) (strlit "auths") (strlit "i")120 _ A)as(p&idx&P&Ix&Eq);injection Eq as ->.
change(Ya st(strlit "i")idx)in Ix;unfold Ya in Ix;rewrite I in Ix;injection Ix as<-.
pose proof(YhO(strlit "auths")YEl 0 eq_refl(dec_clock st)p P)as Same;rewrite Run,(proj1 WORD_ADD_0)in Same.
exists(rank u);split;[|split;[exact(YQ _ _ _ _ Run Map)|reflexivity]].
unfold rank,YauF;rewrite(YuA u _ _ _ _ 120 Same Delta),Ya9g.
change(1*120)with 120;unfold dec_clock in A;rewrite eval_set_clock in A;unfold YauF in A;rewrite A;apply N.add_lt_mono_l,YauH,Room. }
eapply N.le_trans;[exact C|];apply N.add_le_mono_l,N.mul_le_mono_l;unfold rank,Yjt.
destruct(eval s _)as[[[w]| |]|];try lia;unfold Ywv;apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.
Local Lemma signed_auth_guard {F} (s:state 64 F)i n w:Ya s(strlit "i")i ->Ya s(strlit "n")n ->eval s(Cmp Less(Var Local(strlit "i")) (Var Local(strlit "n")))=Some(ValWord w) ->w<>n2w 0 ->Yfa i<Yfa n.
Proof.
intros I N;cbn[eval];rewrite I,N;cbn[word_cmp ValWord];rewrite word_lt_Zs.
destruct(Z.ltb_spec(Zs i)(Zs n));intros[= <-]NZ;[pose proof(signed_index_Z i);pose proof(signed_index_Z n);lia|contradiction].
Qed.
 
End Qa5k.
Module Qa5l.
Import Base.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import Qa5j Qa5k Q5X QbH QcL QcB Qoe Qqd QbM QN QT QbR Qat QaE Qh0.
Open Scope N_scope.
Definition YauJ:=261336857797455640426627111701187798234936.
Example recover_authority_quote:YdL(YaW YatS)(Yi guestFn_recover_authority)=Some YauJ.
Proof. vm_compute;reflexivity. Qed.
Definition YauK:=ready_table|+ (strlit "recover_authority",YauJ).
Definition YauL:=List.map strlit["is_valid_delegation";"validate_authorization_checks";"account_exists";"set_code";"increment_nonce"].
Definition YauM:=fold_left Yul YauL YauK.
Local Opaque YaW ready_table YatS Yul.
Lemma YauN {F}:@Ydt F(YaW YauM).
Proof.
assert(Fn:FLOOKUP Yh(strlit "recover_authority")=Some([(strlit "auth",One)],(Yi guestFn_recover_authority,One)))by(vm_compute;reflexivity).
pose proof(@Ye8 F _ YatV _ _ recover_authority_quote)as R.
pose proof(@Ymx F _ _ _ _ _ _ YauD Fn R)as S.
exact(YoE Yul(fun t=>@Ydt F(YaW t)) (@YJn F)YauL YauK S).
Qed.
Definition YauO:=YdL(YaW YauM)YEl.
Definition YauP(price:N) (g:exp 64) (b:prog 64):=Some((YI(While g b)+price)*Yjt 120).
Definition YauQ price:=normal_quote_using(YauP price)(YaW YauM)(Yi guestFn_set_delegation).
Definition item_price:=25591743792530026171871010946008750840926254800628651894652906.
Definition YauR:=6633584315506222343477922255396674188764548999776063479588905761232936.
Example checked_authorizations:(YauO,YauQ item_price)=(Some item_price,Some YauR).
Proof. vm_compute;reflexivity. Qed.
Theorem YauS {F}:@Yci F YI(Yi guestFn_set_delegation)YauR.
Proof.
pose proof(f_equal fst checked_authorizations)as Quote;change(YauO=Some item_price)in Quote.
pose proof(@Ye8 F(YaW YauM)YauN YEl item_price Quote)as Item.
refine(@YBq _ _ _ YauN _ _ _(f_equal snd checked_authorizations)).
unfold Yi;cbn[guestFn_set_delegation body loop_obligations].
repeat split;intros extra[= <-];exact(YauI item_price Item).
Qed.
End Qa5l.
Module QQJ.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdf QcL QQ Qfi QoA QyX QdP QnG.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import Qh0 QYL QaC Qg5 Qo8.
Import string.
Import mlstring.
Import QN QT Qgu.
Import Ast.
Import Qyo QaZ Qyv QkK QlQ Q26 QcL QaO QBw Qec QBV Qa0 QaC Qad Qaw Qa12 QaY QfT Qdr.
Lemma YauT {F} origin base size(s:state 64 F) :size+32<dimword 64 ->YAO(YAO 0 size 32)size 8=size ->YaGi origin base size 0 s ->w2n base+size<=dimword 64 ->YHs(Seq(chunk(strlit "i") (strlit "n")32(wide_block zero_parts))
(chunk(strlit "i") (strlit "n")8(word_block zero_parts)))s(YaGi origin base size size).
Proof.
intros Fit End[C R]room;apply YaGU;eapply YaGb.
- exact(YaGV _ _ 32(wide_block zero_parts)size(YaGW origin base size) (fun st H=>H)ltac:(lia)ltac:(lia)
(fun x st more cur region=>YaGe origin base size st x cur region more room)0 s ltac:(lia)C R).
- intros u[Cur Region];change(cursor u(strlit "i") (strlit "n") (YAO 0 size 32)size)in Cur.
pose proof(YaGV _ _ 8(word_block zero_parts)size(YaGW origin base size) (fun st H=>H)ltac:(lia)ltac:(lia)
(fun x st more cur region=>YaGf origin base size st x cur region more room) (YAO 0 size 32)u ltac:(apply Ya0X;lia)Cur Region)as Done.
rewrite End in Done;exact Done.
Qed.
Lemma YauU {F} (s t:state 64 F)size base value:size+32<dimword 64 ->YAO(YAO 0 size 32)size 8=size ->Ya s(strlit "dst")base ->Ya s(strlit "n") (n2w size) ->aligned 3 base ->w2n base+size<=dimword 64 ->evaluate(Yi guestFn_memzero,s)=(Some(panSem.Return value),t) ->value=ValWord(n2w 0) /\ globals t=globals s/\ forall a,Yxi base size a ->memory t a=memory s a.
Proof.
intros Fit End D N A room E;change(Yi guestFn_memzero)with(Y4j(strlit "i") (strlit "n")zero_parts)in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v&u& [= <-] &B& ->).
set(entry:=set_var(strlit "i") (ValWord(n2w 0))s)in B.
assert(start:YaGi s base size 0 entry)by(unfold YaGi,cursor,YaGW,entry,Ya;cbn[set_var set_locals locals memory globals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity).
pose proof(YauT s base size entry Fit End start room)as passes.
destruct(YaGg(If(alignment_test zero_parts) (Seq(chunk(strlit "i") (strlit "n")32(wide_block zero_parts)) (chunk(strlit "i") (strlit "n")8(word_block zero_parts)))panLang.Skip)_ entry _ _(YaGi s base size size)ltac:(unfold YHs;rewrite Yr8;[exact passes|apply YaGk with(base:=base);[exact(proj1(proj2 start))|exact A]])B)as(mid& [cur[dst[glob same]]] &tail).
unfold scan_suffix in tail;do 2(rewrite(evaluate_eqn(Seq _ _))in tail;cbn[evaluate_body]in tail;rewrite fix_clock_evaluate in tail;match type of tail with context[evaluate(?lp,mid)] =>let skip:=fresh in assert(skip:evaluate(lp,mid)=(None,mid))by(apply YaGh;first[rewrite(YY9 mid _ _ 8 true size size cur ltac:(lia)ltac:(lia)ltac:(discriminate))|rewrite(YY9 mid _ _ 1 false size size cur ltac:(lia)ltac:(lia)ltac:(reflexivity))];match goal with|- context[?a<=? ?b]=>destruct(N.leb_spec a b);[lia|reflexivity]end);rewrite skip in tail end).
rewrite evaluate_eqn in tail;cbn[result_expr zero_parts Y3Z guestFn_memzero body evaluate_body eval]in tail;destruct(_<=?_)in tail;[injection tail as<- <-;repeat split;assumption|discriminate].
Qed.
Lemma Y48 {F} (s z:state 64 F)size base pc ls sh value:size+32<dimword 64 ->YAO(YAO 0 size 32)size 8=size ->code s=Yh ->lookup_code(code s) (strlit "memzero") [ValWord base;ValWord(n2w size)]=Some(pc,(ls,sh)) ->aligned 3 base ->w2n base+size<=dimword 64 ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),z) ->globals z=globals s/\ forall a,Yxi base size a ->memory z a=memory s a.
Proof.
intros Fit End C L A room E;unfold lookup_code in L;rewrite C,YWO in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate].
apply(YauU _ _ size base _)in E;[exact(proj2 E)|exact Fit|exact End| | |exact A|exact room].
all:unfold Ya;change(locals(set_locals _ _))with(FEMPTY|+ (strlit "dst",ValWord base) |+ (strlit "n",ValWord(n2w size)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QQJ.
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
Import QT QN QU Qa12 QQJ QaL QaG Qa0 QbJ QaC.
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
destruct(YbK s t _(Const(n2w 0))_(n2w 0)Addr eq_refl E)as(_&New&Old).
pose proof(proj1(Ybl _ _ _ _ E))as L;split;[unfold Ya;rewrite L;exact D|split;[unfold Ya;rewrite L;exact I|]].
intros k K;destruct(decide((base+n2w(8*k))%w=(base+n2w(8*(j+off)))%w))as[Eq|Diff];[rewrite Eq;exact New|].
rewrite Old by exact Diff;apply Z;destruct(N.eq_dec k(j+off));[subst;contradiction|lia].
Qed.
Definition Yaua:prog 64:=Seq(YauX 0)(Seq(YauX 8)(Seq(YauX 16)(Seq(YauX 24)
(Assign Local(strlit "i")(increment(strlit "i")(n2w 32)))))).
Example reflected_wide_zero:wide_block Qa12.zero_parts=Yaua.
Proof. reflexivity. Qed.
Lemma Yaub {F} (s t:state 64 F)base j:Ya s(strlit "dst")base ->Ya s(strlit "i")(n2w(8*j)) ->YauV s base j ->evaluate(Yaua,s)=(None,t) ->YauV t base(j+4).
Proof.
intros D I Z E;unfold Yaua in E.
replace j with(j+0)in Z at 1 by lia.
let rec stores n:=lazymatch type of E with evaluate(Seq(YauX ?offset)_,?st)=(None,t)=>let mid:=fresh "mid" in let Step:=fresh "Step" in let More:=fresh "More" in destruct(Ya3 _ _ _ _ E)as(mid&Step&More);clear E;rename More into E;let Next:=fresh "Next" in assert(Next:YauV st base(j+n))by(replace(j+n)with ltac:(lazymatch type of Z with YauV _ _ ?k=>exact k end)by lia;exact Z);pose proof(YauZ st mid base j n D I Next Step)as[D' [I' Z']];clear D I Z Next Step;rename D' into D,I' into I,Z' into Z;let m:=eval vm_compute in(n+1)in stores m|_=>idtac end in stores 0.
destruct(YcY _ _ _ _ E)as(v&_& ->);replace(j+4)with(j+3+1)by lia;exact Z.
Qed.
Import QaZ Qyv QaY Qdr QZ QfT.
End Qa5m.
Module Qa5n.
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
Import QT QN QU Qa12 QQJ QaL QaG Qa0 QbJ QaC.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa5m QaZ Qyv QaY Qdr QZ QfT.
Definition Yauc {F} origin base size(s:state 64 F):=YaGW origin base size s/\ exists j,8*j<=size/\Ya s(strlit "i")(n2w(8*j)) /\YauV s base j.
Lemma Yaud {F} origin base size x width(s:state 64 F)body:0<width ->size+32<dimword 64 ->x+8*width<=size ->cursor s(strlit "i")(strlit "n")x size ->Yauc origin base size s ->YHs body s(fun u=>cursor u(strlit "i")(strlit "n")(x+8*width)size/\YaGW origin base size u) ->
(forall j u,Ya s(strlit "dst")base ->Ya s(strlit "i")(n2w(8*j)) ->YauV s base j ->evaluate(body,s)=(None,u) ->YauV u base(j+width)) ->YHs body s(fun u=>cursor u(strlit "i")(strlit "n")(x+8*width)size/\Yauc origin base size u).
Proof.
intros Width Fits More Cur(Region&j&Small&Index&Z)Step Values.
assert(Eq:x=8*j).
{ pose proof(proj1 Cur)as I;unfold Ya in Index,I;rewrite Index in I;injection I as G.
change((8*j)mod dimword 64=x mod dimword 64)in G;rewrite !N.mod_small in G by lia;lia. }
unfold YHs in*;destruct(evaluate(body,s))as[[res|]u]eqn:E;[destruct res;exact Step|].
destruct Step as(C&R);split;[exact C|split;[exact R|exists(j+width);split;[lia|split]]].
- replace(8*(j+width))with(x+8*width)by lia;exact(proj1 C).
- exact(Values j u(proj1 Region)Index Z eq_refl).
Qed.
Lemma Yaue {F} (s t:state 64 F)base j:Ya s(strlit "dst")base ->Ya s(strlit "i")(n2w(8*j)) ->YauV s base j ->evaluate(word_block zero_parts,s)=(None,t) ->YauV t base(j+1).
Proof.
intros D I Z E;change(evaluate(Seq(YauX 0)(Assign Local(strlit "i") (increment(strlit "i")(n2w 8))),s)=(None,t))in E.
destruct(Ya3 _ _ _ _ E)as(u&Store&Assign).
replace j with(j+0)in Z at 1 by lia.
destruct(YauZ s u base j 0 D I Z Store)as(_&_&More).
destruct(YcY _ _ _ _ Assign)as(v&_& ->);rewrite N.add_0_r in More;exact More.
Qed.
Lemma Yauf {F} origin base size(s:state 64 F):size+32<dimword 64 ->YAO(YAO 0 size 32)size 8=size ->cursor s(strlit "i")(strlit "n")0 size ->Yauc origin base size s ->w2n base+size<=dimword 64 ->YHs(Seq(chunk(strlit "i")(strlit "n")32(wide_block zero_parts))(chunk(strlit "i")(strlit "n")8(word_block zero_parts)))s(fun u=>cursor u(strlit "i")(strlit "n")size size/\Yauc origin base size u).
Proof.
intros Fit End C Before Room;apply YaGU;eapply YaGb.
- refine(YaGV _ _ 32 _ size(Yauc origin base size) (fun st H=>H)ltac:(lia)Fit _ 0 s ltac:(lia)C Before).
intros x st Cap Cur Z;eapply(Yaud _ _ _ _ 4);[lia|exact Fit|exact Cap|exact Cur|exact Z| |].
+exact(YaGe origin base size st x Cur(proj1 Z)Cap Room).
+intros;rewrite reflected_wide_zero in*;eapply Yaub;eassumption.
- intros u[Cur Z];pose proof(YaGV _ _ 8(word_block zero_parts)size(Yauc origin base size) (fun st H=>H)ltac:(lia)ltac:(lia)ltac:(intros x st Cap Cx Out;eapply(Yaud _ _ _ _ 1);
[lia|exact Fit|exact Cap|exact Cx|exact Out|exact(YaGf origin base size st x Cx(proj1 Out)Cap Room)|exact(fun j u=>Yaue st u base j)])
(YAO 0 size 32)u ltac:(apply Ya0X;lia)Cur Z)as Done;rewrite End in Done;exact Done.
Qed.
Theorem Yaug {F} size(s t:state 64 F)base v:size+32<dimword 64 ->YAO(YAO 0 size 32)size 8=size ->Ya s(strlit "dst")base ->Ya s(strlit "n")(n2w size) ->aligned 3 base ->w2n base+size<=dimword 64 ->evaluate(Yi guestFn_memzero,s)=(Some(panSem.Return v),t) ->YauV t base(size/8).
Proof.
intros Fit End D N A Room E;change(Yi guestFn_memzero)with(Y4j(strlit "i")(strlit "n")Qa12.zero_parts)in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v0&u& [= <-] &Body& ->).
set(entry:=set_var(strlit "i")(ValWord(n2w 0))s)in Body.
assert(C:cursor entry(strlit "i")(strlit "n")0 size)by(unfold cursor,entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Dst:Ya entry(strlit "dst")base)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Zero:Yauc s base size entry).
{ split;[split;[exact Dst|split;reflexivity]|exists 0;split;[lia|split;[exact(proj1 C)|intros j J;lia]]]. }
pose proof(Yauf s base size entry Fit End C Zero Room)as Pass.
destruct(YaGg(If(alignment_test Qa12.zero_parts)(Seq(chunk(strlit "i")(strlit "n")32(wide_block Qa12.zero_parts))(chunk(strlit "i")(strlit "n")8(word_block Qa12.zero_parts)))panLang.Skip)_ entry _ _(fun u=>cursor u(strlit "i")(strlit "n")size size/\Yauc s base size u)ltac:(unfold YHs;rewrite Yr8;[exact Pass|apply YaGk with(base:=base);assumption])Body)as(mid& [Cur Data] &Tail).
unfold scan_suffix in Tail;do 2(rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail;match type of Tail with context[evaluate(?lp,mid)]=>let Sk:=fresh in assert(Sk:evaluate(lp,mid)=(None,mid))by(apply YaGh;first[rewrite(YY9 mid _ _ 8 true size size Cur ltac:(lia)ltac:(lia)ltac:(discriminate))|rewrite(YY9 mid _ _ 1 false size size Cur ltac:(lia)ltac:(lia)ltac:(reflexivity))];match goal with|-context[?a<=? ?b]=>destruct(N.leb_spec a b);[lia|reflexivity]end);rewrite Sk in Tail end).
rewrite evaluate_eqn in Tail;cbn[result_expr Qa12.zero_parts Y3Z guestFn_memzero body evaluate_body eval]in Tail.
destruct(_<=?_)in Tail;[injection Tail as<- <-|discriminate Tail].
destruct Data as(_&j&Small&Index&Z);pose proof(proj1 Cur)as I.
unfold Ya in I;rewrite Index in I;injection I as Eq;change((8*j)mod dimword 64=size mod dimword 64)in Eq.
rewrite !N.mod_small in Eq by lia;replace(size/8)with j by lia;exact Z.
Qed.
End Qa5n.
Module QbT.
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
Import Qa5n Qa5m Qhi Qau QT QN QQ Qay Qdr QQJ QU QY QJ QaN Qam QbW QcJ Qa4.
Open Scope N_scope.
Local Opaque Yh evaluate.
Definition YtE:prog 64:=Call(Some(Some(Global,strlit "bo"),None))(strlit "alloc")[Const(n2w 88)].
Definition Yp7:prog 64:=Call(Some(None,None))(strlit "memzero")[Var Global(strlit "bo");Const(n2w 88)].
Definition Ysj:=match YiU with Dec _ _ _(Dec _ _ _(Seq _(Seq _ q)))=>q|_=>Skip end.
Definition Yas:=Seq YtE(Seq Yp7 Ysj).
Definition Yh2(p:prog 64):=match p with Seq(Call(Some(Some(Global,k),None))f _)_=>bool_decide(k=strlit "bo" /\ f=strlit "alloc")|_=>false end.
End QbT.
Module QRm.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast GasLimit.
Import QU Q6l Qak Qpb QY Qaw QT QN QcV Qah Qa3D.
Open Scope N_scope.
Definition Ykh key off:exp 64:=panLang.Load One(increment key(n2w off)).
Lemma Yauh {F} (s:state 64 F)a b left:eval s a=Some(ValWord left) ->eval s(Cmp NotEqual a b)=Some(ValWord(n2w 0)) ->eval s b=Some(ValWord left).
Proof.
intros A;cbn[eval];rewrite A;destruct(eval s b)as[[[right]| | ]|];try discriminate.
cbn[word_cmp];destruct(decide(left=right))as[->|D];[reflexivity|].
cbn[ValWord];destruct(bool_decide(left=right))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|discriminate].
Qed.
 
End QRm.
