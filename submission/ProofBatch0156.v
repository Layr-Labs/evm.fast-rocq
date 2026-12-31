From Candidate Require Import ProofBatch0005 ProofBatch0000 ProofBatch0003 ProofBatch0002 ProofBatch0007 ProofBatch0001 ProofBatch0010 ProofBatch0004 ProofBatch0013 ProofBatch0012 ProofBatch0006 ProofBatch0014 ProofBatch0011 ProofBatch0009 ProofBatch0035 ProofBatch0083 ProofBatch0018 ProofBatch0015 ProofBatch0077 ProofBatch0019 ProofBatch0119 ProofBatch0154 ProofBatch0155 ProofBatch0017 ProofBatch0120 ProofBatch0041 ProofBatch0043 ProofBatch0034 ProofBatch0042 ProofBatch0063 ProofBatch0022 ProofBatch0045 ProofBatch0020 ProofBatch0044 ProofBatch0021 ProofBatch0065 ProofBatch0152 ProofBatch0153 ProofBatch0151 ProofBatch0085 ProofBatch0073 ProofBatch0059 ProofBatch0025 ProofBatch0047 ProofBatch0040 ProofBatch0055 ProofBatch0064 ProofBatch0054 ProofBatch0086 ProofBatch0072 ProofBatch0066 ProofBatch0082 ProofBatch0067 ProofBatch0057 ProofBatch0023 ProofBatch0080 ProofBatch0028 ProofBatch0024 ProofBatch0145 ProofBatch0094 ProofBatch0096 ProofBatch0106 ProofBatch0113 ProofBatch0060 ProofBatch0058 ProofBatch0090 ProofBatch0078 ProofBatch0089 ProofBatch0084 ProofBatch0092 ProofBatch0091 ProofBatch0039 ProofBatch0093 ProofBatch0056 ProofBatch0037 ProofBatch0036 ProofBatch0008 ProofBatch0026 ProofBatch0081 ProofBatch0033 ProofBatch0062 ProofBatch0061 ProofBatch0053 ProofBatch0046 ProofBatch0052 ProofBatch0049 ProofBatch0038 ProofBatch0029 ProofBatch0032 ProofBatch0050 ProofBatch0051 ProofBatch0095 ProofBatch0101 ProofBatch0100 ProofBatch0121 ProofBatch0107 ProofBatch0108 ProofBatch0102 ProofBatch0122 ProofBatch0123 ProofBatch0125 ProofBatch0129 ProofBatch0138 ProofBatch0069 ProofBatch0071 ProofBatch0098 ProofBatch0139 ProofBatch0126 ProofBatch0140 ProofBatch0087 ProofBatch0142 ProofBatch0128 ProofBatch0133 ProofBatch0116 ProofBatch0131 ProofBatch0097 ProofBatch0076 ProofBatch0030 ProofBatch0031 ProofBatch0070 ProofBatch0074 ProofBatch0079 ProofBatch0124 ProofBatch0075 ProofBatch0127 ProofBatch0088 ProofBatch0099 ProofBatch0134 ProofBatch0068 ProofBatch0146 ProofBatch0118 ProofBatch0143 ProofBatch0112 ProofBatch0104 ProofBatch0105 ProofBatch0114 ProofBatch0115 ProofBatch0144 ProofBatch0103 ProofBatch0132 ProofBatch0110 ProofBatch0111 ProofBatch0117.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.InitE Require Challenge SourceSemantics NatE SubmissionModel Observations SourceAllocation Parameters.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib Require Lia List NArith Relations ZArith.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Stdlib.Sorting Require Permutation.
From Galette.cakeml.compiler.backend Require wordLang.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
Module Qki.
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
Import Qbb Qao Qa6 QuP Qab QbY QaR QfC QN QT Qbe QbQ.
Import FrameIterationWork QJ.
Import QdW Qfc Qii Qf5 QnI Qmy QkB Qgr.
Open Scope N_scope.
Import Qx7.
  Definition YCf:N:=186509966605924430386.
Definition Ykes:N:=108292931407104013087.
Definition Yket:N:=6000000000000100.
Definition Yfe:list(mlstring*N):=[fact "destroy_storage" YCf;fact "htab_union_into" Ykes;fact "htab_truncate" (2^48);fact "state_restore" 27073245761285128199;fact "calculate_blob_gas_price" Yket;fact "decode_witness_to_mpt" 8612008928130364014798].
Definition open_ranges:list rng:=[(0,83);(86,239);(240,240);(241,241);(242,242);(243,243);(244,244);(245,245);(246,253);(254,2^64-1)].
Definition Yei(o:option N)n:bool:=match o with Some k=>k=?n|None=>false end.
Lemma YeG o n:Yei o n=true ->o=Some n.
Proof. destruct o as[k|];[|discriminate];intro H;apply N.eqb_eq in H;subst k;reflexivity. Qed.
Definition Ykeu:N:=1123001739358340616724.
Definition Ykev:N:=15224547099861900660579.
Definition Ykew:N:=32448573011986705955934.
Definition Ykex:N:=799777220828265598711050.
Definition Ykey:N:=96692463168492412501954300170.
Lemma Ykez:andb(andb(andb(Yei(YkeQ Yfe[84;85]open_ranges)Ykeu) (Yei(Ydr(YaN(Yb8 Yfe))Ybq)Ykev)) (Yei(round_price Yfe)Ykew)) (andb(Yei(Ykei Yfe 2144)Ykex) (Yei(Ykei Yfe(2^64))Ykey))=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque YkeQ Yb8 YaN normal_quote_using round_price Ykei Ybq.
Lemma totals:YkeQ Yfe[84;85]open_ranges=Some Ykeu/\Ydr(YaN(Yb8 Yfe))Ybq=Some Ykev/\round_price Yfe=Some Ykew/\ Ykei Yfe 2144=Some Ykex/\Ykei Yfe(2^64)=Some Ykey.
Proof.
pose proof Ykez as H;apply andb_true_iff in H as[H H2];apply andb_true_iff in H as[H H3];apply andb_true_iff in H as[H0 H1];apply andb_true_iff in H2 as[H4 H5].
exact(conj(YeG _ _ H0) (conj(YeG _ _ H1) (conj(YeG _ _ H3) (conj(YeG _ _ H4) (YeG _ _ H5))))).
Qed.
Lemma Yeq {F} root(start:state 64 F)f p n:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit f))=Some p ->Yb0 root start p n ->Ya9 root start(fact f n).
Proof. intros D B ps q sh E;cbn[fact fst snd]in*;rewrite E in D;cbn in D;injection D as<-;exact B. Qed.
    End Qki.
Module Ql7.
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
Import Qbb Qao Qa6 QuP Qab QbU Qrh QaA QbY Qbd QgM Qlk Qcn QaF QaR QfC Qap QN QT QQ.
Import FrameIterationWork QJ.
Import QdW Qfc Qii Qf5 QnI Qln Qny Qwv QkB Qgr.
Open Scope N_scope.
Import Qrh QAz QQ Qki Qc6 QcL Qwz QiX Qf5 Qfc.
Import QaF FrameIterationWork Qcn Qab.
Open Scope N_scope.
  Definition tops(f:string):list rng:=match FLOOKUP Yi(strlit f)with Some(ps,_)=>List.map(fun _=>top)ps|None=>[]end.
Definition YOw:list(mlstring*list rng):=Eval vm_compute in List.map(fun f=>(strlit f,tops f)) ["increment_nonce";"move_ether";"frame_prologue";"frame_start"]++ [(strlit "start_child",[top;(1,1);top;top;top;top;top;top])]++List.map(fun f=>(strlit f,tops f)) ["generic_call";"op_call";"op_callcode";"op_delegatecall";"op_staticcall";"op_selfdestruct"].
Definition Yff C T X fuel l R:list YbU:=List.fold_left(fun R a=>YkV3 C T X R fuel a)l R.
Local Opaque YkV3 Yi evaluate source_work.
Lemma Ynw {F:Type} root(start:state 64 F)C T X fuel l:(forall f args out,T f args=Some out ->Yw6 root start f args out) ->YCW root start X ->forall R,List.Forall(Ycq C root start)R ->List.Forall(Ycq C root start) (Yff C T X fuel l R).
Proof. intros Ts Xs;induction l as[|a l IH];intros R E;[exact E|unfold Yff in*;cbn[List.fold_left];apply IH;exact(YkV4 C T X R root start Ts Xs E fuel a)]. Qed.
Definition Ykf0 C m:list YbU:=Yff C(known m sharp_rows)Yfb 200 YOw[].
Definition YJk C m R a:option N:=walk C(known m sharp_rows)Yfb R 200[(strlit "op",a)]dispatcher.
Fixpoint most_of(g:rng ->option N) (rs:list rng):option N:=match rs with[]=>Some 0|a::r=>match g a,most_of g r with Some x,Some y=>Some(N.max x y)|_,_=>None end end.
Definition Yyg C m R:=most_of(YJk C m R).
Definition Ykf1 C P skip rs:option N:=if List.forallb(fun v=>orb(listed skip v) (List.existsb(fun a=>insideb a v)rs))YkeF then let m:=Yb8 P in option_map(N.add 139) (Yyg C m(Ykf0 C m)rs)else None.
Lemma YDW g rs c a:most_of g rs=Some c ->List.In a rs ->exists x,g a=Some x/\x<=c.
Proof.
revert c;induction rs as[|b l IH];intros c Q Ia;[destruct Ia|];cbn[most_of]in Q.
destruct(g b)as[x|]eqn:X;[|discriminate Q];destruct(most_of g l)as[y|];[|discriminate Q];injection Q as<-.
destruct Ia as[->|Ia];[exists x;split;[exact X|apply N.le_max_l]|].
destruct(IH y eq_refl Ia)as(x' &X' &L);exists x';split;[exact X'|exact(N.le_trans _ _ _ L(N.le_max_r _ _))].
Qed.
Local Opaque evaluate source_work Yi Yqd sharp_rows Yfb walk Yb8 YkV3 known.
Section Round.
Context {F:Type} (root:prog 64) (start:state 64 F).
Lemma Yi1 P:List.Forall(Ya9 root start)P ->forall f args out,known(Yb8 P)sharp_rows f args=Some out ->Yw6 root start f args out.
Proof. intro G;exact(YkUc root start Yqd(Yb8 P)sharp_rows YHT(YHA root start P G) (YQS F)). Qed.
Lemma YjR:YCW root start Yfb.
Proof. exact(YkUe root start Yfb YkeO). Qed.
Lemma Ykf2 C P:List.Forall(Ya9 root start)P ->List.Forall(Ycq C root start) (Ykf0 C(Yb8 P)).
Proof.
intro G;exact(Ynw root start C(known(Yb8 P)sharp_rows)Yfb 200 YOw(Yi1 P G)YjR[] (Forall_nil _)).
Qed.
Lemma YLt:floor_ok YR=true. Proof. vm_compute;reflexivity. Qed.
Lemma YNq:floor_ok YwF=true. Proof. vm_compute;reflexivity. Qed.
Theorem Ykf3 C P skip rs n:List.Forall(Ya9 root start)P ->Ykf1 C P skip rs=Some n ->forall s t k,reached root start YR s ->mapped s ->has_heap s ->evaluate(YR,s)=(None,t) ->source_work YF YR s=Some k ->has_heap t/\room t<=room s/\ (k+C*room t<=n+C*room s \/(exists b j,List.In(w2n b)skip/\~YbE s t k/\YpW s t b j/\k<=139+j) \/YbE s t k).
Proof.
intros G Q s t k At M Heap Run W;unfold Ykf1 in Q.
destruct(YeC _ s t None YLt M Heap Run eq_refl)as[Down Ht].
split;[exact Ht|split;[exact Down|]].
destruct(List.forallb _ YkeF)eqn:All;[|discriminate Q];cbv zeta in Q.
destruct(Yyg _ _ _ rs)as[m|]eqn:Most;[|discriminate Q];assert(En:n=139+m)by exact(eq_sym(f_equal(fun o=>match o with Some x=>x|None=>0 end)Q));clear Q;subst n.
destruct(classic(YbE s t k))as[Clean|NC];[right;right;exact Clean|].
destruct(YlL s t k(proj1 M)Run W)as[Clean|(pc&u&b&j' &Pc&Byte&Go&J' &Same&K)];[contradiction|].
set(at_call:=Ybg(YaX s)pc)in*;set(entry:=YaY at_call(w2w b))in*.
destruct(YgS at_call u _ j' (proj1 M)Byte Go J')as(z&j&J&Ends);fold entry in J,Ends.
assert(Cost:k<=139+j/\exists r,evaluate(dispatcher,entry)=(r,z) /\r<>Some TimeOut/\resumes r=true/\(has_heap z ->room t<=room z)).
{ destruct Ends as[(rv&E&U&Kj)|(exn&h&E&Handler&H&Kj)].
- split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros _]]]].
change(room(Yl t)<=room z);rewrite Same,U;apply N.le_refl.
- assert(Mz:mapped z)by exact(YI _ _ _ _ E(M:mapped entry)).
pose proof(YDm YF 3 _ _ YI6(set_var(strlit "err")exn(set_locals(locals at_call)z))h(proj1 Mz)H)as Hq.
split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros Hz]]]].
change(room(Yl t)<=room z);rewrite Same;exact(proj1(YeC _(set_var(strlit "err")exn(set_locals(locals at_call)z))u None YNq Mz Hz Handler eq_refl)). }
destruct Cost as(Cost&r&E&Nt&Rs&Low).
destruct(listed skip(w2n b))eqn:Open.
{ right;left;exists b,j;split.
- apply List.existsb_exists in Open as(v&In&Eq);apply N.eqb_eq in Eq;rewrite Eq;exact In.
- split;[exact NC|split;[exists pc;auto|exact Cost]]. }
left;pose proof(proj1(List.forallb_forall _ _)All(w2n b) (YkeG b))as Rg;cbv beta in Rg;rewrite Open in Rg;cbn[orb]in Rg.
apply List.existsb_exists in Rg as(a&Ia&Ha).
destruct(YDW _ _ _ a Most Ia)as(x&X&L).
pose proof(Yka root start s t k pc(proj1 M)At Run W NC Pc)as Call.
pose proof(Yix root start at_call u _(proj1 M)Call Byte Go)as There.
assert(Kn:knows entry[(strlit "op",a)]).
{ intros y a0 v Ry Ly;cbn[rassoc]in Ry;destruct(YdD y(strlit "op"))as[->|];[|discriminate Ry];injection Ry as<-.
unfold entry,YaY in Ly;cbn[set_locals locals]in Ly;rewrite FLOOKUP_UPDATE in Ly;injection Ly as<-.
unfold ranged,ValWord;rewrite fcp_defs.w2n_w2w;exact(YRt a _ Ha). }
unfold YJk in X.
destruct(walk_ok C _ Yfb _ root start(Yi1 P G)YjR(Ykf2 C P G)200%nat dispatcher _ x entry X There(M:mapped entry) (Heap:has_heap entry)Kn r z j E Nt J)as[Paid Hz].
specialize(Low(Hz Rs));unfold owed in Paid;rewrite Rs in Paid;change(room entry)with(room s)in Paid.
pose proof(N.mul_le_mono_l _ _ C Low);lia.
Qed.
End Round.
  Definition round_rate:N:=200000000000000000000.
Definition Ykf4:N:=3931640584360237156.
Definition paid_ranges:list rng:=[(0,31);(32,63);(64,83);(86,95);(96,159);(160,164);(165,239);(241,241);(242,242);(243,243);(244,244);(246,253);(254,2^64-1)].
Lemma Ykf5:Yei(Ykf1 round_rate Yfe[84;85;240;245]paid_ranges)Ykf4=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque Ykf1.
  Theorem Ykf6 {F} root(start:state 64 F):List.Forall(Ya9 root start)Yfe ->forall s t k,reached root start YR s ->mapped s ->has_heap s ->evaluate(YR,s)=(None,t) ->source_work YF YR s=Some k ->has_heap t/\room t<=room s/\ (k+round_rate*room t<=Ykf4+round_rate*room s \/(exists b j,List.In(w2n b) [84;85;240;245] /\~YbE s t k/\YpW s t b j/\k<=139+j) \/YbE s t k).
Proof. intro G;exact(Ykf3 root start round_rate Yfe[84;85;240;245]paid_ranges Ykf4 G(YeG _ _ Ykf5)). Qed.
End Ql7.
Module QCw.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qg1 QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import QcN QcO Qgr QlF QAQ QaR QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QAR QBU QyA QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QBd QyV QB5 QBM QyA QBR QfM.
Import QcL QzC Qfc FrameIterationWork.
Definition hot_calls:=List.map strlit["trap_with";"check_gas";"is_warm_storage_key";"warm_storage_key";"jset";"get_pre_state_account_optional";"get_account_optional";"set_storage";"get_storage";"get_storage_original";"op_sload";"op_sstore"].
Import QdJn QdIp.
Definition hot_seed:=(strlit "alloc",84)::ws_layers.
Definition hot_prices:=paid_table(over Yke7)hot_seed hot_calls.
Definition hot_layers:=Eval vm_compute in match hot_prices with Some l=>l|None=>[]end.
Lemma hot_checked:hot_prices=Some hot_layers.
Proof. vm_compute;reflexivity. Qed.
Theorem hot_environment:covered_starts(fun _ _ s0 k=>Ycu witness_rate QG.entry_call(set_clock k s0) (Ybu hot_layers)).
Proof.
refine(Ybn _ _ _(Yae _ _ Yke8 ws_environment)).
intros input ctxt s0 k(E&R).
refine(YkVO witness_rate _ _ _ hot_calls E _ _ _ hot_checked).
apply Yz8;[exact R|].
intros ps p sh L;rewrite QdIp.alloc_lookup in L;injection L as _<- _;apply QdJn.alloc_paid.
Qed.
Lemma hot_prices_checked:Ybu hot_layers(strlit "op_sstore")=Some 13661053299522928/\ Ybu hot_layers(strlit "op_sload")=Some 5844696147918335.
Proof. vm_compute;split;reflexivity. Qed.
End QCw.
Module QIq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import panLang.
Import QvH SiteTracker Qaq Qj6 QJ QT QQ QaT QN.
Import QDr Qao.
Import Qy7 Qdu QfU QqW Qaj Qbm.
Import Qgi.
Import extra.
Import panProps.
Import Qy7 QT FirstDirectRows Qb9c Qww Qao QqW QJ Qdu QfU SiteTracker.
Import Qaq QN QfC QfS Qac Qd0D QcT QjF Qak QQ QaG QEt.
Import lemmas.
Import QbP QEt QC6 QaA QbY Qap Qbe.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Section Priced.
Variable leaf:prog 64->bool.
Variable least:N.
Definition Ykf7(i:option(N*N)):bool:=match i with Some(l,_)=>least<=?l|None=>false end.
Fixpoint pays_by(env:ranges)(p:prog 64):bool:=if leaf p then false else match p with|panLang.Call(Some(None,None))f[e]=>is_nullary_charge f&&Ykf7(erange 6 env e) |Seq a b=>pays_by env a|| (no_return a&&pays_by(after env a)b) |If _ a b=>pays_by env a&&pays_by env b|Dec x _ e b=>pays_by(put env x(erange 6 env e))b|DecCall x _ f args b=>pays_by(put env x(Y4k f(List.map(erange 6 env)args)))b|_=>false end.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev:word 64)(callee:funname->bool)(I:state 64 F->state 64 F->Prop).
Hypothesis M:mapped start.
Hypothesis Fr:YH ev.
Hypothesis move:forall o x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->I o x ->I o y.
Hypothesis here:forall o x,I o x ->I x x.
Hypothesis bound:forall o x,I o x ->YE x ev/\spendable x ev<=spendable o ev.
Hypothesis phrase:forall o p x r y,Ye9 leaf callee p=true ->lreach root start p x ->I o x ->evaluate(p,x)=(r,y) ->YaZ r ->I o y.
Hypothesis calls:forall o k sh f args q,callee f=true ->YhQ root start(I o)(DecCall k sh f args q)f args.
Theorem Ykf8 p:forall env o x r y,Ye9 leaf callee p=true ->pays_by env p=true ->lreach root start p x ->fits env x ->I o x ->evaluate(p,x)=(r,y) ->returning_flow r ->spendable y ev+least<=spendable x ev.
Proof using M Fr move here bound phrase calls.
induction p;intros env og x r y Check Pay At Fit Own Run Flow;cbn[pays_by]in Pay;lazymatch type of Pay with(if leaf ?q then _ else _)=true=>destruct(leaf q)eqn:Hit;[discriminate Pay|];cbn[Ye9]in Check;rewrite Hit in Check end;try discriminate Pay.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval x e)as[val|]eqn:Ev in Run;[|injection Run as<- <-;contradiction].
destruct(bool_decide _)eqn:Shape in Run;[apply bool_decide_spec in Shape|injection Run as<- <-;contradiction].
lazymatch type of Run with context[evaluate(p,?st)]=>set(en:=st)in Run end.
destruct(evaluate(p,en))as[q u]eqn:Body in Run;injection Run as<- <-.
refine(IHp _ og en q u Check Pay(lrs _ _ _ _ _ _ At(l_dec _ _ _ _ _ _ Ev Shape))_(move og x en eq_refl eq_refl eq_refl Own)Body Flow).
refine(YjTd env _ val _ x en _ _ Fit);[reflexivity|].
intros i R;exact(YjTg 6 env x Fit e i R val Ev).
- apply andb_true_iff in Check as(A&B).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
pose proof(lrs _ _ _ _ _ _ At(l_seql p1 p2 x))as Left.
destruct(evaluate(p1,x))as[[q|]u]eqn:L in Run.
+injection Run as<- <-;apply orb_true_iff in Pay as[Pay|Pay].
*exact(IHp1 env og x _ u A Pay Left Fit Own L Flow).
*apply andb_true_iff in Pay as(Falls&_).
destruct q as[| | | |rv|? ?|?];try contradiction;exfalso;exact(no_return_sound p1 Falls _ _ _ L).
+pose proof(lrs _ _ _ _ _ _ At(l_seqr p1 p2 x u L))as Right.
pose proof(phrase x p1 x None u A Left(here og x Own)L Logic.I)as Mid.
apply orb_true_iff in Pay as[Pay|Pay].
*pose proof(IHp1 env og x None u A Pay Left Fit Own L Logic.I)as Drop.
pose proof(proj2(bound _ _(phrase u p2 u r y B Right(here x u Mid)Run(returning_launch r Flow))))as Le.
lia.
*apply andb_true_iff in Pay as(_&Pay).
pose proof(IHp2 _ x u r y B Pay Right(YjTk p1 env x u(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))L Fit)Mid Run Flow)as Drop.
pose proof(proj2(bound _ _ Mid))as Le;lia.
- apply andb_true_iff in Check as(A&B);apply andb_true_iff in Pay as(Pa&Pb).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval x e)as[[[w]| |]|]eqn:V in Run;try solve[injection Run as<- <-;contradiction].
pose proof(lrs _ _ _ _ _ _ At(l_branch e p1 p2 x w V))as On.
destruct(negb _)in Run,On;[exact(IHp1 env og x r y A Pa On Fit Own Run Flow)|exact(IHp2 env og x r y B Pb On Fit Own Run Flow)].
- lazymatch type of Pay with(match ?kind with _=>_ end)=true=>destruct kind as[[[dst|][handler|]]|]end;try discriminate Pay.
lazymatch type of Pay with(match ?args with _=>_ end)=true=>destruct args as[|e[|e2 es]]end;try discriminate Pay.
apply andb_true_iff in Pay as(Name&Rate);apply bool_decide_spec in Name;subst.
destruct(erange 6 env e)as[[lo hi]|]eqn:R;[|discriminate Rate];apply N.leb_le in Rate.
assert(Args:exists v,eval x e=Some v).
{ rewrite evaluate_eqn in Run;cbn[evaluate_body OPT_MMAP]in Run.
destruct(eval x e)as[v|];[eauto|injection Run as<- <-;contradiction]. }
destruct Args as(v&V);destruct(YjTg 6 env x Fit e _ R v V)as(amt& -> &Low&_);cbn[fst]in Low.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
+exfalso;exact(charge_never_returns _ _ _ _ Run).
+pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
pose proof(charge_call_exact e amt x y ev Mx Fr(proj1(bound _ _ Own))V Run)as Exact;lia.
- apply andb_true_iff in Check as(K&B).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Lookup in Run;[|injection Run as<- <-;contradiction].
destruct(clock x=?0)eqn:Tick in Run;[injection Run as<- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
lazymatch type of At with lreach _ _(DecCall ?key ?sh ?f ?args p)_=>assert(Enter:QJ.entry_call x f args body ls rt)by(exists vs;auto);pose proof(calls x key sh f args p K)as Call end.
destruct(evaluate(body,_))as[[ret|]u]eqn:E in Run;[destruct ret as[| | | |value|tag exn|evt]|];try solve[injection Run as<- <-;contradiction].
destruct(_&&_)%bool eqn:Shape in Run;[|injection Run as<- <-;contradiction].
apply andb_true_iff in Shape as(A&C);apply bool_decide_spec in A,C.
lazymatch type of Run with context[evaluate(p,?st)]=>set(next:=st)in Run end.
destruct(evaluate(p,next))as[q v]eqn:Post in Run;injection Run as<- <-.
pose proof(lrs _ _ _ _ _ _ At(l_cont _ _ _ _ p x body ls rt value u Enter E A C))as AtNext.
pose proof(Call x body ls rt(Some(panSem.Return value))u At(here og x Own)Enter E Logic.I)as Mid.
lazymatch type of At with lreach _ _(DecCall ?key ?sh ?f ?args p)_=>assert(FitNext:fits(put env key(Y4k f(List.map(erange 6 env)args)))next)end.
{ refine(YjTd env _ value _ x next _ _ Fit);[reflexivity|].
intros i R;exact(YjTi x u _ _ vs body ls rt value env i Mx Fit Args Lookup E R). }
pose proof(IHp _ x next q v B Pay AtNext FitNext(move x u next eq_refl eq_refl eq_refl Mid)Post Flow)as Drop.
change(spendable v ev+least<=spendable u ev)in Drop;change(spendable v ev+least<=spendable x ev).
pose proof(proj2(bound _ _ Mid))as Le;lia.
Qed.
  Variable table:mlstring->option N.
Fixpoint early(env:ranges)(p:prog 64):option N:=match Ydr table p with Some n=>Some n|None=>if leaf p then None else match p with|Seq a b=>YiW 1(if pays_by env a then early env a else Yog(Ydr table a)(early(after env a)b)) |If e a b=>YiW(YF p)(YyJ N.max(early env a)(early env b)) |Dec x _ e b=>YiW(YF p)(early(put env x(erange 6 env e))b) |DecCall x _ f args b=>YiW(YF p)(Yog(table f)(early(put env x(Y4k f(List.map(erange 6 env)args)))b)) |_=>None end end.
Hypothesis prices:@Ydp F table.
Hypothesis poor:spendable start ev<least.
Lemma Ykf9(a b:N):Some a=Some b ->b=a.
Proof. congruence. Qed.
Lemma quoted p x r y n k:Ydr table p=Some n ->lreach root start p x ->evaluate(p,x)=(r,y) ->r<>Some TimeOut ->source_work YF p x=Some k ->k<=n.
Proof using M prices.
intros Q At Run Nt W;exact(YeF table prices p n Q x r y k(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))Run Nt W).
Qed.
Theorem YkfA p:forall env x r y n k,Ye9 leaf callee p=true ->early env p=Some n ->lreach root start p x ->fits env x ->I start x ->evaluate(p,x)=(r,y) ->r<>Some TimeOut ->source_work YF p x=Some k ->k<=n.
Proof using M Fr move here bound phrase calls prices poor.
induction p;intros env x r y n k Check Quote At Fit Own Run Nt W;cbn[early]in Quote;lazymatch type of Quote with(match Ydr table ?q with _=>_ end)=_=>destruct(Ydr table q)as[w|]eqn:Q;[injection Quote as Quote;subst n;exact(quoted q x r y w k Q At Run Nt W)|clear Q]end;lazymatch type of Quote with(if leaf ?q then _ else _)=_=>destruct(leaf q)eqn:Hit;[discriminate Quote|];cbn[Ye9]in Check;rewrite Hit in Check end;try discriminate Quote.
- lazymatch type of Quote with context[early ?e2 p]=>destruct(early e2 p)as[a|]eqn:A;[|discriminate Quote]end;apply Ykf9 in Quote;subst n.
rewrite YaW in W;cbn[work_layer]in W;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval x e)as[val|]eqn:Ev in Run,W;[|injection W as<-;lia].
destruct(bool_decide _)eqn:Shape in Run,W;[apply bool_decide_spec in Shape|injection W as<-;lia].
rewrite<-YaW in W.
lazymatch type of Run with context[evaluate(p,?st)]=>set(en:=st)in Run,W end.
destruct(evaluate(p,en))as[q u]eqn:Body in Run;injection Run as<- _.
destruct(YaD YF p en)as(j&J);rewrite J in W;injection W as<-.
refine(proj1(N.add_le_mono_l _ _ _)_).
refine(IHp _ en q u a j Check A(lrs _ _ _ _ _ _ At(l_dec _ _ _ _ _ _ Ev Shape))_(move start x en eq_refl eq_refl eq_refl Own)Body Nt J).
refine(YjTd env _ val _ x en _ _ Fit);[reflexivity|].
intros i R;exact(YjTg 6 env x Fit e i R val Ev).
- apply andb_true_iff in Check as(A&B).
rewrite YaW in W;cbn[work_layer]in W;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
pose proof(lrs _ _ _ _ _ _ At(l_seql p1 p2 x))as Left.
destruct(evaluate(p1,x))as[[q|]u]eqn:L in Run,W;rewrite<-?YaW in W;destruct(YaD YF p1 x)as(j&J);rewrite J in W.
+injection Run as<- <-;injection W as<-;change(1+j<=n).
destruct(pays_by env p1)eqn:Pay.
*destruct(early env p1)as[a|]eqn:E1;[|discriminate Quote];apply Ykf9 in Quote;subst n.
pose proof(IHp1 env x _ u a j A E1 Left Fit Own L Nt J);lia.
*destruct(Ydr table p1)as[a|]eqn:Q1;[|discriminate Quote];destruct(early _ p2)as[b|]in Quote;[|discriminate Quote];apply Ykf9 in Quote;subst n.
pose proof(quoted p1 x _ u a j Q1 Left L Nt J);lia.
+pose proof(lrs _ _ _ _ _ _ At(l_seqr p1 p2 x u L))as Right.
pose proof(phrase start p1 x None u A Left Own L Logic.I)as Mid.
destruct(YaD YF p2 u)as(h&H);rewrite H in W;injection W as<-;change(1+(j+h)<=n).
destruct(pays_by env p1)eqn:Pay.
*exfalso;pose proof(Ykf8 p1 env start x None u A Pay Left Fit Own L Logic.I)as Drop.
pose proof(proj2(bound _ _ Own))as Le;lia.
*destruct(Ydr table p1)as[a|]eqn:Q1;[|discriminate Quote];destruct(early _ p2)as[b|]eqn:E2 in Quote;[|discriminate Quote];apply Ykf9 in Quote;subst n.
pose proof(quoted p1 x _ u a j Q1 Left L ltac:(discriminate)J).
pose proof(IHp2 _ u r y b h B E2 Right(YjTk p1 env x u(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))L Fit)Mid Run Nt H);lia.
- apply andb_true_iff in Check as(A&B).
destruct(early env p1)as[a|]eqn:E1;[|discriminate Quote];destruct(early env p2)as[b|]eqn:E2;[|discriminate Quote];apply Ykf9 in Quote;subst n.
rewrite YaW in W;cbn[work_layer]in W;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval x e)as[[[w]|fs|nm fs]|]eqn:V in Run,W;try solve[injection W as<-;lia].
pose proof(lrs _ _ _ _ _ _ At(l_branch e p1 p2 x w V))as On.
destruct(negb _)in Run,On,W;rewrite<-YaW in W;lazymatch type of Run with evaluate(?q,_)=_=>destruct(YaD YF q x)as(j&J);rewrite J in W;injection W as<- end.
+pose proof(IHp1 env x r y a j A E1 On Fit Own Run Nt J);lia.
+pose proof(IHp2 env x r y b j B E2 On Fit Own Run Nt J);lia.
- lazymatch type of Quote with context[Yog(table ?f)(early ?e2 p)]=>destruct(table f)as[c|]eqn:Price;[|discriminate Quote];destruct(early e2 p)as[a|]eqn:A;[|discriminate Quote]end;apply Ykf9 in Quote;subst n.
apply andb_true_iff in Check as(K&B).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args in Run,W;[|injection W as<-;lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Lookup in Run,W;[|injection W as<-;lia].
destruct(clock x=?0)eqn:Tick in Run,W;[injection W as<-;lia|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run;rewrite<-?YaW in W.
lazymatch type of At with lreach _ _(DecCall ?key ?sh ?f ?args p)_=>assert(Enter:QJ.entry_call x f args body ls rt)by(exists vs;auto);pose proof(calls start key sh f args p K)as Call;assert(Known:exists ps,FLOOKUP Yi f=Some(ps,(body,rt)))end.
{ unfold lookup_code in Lookup;rewrite(proj1 Mx)in Lookup.
lazymatch type of Lookup with context[FLOOKUP Yi ?f]=>destruct(FLOOKUP Yi f)as[[ps[b0 r0]]|]in Lookup|- *;[|discriminate Lookup]end.
destruct(_&&_)%bool in Lookup;[|discriminate Lookup];injection Lookup as<- _<-;eauto. }
destruct Known as(ps&Known).
destruct(YaD YF body(set_locals ls(dec_clock x)))as(j&J);rewrite J in W.
destruct(evaluate(body,set_locals ls(dec_clock x)))as[ret u]eqn:E in Run,W.
assert(Fine:ret<>Some TimeOut)by(intros ->;injection Run as<- _;contradiction).
pose proof(prices _ _ _ _ _ Known Price _ _ _ _(Mx:mapped(set_locals ls(dec_clock x)))E Fine J)as Body.
destruct ret as[[| | | |value|tag exn|evt]|];cbn beta iota in W;try solve[injection W as<-;lia].
destruct(_&&_)%bool eqn:Shape in Run,W;[|injection W as<-;lia].
apply andb_true_iff in Shape as(S1&S2);apply bool_decide_spec in S1,S2.
lazymatch type of Run with context[evaluate(p,?st)]=>set(next:=st)in Run,W end.
destruct(evaluate(p,next))as[q v]eqn:Post in Run;injection Run as<- _.
destruct(YaD YF p next)as(h&H);rewrite H in W;injection W as<-.
pose proof(lrs _ _ _ _ _ _ At(l_cont _ _ _ _ p x body ls rt value u Enter E S1 S2))as AtNext.
pose proof(Call x body ls rt(Some(panSem.Return value))u At Own Enter E Logic.I)as Mid.
lazymatch type of At with lreach _ _(DecCall ?key ?sh ?f ?args p)_=>assert(FitNext:fits(put env key(Y4k f(List.map(erange 6 env)args)))next)end.
{ refine(YjTd env _ value _ x next _ _ Fit);[reflexivity|].
intros i R;exact(YjTi x u _ _ vs body ls rt value env i Mx Fit Args Lookup E R). }
pose proof(IHp _ next q v a h B A AtNext FitNext(move start u next eq_refl eq_refl eq_refl Mid)Post Nt H);lia.
Qed.
End Priced.
  Theorem YkfB {F}least(callee:funname->bool)(p:prog 64)env(h t:state 64 F)ev rec v:mapped h ->YH ev -> (forall o site f args,callee f=true ->YN site f args ->YhQ p h(YHY h ev rec o)site f args) ->Ye9 Yp5 callee p=true ->pays_by Yp5 least env p=true ->fits env h ->Yh4 h ev rec ->evaluate(p,h)=(Some(panSem.Return v),t) ->spendable t ev+least<=spendable h ev.
Proof.
intros M Fr Sites Check Pay Fit Live Run.
refine(Ykf8 Yp5 least p h ev callee(YHY h ev rec)M Fr _ _ _ _ _ p env h h _ t Check Pay(lr0 _ _)Fit(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Live(N.le_refl _)))Run Logic.I).
- intros o x y Eq _ _;exact(Y5V h ev rec o x y Eq).
- intros o x W;exact(YjTl h ev rec o x W).
- intros o x W;exact(conj(proj1(proj1(proj1(proj1 W))))(proj2(proj2 W))).
- intros o q x r y Ok At Own Ev Flow.
exact(ProofBatch0063.QfU.Ydg3 p h(YHY h ev rec o)(Y5V h ev rec o)(proj1 M)callee(Sites o)q Ok x r y At Own Ev Flow).
- intros o k sh f args q Ok;exact(Sites o(DecCall k sh f args q)f args Ok(conj eq_refl eq_refl)).
Qed.
  End QIq.
Module QsL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import panLang.
Import QvH SiteTracker Qaq QdH QfH Qbx Qj6 QJ QT QQ QaT QN.
Import QDr Qao Qhq.
Import QbIR QtI Qy7 Qdu QfU Qbf QqW Qaj Qbm.
Import Qgi.
Import extra.
Import panProps.
Import Qbf QtI Qy7 QbIR QT FirstDirectRows Qb9c Qww Qao Qhq QqW QfH QdH QJ Qdu QfU SiteTracker Qbx.
Import Qaq QN QfC QfS Qac Qd0D QcT QjF QQ QaG QEt.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import panLang.
Import Qbf QtI Qy7 QbIR QT FirstDirectRows Qb9c Qww Qao Qhq QqW QQ QfH QdH Qaq QJ Qdu QfU QN SiteTracker Qbx.
Import list.
Import QvH SiteTracker Qaq QdH QfH Qbx Qj6 QJ QT QQ QaT QN.
Import QDr Qao Qhq QbIR QtI Qy7 Qdu QfU Qbf QqW Qaj Qbm Qgi QfS QbP QEt QC6 QaA QbY Qap Qbe QbQ QHJ QFu QIq.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Section Stops.
Variable leaf:prog 64->bool.
Variable least:N.
Variable table:mlstring->option N.
Variable callee:funname->bool.
Fixpoint stops(env:ranges)(p:prog 64):bool:=match p with|panLang.Call(Some(None,None))f[e]=>is_nullary_charge f&&Ykf7 least(erange 6 env e) |Seq a b=>stops env a|| (Ye9 leaf callee a&&no_return a&&stops(after env a)b) |If _ a b=>stops env a&&stops env b|Dec x _ e b=>stops(put env x(erange 6 env e))b|DecCall x _ f args b=>callee f&&stops(put env x(Y4k f(List.map(erange 6 env)args)))b|_=>false end.
Fixpoint before(env:ranges)(p:prog 64):option N:=match Ydr table p with Some n=>Some n|None=>match p with|Seq a b=>YiW 1(if stops env a then before env a else if Ye9 leaf callee a then Yog(Ydr table a)(before(after env a)b)else None) |If e a b=>YiW(YF p)(YyJ N.max(before env a)(before env b)) |Dec x _ e b=>YiW(YF p)(before(put env x(erange 6 env e))b) |DecCall x _ f args b=>if callee f then YiW(YF p)(Yog(table f)(before(put env x(Y4k f(List.map(erange 6 env)args)))b))else None|_=>None end end.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev:word 64)(I:state 64 F->state 64 F->Prop).
Hypothesis M:mapped start.
Hypothesis Fr:YH ev.
Hypothesis move:forall o x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->I o x ->I o y.
Hypothesis here:forall o x,I o x ->I x x.
Hypothesis bound:forall o x,I o x ->YE x ev/\spendable x ev<=spendable o ev.
Hypothesis phrase:forall o p x r y,Ye9 leaf callee p=true ->lreach root start p x ->I o x ->evaluate(p,x)=(r,y) ->YaZ r ->I o y.
Hypothesis calls:forall o k sh f args q,callee f=true ->YhQ root start(I o)(DecCall k sh f args q)f args.
Hypothesis prices:@Ydp F table.
Hypothesis poor:spendable start ev<least.
Theorem YkfC p:forall env x r y,stops env p=true ->lreach root start p x ->fits env x ->I start x ->evaluate(p,x)=(r,y) ->returning_flow r ->False.
Proof using M Fr move here bound phrase calls poor.
induction p;intros env x r y Pay At Fit Own Run Flow;cbn[stops]in Pay;try discriminate Pay.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval x e)as[val|]eqn:Ev in Run;[|injection Run as<- <-;contradiction].
destruct(bool_decide _)eqn:Shape in Run;[apply bool_decide_spec in Shape|injection Run as<- <-;contradiction].
lazymatch type of Run with context[evaluate(p,?st)]=>set(en:=st)in Run end.
destruct(evaluate(p,en))as[q u]eqn:Body in Run;injection Run as<- <-.
refine(IHp _ en q u Pay(lrs _ _ _ _ _ _ At(l_dec _ _ _ _ _ _ Ev Shape))_(move start x en eq_refl eq_refl eq_refl Own)Body Flow).
refine(YjTd env _ val _ x en _ _ Fit);[reflexivity|].
intros i R;exact(YjTg 6 env x Fit e i R val Ev).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
pose proof(lrs _ _ _ _ _ _ At(l_seql p1 p2 x))as Left.
apply orb_true_iff in Pay.
destruct(evaluate(p1,x))as[[q|]u]eqn:L in Run.
+injection Run as<- <-;destruct Pay as[Pay|Pay].
*exact(IHp1 env x _ u Pay Left Fit Own L Flow).
*apply andb_true_iff in Pay as(Pay&_);apply andb_true_iff in Pay as(_&Falls).
destruct q as[| | | |rv|? ?|?];try contradiction;exact(no_return_sound p1 Falls _ _ _ L).
+destruct Pay as[Pay|Pay].
*exact(IHp1 env x None u Pay Left Fit Own L Logic.I).
*apply andb_true_iff in Pay as(Pay&Rest);apply andb_true_iff in Pay as(A&_).
pose proof(lrs _ _ _ _ _ _ At(l_seqr p1 p2 x u L))as Right.
pose proof(phrase start p1 x None u A Left Own L Logic.I)as Mid.
exact(IHp2 _ u r y Rest Right(YjTk p1 env x u(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))L Fit)Mid Run Flow).
- apply andb_true_iff in Pay as(Pa&Pb).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval x e)as[[[w]| |]|]eqn:V in Run;try solve[injection Run as<- <-;contradiction].
pose proof(lrs _ _ _ _ _ _ At(l_branch e p1 p2 x w V))as On.
destruct(negb _)in Run,On;[exact(IHp1 env x r y Pa On Fit Own Run Flow)|exact(IHp2 env x r y Pb On Fit Own Run Flow)].
- lazymatch type of Pay with(match ?kind with _=>_ end)=true=>destruct kind as[[[dst|][handler|]]|]end;try discriminate Pay.
lazymatch type of Pay with(match ?args with _=>_ end)=true=>destruct args as[|e[|e2 es]]end;try discriminate Pay.
apply andb_true_iff in Pay as(Name&Rate);apply bool_decide_spec in Name;subst.
destruct(erange 6 env e)as[[lo hi]|]eqn:R;[|discriminate Rate];apply N.leb_le in Rate.
assert(Args:exists v,eval x e=Some v).
{ rewrite evaluate_eqn in Run;cbn[evaluate_body OPT_MMAP]in Run.
destruct(eval x e)as[v|];[eauto|injection Run as<- <-;contradiction]. }
destruct Args as(v&V);destruct(YjTg 6 env x Fit e _ R v V)as(amt& -> &Low&_);cbn[fst]in Low.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
+exact(charge_never_returns _ _ _ _ Run).
+pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
pose proof(charge_call_exact e amt x y ev Mx Fr(proj1(bound _ _ Own))V Run)as Exact.
pose proof(proj2(bound _ _ Own));lia.
- apply andb_true_iff in Pay as(K&Pay).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Lookup in Run;[|injection Run as<- <-;contradiction].
destruct(clock x=?0)eqn:Tick in Run;[injection Run as<- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
lazymatch type of At with lreach _ _(DecCall ?key ?sh ?f ?args p)_=>assert(Enter:QJ.entry_call x f args body ls rt)by(exists vs;auto);pose proof(calls start key sh f args p K)as Call end.
destruct(evaluate(body,_))as[[ret|]u]eqn:E in Run;[destruct ret as[| | | |value|tag exn|evt]|];try solve[injection Run as<- <-;contradiction].
destruct(_&&_)%bool eqn:Shape in Run;[|injection Run as<- <-;contradiction].
apply andb_true_iff in Shape as(A&C);apply bool_decide_spec in A,C.
lazymatch type of Run with context[evaluate(p,?st)]=>set(next:=st)in Run end.
destruct(evaluate(p,next))as[q v]eqn:Post in Run;injection Run as<- <-.
pose proof(lrs _ _ _ _ _ _ At(l_cont _ _ _ _ p x body ls rt value u Enter E A C))as AtNext.
pose proof(Call x body ls rt(Some(panSem.Return value))u At Own Enter E Logic.I)as Mid.
lazymatch type of At with lreach _ _(DecCall ?key ?sh ?f ?args p)_=>assert(FitNext:fits(put env key(Y4k f(List.map(erange 6 env)args)))next)end.
{ refine(YjTd env _ value _ x next _ _ Fit);[reflexivity|].
intros i R;exact(YjTi x u _ _ vs body ls rt value env i Mx Fit Args Lookup E R). }
exact(IHp _ next q v Pay AtNext FitNext(move start u next eq_refl eq_refl eq_refl Mid)Post Flow).
Qed.
Lemma quoted p x r y n k:Ydr table p=Some n ->lreach root start p x ->evaluate(p,x)=(r,y) ->r<>Some TimeOut ->source_work YF p x=Some k ->k<=n.
Proof using M prices.
intros Q At Run Nt W;exact(YeF table prices p n Q x r y k(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))Run Nt W).
Qed.
Theorem YkfD p:forall env x r y n k,before env p=Some n ->lreach root start p x ->fits env x ->I start x ->evaluate(p,x)=(r,y) ->r<>Some TimeOut ->source_work YF p x=Some k ->k<=n.
Proof using M Fr move here bound phrase calls prices poor.
induction p;intros env x r y n k Quote At Fit Own Run Nt W;cbn[before]in Quote;lazymatch type of Quote with(match Ydr table ?q with _=>_ end)=_=>destruct(Ydr table q)as[w|]eqn:Q;[injection Quote as Quote;subst n;exact(quoted q x r y w k Q At Run Nt W)|clear Q]end;try discriminate Quote.
- lazymatch type of Quote with context[before ?e2 p]=>destruct(before e2 p)as[a|]eqn:A;[|discriminate Quote]end;apply Ykf9 in Quote;subst n.
rewrite YaW in W;cbn[work_layer]in W;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval x e)as[val|]eqn:Ev in Run,W;[|injection W as<-;lia].
destruct(bool_decide _)eqn:Shape in Run,W;[apply bool_decide_spec in Shape|injection W as<-;lia].
rewrite<-YaW in W.
lazymatch type of Run with context[evaluate(p,?st)]=>set(en:=st)in Run,W end.
destruct(evaluate(p,en))as[q u]eqn:Body in Run;injection Run as<- _.
destruct(YaD YF p en)as(j&J);rewrite J in W;injection W as<-.
refine(proj1(N.add_le_mono_l _ _ _)_).
refine(IHp _ en q u a j A(lrs _ _ _ _ _ _ At(l_dec _ _ _ _ _ _ Ev Shape))_(move start x en eq_refl eq_refl eq_refl Own)Body Nt J).
refine(YjTd env _ val _ x en _ _ Fit);[reflexivity|].
intros i R;exact(YjTg 6 env x Fit e i R val Ev).
- rewrite YaW in W;cbn[work_layer]in W;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
pose proof(lrs _ _ _ _ _ _ At(l_seql p1 p2 x))as Left.
destruct(evaluate(p1,x))as[[q|]u]eqn:L in Run,W;rewrite<-?YaW in W;destruct(YaD YF p1 x)as(j&J);rewrite J in W.
+injection Run as<- <-;injection W as<-;change(1+j<=n).
destruct(stops env p1)eqn:Pay.
*destruct(before env p1)as[a|]eqn:E1;[|discriminate Quote];apply Ykf9 in Quote;subst n.
pose proof(IHp1 env x _ u a j E1 Left Fit Own L Nt J);lia.
*destruct(Ye9 leaf callee p1)eqn:A;[|discriminate Quote].
destruct(Ydr table p1)as[a|]eqn:Q1;[|discriminate Quote];destruct(before _ p2)as[b|]in Quote;[|discriminate Quote];apply Ykf9 in Quote;subst n.
pose proof(quoted p1 x _ u a j Q1 Left L Nt J);lia.
+pose proof(lrs _ _ _ _ _ _ At(l_seqr p1 p2 x u L))as Right.
destruct(YaD YF p2 u)as(h&H);rewrite H in W;injection W as<-;change(1+(j+h)<=n).
destruct(stops env p1)eqn:Pay.
*exfalso;exact(YkfC p1 env x None u Pay Left Fit Own L Logic.I).
*destruct(Ye9 leaf callee p1)eqn:A;[|discriminate Quote].
destruct(Ydr table p1)as[a|]eqn:Q1;[|discriminate Quote];destruct(before _ p2)as[b|]eqn:E2 in Quote;[|discriminate Quote];apply Ykf9 in Quote;subst n.
pose proof(phrase start p1 x None u A Left Own L Logic.I)as Mid.
pose proof(quoted p1 x _ u a j Q1 Left L ltac:(discriminate)J).
pose proof(IHp2 _ u r y b h E2 Right(YjTk p1 env x u(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))L Fit)Mid Run Nt H);lia.
- destruct(before env p1)as[a|]eqn:E1;[|discriminate Quote];destruct(before env p2)as[b|]eqn:E2;[|discriminate Quote];apply Ykf9 in Quote;subst n.
rewrite YaW in W;cbn[work_layer]in W;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval x e)as[[[w]|fs|nm fs]|]eqn:V in Run,W;try solve[injection W as<-;lia].
pose proof(lrs _ _ _ _ _ _ At(l_branch e p1 p2 x w V))as On.
destruct(negb _)in Run,On,W;rewrite<-YaW in W;lazymatch type of Run with evaluate(?q,_)=_=>destruct(YaD YF q x)as(j&J);rewrite J in W;injection W as<- end.
+pose proof(IHp1 env x r y a j E1 On Fit Own Run Nt J);lia.
+pose proof(IHp2 env x r y b j E2 On Fit Own Run Nt J);lia.
- lazymatch type of Quote with(if callee ?f then _ else _)=_=>destruct(callee f)eqn:K;[|discriminate Quote]end.
lazymatch type of Quote with context[Yog(table ?f)(before ?e2 p)]=>destruct(table f)as[c|]eqn:Price;[|discriminate Quote];destruct(before e2 p)as[a|]eqn:A;[|discriminate Quote]end;apply Ykf9 in Quote;subst n.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args in Run,W;[|injection W as<-;lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Lookup in Run,W;[|injection W as<-;lia].
destruct(clock x=?0)eqn:Tick in Run,W;[injection W as<-;lia|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run;rewrite<-?YaW in W.
lazymatch type of At with lreach _ _(DecCall ?key ?sh ?f ?args p)_=>assert(Enter:QJ.entry_call x f args body ls rt)by(exists vs;auto);pose proof(calls start key sh f args p K)as Call;assert(Known:exists ps,FLOOKUP Yi f=Some(ps,(body,rt)))end.
{ unfold lookup_code in Lookup;rewrite(proj1 Mx)in Lookup.
lazymatch type of Lookup with context[FLOOKUP Yi ?f]=>destruct(FLOOKUP Yi f)as[[ps[b0 r0]]|]in Lookup|- *;[|discriminate Lookup]end.
destruct(_&&_)%bool in Lookup;[|discriminate Lookup];injection Lookup as<- _<-;eauto. }
destruct Known as(ps&Known).
destruct(YaD YF body(set_locals ls(dec_clock x)))as(j&J);rewrite J in W.
destruct(evaluate(body,set_locals ls(dec_clock x)))as[ret u]eqn:E in Run,W.
assert(Fine:ret<>Some TimeOut)by(intros ->;injection Run as<- _;contradiction).
pose proof(prices _ _ _ _ _ Known Price _ _ _ _(Mx:mapped(set_locals ls(dec_clock x)))E Fine J)as Body.
destruct ret as[[| | | |value|tag exn|evt]|];cbn beta iota in W;try solve[injection W as<-;lia].
destruct(_&&_)%bool eqn:Shape in Run,W;[|injection W as<-;lia].
apply andb_true_iff in Shape as(S1&S2);apply bool_decide_spec in S1,S2.
lazymatch type of Run with context[evaluate(p,?st)]=>set(next:=st)in Run,W end.
destruct(evaluate(p,next))as[q v]eqn:Post in Run;injection Run as<- _.
destruct(YaD YF p next)as(h&H);rewrite H in W;injection W as<-.
pose proof(lrs _ _ _ _ _ _ At(l_cont _ _ _ _ p x body ls rt value u Enter E S1 S2))as AtNext.
pose proof(Call x body ls rt(Some(panSem.Return value))u At Own Enter E Logic.I)as Mid.
lazymatch type of At with lreach _ _(DecCall ?key ?sh ?f ?args p)_=>assert(FitNext:fits(put env key(Y4k f(List.map(erange 6 env)args)))next)end.
{ refine(YjTd env _ value _ x next _ _ Fit);[reflexivity|].
intros i R;exact(YjTi x u _ _ vs body ls rt value env i Mx Fit Args Lookup E R). }
pose proof(IHp _ next q v a h A AtNext FitNext(move start u next eq_refl eq_refl eq_refl Mid)Post Nt H);lia.
Qed.
End Stops.
  Definition YkfE f:=YtU f||arithmetic_reader 8 f||bool_decide(f=strlit "u256_to_be32") ||bool_decide(f=strlit "is_warm_storage_key").
Definition early_table:=YaN YkT9.
Lemma early_table_sound F:@Ydp F early_table.
Proof. exact(YkTD F). Qed.
Definition load_early:=Eval vm_compute in match before Yp5 100 early_table YkfE[] (Yh guestFn_op_sload)with Some n=>n|None=>0 end.
Definition store_early:=Eval vm_compute in match before Yp5 100 early_table YkfE[] (Yh guestFn_op_sstore)with Some n=>n|None=>0 end.
Lemma load_early_checked:before Yp5 100 early_table YkfE[] (Yh guestFn_op_sload)=Some load_early.
Proof. vm_compute;reflexivity. Qed.
Lemma store_early_checked:before Yp5 100 early_table YkfE[] (Yh guestFn_op_sstore)=Some store_early.
Proof. vm_compute;reflexivity. Qed.
Local Definition scratchStart:N:=2952790016.
  Theorem poor_handler {F} fn(h t:state 64 F)ev rec kb kaddr n r k:List.In fn[guestFn_op_sload;guestFn_op_sstore] ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n kaddr+52<=scratchStart -> (forall p u,reached(Yh fn)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord kaddr)) ->Yh4 h ev rec ->spendable h ev<100 ->before Yp5 100 early_table YkfE[] (Yh fn)=Some n ->evaluate(Yh fn,h)=(r,t) ->r<>Some TimeOut ->source_work YF(Yh fn)h=Some k ->k<=n.
Proof.
intros In M Fr Gap Kb Fit Fits All Live Poor Quote Run Nt Paid.
assert(Handler:List.In fn YGv)by(unfold YGv;cbn[List.In]in*;tauto).
assert(Sites:forall o site f args,YkfE f=true ->YN site f args ->YhQ(Yh fn)h(YHY h ev rec o)site f args).
{ intros o site f args Ch Here.
unfold YkfE in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- refine(YjTo _ h ev rec M Fr Gap o site f args _ Here).
unfold YtU in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H].
- exact(YjTp _ h ev rec M o site f args Ch Here).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt q z At W En Body Flow.
destruct(Yxa fn h x z site args b ls rt q kb Handler(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
apply(YjTn h ev rec Fr Gap o x z W);[intros k0 _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt q z At W En Body Flow.
pose proof(Yda _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeV(strlit "is_warm_storage_key")=true)by(vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(rv& ->).
pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En YJQ)as ->.
pose proof(All _ _(Yaa _ _ _ _ At))as K.
destruct(YLz(set_locals ls(dec_clock x))z rv kaddr C K ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia)Body)as(G&_&_&_&Words&_).
apply(YjTn h ev rec Fr Gap o x z W);[intros k0 _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits A))). }
refine(YkfD Yp5 100 early_table YkfE(Yh fn)h ev(YHY h ev rec)M Fr _ _ _ _ _(early_table_sound F)Poor(Yh fn) []h r t n k Quote(lr0 _ _)(fits_none h) (conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Live(N.le_refl _)))Run Nt Paid).
- intros o x y Eq _ _;exact(Y5V h ev rec o x y Eq).
- intros o x W;exact(YjTl h ev rec o x W).
- intros o x W;exact(conj(proj1(proj1(proj1(proj1 W))))(proj2(proj2 W))).
- intros o q x r0 y Ok At Own Ev Flow.
exact(ProofBatch0063.QfU.Ydg3(Yh fn)h(YHY h ev rec o)(Y5V h ev rec o)(proj1 M)YkfE(Sites o)q Ok x r0 y At Own Ev Flow).
- intros o k0 sh f args q Ok;exact(Sites o(DecCall k0 sh f args q)f args Ok(conj eq_refl eq_refl)).
Qed.
End QsL.
Module QdKh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import panLang.
Import QtI Qy7 QbIE QbIQ QbFN QbIF QbFO QbIR QT Qa2 Qfb FirstDirectRows Qb9c Qww Qao Qhq QqW QdI QQ Qa9 QfH QhF QdH Qaq QJ Qdu QfU QN SiteTracker Qay Qbx Qad.
Import list.
Import QvH SiteTracker Qaq QdH QfH Qay Qbx Qa9 Qj6 QJ QT QQ QaT QN.
Import QDr Qao Qhq QbIR QtI Qy7 Qdu QfU QqW Qgi Qfb QfS QbIV QC6 QHJ QbY QIq.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Lemma YkfF:pays_by Yp5 100[](Yh guestFn_op_sload)=true.
Proof. vm_compute;reflexivity. Qed.
Local Definition scratchStart:N:=2952790016.
Theorem YkfG {F}(h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0:mapped h ->Ydg h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs -> (forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yal bs tx ->YQJ h rec bs pl rows n bo arr tx log builder msg fence first ev ->Yh4 h ev rec ->(forall v t,evaluate(Yh guestFn_op_sload,h)=(Some(panSem.Return v),t) ->spendable t ev+100<=spendable h ev).
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Live.
pose proof(All _ _(reached_root _ _))as Sk.
pose proof(proj1 Rh)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
change(w2n Yy)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fits:w2n(YD bs)+52<=scratchStart)by(destruct Order;lia).
assert(Sites:forall o site f args,YOF f=true ->YN site f args ->YhQ(Yh guestFn_op_sload)h(YHY h ev rec o)site f args).
{ intros o site f args Ch Here.
unfold YOF in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- refine(YjTo _ h ev rec M Fr Gap o site f args _ Here).
unfold YtU in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H].
- exact(YjTp _ h ev rec M o site f args Ch Here).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt q z At W En Body Flow.
destruct(Yxa guestFn_op_sload h x z site args b ls rt q kb ltac:(unfold YGv;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
apply(YjTn h ev rec Fr Gap o x z W);[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch.
intros x b ls rt q z At W En Body Flow.
pose proof(Yda _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeV f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(rv& ->).
destruct Ch as[->|Writers].
+pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En YJQ)as ->.
pose proof(All _ _(Yaa _ _ _ _ At))as K.
destruct(YLz(set_locals ls(dec_clock x))z rv(YD bs)C K ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia)Body)as(G&_&_&_&Words&_).
apply(YjTn h ev rec Fr Gap o x z W);[intros k _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits A))).
+destruct(YfgC h x bs pl rows n bo arr tx log builder msg fence first ev kb a b0 site f args M Rh Ev Fr Kb Lo Hi Sk Order At Here Writers)as(Mx&R& (E&K) &Links).
pose proof(Yhd x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
destruct Writers as[->| ->].
*pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En YwR)as ->.
apply(YjTn h ev rec Fr Gap o x z W).
-- intros k In;exact(YbP k _(@YnB F k)_(proj1(forallb_forall _ _)ProofBatch0145.QHJ.warm_globals k In) (set_locals ls(dec_clock x))z _ C Body).
-- exact(YfYE(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first rv Mx R' E Fr Links K Order Body).
*pose proof(Frames site x args b ls rt z rv At Here En Body(conj Mx(conj R(conj(conj E K)Links)))(proj1 W))as H.
pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En ProofBatch0145.QHJ.storage_lookup_body)as ->.
destruct(proj1(proj2(proj1(proj1 W))))as(base&cap&top&_&_&Ptr&_).
assert(Scratch:FLOOKUP(globals z)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr")).
{ rewrite Ptr;exact(YffE(set_locals ls(dec_clock x))z top rv Mx Ptr Body). }
apply(YjTm h ev rec Fr Gap o x z W).
-- exact(YfgL(set_locals ls(dec_clock x))z _ C Body Scratch).
-- exact(YfYI(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first(w2n rec)rv Mx R' K Order(YcS x ev rec(proj1(proj1 W))) (YffO(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first(w2n rec)Mx R' K Order(YcS x ev rec(proj1(proj1 W)))H)Body). }
intros v t Run;exact(YkfB 100 YOF(Yh guestFn_op_sload)[]h t ev rec v M Fr Sites sload_checked YkfF(fits_none h)Live Run).
Qed.
End QdKh.
Module QdKi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import panLang.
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
Import SourceSemantics.
Import Qbf QbIA QbUu QbUw Qbs8 Qbs7 QbIR Qih QZ QT Qfb Qww Qaa Qao Qcd QbO4 Qhq QbO3 Qkt Qtp QcK7 QQ QbO Qac QdH QJ Qab Qaj QN Qa3 QfS Qay Qbx QcK6.
Import Qaq SiteTracker QfU QpX.
Import Qd0H QbY QIq.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Lemma YkfH:pays_by YKb 100[]opcode=true.
Proof. vm_compute;reflexivity. Qed.
Local Definition scratchStart:N:=2952790016.
Theorem YkfI {F}(s h:state 64 F)ev rec kb bs lower:mapped h ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n(YD bs)+52<=scratchStart -> (forall p u,reached opcode h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->YhzS s h ev rec lower ->qbb s ev rec h ->(forall v t,evaluate(opcode,h)=(Some(panSem.Return v),t) ->lower<=clock t ->spendable t ev+100<=spendable h ev).
Proof.
intros M Fr Gap Kb Fit Fits All Frames Live.
assert(Move:forall og x y,Yx y=Yx x ->YjVE s ev rec og x ->YjVE s ev rec og y).
{ intros og x y Eq(Q&Old);split;[exact(Yp9 s x y ev rec Eq Q)|].
unfold spendable,Ybk,Yj;rewrite(f_equal fst Eq:memory y=memory x);exact Old. }
assert(Leaves:forall og q,YKb q=true ->ProofBatch0063.QfU.Yxm opcode h(YjVE s ev rec og)q).
{ intro og.
intros q Check x o z L(Q&Old)Body Flow.
pose proof(proj1(proj1(proj1 Q)))as Px.
split.
{ apply orb_true_iff in Check as[Check|Sq].
- assert(Read:Ymo(fun _=>false)q=true).
{ destruct q;cbn[Yp5]in Check;try discriminate Check;cbn[Qaj.Ymo Qab.Ymo];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
exact(Yp9 s x z ev rec(Ygj _ NoCalls q Read x z o(Yda _ _ _ _(proj1 M)L)Body)Q).
- destruct q;try discriminate Sq.
exact(proj1(YhzN x z s ev rec _ _ o _(or_introl eq_refl)Sq Fr Gap Q Body Flow)). }
assert(Keep:forall i,i=64 \/i=192 ->Yj z ev i=Yj x ev i).
{ intros i I;apply(Yh5y h x z ev q o _(proj1 M)(proj1 Px)Fr Check L Body Flow).
intro E;apply(f_equal w2n)in E;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
rewrite !Yo in E by lia;lia. }
rewrite(YOH x z ev(Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));exact Old. }
assert(Calls:forall r t,evaluate(opcode,h)=(r,t) ->lower<=clock t ->forall og site f args,YgIB f=true ->YN site f args ->YhQ opcode h(YjVE s ev rec og)site f args).
{ intros end_r t Run Time og.
intros site f args Check Here x body ls rt o z L(Q&Old)En Body Flow.
pose proof(Yaa _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YgIB in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Read|Gas]|W].
+destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
pose proof(Yb2 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
split;[exact(Yp9 s x z ev rec Eq Q)|unfold spendable,Ybk,Yj;rewrite(f_equal fst Eq:memory z=memory x);exact Old].
+split.
2:{ exact(N.le_trans _ _ _(Yh5x x z ev rec site f args body ls rt o Mx Fr(proj1(proj1(proj1 Q)))Gas Here En Body Flow)Old). }
apply YmZ in Gas.
destruct Gas as[<-|[<-|[<-|[<-|[<-|[]]]]]].
1-3:refine(YXn opcode h s ev rec site _ args M Fr Gap _ Here x body ls rt o z At Q En Body Flow);reflexivity.
*exact(Yfx0 opcode h s ev rec site args M Fr Gap Here x body ls rt o z At Q En Body Flow).
*exact(YfxE opcode h s ev rec site args M Fr Gap Here x body ls rt o z At Q En Body Flow).
+apply YmZ in W.
pose proof((proj1(List.forallb_forall _ _))YgIE f W)as Quiet.
destruct(YcN _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
pose proof(YeS _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya7 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
assert(Keep:forall addr,w2n rec<=w2n addr ->qbb s ev rec z/\memory z addr=memory x addr).
{ intros addr A.
pose proof(YcS x ev rec(proj1(proj1 Q)))as Floor.
change(2952790016<=w2n rec)in Floor;change scratchStart with 2952790016 in Fit,Fits.
destruct W as[<-|[<-|W]].
- destruct(Yxa guestFn_op_sstore h x z site args body ls rt _ kb(or_intror(or_introl eq_refl))(proj1 M)Kb Fit L Here En Body Logic.I)as(G&Words).
split;[|apply Words;right;lia].
refine(YDn s x z ev rec Fr Gap _ _(proj1 Q)(proj2 Q));[intros k _;now rewrite G|].
intros a B;apply Words;right;lia.
- pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En YJQ)as ->.
destruct(YLz(set_locals ls(dec_clock x))z v(YD bs)(proj1 Mx) (All _ _ At)ltac:(change(dimword 64)with 18446744073709551616;lia)Body)as(G&_&_&_&Words&_).
split;[|apply Words;right;lia].
refine(YDn s x z ev rec Fr Gap _ _(proj1 Q)(proj2 Q));[intros k _;rewrite G;reflexivity|].
intros a B;apply Words;right;lia.
- destruct(Frames site f args x body ls rt v z W L Here Q En Body ltac:(lia))as(G&Words).
exact(conj(YDn s x z ev rec Fr Gap G Words(proj1 Q)(proj2 Q))(Words addr A)). }
split;[exact(proj1(Keep rec(N.le_refl _)))|].
assert(Kept:forall i,i<=192 ->Yj z ev i=Yj x ev i).
{ intros i I;refine(proj2(Keep _ _)).
destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite(YOH x z ev(Kept 64 ltac:(lia))(Kept 192 ltac:(lia)));exact Old. }
intros v t Run Time.
{ refine(Ykf8 YKb 100 opcode h ev YgIB(YjVE s ev rec)M Fr _ _ _ _ _ opcode[]h h _ t YgIC YkfH(lr0 _ _)_(conj Live(N.le_refl _))Run Logic.I).
- intros og x y Eq _ _;exact(Move og x y Eq).
- intros og x(Q&_);exact(conj Q(N.le_refl _)).
- intros og x(Q&Old);exact(conj(proj1(proj1(proj1(proj1 Q))))Old).
- intros og q x r0 y Ok At Own Ev Flow.
exact(Yet5 opcode h(YjVE s ev rec og)(Move og)YKb YgIB(Leaves og)(Calls _ _ Run Time og)q Ok x r0 y At Own Ev Flow).
- intros og key sh f args q Ok;exact(Calls _ _ Run Time og(DecCall key sh f args q)f args Ok(conj eq_refl eq_refl)).
- intros x i L;discriminate L. }
Qed.
End QdKi.
Module Qsk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qk8 QuZ QcM QlQ QbZ QyI QaF Qer Qcn FrameIterationWork Qa5 QbL Qao QbU Qam QbK QaR QQ QbF Qbd QaA QJ Q4Q QVO QN QG Qap Qa3 QfS.
Import SourceSemantics.
Import QuE QF7 Qe5 QbTC Qb9 QgD Qh0 QeD Qy7 QcM Qet QgA Qlk QVO Qbd QaP QaI Qab Qbs Qag QY QaF QaA Qap Qaj.
Import QbK Qcn QDw Qj5 QbF QPa Qkh Qai Qcs Qbr QG QaR Qah Qb8 Qa5 QRx QvN QyS Qt8.
Import ProtectedGlobal.
Import Qam Qfr FrameIterationWork QbU Qer.
Import Qwc Qdu QkI QfJ Qwf QwR QN QT Qaa QZ Qao QQ QbI QfS QbL Qa6 QaG QlQ Qgi Qhv QtQ QbZ QdY Qbb Qa3 Qarf QJ Qac.
Import words alignment.
Import lemmas.
Import asm.
Import extra.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import Qg1 Qmo Qpc.
Import Qfx QaG QaI Qa5 Qb8 Qap QaA QaR.
Import QaF Qao FrameIterationWork Qbd.
Import QdI Qbr Qp3 Qcw QbU Qeg.
Import QZ6 QbCW QbCa QbI QbCZ Q8R QbCR QdY QbCg QbL QgA Qom QyS QAk QbF.
Import Qai.
Import QN QT QJ QaN Qc4 ProtectedGlobal Qbx.
Import QQ QY QaX Qah QaT QG QZ Qam Qaa Qdh Qac Qaj QgU QaJ Qgb Qag QbX Qab Qau Qfq Qa7 Qay Qbb.
Import Ast HostMemory.
Import Qgi QfS.
Import QbZ4 QbsG Qbvf Qbvd QbZ3 Qbl7 QbYL QbiB QbiD QdU QZ QT QaF Qaa QaG QbI QaN QQ QbF Qac Qai QJ Qab QY QN SiteTracker.
Import QcLA QyX QlQ Qah QG.
Import panSem.
Import QgG Qe5 QcM Qsd Qcn FrameIterationWork Qa5 QbU Qam Qbr QaR QaA Qb9 QjP Qap QoW QrF.
Import QhE QbZ QaG Qau Qah Qay QyS QxV Qfr QlQ Qet QaF QwR QbO QbF Qbd Qai QY QG QfS Qt8 QyX.
Import BBCopy QbI QdY QaI.
Import Qat QT Qao Qtp QQ Qac QJ Qab Qaj QN QZ Qaa.
Import Base.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import list.
Import ffi.
Import Qat QZ QT Qaa Qao Qah Qtp QQ QbO Qac Qai QJ QY QN Qau QG Qab QfJ.
Import alignment.
Import SourceSemantics.
Import Qao QbO Qji QW0 QT1 QaJ Qay Qpu QT.
Import Qat QG QN QaI QJ.
Import FrameIterationWork.
Import Qbd.
Import Qa5 QbI Qcs QY Qjv QnS Qhr QdI QaG QbZ QkI QZ QaF Qaa Qab Qac QgA QfJ QmF QgG Qe5 Qa3 Qb9 Qbr Qb8 Qcn Qap QaA QaR QbU Qam QgD Qet Qkn.
Import Qja Qah QQ Qai QcM BBCopy.
Import Qh0 QeD.
Import SourceSemantics.
Import Qk8 BBPc Qlk Qg8 QT1 QW0.
Import Q5r Qwc Qh3 Qer QbTC QuE QgA Q50 QD7 Qd0E.
Import QgG Qe5 QcM Qsd Qcn FrameIterationWork Qa5 QbU Qam Qbr QaR QaA Qb9 QjP Qap QoW QrF.
Import QhE QbZ QaG Qau Qah Qay QyS QxV Qfr QlQ Qet QaF QwR QbO QbF Qbd Qai QY QG QfS Qt8 QyX.
Import BBCopy QbI QdY QaI.
Import Qat QT Qao Qtp QQ Qac QJ Qab Qaj QN QZ Qaa.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import Qat QZ QT Qaa Qao Qah Qtp QQ QbO Qac Qai QJ QY QN Qau QG Qab QfJ.
Import lemmas.
Import asm.
Import alignment.
Import SourceSemantics.
Import Qhr QbZ QaF Qao QaG QbI Qah QQ QbO Qbd Qac Qji Qai QJ QY QN QG QW0 QT1 QaJ Qay Qpu QT Qh0 Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaI QJ Qa5.
Import FrameIterationWork.
Import SourceSemantics.
Import Qbd.
Import Qa5 QbI Qcs QY Qjv QnS Qhr QdI QaG QbZ QkI QZ QaF Qaa Qab Qac QgA QfJ QmF QgG Qe5 Qa3 Qb9 Qbr Qb8 Qcn Qap QaA QaR QbU Qam QgD Qet Qkn.
Import Qja Qah QQ Qai QcM BBCopy.
Import Qh0 QeD.
Import SourceSemantics.
Import Qe5.
Import Qk8 BBPc Q50 Qlk QuE Qb9 QrF Qg8 QT1 QW0.
Import Q5r Qwc Qer.
Import QIa QCD Qww QpX Qa3 Qaa QdY Qja QyM Qaj Qtp Qdh QxV QbIV Qag QyX QdI.
Import QZQ QbIP Qab SiteTracker.
Import QyS QgG Qat QT Qfr Qet QwR QbO QbF Qbd QY QfS Qt8.
Import QDr FirstDirectRows Qy7 Qbx Qay.
Import Qhr QbSE Qg8 BBCopy QcM Qsd QcJr QlQ QbZ QaF Qcn FrameIterationWork Qa5 Qao QbU Qam QaG QbI Qah QaJ Qcs QT1 QcNk QcNa QcJq QcK8 QcJn Qbr QaR QQ QaI Qac Qai QaA QJ QN Q15 QG Qap QoW.
Import QTt QcPU QcPj QZ.
Import HostMemory.
Import QgG Qe5 QcM Qsd Qcn FrameIterationWork Qa5 QbU Qam Qbr QaR QaA Qb9 QjP Qap QoW QrF.
Import QhE QbZ QaG Qau Qah Qay QyS QxV Qfr QlQ Qet QaF QwR QbO QbF Qbd Qai QY QG QfS Qt8 QyX.
Import BBCopy QbI QdY QaI.
Import Qat QT Qao Qtp QQ Qac QJ Qab Qaj QN QZ Qaa.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import Qat QZ QT Qaa Qao Qah Qtp QQ QbO Qac Qai QJ QY QN Qau QG Qab QfJ.
Import lemmas.
Import asm.
Import alignment.
Import SourceSemantics.
Import Qhr QbZ QaF Qao QaG QbI Qah QQ QbO Qbd Qac Qji Qai QJ QY QN QG QW0 QT1 QaJ Qay Qpu QT Qh0 Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaI QJ Qa5.
Import FrameIterationWork.
Import SourceSemantics.
Import Qbd.
Import Qa5 QbI Qcs QY Qjv QnS Qhr QdI QaG QbZ QkI QZ QaF Qaa Qab Qac QgA QfJ QmF QgG Qe5 Qa3 Qb9 Qbr Qb8 Qcn Qap QaA QaR QbU Qam QgD Qet Qkn.
Import Qja Qah QQ Qai QcM BBCopy.
Import Qh0 QeD.
Import SourceSemantics.
Import Qe5.
Import Qk8 BBPc Q50 Qlk QuE Qb9 QrF Qg8 QT1 QW0.
Import QcYn Q5r Qcnz Qwc QFG QD7 QH6 QyI Q4Q QbK QbR Qhv Qot Qjb QiA QFX QH0 Qap QaA QdKh QdKi.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem YkfJ {F}(s t:state 64 F)ev rec tail origin stack n amount:nested_frames origin stack((ev,rec)::tail) ->YaI s ev rec tail ->YE t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->Yd9 s t ev rec ->YHP t(ev,rec)+amount<=YHP s(ev,rec) ->YeY s n ->exists m,YeY t m/\m+amount<=n.
Proof.
intros Nest(Es&Rs&Spill)Et Rt Obs Drop Input.
destruct(YaM _ _ _ Nest)as((_&Gap&_) &_).
assert(High:YWv tail(fun a=>w2n ev+280<=w2n a)).
{ inversion Nest;subst;[intros f I;contradiction|].
match goal with Old:nested_frames _ _((?parent,?prev)::?older) |- _=>destruct(YaM _ _ _ Old)as(G&_);exact(YbTz parent prev older(w2n ev+280)G ltac:(lia))end. }
assert(Same:YgY t tail=YgY s tail).
{ apply(Y6z s t tail _ High);intros a H;apply Obs;split;[now right|].
intro Eq;rewrite Eq,Yo in H by(pose proof(w2n_lt ev);lia);lia. }
pose proof(Yqp s t ev rec _ _ Spill(proj1(YqF _ _ _ _ _ Nest))Obs)as End.
assert(N:n=YgY s((ev,rec)::tail)).
{ apply(YEp s);[exact Input|exists ev,rec,((ev,rec)::tail);auto 8]. }
exists(YgY t((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto 8|].
rewrite N;change(YHP t(ev,rec)+YgY t tail+amount<=YHP s(ev,rec)+YgY s tail);lia.
Qed.
Definition YLM {F}(x:state 64 F):=exists ev rec,Yh4 x ev rec/\YH ev/\w2n rec+104<=w2n ev/\spendable x ev<100.
Definition charged_call(start:S)(x y:S)pc(byte:word 8):=let en:=Ybg(YaX(dec_clock x))pc in forall u ev rec,reached QG.entry_call start Yz en ->evaluate(Yz,en)=(None,u) ->clock y<=clock u ->mapped en ->YaB x ev rec ->Yh4 en ev rec ->Yad en ev ->YH ev ->w2n rec+104<=w2n ev ->YdL en u ev rec/\ forall z rv,evaluate(dispatcher,YaY en(w2w byte))=(Some(panSem.Return rv),z) ->spendable z ev+100<=spendable en ev.
Theorem charged_round input ctxt s0 k(byte:word 8)(x y:S)credit j pc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in w2n byte<>253 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->let en:=Ybg(YaX(dec_clock x))pc in eval en Yar=Some(ValWord(w2w byte)) ->YbX start x ->Yli x ->reached QG.entry_call start Yb7 x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->YeY x credit ->source_work YF YR(dec_clock x)=Some j ->~YbE(dec_clock x)y j ->charged_call start x y pc byte -> (exists m,YeY y m/\m+100<=credit) \/YLM x.
Proof.
intros D start NR Pc en Fetch Bank Meter Loop On Run Pot W NC Rule.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Loop)as Mx.
pose proof Bank as(ev&rec&tail&origin&stack&Live&Nest&Spill&_&_&Buf&_).
destruct(Ye8 x On)as(w&G&Pos&Tick).
assert(Iter:reached QG.entry_call start YR(dec_clock x))by(eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]).
pose proof(Yka _ start(dec_clock x)y j pc(proj1 Mx)Iter Run W NC Pc)as Site.
destruct(YlL(dec_clock x)y j(proj1 Mx)Run W)as[Clean|(p&u&b&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
pose proof(Yka _ _(dec_clock x)y j pc(proj1 Mx)(reached_root _ _)Run W NC Pc)as Local0.
pose proof(Ya7 _ _ _ _ _ _ _ _ Local0 Run Call)as Time.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 Live)as(E&R&_).
assert(Aligned:Yh4 en ev rec).
{ refine(Ysb x en ev rec eq_refl(conj Live _)).
destruct Meter as(base&c& (_&a&r&A&_&L&_) &_);unfold YE in E,A;rewrite E in A;injection A as<-;exact L. }
destruct(N.lt_ge_cases(spendable x ev)100)as[Poor|Rich].
{ right;exists ev,rec;split;[exact Aligned|split;[exact Fr|split;[exact Gap|exact Poor]]]. }
left;destruct(Rule u ev rec Site Call Time(path_mapped _ _ _ _ M Site)Live Aligned(Yed x en ev eq_refl Buf)Fr Gap)as((Next&Keep) &Ret).
destruct(proj1(Yey u y ev rec(f_equal(@Yx _)End)Next))as(Et&Rt&_).
assert(Obs:Yd9(dec_clock x)y ev rec).
{ intros a A;rewrite(f_equal(@memory 64 _)End:memory y=memory u);exact(Keep a A). }
destruct(YC6(dec_clock x)y j Run W)as[Finish|Ready];[contradiction|].
destruct(YaoV(dec_clock x)y j(proj1 Mx)Run W)as(e&Event&_&_).
assert(Em:empty_word x)by exact(YeQ input ctxt s0 k _ _ x(strlit "evm_empty")D Loop ltac:(cbn;auto)).
assert(Debit:spendable y ev+100<=spendable(dec_clock x)ev).
{ destruct e as[q|b0 q|b0 q h].
- exfalso;apply NC;exact(YCe(dec_clock x)y j q(proj1 Mx)Run W Event).
- destruct Event as(p1&z&rv&P1&F1&_&Body&Ez);pose proof(YgI(dec_clock x)p1 pc b0 byte P1 Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b0.
rewrite Pc in P1;injection P1 as<-.
change(spendable(Yl y)ev+100<=spendable en ev);rewrite Ez;exact(Ret z rv Body).
- destruct(YfSR(dec_clock x)y(opcode_failed b0 q h)j ev rec Mx Em Fr Gap Et Rt Run W Event NC)as[Keep0|Burn].
+exfalso;destruct Event as(p1&z&ex&P1&F1&_);destruct Keep0 as(p2&u2&P0&Raise).
rewrite P1 in P0;injection P0 as<-;pose proof(YfSU(Ybg(YaX(dec_clock x))p1)_ b0(proj1 Mx)Raise)as Revert.
pose proof(YgI(dec_clock x)p1 pc b0 byte P1 Pc F1 Fetch)as Same;lia.
+rewrite Burn;exact Rich. }
assert(Bit:Ygn y ev rec<=1)by(unfold Ygn;destruct(_&&_)%bool;lia).
refine(YkfJ(dec_clock x)y ev rec tail origin stack credit 100 Nest(conj E(conj R(Qh3.YhJ x(dec_clock x)ev rec _ eq_refl Spill)))Et Rt Obs _(YKV x(dec_clock x)credit eq_refl eq_refl Pot)).
change(spendable y ev+1+Ygn y ev rec+100<=spendable(dec_clock x)ev+1+Ygn(dec_clock x)ev rec);rewrite(Ready ev rec E R);lia.
Qed.
Lemma YkfK {F}(en z:state 64 F)op f p rv ev: (exists cost,Yf6 op dispatcher=Some(cost,Some(Yki f))) ->FLOOKUP Yi f=Some([],(p,One)) ->mapped en -> (forall v u,evaluate(p,set_locals FEMPTY(dec_clock(YaY en op)))=(Some(panSem.Return v),u) ->spendable u ev+100<=spendable en ev) ->evaluate(dispatcher,YaY en op)=(Some(panSem.Return rv),z) ->spendable z ev+100<=spendable en ev.
Proof.
intros(cost&R)Fn M Pay Body.
destruct(Yly _ _ _ R(YaY en op)eq_refl)as(_&Eq&_);rewrite Eq in Body.
destruct(YaT6 f p(YaY en op)z rv(proj1 M)(Yxk _ _ Fn)Body)as(v&last&E&Mem&_).
pose proof(Pay v last E)as Drop.
unfold spendable,Ybk,Yj in*;rewrite Mem;exact Drop.
Qed.
Definition YkfL(start:S)lower byte head x y j pc(b:word 8):=reached QG.entry_call start driver head/\Qbr.driver_prefix head x/\Yan Yaq x=true/\ evaluate(YR,dec_clock x)=(None,y) /\Yan Yaq y=true/\lower<clock y/\YbX start x/\Yli x/\ source_work YF YR(dec_clock x)=Some j/\~YbE(dec_clock x)y j/\w2n b=byte/\ eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc/\eval(Ybg(YaX(dec_clock x))pc)Yar=Some(ValWord(w2w b)) /\ ~Ysw(dec_clock x)b/\~Ysj(dec_clock x)b.
Theorem load_round input ctxt s0 k lower head x y j pc b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->dispatch_ready 84(Y3E start)start lower ->YkfL start lower 84 head x y j pc b ->charged_call start x y pc b.
Proof.
intros D start U P Ready(At&Past&On&Run&Next&Time&Bank&Meter&W&NC&Byte&Pc&Fetch&NE&NS).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
set(en:=Ybg(YaX(dec_clock x))pc)in*.
intros u ev rec Site Call Tu Men Live Aligned Pe Fr Gap.
pose proof(YUm input ctxt s0 k lower 84(Y3E start)D ltac:(unfold YfP;cbn[List.In];tauto)Ready head x y j pc b At Past On Run Next ltac:(lia)Bank W NC Byte Pc Fetch NE NS ev rec Live Fr Gap)as Fields.
pose(a:=en);assert(Frame:Yl en=Yl a)by reflexivity.
pose proof(proj1 Aligned)as Se;pose proof(proj2 Aligned)as Al.
assert(Low:lower<=clock u)by lia.
rename Run into Iter;pose proof Call as Run.
assert(Head:Y3E start en ev rec).
{ destruct Fields as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&aa&ak&L&H).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,aa,ak;split;[|rewrite Frame;exact H].
exact(YnF a en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Frame)(f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame)L). }
pose proof(Yhyg input ctxt s0 k en u ev rec lower D U P Site Run Low Se Fr Head)as Cache.
pose proof(Yhyf input ctxt s0 k en u ev rec lower D U P Site Run Low Se Cache)as Frames.
destruct Head as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&aa&ak&L&_).
pose proof(proj1 L)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yim input ctxt s0 k en D Site)as(block&kb&Lo&Kal&B&Key&Space).
rewrite Bs in B;injection B as<-.
pose proof(YfN input ctxt s0 k en bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
unfold w2w in*;rewrite Byte in*.
assert(Fn:FLOOKUP Yi(strlit "op_sload")=Some([],(Yh guestFn_op_sload,One)))by(vm_compute;reflexivity).
pose proof(YPt _ _ en u _ _ _ sload_route Fn(reached_root _ _)Fetch Ms Run)as Body.
set(h:=set_locals FEMPTY(dec_clock(YaY en(n2w 84))))in*.
assert(All:forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros p v Here;pose proof(reached_trans _ _ _ _ _ _ Body Here)as R.
destruct(YkZ input ctxt s0 k en p v D Site R)as(block&B&K).
rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)ProofBatch0145.QH6.load_keeps_bs R))in B.
pose proof(eq_trans(eq_sym Bs)B)as B2;injection B2 as<-;exact K. }
assert(Sites:YQJ h rec bs pl rows n bo arr tx log builder msg fence first ev).
{ refine(Frames h Body eq_refl _ _ _ _ _ _ _ _ _ _ _ _ aa ak _).
exact(YnF en h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl L). }
split.
- exact(proj1(YgDh en u ev rec bs pl rows n bo arr tx log builder msg fence first kb aa ak Ms Fr Gap(conj Se Al)L Key ltac:(lazymatch type of Lo with(?b<= ?c)%N=>change(2701131776<=c)in Lo end;lia)Space Order All Sites Fetch Run)).
- intros z rv Disp;refine(YkfK en z _ _ _ rv ev sload_route Fn Ms _ Disp);intros v w Handler.
exact(YkfG h bs pl rows n bo arr tx log builder msg fence first ev rec kb aa ak Ms(YnF en h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl L) (proj1(proj1 Se))Fr Gap Key ltac:(lazymatch type of Lo with(?b<= ?c)%N=>change(2701131776<=c)in Lo end;lia)Space All Order Sites(conj Se Al)v w Handler).
Qed.
Theorem YkfM input ctxt s0 k(s t:S)ev rec lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YaB s ev rec ->Yad s ev ->YH ev ->w2n rec+104<=w2n ev ->store_sites lower s ev rec ->YdL s t ev rec/\ forall z rv,evaluate(dispatcher,YaY s(n2w 85))=(Some(panSem.Return rv),z) ->spendable z ev+100<=spendable s ev.
Proof.
intros D start Site Fetch Run Time St Buf Fr Gap Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YhzW input ctxt s0 k s D Site)as(bs&kb&Bs&Key&Fit&Fits).
assert(Route:exists cost,Yf6(n2w 85)dispatcher=Some(cost,Some(Yki(strlit "op_sstore"))))by(vm_compute;eexists;reflexivity).
assert(Fn:FLOOKUP Yi(strlit "op_sstore")=Some([],(Yh guestFn_op_sstore,One)))by(vm_compute;reflexivity).
pose proof(YPt _ _ s t _ _ _ Route Fn(reached_root _ _)Fetch Ms Run)as At.
set(h:=set_locals FEMPTY(dec_clock(YaY s(n2w 85))))in*.
pose proof(YhE s s h ev rec eq_refl(conj(conj St(fun _ _=>eq_refl))Buf))as Live.
assert(All:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros p u Here;pose proof(reached_trans _ _ _ _ _ _ At Here)as Path.
destruct(YkZ input ctxt s0 k s p u D Site Path)as(b&B&Sk).
rewrite(YwT s u _(proj1 Ms)Path),Bs in B;injection B as<-;exact Sk. }
split.
- refine(Y7v s t ev rec _ Fetch Ms Fr Gap _ Run);intros z r Step Good.
refine(YzH(YaY s(n2w 85))z _ _ _(fun x=>YdL s x ev rec)r Route(Yxk _ _ Fn)eq_refl Ms _ _ Step Good).
+intros x y Eq B;exact(Ysc s x y ev rec Eq B).
+intros y o Body Flow.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Body)as Bound.
exact(proj1(proj1(YicY s h y ev rec kb bs lower o Ms Fr Gap Key Fit Fits All(Frames h At eq_refl)Live Body Flow ltac:(lia)))).
- intros z rv Disp;refine(YkfK s z _ _ _ rv ev Route Fn Ms _ Disp);intros v y Body.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Body)as Bound.
exact(YkfI s h ev rec kb bs lower Ms Fr Gap Key Fit Fits All(Frames h At eq_refl)Live v y Body ltac:(lia)).
Qed.
Theorem YkfN input ctxt s0 k lower head x y j pc b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Ym4 start lower ->dispatch_ready 85(YxL lower)start lower ->YkfL start lower 85 head x y j pc b ->charged_call start x y pc b.
Proof.
intros D start Warm Ready(At&Past&On&Run&Next&Time&Bank&Meter&W&NC&Byte&Pc&Fetch&NE&NS).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
set(en:=Ybg(YaX(dec_clock x))pc)in*.
intros u ev rec Site Call Tu Men Live Aligned Pe Fr Gap.
assert(Buf:Yad x ev)by exact Pe.
pose(a:=en);pose proof Call as Call';clear Call;rename Call' into Call.
assert(TimeU:clock y<=clock u)by exact Tu.
pose proof(YUm input ctxt s0 k lower 85(YxL lower)D ltac:(unfold YfP;cbn[List.In];tauto)Ready head x y j pc b At Past On Run Next ltac:(lia)Bank W NC Byte Pc Fetch NE NS ev rec Live Fr Gap)as Memory.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yay _ _ _ _(Yck head x Past))as Ck;lia).
destruct(Warm head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YIQ bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
destruct(Yo5 bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)as(e&r&aa&ak&_&_&_& (Act&_) &L).
pose proof(Yey x a ev rec eq_refl Live)as Sa.
pose proof Sa as((Act2&_) &_).
unfold YE in Act,Act2;rewrite Act2 in Act;injection Act as<-.
unfold w2w in*;rewrite Byte in*.
exact(YkfM input ctxt s0 k a u ev rec lower D Site Fetch Call ltac:(lia)Sa(Yed x a ev eq_refl Buf)Fr Gap(Yhze input ctxt s0 k a ev rec lower bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 aa ak D Site Sa Fr L Memory)).
Qed.
  Theorem YkfO input ctxt s0 k cut(x y:S)n j pc(b:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YjVa start cut ->reached QG.entry_call start Yb7 x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->cut+1<clock y ->YbX start x ->Yli x ->YeY x n ->source_work YF YR(dec_clock x)=Some j ->~YbE(dec_clock x)y j ->List.In(w2n b) [84;85] ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybg(YaX(dec_clock x))pc)Yar=Some(ValWord(w2w b)) -> (exists m,YeY y m/\m+100<=n) \/YLM x.
Proof.
intros D start(Layout&U&P&Warm&Light&_)At On Run Next Time Bank Meter Pot W NC In Pc Fetch.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
destruct(YLR start x(proj1 M)At)as(head&Top&Past).
refine(charged_round input ctxt s0 k b x y n j pc D _ Pc Fetch Bank Meter At On Run Pot W NC _).
{ cbn[List.In]in In;destruct In as[H|[H|[]]];rewrite<-H;discriminate. }
destruct(classic(Ysw(dec_clock x)b \/Ysj(dec_clock x)b))as[Short|Long].
{ intros u ev rec Site Call _ Me Live Al Buf Fr Gap.
set(en:=Ybg(YaX(dec_clock x))pc)in*.
assert(Case':Ysw en b \/Ysj en b)by exact Short.
destruct(YgDn en u ev rec b Case' Fetch Me Fr Gap Al Call)as(B&_&_).
split;[exact B|intros z rv Body;exfalso].
refine(YjU0 en z ev rec b rv _ Case' Me Fr(proj1(proj1 Al))Body).
rewrite funded_residual_bytes_checked;cbn[List.In]in In|- *;tauto. }
pose proof Light as(_&_&_&_&Ld&St&_).
cbn[List.In]in In;destruct In as[H|[H|[]]].
- refine(load_round input ctxt s0 k(cut+1)head x y j pc b D U P Ld _).
repeat split;try assumption;try(symmetry;exact H);intro Q;apply Long;[left|right];exact Q.
- refine(YkfN input ctxt s0 k(cut+1)head x y j pc b D Warm St _).
repeat split;try assumption;try(symmetry;exact H);intro Q;apply Long;[left|right];exact Q.
Qed.
End Qsk.
Module QJy.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qmo QT QJ QuM.
Import string.
Import mlstring.
Import finite_map.
Import Qjf QbX QN Qe7 QSX.
Import words.
Import Qvv QyQ Qap QJ QaR QfC Qh7.
Import Qa3 Qa5 QaI QaA QbY FrameIterationWork.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma same_some {A} (a b:A):Some a=Some b ->a=b.
Proof. congruence. Qed.
  Definition YkfP unit cheap dear cap room:=4+(4+cheap)*cap+dear*(room/unit+2).
Definition YkfQ {F} (s:state 64 F):=forall r t k,evaluate(Yb7,s)=(r,t) ->r<>Some TimeOut ->source_work YF Yb7 s=Some k ->k<=4.
Lemma YkfR {F} (s:state 64 F):~Ymw s ->YkfQ s.
Proof.
intros Off r t k E NT W;unfold Yb7 in*;rewrite YaW in W;cbn[work_layer]in W;unfold Yan in W.
destruct(eval s Yaq)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;reflexivity].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in W;[injection W as<-;reflexivity|].
exfalso;apply Off;exists v;split;[exact G|intro e;apply(proj2(bool_decide_spec _))in e;congruence].
Qed.
    End QJy.
Module Qtw.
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
Import list.
Import extra.
Import ffi.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import panSem.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import list rich_list.
Import Qj9 QuZ Qkn QBJ Qxk QgG Qjv QT Qj5 QU Ql1 QvN QaF Qer Qh7 Qcn FrameIterationWork Qa5 QbU Qam Qah QaP QAD Qn2 Qb6 QaR QQ QdP QG5 QHb QJC QFG QJD QF7 QIO QG0 QG6 QD7 QJE QJr QH6 QG7 QAZ QBo QFE QgA Qac QaA Qp3 QJ QyY QN Qht QG Qap Qa3.
Import Qet.
Import QkH QEb.
Import Lia.
Import ffi.
Import pan_commonProps.
Import List.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory GasLimit.
Import Submission.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QAv QCf Qg1 Qh6 Qfg QcU QoW Qsd QzS QkH QY QN QFG QF7 QFE QH0 QIK Qq4 QIa QxV QyM Qay QCD Qa3 QaI.
Import Qap QaA QJ Qbd Qfr QaB QbU FrameIterationWork Qcn Qlk.
Import QcH Qb6 QbV QIP QIQ Qp3 QaR Qy7 QKg QfU Qgr QcN QsL Qwv Qsk.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
    Lemma YkfS {F} ck(s t:state 64 F)j j2:panSem.code s=Yi ->evaluate(YR,s)=(None,t) ->source_work YF YR s=Some j ->YbE(more ck s)(more ck t)j2 ->YbE s t j.
Proof.
intros C E W(mid2&u2&q&Sel&Done&_).
destruct(YahQ _ _ _ _ _ _ _ E W)as(v&fin&b& [= <-] &Body&B& -> &K).
destruct(YQv _ _ _ _ _ Body B)as(mid&i&h&Select&J&Finish&H& ->).
pose proof(YKM ck _ _ _ _ Select ltac:(discriminate))as Again.
pose proof(f_equal snd(eq_trans(eq_sym Again)Sel))as Same;cbn[snd]in Same;subst mid2.
change(Ya mid(strlit "done")(n2w 1))in Done.
destruct(YahR _ _ _ Select J)as[(D&Data&Choices)|(pc&u&n&Pc&Call&N& -> & ->)].
- exists mid,fin,h;split;[exact Select|];split;[exact D|split;[exact Data|split;[exact Finish|split;[exact H|split;[reflexivity|]]]]].
change(j=2+(1+i+h))in K;lia.
- exfalso;destruct(YTW _ _ Call)as(byte&Byte).
assert(D:Ya u(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(YahW(Ybg(YaX s)pc)u n C Call N).
unfold Ybg,YaX;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Finish with evaluate(_,?st)=_=>set(last:=st)in*end.
assert(Dl:Ya last(strlit "done")(n2w 0)).
{ unfold last,YcU,Ya;cbn[set_locals set_var locals res_var].
repeat match goal with|- context[match ?x with Some _=>_|None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
unfold Ya in Done,Dl;rewrite Done in Dl;injection Dl as Dl;discriminate Dl.
Qed.
  Definition YPJ v:=match Yf6(n2w v:word 64)dispatcher with Some(c,_)=>c|None=>0 end.
Definition storage_cheap:=Eval vm_compute in N.max(YPJ 84+(4+load_early)) (YPJ 85+(4+store_early)).
Lemma load_route_steps:Yf6(n2w 84:word 64)dispatcher=Some(YPJ 84,Some(Yki(strlit "op_sload"))).
Proof. vm_compute;reflexivity. Qed.
Lemma store_route_steps:Yf6(n2w 85:word 64)dispatcher=Some(YPJ 85,Some(Yki(strlit "op_sstore"))).
Proof. vm_compute;reflexivity. Qed.
Lemma load_steps_bound:YPJ 84+(4+load_early)<=storage_cheap.
Proof. vm_compute;discriminate. Qed.
Lemma store_steps_bound:YPJ 85+(4+store_early)<=storage_cheap.
Proof. vm_compute;discriminate. Qed.
Theorem poor_round input ctxt s0 k(x y:S)i j pc(b:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YR x ->evaluate(YR,x)=(None,y) ->source_work YF YR x=Some i ->~YbE x y i ->List.In(w2n b) [84;85] ->eval x(Ybb(strlit "ev")0)=Some pc ->let en:=Ybg(YaX x)pc in eval en Yar=Some(ValWord(w2w b)) ->source_work YF dispatcher(YaY en(w2w b))=Some j ->YLM x ->j<=storage_cheap.
Proof.
intros D start Iter Run W NC In Pc en Fetch J(ev&rec&Al&Fr&Gap&Poor).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(Yka _ start x y i pc(proj1 Mx)Iter Run W NC Pc)as Site.
destruct(YlL x y i(proj1 Mx)Run W)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
destruct(YaoT x y i(proj1 Mx)Run W)as[Clean|(p&b' &z&j2&P1&F1&J2&Ends)];[contradiction|].
rewrite Pc in P1;injection P1 as<-.
pose proof(YgI x pc pc b' b Pc Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b'.
pose proof(path_mapped _ _ _ _ M Site)as Me.
destruct(YhzW input ctxt s0 k en D Site)as(bs&kb&Bs&Key&Fit&Fits).
change(w2n Qad.Yy)with 2952790016 in Fit,Fits.
assert(Ran:exists r,evaluate(dispatcher,YaY en(w2w b))=(r,z) /\r<>Some TimeOut).
{ destruct Ends as[(rv&E&_)|(exn&h&E&_)];eexists;(split;[exact E|discriminate]). }
destruct Ran as(r&Ran&Nt).
assert(One:forall v f body n,w2n b=v ->Yf6(n2w v:word 64)dispatcher=Some(YPJ v,Some(Yki f)) ->FLOOKUP Yi f=Some([],(Yh body,One)) ->List.In body[guestFn_op_sload;guestFn_op_sstore] ->before Yp5 100 early_table YkfE[] (Yh body)=Some n ->j<=YPJ v+(4+n)).
{ intros v f body n Byte Route Fn Member Quote.
assert(Word:(w2w b:word 64)=n2w v)by(unfold w2w;now rewrite Byte).
rewrite Word in*.
pose proof(YPt _ _ en u _ _ _(ex_intro _ _ Route)Fn(reached_root _ _)Fetch Me Call)as Body.
set(h:=set_locals FEMPTY(dec_clock(YaY en(n2w v))))in*.
assert(All:forall p u0,reached(Yh body)h p u0 ->FLOOKUP(globals u0)Qbx.sk_key=Some(ValWord(YD bs))).
{ intros p u0 Here;pose proof(reached_trans _ _ _ _ _ _ Body Here)as Path.
destruct(YkZ input ctxt s0 k en p u0 D Site Path)as(b1&B1&Sk).
rewrite(YwT en u0 _(proj1 Me)Path),Bs in B1;injection B1 as<-;exact Sk. }
pose proof(Yly _ _ _ Route(YaY en(n2w v))eq_refl)as(_&Eq&Price).
rewrite Eq in Ran.
destruct(YaD YF(Yki f)(YaY en(n2w v)))as(l&L);rewrite L,J in Price.
assert(j=YPJ v+l)by exact(YkeD _ _ Price);subst j.
destruct(YkeH f _ _ z r l(Me:mapped(YaY en(n2w v)))Fn Ran Nt L)as(r' &u' &h' &E' &Nt' &H' &Le).
pose proof(poor_handler body h u' ev rec kb(YD bs)n r' h' Member(Me:mapped h)Fr Gap Key Fit Fits All(Ysb x h ev rec eq_refl Al)Poor Quote E' Nt' H');lia. }
cbn[List.In]in In;destruct In as[H|[H|[]]].
- refine(N.le_trans _ _ _(One 84 _ _ _(eq_sym H)load_route_steps _(or_introl eq_refl)load_early_checked)load_steps_bound).
vm_compute;reflexivity.
- refine(N.le_trans _ _ _(One 85 _ _ _(eq_sym H)store_route_steps _(or_intror(or_introl eq_refl))store_early_checked)store_steps_bound).
vm_compute;reflexivity.
Qed.
  Theorem YkfT input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yot start ->Yg3 start ->YjVq start 1.
Proof.
intros D start(T&Full)Checked.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
destruct(Ygb start M(Qaw.Yab _ _ _ D)(Ygc _(proj1 M)Checked))as(U0&P0).
destruct(Ycn _ _ _ U0 P0)as(U&P).
destruct(Ycn _ _ _ U P)as(U2&P2).
destruct(Full 0 U P)as((_&Inside) &_).
pose proof(proj1(proj2(proj2(Full 1 U2 P2))))as Roll.
destruct(Inside(N.le_0_l _))as((Seeds&_) &Ready&Au&Inflight&Heads&Debits&Steps&Warm&Light&Paid&Create&Clean).
refine(conj Roll(conj U2(conj P2(conj Warm(conj Light(conj Paid(conj Create(conj Clean(conj _ _))))))))).
- exact(YjVu input ctxt s0 k 1 D Roll U P Seeds Inflight).
- exact(YjVv input ctxt s0 k 0 D U P Ready Au(T 1 U P)Heads Debits Steps).
Qed.
  Definition storage_rounds root(start:S):=forall s t credit j b i,reached root start Yb7 s ->mapped s ->Ymw s ->clock s<>0 ->YeY s credit ->evaluate(YR,dec_clock s)=(None,t) ->Ymw t ->source_work YF YR(dec_clock s)=Some j ->List.In(w2n b) [84;85] ->~YbE(dec_clock s)t j ->YpW(dec_clock s)t b i ->j<=139+i ->j<=139+storage_cheap \/exists m,YeY t m/\m+100<=credit.
Theorem storage_from_raised input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YjVq(set_clock(k+3)s0)1 ->storage_rounds QG.entry_call start.
Proof.
intros D start Prem s t credit j b i At M Act Tick Pot Run Act' W In NC(pc&Pc&Fetch&I)Le.
assert(Mu:mapped(set_clock(k+3)s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
destruct Act as(v&G&NZ).
assert(Iter:reached QG.entry_call start YR(dec_clock s))by(eapply reached_child;[exact At|exact(while_body_run _ _ _ v G NZ Tick)]).
set(x:=more 3 s);set(y:=more 3 t).
assert(Dx:dec_clock x=more 3(dec_clock s))by exact(Y70 3 s Tick).
assert(Up:set_clock(k+3)s0=more 3 start)by(symmetry;apply Y7Z).
assert(Run':evaluate(YR,dec_clock x)=(None,y))by(rewrite Dx;apply YKM;[exact Run|discriminate]).
assert(On:Yan Yaq x=true)by(apply YLF;[exists v;auto|lia]).
assert(On':Yan Yaq y=true)by(apply YLF;[exact Act'|lia]).
assert(Rise:reached QG.entry_call(set_clock(k+3)s0)Yb7 x)by(rewrite Up;exact(Y56 3 _ _ _ _ At)).
destruct(YLR _ _(proj1 Mu)Rise)as(top&Top&Pre).
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Prem)))))))))as Above.
assert(Late:1<clock x)by(change(1<clock s+3);lia).
destruct(Above top Top x Pre On Late)as(Meter&Bank).
destruct(YaD YF YR(dec_clock x))as(j2&W2).
assert(NC2:~YbE(dec_clock x)y j2).
{ intro Clean;apply NC;rewrite Dx in Clean;exact(YkfS 3(dec_clock s)t j j2(proj1 M)Run W Clean). }
assert(Pc2:eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc)by(rewrite Dx,YF3;exact Pc).
assert(Fetch2:eval(Ybg(YaX(dec_clock x))pc)Yar=Some(ValWord(w2w b))).
{ rewrite Dx;change(Ybg(YaX(more 3(dec_clock s)))pc)with(more 3(Ybg(YaX(dec_clock s))pc));rewrite YF3;exact Fetch. }
destruct(YkfO input ctxt s0(k+3)1 x y credit j2 pc b D(YjVr _ _ Prem)Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(Yln 3 s credit Pot)W2 NC2 In Pc2 Fetch2)as[(m&Pm&Deep)|Poor].
- right;exists m;split;[exact(YiA 3 t m Pm)|exact Deep].
- left.
assert(Poor':YLM(dec_clock s)).
{ destruct Poor as(ev&rec&Al&Fr&Gap&Few);exists ev,rec.
exact(conj(Ysb x(dec_clock s)ev rec eq_refl Al)(conj Fr(conj Gap Few))). }
pose proof(poor_round input ctxt s0 k(dec_clock s)t j i pc b D Iter Run W NC In Pc Fetch I Poor')as Small.
lia.
Qed.
  Lemma YkfU P c:covered_starts P ->covered_starts(fun input ctxt s0 k=>P input ctxt s0(k+c)).
Proof.
intros H input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good.
pose proof(evaluate_add_clock_eq _ _ _ _ c(conj Run(YijO res out Good)))as Lift.
exact(H input Gas out events Beh Cover Req Payload Raw Len ctxt s0(k+c)res(set_clock(clock t+c)t)Decls D Lift Good).
Qed.
  End Qtw.
Module QG8.
Import QF7 QbZ4 QbsG Qbvf Qbvd QbZ3 Qbl7 QbYL QbiB QbiD QcLA QbTC QbSj QbSk QbSi QxS QxY QxG QiY QcNb Qco1 Qhl QnJ Qadt Qms Qhi Qgq Qj0 Qh8 Qf1 Qva Qke Qqm QUR Qlf QDw QRx Qxp Q2b Qng QPW Q1B QbF4 QO2 QPC Qof Qsu QBm QUU Qj5 Qa9F QEN Qa3D QPa Qg1 Qmo Qpc Qfx Qcw Qeg QZ6 QbCW QbCa QbCZ QbCR QbCg QoA QbCm QiQ Qarf QeN QqB QbDQ Qom QbDU QV5 QdP Qp5 QfC Q4O QyQ Qer Qvv QPh Qnr Qiq QD2 Qr6 QhS Qgv QaP QXi Qbb QadT Qwf QtQ Qgi QbCA QbD4 Q8R Qfp QhC Qjd Qjt Qaqt QhK Qdu QjS QAk Qkh Qc4.
Import ProtectedGlobal.
Import QaX QgU Qgb QbX Qfq Qa7 QnV QK1 QIs Q0g QO7 QCE QjF QbJ QrT QlW.
Import MessageFields QGW.
Import Qa6 QaN QbY QSX QbA8 Qn2 QaT Qha QUg Qbs Qtj QFk QdU Q0p QyU Qco0 Qd0D Qww QpX QbOb QyM Qdh QbIV Qag.
Import QZQ QbIP SiteTracker.
Import QJ8 QDr QI6 FirstDirectRows Qy7 Qbx QbSE QcJr.
Import QcNk QcNa QcJq QcK8 QcJn Q15 QTt QcPU QcPj Qeb Qqo Qsd Qhy QjP QoW QhE QXQ QxV QlQ QbF QfS QyX QdY Qaj.
Import HostMemory.
Import extra.
Import option.
Import alist.
Import SourceAllocation Challenge NatE Observations SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import Qau Qad.
Import lemmas.
Import asm.
Import alignment.
Import Qao QbO Qji QaJ Qay Qpu QT Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QaI QJ FrameIterationWork Qbd Qa5 QbI Qas Qcs QY.
Import Qjv QnS Qhr QdI QaG QbZ QkI QaF Qab Qac Qir QgA QfJ QmF QgG Qa3 Qbr Qb8 Qcn Qap QaA QaR QbU Qam QgD Qet Qkn Qja Qah QQ Qai.
Import QcM BBCopy Qh0 QeD.
Import SourceSemantics.
Import QgO Qe5 BBPc Q50 Qlk QuE.
Import Qb9 QrF QnO QfO Qg8 QT1 QW0 Q6b QbTD QcYn Q2Z QsR Q5r Qcnz QFG QD7 Qd0E QJD QJE QJC QJr QH6 QIO QHJ.
Import QFG QD7 Qd0E QJD QJE QJC QJr QH6 QIO QHJ.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation scratchStart:=2952790016%N.
  Definition YkfV {F}(s y:state 64 F):=forall ev rec,YaB s ev rec ->YH ev ->w2n rec+104<=w2n ev ->YdL s y ev rec.
Definition YkfW(start:S)lower(Kind:S->S->N->Prop):=forall head x y,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<clock y ->YbX start x ->Y7 x ->Yli x ->forall credit,YeY x credit ->forall j,source_work YF YR(dec_clock x)=Some j ->Kind(dec_clock x)y j ->forall e,YsQ(dec_clock x)y e ->YQt e ->YQH e=false ->YQl e=false ->YkfV(dec_clock x)y.
Theorem YkfX input ctxt s0 k(byte:word 8)(x y:S)credit j pc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in w2n byte<>253 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->let en:=Ybg(YaX(dec_clock x))pc in eval en Yar=Some(ValWord(w2w byte)) ->YbX start x ->Y7 x ->reached QG.entry_call start Yb7 x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->YeY x credit ->source_work YF YR(dec_clock x)=Some j ->~YbE(dec_clock x)y j -> (forall u ev rec,reached QG.entry_call start Yz en ->evaluate(Yz,en)=(None,u) ->clock y<=clock u ->YaB x ev rec ->YH ev ->w2n rec+104<=w2n ev ->YdL en u ev rec) -> (forall u z rv ev rec,reached QG.entry_call start Yz en ->evaluate(Yz,en)=(None,u) ->clock y<=clock u ->YaB x ev rec ->YH ev ->w2n rec+104<=w2n ev ->evaluate(dispatcher,YaY en(w2w byte))=(Some(panSem.Return rv),z) ->spendable z ev<spendable en ev) ->forall e,YsQ(dec_clock x)y e ->YQt e ->YQH e=false ->YQl e=false ->YkfV(dec_clock x)y.
Proof.
intros D start NR Pc en Fetch Bank Arena Loop On Run Pot W NC Keep Pay e _ _ _ _ ev rec Live Fr Gap.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Loop)as Mx.
destruct(Ye8 x On)as(w&G&Pos&Tick).
assert(Iter:reached QG.entry_call start YR(dec_clock x)).
{ eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]. }
pose proof(Yka _ start(dec_clock x)y j pc(proj1 Mx)Iter Run W NC Pc)as Site.
destruct(YlL(dec_clock x)y j(proj1 Mx)Run W)as[Clean|(p&u&b&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
pose proof(Yka _ _(dec_clock x)y j pc(proj1 Mx)(reached_root _ _)Run W NC Pc)as Local0.
pose proof(Ya7 _ _ _ _ _ _ _ _ Local0 Run Call)as Time.
exact(Ysc en u y ev rec(f_equal(@Yx _)End)(Keep u ev rec Site Call Time Live Fr Gap)).
Qed.
Theorem YkfY input ctxt s0 k(byte:word 8)(x y:S)credit j pc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->let en:=Ybg(YaX(dec_clock x))pc in eval en Yar=Some(ValWord(w2w byte)) ->YbX start x ->Y7 x ->Yli x ->reached QG.entry_call start Yb7 x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->YeY x credit ->source_work YF YR(dec_clock x)=Some j ->~YbE(dec_clock x)y j -> (forall u ev rec,reached QG.entry_call start Yz en ->evaluate(Yz,en)=(None,u) ->clock y<=clock u ->mapped en ->YaB x ev rec ->Yh4 en ev rec ->Yad en ev ->YH ev ->w2n rec+104<=w2n ev ->YdL en u ev rec/\spendable u ev<=spendable en ev/\ forall z rv,evaluate(dispatcher,YaY en(w2w byte))=(Some(panSem.Return rv),z) ->spendable z ev<spendable en ev \/YjU1 z) ->forall e,YsQ(dec_clock x)y e ->YQt e ->YQH e=false ->YQl e=false ->YkfV(dec_clock x)y.
Proof.
intros D start Pc en Fetch Bank Arena Meter Loop On Run Pot W NC Rule e _ _ _ _ ev rec Live Fr Gap.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Loop)as Mx.
destruct(Ye8 x On)as(w&G&Pos&Tick).
assert(Iter:reached QG.entry_call start YR(dec_clock x)).
{ eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]. }
pose proof(Yka _ start(dec_clock x)y j pc(proj1 Mx)Iter Run W NC Pc)as Site.
destruct(YlL(dec_clock x)y j(proj1 Mx)Run W)as[Clean|(p&u&b&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
pose proof(Yka _ _(dec_clock x)y j pc(proj1 Mx)(reached_root _ _)Run W NC Pc)as Local0.
pose proof(Ya7 _ _ _ _ _ _ _ _ Local0 Run Call)as Time.
assert(Live':YaB x ev rec)by exact Live.
pose proof(proj1(proj1 Live'))as Ev.
assert(Al:Yh4 en ev rec).
{ refine(Ysb x en ev rec eq_refl(conj Live' _)).
destruct Meter as(base&c& (_&a&r&A&_&L&_) &_).
unfold YE in Ev,A;rewrite Ev in A;injection A as<-;exact L. }
assert(Buf:Yad en ev).
{ refine(Yed x en ev eq_refl _).
destruct Bank as(a&r&tl&root&st&Lv&_&_&_&_&B&_).
pose proof(proj1(proj1 Lv))as E;unfold YE in*;rewrite E in Ev;injection Ev as<-;exact B. }
destruct(Rule u ev rec Site Call Time(path_mapped _ _ _ _ M Site)Live' Al Buf Fr Gap)as(B&_).
exact(Ysc en u y ev rec(f_equal(@Yx _)End)B).
Qed.
Theorem YkfZ input ctxt s0 k lower byte precondition:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in List.In byte YfP ->byte<>253 ->dispatch_ready byte precondition start lower -> (forall a en u(b:word 8)ev rec,Yl en=Yl a ->reached QG.entry_call start Yz en ->w2n b=byte ->eval en Yar=Some(ValWord(w2w b)) ->evaluate(Yz,en)=(None,u) ->lower<=clock u ->YaB a ev rec ->YaB en ev rec ->Yad a ev ->Yad en ev ->YH ev ->w2n rec+104<=w2n ev ->precondition a ev rec ->YdH en ev ->Yem en ->YdL en u ev rec/\ forall z rv,evaluate(dispatcher,YaY en(w2w b))=(Some(panSem.Return rv),z) ->spendable z ev<spendable en ev) ->YkfW start lower(Yv5 byte).
Proof.
intros D start Writer NR Ready Step head x y At Past On Run Next Time Bank Arena Meter credit Pot j W(NC&pc&b&Byte&Pc&Fetch&NE&NS).
pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Loop.
set(en:=Ybg(YaX(dec_clock x))pc)in*.
assert(Al:forall ev rec,YaB x ev rec ->YdH en ev).
{ intros ev rec((Ev&_) &_);destruct Meter as(base&c& (_&a&r&A&_&L&_) &_).
unfold YE in Ev,A;rewrite Ev in A;injection A as<-;exact L. }
pose proof(proj1(Yry x en Meter eq_refl))as Copy.
assert(Buf:forall ev rec,YaB x ev rec ->Yad x ev).
{ intros ev rec((Ev&_) &_);destruct Bank as(a&r&tl&root&st&Lv&_&_&_&_&B&_).
pose proof(proj1(proj1 Lv))as E;unfold YE in*;rewrite E in Ev;injection Ev as<-;exact B. }
assert(Facts:forall u ev rec,reached QG.entry_call start Yz en ->evaluate(Yz,en)=(None,u) ->clock y<=clock u ->YaB x ev rec ->YH ev ->w2n rec+104<=w2n ev ->YdL en u ev rec/\ forall z rv,evaluate(dispatcher,YaY en(w2w b))=(Some(panSem.Return rv),z) ->spendable z ev<spendable en ev).
{ intros u ev rec Site Call Tu Live Fr Gap.
pose proof(YUm input ctxt s0 k lower byte precondition D Writer Ready head x y j pc b At Past On Run Next ltac:(lia)Bank W NC Byte Pc Fetch NE NS ev rec Live Fr Gap)as Fields.
exact(Step en en u b ev rec eq_refl Site Byte Fetch Call ltac:(lia)(Yey x en ev rec eq_refl Live) (Yey x en ev rec eq_refl Live)(Yed x en ev eq_refl(Buf ev rec Live)) (Yed x en ev eq_refl(Buf ev rec Live))Fr Gap Fields(Al ev rec Live)Copy). }
refine(YkfX input ctxt s0 k b x y credit j pc D _ Pc Fetch Bank Arena Loop On Run Pot W NC _ _).
- now rewrite Byte.
- intros u ev rec Site Call Tu Live Fr Gap;exact(proj1(Facts u ev rec Site Call Tu Live Fr Gap)).
- intros u z rv ev rec Site Call Tu Live Fr Gap Body;exact(proj2(Facts u ev rec Site Call Tu Live Fr Gap)z rv Body).
Qed.
Theorem Ykfa input ctxt s0 k(byte:word 8)(x y:S)credit j pc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in List.In(w2n byte)Yg40 -> (Ysw(dec_clock x)byte \/Ysj(dec_clock x)byte) ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybg(YaX(dec_clock x))pc)Yar=Some(ValWord(w2w byte)) ->YbX start x ->Y7 x ->Yli x ->reached QG.entry_call start Yb7 x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->YeY x credit ->source_work YF YR(dec_clock x)=Some j ->~YbE(dec_clock x)y j ->forall e,YsQ(dec_clock x)y e ->YQt e ->YQH e=false ->YQl e=false ->YkfV(dec_clock x)y.
Proof.
intros D start In Case Pc Fetch Bank Arena Meter Loop On Run Pot W NC.
refine(YkfY input ctxt s0 k byte x y credit j pc D Pc Fetch Bank Arena Meter Loop On Run Pot W NC _).
intros u ev rec Site Call _ Me Live Al Buf Fr Gap.
set(en:=Ybg(YaX(dec_clock x))pc)in*.
assert(Case':Ysw en byte \/Ysj en byte)by exact Case.
destruct(YgDn en u ev rec byte Case' Fetch Me Fr Gap Al Call)as(B&_&Pay).
split;[exact B|split;[exact Pay|]].
intros z rv Body;exfalso;exact(YjU0 en z ev rec byte rv In Case' Me Fr(proj1(proj1 Al))Body).
Qed.
Theorem Ykfb input ctxt s0 k(rev:bool)(byte:word 8)(x y:S)credit j pc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in w2n byte=YMA rev ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybg(YaX(dec_clock x))pc)Yar=Some(ValWord(w2w byte)) ->YbX start x ->Y7 x ->Yli x ->reached QG.entry_call start Yb7 x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->YeY x credit ->source_work YF YR(dec_clock x)=Some j ->~YbE(dec_clock x)y j ->forall e,YsQ(dec_clock x)y e ->YQt e ->YQH e=false ->YQl e=false ->YkfV(dec_clock x)y.
Proof.
intros D start Byte Pc Fetch Bank Arena Meter Loop On Run Pot W NC.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
refine(YkfY input ctxt s0 k byte x y credit j pc D Pc Fetch Bank Arena Meter Loop On Run Pot W NC _).
intros u ev rec Site Call _ Me Live Al Buf Fr Gap.
unfold w2w in*;rewrite Byte in*.
destruct(YgBi input ctxt s0 k rev D M _ u ev rec Site Fetch Me Fr Gap Al Buf Arena x Meter eq_refl Call)as(B&_&Pay).
split;[exact B|split;[exact Pay|]].
intros z rv Body;right.
refine(YjUA _ z _ _ _ rv(output_nullary rev)(output_code rev)_ Me Body).
destruct rev;[exact(proj1(proj2 halting_bodies))|exact(proj1 halting_bodies)].
Qed.
Theorem Ykfc input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->dispatch_ready 255 Yva start lower ->YkfW start lower(Yv5 255).
Proof.
intros D start U P Ready head x y At Past On Run Next Time Bank Arena Meter credit Pot j W(NC&pc&b&Byte&Pc&Fetch&NE&NS).
pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Loop.
refine(YkfY input ctxt s0 k b x y credit j pc D Pc Fetch Bank Arena Meter Loop On Run Pot W NC _).
intros u ev rec Site Call Tu Me Live Al Buf Fr Gap.
pose proof(YUm input ctxt s0 k lower 255 Yva D ltac:(unfold YfP;cbn[List.In];tauto)Ready head x y j pc b At Past On Run Next ltac:(lia)Bank W NC Byte Pc Fetch NE NS ev rec Live Fr Gap)as Fields.
set(en:=Ybg(YaX(dec_clock x))pc)in*.
unfold w2w in*;rewrite Byte in*.
destruct(Yicf input ctxt s0 k en u ev rec lower D U P Site Fetch Call ltac:(lia)Fields Buf)as((_&_&Pay) &_&_).
split;[exact(proj1(Yi2w input ctxt s0 k en u ev rec lower D U P Site Fetch Call ltac:(lia)Fields Buf))|split;[exact Pay|]].
intros z rv Body;right.
refine(YjUA en z(n2w 255)(strlit "op_selfdestruct")(Yh guestFn_op_selfdestruct)rv _ _(proj2(proj2 halting_bodies))Me Body);vm_compute;[eexists|];reflexivity.
Qed.
Theorem Ykfd input ctxt s0 k(b:word 8)(x y:S)credit j pc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgBh start(w2n b) ->YjUo start(w2n b) ->w2n b<>253 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybg(YaX(dec_clock x))pc)Yar=Some(ValWord(w2w b)) ->YbX start x ->Y7 x ->Yli x ->reached QG.entry_call start Yb7 x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->YeY x credit ->source_work YF YR(dec_clock x)=Some j ->~YbE(dec_clock x)y j ->forall e,YsQ(dec_clock x)y e ->YQt e ->YQH e=false ->YQl e=false ->YkfV(dec_clock x)y.
Proof.
intros D start Stay Strict NR Pc Fetch Bank Arena Meter Loop On Run Pot W NC.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
set(en:=Ybg(YaX(dec_clock x))pc)in*.
assert(Al:forall ev rec,YaB x ev rec ->Yh4 en ev rec).
{ intros ev rec Live;refine(Ysb x en ev rec eq_refl(conj Live _)).
destruct Live as((Ev&_) &_);destruct Meter as(base&c& (_&a&r&A&_&L&_) &_).
unfold YE in Ev,A;rewrite Ev in A;injection A as<-;exact L. }
assert(Buf:forall ev rec,YaB x ev rec ->Yad en ev).
{ intros ev rec((Ev&_) &_);refine(Yed x en ev eq_refl _).
destruct Bank as(a&r&tl&root&st&Lv&_&_&_&_&B&_).
pose proof(proj1(proj1 Lv))as E;unfold YE in*;rewrite E in Ev;injection Ev as<-;exact B. }
refine(YkfX input ctxt s0 k b x y credit j pc D NR Pc Fetch Bank Arena Loop On Run Pot W NC _ _).
- intros u ev rec Site Call Tu Live Fr Gap.
exact(proj1(Stay en u ev rec Site Fetch(path_mapped _ _ _ _ M Site)Fr Gap(Al ev rec Live)(Buf ev rec Live)Arena x Meter eq_refl Call)).
- intros u z rv ev rec Site Call Tu Live Fr Gap Body.
exact(Strict en u ev rec Site Fetch(path_mapped _ _ _ _ M Site)Fr Gap(Al ev rec Live)(Buf ev rec Live)Arena x Meter eq_refl Call z rv Body).
Qed.
Theorem Ykfe input ctxt s0 k(b:word 8)(x y:S)credit j pc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in List.In(w2n b)YjUu ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybg(YaX(dec_clock x))pc)Yar=Some(ValWord(w2w b)) ->YbX start x ->Y7 x ->Yli x ->reached QG.entry_call start Yb7 x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->YeY x credit ->source_work YF YR(dec_clock x)=Some j ->~YbE(dec_clock x)y j ->forall e,YsQ(dec_clock x)y e ->YQt e ->YQH e=false ->YQl e=false ->YkfV(dec_clock x)y.
Proof.
intros D start In.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
apply(Ykfd input ctxt s0 k b x y credit j pc D);cbn[YjUu List.In]in In.
- destruct In as[E|[E|[E|[E|[E|[]]]]]];rewrite<-E.
+exact(YgBs input ctxt s0 k D M).
+exact(YgC7 input ctxt s0 k true D M).
+exact(YgC7 input ctxt s0 k false D M).
+exact(YgBy input ctxt s0 k D M).
+exact(YgC0 input ctxt s0 k D M).
- destruct In as[E|[E|[E|[E|[E|[]]]]]];rewrite<-E.
+exact(YjUs input ctxt s0 k D M).
+exact(YjUt start true M).
+exact(YjUt start false M).
+exact(YjUq start M).
+exact(YjUr start M).
- lia.
Qed.
Theorem Ykff input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(forall byte,List.In byte YnS ->dispatch_ready byte YiBS start lower) ->forall byte,List.In byte YnS ->YkfW start lower(Yv5 byte).
Proof.
intros D start Logs byte In.
assert(Range:160<=byte<=164)by(unfold YnS in In;cbn[List.In]in In;lia).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(W:List.In byte YfP)by(unfold YnS in In;unfold YfP;cbn[List.In]in*;tauto).
intros head x y At Past On Run Next Time Bank Arena Meter credit Pot j Wk(NC&pc&b&Byte&Pc&Fetch&NE&NS).
pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Loop.
set(en:=Ybg(YaX(dec_clock x))pc)in*.
assert(Facts:forall u ev rec,reached QG.entry_call start Yz en ->evaluate(Yz,en)=(None,u) ->clock y<=clock u ->YaB x ev rec ->YH ev ->w2n rec+104<=w2n ev ->YdL en u ev rec/\ forall z rv,evaluate(dispatcher,YaY en(w2w b))=(Some(panSem.Return rv),z) ->spendable z ev<spendable en ev).
{ intros u ev rec Site Call Tu Live Fr Gap.
assert(Buf:Yad x ev).
{ pose proof Live as((Ev&_) &_);destruct Bank as(a&r&tl&root&st&Lv&_&_&_&_&B&_).
pose proof(proj1(proj1 Lv))as E;unfold YE in*;rewrite E in Ev;injection Ev as<-;exact B. }
pose proof(proj1(Yry x en Meter eq_refl))as Copy.
pose proof(YUm input ctxt s0 k lower byte YiBS D W(Logs byte In)head x y j pc b At Past On Run Next ltac:(lia)Bank Wk NC Byte Pc Fetch NE NS ev rec Live Fr Gap)as Fields.
destruct(Fields Copy)as(l&W0);change(YNS en ev rec l)in W0.
assert(ArenaE:Y7 en)by exact Arena.
pose proof(path_mapped _ _ _ _ M Site)as Men.
pose proof(Yey x en ev rec eq_refl Live)as Se.
pose proof(Yed x en ev eq_refl Buf)as Be.
unfold w2w in*;rewrite Byte in*.
split.
- exact(proj1(Yj05 start en u ev rec l byte M Site Range Fetch Men Fr Gap Se W0 Be ArenaE Copy Call)).
- exact(YjV5 start en u ev rec l byte M Site Range Fetch Men Fr Gap Se W0 Be ArenaE Copy Call). }
refine(YkfX input ctxt s0 k b x y credit j pc D _ Pc Fetch Bank Arena Loop On Run Pot Wk NC _ _).
- rewrite Byte;lia.
- intros u ev rec Site Call Tu Live Fr Gap;exact(proj1(Facts u ev rec Site Call Tu Live Fr Gap)).
- intros u z rv ev rec Site Call Tu Live Fr Gap Body;exact(proj2(Facts u ev rec Site Call Tu Live Fr Gap)z rv Body).
Qed.
Theorem Ykfg input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ym4 start lower ->YTQ[60;59]start lower ->YkfW start lower(Yv5 49) /\YkfW start lower(Yv5 63) /\YkfW start lower(Yv5 59).
Proof.
intros D start U P Warm Core.
assert(Go:forall op,(op=ReadBalance \/op=ReadHash) ->forall byte,(byte=49 \/byte=63) ->List.In byte YfP ->n2w byte=YTp op ->YkfW start lower(Yv5 byte)).
{ intros op Which byte Acc In Code.
refine(YkfZ input ctxt s0 k lower byte YTo D In ltac:(lia) (YiB1 _ _ _ Warm(YiB2 _ _ _ Core)Acc)_).
intros a en u b ev rec Frame Site Byte Fetch Run Low Sa Se Pa Pe Fr Gap Head Al _.
unfold w2w in*;rewrite Byte,Code in*.
pose proof(Yj03 a en ev rec Frame Sa Pa Fr Gap Head)as He.
split.
- exact(proj1(Yidy op input ctxt s0 k lower en u ev rec D U P Site Which Fetch Run Low Se Pe Fr Gap He Al)).
- intros z rv Disp;exact(YjV8 op input ctxt s0 k lower en u ev rec z rv D U P Site Which Fetch Run Low Se Pe Fr Gap He Al Disp). }
split;[apply(Go ReadBalance);first[reflexivity|now left|now right|cbn;tauto]|split;[apply(Go ReadHash);first[reflexivity|now left|now right|cbn;tauto]|]].
refine(YkfZ input ctxt s0 k lower 59 YTo D _ ltac:(lia) (YiB3[60;59]_ _ 59 Warm Core(or_intror(or_introl eq_refl)))_);[unfold YfP;cbn[List.In];tauto|].
intros a en u b ev rec Frame Site Byte Fetch Run Low Sa Se Pa Pe Fr Gap Head Al _.
unfold w2w in*;rewrite Byte in*.
pose proof(Yj03 a en ev rec Frame Sa Pa Fr Gap Head)as He.
split.
- exact(proj1(Yj0D input ctxt s0 k lower en u ev rec D U P Site Fetch Run Low Se Pe Fr Gap He Al)).
- intros z rv Disp;exact(YjV9 input ctxt s0 k lower en u ev rec z rv D U P Site Fetch Run Low Se Pe Fr Gap He Al Disp).
Qed.
Theorem Ykfh input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ym4 start lower ->YTQ[60;59]start lower ->YkfW start lower(Yv5 60).
Proof.
intros D start U P Warm Core.
refine(YkfZ input ctxt s0 k lower 60 YTo D _ _(YiB3[60;59]_ _ 60 Warm Core(or_introl eq_refl))_);[unfold YfP;cbn[List.In];tauto|lia|].
intros a en u b ev rec Frame Site Byte Fetch Run Low Sa Se Pa Pe Fr Gap Head Al Ready.
unfold w2w in*;rewrite Byte in*.
split.
- exact(proj1(Yj0O input ctxt s0 k lower en u ev rec D U P Site Fetch Run Low Se Pe Fr Gap Ready(Yj03 a en ev rec Frame Sa Pa Fr Gap Head)Al)).
- exact(YjUx input ctxt s0 k lower en u ev rec D U P Site Fetch Run Low Se Pe Fr Gap Ready(Yj03 a en ev rec Frame Sa Pa Fr Gap Head)Al).
Qed.
Theorem Ykfi input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->dispatch_ready 71 YiAg start lower ->YkfW start lower(Yv5 71).
Proof.
intros D start U P Ready.
refine(YkfZ input ctxt s0 k lower 71 YiAg D _ _ Ready _);[unfold YfP;cbn[List.In];tauto|lia|].
intros a en u b ev rec Frame Site Byte Fetch Run Low Sa Se Pa Pe Fr Gap Head Al _.
unfold w2w in*;rewrite Byte in*.
destruct Head as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&T).
split.
- exact(proj1(Yj0C input ctxt s0 k lower en u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Fetch Run Low Se Pe Fr Gap(YfE a en _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix) (YfD bs tx msg fence first a en ev Frame T)Al)).
- exact(YjVC input ctxt s0 k lower en u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Fetch Run Low Se Pe Fr Gap(YfE a en _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix) (YfD bs tx msg fence first a en ev Frame T)Al).
Qed.
Theorem Ykfj input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in dispatch_ready 93 Yi1t start lower ->YkfW start lower(Yv5 93).
Proof.
intros D start Ready.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
refine(YkfZ input ctxt s0 k lower 93 Yi1t D _ ltac:(lia)Ready _);[unfold YfP;cbn[List.In];tauto|].
intros a en u b ev rec Frame Site Byte Fetch Run Low Sa Se Pa Pe Fr Gap Fields Al _.
assert(Tab:Yi1t en ev rec).
{ destruct Fields as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&R&J).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;split.
- exact(YS9 a en _ _ _ _ _ _ _ _ _ _ _ _ R(f_equal(@Yx _)Frame)(f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame)).
- rewrite(f_equal(@globals 64 _)Frame:globals en=globals a);exact J. }
destruct(Yi1u input ctxt s0 k en ev rec D Site Tab)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&R&Before&After&J&Cap).
pose proof R as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yim input ctxt s0 k en D Site)as(block&kb&Lo&Kal&B&Key&Space).
rewrite Bs in B;injection B as<-.
destruct(YkZ input ctxt s0 k en _ _ D Site(reached_root _ _))as(b' &B&Sk).
rewrite Bs in B;injection B as<-.
pose proof(YfN input ctxt s0 k en bs tx D Site Bs Ts Fit ltac:(lia))as Order.
unfold w2w in*;rewrite Byte in*.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
split.
- exact(proj1(YgEA en u ev rec bs pl rows n bo arr tx log builder msg fence first kb(path_mapped _ _ _ _ M Site)Fr Gap(conj Se Al)R Key ltac:(lazymatch type of Lo with(?b<= ?c)%N=>change(2701131776<=c)in Lo end;lia)Space Before After J Cap Sk Order Fetch Run)).
- intros z rv Disp.
assert(Fn:FLOOKUP Yi(strlit "op_tstore")=Some([],(Yh guestFn_op_tstore,One)))by(vm_compute;reflexivity).
refine(YjTt en z _ _ _ rv ev tstore_route Fn Ms _ Disp);intros v y Body.
set(h:=set_locals FEMPTY(dec_clock(YaY en(n2w 93))))in*.
pose proof(Yhd en h _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as Rh.
assert(Lo8:88<=w2n kb)by(lazymatch type of Lo with(?b<= ?c)%N=>change(2701131776<=c)in Lo end;lia).
pose proof(YRw h bs pl rows n bo arr tx log builder msg fence first kb Lo8 Space)as Apart.
pose proof(YRy h bs pl rows n bo arr tx log builder msg fence first ev kb(YRx h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Good.
change(w2n Yy)with scratchStart in Lim.
exact(tstore_body_drop h y bs pl rows n bo arr tx log builder msg fence first ev rec kb v Ms Good(proj1(proj1 Se))Fr Gap Key ltac:(lazymatch goal with|- (?a<= ?b)%N=>change(a<=2952790016)end;lia)Before After J Cap Sk Order(conj Se Al)Body).
Qed.
Theorem Ykfk input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->dispatch_ready 84(Y3E start)start lower ->YkfW start lower(Yv5 84).
Proof.
intros D start U P Ready.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
refine(YkfZ input ctxt s0 k lower 84(Y3E start)D _ ltac:(lia)Ready _);[unfold YfP;cbn[List.In];tauto|].
intros a en u b ev rec Frame Site Byte Fetch Run Low Sa Se Pa Pe Fr Gap Fields Al _.
assert(Head:Y3E start en ev rec).
{ destruct Fields as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&aa&ak&L&H).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,aa,ak;split;[|rewrite Frame;exact H].
exact(YnF a en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Frame)(f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame)L). }
pose proof(Yhyg input ctxt s0 k en u ev rec lower D U P Site Run Low Se Fr Head)as Cache.
pose proof(Yhyf input ctxt s0 k en u ev rec lower D U P Site Run Low Se Cache)as Frames.
destruct Head as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&aa&ak&L&_).
pose proof(proj1 L)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yim input ctxt s0 k en D Site)as(block&kb&Lo&Kal&B&Key&Space).
rewrite Bs in B;injection B as<-.
pose proof(YfN input ctxt s0 k en bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
unfold w2w in*;rewrite Byte in*.
assert(Fn:FLOOKUP Yi(strlit "op_sload")=Some([],(Yh guestFn_op_sload,One)))by(vm_compute;reflexivity).
pose proof(YPt _ _ en u _ _ _ sload_route Fn(reached_root _ _)Fetch Ms Run)as Body.
set(h:=set_locals FEMPTY(dec_clock(YaY en(n2w 84))))in*.
assert(All:forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros p v At;pose proof(reached_trans _ _ _ _ _ _ Body At)as R.
destruct(YkZ input ctxt s0 k en p v D Site R)as(block&B&K).
rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)ProofBatch0145.QH6.load_keeps_bs R))in B.
rewrite Bs in B;injection B as<-;exact K. }
assert(Sites:YQJ h rec bs pl rows n bo arr tx log builder msg fence first ev).
{ refine(Frames h Body eq_refl _ _ _ _ _ _ _ _ _ _ _ _ aa ak _).
exact(YnF en h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl L). }
split.
- exact(proj1(YgDh en u ev rec bs pl rows n bo arr tx log builder msg fence first kb aa ak Ms Fr Gap(conj Se Al)L Key ltac:(lazymatch type of Lo with(?b<= ?c)%N=>change(2701131776<=c)in Lo end;lia)Space Order All Sites Fetch Run)).
- intros z rv Disp;refine(YjTt en z _ _ _ rv ev sload_route Fn Ms _ Disp);intros v y Handler.
exact(YjVD h y bs pl rows n bo arr tx log builder msg fence first ev rec kb aa ak v Ms(YnF en h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl L) (proj1(proj1 Se))Fr Gap Key ltac:(lazymatch type of Lo with(?b<= ?c)%N=>change(2701131776<=c)in Lo end;lia)Space All Order Sites(conj Se Al)Handler).
Qed.
Theorem Ykfl input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Ym4 start lower ->dispatch_ready 85(YxL lower)start lower ->YkfW start lower(Yv5 85).
Proof.
intros D start Warm Ready head x y At Past On Run Next Time Bank Arena Meter credit Pot j W(NC&pc&b&Byte&Pc&Fetch&NE&NS).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Loop.
set(a:=Ybg(YaX(dec_clock x))pc)in*.
assert(Facts:forall u ev rec,reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->clock y<=clock u ->YaB x ev rec ->YH ev ->w2n rec+104<=w2n ev ->YdL a u ev rec/\ forall z rv,evaluate(dispatcher,YaY a(w2w b))=(Some(panSem.Return rv),z) ->spendable z ev<spendable a ev).
{ intros u ev rec Site Call TimeU Live Fr Gap.
assert(Buf:Yad x ev).
{ destruct Bank as(e&r&tl&root&st&Lv&_&_&_&_&B&_).
pose proof(proj1(proj1 Lv))as E;pose proof(proj1(proj1 Live))as Ev;unfold YE in*;rewrite E in Ev;injection Ev as<-;exact B. }
pose proof(YUm input ctxt s0 k lower 85(YxL lower)D ltac:(unfold YfP;cbn[List.In];tauto)Ready head x y j pc b At Past On Run Next ltac:(lia)Bank W NC Byte Pc Fetch NE NS ev rec Live Fr Gap)as Memory.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yay _ _ _ _(Yck head x Past))as Ck;lia).
destruct(Warm head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YIQ bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
destruct(Yo5 bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)as(e&r&aa&ak&_&_&_& (Act&_) &L).
pose proof(Yey x a ev rec eq_refl Live)as Sa.
pose proof Sa as((Act2&_) &_).
unfold YE in Act,Act2;rewrite Act2 in Act;injection Act as<-.
unfold w2w in*;rewrite Byte in*.
exact(YjVH input ctxt s0 k a u ev rec lower D Site Fetch Call ltac:(lia)Sa(Yed x a ev eq_refl Buf)Fr Gap(Yhze input ctxt s0 k a ev rec lower bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 aa ak D Site Sa Fr L Memory)). }
refine(YkfX input ctxt s0 k b x y credit j pc D _ Pc Fetch Bank Arena Loop On Run Pot W NC _ _).
- rewrite Byte;lia.
- intros u ev rec Site Call Tu Live Fr Gap;exact(proj1(Facts u ev rec Site Call Tu Live Fr Gap)).
- intros u z rv ev rec Site Call Tu Live Fr Gap Body;exact(proj2(Facts u ev rec Site Call Tu Live Fr Gap)z rv Body).
Qed.
End QG8.
Module QIE.
Import QQ7 QbtA QbtE QcYo QcYq QKq Qbrp Qn2 Qj1 QcYp QcYr QsC QtF Qbfy Qku QSl QVb QZm Qt9 QcYz QcZ0 Qht QlX Qq3 QbtO Qbth Qbtc Qbg6 QbtN QcO5 Qgq QcYy Qwd Q5O Qbsr Qbu9 Qzr QjN QGP QDV QSL QcYs QcYt QcYx Qld QoM QiH QcU QbSE QiK QcOk Qri QcN2 Qsd QjP QCO QoW QhE.
Import HostMemory.
Import extra.
Import option.
Import alist.
Import SourceAllocation Challenge NatE Observations SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import QgS.
Import lemmas.
Import asm.
Import alignment.
Import Qji.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qjv QnS Qhr QmF QgG QpW Qkn.
Import BBCopy.
Import SourceSemantics.
Import BBPc QrF QnO QfO Qd7.
Import Qg8 QT1 QW0 Qco3 QsR Qbsy QBJ QZZ QbuN Qbuk Qbuq QRU QbFC QcLz QcM8 QbEz Qcm Q4F QcZ4 QcZ6 QcVi Qbc7 QbcA Qbc6 Qbug QbgH Qbu5 Q4Z QcZ9 Qbuf QbcB QcNF QcLl Q74 QcNC QbcE QbuQ QHE Qqf QVL QJb QcLi QcNB QcNK Qtj QcZF QbfA QbuT QbuW QbuU QLI QFk QE8 QLA QbO QbfR QbuY QcZ2 QY8 Qbub QJO QzQ QbuV Qbuc QJP QA3 Qbud QbgR Qbg8 Qat QgW QAB QcZA QcZC QcZD QcZE QcZG QcZH QcZI QcZ3 QcZJ QcZ8 Qc1 QbR Qot Qjb QiA QfE Qk8 QuZ Qg3 QF7 Qe5 QbSZ Qmj Qh0 QeD Qy7 QcM Qet Qlk QVO QaP Qbs Qcn QDw Qj5 QPa Qkh Qcs QRx QvN Qdu QkI QfJ Qwf Qqu Qa6 Qhv QtQ QbZ Qea Qa3 Qarf Qg1 Qmo Qpc Qfx QaI Qa5 Qb8 Qap QaA QaR Qao.
Import FrameIterationWork QjO Qbd.
Import Qbr Qcw QbU Qeg QZ6 QbCW QbCa QbCZ Q8R QbCR QdY QbCg Qom QAk Qc4 QaS.
Import ProtectedGlobal.
Import Qgj QgK QaX QaT Qaw QU Qam Qaj QgU QaJ Qcz Qas QbX Qau Qfq Qa7 Qbb Qgi QfS QbZ4 QbsG Qbvf Qbvd QbZ3 Qbl7 QbYL QbiB QbiD QdU QZ QT Qan QaF QaG QbI QaN QQ QbF Qac Qai Qaq QJ.
Import Qab QY QN SiteTracker QcLA QyX QbF0.
Import Qah QG Qaa QzG Q5r QxS QxY QxG Qh3 Qer QbTC QgA Q50 Qbrt Qbru Qco4 QcZ7 QFG QD7 QG0 QG6 QG7 QHb QG5 QG8.
Import QFG QD7 QG0 QG6 QG7 QHb QG5 QG8.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition frames {F}(s:state 64 F)(l:nat):=exists ev rec chain,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\spill_chain s ev rec chain/\l=List.length chain.
Definition Ykfm {F}(s y:state 64 F):=forall ev rec,YaB s ev rec ->YH ev ->w2n rec+104<=w2n ev ->YE y ev/\FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\Yd9 s y ev rec.
Lemma Ykfn {F}(s y:state 64 F):YkfV s y ->Ykfm s y.
Proof. intros K ev rec L Fr Gap;destruct(K ev rec L Fr Gap)as(((E&R&_) &_) &O);exact(conj E(conj R O)). Qed.
Definition Ykfo {F}(x y:state 64 F)n:=Ykfm(dec_clock x)y \/exists m l,frames x l/\frames y(Datatypes.S l) /\YeY y m/\m+98<=n.
Definition Ykfp {F}(s:state 64 F)ev:=N.min 98(Ybk s ev 64).
Definition less98 {F}(s:state 64 F)ev:=set_memory(fun a=>if w2n a=?w2n(ev+n2w 64)%w then panSem.Word(n2w(Ybk s ev 64-Ykfp s ev))else if w2n a=?w2n(ev+n2w 192)%w then panSem.Word(n2w(Ybk s ev 192-(98-Ykfp s ev)))else memory s a)s.
Lemma Ykfq {F}(s:state 64 F)ev i:Ybk s ev i<dimword 64.
Proof. unfold Ybk;destruct(Yj s ev _);apply w2n_lt. Qed.
Lemma Ykfr {F}(s:state 64 F)ev:YH ev ->98<=spendable s ev ->spendable(less98 s ev)ev+98=spendable s ev.
Proof.
intros Fr Pos.
pose proof(Ykfq s ev 64)as B1;pose proof(Ykfq s ev 192)as B2.
assert(A:Ybk(less98 s ev)ev 64=Ybk s ev 64-Ykfp s ev).
{ unfold Ybk at 1,Yj,less98;cbn[memory set_memory];rewrite N.eqb_refl,w2n_n2w;apply N.mod_small;lia. }
assert(B:Ybk(less98 s ev)ev 192=Ybk s ev 192-(98-Ykfp s ev)).
{ unfold Ybk at 1,Yj,less98;cbn[memory set_memory].
rewrite(proj2(N.eqb_neq _ _)(slot_apart ev 192 64 Fr ltac:(lia)ltac:(lia)ltac:(lia))),N.eqb_refl,w2n_n2w;apply N.mod_small;lia. }
unfold spendable in*;rewrite A,B;unfold Ykfp in*;lia.
Qed.
Lemma Ykfs {F}(s x:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev -> (Yd9(less98 s ev)x ev rec<->Yd9 s x ev rec).
Proof.
intros Fr Gap.
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_&Top&_);change(w2n ev+280<=2965299200)in Top;change(dimword 64)with 18446744073709551616;lia).
assert(Same:forall a,YOo ev rec a ->memory(less98 s ev)a=memory s a).
{ intros a(Hit&_);unfold less98;cbn[memory set_memory].
assert(Ne:forall i,i=64 \/i=192 ->a<>(ev+n2w i)%w)by(intros i I;apply YUD;[exact(Ydyg ev rec a Gap Hit)|exact Top|destruct I as[->| ->];lia]).
destruct(w2n a=?w2n(ev+n2w 64)%w)eqn:Q;[apply N.eqb_eq in Q;exfalso;apply(Ne 64(or_introl eq_refl));apply(proj1(w2n_11 _ _));exact Q|].
destruct(w2n a=?w2n(ev+n2w 192)%w)eqn:R;[apply N.eqb_eq in R;exfalso;apply(Ne 192(or_intror eq_refl));apply(proj1(w2n_11 _ _));exact R|reflexivity]. }
split;intros H a Hit;[rewrite<-(Same a Hit)|rewrite(Same a Hit)];exact(H a Hit).
Qed.
Definition Ykft {F}(a:state 64 F)ev rec z:=98<=spendable a ev/\Yml(less98 a ev)z ev rec.
Definition Ykfu {F}(s t:state 64 F)ev rec:Prop:=Yd9 s t ev rec/\YdH t ev/\ ((YE t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\spendable t ev<spendable s ev) \/exists child fresh kind msg,YE t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord fresh) /\ YH child/\w2n fresh+104<=w2n child/\w2n child+280<=w2n rec/\ kind<>n2w 0/\Yjd t fresh ev rec kind msg/\YdH t child/\ spendable t ev+spendable t child+100<=spendable s ev).
Theorem Ykfv {F}(s t:state 64 F)ev rec tail origin stack base n child fresh kind msg:nested_frames origin stack((ev,rec)::tail) ->YaI s ev rec tail ->YE t child ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord fresh) ->YH child ->w2n fresh+104<=w2n child ->w2n child+280<=w2n rec ->kind<>n2w 0 ->Yjd t fresh ev rec kind msg ->YdH t ev ->YdH t child ->Yd9 s t ev rec ->Ygn s ev rec=1 ->spendable t ev+spendable t child+100<=spendable s ev ->YDr s base n ->YCa t base/\(exists next,YeY t next/\next+98<=n) /\exists l,frames s l/\frames t(Datatypes.S l).
Proof.
intros Nest(Es&Rs&Spill)Et Rt Frame Room Below NZ Link Parent Child Obs On Drop(Input&e&r&A&C&Al&Ch&Kind).
unfold YE in A;change(FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))in Es.
rewrite Es in A;injection A as<-;rewrite Rs in C;injection C as<-.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
split.
- destruct(YgB4 s t base ev rec Gap Ch Kind Obs)as(Old&Root).
exists child,fresh;refine(conj Et(conj Rt(conj Child(conj _ Root)))).
refine(al_link t base fresh child ev rec Room Frame Below Gap Fr _(proj1(proj2 Link))Parent Old).
unfold Yj;rewrite(proj1 WORD_ADD_0);exact(proj1 Link).
- assert(High:YWv tail(fun a=>w2n ev+280<=w2n a)).
{ inversion Nest;subst;[intros f I;contradiction|].
match goal with Old:nested_frames _ _((?parent,?prev)::?older) |- _=>destruct(YaM _ _ _ Old)as(G&_);exact(YbTz parent prev older(w2n ev+280)G ltac:(lia))end. }
assert(Same:YgY t tail=YgY s tail).
{ apply(Y6z s t tail _ High);intros a H;apply Obs;split;[now right|].
intro Eq;rewrite Eq,Yo in H by(pose proof(w2n_lt ev);lia);lia. }
pose proof(Yqp s t ev rec _ _ Spill(proj1(YqF _ _ _ _ _ Nest))Obs)as End.
assert(N:n=YgY s((ev,rec)::tail)).
{ apply(YEp s);[exact Input|exists ev,rec,((ev,rec)::tail);auto 8]. }
assert(New:spill_chain t child fresh((child,fresh)::(ev,rec)::tail)).
{ exact(spill_child t child fresh ev rec kind msg _ NZ Link End). }
split.
+exists(YgY t((child,fresh)::(ev,rec)::tail));split;[exists child,fresh,((child,fresh)::(ev,rec)::tail);auto 8|].
rewrite N.
change(spendable t child+1+Ygn t child fresh+ (spendable t ev+1+Ygn t ev rec+YgY t tail)+98<=spendable s ev+1+Ygn s ev rec+YgY s tail).
assert(Bit:forall f q,Ygn t f q<=1)by(intros;unfold Ygn;destruct(_&&_)%bool;lia).
pose proof(Bit ev rec)as B;specialize(Bit child fresh);lia.
+exists(List.length((ev,rec)::tail));split.
*exists ev,rec,((ev,rec)::tail);auto 8.
*exists child,fresh,((child,fresh)::(ev,rec)::tail);auto 8.
Qed.
Lemma Ykfw {F}(s t:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->98<=spendable s ev ->Yml(less98 s ev)t ev rec ->Ykfu s t ev rec.
Proof.
intros Fr Gap Pos(Obs&Len&Cases);pose proof(Ykfr s ev Fr Pos)as Eq.
split;[exact(proj1(Ykfs s t ev rec Fr Gap)Obs)|split;[exact Len|]].
destruct Cases as[(A&B&C)|(child&fresh&kind&msg&A&B&C&D&E&G&H&I&J)].
- left;split;[exact A|split;[exact B|lia]].
- right;exists child,fresh,kind,msg.
refine(conj A(conj B(conj C(conj D(conj E(conj G(conj H(conj I _))))))));lia.
Qed.
Theorem Ykfx input ctxt s0 k(byte:word 8)(x y:S)credit j pc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->let en:=Ybg(YaX(dec_clock x))pc in eval en Yar=Some(ValWord(w2w byte)) ->YbX start x ->Y7 x ->Yli x ->reached QG.entry_call start Yb7 x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->YeY x credit ->source_work YF YR(dec_clock x)=Some j ->~YbE(dec_clock x)y j -> (forall u ev rec,reached QG.entry_call start Yz en ->evaluate(Yz,en)=(None,u) ->clock y<=clock u ->mapped en ->YaB x ev rec ->Yh4 en ev rec ->Yad en ev ->YH ev ->w2n rec+104<=w2n ev -> (forall z rv,evaluate(dispatcher,YaY en(w2w byte))=(Some(panSem.Return rv),z) ->Ykft en ev rec z) /\ (forall z exn,evaluate(dispatcher,YaY en(w2w byte))=(Some(Exception(strlit "EvmErr")exn),z) ->YjUJ en u ev rec)) ->forall e,YsQ(dec_clock x)y e ->YQt e ->YQH e=false ->YQl e=false ->Ykfo x y credit.
Proof.
intros D start Pc en Fetch Bank Arena Meter Loop On Run Pot W NC Rule e Event _ _ _.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Loop)as Mx.
destruct(proj1(YZ9 _ _)Pot)as(d&Input).
pose proof Bank as(ev&rec&tail&origin&stack&Live&Nest&Spill&_&_&Buf&_).
destruct(Ye8 x On)as(w&G&Pos&Tick).
assert(Iter:reached QG.entry_call start YR(dec_clock x))by(eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]).
pose proof(Yka _ start(dec_clock x)y j pc(proj1 Mx)Iter Run W NC Pc)as Site.
destruct(YlL(dec_clock x)y j(proj1 Mx)Run W)as[Clean|(p&u&b&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
pose proof(Yka _ _(dec_clock x)y j pc(proj1 Mx)(reached_root _ _)Run W NC Pc)as Local0.
pose proof(Ya7 _ _ _ _ _ _ _ _ Local0 Run Call)as Time.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 Live)as(E&R&_).
assert(Aligned:Yh4 en ev rec).
{ refine(Ysb x en ev rec eq_refl(conj Live _)).
destruct Meter as(base&c& (_&a&r&A&_&L&_) &_);unfold YE in E,A;rewrite E in A;injection A as<-;exact L. }
destruct(Rule u ev rec Site Call Time(path_mapped _ _ _ _ M Site)Live Aligned(Yed x en ev eq_refl Buf)Fr Gap)as(Success&Failure).
destruct(YC6(dec_clock x)y j Run W)as[Finish|Ready];[contradiction|].
assert(Chain:YaI(dec_clock x)ev rec tail)by exact(conj E(conj R(Qh3.YhJ x(dec_clock x)ev rec _ eq_refl Spill))).
assert(Stay:YjUJ en(Yl y)ev rec ->Ykfo x y credit).
{ intros(Obs&_&Et&Rt&_);left;intros e2 r2 Live2 _ _.
pose proof(proj1(proj1 Live2))as E2;pose proof(proj1(proj2(proj1 Live2)))as R2.
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord e2))in E2;change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord r2))in R2.
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev))in E;rewrite E in E2;injection E2 as<-;rewrite R in R2;injection R2 as<-.
exact(conj Et(conj Rt Obs)). }
destruct e as[q|b0 q|b0 q h].
- exfalso;apply NC;exact(YCe(dec_clock x)y j q(proj1 Mx)Run W Event).
- pose proof Event as(p1&z&rv&P1&F1&_&Body&Ez).
pose proof(YgI(dec_clock x)p1 pc b0 byte P1 Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b0.
rewrite Pc in P1;injection P1 as<-.
destruct(Success z rv Body)as(Rich&Res);change(Yml(less98 en ev)(Yl z)ev rec)in Res;rewrite<-Ez in Res.
destruct(Ykfw en(Yl y)ev rec Fr Gap Rich Res)as(Obs&Len& [(Et&Rt&Pay)|(child&fresh&kind&msg&Et&Rt&FrC&Room&Below&NZ&Link&LenC&Pay)]).
+apply Stay;exact(conj Obs(conj Len(conj Et(conj Rt(N.lt_le_incl _ _ Pay))))).
+right;destruct Meter as(base&c&Mt&_).
assert(c=credit)as ->by(exact(YEp x c credit(proj1 Mt)Pot)).
destruct(proj2(Ykfv x y ev rec tail origin stack base credit child fresh kind msg Nest(conj E(conj R Spill))Et Rt FrC Room Below NZ Link Len LenC Obs(Ready ev rec E R)Pay Mt))as((m&Pm&Le) &n0&Fx&Fy).
exists m,n0;exact(conj Fx(conj Fy(conj Pm Le))).
- pose proof Event as(p1&z&exn&P1&F1&_&Body&_).
pose proof(YgI(dec_clock x)p1 pc b0 byte P1 Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b0.
rewrite Pc in P1;injection P1 as<-.
pose proof(Failure z exn Body)as Put;change(YjUJ en(Yl u)ev rec)in Put.
assert(End':Yl u=Yl y)by(rewrite End;reflexivity);rewrite End' in Put.
exact(Stay Put).
Qed.
Definition Ykfy(start:S)lower(Kind:S->S->N->Prop):=forall head x y,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<clock y ->YbX start x ->Y7 x ->Yli x ->forall credit,YeY x credit ->forall j,source_work YF YR(dec_clock x)=Some j ->Kind(dec_clock x)y j ->forall e,YsQ(dec_clock x)y e ->YQt e ->YQH e=false ->YQl e=false ->Ykfo x y credit.
Lemma Ykfz(s x:S)ev rec:YH ev ->w2n rec+104<=w2n ev ->YmI s ev rec x ->YmI(less98 s ev)ev rec x.
Proof.
intros Fr Gap(((Ex&Obs) &Rest) &Len);exact(conj(conj(conj Ex(proj2(Ykfs s x ev rec Fr Gap)Obs))Rest)Len).
Qed.
Theorem Ykg0 input ctxt s0 k sys lower(s h:S)op t ret ev rec:let f0:=Yax op in let body:=Yh f0 in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in reached QG.entry_call start main sys ->reached main sys body h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->(op=244 \/op=250) ->Yl h=Yl s ->evaluate(body,h)=(ret,t) ->Yad s ev ->Y7 s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yicj h f0 ev rec ->YdH s ev ->forall value,ret=Some(panSem.Return value) ->Ykft s ev rec t.
Proof.
intros f0 body D start main Sys Hit U P Time Op H Run Buf Arena Mx Fr Gap St W Len value ->.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Fees:forall x,caller_path Yud(request_site(YPG body))x body h ->YmI s ev rec x/\spendable x ev+100<=spendable s ev)by(intros x Path;exact(Yicn s h op ev rec x Op H Buf Arena Mx Fr Gap St W Len Path)).
assert(Pos:98<=spendable s ev).
{ destruct(Yg9 _ _ _ _(YjUS op Op)_ _ _ _ _(reached_root _ h)Run)as(x&last&Path&_).
destruct(Fees x Path)as(_&Fee);lia. }
split;[exact Pos|].
pose proof(Ykfr s ev Fr Pos)as Less.
assert(Price:forall x,caller_path Yud(request_site(YPG body))x body h ->YmI(less98 s ev)ev rec x/\spendable x ev+2<=spendable(less98 s ev)ev).
{ intros x Path;destruct(Fees x Path)as(View&Fee);split;[exact(Ykfz s x ev rec Fr Gap View)|lia]. }
refine(Yh8D start(less98 s ev)h t op ev rec value Op M(reached_trans _ _ _ _ _ _ Sys Hit)Fr Gap Run Price _).
intros en mid gas Path Quiet Arg Stack Obs Align Credit Body.
pose proof(reached_trans _ _ _ _ _ _ Hit Path)as At.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Reach.
pose proof(Ywj input ctxt s0 k lower en D U P Reach(N.le_trans _ _ _ Time(Yw5 _ _ _ _ At)))as Ga.
destruct(Yh8a(less98 s ev)en mid ev rec gas(proj1(path_mapped _ _ _ _ M Reach))Fr Gap Ga Stack Obs Align Arg Credit Body)as(u&fin&rv&m&fp&bank&Site&Child&Same&Cm&Kind&Keys&Ev&Cur&Sp&Fp&Floor&Fits&Below&Gas&Bank&Transfer&_&_&_&Seen&Al&Paid).
change(Yml(less98 s ev)(Yl mid)ev rec);rewrite Same.
pose proof(reached_trans _ _ _ _ _ _ At Site)as R.
pose proof(reached_trans _ _ _ _ _ _ Sys R)as Ru.
pose proof(Yh8d input ctxt s0 k lower u D U P Ru(N.le_trans _ _ _ Time(Yw5 _ _ _ _ R)))as Gu.
exact(Yh9F input ctxt s0 k(less98 s ev)u fin rv ev rec m fp bank gas D M Fr Gap Gu Ru Child Cm Kind Keys Ev Cur Sp Fp Floor Fits Below Gas Bank(or_introl(Transfer Quiet))Seen Al Paid).
Qed.
Theorem Ykg1 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ym4 start lower ->YTQ[60;59]start lower ->forall byte,(byte=244 \/byte=250) ->Ykfy start lower(Yv5 byte).
Proof.
intros D start U P Warm Core byte Which head x y At Past On Run Next Time Bank Arena Meter credit Pot j W(NC&pc&b&Byte&Pc&Fetch&NE&NS).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Loop.
assert(Writer:List.In byte YfP)by(unfold YfP;destruct Which as[->| ->];cbn[List.In];auto 24).
assert(Kind:w2n b=244 \/w2n b=250)by(rewrite Byte;exact Which).
refine(Ykfx input ctxt s0 k b x y credit j pc D Pc Fetch Bank Arena Meter Loop On Run Pot W NC _).
set(en:=Ybg(YaX(dec_clock x))pc)in*.
assert(Frame:Yl en=Yl x)by reflexivity.
intros u ev rec Caller Call TimeU Men Live Al Buf Fr Gap.
pose proof(proj2 Al)as Aligned.
pose proof Fetch as Fe.
pose proof(YUm input ctxt s0 k lower byte _ D Writer(Yj0R start lower byte Core Which)head x y j pc b At Past On Run Next ltac:(lia)Bank W NC Byte Pc Fetch NE NS ev rec Live Fr Gap)as CoreA;cbv beta in CoreA.
assert(CoreE:Yme en).
{ exact(Yl1(Ybg(YaX(dec_clock x))pc)en Frame CoreA). }
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yay _ _ _ _(Yck head x Past))as Ck;lia).
destruct(Warm head At Th)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Mh&RootWarm&Fin&Oth&_).
pose proof(YIQ bs pl rows n bo arr tx log builder msg fence first head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
destruct(Yo5 bs pl rows n bo arr tx log builder msg fence first(dec_clock x)en Frame AW)as(child&cur&aa&ak&_&_&_&St&L).
pose proof(proj1 L)as T.
pose proof(Yhc _ _ _ _ _ _ _ _ _ _ _ _ _ T CoreE)as Ix.
assert(Ex:YaB en ev rec)by(change(YaB(Yl en)ev rec);now rewrite Frame).
pose proof(proj1 Ex)as(E&R&_).
pose proof St as(E' &R' &_).
unfold YE in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
destruct(proj2 L)as((fl&Rows) &Child).
destruct(Yy9 en fl ev aa ak msg Rows Child)as(W1&W2).
pose proof(YjQ input ctxt s0 k en bs pl rows n bo arr tx log builder msg fence first D Caller Ix)as Layout.
assert(Ga:Y7 en)by(change(Y7(Yl en));now rewrite Frame).
unfold w2w in Fe.
assert(Kinds:List.In(w2n b)[240;241;242;244;245;250])by(destruct Kind as[->| ->];cbn[List.In];auto 10).
assert(Writes:forall h,reached Yz en(Yh(Yax(w2n b)))h ->Yl h=Yl en ->Yicj h(Yax(w2n b))ev rec).
{ intros h Hit H;exact(Yicm input ctxt s0 k lower en u(w2n b)ev rec bs pl rows n bo arr tx log builder msg fence first D U P Caller Call ltac:(lia)Kind Fe Fr Gap Ex Buf Ga T Layout Child W1 W2 h Hit H). }
split.
- refine(YjUP(w2n b)en u _ Kinds Fe Men _ _ Call).
{ intros a z Same(Pos&Res);split;[exact Pos|change(Yml(less98 en ev)(Yl z)ev rec);rewrite Same;exact Res]. }
intros h z r Hit H Body.
exact(Ykg0 input ctxt s0 k en lower en h(w2n b)z _ ev rec D Caller Hit U P ltac:(rewrite Call;cbn[snd];lia)Kind H Body Buf Ga Men Fr Gap Ex(Writes h Hit H)Aligned r eq_refl).
- refine(YjUO(w2n b)en u ev rec Kinds Fe Men Fr Gap _ Call).
intros h z r Hit H Body.
exact(Yj0Q input ctxt s0 k en lower en h(w2n b)z _ ev rec D Caller Hit U P ltac:(rewrite Call;cbn[snd];lia)Kind H Body Buf Ga Men Fr Gap Ex(Writes h Hit H)Aligned eq_refl).
Qed.
Definition dispatch_low {F}(a u:state 64 F)op ev rec:Prop:= (forall z rv,evaluate(dispatcher,YaY a(n2w op))=(Some(panSem.Return rv),z) ->Ykft a ev rec z) /\ (forall z exn,evaluate(dispatcher,YaY a(n2w op))=(Some(Exception(strlit "EvmErr")exn),z) ->YjUJ a u ev rec).
Lemma Ykg2 {F}(a u:state 64 F)op ev rec:List.In op[240;241;242;244;245;250] ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev -> (forall h y r,reached Yz a(Yh(Yax op))h ->Yl h=Yl a ->evaluate(Yh(Yax op),h)=(Some(panSem.Return r),y) ->Ykft a ev rec y) -> (forall h y exn,reached Yz a(Yh(Yax op))h ->Yl h=Yl a ->evaluate(Yh(Yax op),h)=(Some(Exception(strlit "EvmErr")exn),y) ->YrT a y ev rec) ->evaluate(Yz,a)=(None,u) ->dispatch_low a u op ev rec.
Proof.
intros Kind Fe M Fr Gap Good Bad Call;split.
- refine(YjUP op a u _ Kind Fe M _ Good Call).
intros x z Same(Pos&Res);split;[exact Pos|change(Yml(less98 a ev)(Yl z)ev rec);rewrite Same;exact Res].
- exact(YjUO op a u ev rec Kind Fe M Fr Gap Bad Call).
Qed.
Definition Ykg3 lower byte(a:S)ev rec:=forall u,evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yad a ev ->Y7 a ->YdH a ev ->dispatch_low a u byte ev rec.
Theorem Ykg4 input ctxt s0 k lower byte:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in List.In byte YfP ->dispatch_ready byte(Ykg3 lower byte)start lower ->Ykfy start lower(Yv5 byte).
Proof.
intros D start Writer Ready head x y At Past On Run Next Time Bank Arena Meter credit Pot j W(NC&pc&b&Byte&Pc&Fetch&NE&NS).
pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Loop.
refine(Ykfx input ctxt s0 k b x y credit j pc D Pc Fetch Bank Arena Meter Loop On Run Pot W NC _).
intros u ev rec Caller Call TimeU Men Live Al Buf Fr Gap.
pose proof(YUm input ctxt s0 k lower byte _ D Writer Ready head x y j pc b At Past On Run Next ltac:(lia)Bank W NC Byte Pc Fetch NE NS ev rec Live Fr Gap)as Fields.
rewrite<-Byte in Fields.
exact(Fields u Call ltac:(lia)Buf Arena(proj2 Al)).
Qed.
Theorem Ykg5(s h start:S)op ev rec t r:let f0:=Yax op in let body:=Yh f0 in(op=241 \/op=242) ->Yl h=Yl s ->Yad s ev ->Y7 s ->mapped start ->reached QG.entry_call start body h ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yics h f0 ev rec -> (forall x node args,YN node(strlit "get_account")args ->Y82(YeD op)h x ev rec node(strlit "get_account")args) ->YdH s ev ->evaluate(body,h)=(r,t) ->forall ret,r=Some(panSem.Return ret) ->98<=spendable s ev/\(Yml(less98 s ev)t ev rec \/exists u target a b c d gas en mid,caller_path Yb4 target u body h/\ FLOOKUP(locals u)(strlit "value")=Some(Yjp a b c d) /\ eval u YIn=Some(ValWord gas) /\ reached body h Ybm en/\Yx en=Yx u/\ YFr u en/\Ya en(strlit "gas")gas/\YmI(less98 s ev)ev rec en/\ spendable en ev+w2n gas+2<=spendable(less98 s ev)ev/\ evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\ Yl t=Yl mid/\(exists v,r=Some(panSem.Return v))).
Proof.
intros f0 body Op H Buffer Arena M0 Hit Fr Gap Stack Writers Getter Len Run ret ->.
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
assert(C:exists target,prefix_target Yb4[]body=Some target).
{ unfold body;destruct Kind as[->| ->];[exists YTB;exact(proj1 call_cut)|exists YTC;exact(proj1 cc_cut)]. }
destruct C as(target&Cut).
destruct(Yg9 _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Run)as(u&last&Path&Site&_&Bind).
destruct(Ykm _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(Yid1 s h start op ev rec u target Op H Buffer Arena M0 Hit Fr Gap Stack Writers Getter Len Path)as(View&a&b&c&d&gas&Val&Field&Budget).
assert(Pos:98<=spendable s ev)by lia.
pose proof(Ykfr s ev Fr Pos)as Less.
split;[exact Pos|].
  set(rich:=less98 s ev)in*.
destruct(YhAR rich h u last f0 target _ ev rec gas Kind Cut Mh Fr Gap(Ykfz s u ev rec Fr Gap View)Field ltac:(lia)Site Bind(or_introl(ex_intro _ ret eq_refl)))as[Done|(en&mid&Reach&Data&Addr&Amount&V&_&Gen&Frame&Ret)].
- left;change(Yml rich(Yl t)ev rec);rewrite Exit;exact Done.
- right;exists u,target,a,b,c,d,gas,en,mid.
refine(conj Path(conj Val(conj Field(conj Reach(conj Data(conj Addr(conj Amount(conj V(conj _(conj Gen(conj(eq_trans Exit Frame)Ret))))))))))).
assert(Eq:spendable en ev=spendable u ev)by(unfold spendable,Ybk,Yj;rewrite(f_equal fst Data:memory en=memory u);reflexivity).
rewrite Eq;lia.
Qed.
Theorem Ykg6 input ctxt s0 k sys lower(s h:S)op ev rec t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in let f0:=Yax op in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) -> (op=241 \/op=242) ->Yl h=Yl s ->Yad s ev ->Y7 s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yics h f0 ev rec -> (forall x node args,YN node(strlit "get_account")args ->Y82(YeD op)h x ev rec node(strlit "get_account")args) ->QcO5.paid_ready h f0 ->YdH s ev ->let body:=Yh f0 in evaluate(body,h)=(r,t) ->forall ret,r=Some(panSem.Return ret) ->Ykft s ev rec t.
Proof.
intros D start main f0 Sys Handler U P Time Op H Buffer Arena Fr Gap Stack Writers Getter Ready Len body Run res0 Er.
assert(Flow:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex))by(left;exists res0;exact Er).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(Ykg5 s h start op ev rec t r Op H Buffer Arena M(reached_trans _ _ _ _ _ _ Sys Handler)Fr Gap Stack Writers Getter Len Run res0 Er)as(Pos&Out).
split;[exact Pos|].
destruct Out as[Done|(u&target&a&b&c&d&gas&en&mid&Path&_&_&Hit&Data&Addr&Arg& (((StackEn&Obs) &_&Ga) &Align) &Credit&Body&Frame&v& ->)];[exact Done|].
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Mg).
pose proof(Y5j _ _ _ _ _ _ Exec Hit Mg(eq_trans Data(eq_sym Mg))Addr(Ready pre u target Exec Path Mg))as Rows.
pose proof(reached_trans _ _ _ _ _ _ Handler Hit)as At.
destruct(Yh8a(less98 s ev)en mid ev rec gas(proj1(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At)))Fr Gap Ga StackEn Obs Align Arg ltac:(lia)Body)as(u0&fin&value&m&fp&bank&Site&Child&Same&Cm&Kind&Keys&Ev&Cur&Sp&Fp&Floor0&Fits&Below&Gas&Bank&_&Transfer&Globals&Old&Seen&Al&Paid).
pose proof(Yh95 en u0 m Ga Site Transfer Globals Old Rows)as Rows0.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Entry.
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Reach.
pose proof(N.le_trans _ _ _ Time(Yw5 _ _ _ _ Entry))as Bound.
pose proof(Yh8d input ctxt s0 k lower u0 D U P Reach Bound)as G0.
assert(EndTime:lower<=clock fin).
{ destruct(evaluate(main,sys))as[ret last]eqn:Whole;cbn[snd]in Time.
exact(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ Entry Whole Child)). }
change(Yml(less98 s ev)(Yl t)ev rec);rewrite Frame,Same.
exact(Yh9F input ctxt s0 k(less98 s ev)u0 fin value ev rec m fp bank gas D M Fr Gap G0 Reach Child Cm Kind Keys Ev Cur Sp Fp Floor0 Fits Below Gas Bank(or_intror(conj Rows0(ex_intro _ lower(conj U(conj P EndTime)))))Seen Al Paid).
Qed.
Lemma Ykg7 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ym4 start lower ->Yrk start lower ->YB1 start lower ->forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YrS(dec_clock x)y j ->~YbE(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yem(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=241 \/w2n op=242) ->forall ev rec,YaB a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->Y7 a ->YdH a ev ->dispatch_low a u(w2n op)ev rec.
Proof.
intros D start U P AWH(_&_&_&_&_&_&Lookup)GS head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Pb Fr Gap Arena Align.
pose proof(YiB0 _ _(YiB2 _ _ _ Lookup))as B.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;change(lower<=clock u)in Cut;lia).
assert(High:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a Yar=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yay _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&Seed&Fin&Oth&_).
pose proof(YIQ bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&RM&Links&Targ&Carry).
destruct(Yi7p a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(Yo5 bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Links)as(W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch ltac:(tauto))as Core.
pose proof(Yhc(dec_clock x)bs pl rows n bo arr tx log builder msg fence first(Ycr a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(YjQ input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YMq(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
assert(TargA:YcD bs tx msg fence first a ev)by exact(YfD bs tx msg fence first x a ev eq_refl Targ).
assert(Ready:forall h,reached Yz a(Yh(Yax(w2n op)))h ->Yl h=Yl(YaY a(n2w(w2n op))) ->paid_ready h(Yax(w2n op))).
{
intros h AtH En pre v tgt Prefix Path Data.
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[r last]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ AtH(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.
destruct(YAq _ _ _ _ _ Path)as(w&RunW&L).
rewrite Prefix in RunW;injection RunW as<-.
lia. }
destruct(Carry Pb Arena h pre AtH En Prefix Time)as((Cells&Reg) &Tables&Journal).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site AtH))as Mhandler.
refine(YZ3 h pre v ev _ tgt bs pl rows n bo arr tx log builder msg fence first _ Mhandler Fr _ Path Tables Journal _).
- destruct Lop as[->| ->];[left|right];reflexivity.
- unfold YE;rewrite(f_equal(@globals _ _)En:globals h=globals a);exact(proj1(proj1 Ex)).
- destruct(YLY 241 x h pre ev bs pl rows n bo arr tx log builder msg fence first Fr En(Ycr a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ(fun _=>Cells) (fun pm addr Ptr Field Key=>Ymg bs tx msg fence first x pre addr Reg Key))as(pm&addr&Ptr&Safe&Old&New&Key).
exists pm,addr;exact(conj Ptr(conj Safe(conj Old(conj(New eq_refl)Key)))).
}
assert(Kind:List.In(w2n op)[240;241;242;244;245;250])by(destruct Lop as[->| ->];cbn[List.In];auto).
assert(Good:forall h z r,reached Yz a(Yh(Yax(w2n op)))h ->Yl h=Yl a ->evaluate(Yh(Yax(w2n op)),h)=(r,z) ->forall ret,r=Some(panSem.Return ret) ->Ykft a ev rec z).
{ intros h z r Hit H Eval ret Er.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Hit))as Mhit.
refine(Ykg6 input ctxt s0 k a lower a h(w2n op)ev rec z r D Site Hit U P ltac:(rewrite Body;exact Low)Lop H Pb Arena Fr Gap Ex _ _(Ready h Hit H)Align Eval ret Er).
- exact(Yid4 input ctxt s0 k lower a u h(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Lop Mhit H Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA).
- intros o node args Here.
exact(YiUi o input ctxt s0 k lower a u h(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first node(strlit "get_account")args D U P Site Hit Body Low Lop Mhit H Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA(or_intror(or_introl eq_refl))ltac:(discriminate 1)Here). }
assert(Bad:forall h z r,reached Yz a(Yh(Yax(w2n op)))h ->Yl h=Yl a ->evaluate(Yh(Yax(w2n op)),h)=(r,z) ->forall ex,r=Some(Exception(strlit "EvmErr")ex) ->YrT a z ev rec).
{ intros h z r Hit H Eval ex ->.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Hit))as Mhit.
refine(Yj0T input ctxt s0 k a lower a h(w2n op)ev rec z _ D Site Hit U P ltac:(rewrite Body;exact Low)Lop H Pb Arena Fr Gap Ex _ _(Ready h Hit H)Align Eval(or_intror(ex_intro _ ex eq_refl))).
- exact(Yid4 input ctxt s0 k lower a u h(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Lop Mhit H Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA).
- intros o node args Here.
exact(YiUi o input ctxt s0 k lower a u h(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first node(strlit "get_account")args D U P Site Hit Body Low Lop Mhit H Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA(or_intror(or_introl eq_refl))ltac:(discriminate 1)Here). }
exact(Ykg2 a u(w2n op)ev rec Kind Fa(path_mapped _ _ _ _ M Site)Fr Gap(fun h z r Hit H Eval=>Good h z _ Hit H Eval r eq_refl)(fun h z r Hit H Eval=>Bad h z _ Hit H Eval r eq_refl)Body).
Qed.
Theorem Ykg8 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ym4 start lower ->Yrk start lower ->YB1 start lower ->forall byte,(byte=241 \/byte=242) ->Ykfy start lower(Yv5 byte).
Proof.
intros D start U P Warm Sites Paid byte Which.
apply(Ykg4 input ctxt s0 k lower byte D).
{ unfold YfP;destruct Which as[->| ->];cbn[List.In];auto 24. }
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch E ev rec Ex Fr Gap u' Body' Low' Buf Arena Len.
assert(Same:u'=u)by(pose proof(eq_trans(eq_sym Body')Body)as Q;injection Q as Q;exact Q).
rewrite Same,<-E.
exact(Ykg7 input ctxt s0 k lower D U P Warm Sites Paid head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch ltac:(rewrite E;exact Which)ev rec Ex Buf Fr Gap Arena Len).
Qed.
Theorem Ykg9 input ctxt s0 k lower(s d result h t:S)second r ev rec bs pl rows n bo arr tx log msg fence first builder:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(creation_body second)h ->Yl d=Yl s ->Yl h=Yl s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,d)=(None,result) ->lower<=clock result ->YaK(w2n YG)(globals d) ->YaB s ev rec ->Yq1 r ->YH ev ->w2n rec+104<=w2n ev ->YmI s ev rec s -> (second=false ->sender_scan h ev rec bs pl rows n bo arr tx log msg fence first builder h) ->YidB(less98 s ev)h t second ev rec r ->evaluate(creation_body second,h)=(r,t) ->forall ret,r=Some(panSem.Return ret) ->Ykft s ev rec t.
Proof.
intros D start Dispatch Via State E U P DRun Low Alloc Stack Fl Fr Gap View Seed Tail Run res0 Er.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Dispatch Via))as M.
destruct(YRe h t second r M Fl Run)as[(ex&Early)|(pre&u&ls&rt&mid&Exec&_&Path&Entry&At&Out)].
- destruct Fl as[(v& ->)|(e& ->)].
+assert(Cut:prefix_target Yjy[] (creation_body second)=Some(YDi second))by(destruct second;[exact create2_cut|exact create_cut]).
destruct(Yg9 _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Run)as(x&last&Path&_).
destruct(YAr _ _ _ _ _ Path)as(z&Normal&_).
change(evaluate(creation_prefix second,h)=(None,z))in Normal;rewrite Early in Normal;discriminate Normal.
+discriminate Er.
- destruct(YAr _ _ _ _ _ Path)as(z&Normal&Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Normal;rewrite Exec in Normal;injection Normal as<-.
assert(Act:YE h ev)by(change(YE(Yl h)ev);rewrite E;exact(proj1(proj1 Stack))).
destruct(QbuN.creation_charge_site h u second ev M Fr Path Act)as(next&AfterCharge&Early&Visit&V&Pay).
pose proof(YhBh s h next second ev rec E M Fr Gap View Early)as Start.
assert(Base:base_addr start=n2w 2701131776).
{ unfold start;cbn[base_addr set_clock];rewrite(Yab _ _ _ D);reflexivity. }
pose proof(YHM start _ Yz M0 Base ltac:(vm_compute;reflexivity)Dispatch)as Scratch.
assert(ScratchH:Yb5 h Yc2 Yc1 YG).
{ unfold Yb5;rewrite(f_equal globals E:globals h=globals s),<-(f_equal globals State:globals d=globals s);exact Scratch. }
pose proof(reached_trans _ _ _ _ _ _ Dispatch Via)as AtH.
assert(Middle:YhBv s h second ev rec).
{ destruct second;[exact(YhBw start s h ev rec M0 AtH Fr Gap)|].
refine(Yid8 start s h ev rec M0 AtH Fr Gap _).
intros o node args Here.
refine(YiUf input ctxt s0 k lower d result h o ev rec Yjy(Yh guestFn_op_create)node args D U P Dispatch Via DRun Low Fr Gap Here _).
intros y q vs ret Hit CallE.
destruct(Seed eq_refl)as(Ix& (Idx&Target) &_).
exact(Yi5W start h y ev rec bs pl rows n bo arr tx log builder msg fence first node args q vs ret(proj1 M0)AtH M Fr Gap Ix Idx Target Hit Here CallE). }
destruct(YidA start s d h u next pre second ev rec M0 AtH ScratchH(proj1(path_mapped _ _ _ _ M0 Dispatch))Alloc Via Fr Gap Stack Path Early Start Exec Middle)as(Seen&Len&Cost).
change(spendable next ev+12000<=spendable(Yl h)ev)in Pay;rewrite E in Pay.
change(spendable next ev+12000<=spendable s ev)in Pay.
assert(Pos:98<=spendable s ev)by lia.
pose proof(Ykfr s ev Fr Pos)as Less.
assert(Budget:spendable pre ev+2<=spendable(less98 s ev)ev)by lia.
split;[exact Pos|].
pose proof(Tail pre u ls rt mid Exec Eq Path Entry At Out(proj2(Ykfs s pre ev rec Fr Gap)Seen)Len Budget)as Res.
rewrite Er in Res;exact Res.
Qed.
Lemma YkgA input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ym4 start lower ->YAV start lower ->forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YrS(dec_clock x)y j ->~YbE(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yem(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=240 \/w2n op=245) ->forall ev rec,YaB a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->Y7 a ->YdH a ev ->YidD a(w2n op)ev rec ->YjT5(less98 a ev)a(w2n op)ev rec ->dispatch_low a u(w2n op)ev rec.
Proof.
intros D start U P AWH GS head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Pb Fr Gap Arena Align Tail Strict.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;change(lower<=clock u)in Cut;lia).
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Journal&Fields&Links).
pose proof(proj1 Ix)as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQm input ctxt s0 k a D Site)as(block&B&Floor).
fold a in Bs;rewrite Bs in B;injection B as<-.
pose proof(YfN input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yay _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YIQ bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
pose proof(Yi8t a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(Yo5 bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Link)as Init.
assert(Alloc:YaK(w2n YG)(globals a))by(exists hp;split;[exact Ptr|split;[clear -Floor Fit Thp Fm Size First;lia|exact Lim]]).
assert(Targ:YcD bs tx msg fence first a ev)by exact(YfD bs tx msg fence first x a ev eq_refl Target).
assert(Kind:List.In(w2n op)[240;241;242;244;245;250])by(destruct Eop as[->| ->];cbn[List.In];auto 8).
assert(Good:forall e t r,reached Yz a(Yh(Yax(w2n op)))e ->Yl e=Yl a ->evaluate(Yh(Yax(w2n op)),e)=(r,t) ->Yq1 r ->forall ret,r=Some(panSem.Return ret) ->Ykft a ev rec t).
{ intros e t r Handler Ea Eval Flow ret Er.
set(d:=(w2n op=?245)%N).
assert(Op:w2n op=(if d then 245 else 240))by(unfold d;destruct Eop as[->| ->];reflexivity).
assert(Decl:Yh(Yax(w2n op))=YfF d)by(rewrite Op;destruct d;reflexivity).
rewrite Decl in Handler,Eval.
destruct(YiDd input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Ex Fr Gap Pb Arena Ix Targ Link Init Journal Fields Links d e Handler Ea)as(Prefix&Sender).
refine(Ykg9 input ctxt s0 k lower a a u e t d r ev rec bs pl rows n bo arr tx log msg fence first builder D Site Handler eq_refl Ea U P Body Low Alloc Ex Flow Fr Gap(conj(conj(conj Ex(fun _ _=>eq_refl))(conj Pb Arena))Align)_(Strict d e t r Op Handler Ea Eval Flow bs tx msg fence first(fun p B=>Prefix p None B Logic.I)Sender)Eval ret Er).
intro Is.
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
exact(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfD bs tx msg fence first a e ev Ea Targ))(conj eq_refl(conj eq_refl(fun H=>H))))). }
assert(Bad:forall e t r,reached Yz a(Yh(Yax(w2n op)))e ->Yl e=Yl a ->evaluate(Yh(Yax(w2n op)),e)=(r,t) ->Yq1 r ->YV9 a t ev rec r).
{ intros e t r Handler Ea Eval Flow.
set(d:=(w2n op=?245)%N).
assert(Op:w2n op=(if d then 245 else 240))by(unfold d;destruct Eop as[->| ->];reflexivity).
assert(Decl:Yh(Yax(w2n op))=YfF d)by(rewrite Op;destruct d;reflexivity).
rewrite Decl in Handler,Eval.
destruct(YiDd input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Ex Fr Gap Pb Arena Ix Targ Link Init Journal Fields Links d e Handler Ea)as(Prefix&Sender).
refine(YidC input ctxt s0 k lower a a u e t d r ev rec bs pl rows n bo arr tx log msg fence first builder D Site Handler eq_refl Ea U P Body Low Alloc Ex Flow Fr Gap(conj(conj(conj Ex(fun _ _=>eq_refl))(conj Pb Arena))Align)_(Tail d e t r Op Handler Ea Eval Flow bs tx msg fence first(fun p B=>Prefix p None B Logic.I)Sender)Eval).
intro Is.
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
exact(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfD bs tx msg fence first a e ev Ea Targ))(conj eq_refl(conj eq_refl(fun H=>H))))). }
refine(Ykg2 a u(w2n op)ev rec Kind _(path_mapped _ _ _ _ M Site)Fr Gap _ _ Body).
- rewrite Fetch;reflexivity.
- intros h z r Hit H Eval;exact(Good h z _ Hit H Eval(or_introl(ex_intro _ r eq_refl))r eq_refl).
- intros h z r Hit H Eval;exact(Bad h z _ Hit H Eval(or_intror(ex_intro _ r eq_refl))).
Qed.
Theorem YkgB input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ym4 start lower ->YAV start lower ->forall byte,(byte=240 \/byte=245) ->Ykfy start lower(Yv5 byte).
Proof.
intros D start U P Warm Creates byte Which.
apply(Ykg4 input ctxt s0 k lower byte D).
{ unfold YfP;destruct Which as[->| ->];cbn[List.In];auto 24. }
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch E ev rec Ex Fr Gap u' Body' Low Buf Arena Len.
assert(Same:u'=u)by(pose proof(eq_trans(eq_sym Body')Body)as Q;injection Q as Q;exact Q).
rewrite Same in*;rewrite<-E.
refine(YkgA input ctxt s0 k lower D U P Warm Creates head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch ltac:(rewrite E;exact Which)ev rec Ex Buf Fr Gap Arena Len _ _).
1:exact(YidH input ctxt s0 k lower a u(w2n op)ev rec D U P Site Body Low Gap(YidL a ev rec Gap(YidN input ctxt s0 k lower a u ev rec D U P Site Body Low Fr Gap(YidQ a ev rec Fr Gap(YidU input ctxt s0 k lower a u ev rec D U P Site Body Low Fr Gap(YidW input ctxt s0 k lower a u ev rec D U P Site Body Low Fr Gap(YidY a ev rec Gap(YidZ input ctxt s0 k a u lower ev rec D Site U P Body Low Fr Gap)))))))).
exact(YjT7 input ctxt s0 k lower(less98 a ev)a u(w2n op)ev rec D U P Site Body Low Gap(YjTA(less98 a ev)a ev rec Gap(YjTC input ctxt s0 k lower(less98 a ev)a u ev rec D U P Site Body Low Fr Gap(YjTE(less98 a ev)a ev rec Fr Gap(YjTG input ctxt s0 k lower(less98 a ev)a u ev rec D U P Site Body Low Fr Gap(YjTI input ctxt s0 k lower(less98 a ev)a u ev rec D U P Site Body Low Fr Gap(YjTK(less98 a ev)a ev rec Gap(YjTM input ctxt s0 k(less98 a ev)a u lower ev rec D Site U P Body Low Fr Gap)))))))).
Qed.
End QIE.
Module QKb.
Import Qbs QDw QtQ Qwf QPa Qp5 QP5 Qzs QnV Qa7 QK1 QIs QCE Qfx QIV QO2 QPC Qof QBm Qr6 QUU QEN Qmo QuM Qjf QbX Qe7 QSX Qvv QyQ QfC Qkh Qf1.
Import ProtectedGlobal.
Import QaN Qva Qke QBE Qsu Qy8 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields QGW QIH QJd.
Import Qbb Qa6 QuP QbY QiY QHQ Q8S QRx QbQl QEr QE5 QX3 QLQ Qsd QjP QCO QoW QhE Qau QbO Qji Qat Qbd QbI QkI QkT QfJ QmF Qnc.
Import BBCopy Qh0 BBPc Q50.
Import QT1 QW0 QiV Qgi Qcw QAm Qao QaG QaX Qbr QaI QbF Qb8 Qab QJQ Qkc.
Import SiteTracker.
Import lemmas.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import extra.
Import ffi.
Import Base.
Import GasLimit.
Import Submission.
Import panSem.
Import finite_map alist.
Import panProps.
Import words alignment.
Import option.
Import Classical.
Import SourceAllocation.
Import Ast.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import list rich_list.
Import Qeb QuZ Qkn QBJ Qxk QgG QeD Qjv QcM QT Qj5 QaF Qer.
Import Qcn FrameIterationWork Qa5 QbU QuE Qam Qah QaP QAD.
Import Qn2 QaR QQ QdP QG5 QHb QJC QJD QIO QG0 QG6 QJE QJr QH6 QG7 QsR QAZ QBo QgA Qac QaA Qb9 Qp3 QJ QyY QN Qht QgD QG Qap Qa3 Qas Qet QbQm QH0 QFG QD7 QF7 QG8 QIE.
Import QbQm QH0 QFG QD7 QF7 QG8 QIE.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition Yoj:=[240;241;242;244;245;250].
Definition YkgC {F}(s:state 64 F)pc(b:word 8):=eval s(Ybb(strlit "ev")0)=Some pc/\ eval(Ybg(YaX s)pc)Yar=Some(ValWord(w2w b)).
Definition YkgD {F}(x y:state 64 F)n:=(exists pc b,YkgC(dec_clock x)pc b/\List.In(w2n b)Yoj) /\ exists m l,frames x l/\frames y(Datatypes.S l) /\YeY y m/\m+98<=n.
  Theorem YkgE input ctxt s0 k(x y:S)j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YR(dec_clock x) ->mapped(dec_clock x) ->YbX start(dec_clock x) ->Y7(dec_clock x) ->evaluate(YR,dec_clock x)=(None,y) ->source_work YF YR(dec_clock x)=Some j -> ~YrS(dec_clock x)y j ->YkfV(dec_clock x)y.
Proof.
intros D start Iter M Bh Arena Run W Res ev rec L Fr Gap.
set(s:=dec_clock x)in*.
destruct(YfDa s y ev rec j M Fr Gap L Arena Run W)as[Un|B];[|exact B].
destruct(classic(YfJP s y j))as[AJ|NJ].
2:{ destruct(YfJQ s y ev rec j M Fr Gap L Run W Un)as[A|B];[contradiction|exact B]. }
destruct(classic(YbE s y j))as[Cl|NC];[exfalso;exact(Res(Yg4N s y j Cl))|].
destruct(classic(YfSJ s))as[Af|NAf].
{ destruct(YfSL input ctxt s0 k s y ev rec j D Iter M Fr Gap L Run W Af)as[C|B];[contradiction|exact B]. }
assert(A1:YfSK s y j)by(right;exact(conj AJ NAf)).
destruct(classic(YfSN s))as[PM|NPM];[exact(YfSO s y ev rec j M Fr Gap L Run W NC Arena PM)|].
assert(NMF:~YfSM s).
{ intro MF;apply NPM;apply(YfT6 s);[|exact MF].
exact(YdcD(dec_clock s)s eq_refl(proj2(Yfys start s Bh))). }
destruct(classic(YfTE s))as[PB|NPB];[exact(YfTD false s y ev rec j M Fr Gap L Run W NC Arena PB)|].
destruct(classic(YfT8 true s))as[PW|NPW];[exact(YfTD true s y ev rec j M Fr Gap L Run W NC Arena PW)|].
destruct(classic(Yg1q s))as[SF|NSF];[exact(Yg1r s y ev rec j M Fr Gap L Run W NC Arena SF)|].
exfalso;apply Res;split;[split;[split;[split;[exact A1|right;exact NMF]|right;exact NPB]|right;exact NPW]|right;exact NSF].
Qed.
Theorem YkgF input ctxt s0 k cut(x y:S)n:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YjVa start cut ->reached QG.entry_call start Yb7 x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->cut+1<clock y ->YbX start x ->Y7 x ->Yli x ->YeY x n ->forall j,source_work YF YR(dec_clock x)=Some j ->~YbE(dec_clock x)y j ->Ykfm(dec_clock x)y \/YkgD x y n.
Proof.
intros D start(Layout&U&P&Warm&Light&Paid&Made&Clean&Wide&Above&Flags)At On Run Next Time Bank Arena Meter Pot j W NC.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
assert(C:panSem.code(dec_clock x)=Yi)by exact(proj1(path_mapped _ _ _ _ M At)).
destruct(YLR start x(proj1 M)At)as(head&Top&Past).
destruct(YaoV(dec_clock x)y j C Run W)as(e&Event&_&_).
destruct(classic(YrS(dec_clock x)y j))as[AS|NAS].
2:{ destruct(Ye8 x On)as(w&G&Pos&Tick).
assert(Iter:reached QG.entry_call start YR(dec_clock x))by(eapply reached_child;[exact At|exact(while_body_run _ _ _ w G Pos Tick)]).
left;exact(Ykfn _ _(YkgE input ctxt s0 k x y j D Iter(path_mapped _ _ _ _ M Iter)(Yg4L start x Bank)Arena Run W NAS)). }
pose proof AS as(((AL&NB) &NW) &_).
destruct(Yg43(dec_clock x)y j AL)as[C0|(pc&b&Pc&Fetch&In)];[exfalso;exact(NC C0)|].
assert(Check:forall ev,YE(dec_clock x)ev ->Yad(dec_clock x)ev/\YL5(memory(dec_clock x))ev=true).
{ intros a A;split;[|exact(proj1(proj2(Yry x(dec_clock x)Meter eq_refl))a A)].
destruct Bank as(ev&rec&tail&root&stack&Live&_&_&_&_&B&_).
pose proof(proj1(proj1 Live))as E;unfold YE in A;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord a))in A;rewrite E in A;injection A as<-;exact B. }
assert(N82:w2n b<>82).
{ intro Byte;destruct NW as[C0|NW];[exact(NC C0)|apply NW;split;[|exact Check]].
exists pc;split;[exact Pc|];rewrite Fetch;unfold w2w;rewrite Byte;reflexivity. }
assert(N83:w2n b<>83).
{ intro Byte;destruct NB as[C0|NB];[exact(NC C0)|apply NB;split;[|exact Check]].
exists pc;split;[exact Pc|];rewrite Fetch;unfold w2w;rewrite Byte;reflexivity. }
pose proof(YjVd(dec_clock x)y e b pc j C Run W NC Event Pc Fetch)as Kind.
destruct(YjVc b In N82 N83 e Kind)as(Need&Push&Imm).
destruct(classic(Ysw(dec_clock x)b \/Ysj(dec_clock x)b))as[Short|Long].
{ left;apply Ykfn;exact(Ykfa input ctxt s0 k b x y n j pc D In Short Pc Fetch Bank Arena Meter At On Run Pot W NC e Event Need Push Imm). }
assert(Writer:forall v,w2n b=v ->Yv5 v(dec_clock x)y j).
{ intros v Eq;split;[exact NC|exists pc,b;split;[exact Eq|split;[exact Pc|split;[exact Fetch|split;intro H;apply Long;[left;exact H|right;exact H]]]]]. }
assert(Use:forall v,YkfW start(cut+1)(Yv5 v) ->w2n b=v ->Ykfm(dec_clock x)y \/YkgD x y n).
{ intros v Rule Eq;left;apply Ykfn;exact(Rule head x y Top Past On Run Next Time Bank Arena Meter n Pot j W(Writer v Eq)e Event Need Push Imm). }
assert(Start:forall v,Ykfy start(cut+1)(Yv5 v) ->List.In v Yoj ->w2n b=v ->Ykfm(dec_clock x)y \/YkgD x y n).
{ intros v Rule Mem Eq;destruct(Rule head x y Top Past On Run Next Time Bank Arena Meter n Pot j W(Writer v Eq)e Event Need Push Imm)as[K|L];[left;exact K|right;split;[exists pc,b;split;[split;[exact Pc|exact Fetch]|rewrite Eq;exact Mem]|exact L]]. }
pose proof Light as(L71&Logs&L255&Tr&Ld&St&Look).
destruct(Ykfg input ctxt s0 k(cut+1)D U P Warm Look)as(R49&R63&R59).
rewrite funded_residual_bytes_checked in In;cbn[List.In]in In.
assert(Move:List.In(w2n b)YjUu ->Ykfm(dec_clock x)y \/YkgD x y n).
{ intro I;left;apply Ykfn;exact(Ykfe input ctxt s0 k b x y n j pc D I Pc Fetch Bank Arena Meter At On Run Pot W NC e Event Need Push Imm). }
assert(Log:List.In(w2n b)YnS ->Ykfm(dec_clock x)y \/YkgD x y n).
{ intro I;exact(Use _(Ykff input ctxt s0 k(cut+1)D Logs _ I)eq_refl). }
assert(Out:forall rev,w2n b=YMA rev ->Ykfm(dec_clock x)y \/YkgD x y n).
{ intros rev I;left;apply Ykfn;exact(Ykfb input ctxt s0 k rev b x y n j pc D I Pc Fetch Bank Arena Meter At On Run Pot W NC e Event Need Push Imm). }
assert(Quiet:forall v,(v=244 \/v=250) ->w2n b=v ->Ykfm(dec_clock x)y \/YkgD x y n)by(intros v I;refine(Start v(Ykg1 input ctxt s0 k(cut+1)D U P Warm Look v I)_);unfold Yoj;cbn[List.In];destruct I as[->| ->];tauto).
assert(Value:forall v,(v=241 \/v=242) ->w2n b=v ->Ykfm(dec_clock x)y \/YkgD x y n)by(intros v I;refine(Start v(Ykg8 input ctxt s0 k(cut+1)D U P Warm Light Paid v I)_);unfold Yoj;cbn[List.In];destruct I as[->| ->];tauto).
assert(Create:forall v,(v=240 \/v=245) ->w2n b=v ->Ykfm(dec_clock x)y \/YkgD x y n)by(intros v I;refine(Start v(YkgB input ctxt s0 k(cut+1)D U P Warm Made v I)_);unfold Yoj;cbn[List.In];destruct I as[->| ->];tauto).
pose proof(Use 60(Ykfh input ctxt s0 k(cut+1)D U P Warm Look))as R60.
pose proof(Use 71(Ykfi input ctxt s0 k(cut+1)D U P L71))as R71.
pose proof(Use 93(Ykfj input ctxt s0 k(cut+1)D Tr))as R93.
pose proof(Use 84(Ykfk input ctxt s0 k(cut+1)D U P Ld))as R84.
pose proof(Use 85(Ykfl input ctxt s0 k(cut+1)D Warm St))as R85.
pose proof(Use 255(Ykfc input ctxt s0 k(cut+1)D U P L255))as R255.
do 29(destruct In as[In|In];[symmetry in In;first[exact(Use _ R49 In)|exact(Use _ R59 In)|exact(Use _ R63 In)|exact(R60 In)|exact(R71 In)|exact(R93 In)|exact(R84 In)|exact(R85 In)|exact(R255 In) |contradiction(N82 In)|contradiction(N83 In) |solve[apply Move;rewrite In;unfold YjUu;cbn[List.In];repeat(first[left;reflexivity|right])] |solve[apply Log;rewrite In;unfold YnS;cbn[List.In];repeat(first[left;reflexivity|right])] |exact(Out false In)|exact(Out true In) |exact(Quiet _(or_introl eq_refl)In)|exact(Quiet _(or_intror eq_refl)In) |exact(Value _(or_introl eq_refl)In)|exact(Value _(or_intror eq_refl)In) |exact(Create _(or_introl eq_refl)In)|exact(Create _(or_intror eq_refl)In)]|]).
contradiction In.
Qed.
End QKb.
Module QJ1.
Import Qve QiV Qgi Qcw QAm Qao QaX Qbr QbF QA7 Qab Qun QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qaw Qe7 QfA Qwh Qzn Qxd Qg3 QeI.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qk8 Qj9 Qkn QBJ Qxk QgG Qjv QcM QT Qj5 Ql1 Qer Qa5 Qah QaP QAD Qn2 QQ QdP QG5 QHb QJC QJD QIO QG0 QG6 QD7 QJE QJr QH6 QG7 QAZ QBo QgA Qh3 QyY Qht Qet.
Import Lia.
Import ffi.
Import pan_commonProps.
Import List.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory GasLimit.
Import Submission.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QAv QCf Qg1 Qfg QcU QoW Qsd QzS QN QFG QF7 QH0 QaI Qap QaA.
Import QJ FrameIterationWork Qcn QbV.
Import QIQ QaR Qy7 Qgr QcN QcO Qdq Qfe Qsk QFX Qp3 QFE QAO Qb6 QcH QiA Qhv Qa3 QJc QfP QJy Qtw QG8 QIE QKb Qki.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition YkgG {F}(s:state 64 F)q:=exists n l,YeY s n/\frames s l/\q=n+98*N.of_nat l.
Lemma YvY {F}(s:state 64 F)a b:frames s a ->frames s b ->a=b.
Proof.
intros(e&r&c&E&R0&C& ->)(e2&r2&c2&E2&R2&C2& ->).
rewrite E in E2;injection E2 as<-;rewrite R0 in R2;injection R2 as<-.
now rewrite(Ymq s e r c C c2 C2).
Qed.
Lemma YI7 {F}(s t:state 64 F)l:memory t=memory s ->globals t=globals s ->frames s l ->frames t l.
Proof.
intros Me G(e&r&c&E&R0&C&L);exists e,r,c;rewrite !G.
exact(conj E(conj R0(conj(Qh3.YhJ s t e r c Me C)L))).
Qed.
Lemma YkgH {F}(s t:state 64 F)q:memory t=memory s ->globals t=globals s ->YkgG s q ->YkgG t q.
Proof. intros Me G(n&l&P&L&Q);exists n,l;exact(conj(YKV s t n G Me P)(conj(YI7 s t l Me G L)Q)). Qed.
  Lemma Ygx(start x y:S)l:YbX start x ->Ykfm(dec_clock x)y ->frames x l ->frames y l.
Proof.
intros(ev&rec&tail&root&stack&Live&Nest&Spill&_)Stay Fx.
pose proof(proj1(proj1 Live))as E;pose proof(proj1(proj2(proj1 Live)))as R0.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(Stay ev rec Live Fr Gap)as(Et&Rt&Obs).
assert(Old:frames x(List.length((ev,rec)::tail)))by(exists ev,rec,((ev,rec)::tail);auto 8).
rewrite(YvY x l _ Fx Old).
exists ev,rec,((ev,rec)::tail);split;[exact Et|split;[exact Rt|split;[|reflexivity]]].
exact(Yqp x y ev rec _ _ Spill(proj1(YqF _ _ _ _ _ Nest))Obs).
Qed.
  Theorem YkgI input ctxt s0 k cut(x y:S)j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YjVa start cut ->reached QG.entry_call start Yb7 x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->cut+1<=clock y ->YbX start x ->YbE(dec_clock x)y j ->exists l,frames x(Datatypes.S l) /\frames y l.
Proof.
intros D start(Layout&U&P&Warm&Light&Paid&Made&Clean&Wide&Above&Flags)At On Run Next Time Bank Step.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
destruct(YLR start x(proj1 M)At)as(head&Top&Past).
destruct(YjVY input ctxt s0 k cut D Layout U P Clean Wide Above Flags head x y j Top Past On Run Next Time Bank Step)as(child&rec&parent&prev&rest&root&stack& (Es&Rs&Stack) &Nest&A&C&Obs&_).
assert(Spill:spill_chain x parent prev((parent,prev)::rest)).
{ inversion Stack;subst.
match goal with H:spill_chain x ?p ?r((parent,prev)::rest) |- _=>destruct(Qve.spill_head x p r _ H)as(q&E);injection E as A1 B1 C1;subst;exact H end. }
assert(Old:exists o st,nested_frames o st((parent,prev)::rest))by(inversion Nest;subst;eexists _,_;eassumption).
destruct Old as(o&st&Old).
exists(List.length((parent,prev)::rest));split.
- exists child,rec,((child,rec)::(parent,prev)::rest);auto 8.
- exists parent,prev,((parent,prev)::rest);split;[exact A|split;[exact C|split;[|reflexivity]]].
exact(Yqp x y parent prev _ _ Spill(proj1(YqF _ _ _ _ _ Old))Obs).
Qed.
  Lemma YkgJ {F} ck(s t:state 64 F)x j j2:panSem.code s=Yi ->evaluate(YR,s)=(None,t) ->YbE s t j ->source_work YF YR x=Some j2 ->x=more ck s ->YbE(more ck s)(more ck t)j2.
Proof.
intros C E(mid&u&i&Sel&Done&Frame&Fin&_&End&_)W ->.
assert(E':evaluate(YR,more ck s)=(None,more ck t))by(apply YKM;[exact E|discriminate]).
destruct(YaD YF Ybq(more ck mid))as(i' &I').
apply(YCe(more ck s)(more ck t)j2(12+i')C E' W).
exists(more ck mid),(more ck u),i'.
split;[change(YaX(more ck s))with(more ck(YaX s));apply YKM;[exact Sel|discriminate]|].
split;[exact Done|split;[exact Frame|split;[apply YKM;[exact Fin|discriminate]|split;[exact I'|split;[exact End|left;reflexivity]]]]].
Qed.
    Theorem YkgK:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall h,reached QG.entry_call start(Yh guestFn_run_frames)h ->mapped h ->exists n q,YeY h n/\n<=YCx/\YkgG h q/\q<=YCx+98).
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _ YcE YeR))).
intros input ctxt s0 k(D&Facts&Meter&_);cbv zeta;intros h At _.
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Qaw.Yab _ _ _ D)as B.
destruct(Ygb(set_clock k s0)M B(Ygc _(proj1 M)Sites))as(U&P).
destruct(Ycn _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as((_&Late) &_).
destruct(Late(N.le_0_l _))as(_&_&_&_&Grants&_).
destruct(Yj11 input ctxt s0 k(0+1)D Grants U1 P1 h ltac:(lia)At)as(n&Pot&Max).
assert(Gas:YeY h n)by(apply YZ9;exists 1%nat;exact Pot).
destruct(YdXn h n Pot)as(e&r&E&R0&Tag).
exists n,(n+98);split;[exact Gas|split;[exact Max|split;[|lia]]].
exists n,1%nat;split;[exact Gas|split;[|reflexivity]].
exists e,r,[(e,r)];exact(conj E(conj R0(conj(spill_root h e r Tag)eq_refl))).
Qed.
  Import Qki.
Open Scope N_scope.
  Definition open_frames_total:=5+YkfP 98(N.max Ykeu(139+storage_cheap))Ykew YCx(YCx+98).
End QJ1.
Module QdKj.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QN QT QJ Qe7 QfA Qgr.
Import QbQ Qnp QdJA QdJ8 QdJU QJ1.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Record frame_values(driver:N):={frame_message:N;frame_system:N;frame_checked:N;frame_requests:N;frame_transaction:N;Ybqh:N;frame_message_is:YaN(Ybqe driver)(strlit "process_message_call")=Some frame_message;frame_system_is:YkPz frame_message=Some frame_system;frame_checked_is:checked_quote frame_system=Some frame_checked;frame_requests_is:YkPX frame_checked=Some frame_requests;frame_transaction_is:YkVK frame_message=Some frame_transaction;frame_iteration_is:Yb40 frame_transaction=Some Ybqh}.
Definition the(o:option N):=match o with Some n=>n|None=>0 end.
Definition YkgL:=Eval vm_compute in open_frames_total.
Definition YkgM:=Eval vm_compute in the(YaN(Ybqe YkgL)(strlit "process_message_call")).
Definition YkgN:=Eval vm_compute in the(YkPz YkgM).
Definition open_checked:=Eval vm_compute in the(checked_quote YkgN).
Definition YkgO:=Eval vm_compute in the(YkPX open_checked).
Definition YkgP:=Eval vm_compute in the(YkVK YkgM).
Definition YkgQ:=Eval vm_compute in the(Yb40 YkgP).
Definition YkgR:frame_values YkgL.
Proof.
refine {|frame_message:=YkgM;frame_system:=YkgN;frame_checked:=open_checked;frame_requests:=YkgO;frame_transaction:=YkgP;Ybqh:=YkgQ|};vm_compute;reflexivity.
Defined.
End QdKj.
Module QpF.
Import QdJA QdJ8 QdJU QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG Qjv QT Qj5 Qer Qa5 QaP QAD Qn2 QdP QG5 QAZ QgA QyY Qet.
Import Lia.
Import ffi.
Import pan_commonProps.
Import List.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory GasLimit.
Import Submission.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qg1 Qfg QcU QN QaI.
Import FrameIterationWork.
Import QaR Qy7 Qgr QcN QcO Qa3 QJ QkB Qki QdKj.
Import QJ QkB Qki QdKj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Definition YjJ P:=covered_starts(fun _ _ s0 k=>forall s,reached QG.entry_call(set_clock k s0)YR s ->List.Forall(Ya9 YR s)P).
Theorem YkgS:YjJ Yfe ->Yjq YR Ykew.
Proof.
intro G;refine(Ybn _ _ _ G);intros input ctxt s0 k H s r t j At M E Nt W.
exact(YkeP YR s Yfe Ykew(H s At) (proj1(proj2(proj2 totals)))s r t j(reached_root _ _)M E Nt W).
Qed.
End QpF.
Module QdKk.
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
Import QaR Qe3 QU QaA QbY Qap QT QN QmU QaO QJ Qbe QdW QhL Qfc Qo8 QbQ QoO QJs QHK Qii QJi Qbu QQ QnQ Qf5 Qnx.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition strided(p:prog 64):option(mlstring*mlstring*mlstring):=match p with|Seq(If(Cmp _(panLang.Load One(Op asm.Add[Var Local x;Panop Mul[Var Local i;Var Local z]]))_)_ _)_=>Some(x,i,z)|_=>None end.
Definition stride_quote(price:renv ->prog 64 ->option N) (l:renv) (e:exp 64)p:option N:=match e,strided p with|Cmp _(Var Local i)_,Some(x,i',z)=>let a:=flat(range l(Var Local z))in let w:=fst a in if andb(andb(YeA i i') (w=?snd a)) (andb(andb(framed x p) (framed z p)) (andb(0<?w) (andb(w<=?2^62) (YIC w<?dimword 64))))then match framed_stride i p,price[(z,a)]p with Some 1,Some n=>Some(YF(While e p)+(YF(While e p)+n)*(YIC w+1))|_,_=>None end else None|_,_=>None end.
Section Stride.
Context {F:Type}.
Implicit Types s t u:state 64 F.
Definition YkgT s(x:mlstring) (j:word 64)w:Prop:=exists c,Ya s x c/\YkTg(c+j*n2w w)%w.
Lemma YkgU p x i z:strided p=Some(x,i,z) ->exists c b A B q,p=Seq(If(Cmp c(panLang.Load One(Op asm.Add[Var Local x;Panop Mul[Var Local i;Var Local z]]))b)A B)q.
Proof.
intro Q;unfold strided in Q;repeat match type of Q with context[match ?e with _=>_ end]=>is_var e;destruct e;try discriminate Q end.
injection Q as -> -> ->;repeat eexists.
Qed.
Lemma YkgV p x i z s t j w:strided p=Some(x,i,z) ->mapped s ->Ya s i j ->(forall v,FLOOKUP(locals s)z=Some(ValWord v) ->w2n v=w) ->evaluate(p,s)=(None,t) ->YkgT s x j w.
Proof.
intros Q M I Z E;destruct(YkgU p x i z Q)as(c0&b&A&B&q& ->).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(evaluate(If _ _ _,s))as[[r|]u]eqn:E1;[discriminate E|].
rewrite evaluate_eqn in E1;cbn[evaluate_body]in E1.
destruct(eval s(panLang.Load One(Op asm.Add[Var Local x;Panop Mul[Var Local i;Var Local z]])))as[v|]eqn:V.
2:{ cbn[eval]in E1,V;rewrite V in E1;discriminate E1. }
clear E E1;cbn[eval extra.OPT_MMAP]in V;unfold Ya in I;rewrite I in V;unfold YkgT,Ya.
destruct(FLOOKUP(locals s)x)as[[[c]|?|? ?]|]eqn:Xw;destruct(FLOOKUP(locals s)z)as[[[d]|?|? ?]|]eqn:Zw;cbn in V;try discriminate V.
exists c;split;[reflexivity|].
replace(n2w w:word 64)with d by(rewrite<-(Z d eq_refl);symmetry;apply n2w_w2n).
set(qq:=(c+j*d)%w).
assert(Y:ordinaryDomain qq);[|exact(YkUH _ Y)].
rewrite ?(proj1 WORD_ADD_0),?n2w_w2n in V;rewrite(proj2 M)in V;unfold mem_load in V;cbn[mem_load_f]in V.
match type of V with context[classical_dec ?D]=>destruct(classical_dec D)as[Y|];[|discriminate V]end.
first[exact Y|unfold qq;revert Y;rewrite<-?word_mul_n2w,?n2w_w2n;exact(fun y=>y)].
Qed.
Theorem YkgW c e p x i z a price(s:state 64 F):let g:=Cmp c(Var Local i)e in let w:=fst a in strided p=Some(x,i,z) ->framed x p=true ->framed z p=true ->framed_stride i p=Some 1 ->fst a=snd a ->0<w ->w<=2^62 ->YIC w<dimword 64 -> (forall st,mapped st ->knows st[(z,a)] ->forall r t k,evaluate(p,st)=(r,t) ->r<>Some TimeOut ->source_work YF p st=Some k ->k<=price) ->mapped s ->(forall v,FLOOKUP(locals s)z=Some(ValWord v) ->w2n v=w) ->forall r t n,evaluate(While g p,s)=(r,t) ->r<>Some TimeOut ->source_work YF(While g p)s=Some n ->n<=YF(While g p)+(YF(While g p)+price)*(YIC w+1).
Proof.
intros g w Sd Fixed Fz Step One_ Pos Small Cap Pay M Zv r t n E Nt W.
assert(Q:(exists j,Ya s i j) \/eval s g=None).
{ unfold Ya,g;cbn[eval];destruct(FLOOKUP(locals s)i)as[[[j]|?|? ?]|];[left;exists j;reflexivity| | |];right;reflexivity. }
destruct Q as[(j0&I0)|Q].
2:{ rewrite YaW in W;cbn[work_layer]in W;unfold Yan in W;rewrite Q in W;injection W as<-;lia. }
set(near:=fun j:N=>YkgT s x(j0+n2w j)%w w).
assert(Enough:forall m,(forall j,j<=m ->near j) ->m<YIC w).
{ intros m All;destruct(All 0 ltac:(lia))as(b&A&_).
refine(record_room(b+j0*n2w w)%w w m Pos Small _);intros j J;destruct(All j J)as(b' &A' &N);unfold Ya in A,A';rewrite A in A';injection A' as<-.
replace(b+j0*n2w w+n2w(j*w))%w with(b+(j0+n2w j)*n2w w)%w;[exact N|exact(YkTz b j0 j w)]. }
set(inv:=fun(st:state 64 F) (m:N)=>exists v,Ya st i(j0+n2w v)%w/\v<=YIC w/\(forall j,j<v ->near j) /\mapped st/\ (FLOOKUP(locals st)x=FLOOKUP(locals s)x/\FLOOKUP(locals st)z=FLOOKUP(locals s)z) /\m=YIC w+1-v).
refine(YnU YF g p inv price _(YIC w+1)s r t _ E Nt n W).
2:{ exists 0;split;[rewrite(proj1 WORD_ADD_0);exact I0|split;[lia|split;[intros;lia|split;[exact M|split;[split;reflexivity|lia]]]]]. }
intros st m y res u(v&Idx&Le&Done&Map& (Dt&Dz) & ->)Test NZ Fuel Run OK.
assert(Zs:forall v0,FLOOKUP(locals(dec_clock st))z=Some(ValWord v0) ->w2n v0=w)by(intros v0 H;apply Zv;rewrite<-Dz;exact H).
split.
{ intros k0 K0;refine(Pay(dec_clock st)Map _ _ _ _ Run OK K0);intros y0 b0 u0 A H;cbn[rassoc]in A.
destruct(YdD y0 z)as[->|_];[injection A as<-|discriminate A].
destruct u0 as[[v0]|?|? ?];try exact I;unfold ranged;apply inside_of;rewrite(Zs v0 H);unfold w in*;lia. }
pose proof(Yas1 _ _ _ Step(dec_clock st)_ Idx)as Next;rewrite Run in Next.
destruct res as[res|];[destruct res;try lia;destruct Next|].
assert(Rv:near v).
{ destruct(YkgV p x i z(dec_clock st)u _ w Sd Map Idx Zs Run)as(b&Hb&N);exists b;split;[unfold Ya in*;rewrite<-Dt;exact Hb|exact N]. }
assert(Lt:v<YIC w)by(apply Enough;intros j J;destruct(N.eq_dec j v)as[->|D];[exact Rv|apply Done;lia]).
exists(YIC w+1-(v+1));split;[lia|];exists(v+1);split;[rewrite YkU0;exact Next|].
split;[lia|split;[intros j J;destruct(N.eq_dec j v)as[->|D];[exact Rv|apply Done;lia]|]].
split;[exact(YI _ _ _ _ Run Map)|split;[|reflexivity]].
split;[rewrite<-Dt;exact(Ybf _ _ Fixed(dec_clock st)u None Run ltac:(cbn;auto))|rewrite<-Dz;exact(Ybf _ _ Fz(dec_clock st)u None Run ltac:(cbn;auto))].
Qed.
End Stride.
Definition YkgX(L:list text)m T n(l:renv)e q:option N:=lower(stride_quote(fun l0 b=>option_map rc(cost(known m T) (all_loops L m T n)n b l0))l e q) (all_loops L m T n l e q).
Lemma YkgY F L n m T:texts_ok F L ->@Ydp F(YaN m) ->List.Forall(row_fine F)T ->YkUd(YkgX L m T n)F.
Proof.
intros Ls Env All l e q c Q s r t k K M E Nt W;unfold YkgX,lower in Q.
pose proof(all_loops_ok F L n m T Ls Env All)as Old.
assert(Sq:forall c0,stride_quote(fun l0 b=>option_map rc(cost(known m T) (all_loops L m T n)n b l0))l e q=Some c0 ->k<=c0).
{ intros c0 Q0;unfold stride_quote in Q0;destruct e as[ | | | | | | | | | | |f a y| | | |];try discriminate Q0;destruct a as[ |[]i| | | | | | | | | | | | | |];try discriminate Q0.
destruct(strided q)as[[[x i']z]|]eqn:Sd;[|discriminate Q0];cbv zeta in Q0.
set(a:=flat(range l(Var Local z)))in*;destruct(andb _ _)eqn:Ok in Q0;[|discriminate Q0].
apply andb_true_iff in Ok as[O1 O2];apply andb_true_iff in O1 as[Ni Ew];apply andb_true_iff in O2 as[O3 O4];apply andb_true_iff in O3 as[Fx Fz];apply andb_true_iff in O4 as[P0 O5];apply andb_true_iff in O5 as[P1 P2].
apply N.ltb_lt in P0,P2;apply N.leb_le in P1;apply N.eqb_eq in Ew;destruct(YdD i i')as[<-|];[|discriminate Ni].
destruct(framed_stride i q)as[[|[]]|]eqn:St;try discriminate Q0;destruct(cost _ _ _ _ _)as[o|]eqn:B in Q0;[|discriminate Q0];cbn[option_map]in Q0;injection Q0 as<-.
refine(YkgW f y q x i z a(rc o)s Sd Fx Fz St Ew P0 P1 P2 _ M _ r t k E Nt W).
- intros st Mt Kt r0 t0 k0 E0 N0 W0;exact(proj1(cost_sound _ _ n q st _ o(known_ok F m T Env All)Old Mt Kt B r0 t0 k0 E0 N0 W0)).
- intros v H;pose proof(range_sound s l K(Var Local z) (ValWord v)H)as R;unfold ranged in R;apply flat_inside in R;fold a in R;lia. }
destruct(stride_quote _ l e q)as[a|];destruct(all_loops L m T n l e q)as[b|]eqn:R;try discriminate Q;injection Q as<-.
- apply N.min_glb;[exact(Sq a eq_refl)|exact(Old l e q b R s r t k K M E Nt W)].
- exact(Sq a eq_refl).
- exact(Old l e q b R s r t k K M E Nt W).
Qed.
  Definition YNO(L:list text) (a:state2)n p l:=cost(known(fst a) (snd a)) (YkgX L(fst a) (snd a)n)n p l.
Definition YkgZ(L:list text) (a:state2) (x:step):state2:=match x with|Sink n f=>match FLOOKUP Yi(strlit f)with None=>a|Some(ps,(p,_))=>match YNO L a n p[]with None=>a|Some o=>match YaN(fst a) (strlit f)with Some old=>if rc o<?old then(fst a|+ (strlit f,rc o),snd a)else a|None=>(fst a|+ (strlit f,rc o),snd a)end end end|Row n f args=>match FLOOKUP Yi(strlit f)with None=>a|Some(ps,(p,_))=>match YNO L a n p(List.combine(List.map fst ps)args)with None=>a|Some o=>if andb(distinct(List.map fst ps)) (Nat.eqb(List.length ps) (List.length args))then(fst a,(strlit f,(args,(rc o,match rr o with Some r=>r|None=>top end)))::snd a)else a end end end.
Section Sound.
Variable F:Type.
Variable L:list text.
Hypothesis Ls:texts_ok F L.
Lemma Ykga a x:good F a ->good F(YkgZ L a x).
Proof.
intros[Env All];destruct x as[n f|n f args];cbn[YkgZ];destruct(FLOOKUP Yi(strlit f))as[[ps[p sh]]|]eqn:D;try(split;assumption);destruct(YNO _ _ _ _ _)as[o|]eqn:B;try(split;assumption).
- assert(P:@Ydp F(YaN(fst a|+ (strlit f,rc o)))).
{ refine(YlN(fst a) (strlit f)ps p sh _ Env D _);intros s r t k M E Nt W.
exact(proj1(cost_sound(known(fst a) (snd a))_ n p s[]o(known_ok F(fst a) (snd a)Env All) (YkgY F L n(fst a) (snd a)Ls Env All)M(knows_none F s)B r t k E Nt W)). }
destruct(YaN(fst a) (strlit f))as[old|];[destruct(_<?_)|];split;assumption.
- destruct(andb _ _)eqn:Ok;[|split;assumption];apply andb_true_iff in Ok as[Di Le];apply Nat.eqb_eq in Le;split;[exact Env|].
constructor;[|exact All];intros ps' body sh' D' s vs M Loc Sh V r t k E Nt W;cbn[fst snd]in D',V;rewrite D in D';injection D' as<- <- <-.
assert(Kn:knows s(List.combine(List.map fst ps)args))by(apply(knows_args F _ _ vs);[exact Di|exact V|rewrite length_map;exact Le|exact Loc]).
pose proof(cost_sound(known(fst a) (snd a))_ n p s _ o(known_ok F(fst a) (snd a)Env All) (YkgY F L n(fst a) (snd a)Ls Env All)M Kn B r t k E Nt W)as[Lk Out].
cbn[fst snd];split;[exact Lk|intros v ->;destruct Out as(b& -> &Ra);exact Ra].
Qed.
Theorem Ykgb xs a:good F a ->good F(List.fold_left(YkgZ L)xs a).
Proof. revert a;induction xs as[|x xs IH];intros a G;[exact G|exact(IH _(Ykga a x G))]. Qed.
End Sound.
End QdKk.
Module QdKl.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbu Qap QT QU QdW Qfc Qii Qf5 QnI Qln Qny QdKk.
Open Scope N_scope.
Import QZ4 QaA QbY Qap QT Qbu Qv2 QpM QVH Qasb QaN QU QiW QJ QfA Qyf QCT.
Open Scope N_scope.
  Definition account_plan:list step:=[Row 40 "u256_byte_length" [top];Sink 300 "htab_item";Sink 300 "lst_new";Sink 300 "lst_push";Sink 300 "bal_ensure_account";Row 40 "memcpy" [top;top;(40,40)];Row 40 "memcpy" [top;top;(24,24)];Row 40 "memcpy" [top;top;(16,16)];Row 60 "lst_upsert_idx" [top;(40,40);top];Row 60 "lst_upsert_idx" [top;(24,24);top];Row 60 "bal_list_remove_idx" [top;(40,40);top];Row 60 "bal_list_remove_idx" [top;(16,16);top];Row 60 "bal_list_remove_idx" [top;(24,24);top];Row 60 "bal_remove_change" [top;(16,16);(40,40);top];Row 60 "bal_remove_change" [top;(24,24);(16,16);top];Row 60 "bal_remove_change" [top;(32,32);(24,24);top];Sink 300 "add_balance_change";Sink 300 "add_nonce_change";Sink 300 "add_code_change";Sink 300 "bal_remove_change";Sink 300 "get_pre_tx_account";Sink 300 "idx_start_account"].
Definition accounted:state2:=List.fold_left(YkgZ trial_text)account_plan(Yqd,sharp_rows).
Definition row_price:option N:=option_map rc(cost(known(fst accounted) (snd accounted)) (YkgX trial_text(fst accounted) (snd accounted)60)60 YcB[]).
Definition account_row_price:N:=2185711910178500.
Lemma row_price_checked:match row_price with Some n=>n=?account_row_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque account_plan Yqd sharp_rows cost known YkgX YcB.
Lemma row_price_eq:row_price=Some account_row_price.
Proof. pose proof row_price_checked as H;destruct row_price as[n|];[|discriminate H];apply N.eqb_eq in H;rewrite H;reflexivity. Qed.
Lemma accounted_good F:good F accounted.
Proof. unfold accounted;apply(Ykgb F _(trial_text_ok F));split;[exact YHT|exact(YQS F)]. Qed.
Theorem account_row_work F:@Yb9 F YF YcB account_row_price.
Proof.
intros s r t k M E Nt W;pose proof row_price_eq as Q;unfold row_price in Q;destruct(cost _ _ _ _ _)as[o|]eqn:C;[|discriminate Q];cbn[option_map]in Q;injection Q as<-.
destruct(accounted_good F)as[Env All].
exact(proj1(cost_sound _ _ 60%nat _ s[]o(known_ok F _ _ Env All) (YkgY F _ 60%nat _ _(trial_text_ok F)Env All)M(knows_none F s)C r t k E Nt W)).
Qed.
Local Opaque evaluate source_work YbH.
  Definition account_region_price tail:N:=YF YNU+(YF Y86+(1+(Ye5V account_row_price(YCl 24)YcB+tail))).
Theorem account_region_at {F} root(start:state 64 F)tail:builder_counts root start ->YCN(YOz root start)YbH tail ->YCN(YOz root start)YNU(account_region_price tail).
Proof.
intros Tables Tail;intros s r t k[R A]M;destruct(account_count_bound _ _ Tables _ R M A)as(tab&pos&Aw&Slot&Count).
unfold account_region_price;rewrite account_scan_shape in R|-*.
eapply(YZY _ _ _ _ _ _ _ _ _ _ _ R);intros v V AfterCap u res j.
pose proof(YJY _ _ _ _ _ Aw Slot V)as ->.
eapply(YZY _ _ _ _ _ _ _ _ _ _ _ AfterCap);intros z Z BeforeLoop finish exit_ h.
cbn[eval]in Z;injection Z as<-.
apply(@Ye5W F root start _ YcB YbH pos account_row_price tail(YCl 24)).
- exact(f_equal fst builder_outer_controls).
- intros s0 r0 t0 k0 _ M0;exact(account_row_work F s0 r0 t0 k0 M0).
- exact Tail.
- exact BeforeLoop.
- exact M.
- exact A.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
- exact Count.
Qed.
Definition builder_price tail:N:=YF YjU+(YF YTy+account_region_price tail).
Theorem builder_at {F} root(start:state 64 F)tail:builder_counts root start ->YCN(YOz root start)YbH tail ->YCN(YOz root start)YjU(builder_price tail).
Proof.
intros Tables Tail s r t k[R A]M;unfold builder_price;rewrite builder_entry_shape in R|-*.
eapply(YZY _ _ _ _ _ _ _ _ _ _ _ R);intros v V AfterIdx u res j.
eapply(YZY _ _ _ _ _ _ _ _ _ _ _ AfterIdx);intros z Z AtAccount finish exit_ h.
exact(account_region_at _ _ tail Tables Tail _ exit_ finish h(conj AtAccount A)M).
Qed.
End QdKl.
Module QdKm.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbQ QdW Qfc Qxb Qii Qf5 QnI Qln Qny QdKk QkB QdKl QbP.
Open Scope N_scope.
Import QbY QbP QT QN QbQ Qv2 Qasb QaN QiW QJ QfA.
Open Scope N_scope.
Import QiW Qgr.
  Definition Ykgc:list string:=["bal_ensure_account";"lst_push";"htab_item";"add_storage_write";"remove_storage_write";"get_pre_tx_account";"idx_start_account"].
Definition changed:state2:=List.fold_left(YkgZ trial_text) [Sink 300 "add_storage_write";Sink 300 "remove_storage_write"]accounted.
Definition Ykgd:list N:=Eval vm_compute in List.map(fun f=>match YaN(fst changed) (strlit f)with Some n=>n|None=>0 end)Ykgc.
Definition Ykge:list(mlstring*N):=List.combine(List.map strlit Ykgc)Ykgd.
Lemma Ykgf:List.forallb(Y8k(YaN(fst changed)))Ykge=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque accounted.
Lemma Ykgg F:good F changed.
Proof. unfold changed;exact(Ykgb F _(trial_text_ok F)_ _(accounted_good F)). Qed.
Theorem Ykgh F:List.Forall(@YPC F)Ykge.
Proof.
pose proof(proj1(Ykgg F))as Env;apply List.Forall_forall;intros a Ia;pose proof(proj1(List.forallb_forall _ _)Ykgf a Ia)as C;unfold Y8k in C.
destruct(YaN(fst changed) (fst a))as[n|]eqn:Q;[|discriminate C];apply N.eqb_eq in C;subst n.
intros ps p sh D;exact(Env _ _ _ _ _ D Q).
Qed.
Definition Ykgi(m:YoP):YoP:=List.fold_left(fun m a=>m|+ (fst a,snd a))Ykge m.
Definition Ykgj P:YoP:=List.fold_left(YkUh Yfb sharp_rows 40) (List.map strlit["stor_lookup";"record_pre_state_read";"get_pre_tx_storage";"idx_start_storage"]) (Ykgi(Yb8 P)).
Definition entry_price P:option N:=option_map rc(cost(known(Ykgj P)sharp_rows)Yfb 40 Yh0[]).
Local Opaque Yqd sharp_rows Yfb Yi YaN.
Section Entry.
Context {F:Type} (root:prog 64) (start:state 64 F).
Lemma Ykgk m:Yik root start(YaN m) ->Yik root start(YaN(Ykgi m)).
Proof.
unfold Ykgi;generalize(Ykgh F);generalize Ykge as l;intros l G;revert m;induction l as[|a l IH];intros m E;[exact E|inversion G as[|? ? Ga Gl];subst;cbn[List.fold_left]].
apply(IH Gl);refine(put_given root start m a E _);intros ps p sh D;apply YdP;exact(Ga ps p sh D).
Qed.
Lemma Ykgl P:List.Forall(Ya9 root start)P ->Yik root start(YaN(Ykgj P)).
Proof.
intro G;unfold Ykgj.
exact(YkUk root start Yqd Yfb YHT YkeO sharp_rows 40 _ _(YQS F) (Ykgk _(YHA root start P G))).
Qed.
End Entry.
Definition fact0 f n:mlstring*N:=(strlit f,n).
Definition entry_total:N:=8612012019493600307814.
Lemma Ykgm:match entry_price[fact0 "decode_witness_to_mpt" 8612008928130364014798]with Some n=>n=?entry_total|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
  End QdKm.
Module QHh.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QcZ QbP QdB.
Import SourceSemantics.
Import Qfy QhI.
Import QO9 Qap QaA.
Import string.
Import mlstring.
Import Ast.
Import Qap QaA QT.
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
Import QN QT.
Open Scope N_scope.
Import Qap QaA QbQ QbP FrameIterationWork QJ QbY.
Import Qa5j QdKg QaN QU QmH Qfy QhI QO9 QdB QdW Qfc Qii Qf5 QnI QdJL Qln Qny QkB Qgr.
Import list.
Import finite_map.
Import SourceSemantics.
Import Qx7 Qki QcL Qwz.
Open Scope N_scope.
  Local Opaque evaluate source_work.
Section Loop.
Context {F:Type}.
Variable C:N.
Lemma Ykgn root(start:state 64 F)price:YbF C root start Yza price ->YbF C root start YLk(YF YLk+(YF YLk+price)*YjW 120).
Proof.
intros Price s Re M H.
set(rank:=fun st:state 64 F=>1+match eval st YauG with Some(Val(Word w))=>Yxg w 120|_=>0 end).
set(g:=Cmp Less(Var Local(strlit "i")) (Var Local(strlit "n")):exp 64).
change(reached root start(While g Yza)s)in Re.
assert(P:Yeh C s(While g Yza) (YF(While g Yza)+(YF(While g Yza)+price)*rank s)).
{ refine(paid_rounds C root start g Yza(fun st n=>n=rank st)price Price _(rank s)s Re M H eq_refl).
intros st n v res u _ Map ->G NZ Cl Run Ok.
destruct(Ya0S _ _ _ _ G NZ)as(i&I&Rng).
pose proof(YhZ(strlit "i")Yza 1 eq_refl(dec_clock st)i I)as Delta;rewrite Run in Delta.
destruct res as[rr|];[destruct rr|];try solve[unfold rank;lia|contradiction].
destruct(YauH(dec_clock st)u Map Run)as(w&A&Room).
destruct(Ya7J(dec_clock st) (strlit "auths") (strlit "i")120 _ A)as(p&idx&P&Ix&Eq);injection Eq as ->.
change(Ya st(strlit "i")idx)in Ix;unfold Ya in Ix;rewrite I in Ix;injection Ix as<-.
pose proof(YhZ(strlit "auths")Yza 0 eq_refl(dec_clock st)p P)as Same;rewrite Run,(proj1 WORD_ADD_0)in Same.
exists(rank u);split;[|reflexivity].
unfold rank,YauG;rewrite(Yvc u _ _ _ _ 120 Same Delta),Ya9i.
change(1*120)with 120;unfold dec_clock in A;rewrite eval_set_clock in A;unfold YauG in A;rewrite A;apply N.add_lt_mono_l,YauI,Room. }
change(Yeh C s(While g Yza) (YF(While g Yza)+(YF(While g Yza)+price)*YjW 120)).
assert(Le:rank s<=YjW 120).
{ unfold rank,YjW;destruct(eval s _)as[[[w]| |]|];try lia;unfold Yxg;apply N.add_le_mono_l,N.Div0.div_le_mono;lia. }
intros r t k E Nt W;destruct(P r t k E Nt W)as[X Y];split;[|exact Y].
eapply N.le_trans;[exact X|apply N.add_le_mono_r,N.add_le_mono_l,N.mul_le_mono_l,Le].
Qed.
End Loop.
Definition loop_mark n(p:prog 64):option N:=match p with While _ _=>Some n|_=>None end.
Example loop_regions n:marked_regions(loop_mark n)YXM=[(YLk,n)].
Proof. reflexivity. Qed.
Definition no_mark(_:prog 64):option N:=None.
Definition no_rate(_:mlstring):option N:=None.
Definition Yx3 m p:option N:=option_map rc(cost(known m sharp_rows)Yfb 40 p[]).
Definition Ykgo C m p:option N:=paid_quote C(Yx3 m) (YaN m)no_rate no_mark 60 p.
Definition Ykgp C m f:option N:=if bool_decide(f=strlit "set_code")then Ykgo C m(Yh guestFn_set_code)else if bool_decide(f=strlit "increment_nonce")then Ykgo C m(Yh guestFn_increment_nonce)else None.
Definition item_rate C m:option N:=paid_quote C(Yx3 m) (YaN m) (Ykgp C m)no_mark 60 Yza.
Definition Ykgq C m:option N:=match item_rate C m with None=>None|Some n=>paid_quote C(Yx3 m) (YaN m) (Ykgp C m) (loop_mark(YF YLk+(YF YLk+n)*YjW 120))60 YXM end.
Local Opaque Yqd sharp_rows Yfb Yi paid_quote.
Section Delegation.
Context {F:Type} (root:prog 64) (start:state 64 F).
Variable C:N.
Variable m:YoP.
Hypothesis Env:Yik root start(YaN m).
Lemma Y8g p n:Yx3 m p=Some n ->Yb0 root start p n.
Proof.
intro Q;unfold Yx3 in Q;destruct(cost _ _ _ _ _)as[o|]eqn:B;[|discriminate Q];cbn[option_map]in Q;injection Q as<-.
exact(Yajm root start Yqd Yfb YHT YkeO sharp_rows _ 40 _ o(YQS F)Env B).
Qed.
Lemma Ykgr:forall p,marked_regions no_mark p=[].
Proof.
fix IH 1;intro p;destruct p as[|y sh e p|vk y e|y op es|d e|d e|d e|p1 p2|e p1 p2|e p| | |kind f args|y sh f args p|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];cbn[marked_regions no_mark];try reflexivity;try exact(IH p);try(rewrite(IH p1),(IH p2);reflexivity).
destruct kind as[[dst[[tag[key hd]]|]]|];[exact(IH hd)|reflexivity|reflexivity].
Qed.
Lemma no_regions p q n:List.In(q,n) (marked_regions no_mark p) ->False.
Proof. rewrite Ykgr;exact(fun H=>H). Qed.
Lemma Ykgs p n:Ykgo C m p=Some n ->YbF C root start p n.
Proof.
intro Q;unfold Ykgo in Q.
assert(R:forall f ps b rt n0,FLOOKUP Yi f=Some(ps,(b,rt)) ->no_rate f=Some n0 ->YbF C root start b n0)by(intros ? ? ? ? ? _ Bad;discriminate Bad).
assert(N0:forall q k,List.In(q,k) (marked_regions no_mark p) ->YbF C root start q k)by(intros q k In;destruct(no_regions _ _ _ In)).
exact(paid_quote_ok C(Yx3 m) (YaN m)no_rate no_mark root start Y8g Env R 60%nat p n N0 Q).
Qed.
Lemma Ykgt:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "set_code"))=Some(Yh guestFn_set_code).
Proof. vm_compute;reflexivity. Qed.
Lemma nonce_decl:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "increment_nonce"))=Some(Yh guestFn_increment_nonce).
Proof. vm_compute;reflexivity. Qed.
Lemma Ykgu f ps body rt n:FLOOKUP Yi f=Some(ps,(body,rt)) ->Ykgp C m f=Some n ->YbF C root start body n.
Proof.
intros D Q;unfold Ykgp in Q;destruct(bool_decide(f=strlit "set_code"))eqn:E1.
- apply bool_decide_spec in E1;subst f;pose proof Ykgt as X;rewrite D in X;cbn[option_map fst snd]in X;injection X as ->;exact(Ykgs _ _ Q).
- destruct(bool_decide(f=strlit "increment_nonce"))eqn:E2;[|discriminate Q].
apply bool_decide_spec in E2;subst f;pose proof nonce_decl as X;rewrite D in X;cbn[option_map fst snd]in X;injection X as ->;exact(Ykgs _ _ Q).
Qed.
Local Opaque paid_quote YXM YLk Yza.
Theorem Ykgv n:Ykgq C m=Some n ->YbF C root start(Yh guestFn_set_delegation)n.
Proof.
intro Q;unfold Ykgq in Q;destruct(item_rate C m)as[k|]eqn:I;[|discriminate Q].
assert(Item:YbF C root start Yza k).
{ assert(N0:forall q j,List.In(q,j) (marked_regions no_mark Yza) ->YbF C root start q j)by(intros q j In;destruct(no_regions _ _ _ In)).
unfold item_rate in I;exact(paid_quote_ok C(Yx3 m) (YaN m) (Ykgp C m)no_mark root start Y8g Env Ykgu 60%nat Yza k N0 I). }
set(l:=YF YLk+(YF YLk+k)*YjW 120)in Q.
assert(N1:forall q j,List.In(q,j) (marked_regions(loop_mark l)YXM) ->YbF C root start q j).
{ intros q j In;rewrite loop_regions in In;destruct In as[In|[]];apply pair_equal_spec in In as[<- <-];exact(Ykgn C root start k Item). }
exact(paid_quote_ok C(Yx3 m) (YaN m) (Ykgp C m) (loop_mark l)root start Y8g Env Ykgu 60%nat YXM n N1 Q).
Qed.
End Delegation.
Definition Ykgw:N:=200000000000000000000.
Definition Ykgx:N:=2656835289917417610171770.
Lemma rate_checked:Yei(Ykgq Ykgw(Ykeg Yfe))Ykgx=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque Ykgq Ykeg.
  End QHh.
Module Qka.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QQ.
Import SourceSemantics.
Import QaO Qap QaA.
Import string.
Import mlstring.
Import Ast.
Import Qap QaA QT.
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
Import QN QT QY.
Open Scope N_scope.
Import QQ Qap QaA QbQ FrameIterationWork QY QJ QbY.
Import QaN QmH QdW Qfc Qii Qf5 QnI QdJL Qln Qny QkB QcN QcO Qgr.
Import list.
Import finite_map.
Import SourceSemantics.
Import Qc6 QcL Qwz.
Open Scope N_scope.
Import QbY QdKm QiW QHh QEU QDX.
Import Qrb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
  Section From.
Context {F:Type}(C:N).
Definition Ykgy R(s:state 64 F)p b:=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YF p s=Some k ->k+owed C r t<=b+C*R/\(resumes r=true ->has_heap t).
Lemma Ykgz R key sh f args q(s:state 64 F)a b:mapped s ->has_heap s ->room s<=R -> (forall body ls rt,entry_call s f args body ls rt ->floor_ok body=true/\ forall r t k,evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->source_work YF body(set_locals ls(dec_clock s))=Some k ->k<=a) -> (forall body ls rt v z,entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->shape_of v=sh ->shape_of v=rt ->mapped z ->has_heap z ->room z<=room s ->Ykgy R(set_var key v(set_locals(locals s)z))q b) ->Ykgy R s(DecCall key sh f args q)(YF(DecCall key sh f args q)+(a+b)).
Proof.
intros M H LR P Q r t k E good W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(P _ _ _ En)as(Fl&Bd).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaD YF body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Bd _ _ _ eq_refl Good J)as X.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
assert(Y:resumes o=true ->room z<=room s/\has_heap z)by exact(YeC body _ z o Fl(M:mapped(set_locals ls(dec_clock s)))H B).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;split;[cbn[owed resumes];try change(room(empty_locals z))with(room z);try(pose proof(proj1(Y eq_refl)));nia|try discriminate;intros _;exact(proj2(Y eq_refl))]].
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaD YF q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;destruct(Q body ls rt v z En B ltac:(congruence)ltac:(congruence)Mz(proj2(Y eq_refl)) (proj1(Y eq_refl))o2 y h Qe)as(X2&Y2); [injection E as<- _;exact good|exact Hw|]end.
injection E as<- <-;injection W as<-;split;[lazymatch goal with|-context[owed C o2 ?w]=>change(owed C o2 w)with(owed C o2 y)end;nia|exact Y2].
Qed.
Lemma Ykh0 R(s:state 64 F)p n b c:mapped s ->has_heap s ->floor_ok p=true ->room s+c<=R -> (forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YF p s=Some k ->k<=n) ->n<=b+c*C ->Ykgy R s p b.
Proof.
intros M H Fl LR P Le r t k E good W;pose proof(P r t k E good W)as X.
split;[|intro G;exact(proj2(YeC p s t r Fl M H E G))].
unfold owed;destruct(resumes r)eqn:G;[pose proof(proj1(YeC p s t r Fl M H E G));nia|nia].
Qed.
Lemma Ykh1 R(s:state 64 F)g e q w v:has_heap s ->room s<=R ->eval s g=Some(ValWord w) ->w<>n2w 0 ->eval s e=Some v ->size_of_sh_with_ctxt(structs s)(shape_of v)<=?32=true ->Ykgy R s(Seq(If g(panLang.Return e)(@panLang.Skip 64))q)(YF(Seq(If g(panLang.Return e)(@panLang.Skip 64))q)+(YF(If g(panLang.Return e)(@panLang.Skip 64))+YF(panLang.Return e:prog 64))).
Proof.
intros H LR G Nz Ev Sz r t k E _ W.
assert(B:evaluate(If g(panLang.Return e)(@panLang.Skip 64),s)=(Some(panSem.Return v),empty_locals s)).
{ rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;cbv beta iota delta[ValWord];match goal with|-context[negb ?b]=>destruct b eqn:Z end;[apply bool_decide_spec in Z;contradiction|cbn[negb];rewrite evaluate_eqn;cbn[evaluate_body];rewrite Ev,Sz;reflexivity]. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,B in E;injection E as<- <-.
rewrite YaW in W;cbn[work_layer]in W;rewrite B,G in W;cbv beta iota delta[ValWord]in W;match type of W with context[negb ?b]=>destruct b eqn:Z end;[apply bool_decide_spec in Z;contradiction|].
split;[|intros _;exact H].
change(owed C(Some(panSem.Return v))(empty_locals s))with(C*room s);cbn[negb YiW option_map]in W.
assert(X:forall a b:N,Some a=Some b ->a=b)by(intros ? ? [=];assumption);apply X in W;clear X;nia.
Qed.
End From.
Definition YYG:=Yh guestFn_ws_get_storage.
Definition read_rest:=match YYG with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition read_same:=match read_rest with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition read_tail:=match read_same with Seq _ q=>q|_=>panLang.Skip end.
Section Read.
Context {F:Type}(root:prog 64)(start:state 64 F)(C:N).
Theorem read_paid a n m b:Yb0 root start(Yh guestFn_ws_storage_root_of)a ->Yb0 root start(Yh guestFn_memeq)n ->Yb0 root start read_rest m ->m<=b+56*C ->YF read_rest+(n+100)<=b ->YbF C root start YYG(YF YYG+(a+b)).
Proof.
intros A N0 Rest Le Small s Re M H.
change(Ykgy C(room s)s(DecCall(strlit "root")One(strlit "ws_storage_root_of")[Var Local(strlit "addr")]read_rest)(YF YYG+(a+b))).
refine(Ykgz C(room s)_ _ _ _ _ s a b M H(N.le_refl _)_ _).
{ intros body ls rt En;pose proof(YxX _ _ _ _ _ _ _ M En root_code)as ->.
split;[vm_compute;reflexivity|intros r t k E good W;exact(A _ r t k(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ _ _ _ _ En))M E good W)]. }
intros body ls rt v z En B S1 S2 Mz Hz Rz;pose proof(YxX _ _ _ _ _ _ _ M En root_code)as ->.
pose proof(reached_child _ _ _ _ _ _ Re(continuation_run _ _ _ _ _ _ _ _ _ _ _ En B S1 S2):reached root start read_rest _)as Ru.
set(u:=set_var(strlit "root")v(set_locals(locals s)z))in*.
assert(Mu:mapped u)by exact Mz;assert(Hu:has_heap u)by exact Hz;change(room z)with(room u)in Rz.
destruct(root_keeps(set_locals ls(dec_clock s))z v M H B)as[Em|Kept].
2:{ change(room z)with(room u)in Kept;change(room(set_locals ls(dec_clock s)))with(room s)in Kept.
refine(Ykh0 C(room s)u read_rest m b 56 Mu Hu _ Kept _ Le);[vm_compute;reflexivity|intros r t k E good W;exact(Rest u r t k Ru Mu E good W)]. }
assert(Vr:FLOOKUP(locals u)(strlit "root")=Some v)by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]).
change(FLOOKUP(globals u)(strlit "empty_trie_root")=Some v)in Em.
assert(V:exists w,v=ValWord w)by(destruct v as[[w]| |];try discriminate S1;exists w;reflexivity);destruct V as(w& ->).
assert(Args:forall vs,extra.OPT_MMAP(eval u)[Var Local(strlit "root");Var Global(strlit "empty_trie_root");panLang.Const(n2w 32)]=Some vs ->vs=[ValWord w;ValWord w;ValWord(n2w 32)]).
{ intros vs X;cbn[extra.OPT_MMAP eval]in X;rewrite Vr,Em in X;now injection X. }
assert(Small':b=YF read_rest+(n+(b-(YF read_rest+n))))by lia;rewrite Small'.
change(Ykgy C(room s)u(DecCall(strlit "eq")One(strlit "memeq")[Var Local(strlit "root");Var Global(strlit "empty_trie_root");panLang.Const(n2w 32)]read_same)(YF read_rest+(n+(b-(YF read_rest+n))))).
refine(Ykgz C(room s)_ _ _ _ _ u n _ Mu Hu Rz _ _).
{ intros body ls1 rt1 En1;pose proof(YxX _ _ _ _ _ _ _ Mu En1 YkcJ)as ->.
split;[vm_compute;reflexivity|intros r t k E good W;exact(N0 _ r t k(reached_child _ _ _ _ _ _ Ru(bound_run _ _ _ _ _ _ _ _ _ En1))Mu E good W)]. }
intros body ls1 rt1 v1 z1 En1 B1 _ _ Mz1 Hz1 Rz1;pose proof(YxX _ _ _ _ _ _ _ Mu En1 YkcJ)as ->.
assert(Pt:pointers(set_locals ls1(dec_clock u))w).
{ destruct En1 as(vs&X&L&_);apply Args in X;subst vs;unfold lookup_code in L;rewrite(proj1 Mu),QsF.YhvZ in L;destruct(_&&_)%bool in L;[|discriminate L];injection L as<- _.
split;reflexivity. }
pose proof(YkcH _ z1 w v1 Pt B1)as ->.
set(u2:=set_var(strlit "eq")(ValWord(n2w 1))(set_locals(locals u)z1)).
assert(Hu2:has_heap u2)by exact Hz1;change(room z1)with(room u2)in Rz1.
assert(G2:eval u2(Cmp NotEqual(Var Local(strlit "eq"))(panLang.Const(n2w 0)))=Some(ValWord(n2w 1))).
{ assert(Q:FLOOKUP(locals u2)(strlit "eq")=Some(ValWord(n2w 1)))by(unfold u2;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]).
cbn[eval];rewrite Q;vm_compute;reflexivity. }
assert(Nz:n2w 1<>(n2w 0:word 64)).
{ intro X;pose proof(eq_refl:w2n(n2w 1:word 64)=1)as W1;rewrite X in W1;assert(W0:w2n(n2w 0:word 64)=0)by reflexivity;rewrite W0 in W1;lia. }
set(zero:=panLang.Const(n2w 0):exp 64).
pose proof(Ykh1 C(room s)u2(Cmp NotEqual(Var Local(strlit "eq"))zero)(panLang.RStruct[zero;zero;zero;zero])read_tail(n2w 1) (panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0);ValWord(n2w 0);ValWord(n2w 0)])Hu2(N.le_trans _ _ _ Rz1 Rz)G2 Nz eq_refl eq_refl)as X.
intros r t k E good W;destruct(X r t k E good W)as(X1&X2);split;[|exact X2].
eapply N.le_trans;[exact X1|apply N.add_le_mono_r].
match goal with|-?l<=_=>assert(Lc:l<=100)by(apply N.leb_le;vm_compute;reflexivity)end;lia.
Qed.
End Read.
  Definition YSn:=fact0 "decode_witness_to_mpt" 8612008928130364014798.
Definition YrE:=Ykgj[YSn].
Definition read_flat:=(Yx3 YrE(Yh guestFn_ws_storage_root_of),YaN YrE(strlit "memeq"),Yx3 YrE read_rest).
Definition read_price C:option N:=match read_flat with(Some a,Some n,Some m)=>let b:=N.max(YF read_rest+(n+100))(m-56*C)in Some(YF YYG+(a+b))|_=>None end.
Definition pre_name:=strlit "get_pre_tx_storage".
Definition read_name:=strlit "ws_get_storage".
Definition low_rate C f:option N:=if bool_decide(f=read_name)then read_price C else None.
Definition pre_price C:option N:=paid_quote C(Yx3 YrE)(YaN YrE)(low_rate C)no_mark 60(Yh guestFn_get_pre_tx_storage).
Definition top_rate C f:option N:=if bool_decide(f=pre_name)then pre_price C else low_rate C f.
Definition start_name:=strlit "idx_start_storage".
Definition start_price C:option N:=paid_quote C(Yx3 YrE)(YaN YrE)(top_rate C)no_mark 60(Yh guestFn_idx_start_storage).
Definition full_rate C f:option N:=if bool_decide(f=start_name)then start_price C else top_rate C f.
Definition entry_rate C:option N:=paid_quote C(Yx3 YrE)(YaN YrE)(full_rate C)no_mark 60 Yh0.
Local Opaque Yqd sharp_rows Yfb paid_quote YaN YrE.
Section Entry.
Context {F:Type}(root:prog 64)(start:state 64 F)(C:N).
Hypothesis Dec:Ya9 root start YSn.
Lemma entry_env:Yik root start(YaN YrE).
Proof. exact(Ykgl root start[YSn](List.Forall_cons _ Dec(List.Forall_nil _))). Qed.
Lemma no_marked p:forall q j,List.In(q,j)(marked_regions no_mark p) ->YbF C root start q j.
Proof. intros q j In;destruct(no_regions _ _ _ In). Qed.
Lemma some_eq(a b:N):Some a=Some b ->a=b.
Proof. intros[=];assumption. Qed.
Lemma read_price_ok n:read_price C=Some n ->YbF C root start YYG n.
Proof.
intro Q;unfold read_price in Q;destruct read_flat as[[[a|] [m|]] [r|]]eqn:Fl;try discriminate Q;unfold read_flat in Fl;cbv zeta in Q;apply some_eq in Q;subst n.
apply pair_equal_spec in Fl as(Fl&Q3);apply pair_equal_spec in Fl as(Q1&Q2).
refine(read_paid root start C a m r _(Y8g root start YrE entry_env _ _ Q1)_(Y8g root start YrE entry_env _ _ Q3)_(N.le_max_l _ _));[|match goal with|-_<=N.max ?x ?y+_=>pose proof(N.le_max_r x y);generalize dependent(N.max x y);intros;lia end].
exact(entry_env _ _ _ _ _ QsF.YhvZ Q2).
Qed.
Lemma code_paid(f:string)p n:YTF f p ->YbF C root start p n ->forall ps body rt,FLOOKUP Yi(strlit f)=Some(ps,(body,rt)) ->YbF C root start body n.
Proof. intros D P ps body rt L;unfold YTF in D;rewrite L in D;cbn in D;injection D as ->;exact P. Qed.
Lemma read_code:YTF "ws_get_storage"YYG. Proof. vm_compute;reflexivity. Qed.
Lemma pre_code:YTF "get_pre_tx_storage"(Yh guestFn_get_pre_tx_storage). Proof. vm_compute;reflexivity. Qed.
Lemma start_code:YTF "idx_start_storage"(Yh guestFn_idx_start_storage). Proof. vm_compute;reflexivity. Qed.
Definition rate_valid(rate:mlstring ->option N):=forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->rate f=Some n ->YbF C root start body n.
Lemma quoted rate p n:rate_valid rate ->paid_quote C(Yx3 YrE)(YaN YrE)rate no_mark 60 p=Some n ->YbF C root start p n.
Proof. intros R Q;exact(paid_quote_ok C(Yx3 YrE)(YaN YrE)rate no_mark root start(Y8g root start YrE entry_env)entry_env R 60 p n(no_marked p)Q). Qed.
Lemma low_valid:rate_valid(low_rate C).
Proof.
intros f ps body rt n D Q;unfold low_rate in Q;destruct(bool_decide _)eqn:E;[|discriminate Q];apply bool_decide_spec in E;subst f.
exact(code_paid _ _ _ read_code(read_price_ok n Q)_ _ _ D).
Qed.
Lemma top_valid:rate_valid(top_rate C).
Proof.
intros f ps body rt n D Q;unfold top_rate in Q;destruct(bool_decide _)eqn:E;[|exact(low_valid f ps body rt n D Q)];apply bool_decide_spec in E;subst f.
exact(code_paid _ _ _ pre_code(quoted _ _ _ low_valid Q)_ _ _ D).
Qed.
Lemma full_valid:rate_valid(full_rate C).
Proof.
intros f ps body rt n D Q;unfold full_rate in Q;destruct(bool_decide _)eqn:E;[|exact(top_valid f ps body rt n D Q)];apply bool_decide_spec in E;subst f.
exact(code_paid _ _ _ start_code(quoted _ _ _ top_valid Q)_ _ _ D).
Qed.
Theorem entry_rate_ok n:entry_rate C=Some n ->YbF C root start Yh0 n.
Proof. intro Q;exact(quoted _ _ _ full_valid Q). Qed.
End Entry.
Definition Ykh2:N:=154000000000000000000.
Definition Ykh3:N:=2058489716136612.
Lemma storage_row_checked:match entry_rate Ykh2 with Some n=>n=?Ykh3|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma YiE {F} C root(start:state 64 F)q z p n:reached root start q z ->YbF C root start p n ->YbF C q z p n.
Proof. intros At P s Re M H;exact(P s(reached_trans _ _ _ _ _ _ At Re)M H). Qed.
  Theorem Ykh4:covered_starts(fun _ _ s0 k=>YbF Ykh2 QG.entry_call(set_clock k s0)Yh0 Ykh3).
Proof.
refine(Ybn _ _ _ decoder_capped);intros input ctxt s0 k D.
pose proof storage_row_checked as X;destruct(entry_rate _)as[n|]eqn:Q;[|discriminate X];apply N.eqb_eq in X;subst n.
refine(entry_rate_ok QG.entry_call(set_clock k s0)Ykh2 _ _ Q).
intros ps p sh E;change(fst YSn)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "decode_witness_to_mpt"))=Some QjT.decoder_body)by(vm_compute;reflexivity).
rewrite E in Y;cbn in Y;injection Y as ->;exact D.
Qed.
End Qka.
Module QDA.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qg1 QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QlF QAQ QaR QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QAR QBU Qyh QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QBd QyV QB5 QBM QBR QfM.
Import QzC QkB Qki Ql7 Qfc FrameIterationWork.
Import QCw.
Import QiX Qln.
Definition hot_rows:list YbU:=[(strlit "op_sstore",([],13661053299522928));(strlit "op_sload",([],5844696147918335))].
Import QcL.
Local Abbreviation dispatch:=(Yh guestFn_op_dispatch).
Lemma hot_rate_lift {F} root(start:state 64 F)p n:floor_ok p=true ->YbF witness_rate root start p n ->YbF round_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L&G).
split;[|exact G].
assert(Le:witness_rate<=round_rate)by(vm_compute;discriminate).
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(YeC p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root(start:state 64 F):Ycu witness_rate root start(QfM.Ybu hot_layers) ->List.Forall(Ycq round_rate root start)hot_rows.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj1 hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj2 hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.
Definition dispatch_price:N:=5618953139587921605401.
Lemma Ykh5:walk round_rate(known(Yb8 Yfe)sharp_rows)Yfb hot_rows 200[]dispatch=Some dispatch_price.
Proof. vm_cast_no_check(eq_refl(Some dispatch_price)). Qed.
Local Opaque walk known Yb8 Yfb.
Theorem dispatch_paid {F} root(start:state 64 F):List.Forall(Ya9 root start)Yfe ->Ycu witness_rate root start(QfM.Ybu hot_layers) ->YbF round_rate root start dispatch dispatch_price.
Proof.
intros G E s Site M H.
refine(walk_ok round_rate _ Yfb _ root start(Yi1 root start _ G) (YjR root start) (hot_valid root start E)200%nat dispatch[]_ s Ykh5 Site M H _).
intros x a v D;discriminate D.
Qed.
End QDA.
Module QdKn.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qmo QT QuM.
Import string.
Import mlstring.
Import finite_map.
Import Qjf QbX QN Qe7 QSX.
Import words.
Import Qvv QyQ Qap QJ QaR QfC Qh7 Qhh Qa3 Qa5.
Import QaI QaA QbY QQ FrameIterationWork.
Import QJy.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition paid_rounds {F} root(start:state 64 F) (Q:state 64 F->N->Prop)cheap:=forall s u n q k,reached root start Yb7 s ->mapped s ->Ymw s ->clock s<>0 ->YeY s n ->Q s q ->evaluate(YR,dec_clock s)=(None,u) ->Ymw u ->source_work YF YR(dec_clock s)=Some k ->exists q',Q u q' /\k+q'<=cheap+q.
Definition Ykh6 {F} root(start:state 64 F) (Q:state 64 F->N->Prop)last:=forall s r u q k,reached root start Yb7 s ->mapped s ->Ymw s ->clock s<>0 ->Q s q ->evaluate(YR,dec_clock s)=(r,u) ->r<>Some TimeOut ->source_work YF YR(dec_clock s)=Some k ->k<=last+q.
Lemma paid_step cheap n m q q' j h last:m<n ->j+q'<=cheap+q ->h<=4+(4+cheap)*m+last+q' ->4+(j+h)<=4+(4+cheap)*n+last+q.
Proof.
intros L A B.
assert(C:(4+cheap)*(m+1)<=(4+cheap)*n)by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l,N.mul_1_r in C;lia.
Qed.
Theorem YhwE {F} root(start:state 64 F)Q cheap last:YUF root start ->paid_rounds root start Q cheap ->Ykh6 root start Q last ->forall n q s r t k,YeY s n ->Q s q ->reached root start Yb7 s ->mapped s ->evaluate(Yb7,s)=(r,t) ->r<>Some TimeOut ->source_work YF Yb7 s=Some k ->k<=4+(4+cheap)*n+last+q.
Proof.
intros Pay Light Row n;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros q s r t k Pot Second Site M E NT W.
pose proof(YaxT s n Pot)as Positive.
destruct(classical_dec(Ymw s))as[On|Off];[|pose proof(YkfR s Off _ _ _ E NT W);lia].
pose proof On as(v&G&NZ).
unfold Yb7 in E,W;rewrite YaW in W;cbn[work_layer]in W;unfold Yan in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;rewrite G in E,W;cbn beta iota delta[ValWord]in E,W.
destruct(bool_decide(v=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
cbn[negb andb]in E,W.
destruct(clock s=?0)eqn:C.
{ assert(k<=4)by(injection W as<-;reflexivity);lia. }
apply N.eqb_neq in C.
cbn[negb andb]in W;destruct(evaluate(YR,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaD YF YR(dec_clock s))as[j J].
assert(Inside:reached root start YR(dec_clock s))by(eapply reached_child;[exact Site|eapply while_body_run;[exact G|exact NZ|exact C]]).
pose proof(Row _ _ _ _ _ Site M On C Second B nt J)as Full.
rewrite<-YaW,J in W;change(YF(While Yaq YR))with 4 in W.
assert(Least:4+cheap<=(4+cheap)*n)by(rewrite<-(N.mul_1_r(4+cheap))at 1;apply N.mul_le_mono_l;lia).
assert(Stop:4+(j+0)<=4+(4+cheap)*n+last+q)by lia.
assert(Go:(res=None \/res=Some panSem.Continue) ->forall h,source_work YF Yb7 u=Some h ->evaluate(Yb7,u)=(r,t) ->4+(j+h)<=4+(4+cheap)*n+last+q).
{ intros Way h H Rest.
assert(res=None)as ->by(destruct Way as[->| ->];[reflexivity|exfalso;exact(Y9N _ _ _ B)]).
assert(Next:reached root start Yb7 u)by(eapply reached_child;[exact Site|eapply while_next_run;[exact G|exact NZ|exact C|exact B|auto]]).
pose proof(YI _ _ _ _ B M)as Mu.
destruct(classical_dec(Ymw u))as[Active|Off].
- destruct(Pay _ _ _ Site M On C Pot B Active)as(m&Pm&Less).
destruct(Light _ _ _ _ _ Site M On C Pot Second B Active J)as(q' &Q' &Sum).
exact(paid_step _ _ _ _ _ _ _ _ Less Sum(IH m Less q' u _ _ _ Pm Q' Next Mu Rest NT H)).
- pose proof(YkfR u Off _ _ _ Rest NT H)as Idle;lia. }
destruct(YaD YF Yb7 u)as[h H].
destruct res as[res|];[destruct res|];cbn[YkU]in W;try solve[apply same_some in W;subst k;exact Stop|contradiction nt;reflexivity];change(While Yaq YR)with Yb7 in E,W;rewrite H in W;change(Some(4+(j+h))=Some k)in W;apply same_some in W;subst k;apply Go;auto.
Qed.
Definition paid_total cheap last cap room:=4+(4+cheap)*cap+last+room.
  End QdKn.
Module QtY.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qmo QT QuM.
Import string.
Import mlstring.
Import finite_map.
Import Qjf QbX QN Qe7 QSX.
Import words.
Import Qvv QyQ Qap QJ QaR QfC Qh7 QFX Qhh Qa3 Qa5.
Import QaI QaA QbY QQ FrameIterationWork QJy.
Import Qc6 QcL.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Lemma dec_at {F} C(s:state 64 F)key sh e v q n:eval s e=Some v ->Yeh C(set_var key v s)q n ->Yeh C s(Dec key sh e q) (YF(Dec key sh e q)+n).
Proof.
intros V Q r t k E Nt W;rewrite YaW in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite V in E,W.
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
rewrite<-?YaW in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaD YF q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
destruct(Q o z j B Nt J)as(P&G).
change(room(set_var key v s))with(room s)in P.
split;[change(YF(Dec key sh e q)+j+owed C o z<=YF(Dec key sh e q)+n+C*room s);lia|exact G].
Qed.
Lemma seq_at {F} C(s:state 64 F)p q a b:Yeh C s p a ->(forall u,evaluate(p,s)=(None,u) ->has_heap u ->Yeh C u q b) ->Yeh C s(Seq p q) (1+(a+b)).
Proof.
intros P Q r t k E Nt W;rewrite YaW in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaW in W;destruct(YaD YF p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(P _ _ _ L Nt J)as(X&Y);injection W as<-;split;[change(1+j+owed C(Some z)u<=1+(a+b)+C*room s);lia|exact Y].
- destruct(YaD YF q u)as[h Hw];rewrite Hw in W.
destruct(P _ _ _ L ltac:(discriminate)J)as(X&Y);cbn[owed resumes]in X.
destruct(Q u eq_refl(Y eq_refl)_ _ _ E Nt Hw)as(X2&Y2).
injection W as<-;split;[change(1+(j+h)+owed C r t<=1+(a+b)+C*room s);lia|exact Y2].
Qed.
Lemma return_at {F} C(s:state 64 F):has_heap s ->Yeh C s(panLang.Return(panLang.Const(n2w 0)))2.
Proof.
intros H r t k E Nt W;rewrite YaW in W;cbn[work_layer]in W;injection W as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
match type of E with context[if ?c then _ else _]=>destruct c end;injection E as<- <-.
- split;[change(2+C*room s<=2+C*room s);lia|intros _;exact H].
- split;[change(2+0<=2+C*room s);lia|discriminate].
Qed.
Lemma idle_loop_end {F}(s:state 64 F)r t:~Ymw s ->evaluate(Yb7,s)=(r,t) ->(r=None/\t=s) \/r=Some Error.
Proof.
intros Off E;unfold Yb7 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s Yaq)as[[[w]| |]|]eqn:G;try solve[injection E as<- _;now right].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E;[injection E as<- <-;left;auto|].
exfalso;apply Off;exists w;split;[exact G|intro H;apply(proj2(bool_decide_spec _))in H;congruence].
Qed.
Section Ledger.
Context {F:Type} (root:prog 64) (start:state 64 F) (P:state 64 F->N->Prop) (unit cheap dear rate:N).
Definition ledger_rounds:=forall s u n p k,reached root start Yb7 s ->mapped s ->Ymw s ->clock s<>0 ->YeY s n ->P s p ->has_heap s ->evaluate(YR,dec_clock s)=(None,u) ->Ymw u ->source_work YF YR(dec_clock s)=Some k ->exists p',P u p' /\((p'<=p/\k+rate*room u<=cheap+rate*room s) \/p'+unit<=p).
Hypothesis U:0<unit.
Hypothesis Steps:YUF root start.
Hypothesis Rounds:ledger_rounds.
Hypothesis Dear:YbF rate root start YR dear.
Lemma unit_paid p' p:p'+unit<=p ->dear*(p'/unit)+dear<=dear*(p/unit).
Proof using U.
intro Le;assert(A:p'/unit+1<=p/unit)by(rewrite<-(N.div_add p' 1 unit)by lia;apply N.div_le_mono;lia).
assert(B:dear*(p'/unit+1)<=dear*(p/unit))by(apply N.mul_le_mono_l;exact A).
rewrite N.mul_add_distr_l,N.mul_1_r in B;exact B.
Qed.
Lemma ledger_step n m a b j e e' o h x:m<n ->j+a+e'<=cheap+b+e ->h+o<=4+(4+cheap)*m+x+a+e' ->4+(j+h)+o<=4+(4+cheap)*n+x+b+e.
Proof using U.
intros L A B.
assert(C:(4+cheap)*(m+1)<=(4+cheap)*n)by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l,N.mul_1_r in C;lia.
Qed.
Theorem ledger_loop:forall n p s r t k,YeY s n ->P s p ->has_heap s ->reached root start Yb7 s ->mapped s ->evaluate(Yb7,s)=(r,t) ->r<>Some TimeOut ->source_work YF Yb7 s=Some k ->k+owed rate r t<=4+(4+cheap)*n+dear+dear*(p/unit)+rate*room s/\(resumes r=true ->has_heap t).
Proof using U Steps Rounds Dear.
intro n;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros p s r t k Pot Second Heap Site M E NT W.
pose proof(YaxT s n Pot)as Positive.
assert(Idle:forall x h,~Ymw x ->has_heap x ->evaluate(Yb7,x)=(r,t) ->source_work YF Yb7 x=Some h ->h+owed rate r t<=4+rate*room x/\(resumes r=true ->has_heap t)).
{ intros x h Off Hx Ex Hw;pose proof(YkfR x Off _ _ _ Ex NT Hw)as Few.
destruct(idle_loop_end x r t Off Ex)as[(-> & ->)| ->]; [change(owed rate None x)with(rate*room x);split;[lia|intros _;exact Hx]|change(owed rate(Some Error)t)with 0;split;[lia|discriminate]]. }
destruct(classical_dec(Ymw s))as[On|Off];[|destruct(Idle s k Off Heap E W)as(A&B);split;[lia|exact B]].
pose proof On as(v&G&NZ).
unfold Yb7 in E,W;rewrite YaW in W;cbn[work_layer]in W;unfold Yan in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;rewrite G in E,W;cbn beta iota delta[ValWord]in E,W.
destruct(bool_decide(v=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
cbn[negb andb]in E,W.
destruct(clock s=?0)eqn:C;[injection E as<- _;contradiction|].
apply N.eqb_neq in C.
cbn[negb andb]in W;destruct(evaluate(YR,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaD YF YR(dec_clock s))as[j J].
assert(Inside:reached root start YR(dec_clock s))by(eapply reached_child;[exact Site|eapply while_body_run;[exact G|exact NZ|exact C]]).
destruct(Dear(dec_clock s)Inside M Heap res u j B nt J)as(Full&Kept);change(room(dec_clock s))with(room s)in Full.
rewrite<-YaW,J in W;change(YF(While Yaq YR))with 4 in W.
assert(Least:4+cheap<=(4+cheap)*n)by(rewrite<-(N.mul_1_r(4+cheap))at 1;apply N.mul_le_mono_l;lia).
assert(Stop:4+(j+0)+owed rate res u<=4+(4+cheap)*n+dear+dear*(p/unit)+rate*room s)by lia.
assert(Go:(res=None \/res=Some panSem.Continue) ->forall h,source_work YF Yb7 u=Some h ->evaluate(Yb7,u)=(r,t) ->4+(j+h)+owed rate r t<=4+(4+cheap)*n+dear+dear*(p/unit)+rate*room s/\(resumes r=true ->has_heap t)).
{ intros Way h H Rest.
assert(res=None)as ->by(destruct Way as[->| ->];[reflexivity|exfalso;exact(Y9N _ _ _ B)]).
assert(Next:reached root start Yb7 u)by(eapply reached_child;[exact Site|eapply while_next_run;[exact G|exact NZ|exact C|exact B|auto]]).
pose proof(YI _ _ _ _ B M)as Mu.
pose proof(Kept eq_refl)as Hu;change(owed rate None u)with(rate*room u)in Full.
destruct(classical_dec(Ymw u))as[Active|Off].
- destruct(Steps _ _ _ Site M On C Pot B Active)as(m&Pm&Less).
destruct(Rounds _ _ _ _ _ Site M On C Pot Second Heap B Active J)as(p' &Pp&Pay).
destruct(IH m Less p' u _ _ _ Pm Pp Hu Next Mu Rest NT H)as(Sum&Ha);split;[|exact Ha].
apply(ledger_step n m(dear*(p'/unit)) (dear*(p/unit))j(rate*room s) (rate*room u) (owed rate r t)h dear Less);[|exact Sum].
destruct Pay as[(Le&K)|Le].
+assert(dear*(p'/unit)<=dear*(p/unit))by(apply N.mul_le_mono_l,N.div_le_mono;lia);lia.
+pose proof(unit_paid p' p Le);lia.
- destruct(Idle u h Off Hu Rest H)as(A&Ha);split;[lia|exact Ha]. }
destruct(YaD YF Yb7 u)as[h H].
destruct res as[res|];[destruct res|];cbn[YkU]in W;try solve[apply same_some in W;subst k;injection E as<- <-;split;[exact Stop|exact Kept]|contradiction nt;reflexivity|exfalso;exact(Y9N _ _ _ B)];change(While Yaq YR)with Yb7 in E,W;rewrite H in W;change(Some(4+(j+h))=Some k)in W;apply same_some in W;subst k;apply Go;auto.
Qed.
Definition ledger_total cap tokens:=5+(4+(4+cheap)*cap+dear+dear*(tokens/unit)).
Hypothesis SameP:forall s t n,memory t=memory s ->globals t=globals s ->P s n ->P t n.
Theorem ledger_run_frames cap tokens: (forall s,reached root start(Yh guestFn_run_frames)s ->mapped s ->exists n p,YeY s n/\n<=cap/\P s p/\p<=tokens) ->YbF rate root start(Yh guestFn_run_frames)(ledger_total cap tokens).
Proof using U Steps Rounds Dear SameP.
intros Initial s Re M Heap.
destruct(Initial s Re M)as(n&p&Pot&Hn&Pp&Hp).
assert(Low:(4+cheap)*n<=(4+cheap)*cap)by(apply N.mul_le_mono_l;exact Hn).
assert(Low2:dear*(p/unit)<=dear*(tokens/unit))by(apply N.mul_le_mono_l,N.div_le_mono;lia).
replace(ledger_total cap tokens)with(2+(1+((4+(4+cheap)*cap+dear+dear*(tokens/unit))+2)))by(unfold ledger_total;lia).
refine(dec_at rate s(strlit "go")One(panLang.Const(n2w 1))_(Seq Yb7(panLang.Return(panLang.Const(n2w 0))))_ eq_refl _).
refine(seq_at rate _ Yb7 _ _ 2 _(fun u _ Hu=>return_at rate u Hu)).
set(x:=set_var(strlit "go")(ValWord(n2w 1))s)in*.
assert(Rx:reached root start(Seq Yb7(panLang.Return(panLang.Const(n2w 0))))x)by(eapply reached_child;[exact Re|eapply dec_run;reflexivity]).
intros q u i L Good I.
destruct(ledger_loop n p x q u i(YKV s x n eq_refl eq_refl Pot) (SameP s x p eq_refl eq_refl Pp)Heap(reached_child _ _ _ _ _ _ Rx(seq_left_run Yb7 _ x))M L Good I)as(A&G).
split;[lia|exact G].
Qed.
End Ledger.
End QtY.
Module QMi.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qg1 QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork QbQ Qv2 Qa3 Qe7.
Import Qgr QlF QAQ QaR QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QAR QBU QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QBd QB5 QBM QBR QfM.
Import QzC QkB Qfc FrameIterationWork.
Import QCw.
Import QiX QcL QDA.
Local Opaque paid_quote YaN Yb8.
End QMi.
Module Quy.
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
Import Qbb QT QU Qao QaB QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap QaA Qa6 QuP Qbd QbY.
Import QcX Qab QbU.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qg1 QaA Qap QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork QbQ Qv2 Qa3 Qe7.
Import Qgr QlF QAQ QaR QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QAR Qc6 QBU QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QBd QB5 QBM QBR QfM.
Import QzC QkB Qki Qfc FrameIterationWork Qbe.
Import QCw.
Import QiX QcL QDA.
Import QU QaB QbU QcX QMi Qf5.
Lemma Ykh7 {F} r(s t:state 64 F)k:Ya s(strlit "done")(n2w 0) ->evaluate(Ybq,s)=(r,t) ->source_work YF Ybq s=Some k ->r=None/\ t=s/\ k=5.
Proof.
intros D E W;cbv[Ybq YR Yh guestFn_run_frames body]in E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaW in W;cbn[work_layer]in W.
lazymatch type of E with context[eval s ?g]=>assert(Off:eval s g=Some(ValWord(n2w 0)))by(cbn[eval];rewrite D;reflexivity);rewrite Off in E,W end.
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<- <-;split;[reflexivity|];split;[reflexivity|injection W as<-;reflexivity].
Qed.
Lemma Ykh8 {F} (s u:state 64 F)j:panSem.code s=Yi ->evaluate(Ye2,YaX s)=(None,u) ->source_work YF Ye2(YaX s)=Some j ->j<=28 \/Ya u(strlit "done")(n2w 0).
Proof.
intros C Select J.
destruct(YahR _ _ _ Select J)as[(_&_&L)|(pc&y&n&Pc&Call&N& -> & ->)];[left;lia|right].
assert(D:Ya y(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(YahW(Ybg(YaX s)pc)y n C Call N).
unfold Ybg,YaX;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
unfold YcU,Ya;cbn[set_locals set_var locals res_var].
repeat match goal with|- context[match ?x with Some _=>_|None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D.
Qed.
Lemma YX7 {F} C(s:state 64 F)a b n:panSem.code s=Yi ->mapped s ->has_heap s ->a+5<=n ->28+b<=n ->Yeh C(YaX s)Ye2 a -> (forall u,evaluate(Ye2,YaX s)=(None,u) ->has_heap u ->Yeh C u Ybq b) ->Yeh C(YaX s) (Seq Ye2 Ybq) (1+n).
Proof.
intros Code M H A B P Q r t k E Nt W.
rewrite YaW in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Ye2,YaX s))as[[z|]u]eqn:L;rewrite<-?YaW in W;destruct(YaD YF Ye2(YaX s))as[j J];rewrite J in W.
- injection E as<- <-;destruct(P _ _ _ L Nt J)as(X&Y);injection W as<-.
split;[change(1+j+owed C(Some z)u<=1+n+C*room(YaX s));lia|exact Y].
- destruct(YaD YF Ybq u)as[h Hw];rewrite Hw in W.
destruct(P _ _ _ L ltac:(discriminate)J)as(X&Y);cbn[owed resumes]in X.
destruct(Q u eq_refl(Y eq_refl)_ _ _ E Nt Hw)as(X2&Y2).
injection W as<-;split;[change(1+(j+h)+owed C r t<=1+n+C*room(YaX s))|exact Y2].
destruct(Ykh8 s u j Code L J)as[Small|Off].
+assert(Fl:floor_ok Ye2=true)by(vm_compute;reflexivity).
pose proof(N.mul_le_mono_l _ _ C(proj1(YeC _(YaX s)u None Fl M H L eq_refl)));lia.
+destruct(Ykh7 r u t h Off E Hw)as(-> & -> & ->);cbn[owed resumes];lia.
Qed.
Definition select_quote:=paid_quote(YaN(Yb8 Yfe)) [(dispatch_name,dispatch_price)]Ye2.
Definition select_flat:N:=5618953139587921605532.
Local Transparent Yi guestAst.
Lemma select_computed:select_quote=Some select_flat.
Proof. vm_cast_no_check(eq_refl(Some select_flat)). Qed.
Local Opaque normal_quote_using Yb8 YaN Ybq.
End Quy.
Module QdKo.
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
Import Qxk Qbgj Qzw Q5H QbjF Qat Qcw Qaa Qao QaG Qa3 Qae QbjB QEP QY Qbs Qt4 Qlf QvH Qad QHn QU Qab QZ QT QQ Qac QJ QaW Qaj QcQP QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT Qdw QQ QJ QcQQ QN QG QaT.
Import words alignment.
Import Qae QcQP QgW Qdw Qac QZ QT QU Qcw Qaa Qao QaG QQ QJ QaW QcQZ QY QN QG Qbs Qad.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QgW QdU QbO Qbb Qiq QaW Qai QN QT QJ QaN Qc4 QQ QY QaX Qae Qad Qah QG QU Qaa Qaj QgU QbX Qab Qau Qfq Qa7.
Import Qha ProtectedGlobal.
Import Qao Qac Qkd QaT QZ.
Import panSem.
Import Qat QT QU QQ Qac QJ Qab QN QaT Qad Qkd Qao QG Qai Qa7 Qaa Qau QbaB QaW QY Qah.
Import panProps.
Import QcQP QcQQ QbLn Qiq Qbgh QbXK Qbgi Qbsc Qbgj Q3W QbjB Q5H Qt4 Qat QZ QT QU Q73 QPZ Qdw Q71 QDL QW7 Qjk Qcw QAx Qaa Qao Qw5 QbR QaG QrP QpP Qm4 QQ Qkd Qbn QJ Qab Qaj QcWu QcWq Q7d QcWt QEP QcQr QcQv QN QG Qa3 Qae Qbs Qad QY Qac QjZ Qjx QuQ Qcou Qcos.
Import QgW QaW SiteTracker QbRE Qxk.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qcos Qcow.
Open Scope N_scope.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
  Definition Ykh9(off:N):Prop:=off=136.
Lemma YkhA off(child:word 64):Ykh9 off ->YH child ->w2n(child+n2w off)%w=w2n child+off.
Proof. intros ->Fr;exact(child_slot child 136 Fr ltac:(lia)). Qed.
Lemma YkhB off(child:word 64)i:Ykh9 off ->YH child ->i+8<=280 ->i<>off ->(child+n2w off)%w<>(child+n2w i)%w.
Proof. intros K Fr I Ne E;apply(f_equal w2n)in E;rewrite(YkhA off child K Fr),(child_slot child i Fr ltac:(lia))in E;lia. Qed.
Section Finish.
Variables(fin ready mid:T)(child rec message:word 64)(tail:list(word 64*word 64)).
Hypotheses(M:mapped ready)(Fr:YH child)(Chain:YaI ready child rec tail)(Geo:YjS child rec tail) (Empty:exists empty,FLOOKUP(globals ready)(strlit "evm_empty")=Some(ValWord empty))(LowRec:scratchStart<=w2n rec) (Data:Y5B ready child)(Seed:YDY ready child).
Lemma YkhC en z h last err slt:Ykh9 slt ->Yl en=Yl ready ->evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->Yl h=Yl z ->Ya h(strlit "err")err ->evaluate(Yf1B,h)=(None,last) ->Yl mid=Yl last ->memory mid(child+n2w slt)%w=memory ready(child+n2w slt)%w.
Proof using All.
intros Koff Pre Run Caught Err Handler End.
destruct Empty as(empty&Em).
pose proof Data as(bs&pl&rows&n&bo&arr&tx&log&buf&address&msg&fence&first&floor&Links&Bounds&Live&_&Ml).
pose proof Live as(_&_&_&_&_&_&_&Tables&_).
destruct(Ygjs ready en z h child err M(proj1 Chain)Pre Run Caught)as(_&Fee).
destruct(YiJA ready h child bs tx msg fence first _ Fr Fee Tables)as(_&_&Lh&Chh).
destruct(YiJH ready h child bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first floor Fr Fee Bounds Live)as(L&_).
assert(Mh:mapped h).
{ change(mapped(Yl h));rewrite Caught;apply(YI _ _ _ _ Run).
change(mapped(Yl en));rewrite Pre;exact M. }
assert(Dh:Y5B h child).
{ exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,floor.
exact(conj(Lh Links)(conj Bounds(conj L(conj Fr(Chh Ml))))). }
assert(Slot:forall x y:T,YOA x y child ->forall off,off=168 \/off=176 ->Yj y child off=Yj x child off).
{ intros x y(_&_&_&K)off O;unfold Yj;apply K;intros i I Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_&Roof&_);assert(U:scratchEnd<dimword 64)by(vm_compute;reflexivity).
cbn in I;rewrite !Yo in Eq by lia;lia. }
assert(Below:forall x y:T,YOA x y child ->Y5B x child ->forall hp,Yn x hp ->forall a,w2n a+8<=w2n hp ->memory y a=memory x a).
{ intros x y C(bs1&pl1&rows1&n1&bo1&arr1&tx1&log1&buf1&address1&msg1&fence1&first1&floor1&_&_&L1&_&_)hp Ptr a Up.
pose proof L1 as(_&_&_&_&_&_&_& (hq&_&_&_&Pq&_&Lim&_) &_).
unfold Yn in Ptr,Pq;rewrite Ptr in Pq;injection Pq as<-.
change(w2n Yy)with scratchStart in Lim;apply(Ygjr x y child Fr C);lia. }
assert(Rh:YDY h child).
{ pose proof Fee as(_&Dm&Bm&_).
exact(Yj2e ready h child Data Seed Dm Bm(Below ready h Fee Data)(Slot ready h Fee)). }
rewrite deposit_exception_shape in Handler.
destruct(YMR _ _ _ _ Handler)as(u&Restore&Tail).
pose proof(Ygjt h u Mh Restore)as Path.
destruct(YiXr h u bs pl rows n bo arr tx log buf msg fence first floor address Mh(Lh Links)Bounds L Path)as(_&High&_).
destruct Path as(e&w&Fe&W&Fw).
assert(Me:mapped e)by(change(mapped(Yl e));rewrite Fe;exact Mh).
destruct(Yf1v e w child Me(Yf1u h e child Fe Dh) (YVv h e child(f_equal(@memory _ _)Fe)(f_equal(@memaddrs _ _)Fe)(f_equal(@be _ _)Fe)Rh)W)as(Rw&_&Dw).
pose proof(YVv w u child(f_equal(@memory _ _)Fw)(f_equal(@memaddrs _ _)Fw)(f_equal(@be _ _)Fw)Rw)as Ru.
pose proof(Yf1u w u child Fw Dw)as Du.
pose proof(YI _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:YE u child)by(unfold YE;rewrite K by(cbn;tauto);rewrite Keys;exact(proj1 Chain)).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:Ya u(strlit "err")err)by(unfold Ya;rewrite(Ymr _ Y1b eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(Ygjq u last child err empty Mu Fr Au Erru Eu Tail)as(G0&_&Keep).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&B&_).
assert(Change:YOA u mid child).
{ refine(conj(eq_trans(f_equal(@globals _ _)End)G0)(conj(eq_trans(f_equal(@memaddrs _ _)End)D) (conj(eq_trans(f_equal(@be _ _)End)B)_))).
intros a A;rewrite(f_equal(@memory _ _)End:memory mid=memory last);exact(Keep a A). }
apply(proj1(Ygjz ready h u mid child Fee High Change)).
- rewrite(YkhA slt child Koff Fr);destruct Fr as(Lf&_);lia.
- intros i I;apply(YkhB slt child i Koff Fr);unfold Ykh9 in Koff;cbn in I;lia.
Qed.
End Finish.
Theorem YkhD input ctxt s0 k cut slt:Ykh9 slt ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->Yj3B start cut ->forall fin ready mid child rec,reached QG.entry_call start Qcw.finish_body fin ->YE fin child ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->reached Qcw.finish_body fin YcA ready ->Yl ready=Yl fin ->Ya ready(strlit "child")child ->Ya ready(strlit "kind")(n2w 2) ->Yj ready child 160=panSem.Word(n2w 0) ->YDY ready child ->evaluate(YcA,ready)=(None,mid) ->cut<=clock mid ->memory mid(child+n2w slt)%w=memory ready(child+n2w slt)%w.
Proof.
intros Koff D start U P Need fin ready mid child rec Fin Active Cur Stage Frame Ch Kind Clean Seed Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Fin)as Mf.
pose proof(path_mapped _ _ _ _ Mf Stage)as Mr.
pose proof(f_equal(@memory 64 _)Frame:memory ready=memory fin)as MemR.
destruct(Yj fin rec 16)as[kd]eqn:G16;destruct(Yj fin rec 40)as[message]eqn:G40.
destruct(QwA.Yiej fin ready rec kd message Cur G16 G40(QAZ.YieL fin ready _(proj1 Mf)Stage(proj2(proj2 QAZ.YieM))))as(Kd&Msg).
unfold Ya in Kd,Kind;rewrite Kd in Kind;injection Kind as ->.
destruct(Need fin ready mid child rec Fin Active Cur G16 ltac:(unfold Yj in Clean|-*;rewrite<-MemR;exact Clean)Stage Frame Ch Kd Run Time)as(LowRec&Data& (tail&Chain&Geo) & (empty&Empty)).
pose proof(Yj35 fin ready child rec Frame Data)as Dl.
pose proof(Yj34 ready child rec Dl)as Dr.
assert(Eq:Yx ready=Yx fin)by(change(Yx(Yl ready)=Yx(Yl fin));now rewrite Frame).
pose proof(proj1(Ys5 fin ready child rec tail Eq Chain))as Cr.
assert(Er:exists empty,FLOOKUP(globals ready)(strlit "evm_empty")=Some(ValWord empty))by(exists empty;rewrite(f_equal snd Eq:globals ready=globals fin);exact Empty).
pose proof(proj1 Geo)as Fr.
assert(Ord:w2n rec+104<=w2n child)by(destruct Geo as(_&Gap&_);lia).
destruct(Ygk1 YcA ready ready mid child message(reached_root _ _)(proj1 Mr)Kd Ch Msg Clean Run)as(d&done&Site&C&N&Same& [(rv&Body&End)|(err&h&last&Body&_&Err&H&Handler&End)]).
2:exact(YkhC fin ready mid child rec message tail Mr Fr Cr Geo Er LowRec Dr Seed d done h last err slt Koff Same Body H Err Handler End).
pose proof(YaP _ _ _ _ Site)as T0;rewrite Run,Body in T0;cbn[snd]in T0.
pose proof Dl as(bs&pl&rows&n&bo&arr&tx&log&buf&address&msg&fence&first&floor&Links&Bounds&Live&_&Ml& (sp&Sp&Le) &Saved).
pose proof Live as(_&_&_&_&_&_&_&Tables&_).
pose proof Tables as(hp&_&_&_&Ptr&_&Cap&_).
destruct(Yj3A d done ready mid child message hp rv Fr Mr(proj1 Cr)Ptr Cap C N Same Body End)as(c&x&y&rx&len&key&At&Debit&Mc&Mx&Fee&Code&Len&Addr&Cell&Heap&Gl&High&Pub&MG&Dm&B).
pose proof(YaP _ _ _ _ At)as T1;rewrite Body,Pub in T1;cbn[snd]in T1.
pose proof(YZq ready c x child _ _ Fr Fee Heap)as Step.
destruct(YgpL ready c x child _ Fee Gl High)as(Safe&W).
destruct(YgpK ready x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _ _ Step Tables)as(Pass&_&_).
assert(Slot:forall off,off=160 \/off=168 \/off=176 ->Yj x child off=Yj ready child off).
{ intros off O;unfold Yj;apply W.
all:destruct Fr as(L&Roof&_);assert(Us:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite Yo by lia;lia.
- intros i I Eq0;apply(f_equal w2n)in Eq0;cbn in I;rewrite !Yo in Eq0 by lia;lia. }
assert(Low:forall h,Yn ready h ->forall a,w2n a+8<=w2n h ->memory x a=memory ready a).
{ intros h Ph a Up;unfold Yn in Ph,Ptr;rewrite Ptr in Ph;injection Ph as<-;exact(table_older_words _ _ _ _ Step a Up). }
assert(Rx:YDY x child).
{ exact(Yj2e ready x child Dr Seed(table_memory_domain _ _ _ _ Step)(table_byte_order _ _ _ _ Step)Low(fun off O=>Slot off(or_intror O))). }
assert(KeyG:forall q,q<>strlit "heap_ptr" ->FLOOKUP(globals x)q=FLOOKUP(globals ready)q).
{ intros q Ne;rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;destruct(decide(strlit "heap_ptr"=q));[congruence|reflexivity]. }
assert(Dx:Yj36 x child rec).
{ exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,floor.
split;[exact(Yut ready x bs tx msg fence first _ _ _ Tables Step Links)|].
split;[exact Bounds|split;[|split;[exact Fr|split;[|split]]]].
- unfold YbV in Bounds.
apply(YeXl ready x hp _ bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first Live Step).
1-3:apply KeyG;unfold journal_key;discriminate.
all:lia.
- destruct Seed as(fl&a&b&_&Rows).
exact(proj2(YfYh ready x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first child fl a b hp Tables Ptr Rows Ml(table_memory_domain _ _ _ _ Step)(table_byte_order _ _ _ _ Step)(fun q _=>Low hp Ptr q) (fun off O=>Slot off(or_intror O)))).
- exists sp;split;[rewrite KeyG by discriminate;exact Sp|exact Le].
- destruct(Saved ltac:(unfold Yj in G16|-*;rewrite MemR;exact G16)message ltac:(unfold Yj in G40|-*;rewrite MemR;exact G40))as(key' &Cell' &Up&Made).
assert(Same':Yj x message 32=Yj ready message 32).
{ unfold Yj;pose proof Fr as(L&Roof&_);assert(Us:scratchEnd<dimword 64)by(vm_compute;reflexivity).
apply W;[lia|].
intros i I Eq0;apply(f_equal w2n)in Eq0;rewrite(child_slot child i Fr)in Eq0 by(cbn in I;lia);cbn in I;lia. }
rewrite Same',Cell' in Cell;injection Cell as ->.
exists key;exact(conj Addr(or_intror(Ycf ready x bs tx msg fence first key Pass Made))). }
destruct Dx as(bs1&pl1&rows1&n1&bo1&arr1&tx1&log1&buf1&address1&msg1&fence1&first1&floor1&Links1&Bounds1&Live1&Fc1&Ml1& (sp1&Sp1&Le1) & (key1&Addr1&Rd1)).
pose proof(reached_trans _ _ _ _ _ _ Fin(reached_trans _ _ _ _ _ _ Stage(reached_trans _ _ _ _ _ _ Site At)))as Root.
destruct(Yj37 input ctxt s0 k x _ _ _ _ _ _ _ _ _ _ _ _ _ _ D Root Bounds1 Live1)as(R1&Names1&A1&A2&A3&A4).
destruct(Yj31 input ctxt s0 k(cut+1)x y bs1 pl1 rows1 n1 bo1 arr1 tx1 log1(BuilderKeyBuffer buf1)msg1 fence1 first1 child sp1 hp len key1 rx D U P Root R1 Links1 Names1 A1 A2 A3 A4 Fc1 Sp1 ltac:(lia)Code Len Addr1 Rd1 Pub ltac:(lia)Rx Ml1)as((_&HighY&_) &_&_).
destruct(HighY sp1 Sp1)as(Wy&_).
pose proof(f_equal fst MG:memory mid=memory y)as Mem.
pose proof(YkhA slt child Koff Fr)as Slot0.
rewrite Mem,Wy by lia;apply(proj1 Safe);[lia|].
intros i I;apply(YkhB slt child i Koff Fr);unfold Ykh9 in Koff;cbn in I;lia.
Qed.
End QdKo.
Module QdKp.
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
Import Qxk Qbgj Qzw QbjF Qat Qcw Qaa Qao QaG Qa3 Qbs Qt4 Qlf QvH Qad QHn QU Qab QZ QT QQ QJ QcQP QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QQ QJ QcQQ QN QaT.
Import words alignment.
Import QcQP QZ QT QU Qcw Qaa Qao QaG QQ QJ QcQZ QN Qbs Qad.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QdU QbO Qbb Qiq QN QT QJ QaN Qc4 Qav QQ QaX Qad Qaq QU Qam Qaa QaV QgU QbX Qab Qau Qfq Qa7.
Import Qha ProtectedGlobal Qag.
Import Qao QaT QZ Qaf.
Import panSem.
Import Qat QT QU QQ QJ Qab QN QaT Qad QnN Qao Qa7 Qaq Qaa Qau QbaB.
Import panProps.
Import QcQP QcQQ QbLn Qiq Qbgh QbXK Qbsc Qbgj Qt4 Qat QZ QT QU Q73 Qcw Qaa Qao QaG QQ QJ Qab QcWu QcWq Q7d QcWt QcQr QcQv QN Qa3 Qbs Qad QjZ Qcou Qcos.
Import SiteTracker QbRE Qxk.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qcos Qcow QbAW Q8Z QmX SiteTracker QcB Qav QaV Ql8 QaO QaM QZ Qam QaP QN QU Qaf QaG Qao Qaa QQ QsH Qab Qag Qcl QJ QRs Q4Y QBW QfI.
Open Scope N_scope.
  Lemma YkhE {F}(start en:state 64 F)parent child:mapped start ->YE start parent ->Ya start(strlit "child")child ->w2n child+280<=w2n parent ->YH parent ->reached Ydl start(Yh guestFn_htab_union_into)en ->exists s mid caller src,reached Ydl start(Seq Yo0 Yvg)s/\ evaluate(Yo0,s)=(None,mid) /\evaluate(Yf7Z,mid)=(None,caller) /\YE mid parent/\ Ya en(strlit "src")src/\memory en=memory caller/\Yj caller child 136=panSem.Word src.
Proof.
intros Mp Ev Kid Gap Fr R;pose proof(proj1 Mp)as Code. destruct deletion_checks as(Decl&Parents&Closed&Sites&Check&Fn).
destruct(Ygd union_header(fun _=>false)named_union Decl Parents Ydl start en(Yh guestFn_htab_union_into)Code eq_refl eq_refl R eq_refl)as(site&caller&At&Edge& [Bad|(f&args&ls&rt&Name&Here&Enter& ->)]).
{ discriminate Bad. }
unfold named_union in Name;apply bool_decide_spec in Name;subst f.
assert(Mark:Yf7V site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
pose proof(YaS _ _ Closed Ydl start site caller Code eq_refl At)as No.
cbn beta in No;rewrite Mark in No;cbn in No;apply Bool.negb_false_iff in No.
pose proof(Yc3 _ _ _ _ _ Code At No)as Found.
rewrite Sites in Found;destruct Found as[<-|[]].
destruct(Yf7d start caller Code At)as(s&mid&As&Loop&Count).
destruct(YfQA start s parent child _ Code Ev Kid(YfQC _ _ Gap Fr)As eq_refl)as(_&Gs&Ks&Cs).
pose proof(Ybf(strlit "child")Yo0 eq_refl _ _ _ Loop Logic.I)as Km.
destruct(Ybl _ _ _ _ Count)as(Lc&_).
assert(Kc:Ya caller(strlit "child")child)by(unfold Ya;rewrite Lc,Km;exact Ks).
assert(Em:YE mid parent).
{ pose proof(reached_child _ _ _ _ _ _ As(seq_right_run _ _ _ _ Loop))as Am.
exact(eq_trans(proj2(Yaj _ _(proj1 active_writer_table)_ _ _ _ Code Check Am))Ev). }
destruct Here as[_ ArgsEq];subst args. destruct Enter as(vals&Args&Lookup&_).
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(Ybb(strlit "ev")136))as[tab|]eqn:T;[|discriminate Args].
destruct(eval caller(YlK 136))as[srv|]eqn:Sr;[|discriminate Args].
injection Args as<-.
unfold lookup_code in Lookup;rewrite(YJ _ _ Code _ _ At),Fn in Lookup.
destruct(_&&_)%bool eqn:Shape in Lookup;[injection Lookup as<- <-|discriminate Lookup].
assert(W:exists src,srv=ValWord src).
{ change(YlK 136)with(panLang.Load One(increment(strlit "child")(n2w 136)))in Sr;cbn[eval]in Sr.
rewrite(QU.Ybh caller _ _(n2w 136)Kc)in Sr;cbn[mem_load mem_load_f ValWord is_wf_shape]in Sr.
lazymatch type of Sr with context[classical_dec ?q]=>destruct(classical_dec q);[|discriminate Sr]end.
destruct(memory caller(child+n2w 136)%w)as[w];exists w;injection Sr as<-;reflexivity. }
destruct W as(src& ->).
exists s,mid,caller,src;split;[exact As|split;[exact Loop|split;[exact Count|split;[exact Em|split;[reflexivity|split;[reflexivity|]]]]]].
exact(Ym0 _ _ _ _(QU.Ybh caller _ _(n2w 136)Kc)Sr).
Qed.
Definition YkhF(parent child tab a:word 64):Prop:=a=(parent+n2w 88)%w \/a=(child+n2w 136)%w \/a=(tab+n2w 24)%w.
Lemma YkhG {F}(s:state 64 F)parent prev child tab:YcC s parent prev ->YH parent ->YH child ->w2n child+280<=w2n prev ->scratchStart<=w2n tab ->w2n tab+88<=w2n child ->Yje s parent(YkhF parent child tab).
Proof.
intros(tp&keys&nodes&ord&cap&size&stride&P136&_&Order&Own&Gap&Low&Clear)Fp Fc Below T0 T1.
destruct Own as(l&data&count&vc&P88&Vec&L0&L1&C0&C1&D1&_).
exists l,data,count,vc;repeat(split;[assumption|]).
pose proof(Low l P88)as Lt.
destruct Order as(O1&O2&O3&O4&O5).
assert(Bd:forall a,YkhF parent child tab a ->scratchStart<=w2n a/\(w2n a+8<=w2n tp \/a=(parent+n2w 88)%w)).
{ pose proof Fp as(_&Up&_);change(w2n parent+280<=2965299200)in Up;assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
intros a[->|[->| ->]];rewrite ?Yo by lia;(split;[|first[right;reflexivity|left]]);destruct Fp,Fc;lia. }
pose proof Fp as(_&Up&_);change(w2n parent+280<=2965299200)in Up;assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Pp:w2n(parent+n2w 88)%w=w2n parent+88)by(rewrite Yo by lia;reflexivity).
assert(Dt:(w2n tp+88<=w2n data) \/w2n data+8*vc<=scratchStart).
{ destruct(N.lt_ge_cases(w2n data)scratchStart)as[Lo|Hi0].
- right;destruct(proj2(Clear l data vc P88(proj1 Vec)(proj2(proj2 Vec))ltac:(lia))Lo(vc-1)ltac:(lia))as((hp&_&A&Z) &_).
change(w2n Yy)with scratchStart in Z;lia.
- left;exact(proj1(Clear l data vc P88(proj1 Vec)(proj2(proj2 Vec))ltac:(lia))Hi0). }
intros a Pa[(i&I&Eq)|(A1&A2)];destruct(Bd a Pa)as(Ba&Bb).
- apply(f_equal w2n)in Eq;assert(i<=16)by(destruct I as[<-|[<-|[<-|[]]]];lia);rewrite Yo in Eq by lia.
destruct Bb as[Bb|Bb];[lia|apply(f_equal w2n)in Bb;lia].
- destruct Bb as[Bb|Bb];[|apply(f_equal w2n)in Bb];lia.
Qed.
End QdKp.
Module QdKq.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QJ Qaw QcH Qb6 Qe7 QbV QfA QcN QcO Qgr Qa3 Qdq Qfe.
Import Qbr Qa5 FrameIterationWork QaI QaR.
Import QuL Qwq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Theorem YkhH:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in Yj3I start 2).
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _ YcE YeR))).
intros input ctxt s0 k(D&Facts&Meter&_);cbv zeta;intros head At Time Open.
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as B.
destruct(Ygb(set_clock k s0)M B(Ygc _(proj1 M)Sites))as(U&P).
destruct(Ycn _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as(((_&_&Later) &Late) &_).
destruct(Late(N.le_0_l _))as((Seeds&_) &Replay).
destruct Replay as(_&_&Heads&_).
exact(Yj3U input ctxt s0 k(0+1)D U1 P1 Seeds Heads Later head At Time Open).
Qed.
End QdKq.
Module QdKr.
Import NArith Lia.
Import QD2.
Open Scope N_scope.
  Lemma YkhI cap:Yf5M cap ->cap<4194304 ->cap<=2097152.
Proof.
intros(k& ->)L;destruct(N.le_gt_cases k 19)as[Le|Gt].
- pose proof(N.pow_le_mono_r 2 k 19 ltac:(discriminate)Le)as P;change(2^19)with 524288 in P;lia.
- pose proof(N.pow_le_mono_r 2 20 k ltac:(discriminate)ltac:(lia))as P;change(2^20)with 1048576 in P;lia.
Qed.
End QdKr.
Module Q0M.
Import words.
Import lemmas.
Import asm.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QU QZ Qab QaZh QaN QaX QaP Qad Qau QaCl ProtectedGlobal QaA.
Import QN QT QQ QJ Qe7 QfA Qgr QX9.
Open Scope N_scope.
Import QN QT QQ QJ Qe7 QfA QX9 QdJ8 QdJ9 Qgr.
Open Scope N_scope.
Import QbX QdJ8 QdJA Qjf FrameIterationWork.
Import QU QQ ProtectedGlobal QaA QbY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qa7 Qau Qad QT QU QQ QN Qhi Qab QaT QJ.
Import Qeg.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qiq QZ QaP.
Import QcI Qn8 QjI.
Import QbJ QaN.
Import Qb5.
Open Scope N_scope.
Import Qwq.
Import SourceAllocation NatE.
Import QAk QD2 Q2b Qbr QiH Qgw Qad QCC.
Import Qa5 Qao FrameIterationWork QaI QaR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qv6 QcI QAH QjI QVM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition inner_limit:N:=3145727.
Lemma YkhJ {F}(s:state 64 F)hp r:YaR s hp r ->exists c,Yj s(Yq r)24=panSem.Word c/\w2n c<=inner_limit.
Proof.
intros((Base&_&_&_&_&_&_&_&pos&next&live&slots&Layout&_&_&Balance& (_&Next) &_) &_).
destruct Layout as((A1&A2&A3) &_&_&_&_&_&_&_&_& (_&Cell) &_).
exists pos;split;[exact Cell|unfold inner_limit].
change(w2n Yy)with 2952790016 in A3;change(2701131776<=w2n(Yq r))in Base.
set(c:=Yc9(table_arrays_at r))in*.
assert(Half:2*w2n pos<=c).
{ unfold Yuu in Balance;destruct(w2n pos=?0)eqn:Z;[apply N.eqb_eq in Z;rewrite Z;clear;lia|clear -Balance Next;lia]. }
clear -Base A1 A2 A3 Half;lia.
Qed.
Theorem YkhK {F}(s:state 64 F)tx hp log key outer prior addr:Ynr s tx hp log key outer prior ->Ya s(strlit "addr")addr ->YkTR s inner_limit.
Proof.
intros Dir Addr;pose proof Dir as(Ts&Slot&_&_&_&_&_&_& (Row&_&Rows&_) &Owned).
exists tx,(Yq outer),addr;split;[exact Ts|split;[exact(proj2 Slot)|split;[exact Addr|]]].
assert(Weak:YhL s(Yq outer)(n2w(Yav outer)*n2w 8)%w(YkTQ s inner_limit)).
{ refine(YeHC _ _ _ _ _ _ Owned);intros v(r&In& <- &_);exact(YkhJ s hp r(proj1(Rows r In))). }
exact(Y7Q s hp outer _ _ eq_refl Row Weak).
Qed.
Definition YkhL:N:=YkTM inner_limit.
Theorem YkhM {F}(s:state 64 F)tx hp log key outer prior addr:mapped s ->Ynr s tx hp log key outer prior ->Ya s(strlit "addr")addr ->Qb5.Ybr s YKw YkhL.
Proof. intros M Dir Addr;exact(YkTY s inner_limit M(YkhK s tx hp log key outer prior addr Dir Addr)eq_refl). Qed.
Import QdKr.
  Definition YkhN:N:=1048576.
Lemma YkhO {F}(s:state 64 F)ev tab keys nodes ord cap size stride:YnC s tab keys nodes ord cap size stride ->YsN tab keys nodes ord ev stride cap ->w2n ev<=2965299200 ->exists count,Yj s tab 24=panSem.Word count/\w2n count<=YkhN.
Proof.
intros(ks&ns&od&pos&next&root&tag&c& (_&_&Lay&_) &_&_&Shape&Next&Capacity&_&_&_&_&Sizes&_&_&_&Place)Order Top.
destruct Lay as(_&_&_&Wide&_&_&_&_&_&_& (_&Cell) &_).
exists pos;split;[exact Cell|unfold YkhN].
assert(Half:2*w2n pos<=c)by(clear -Shape Next;destruct Shape as[(_&_&Z)|(_&E)];[rewrite Z;lia|rewrite<-E;exact Next]).
assert(S20:20<=stride)by(clear -Sizes Wide;destruct Sizes as[-> | ->];lia).
assert(Mul:(c+1)*20<=(c+1)*stride)by(apply N.mul_le_mono_l;exact S20).
enough(Low:c<4194304)by(pose proof(YkhI c Capacity Low);lia).
destruct Place as[(-> & -> & -> & -> &Low&_)|(Src&KN&NO& (h&_&Up&Hi))].
- destruct Order as(O1&O2&O3&O4&O5);change(2952790016<=w2n ord)in O1;lia.
- change(w2n Yy)with 2952790016 in Hi;change(2701131776<=w2n ks)in Src;clear -Src Mul KN NO Up Hi;lia.
Qed.
End Q0M.
Module QHl.
Import Qbl1 QcVO QcVQ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjn Qbkw Qbl0 QdU Qat QZ QT QT4 QbMP QU Qvk QaE QQ Qa9 Qac QJ Qab Qaj QY QN QG Qay QbMU Qbx QaT QBK Qni Ql9.
Open Scope N_scope.
Import QHZ QY9.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbf QZY Qjn QbZL QgW QEF QbfH QdU QFt QFw QZ QT QHn QbMQ QU Qvk QaE QQ Qa9 Qac QE4 QJ Qeq Qab Qaj QbMW QbMV QaL QN8 QN Qau QG Qay Qbx QaT Qae QdS QkR Qa0 QEJ QBK Qni Ql9 Qbkv.
Open Scope N_scope.
Import QcK QaU Qaq QW5 Qcxl Qra Qbl1 Qat QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst arithmetic_reader.
  Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YkhP(start en:S)bs pl rows n bo arr tx log buf address msg fence first lo L ws item kb ca:let builder:=BuilderKeyBuffer buf in let floor:=first in let kbuf:=n2w 0:word 64 in let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in let Rows:=fun x:S=>YbK x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in let Cache:=fun x:S=>YbQ x ws item kb bs pl rows n bo arr tx log builder msg fence first in mapped start ->reached QG.entry_call start commit en ->88<=w2n log ->88<=w2n ws ->w2n ws+40<=w2n bs ->YsA log L item ->w2n(YD bs)+64<=w2n log ->Rows en ->Cache en ->mapped en ->R en ->Yb1 en bs tx ->Yb6 en tx -> (forall spec,List.In spec tx_rows ->Ygq en tx spec) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->Ya en(strlit "addr")ca ->(YcL bs ca \/Yh9 en bs tx msg fence first ca) ->forall e,reached commit en clear_storage e ->Rows e.
Proof.
intros builder floor kbuf R Rows Cache M At Low Base Span Gap HighKey R0 C0 Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK.
pose proof(proj1 Map)as Code.
set(P:=fun st:S=>R st/\Yb1 st bs tx/\Yb6 st tx/\ (forall spec,List.In spec tx_rows ->Ygq st tx spec) /\ (YcL bs ca \/Yh9 st bs tx msg fence first ca) /\Rows st/\Cache st).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked&Read&Ru&Cu);split.
- exact(Yzr u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YFt u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(Yh7 u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*split.
{ intros spec Member;exact(YCm u v tx spec Data Dom Byte(Linked spec Member)). }
split.
{ destruct Read as[K|K];[now left|right].
refine(YoM u v _ _ _ _ _ _ _ K).
intros X H;exact(proj1(proj2(Yuh u v bs tx msg fence first Data Dom Byte)X H)). }
assert(G:globals v=globals u)by exact(f_equal snd Data).
assert(E:memory v=memory u)by exact(f_equal fst Data).
split.
{ pose proof Ru as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
refine(Yxr u v hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Ru _ _ Before After).
- constructor;[exact H|unfold Yn;rewrite G;exact H|exact A|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|exact Dom|exact Byte|].
intros;now rewrite E.
- intros;now rewrite G. }
refine(YyK ws item kb bs pl rows n bo arr tx log builder msg fence first u v _ _ Dom Byte _ Cu).
all:intros;first[now rewrite G|now rewrite E]. }
assert(Leaves:forall a f xs x b ls rt o v,Y68 f=true ->reached commit en a x ->YN a f xs ->QJ.entry_call x f xs b ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(b,call)=(o,v) ->Yah o ->0<=clock v ->P call ->P v).
{ intros a f xs x body ls rt o v Check Ax Here Enter u Eval0 Flow _ Inv.
pose proof(YbI _ en a x _ xs body ls rt Ax Here Enter)as Visit.
pose proof(proj1(path_mapped _ _ _ _ Map Ax))as Cx.
pose proof Inv as(Tables&Indexes&Ordered&Linked&Read&Ru&Cu).
pose proof(Ynz en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|do 3 right;left;reflexivity]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbN)))by(rewrite Bind;[exact Cap|do 4 right;left;reflexivity]).
unfold Y68 in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f.
pose proof(Qch.entry_body _ _ _ _ _ _ Cx Enter)as Id;change(body=jset)in Id;subst body;destruct(YjON(jset)u v o ltac:(vm_compute;reflexivity)(path_mapped _ _ _ _ Map Visit)Eval0 Flow)as(value& ->);rename Eval0 into Eval.
destruct(Ygs8 start en u v value bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb ca M Before Low After At Addr Visit Eval Ordered Read Ru Base Span Cu Gap)as(Rv&Cv&_).
destruct Read as[Sep|Created].
+assert(Supported:forall z hp row key,Ya u(strlit "key")key ->reached jset u(Yh guestFn_htab_set)z ->Yn z hp ->Yj z tx 16=Word(Yq row) ->Ybj z hp row ->Ya z(strlit "key")key ->Yav row=20 ->w2n tx+72<=w2n(Yq row) ->YOB z hp row key).
{ intros z hp row key Arg _ _ _ _ _ Width Lower.
pose proof(Yyw en u ca Code Addr Visit)as Exact.
change(FLOOKUP(locals u)(strlit "key")=Some(ValWord ca))in Exact.
assert(key=ca)by(unfold Ya in Arg;rewrite Exact in Arg;now injection Arg).
subst key;left;rewrite Width;destruct Sep as[Small|High];[left;left;lia|right;exact High]. }
destruct(YfsT en u v bs pl rows n bo arr tx log builder msg fence first value Map Tables Indexes Ordered Linked Before After J C Visit Supported Eval)as(New&NewIndexes&NewOrder&NewLinks&_).
exact(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(conj(or_introl Sep)(conj Rv Cv)))))).
+destruct(YgsK en u v bs pl rows n bo arr tx log builder msg fence first value ca Map Tables Indexes Ordered Linked Before After J C Visit Addr Created Eval)as(New&NewIndexes&NewOrder&NewLinks&Own&_).
exact(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(conj(or_intror(YoM u v _ _ _ _ _ _ Own Created))(conj Rv Cv)))))).
- apply bool_decide_spec in Destroy;subst f.
pose proof(Qch.entry_body _ _ _ _ _ _ Cx Enter)as Id;change(body=clear_storage)in Id;subst body;destruct(YjON(clear_storage)u v o ltac:(vm_compute;reflexivity)(path_mapped _ _ _ _ Map Visit)Eval0 Flow)as(value& ->);rename Eval0 into Eval.
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)))by(rewrite Bind;[exact Key|do 2 right;left;reflexivity]).
destruct(Y6g u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
pose proof(YgsU bs pl rows n bo arr tx log buf address msg fence first lo start u v value L ws item kb M(reached_trans _ _ _ _ _ _ At Visit)Base Span Gap Order HighKey After(conj Tables(conj Indexes(conj Ordered Linked)))K Ru Cu Eval)as Layout.
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split;[|exact Layout].
destruct Read as[Sep|Created];[now left|right].
refine(YoM u v _ _ _ _ _ _ _ Created).
intros X H;exact(proj1(proj2(YgSL u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)X H)). }
intros e To.
assert(Pe:P en)by exact(conj Ready(conj Reads(conj Floor(conj Links(conj CK(conj R0 C0)))))).
destruct(YjNh Yy5 YjNo YjNp commit en P 0(fun _=>false)Y68 Map(fun u v _=>Same u v) (fun a x r z Bad=>ltac:(discriminate))Leaves 4 clear_storage e ltac:(vm_compute;reflexivity)commit_tree_checked Pe To ltac:(apply N.le_0_l)ltac:(vm_compute;reflexivity))as[Done|[(a&x&Bad&_)|(a&x&f&xs&b&ls&rt&Leaf&Ax&Here&Enter&_&Px&In)]];[exact(proj1(proj2(proj2(proj2(proj2(proj2 Done)))))) |discriminate Bad|].
pose proof(proj1(path_mapped _ _ _ _ Map Ax))as Cx.
unfold Y68 in Leaf;apply orb_true_iff in Leaf as[Leaf|Leaf];apply bool_decide_spec in Leaf;subst f.
- pose proof(Qch.entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=jset)in Id;subst b.
destruct(YjOL(set_locals ls(dec_clock x))clear_storage e Cx In ltac:(vm_compute;reflexivity))as(_& ->).
exact(proj1(proj2(proj2(proj2(proj2(proj2 Px)))))).
- pose proof(Qch.entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=clear_storage)in Id;subst b.
destruct(YjOM(set_locals ls(dec_clock x))clear_storage e Cx In ltac:(vm_compute;reflexivity))as(_& ->).
exact(proj1(proj2(proj2(proj2(proj2(proj2 Px)))))).
Qed.
End QHl.
Module QhM.
Import words.
Import lemmas.
Import asm.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qaf QU Qab QaZh QaN QaX QaE QaP Qau Qav Qaq QaCl ProtectedGlobal QaA Qac.
Import QN QT QG QQ QJ Qe7 QfA Qgr.
Open Scope N_scope.
Import QN QT QG QQ QJ Qe7 QfA QdJ8 QdJ9 Qgr.
Open Scope N_scope.
Import QbX QdJ8 QdJA Qjf FrameIterationWork QG.
Import QU QQ QaE ProtectedGlobal QaA QbY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qa7 Qau QT QU QQ QN Qhi Qab QaT Qaq QJ Qaf.
Import Qeg QEc.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qiq QaE QaP.
Import Qac.
Import Qav QG QbJ QaN.
Import Qb5.
Open Scope N_scope.
Import Qwq.
Import SourceAllocation NatE.
Import QAk QD2 Q2b Qbr QiH Qgw.
Import Qa5 Qao FrameIterationWork QaI QaR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QJ Qav Qaq QcK QW5 Qra Qvk Q0M QVM QT QN Qaf QQ.
Import Ast.
Import extra.
Import finite_map alist.
Import Qbl1 QcVO QcVQ Qjn Qbkw Qbl0 QdU Qat QT QT4 QbMP QU Qvk QaE QQ Qa9 Qac QJ Qab QN Qdm QG Qay QbMU Qbx QaT QBK Qni Ql9 Qbw QHl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Section Through.
Variable names:list funname.
Variable mark:prog 64->bool.
Variable allow:funname->bool.
Definition named f:=existsb(fun g=>bool_decide(f=g))names.
Definition YtM(it:funname*(list(varname*shape)*(prog 64*shape))):bool:=named(fst it) ||YaG mark allow it.
Hypothesis closed:forallb YtM(functions guestAst)=true.
Lemma YkhQ f ps b sh:FLOOKUP Yi f=Some(ps,(b,sh)) ->allow f=true ->named f=true \/excludes_site mark allow b=true.
Proof.
assert(X:forall fs,forallb YtM fs=true ->FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(b,sh)) ->allow f=true ->named f=true \/excludes_site mark allow b=true).
{ intros fs All D A;rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[v|]eqn:H;[|discriminate];injection D as ->.
apply ALOOKUP_In in H;apply List.in_rev in H;pose proof(proj1(forallb_forall _ _)All _ H)as K.
unfold YtM,YaG in K;cbn[fst snd]in K;rewrite A in K;cbn[negb orb]in K;apply orb_true_iff in K;exact K. }
exact(X _ closed).
Qed.
Theorem YoH {F} root(s:state 64 F)q u:code s=Yi ->excludes_site mark allow root=true ->reached root s q u ->mark q=true ->exists f c x args b ls rt,named f=true/\reached root s c x/\YN c f args/\QJ.entry_call x f args b ls rt/\ reached b(set_locals ls(dec_clock x))q u.
Proof.
intros C Ok At Want.
assert(Or:excludes_site mark allow q=true \/exists f c x args b ls rt,named f=true/\reached root s c x/\YN c f args/\QJ.entry_call x f args b ls rt/\ reached b(set_locals ls(dec_clock x))q u).
{ clear Want;induction At as[|p v q u At IH Edge];[now left|].
destruct IH as[Ex|(f&c&x&args&b&ls&rt&N&Ac&Here&En&In)].
2:{ right;exists f,c,x,args,b,ls,rt;repeat split;auto;exact(reached_child _ _ _ _ _ _ In Edge). }
assert(Call:forall f args b ls rt,YN p f args ->QJ.entry_call v f args b ls rt ->allow f=true ->q=b ->u=set_locals ls(dec_clock v) ->excludes_site mark allow q=true \/exists f c x args b ls rt,named f=true/\reached root s c x/\YN c f args/\QJ.entry_call x f args b ls rt/\ reached b(set_locals ls(dec_clock x))q u).
{ intros f args b ls rt Here En A -> ->;pose proof En as(vs&_&L&_);unfold lookup_code in L;rewrite(YJ _ _ C _ _ At)in L.
destruct(FLOOKUP Yi f)as[[ps[body sh]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
destruct(YkhQ f ps body sh D A)as[N|X];[right|left;exact X].
exists f,p,v,args,body,ls,rt;repeat split;auto;apply reached_root. }
destruct Edge;try solve[left;exact Ex];cbn[excludes_site]in Ex.
all:try solve[left;repeat match goal with H:(_&&_)%bool=true|-_=>apply andb_true_iff in H as[? ?]end;first[assumption|destruct(negb _);assumption]].
all:try solve[left;repeat(apply andb_true_iff in Ex as[? Ex]);assumption].
all:try solve[left;apply andb_true_iff in Ex as[_ Ex];apply andb_true_iff in Ex as[? ?];first[assumption|destruct(negb _);assumption]].
- refine(Call f args _ ls rt(conj eq_refl eq_refl)ltac:(eassumption)_ eq_refl eq_refl).
apply andb_true_iff in Ex as[_ Q];destruct kind as[[dst[[tag[k h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto.
- refine(Call f args _ ls rt(conj eq_refl eq_refl)ltac:(eassumption)_ eq_refl eq_refl).
apply andb_true_iff in Ex as[_ Q];apply andb_true_iff in Q;tauto. }
destruct Or as[Ex|X];[exfalso|exact X].
destruct q;cbn[excludes_site]in Ex;apply andb_true_iff in Ex as[Q _];rewrite Want in Q;discriminate Q.
Qed.
End Through.
  Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Definition Yll(p:prog 64):bool:=Ylo p(Yh guestFn_destroy_storage).
Definition cheap_destroys {F}(root:prog 64)(s:state 64 F):=forall e,reached root s clear_storage e ->Qb5.Ybr e YKw YkhL.
Theorem cheap_through {F} names allow root(s:state 64 F):forallb(YtM names Yll allow)(functions guestAst)=true ->excludes_site Yll allow root=true ->code s=Yi -> (forall f c x args b ls rt,named names f=true ->reached root s c x ->YN c f args ->QJ.entry_call x f args b ls rt ->cheap_destroys b(set_locals ls(dec_clock x))) ->cheap_destroys root s.
Proof.
intros Closed Ok C All e At.
destruct(YoH names Yll allow Closed root s clear_storage e C Ok At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&Ac&Here&En&In).
exact(All f c x args b ls rt N Ac Here En e In).
Qed.
Lemma YkhR {F}(x:state 64 F)args b ls rt:code x=Yi ->QJ.entry_call x(strlit "destroy_storage")args b ls rt ->b=clear_storage/\exists a,Ya(set_locals ls(dec_clock x))(strlit "addr")a.
Proof.
intros C(vs&_&Look&_).
rewrite C in Look.
destruct(Yd8(strlit "destroy_storage")(strlit "addr")vs b ls rt clear_storage One ltac:(vm_compute;reflexivity)Look)as(a&_&A& ->).
split;[reflexivity|exists a;exact A].
Qed.
Definition YkhS:=Eval vm_compute in Yob(Yh guestFn_modify_state_commit).
Lemma YkhT {F}(s:state 64 F)e:code s=Yi ->reached(Yh guestFn_modify_state_commit)s clear_storage e ->exists a,Ya e(strlit "addr")a.
Proof.
intros C At.
destruct(YoH[strlit "destroy_storage"]Yll(in_list YkhS)ltac:(vm_compute;reflexivity)(Yh guestFn_modify_state_commit)s clear_storage e C ltac:(vm_compute;reflexivity)At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&Ac&Here&En&In).
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(YJ _ _ C _ _ Ac)as Cx.
destruct(YkhR x args b ls rt Cx En)as(-> &a&A).
destruct(YjOM(set_locals ls(dec_clock x))clear_storage e Cx In ltac:(vm_compute;reflexivity))as(_& ->).
exists a;exact A.
Qed.
Theorem YkhU {F}(e:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L a:mapped e ->YbK e bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->Ya e(strlit "addr")a ->Qb5.Ybr e YKw YkhL.
Proof.
intros M(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_)A.
exact(YkhM e tx hp log kbuf outer registry a M Dir A).
Qed.
Theorem commit_cheap_destroys(start en:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo L ws item kb ca:let builder:=BuilderKeyBuffer buf in mapped start ->reached QG.entry_call start(Yh guestFn_modify_state_commit)en ->88<=w2n ws ->w2n ws+40<=w2n bs ->YsA log L item ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ybw en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->YbK en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->YbQ en ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")ca ->(YcL bs ca \/Yh9 en bs tx msg fence first ca) ->cheap_destroys(Yh guestFn_modify_state_commit)en.
Proof.
intros builder M At Base Span Gap Order High After(RM&Index&Floor&All)Key Ru Cu Arg Read e To.
pose proof Ru as(_& (_&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
pose proof Dir as(_&_&_&_&_&_&J&Cap&_).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YkhT en e(proj1 Me)To)as(a&A).
refine(YkhU e bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L a(path_mapped _ _ _ _ Me To)_ A).
exact(YkhP start en bs pl rows n bo arr tx log buf address msg fence first lo L ws item kb ca M At ltac:(lia)Base Span Gap High Ru Cu Me RM Index Floor All Order Key Before After J Cap Arg Read e To).
Qed.
End QhM.
Module QsT.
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
Import Qbb Qao Qa6 QuP Qab QY QbY QaR QfC Qbu Qap QT.
Import FrameIterationWork QJ.
Import QdW Qfc Qii Qf5 QnI QkB QcN QcO Qgr.
Open Scope N_scope.
Import Qbu QJ QcN QcO Qgr Qwz QcL QkB Qki Qx7 Q34 Q2J Qrb QHh.
  Definition YkhV(region:prog 64)(P:list(mlstring*N)):Prop:=covered_starts(fun _ _ s0 k=>forall s,reached QG.entry_call(set_clock k s0)region s ->List.Forall(Ya9 region s)P).
  Definition YkhW:Prop:=YkhV YR Yfe.
Definition YkhX:Prop:=YkhV(Yh guestFn_set_delegation)Yfe.
Definition YmA(region p:prog 64)n:Prop:=covered_starts(fun _ _ s0 k=>forall s,reached QG.entry_call(set_clock k s0)region s ->Yb0 region s p n).
Lemma Y2T region p n:Yjq p n ->YmA region p n.
Proof.
refine(Ybn _ _ _);intros input ctxt s0 k H s At x r t j R;exact(H x r t j(reached_trans _ _ _ _ _ _ At R)).
Qed.
  Theorem YkhY region:YmA region(Yh guestFn_destroy_storage)YCf ->YmA region(Yh guestFn_htab_union_into)Ykes -> (forall F,@Yb9 F YF(Yh guestFn_calculate_blob_gas_price)6000000000000100) ->YkhV region Yfe.
Proof.
intros A B C.
refine(Ybn _ _ _(Yae _ _ A(Yae _ _ B(Yae _ _(Y2T region _ _ Yker) (Yae _ _(Y2T region _ _ state_restore_covered) (Y2T region _ _ decoder_capped)))))).
intros input ctxt s0 k(Ha&Hb&Hd&He&Hf)s At;cbv beta in*.
refine(List.Forall_cons _(Yeq _ _ "destroy_storage" _ _ _(Ha s At)) (List.Forall_cons _(Yeq _ _ "htab_union_into" _ _ _(Hb s At)) (List.Forall_cons _(Yeq _ _ "htab_truncate" _ _ _(Hd s At)) (List.Forall_cons _(Yeq _ _ "state_restore" _ _ _(He s At)) (List.Forall_cons _(Yeq _ _ "calculate_blob_gas_price" _ _ _(YdP _ _ _ _(C _))) (List.Forall_cons _(Yeq _ _ "decode_witness_to_mpt" _ _ _(Hf s At)) (List.Forall_nil _)))))));vm_compute;reflexivity.
Qed.
  Theorem YkhZ:YkhX ->covered_starts(fun _ _ s0 k=>YbF Ykgw QG.entry_call(set_clock k s0) (Yh guestFn_set_delegation)Ykgx).
Proof.
refine(Ybn _ _ _);intros input ctxt s0 k G s At.
refine(Ykgv(Yh guestFn_set_delegation)s Ykgw(Ykeg Yfe)_ Ykgx(YeG _ _ rate_checked)s(reached_root _ _)).
exact(Ykej _ _ _(YHA(Yh guestFn_set_delegation)s Yfe(G s At))).
Qed.
End QsT.
Module QdKs.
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
Import Qxk Qbgj Qbsb Qzw QbjF Qat Qcw Qaa Qao QaG Qa3 Qae QbjT QjQ QY Qbs Qt4 Qlf QvH Qad QHn QU Qab QZ QT QQ Qac QJ QcQP QcQO QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QQ QJ QcQQ QcQO QN QG QaT.
Import words alignment.
Import QjQ Qae QcQP Qac QZ QT QU Qcw Qaa Qao QaG QQ QJ QcQZ QcQO QY QN QG Qbs Qad.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QdU QbO Qbb Qiq Qai QN QT QJ QaN Qc4 QaS QQ QY QaX Qae Qad Qaq Qah QG QU Qam Qaa QgU QaJ Qby QbX Qab Qau Qfq Qa7.
Import Qha ProtectedGlobal.
Import Qao Qac Qkd QaT QZ.
Import panSem.
Import Qat QT QU QQ QQb Qac QJ Qab QN QaT Qad QnN Qkd Qao QG Qai QcQ Qa7 Qaq Qaa Qau QbaB QY Qah.
Import panProps.
Import QcQP QcQQ QbLn Qiq Qbgh QbXK Qbsc Qbgj Qt4 QcM Qat QZ QT QU Q73 Qjk Qcw Qaa Qao QbR QaG QrP QQ Qkd QJ Qab QcWu QcWq Q7d QcWt QcQr QcQv QN QG Qa3 Qae Qbs Qad QY Qac QjZ Qjx Qcou Qcos.
Import SiteTracker QbRE Qxk QcQO.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qcos Qcow QbAW Q8Z Q85 Qac QaP Qao QQ Qae QRs Q4Y QbAX QBW QE7 QeN.
Import SiteTracker QEQ Qex Qr6 QZ Qaq QT QU.
Import QaG Qab QJ.
Import QPR Qjk Ql8 QrP QsH Qam QN QiV Qzs QaS Qt4 Qad Qaa.
Import QuL QlG Qjx Qgc QdKo QdKp Q0M Qf4 Qb4 QbF Qkm QCZ QcM Qcs Qa5 QaR QaI Qbr QwD QwA Qwx QqS QyT Qvx QgZ Qfb Qjy Qmt QcKG QcQb Qkd Qai Qby FrameIterationWork QbR Qb8.
Open Scope N_scope.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
  Lemma assigned_value {F} key e(s t:state 64 F):evaluate(Assign Global key e,s)=(None,t) ->exists v,eval s e=Some v/\t=set_global key v s.
Proof.
intros Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[v|]in Run|-*;[|discriminate Run];destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-;exists v;split;reflexivity|discriminate Run].
Qed.
Lemma Ykha {F}(e u:state 64 F)rec kind child parent:Yj e rec 0=panSem.Word parent ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 16=panSem.Word kind ->YE e child ->lreach(Yh guestFn_finish_child)e Ydl u ->Yj u child 160=panSem.Word(n2w 0) /\Ya u(strlit "child")child/\YE u parent/\ exists sn mid v w,lreach(Yh guestFn_finish_child)e YcA sn/\Yl sn=Yl e/\ Ya sn(strlit "child")child/\evaluate(YcA,sn)=(None,mid) /\(kind<>n2w 2 ->mid=sn) /\ Yl u=Yl(set_global(strlit "cur_cont")w(set_global(strlit "ev")v mid)).
Proof.
intros Par Cur Tag Active R.
assert(Here:YN Ydl(strlit "incorporate_child_on_success")[Var Local(strlit "child")])by(split;reflexivity).
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
remember Ydl as q eqn:Hq in R,Here;clear Hq.
do 11 adv P R Here.
change(FLOOKUP(globals e)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as<-.
change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;unfold YE in Active;rewrite Active in Ev0;injection Ev0 as<-.
lazymatch type of Ev2 with eval ?sn _=Some ?a=>assert(T:a=ValWord kind)by(apply(YFv sn rec 16 kind a);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Tag|exact Ev2])end.
subst v2.
lazymatch type of Ev1 with eval ?sn _=Some ?a=>assert(T1:a=ValWord parent)by(apply(YFv sn rec 0 parent a);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Par|exact Ev1])end.
subst v1.
lazymatch type of P with lreach _ _ _ ?s0=>set(sn:=s0)in*end.
assert(K:Ya sn(strlit "kind")kind/\Ya sn(strlit "child")child/\Ya sn(strlit "parent")parent)by(unfold sn,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct K as(K&Ch&Pn).
assert(Psn:lreach(Yh guestFn_finish_child)e YcA sn)by exact(lrs _ _ _ _ _ _ P(l_seql _ _ _)).
keepseq P R Here Create.
lazymatch type of Create with evaluate(_,_)=(None,?m)=>rename m into mid end.
keepseq P R Here SetEv. keepseq P R Here SetRec.
pose proof(Ymr(strlit "child")YcA eq_refl _ _ None Create Logic.I)as Km.
pose proof(Ymr(strlit "parent")YcA eq_refl _ _ None Create Logic.I)as Kp.
destruct(assigned_value _ _ _ _ SetEv)as(ve&Ve& ->);change(FLOOKUP(locals mid)(strlit "parent")=Some ve)in Ve;rewrite Kp in Ve;unfold Ya in Pn;rewrite Pn in Ve;injection Ve as<-;destruct(Yieg _ _ _ _ SetRec)as(vr& ->).
lazymatch type of P with lreach _ _ _ ?s0=>set(ds:=s0)in*end.
assert(Kds:Ya ds(strlit "child")child)by(unfold Ya;change(FLOOKUP(locals mid)(strlit "child")=Some(ValWord child));rewrite Km;exact Ch).
assert(Eds:YE ds parent)by(change(FLOOKUP((globals mid|+ (strlit "ev",ValWord parent)) |+ (strlit "cur_cont",vr))(strlit "ev")=Some(ValWord parent));rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Main:Yj u child 160=panSem.Word(n2w 0) /\Yl u=Yl ds/\Ya u(strlit "child")child).
2:{ destruct Main as(Flag&Eq&Ku);split;[exact Flag|split;[exact Ku|split;[change(YE(Yl u)parent);rewrite Eq;exact Eds|exists sn,mid,(ValWord parent),vr]]].
split;[exact Psn|split;[reflexivity|split;[exact Ch|split;[exact Create|split;[|exact Eq]]]]].
intros Ne;refine(YdCx sn mid _ Create).
unfold Ya in K|-*;rewrite K;intros X;apply Ne;now injection X. }
clearbody ds;clear -P R Here Kds.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Yf0 _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&_&Pb&Rb)];[notsite Here|].
destruct(negb(bool_decide(gwz=n2w 0))).
- adv Pb Rb Here.
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|(k&Test2&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(k=n2w 0)))eqn:Br2 in Ra,Pa.
{ exfalso;pose proof(Yf0 _ _ _ _ _ _ Ra Here)as I;vm_compute in I;exact I. }
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rc|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Yf0 _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
destruct(YFo _ _ _ _ _ _ Rc)as(_& ->);split;[|split;[reflexivity|]].
1:refine(Yief _ child k _ Test2 Br2).
all:unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kds.
- destruct(tseq _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|[Rl2|(w3z&_&_&R3)]];[notsite Here| |].
2:{ exfalso;pose proof(Yf0 _ _ _ _ _ _ R3 Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ Pb(l_seql _ _ _))as Pc.
destruct(tif _ _ _ _ _ _ _ _ Pc Rl2)as[(-> &_)|(k&Test2&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(k=n2w 0)))eqn:Br2 in Ra,Pa.
{ exfalso;pose proof(Yf0 _ _ _ _ _ _ Ra Here)as I;vm_compute in I;exact I. }
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rc|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Yf0 _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
destruct(YFo _ _ _ _ _ _ Rc)as(_& ->);split;[|split;[reflexivity|exact Kds]].
exact(Yief _ child k Kds Test2 Br2).
Qed.
Lemma Ykhb {F}(s t:state 64 F)parent P: (forall a,scratchStart<=w2n a ->w2n a+8<=w2n parent ->(exists l,Yj s parent 88=panSem.Word l/\w2n l<=w2n a) ->memory t a=memory s a) ->Yj t parent 88=Yj s parent 88 ->w2n parent+280<=2965299200 ->Yje s parent P ->Yje t parent P.
Proof.
intros Keep Pub0 Roof(l&data&count&cap&Pub& (B&N&C) &Floor&Head&Rest).
assert(Big:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Fields:forall i,List.In i[0;8;16] ->Yj t l i=Yj s l i).
{ intros i In;assert(i<=16)by(destruct In as[<-|[<-|[<-|[]]]];lia);apply Keep;rewrite ?Yo by lia;[lia|lia|].
exists l;split;[exact Pub|rewrite ?Yo by lia;lia]. }
exists l,data,count,cap;split;[now rewrite Pub0|].
split;[unfold Ye4;rewrite !Fields by(cbn;auto);auto|tauto].
Qed.
Theorem Ykhc {F}(start en:state 64 F)parent child tab count hp:mapped start ->YE start parent ->Ya start(strlit "child")child ->Yje start parent(YkhF parent child tab) ->Yn start hp ->w2n hp<=w2n Yy ->YH parent ->YH child ->w2n child+280<=w2n parent ->scratchStart<=w2n tab ->w2n tab+88<=w2n child ->Yj start child 136=panSem.Word tab ->Yj start tab 24=panSem.Word count ->reached Ydl start(Yh guestFn_htab_union_into)en ->Ya en(strlit "src")tab/\Yj en tab 24=panSem.Word count.
Proof.
intros Mp Ev Kid Own Ptr Lim Fp Fc Below T0 T1 H136 H24 R.
destruct(YkhE start en parent child Mp Ev Kid ltac:(lia)Fp R)as(s&mid&caller&src&As&Loop&Count&Em&Src&Mem&Cell).
pose proof Fp as(_&Up&_);change(w2n parent+280<=2965299200)in Up;assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
pose proof(YfQD start parent child Mp Ev Kid ltac:(lia)Fp s As)as Pre.
pose proof(Yf6H start s parent _ Fp Pre Own)as Owns.
destruct(Yf7f start s mid parent hp(YkhF parent child tab)Mp Fp Ev Ptr Lim)as(_&Keep).
- intros a Pa;right;destruct Pa as[->|[->| ->]];rewrite Yo by lia;destruct Fp,Fc;lia.
- left;reflexivity.
- exact(reached_child _ _ _ _ _ _ As(seq_left_run _ _ _)).
- exact Owns.
- exact Loop.
- pose proof(YaL7 _ _ _ _ _ _(YdJ mid _ parent 96 Em)Count)as Other.
assert(Same:forall b off,off<280 ->w2n b+off+8<=w2n parent ->YkhF parent child tab(b+n2w off)%w ->memory caller(b+n2w off)%w=memory start(b+n2w off)%w).
{ intros b off O Lo Pa;rewrite Other,(Keep _ Pa),Pre;try reflexivity.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(cbn in I;lia);cbn in I;lia.
- intros Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;lia. }
pose proof(Same child 136 ltac:(lia)ltac:(lia)(or_intror(or_introl eq_refl)))as S1.
pose proof(Same tab 24 ltac:(lia)ltac:(lia)(or_intror(or_intror eq_refl)))as S2.
unfold Yj in*;rewrite S1,H136 in Cell;injection Cell as<-.
split;[exact Src|now rewrite Mem,S2].
Qed.
  Definition Ykhd(start:T):Prop:=forall head pre,reached QG.entry_call start driver head ->Qbr.driver_prefix head pre ->Yan Yaq pre=true ->2<=clock pre ->~YmV head ->YbX start pre/\Yvh start pre.
Definition Ykhe(start:T):Prop:=forall head pre,reached QG.entry_call start driver head ->Qbr.driver_prefix head pre ->Yan Yaq pre=true ->2<=clock pre ->YmV head ->Yn2 head/\pre=Yc8 head.
Theorem Ykhf input ctxt s0 k(fin u en:T):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgR start 1 ->Yj3B start 0 ->Yf1q start 0 ->YC QG.entry_call start(0+1) ->YB QG.entry_call start(0+1) ->Ykhd start ->Ykhe start ->reached QG.entry_call start Qcw.finish_body fin ->2<=clock fin ->reached Qcw.finish_body fin Ydl u ->reached Ydl u(Yh guestFn_htab_union_into)en ->exists src count,Ya en(strlit "src")src/\Yj en src 24=panSem.Word count/\w2n count<=YkhN.
Proof.
intros D start Heads Facts Clean U P Live Stop Fin Fclk Vu Ven.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(proj1 M)as C.
destruct(YdCd start fin C Fin)as(head&pre&site&Head&Prefix&On&Route&Edge&Fs).
pose proof(reached_trans _ _ _ _ _ _ Head(Yck head pre Prefix))as Loop.
destruct(Ye8 pre On)as(w&G&Nz&Tick).
assert(Iter:reached QG.entry_call start YR(dec_clock pre))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Nz Tick)).
pose proof(reached_child _ _ _ _ _ _(YdG _ _ _ _ _ Route)Edge)as Visit.
assert(Late:2<=clock pre)by(pose proof(Yay _ _ _ _ Visit)as Q;change(clock fin<=clock pre-1)in Q;lia).
pose proof(path_mapped _ _ _ _ M Loop)as Mp.
assert(Ci:code(dec_clock pre)=Yi)by exact(proj1 Mp).
assert(Hi:forall a,w2n Yy<=w2n a ->memory fin a=memory pre a)by(intros a A;exact(YiEP input ctxt s0 k 1 head pre site fin a D Heads Late Head Prefix On Iter Route Edge A)).
pose proof(Ydxt _ _(strlit "cur_cont")ltac:(cbn;tauto)Ci Visit)as Kc;change(FLOOKUP(globals fin)(strlit "cur_cont")=FLOOKUP(globals pre)(strlit "cur_cont"))in Kc.
pose proof(Ydxe _ _(strlit "ev")ltac:(left;reflexivity)Ci Visit)as Ke;change(FLOOKUP(globals fin)(strlit "ev")=FLOOKUP(globals pre)(strlit "ev"))in Ke.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(classic(YmV head))as[Done|Open].
{ exfalso;destruct(Stop head pre Head Prefix On Late Done)as((ev0&rec0&_&Cur0&Tag) & ->).
assert(LowC:1<=clock head)by(change(2<=clock head)in Late;lia).
destruct(Yj2G input ctxt s0 k head(0+1)rec0 D U P Head LowC Cur0)as(Lo&Up).
destruct(YZZ start fin rec0 C Fin(eq_trans Kc Cur0))as(kd&Kd&Nk).
unfold Yj in Kd,Tag;rewrite Hi in Kd by(change(w2n Yy)with scratchStart;rewrite Yo by lia;lia).
change(memory head(rec0+n2w 16)%w=panSem.Word kd)in Kd;rewrite Tag in Kd;injection Kd as<-;apply Nk;reflexivity. }
destruct(Live head pre Head Prefix On Late Open)as(Bank& (_&Full)).
destruct Bank as(child&rec&tail&root&stack&Ex&N&Ch&Lc&Pk&PB&fp&Fm&Buf).
pose proof(proj1 Ex)as(Ev&Cur&_).
pose proof(YcS _ _ _ Ex)as Rlo.
pose proof(proj1(YaM _ _ _ N))as Geo.
pose proof(proj1 Geo)as Fc;pose proof(proj1(proj2 Geo))as Gap.
pose proof Fc as(FcLo&FcHi&_);change(w2n child+280<=2965299200)in FcHi.
assert(CurF:FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Kc;exact Cur).
assert(ActF:YE fin child)by(unfold YE;rewrite Ke;exact Ev).
destruct(YZZ start fin rec C Fin CurF)as(kd&Kd&Nk).
assert(KdP:Yj pre rec 16=panSem.Word kd).
{ unfold Yj in Kd|-*;rewrite<-Kd;symmetry;apply Hi;change(w2n Yy)with scratchStart;rewrite Yo by lia;lia. }
assert(K:Yj pre rec 16<>panSem.Word(n2w 0))by(rewrite KdP;intros Z;apply Nk;injection Z as Z;exact Z).
destruct(Yg6i pre child rec tail root stack fp Ex N Ch Pk Fm Buf K)as(parent&prev&rest&base&sp&cap& -> &_&_&_&_&_&G0&_&Fp&Gp0&Gp1&Sc&_).
assert(Chain:YaI pre child rec((parent,prev)::rest))by exact(conj Ev(conj Cur Ch)).
destruct(Full _ _ _ Chain)as((l& (_& (PackC&Tail&_) &_)) &_).
pose proof(Tail parent prev(or_introl eq_refl))as PackP.
destruct PackC as(tab&keys&nodes&ord&tcap&size&stride&P136&Ready&Order&_&Rord&_).
destruct(YkhO pre child tab keys nodes ord tcap size stride Ready Order ltac:(lia))as(count&P24&Small).
assert(Tabs:scratchStart<=w2n tab/\w2n tab+88<=w2n child)by(destruct Order as(O1&O2&O3&O4&O5);lia).
destruct Tabs as(T0&T1).
assert(RecTab:w2n rec<=w2n tab)by(destruct Order as(O1&O2&O3&O4&O5);lia).
pose proof(YkhG pre parent prev child tab PackP Fp Fc Gp0 T0 T1)as OwnP.
pose proof(path_mapped _ _ _ _ M Fin)as Mf.
assert(Par:Yj fin rec 0=panSem.Word parent).
{ unfold Yj in G0|-*;rewrite Hi;[exact G0|change(w2n Yy)with scratchStart;rewrite Yo by lia;lia]. }
pose proof(QAZ.YieL fin u _(proj1 Mf)Vu(proj1 QAZ.YieM))as Lu.
destruct(Ykha fin u rec kd child parent Par CurF Kd ActF Lu)as(Flag&Kid&ActU&sn&m&v&ww&Psn&Fsn&Ks&Pre&Skip&Eq).
pose proof(f_equal(@memory 64 _)Eq)as Mu;change(memory u=memory m)in Mu.
pose proof(f_equal(@memory 64 _)Fsn)as Msn;change(memory sn=memory fin)in Msn.
pose proof(Yaa _ _ _ _ Psn)as Stage.
pose proof(path_mapped _ _ _ _ Mf Stage)as Mrs.
destruct(YgMb input ctxt s0 k 1 fin child D Heads Fin ltac:(lia)ActF)as(Rows&Data).
pose proof(YVv fin sn child(f_equal(@memory _ _)Fsn)(f_equal(@memaddrs _ _)Fsn)(f_equal(@be _ _)Fsn)Rows)as Seed.
assert(FlagS:Yj sn child 160=panSem.Word(n2w 0)).
{ destruct(classic(kd=n2w 2))as[Two|Other];[|rewrite<-(Skip Other);unfold Yj in Flag|-*;rewrite<-Mu;exact Flag].
destruct(classic(Yj sn child 160=panSem.Word(n2w 0)))as[Z|NZ];[exact Z|exfalso].
assert(Kn:Ya sn(strlit "kind")(n2w 2)).
{ destruct(Yj fin rec 40)as[pm]eqn:P40;rewrite Two in Kd;exact(proj1(Yiej fin sn rec(n2w 2)pm CurF Kd P40 Psn)). }
apply NZ;unfold Yj in NZ,Flag|-*;rewrite Mu in Flag.
rewrite(proj2(YgMc fin sn m child Mrs Fsn Kn Ks NZ Seed Data Pre)(child+n2w 160)%w)in Flag;[exact Flag|].
change(w2n Yy)with scratchStart;rewrite Yo by lia;lia. }
destruct(YdCv _ site Ci Route)as(mid&ep&_&Mid&Epi&End).
assert(Same:Yl fin=Yl pre).
{ change(Yl mid=Yl pre)in Mid;rewrite Fs,End,<-Mid;apply(Yhzz mid ep child).
- change(code(Yl mid)=Yi);rewrite Mid;exact Ci.
- unfold YE;rewrite(f_equal(@globals 64 _)Mid:globals mid=globals pre);exact Ev.
- unfold Yj in FlagS|-*;rewrite(f_equal(@memory 64 _)Mid:memory mid=memory pre),<-Hi,<-Msn;[exact FlagS|].
change(w2n Yy)with scratchStart;rewrite Yo by lia;lia.
- exact Epi. }
pose proof(f_equal(@memory 64 _)Same)as Mfp;change(memory fin=memory pre)in Mfp.
pose proof(f_equal(@globals 64 _)Same)as Gfp;change(globals fin=globals pre)in Gfp.
  assert(Keep:(forall a,w2n rec<=w2n a ->(w2n a<w2n child \/w2n child+280<=w2n a) ->memory m a=memory pre a) /\memory m(child+n2w 136)%w=memory pre(child+n2w 136)%w).
{ destruct(classic(kd=n2w 2))as[Two|Other].
2:{ rewrite(Skip Other),Msn,Mfp;split;reflexivity. }
assert(Kn:Ya sn(strlit "kind")(n2w 2)).
{ destruct(Yj fin rec 40)as[pm]eqn:P40;rewrite Two in Kd;exact(proj1(Yiej fin sn rec(n2w 2)pm CurF Kd P40 Psn)). }
rewrite<-Mfp,<-Msn;split.
- exact(proj1(proj2(Clean fin sn m child rec Fin ActF CurF Stage Fsn Ks Kn FlagS Seed Pre(N.le_0_l _)))).
- exact(YkhD input ctxt s0 k 0 136 eq_refl D U P Facts fin sn m child rec Fin ActF CurF Stage Fsn Ks Kn FlagS Seed Pre(N.le_0_l _)). }
destruct Keep as(Keep&Keep136).
destruct(YiIh fin sn m Mf Fsn Pre)as(_&Grow).
assert(Alloc:YaK sourceBase(globals u)).
{ apply(Yieh m u v ww _ Eq),Grow;rewrite Gfp;destruct Ready as(ks&ns&od&pos&next&rt&tg&c&_&_&_&_&_&_&_&_&_&_&_&_&_&A&_);exact A. }
destruct Alloc as(hp&Ptr&_&Lim).
pose proof Fp as(_&FpHi&_);change(w2n parent+280<=2965299200)in FpHi.
assert(OwnU:Yje u parent(YkhF parent child tab)).
{ apply(Ykhb pre u parent _);[| |exact FpHi|exact OwnP].
- intros a A0 A1(lg&Lg&La);rewrite Mu;apply Keep;[|right];destruct PackP as(tp&kp&np&op&cp&zp&dp&_&_&Op&_&Gpp&Low&_);pose proof(Low lg Lg);destruct Op as(Q1&Q2&Q3&Q4&Q5);lia.
- unfold Yj;rewrite Mu;apply Keep;rewrite Yo by lia;lia. }
pose proof(path_mapped _ _ _ _ Mf Vu)as Muu.
destruct(Ykhc u en parent child tab count hp Muu ActU Kid OwnU Ptr Lim Fp Fc ltac:(lia)T0 T1)as(Src&Cell).
- unfold Yj in P136|-*;rewrite Mu,Keep136;exact P136.
- unfold Yj in P24|-*;rewrite Mu,Keep;[exact P24|rewrite Yo by lia;lia|left;rewrite Yo by lia;lia].
- exact Ven.
- exists tab,count;exact(conj Src(conj Cell Small)).
Qed.
End QdKs.
Module QdKt.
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
Import Qxk Qbgj Qzw QbjF Qat Qcw Qaa Qao QaG Qa3 Qae QbjT QY Qbs Qt4 Qlf QvH Qad QHn QU Qab QZ QT QQ Qac QJ QcQP QcQO QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QQ QJ QcQQ QcQO QN QG QaT.
Import words alignment.
Import Qae QcQP Qac QZ QT QU Qcw Qaa Qao QaG QQ QJ QcQZ QcQO QY QN QG Qbs Qad.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QdU QbO Qbb Qiq Qai QN QT QJ QaN Qc4 QaS QQ QY QaX Qae Qad Qah QG QU Qaa QgU QaJ Qby QbX Qab Qau Qfq Qa7.
Import Qha ProtectedGlobal.
Import Qao Qac Qkd QaT QZ.
Import panSem.
Import Qat QT QU QQ QQb Qac QJ Qab QN QaT Qad QnN Qkd Qao QG Qai QcQ Qa7 Qaa Qau QbaB QY Qah.
Import panProps.
Import QcQP QcQQ QbLn Qiq Qbgh QbXK Qbsc Qbgj Qt4 Qat QZ QT QU Q73 Qcw Qaa Qao QbR QaG QQ Qkd QJ Qab QcWu QcWq Q7d QcWt QcQr QcQv QN QG Qa3 Qae Qbs Qad QY Qac QjZ Qjx Qcou Qcos.
Import SiteTracker QbRE Qxk QcQO.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qcos Qcow QbAW Q8Z Qac QaP Qao QQ Qae QRs Q4Y QBW QE7 QeN.
Import SiteTracker Qr6 QZ QT QU.
Import QaG Qab QJ.
Import QPR Ql8 QN QiV Qzs QaS Qt4 Qad Qaa.
Import QuL QlG Qjx Qgc QdKo QdKp Q0M QbF Qkm Qcs Qa5 QaR QaI Qbr QwD QwA Qwx QqS QyT Qvx QgZ Qfb Qjy Qmt QcKG QcQb Qkd Qai Qby FrameIterationWork QbR Qb8.
Open Scope N_scope.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import QdKs.
Definition Ykhg(u:T):Prop:=exists parent child tab hp,YE u parent/\Ya u(strlit "child")child/\Yje u parent(YkhF parent child tab) /\ Yn u hp/\w2n hp<=w2n Yy/\YH parent/\YH child/\w2n child+280<=w2n parent/\ scratchStart<=w2n tab/\w2n tab+88<=w2n child.
Theorem Ykhh input ctxt s0 k(fin u:T):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgR start 1 ->Yj3B start 0 ->Yf1q start 0 ->YC QG.entry_call start(0+1) ->YB QG.entry_call start(0+1) ->Ykhd start ->Ykhe start ->reached QG.entry_call start Qcw.finish_body fin ->2<=clock fin ->reached Qcw.finish_body fin Ydl u ->Ykhg u.
Proof.
intros D start Heads Facts Clean U P Live Stop Fin Fclk Vu.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(proj1 M)as C.
destruct(YdCd start fin C Fin)as(head&pre&site&Head&Prefix&On&Route&Edge&Fs).
pose proof(reached_trans _ _ _ _ _ _ Head(Yck head pre Prefix))as Loop.
destruct(Ye8 pre On)as(w&G&Nz&Tick).
assert(Iter:reached QG.entry_call start YR(dec_clock pre))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Nz Tick)).
pose proof(reached_child _ _ _ _ _ _(YdG _ _ _ _ _ Route)Edge)as Visit.
assert(Late:2<=clock pre)by(pose proof(Yay _ _ _ _ Visit)as Q;change(clock fin<=clock pre-1)in Q;lia).
pose proof(path_mapped _ _ _ _ M Loop)as Mp.
assert(Ci:code(dec_clock pre)=Yi)by exact(proj1 Mp).
assert(Hi:forall a,w2n Yy<=w2n a ->memory fin a=memory pre a)by(intros a A;exact(YiEP input ctxt s0 k 1 head pre site fin a D Heads Late Head Prefix On Iter Route Edge A)).
pose proof(Ydxt _ _(strlit "cur_cont")ltac:(cbn;tauto)Ci Visit)as Kc;change(FLOOKUP(globals fin)(strlit "cur_cont")=FLOOKUP(globals pre)(strlit "cur_cont"))in Kc.
pose proof(Ydxe _ _(strlit "ev")ltac:(left;reflexivity)Ci Visit)as Ke;change(FLOOKUP(globals fin)(strlit "ev")=FLOOKUP(globals pre)(strlit "ev"))in Ke.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(classic(YmV head))as[Done|Open].
{ exfalso;destruct(Stop head pre Head Prefix On Late Done)as((ev0&rec0&_&Cur0&Tag) & ->).
assert(LowC:1<=clock head)by(change(2<=clock head)in Late;lia).
destruct(Yj2G input ctxt s0 k head(0+1)rec0 D U P Head LowC Cur0)as(Lo&Up).
destruct(YZZ start fin rec0 C Fin(eq_trans Kc Cur0))as(kd&Kd&Nk).
unfold Yj in Kd,Tag;rewrite Hi in Kd by(change(w2n Yy)with scratchStart;rewrite Yo by lia;lia).
change(memory head(rec0+n2w 16)%w=panSem.Word kd)in Kd;rewrite Tag in Kd;injection Kd as<-;apply Nk;reflexivity. }
destruct(Live head pre Head Prefix On Late Open)as(Bank& (_&Full)).
destruct Bank as(child&rec&tail&root&stack&Ex&N&Ch&Lc&Pk&PB&fp&Fm&Buf).
pose proof(proj1 Ex)as(Ev&Cur&_).
pose proof(YcS _ _ _ Ex)as Rlo.
pose proof(proj1(YaM _ _ _ N))as Geo.
pose proof(proj1 Geo)as Fc;pose proof(proj1(proj2 Geo))as Gap.
pose proof Fc as(FcLo&FcHi&_);change(w2n child+280<=2965299200)in FcHi.
assert(CurF:FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Kc;exact Cur).
assert(ActF:YE fin child)by(unfold YE;rewrite Ke;exact Ev).
destruct(YZZ start fin rec C Fin CurF)as(kd&Kd&Nk).
assert(KdP:Yj pre rec 16=panSem.Word kd).
{ unfold Yj in Kd|-*;rewrite<-Kd;symmetry;apply Hi;change(w2n Yy)with scratchStart;rewrite Yo by lia;lia. }
assert(K:Yj pre rec 16<>panSem.Word(n2w 0))by(rewrite KdP;intros Z;apply Nk;injection Z as Z;exact Z).
destruct(Yg6i pre child rec tail root stack fp Ex N Ch Pk Fm Buf K)as(parent&prev&rest&base&sp&cap& -> &_&_&_&_&_&G0&_&Fp&Gp0&Gp1&Sc&_).
assert(Chain:YaI pre child rec((parent,prev)::rest))by exact(conj Ev(conj Cur Ch)).
destruct(Full _ _ _ Chain)as((l& (_& (PackC&Tail&_) &_)) &_).
pose proof(Tail parent prev(or_introl eq_refl))as PackP.
destruct PackC as(tab&keys&nodes&ord&tcap&size&stride&P136&Ready&Order&_&Rord&_).
destruct(YkhO pre child tab keys nodes ord tcap size stride Ready Order ltac:(lia))as(count&P24&Small).
assert(Tabs:scratchStart<=w2n tab/\w2n tab+88<=w2n child)by(destruct Order as(O1&O2&O3&O4&O5);lia).
destruct Tabs as(T0&T1).
assert(RecTab:w2n rec<=w2n tab)by(destruct Order as(O1&O2&O3&O4&O5);lia).
pose proof(YkhG pre parent prev child tab PackP Fp Fc Gp0 T0 T1)as OwnP.
pose proof(path_mapped _ _ _ _ M Fin)as Mf.
assert(Par:Yj fin rec 0=panSem.Word parent).
{ unfold Yj in G0|-*;rewrite Hi;[exact G0|change(w2n Yy)with scratchStart;rewrite Yo by lia;lia]. }
pose proof(QAZ.YieL fin u _(proj1 Mf)Vu(proj1 QAZ.YieM))as Lu.
destruct(Ykha fin u rec kd child parent Par CurF Kd ActF Lu)as(Flag&Kid&ActU&sn&m&v&ww&Psn&Fsn&Ks&Pre&Skip&Eq).
pose proof(f_equal(@memory 64 _)Eq)as Mu;change(memory u=memory m)in Mu.
pose proof(f_equal(@memory 64 _)Fsn)as Msn;change(memory sn=memory fin)in Msn.
pose proof(Yaa _ _ _ _ Psn)as Stage.
pose proof(path_mapped _ _ _ _ Mf Stage)as Mrs.
destruct(YgMb input ctxt s0 k 1 fin child D Heads Fin ltac:(lia)ActF)as(Rows&Data).
pose proof(YVv fin sn child(f_equal(@memory _ _)Fsn)(f_equal(@memaddrs _ _)Fsn)(f_equal(@be _ _)Fsn)Rows)as Seed.
assert(FlagS:Yj sn child 160=panSem.Word(n2w 0)).
{ destruct(classic(kd=n2w 2))as[Two|Other];[|rewrite<-(Skip Other);unfold Yj in Flag|-*;rewrite<-Mu;exact Flag].
destruct(classic(Yj sn child 160=panSem.Word(n2w 0)))as[Z|NZ];[exact Z|exfalso].
assert(Kn:Ya sn(strlit "kind")(n2w 2)).
{ destruct(Yj fin rec 40)as[pm]eqn:P40;rewrite Two in Kd;exact(proj1(Yiej fin sn rec(n2w 2)pm CurF Kd P40 Psn)). }
apply NZ;unfold Yj in NZ,Flag|-*;rewrite Mu in Flag.
rewrite(proj2(YgMc fin sn m child Mrs Fsn Kn Ks NZ Seed Data Pre)(child+n2w 160)%w)in Flag;[exact Flag|].
change(w2n Yy)with scratchStart;rewrite Yo by lia;lia. }
destruct(YdCv _ site Ci Route)as(mid&ep&_&Mid&Epi&End).
assert(Same:Yl fin=Yl pre).
{ change(Yl mid=Yl pre)in Mid;rewrite Fs,End,<-Mid;apply(Yhzz mid ep child).
- change(code(Yl mid)=Yi);rewrite Mid;exact Ci.
- unfold YE;rewrite(f_equal(@globals 64 _)Mid:globals mid=globals pre);exact Ev.
- unfold Yj in FlagS|-*;rewrite(f_equal(@memory 64 _)Mid:memory mid=memory pre),<-Hi,<-Msn;[exact FlagS|].
change(w2n Yy)with scratchStart;rewrite Yo by lia;lia.
- exact Epi. }
pose proof(f_equal(@memory 64 _)Same)as Mfp;change(memory fin=memory pre)in Mfp.
pose proof(f_equal(@globals 64 _)Same)as Gfp;change(globals fin=globals pre)in Gfp.
  assert(Keep:(forall a,w2n rec<=w2n a ->(w2n a<w2n child \/w2n child+280<=w2n a) ->memory m a=memory pre a) /\memory m(child+n2w 136)%w=memory pre(child+n2w 136)%w).
{ destruct(classic(kd=n2w 2))as[Two|Other].
2:{ rewrite(Skip Other),Msn,Mfp;split;reflexivity. }
assert(Kn:Ya sn(strlit "kind")(n2w 2)).
{ destruct(Yj fin rec 40)as[pm]eqn:P40;rewrite Two in Kd;exact(proj1(Yiej fin sn rec(n2w 2)pm CurF Kd P40 Psn)). }
rewrite<-Mfp,<-Msn;split.
- exact(proj1(proj2(Clean fin sn m child rec Fin ActF CurF Stage Fsn Ks Kn FlagS Seed Pre(N.le_0_l _)))).
- exact(YkhD input ctxt s0 k 0 136 eq_refl D U P Facts fin sn m child rec Fin ActF CurF Stage Fsn Ks Kn FlagS Seed Pre(N.le_0_l _)). }
destruct Keep as(Keep&Keep136).
destruct(YiIh fin sn m Mf Fsn Pre)as(_&Grow).
assert(Alloc:YaK sourceBase(globals u)).
{ apply(Yieh m u v ww _ Eq),Grow;rewrite Gfp;destruct Ready as(ks&ns&od&pos&next&rt&tg&c&_&_&_&_&_&_&_&_&_&_&_&_&_&A&_);exact A. }
destruct Alloc as(hp&Ptr&_&Lim).
pose proof Fp as(_&FpHi&_);change(w2n parent+280<=2965299200)in FpHi.
assert(OwnU:Yje u parent(YkhF parent child tab)).
{ apply(Ykhb pre u parent _);[| |exact FpHi|exact OwnP].
- intros a A0 A1(lg&Lg&La);rewrite Mu;apply Keep;[|right];destruct PackP as(tp&kp&np&op&cp&zp&dp&_&_&Op&_&Gpp&Low&_);pose proof(Low lg Lg);destruct Op as(Q1&Q2&Q3&Q4&Q5);lia.
- unfold Yj;rewrite Mu;apply Keep;rewrite Yo by lia;lia. }
assert(Space:w2n child+280<=w2n parent)by lia.
exists parent,child,tab,hp;exact(conj ActU(conj Kid(conj OwnU(conj Ptr(conj Lim(conj Fp(conj Fc(conj Space(conj T0 T1))))))))).
Qed.
End QdKt.
Module QdKu.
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
Import QN QT QU QZ QmX Qa6 QlW.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qvs QQ Qbb QqB Qf4 QaP.
Import Qap QaA QbY QxM QAK QAz.
Definition append_tail:=match Yh guestFn_log_append with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma Ykhi {F}(s t:state 64 F)l data n cap rv k:mapped s ->Ya s(strlit "l")l ->Yj s l 0=panSem.Word data ->Yj s l 8=panSem.Word n ->Yj s l 16=panSem.Word cap ->w2n n<w2n cap ->evaluate(Yh guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->source_work YF(Yh guestFn_lst_push)s=Some k ->k<=100.
Proof.
intros M List Data N Cap Room Run Work.
destruct(YaaL _ _ _ _ _ _ _ _ Run Work)as(v&z&j&Read&B&W& ->).
pose proof(YtG s _ l 8 _ _ List N Read)as ->.
set(one:=set_var(strlit "n")(ValWord n)s)in*.
assert(L:Ya one(strlit "l")l)by(unfold one,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact List).
destruct(YaaL _ _ _ _ _ _ _ _ B W)as(v&last&h&ReadCap&SeqRun&SeqWork& ->).
pose proof(YtG one _ l 16 _ _ L Cap ReadCap)as ->.
lazymatch type of SeqRun with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Bind:Ya entry(strlit "n")n/\Ya entry(strlit "cap")cap).
{ unfold entry,one,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Bind as(Ne&Ce).
assert(Low:(n<+cap)%w=true)by(apply WORD_LO;exact Room).
rewrite YaW in SeqWork;cbn[work_layer]in SeqWork.
rewrite evaluate_eqn in SeqWork;cbn[evaluate_body eval]in SeqWork;rewrite Ne,Ce in SeqWork;cbn[ValWord word_cmp]in SeqWork;rewrite Low in SeqWork;cbn iota in SeqWork.
rewrite(evaluate_eqn panLang.Skip)in SeqWork;cbn[evaluate_body]in SeqWork.
cbn[eval ValWord word_cmp negb]in SeqWork;rewrite ?Ne,?Ce in SeqWork;cbn[eval ValWord word_cmp]in SeqWork;rewrite ?Low in SeqWork.
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in SeqWork.
cbn[negb]in SeqWork.
repeat match type of SeqWork with context[evaluate ?x]=>destruct(evaluate x)as[[?|]?]end;vm_compute in SeqWork;injection SeqWork as<-;vm_compute;discriminate.
Qed.
Import QJ.
Lemma Ykhj {F}(s t:state 64 F)ev l data count cap rv k:mapped s ->Ya s(strlit "e")ev ->Yj s ev 88=panSem.Word l ->Ye4 s l data count cap ->count<cap ->cap<dimword 64 ->evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->source_work YF(Yh guestFn_log_append)s=Some k ->k<=128.
Proof.
intros M E List(Base&N&C)Fit Size Run W.
destruct(YaZF _ _ _ _ _ _ _ _ _ Run W)as(args&b&ls&sh&slot&z&last&j&h&Args&Look&Call&Work&Body&Hw& ->).
lazymatch type of Args with extra.OPT_MMAP _[?read;_] =_=>set(field:=read)in Args end.
cbn[extra.OPT_MMAP]in Args;destruct(eval s field)as[v|]eqn:R;[|discriminate Args].
pose proof(YtG s _ ev 88 _ v E List R)as ->;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
change(evaluate(Yh guestFn_lst_push,YMv s l)=(Some(panSem.Return slot),z))in Call.
assert(Lt:w2n(n2w count:word 64)<w2n(n2w cap:word 64))by(rewrite !w2n_n2w,!N.mod_small by lia;lia).
pose proof(Ykhi(YMv s l)z l data(n2w count)(n2w cap)slot j M eq_refl Base N C Lt Call Work)as J.
assert(Q:YaEF YF 3 append_tail=Some 6)by(vm_compute;reflexivity).
pose proof(YI _ _ _ _ Call(M:mapped(YMv s l)))as Mz.
pose proof(YDm YF 3 append_tail 6 Q(set_var(strlit "slot")slot(set_locals(locals s)z))h(proj1 Mz)Hw)as H.
change(YF(Yh guestFn_log_append)+ (j+h)<=128).
assert(D:YF(Yh guestFn_log_append)<=20)by(vm_compute;discriminate).
lia.
Qed.
End QdKu.
Module QdKv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qad Qab QU QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl QPP QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy QDg Qha Qau Qa7 Q8w QtX QgN QTf Qbh Q7n QakI Qakj Qbs QaP Qakm Qao Qaz5 QUA Q84 Qad QPp QbAF.
Import QBW QdKu Qyh Qap QaA.
Open Scope N_scope.
Definition Ykhk:N:=3825909825795.
Definition Ykhl cap:=64-N.log2 cap.
Definition Ykhm {F}(s:state 64 F)parent:=match Yj s parent 88 with|panSem.Word l=>match Yj s l 16 with|panSem.Word c=>Ykhl(w2n c)*Ykhk end end.
Lemma Ykhn {F}(s t:state 64 F)r k:mapped s ->evaluate(Yh guestFn_log_append,s)=(r,t) ->r<>Some TimeOut ->source_work YF(Yh guestFn_log_append)s=Some k ->k<=Ykhk.
Proof.
refine(sharp_sound F(strlit "log_append") [(strlit "e",One);(strlit "log",One)] (Yh guestFn_log_append)One Ykhk _ _ s r t k);vm_compute;reflexivity.
Qed.
Theorem Ykho {F}(s t:state 64 F)parent entry cursor rv(P:footprint)k:mapped s ->YH parent ->Yn s cursor ->w2n cursor<=w2n Yy -> (forall a,P a ->w2n a+8<=w2n cursor \/w2n parent<=w2n a) ->P(parent+n2w 88)%w ->Yje s parent P ->Ya s(strlit "e")parent ->Ya s(strlit "log")entry ->evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->source_work YF(Yh guestFn_log_append)s=Some k ->Yje t parent P/\k+Ykhm t parent<=128+Ykhm s parent.
Proof.
intros M Fr H Hi Band PubP Own E Log Run W.
destruct(Yf6A s t parent entry cursor rv P M Fr H Hi Band PubP Own E Log Run)as(Post&Keep).
split;[exact Post|].
destruct Own as(l&data&count&cap&Pub&Words&Floor&Head&Pos&Fit&Top&Sep).
pose proof Fr as(Parent&Roof&_);change(w2n parent+280<=2965299200)in Roof.
assert(Size:16*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yf69 s t parent entry l data cursor count cap rv M H Hi Floor Pos Fit Top ltac:(change(dimword 64)with 18446744073709551616;lia)Size E Log Pub Words Run)as(Header&Count&End&Stored&Grew).
assert(PubT:Yj t parent 88=panSem.Word l)by(unfold Yj;rewrite Keep by exact PubP;exact Pub).
unfold Ykhm;rewrite Pub,PubT,(proj2(proj2 Words)),(proj2(proj2 Header)).
destruct(count<?cap)eqn:Spare;rewrite !w2n_n2w,!N.mod_small by lia.
- apply N.ltb_lt in Spare;pose proof(Ykhj s t parent l data count cap rv k M E Pub Words Spare ltac:(lia)Run W);lia.
- pose proof(Ykhn _ _ _ _ M Run ltac:(discriminate)W).
assert(B:N.log2 cap<64)by(apply N.log2_lt_pow2;[lia|change(2^64)with(dimword 64);lia]).
unfold Ykhl;rewrite N.log2_double by lia;nia.
Qed.
End QdKv.
Module QdKw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qae Qad Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Qag.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl QPP Qac QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy QDg Qha Qau Qa7 Q8w QtX QgN QTf Qbh Q7n QakI Qakj Qbs QaG QaP Qakm Qao Qaz5 QUA QaMf Ql8 Q84 Qad QPp.
Import QBW QbAG QmX Qag Qcl ProtectedGlobal.
Import Q0O QdKv FrameIterationWork Qlg QgM Qex QaA Qap QbY.
Open Scope N_scope.
Theorem Ykhp {F}(start x t:state 64 F)parent hp(P:footprint)k:mapped start ->YH parent ->YE start parent ->Yn start hp ->w2n hp<=w2n Yy -> (forall a,P a ->w2n a+8<=w2n hp \/w2n parent<=w2n a) ->P(parent+n2w 88)%w ->reached Ydl start YKL x ->Yje x parent P ->evaluate(YKL,x)=(None,t) ->source_work YF YKL x=Some k ->Yje t parent P/\k+Ykhm t parent<=150+Ykhm x parent.
Proof.
intros M Fr Ev Hp Limit Band Pub At Owned Run W.
destruct(YQv _ _ _ _ _ Run W)as(y&i&h&Go&Iw&Step&Hw& ->).
destruct(YCQ _ _ _ _ _ Go Iw)as(vs&body&ls&rt&rv&z&j&Args&Look&Body&Work& -> & ->).
lazymatch type of Go with evaluate(panLang.Call _ ?f ?args,x)=_=>assert(Enter:QJ.entry_call x f args body ls rt)by(exists vs;exact(conj Args(conj Look(Yeqq _ _ _ _ _ Go))))end.
assert(Site:=reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)).
pose proof(path_mapped _ _ _ _ M Site)as Mx.
assert(Check:keeps_key(strlit "ev")Ynd Ydl=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(Yaj _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check Site))Ev)as Ex.
lazymatch type of Args with extra.OPT_MMAP _[_;?arg]=_=>cbn[extra.OPT_MMAP]in Args;change(eval x(Var Global(strlit "ev"))=Some(ValWord parent))in Ex;rewrite Ex in Args;destruct(eval x arg)as[log|]eqn:Log in Args;[injection Args as<-|discriminate Args]end.
assert(Fn:FLOOKUP Yi(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(Yh guestFn_log_append,One)))by(vm_compute;reflexivity).
destruct(two_word_entry x(strlit "log_append")(strlit "e")(strlit "log")(Yh guestFn_log_append)_ body ls rt ltac:(discriminate)Fn(proj1 Mx)Enter)as(-> &e&entry&Arg&Lg).
assert(AtBody:reached Ydl start(Yh guestFn_log_append)(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Site|eapply called_run;exact Enter]. }
destruct(Yf6C start _ _ hp M Hp Limit AtBody(proj1 collection_observers))as(cursor&H&Ord&Hi).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
lazymatch type of AtBody with reached _ _ _ ?u=>set(en:=u)in*end.
assert(Earg:Ya en(strlit "e")parent)by(unfold en,Ya;change(FLOOKUP((FEMPTY|+ (strlit "e",ValWord parent)) |+ (strlit "log",log))(strlit "e")=Some(ValWord parent));rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(Ykho en z parent entry cursor rv P j Mx Fr H Hi ltac:(intros a Read;specialize(Band a Read);lia)Pub Owned Earg Lg Body Work)as(Post&Price).
destruct(YEF _ _ _ _ Step)as(v&_& ->).
split;[exact Post|].
rewrite YaW in Hw;cbn[work_layer]in Hw;injection Hw as<-.
change(1+(8+j)+4+Ykhm z parent<=150+Ykhm en parent).
lia.
Qed.
End QdKw.
Module QdKx.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QdP.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qp5 Qbu Qap Qbe Qa6 QlW.
Local Opaque evaluate.
Import QjF QfC.
Import alignment.
Local Opaque Yi.
Import Qr6 QSX Qkc Qbu.
Import Qao QmX QJ QaP.
Local Opaque Ydr.
Lemma Ykhq F:@Yb9 F YF YKL 3825909825808.
Proof.
refine(@YeF F _ YaOW _ _ _).
change(fst Yaak=Some 3825909825808);rewrite checked_log_copy_prices;reflexivity.
Qed.
End QdKx.
Module QdKy.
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
Import Qb5 QaR Qe3 QU QaA QbY Qap QT QN QQ QmU QaO QJ QdW Qfc Qo8 QJs QHK Qii.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import Qac QaO.
Import Qr6 QSX Qkc Qb5.
Import Qao QaG Ql8 Qae Qad QmX QdKw QdKv QdKN QBW QJ QaP.
Import QJi QdKx QZ.
Local Abbreviation i:=(strlit "i").
Local Abbreviation x:=(strlit "p").
Local Abbreviation b:=(@Var 64 Local x).
Local Abbreviation w:=(8%N).
Local Abbreviation body:=YKL.
Local Abbreviation g:=Yaaj.
Definition Ykhr:=4+3825909825808+155*YIC 8+64*Ykhk.
Theorem credit_scan {F}(start s:state 64 F)parent hp(P:footprint):mapped start ->YH parent ->YE start parent ->Yn start hp ->w2n hp<=w2n Yy -> (forall a,P a ->w2n a+8<=w2n hp \/w2n parent<=w2n a) ->P(parent+n2w 88)%w ->reached Ydl start Yo0 s ->Yje s parent P ->Qb5.Ybr s Yo0 Ykhr.
Proof.
intros M0 Fr Ev Hp Lim Band Pub Site Own r t n E Nt W.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
assert(Must:must i body=Some(x,b,w))by reflexivity.
assert(Fixed:framed x body=true)by reflexivity.
assert(Step:framed_stride i body=Some 1)by reflexivity.
assert(Pos:0<w)by lia.
assert(Small:w<=2^62)by(vm_compute;discriminate).
assert(Q:(exists j,Ya s i j) \/eval s g=None).
{ change((exists j,Ya s i j) \/eval s(Cmp Less(Var Local i) (Var Local(strlit "n")))=None);unfold Ya;cbn[eval];destruct(FLOOKUP(locals s)i)as[[[j]|?|? ?]|];[left;exists j;reflexivity| | |];right;reflexivity. }
destruct Q as[(j0&I0)|Q].
2:{ unfold Yo0 in W;rewrite YaW in W;cbn[work_layer]in W;unfold Yan in W;rewrite Q in W;injection W as<-;unfold Ykhr;change(YF(While g body))with 4;lia. }
set(near:=fun j:N=>YkUB b=Some x/\YkUF s b(j0+n2w j)%w w).
assert(Enough:forall m,(forall j,j<=m ->near j) ->m<YIC w).
{ intros m All;destruct(All 0 ltac:(lia))as(_&a&A&_).
refine(record_room(a+j0*n2w w)%w w m Pos Small _);intros j J;destruct(All j J)as(_&a' &A' &N);rewrite A in A';injection A' as<-.
replace(a+j0*n2w w+n2w(j*w))%w with(a+(j0+n2w j)*n2w w)%w;[exact N|exact(YkTz a j0 j w)]. }
set(rank:=fun(st:state 64 F) (v:N)=>155*(YIC w-v)+Ykhm st parent).
set(inv:=fun(st:state 64 F) (m:N)=>exists v,Ya st i(j0+n2w v)%w/\v<=YIC w/\(forall j,j<v ->near j) /\mapped st/\FLOOKUP(locals st)x=FLOOKUP(locals s)x/\reached Ydl start Yo0 st/\Yje st parent P/\m=rank st v).
assert(Init:inv s(rank s 0)).
{ exists 0;split;[rewrite(proj1 WORD_ADD_0);exact I0|split;[lia|split;[intros;lia|auto 8]]]. }
eapply N.le_trans;[refine(YkcP YF g body inv 3825909825808 _ _ s r t Init E Nt n W)|].
2:{ assert(Max:Ykhm s parent<=64*Ykhk).
{ unfold Ykhm;destruct(Yj _ _ _)as[l];destruct(Yj _ _ _)as[c];apply N.mul_le_mono_r;unfold Ykhl;lia. }
unfold rank,Ykhr;change(YF(While g body))with 4;lia. }
intros st m z res u(v&Idx&Le&Done&Map&Dt&At&Owned& ->)Test NZ Fuel Run OK j J.
pose proof(Ykhq F(dec_clock st)res u j Map Run OK J)as Stop.
pose proof(Yas1 _ _ _ Step(dec_clock st)_ Idx)as Next;rewrite Run in Next.
destruct res as[res|];[destruct res;try lia;destruct Next|].
assert(Rv:near v).
{ destruct(YkUN i _ body(dec_clock st)u x b w Map Idx Must Run)as[Bn N];split;[exact Bn|exact(YkUM(dec_clock st)s b x _ w Bn Dt N)]. }
assert(Lt:v<YIC w)by(apply Enough;intros jj JJ;destruct(N.eq_dec jj v)as[->|D];[exact Rv|apply Done;lia]).
assert(Here:reached Ydl start body(dec_clock st))by exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ _ Test NZ ltac:(lia))).
destruct(Ykhp _ _ _ _ _ _ j M0 Fr Ev Hp Lim Band Pub Here Owned Run J)as(NextOwn&Pay).
change(Ykhm(dec_clock st)parent)with(Ykhm st parent)in Pay.
exists(rank u(v+1));split;[unfold rank;lia|split].
2:{ change(YF(While g body))with 4;unfold rank;lia. }
exists(v+1);split;[rewrite YkU0;exact Next|].
split;[lia|split;[intros j0' J0;destruct(N.eq_dec j0' v)as[->|D];[exact Rv|apply Done;lia]|]].
split;[exact(YI _ _ _ _ Run Map)|split].
- rewrite<-Dt;exact(Ybf _ _ Fixed(dec_clock st)u None Run ltac:(cbn;auto)).
- split;[exact(reached_child _ _ _ _ _ _ At(while_next_run _ _ _ _ _ _ Test NZ ltac:(lia)Run(or_introl eq_refl)))|auto].
Qed.
Example scan_limit:Ykhr=249286797236702. Proof. vm_compute;reflexivity. Qed.
End QdKy.
Module QdKz.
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
Import Qxk Qbgj Qzw QbjF Qat Qcw Qaa Qao Qa3 Qbs Qt4 Qlf QvH QHn Qab QT QQ QJ QcQP QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QQ QJ QcQQ QN QaT.
Import words alignment.
Import QcQP QT Qcw Qaa Qao QQ QJ QcQZ QN Qbs.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QdU QbO Qbb Qiq QN QT QJ QaN Qc4 QQ QaX Qaa QgU QbX Qab Qau Qfq Qa7.
Import Qha ProtectedGlobal.
Import Qao QaT.
Import panSem.
Import Qat QT QQ QJ Qab QN QaT Qao Qa7 Qaa Qau QbaB.
Import panProps.
Import QcQP QcQQ QbLn Qiq Qbgh QbXK Qbsc Qbgj Qt4 Qat QT Q73 Qcw Qaa Qao QQ QJ Qab QcWu QcWq Q7d QcWt QcQr QcQv QN Qa3 Qbs QjZ Qcou Qcos.
Import SiteTracker QbRE Qxk.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qcos Qcow QmX Q85 QaP Qao QQ QRs Q4Y QE7 QeN.
Import SiteTracker Qr6 QT.
Import Qab QJ.
Import QPR Ql8 QN QiV Qzs Qt4 Qaa.
Import QuL QdKo QbF Qa5 QaR QaI Qbr QwA FrameIterationWork.
Open Scope N_scope.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import QcZQ QdKt QdKy QdKs.
Theorem Ykhs(u s:T):mapped u ->Ykhg u ->reached Ydl u(Seq Yo0 Yvg)s ->Qb5.Ybr s Yo0 Ykhr.
Proof.
intros Mp(parent&child&tab&hp&Ev&Kid&Own&Ptr&Lim&Fp&Fc&Below&T0&T1)As.
pose proof Fp as(_&Up&_);change(w2n parent+280<=2965299200)in Up;assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
pose proof(YfQD u parent child Mp Ev Kid ltac:(lia)Fp s As)as Pre.
pose proof(Yf6H u s parent _ Fp Pre Own)as Owns.
refine(credit_scan _ _ parent hp(fun a=>a=(parent+n2w 88)%w)Mp Fp Ev Ptr Lim _ eq_refl(reached_child _ _ _ _ _ _ As(seq_left_run _ _ _))_).
- intros a ->;right;rewrite Yo by lia;lia.
- exact(YieT _ _ _ _(fun a Read=>or_introl Read)Owns).
Qed.
End QdKz.
Module QtJ.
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
Import Qxk Qbgj Qzw QbjF Qat Qcw Qao Qa3 QY Qbs Qt4 Qlf QvH QHn Qab QT QJ QcQP QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QJ QcQQ QN QaT.
Import words alignment.
Import QcQP QT Qcw Qao QJ QcQZ QY QN Qbs.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QdU QbO Qbb Qiq QN QT QJ QaN Qc4 Qav QY QaX Qaq Qaw QaV Qak QgU QaJ QbX Qab Qau Qfq Qa7.
Import Qha ProtectedGlobal.
Import Qao QaT Qaf.
Import panSem.
Import Qat QT QQb QJ Qab QN QaT QnN Qao QcQ Qa7 Qaq Qau QbaB QY Qaw.
Import panProps.
Import QcQP QcQQ QbLn Qiq Qbgh QbXK Qbsc Qbgj Qt4 Qat QT Q73 Qcw Qao QJ Qab QcWu QcWq Q7d QcWt QcQr QcQv QN Qa3 Qbs QY QjZ Qcou Qcos.
Import SiteTracker QbRE Qxk.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qcos QaP Qao QRs QE7 QeN Qr6 Qab.
Import QPR QiV Qzs Qt4 QdKo QbF Qa5 QaR QaI Qbr QwA.
Import QhM Qu7 Q0M Qki QsT QdKs QcO Qdq Qfe Qgr QuL QEb QN QT QJ Qcs Qbu QVM Qap Qcow Qaf QY QbJ Qaq QcH Qaw QdKq Qb6 Qfg Qi6 QuC QbV Qk5 Q8Z Ql8 QaV Qav Qak SiteTracker FrameIterationWork.
Open Scope N_scope.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
  Local Definition round_names:list funname:=Eval vm_compute in grow_preparation 30(source_callees YR).
Local Definition in_round(f:funname):bool:=existsb(fun g=>bool_decide(f=g))round_names.
Local Definition Ykht(f:funname):bool:=in_round f&&negb(bool_decide(f=strlit "htab_union_into")).
Local Definition merge_call(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "incorporate_child_on_success")|_=>false end.
Example round_routes:forallb(YtM[strlit "incorporate_child_on_success"]union_header Ykht)(functions guestAst)=true/\ excludes_site union_header Ykht YR=true/\ forallb(YtM[strlit "finish_child"]merge_call in_round)(functions guestAst)=true/\ excludes_site merge_call in_round YR=true/\ YeI merge_call Qcw.finish_body=List.repeat Ydl 4.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Lemma one_name(f g:funname):named[g]f=true ->f=g.
Proof. unfold named;cbn[existsb];rewrite Bool.orb_false_r;intro H;now apply bool_decide_spec in H. Qed.
Theorem Ykhu {F}(s en:state 64 F):code s=Yi ->reached YR s(Yh guestFn_htab_union_into)en ->exists fin u,reached YR s Qcw.finish_body fin/\reached Qcw.finish_body fin Ydl u/\ reached Ydl u(Yh guestFn_htab_union_into)en.
Proof.
intros C At;destruct round_routes as(R1&R2&R3&R4&Sites).
destruct(YoH _ _ _ R1 YR s _ en C R2 At eq_refl)as(f&c&x&args&b&ls&rt&Nm&Ac&Here&Enter&In).
apply one_name in Nm;subst f.
assert(Mc:merge_call c=true).
{ destruct c;cbn[YN]in Here;try contradiction;destruct Here as[->_];apply bool_decide_spec;reflexivity. }
destruct(YoH _ _ _ R3 YR s _ x C R4 Ac Mc)as(f&c2&x2&args2&b2&ls2&rt2&Nm2&Ac2&Here2&Enter2&In2).
apply one_name in Nm2;subst f.
assert(Fn2:FLOOKUP Yi(strlit "finish_child")=Some([],(Qcw.finish_body,One)))by(vm_compute;reflexivity).
pose proof Enter2 as(vs2&_&Look2&_).
pose proof(Yak x2 _ _ _ _ _ _ _ _(YJ _ _ C _ _ Ac2)Fn2 Look2)as ->.
assert(Afin:reached YR s Qcw.finish_body(set_locals ls2(dec_clock x2))).
{ eapply reached_child;[exact Ac2|].
destruct c2;cbn[YN]in Here2;try contradiction;destruct Here2 as[-> ->];[eapply called_run|eapply bound_run];exact Enter2. }
pose proof(Yc3 merge_call _ _ _ _(YJ _ _ C _ _ Afin)In2 Mc)as Found.
rewrite Sites in Found.
assert(Ec:c=Ydl)by exact(List.repeat_spec _ _ _ Found);subst c.
exists(set_locals ls2(dec_clock x2)),x;split;[exact Afin|split;[exact In2|]].
eapply reached_trans;[|exact In].
eapply reached_child;[apply reached_root|].
destruct Here as[_ E];rewrite<-E in Enter;eapply called_run;exact Enter.
Qed.
  Theorem Ykhv:YmA YR(Yh guestFn_htab_union_into)Ykes.
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _(Ymk 2 _ YkhH)(Yae _ _(Ymk 2 _ YcE)(Ymk 2 _ YeR))))).
intros input ctxt s0 k(D&Open&Facts&Meter&_)s At en r t j Inside Men Run Good Work.
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts,Open,Meter;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as Bs.
destruct(Ygb(set_clock(k+2)s0)M Bs(Ygc _(proj1 M)Sites))as(U&P).
set(start:=set_clock(k+2)s0)in*.
destruct(Ycn _ _ _ U P)as(U1&P1).
destruct(Ycn _ _ _ U1 P1)as(U2&P2).
pose proof Meter as(Tr&Hist).
destruct(Hist 0 U1 P1)as((_&Inn) &Above0).
destruct(Hist 1 U2 P2)as(_&Above1).
pose proof(proj1(proj2 Above0))as Heads1;pose proof(proj2(proj2 Above0))as Clean0.
pose proof(proj1(proj2 Above1))as Heads2.
destruct(Inn(N.le_0_l _))as(_&Setters&Auth&_).
assert(Roots1:YQc start(0+1))by(intros q Late R;exact(YHZ input ctxt s0(k+2)(0+1)D(Yiv _ _ Setters) (proj1(YmU start 0(0+1)ltac:(lia)Auth)) (Tr _ U1 P1)U1 P1 q ltac:(lia)R)).
assert(Roots2:YQc start(1+1))by(intros q Late R;exact(Roots1 q ltac:(lia)R)).
pose proof(Yj3O input ctxt s0(k+2)1 D U2 P2 Roots2 Heads2 Open)as Made.
pose proof(Yj3F input ctxt s0(k+2)0 D Heads1 Made)as Facts0.
assert(Lv:Ykhd start).
{ intros head pre Hd Px On Late Op.
pose proof(Yay _ _ _ _(Qcs.Yck head pre Px))as Bd;change(clock pre<=clock head)in Bd.
destruct(Open head Hd ltac:(lia)Op)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&Live&_&Keep&Active&_).
destruct(Keep pre Px On Late)as(His&_).
destruct(Active pre His On Late)as((Bank&_) & (Pack&_) &_);exact(conj Bank Pack). }
assert(St:Ykhe start).
{ intros head pre Hd Px On Late Dn;exact(Yj3M input ctxt s0(k+2)0 head pre D U1 P1 Roots1 Heads1 Hd Dn Px On ltac:(lia)). }
destruct(Ykhu s en(YJ _ _(proj1 M:code(set_clock k s0)=Yi)_ _ At)Inside)as(fin&u&Fin&Vu&Ven).
pose proof(Yju 2 _ _ _ _(reached_trans _ _ _ _ _ _ At Fin))as LF.
destruct(Ykhf input ctxt s0(k+2)(YdX 2 fin)(YdX 2 u)(YdX 2 en)D Heads1 Facts0 Clean0 U1 P1 Lv St LF(N.le_add_l _ _) (Yju 2 _ _ _ _ Vu)(Yju 2 _ _ _ _ Ven))as(src&count&Src&Cell&Small).
refine(N.le_trans _ _ _(counted_union_work en src count YkhN Men Src Cell Small eq_refl r t j Run Good Work)_).
vm_compute;discriminate.
Qed.
  Local Definition Ykhw:list funname:=Eval vm_compute in grow_preparation 30(source_callees(Yh guestFn_set_delegation)).
Local Definition Ykhx(f:funname):bool:=existsb(fun g=>bool_decide(f=g))Ykhw.
Example signing_routes:forallb(YaG union_header Ykhx)(functions guestAst)=true/\excludes_site union_header Ykhx(Yh guestFn_set_delegation)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ykhy:YmA(Yh guestFn_set_delegation)(Yh guestFn_htab_union_into)Ykes.
Proof.
refine(Ybn _ _ _ YcE).
intros input ctxt s0 k Facts s At en r t j Inside;exfalso.
unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct signing_routes as(R1&R2).
pose proof(YaS _ _ R1 _ _ _ _(YJ _ _(proj1 M:code(set_clock k s0)=Yi)_ _ At)R2 Inside)as No;discriminate No.
Qed.
  Theorem Ykhz:YmA YR(Yh guestFn_destroy_storage)YCf -> (forall F,@Yb9 F YF(Yh guestFn_calculate_blob_gas_price)6000000000000100) ->YkhW.
Proof. intros A C;exact(YkhY YR A Ykhv C). Qed.
Theorem Yki0:YmA(Yh guestFn_set_delegation)(Yh guestFn_destroy_storage)YCf -> (forall F,@Yb9 F YF(Yh guestFn_calculate_blob_gas_price)6000000000000100) ->YkhX.
Proof. intros A C;exact(YkhY(Yh guestFn_set_delegation)A Ykhy C). Qed.
End QtJ.
Module QdL0.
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
Import Qxk Qbgj Qzw QbjF Qat Qcw Qao Qa3 QY Qbs Qt4 Qlf QvH QHn Qab QT QJ QcQP QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QJ QcQQ QN QaT.
Import words alignment.
Import QcQP QT Qcw Qao QJ QcQZ QY QN Qbs.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QdU QbO Qbb Qiq QN QT QJ QaN Qc4 Qav QY QaX Qaq QaV Qak QgU QbX Qab Qau Qfq Qa7.
Import Qha ProtectedGlobal.
Import Qao QaT Qaf.
Import panSem.
Import Qat QT QJ Qab QN QaT Qao Qa7 Qaq Qau QbaB QY.
Import panProps.
Import QcQP QcQQ QbLn Qiq Qbgh QbXK Qbsc Qbgj Qt4 Qat QT Q73 Qcw Qao QJ Qab QcWu QcWq Q7d QcWt QcQr QcQv QN Qa3 Qbs QY QjZ Qcou Qcos.
Import SiteTracker QbRE Qxk.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qcos QmX QaP Qao QRs QE7 QeN Qr6 Qab.
Import QPR QiV Qzs Qt4 QdKo QbF Qa5 QaR QaI Qbr QwA.
Import QhM QdKs Qgr QuL QEb QN QT QJ Qcow Qaf QY QbJ Qaq Qfg QuC Ql8 QaV Qav Qak SiteTracker FrameIterationWork.
Open Scope N_scope.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import QmX QtJ.
Local Abbreviation merge_site:=(Seq Yo0 Yvg).
Local Definition log_site(p:prog 64):bool:=match p with|Seq(While _(Seq(panLang.Call _ f _)_))_=>bool_decide(f=strlit "log_append") |_=>false end.
Local Abbreviation in_round:=QtJ.in_round.
Local Abbreviation merge_call:=QtJ.merge_call.
Example log_routes:forallb(YtM[strlit "incorporate_child_on_success"]log_site in_round)(functions guestAst)=true/\ excludes_site log_site in_round YR=true/\ forallb(YtM[strlit "finish_child"]merge_call in_round)(functions guestAst)=true/\ excludes_site merge_call in_round YR=true/\ YeI merge_call Qcw.finish_body=List.repeat Ydl 4.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Theorem Yki1 {F}(s en:state 64 F):code s=Yi ->reached YR s merge_site en ->exists fin u,reached YR s Qcw.finish_body fin/\reached Qcw.finish_body fin Ydl u/\ reached Ydl u merge_site en.
Proof.
intros C At;destruct log_routes as(R1&R2&R3&R4&Sites).
destruct(YoH _ _ _ R1 YR s _ en C R2 At eq_refl)as(f&c&x&args&b&ls&rt&Nm&Ac&Here&Enter&In).
apply one_name in Nm;subst f.
assert(Mc:merge_call c=true).
{ destruct c;cbn[YN]in Here;try contradiction;destruct Here as[->_];apply bool_decide_spec;reflexivity. }
destruct(YoH _ _ _ R3 YR s _ x C R4 Ac Mc)as(f&c2&x2&args2&b2&ls2&rt2&Nm2&Ac2&Here2&Enter2&In2).
apply one_name in Nm2;subst f.
assert(Fn2:FLOOKUP Yi(strlit "finish_child")=Some([],(Qcw.finish_body,One)))by(vm_compute;reflexivity).
pose proof Enter2 as(vs2&_&Look2&_).
pose proof(Yak x2 _ _ _ _ _ _ _ _(YJ _ _ C _ _ Ac2)Fn2 Look2)as ->.
assert(Afin:reached YR s Qcw.finish_body(set_locals ls2(dec_clock x2))).
{ eapply reached_child;[exact Ac2|].
destruct c2;cbn[YN]in Here2;try contradiction;destruct Here2 as[-> ->];[eapply called_run|eapply bound_run];exact Enter2. }
pose proof(Yc3 merge_call _ _ _ _(YJ _ _ C _ _ Afin)In2 Mc)as Found.
rewrite Sites in Found.
assert(Ec:c=Ydl)by exact(List.repeat_spec _ _ _ Found);subst c.
exists(set_locals ls2(dec_clock x2)),x;split;[exact Afin|split;[exact In2|]].
eapply reached_trans;[|exact In].
eapply reached_child;[apply reached_root|].
destruct Here as[_ E];rewrite<-E in Enter;eapply called_run;exact Enter.
Qed.
End QdL0.
Module QMm.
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
Import Qxk Qbgj Qzw QbjF Qat Qcw Qao Qa3 QY Qbs Qt4 Qlf QvH QHn Qab QT QQ Qac QJ QcQP QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QQ QJ QcQQ QN QG QaT.
Import words alignment.
Import QcQP Qac QT Qcw Qao QQ QJ QcQZ QY QN QG Qbs.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QdU QbO Qbb Qiq QN QT QJ QaN Qc4 QQ QY QaX QG Qaw QgU QaJ QbX Qab Qau Qfq Qa7.
Import Qha ProtectedGlobal.
Import Qao Qac QaT Qaf.
Import panSem.
Import Qat QT QQ QQb Qac QJ Qab QN QaT QnN Qao QG QcQ Qa7 Qau QbaB QY Qaw.
Import panProps.
Import QcQP QcQQ QbLn Qiq Qbgh QbXK Qbsc Qbgj Qt4 Qat QT Q73 Qcw Qao QQ QJ Qab QcWu QcWq Q7d QcWt QcQr QcQv QN QG Qa3 Qbs QY Qac QjZ Qcou Qcos.
Import SiteTracker QbRE Qxk.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qcos QmX Qac QaP Qao QRs QE7 QeN Qr6 Qab.
Import QPR QiV Qzs Qt4 QdKo QbF Qa5 QaR QaI Qbr QwA.
Import Qu7 QdKs QcN QcO Qdq Qfe Qgr QuL QEb QN QT QJ QQ Qcs QaA Qcow Qaf QY QbJ QcH Qaw QdKq Qb6 Qfg Qi6 QuC QbV SiteTracker FrameIterationWork.
Open Scope N_scope.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import QdKz QdKt QdL0 QdKy QmX.
Theorem YZK:covered_starts(fun _ _ s0 k=>forall s,reached QG.entry_call(set_clock k s0)YR s ->forall en,reached YR s(Seq Yo0 Yvg)en ->Qb5.Ybr en Yo0 Ykhr).
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _(Ymk 2 _ YkhH)(Yae _ _(Ymk 2 _ YcE)(Ymk 2 _ YeR))))).
intros input ctxt s0 k(D&Open&Facts&Meter&_)s At en Inside.
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts,Open,Meter;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as Bs.
destruct(Ygb(set_clock(k+2)s0)M Bs(Ygc _(proj1 M)Sites))as(U&P).
set(start:=set_clock(k+2)s0)in*.
destruct(Ycn _ _ _ U P)as(U1&P1).
destruct(Ycn _ _ _ U1 P1)as(U2&P2).
pose proof Meter as(Tr&Hist).
destruct(Hist 0 U1 P1)as((_&Inn) &Above0).
destruct(Hist 1 U2 P2)as(_&Above1).
pose proof(proj1(proj2 Above0))as Heads1;pose proof(proj2(proj2 Above0))as Clean0.
pose proof(proj1(proj2 Above1))as Heads2.
destruct(Inn(N.le_0_l _))as(_&Setters&Auth&_).
assert(Roots1:YQc start(0+1))by(intros q Late R;exact(YHZ input ctxt s0(k+2)(0+1)D(Yiv _ _ Setters) (proj1(YmU start 0(0+1)ltac:(lia)Auth)) (Tr _ U1 P1)U1 P1 q ltac:(lia)R)).
assert(Roots2:YQc start(1+1))by(intros q Late R;exact(Roots1 q ltac:(lia)R)).
pose proof(Yj3O input ctxt s0(k+2)1 D U2 P2 Roots2 Heads2 Open)as Made.
pose proof(Yj3F input ctxt s0(k+2)0 D Heads1 Made)as Facts0.
assert(Lv:Ykhd start).
{ intros head pre Hd Px On Late Op.
pose proof(Yay _ _ _ _(Qcs.Yck head pre Px))as Bd;change(clock pre<=clock head)in Bd.
destruct(Open head Hd ltac:(lia)Op)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&Live&_&Keep&Active&_).
destruct(Keep pre Px On Late)as(His&_).
destruct(Active pre His On Late)as((Bank&_) & (Pack&_) &_);exact(conj Bank Pack). }
assert(St:Ykhe start).
{ intros head pre Hd Px On Late Dn;exact(Yj3M input ctxt s0(k+2)0 head pre D U1 P1 Roots1 Heads1 Hd Dn Px On ltac:(lia)). }
destruct(Yki1 s en(YJ _ _(proj1 M:code(set_clock k s0)=Yi)_ _ At)Inside)as(fin&u&Fin&Vu&Ven).
pose proof(Yju 2 _ _ _ _(reached_trans _ _ _ _ _ _ At Fin))as LF.
pose proof(Ykhh input ctxt s0(k+2)(YdX 2 fin)(YdX 2 u)D Heads1 Facts0 Clean0 U1 P1 Lv St LF(N.le_add_l _ _) (Yju 2 _ _ _ _ Vu))as Ready.
exact(Ykhs u en(path_mapped _ _ _ _(M:mapped(set_clock k s0)) (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Fin Vu)))Ready Ven).
Qed.
End QMm.
Module QL5.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qg1 QaA Qap QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork QbQ Qv2 Qa3 Qe7.
Import Qgr QlF QAQ QaR Qb5 QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QAR Qc6 QBU QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QBd QB5 QBM QBR.
Import QzC QkB Qki Qfc FrameIterationWork Qbe.
Import QCw.
Import QiX QcL QDA.
Import QmH QmX QdKy.
Definition YNw:=Yh guestFn_incorporate_child_on_success.
Definition Yki2:=Seq Yo0 Yvg.
Definition Yki3 n(p:prog 64):option N:=match p with|Seq(While _ _)_=>Some(1+(Ykhr+n)) |_=>None end.
Lemma Yki4 n:marked_regions(Yki3 n)YNw=[(Yki2,1+(Ykhr+n))].
Proof. reflexivity. Qed.
Definition Yki5:N:=108292931407104013113.
Definition Yki6:N:=108293180693901249945.
Definition Yki7 m:=Ydr(YaN m)Yvg.
Definition Yki8 m:=region_quote(Yki3 Yki5) (fun _ _=>None) (YaN m)YNw.
Lemma YkQ1:let m:=Yb8 Yfe in andb(Qki.Yei(Yki7 m)Yki5) (Qki.Yei(Yki8 m)Yki6)=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque region_quote YaN Yb8 normal_quote_using Yvg.
Lemma Yki9 {F} p q a b(s:state 64 F) :mapped s ->Qb5.Ybr s p a -> (forall u,evaluate(p,s)=(None,u) ->Qb5.Ybr u q b) ->Qb5.Ybr s(Seq p q) (1+(a+b)).
Proof.
intros M left right r t k E good W.
rewrite YaW in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaW in W;destruct(YaD YF p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(left _ _ _ L good J);injection W as<-;change(1+j<=1+(a+b));lia.
- destruct(YaD YF q u)as[h H];rewrite H in W.
pose proof(left _ _ _ L ltac:(discriminate)J).
pose proof(right u eq_refl _ _ _ E good H).
injection W as<-;change(1+(j+h)<=1+(a+b));lia.
Qed.
Theorem YkiA {F} root(start:state 64 F):List.Forall(Ya9 root start)Yfe -> (forall s,reached root start Yki2 s ->Qb5.Ybr s Yo0 Ykhr) ->Yb0 root start YNw Yki6.
Proof.
intros G Log.
pose proof(YHA _ _ _ G)as Env.
destruct(proj1(andb_true_iff _ _)YkQ1)as[H1 H2].
pose proof(Qki.YeG _ _ H1)as Tail;unfold Yki7 in Tail.
pose proof(Qki.YeG _ _ H2)as Quote;unfold Yki8 in Quote.
refine(Y4f(Yki3 Yki5) (fun _ _=>None)_(reached root start) (fun _=>true) (fun p s q u _ _ R B=>reached_child _ _ _ _ _ _ R B)Env _ _ _ _ Quote).
- apply YSN;rewrite Yki4;intros q a[E|[]];injection E as<- <-.
intros s r t k At M.
refine(Yki9 Yo0 Yvg Ykhr Yki5 s M(Log s At)_ r t k).
intros u L rr tt jj.
refine(YND root start _ _ Env Yvg Yki5(YSo _)_ u rr tt jj _ _).
+change(Ydr(YaN(Yb8 Yfe))Yvg=Some Yki5);exact Tail.
+exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ L)).
+exact(YI _ _ _ _ L M).
- unfold YNw;cbv[Yh guestFn_incorporate_child_on_success body];cbn[context_checks];repeat split;intros;discriminate.
Qed.
End QL5.
Module QDP.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qg1 Qky QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QlF QAQ QaR QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QAR Qc6 QBU Qyh QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QBd QyV QB5 QBM QBR QfM.
Import QzC QkB Qki Ql7 Qfc FrameIterationWork.
Import QCw.
Import QiX Qln QdW QDA Qf5 QcL.
Import words.
Definition split_all:list rng:=[(0,31);(32,63);(64,83);(84,84);(85,85);(86,95);(96,159);(160,164);(165,239);(240,240);(241,241);(242,242);(243,243);(244,244);(245,245);(246,253);(254,2^64-1)].
Definition YFc:list(mlstring*list rng):=Eval vm_compute in[(strlit "start_child",[top;(2,2);top;top;top;top;top;top])]++List.map(fun f=>(strlit f,tops f)) ["generic_create";"op_create";"op_create2"].
Definition split_rows m:=Yff round_rate(known m sharp_rows)Yfb 200 YFc(hot_rows++Ykf0 round_rate m).
Definition YkiB:N:=190449326950711034165.
Lemma split_checked:let m:=Yb8 Yfe in Yyg round_rate m(split_rows m)split_all=Some YkiB.
Proof. vm_cast_no_check(eq_refl(Some YkiB)). Qed.
Lemma YkiC {F} (s:state 64 F)x l:covers 0 l=true ->exists a,List.In a l/\knows s[(x,a)].
Proof.
intros Cv.
assert(Kn:exists a,List.In a l/\knows s[(x,a)]).
{ destruct(FLOOKUP(locals s)x)as[v|]eqn:V.
- assert(In0:exists a,List.In a l/\ranged a v).
{ destruct v as[[w0]|?|? ?];[|exists(List.hd top l);destruct l;[discriminate Cv|split;[left;reflexivity|exact I]]|exists(List.hd top l);destruct l;[discriminate Cv|split;[left;reflexivity|exact I]]].
destruct(YkUf l 0(w2n w0)Cv ltac:(lia)ltac:(pose proof(w2n_lt w0)as Lt;change(dimword 64)with 18446744073709551616 in Lt;lia))as(a&Ia&Ha);exists a;split;[exact Ia|exact Ha]. }
destruct In0 as(a&Ia&Ra);exists a;split;[exact Ia|];intros y b u A L;cbn[rassoc]in A;destruct(YdD y x)as[->|];[|discriminate A].
injection A as<-;rewrite V in L;injection L as<-;exact Ra.
- exists(List.hd top l);split;[destruct l;[discriminate Cv|left;reflexivity]|].
intros y b u A L;cbn[rassoc]in A;destruct(YdD y x)as[->|];[rewrite V in L;discriminate L|discriminate A]. }
exact Kn.
Qed.
Local Opaque walk known Yb8 Yfb.
Lemma split_cost {F} root(start:state 64 F)m R n: (forall f args out,known m sharp_rows f args=Some out ->Yw6 root start f args out) ->List.Forall(Ycq round_rate root start)R ->Yyg round_rate m R split_all=Some n ->YbF round_rate root start(Yh guestFn_op_dispatch)n.
Proof.
intros A B C s Site M H r t k Run Nt W.
destruct(YkiC s(strlit "op")split_all eq_refl)as(a&Ia&Kn).
destruct(YDW(YJk round_rate m R)split_all n a C Ia)as(j&Q&Le).
unfold YJk in Q.
destruct(walk_ok round_rate _ Yfb R root start A(YjR root start)B 200%nat _ _ _ s Q Site M H Kn r t k Run Nt W)as(Pay&Out).
split;[lia|exact Out].
Qed.
Theorem YkiD {F} root(start:state 64 F):List.Forall(Ya9 root start)Yfe ->Ycu witness_rate root start(QfM.Ybu hot_layers) ->YbF round_rate root start(Yh guestFn_op_dispatch)YkiB.
Proof.
intros G E.
refine(split_cost root start _ _ _(Yi1 _ _ _ G)_ split_checked).
unfold split_rows;apply Ynw;[exact(Yi1 _ _ _ G)|apply YjR|].
apply List.Forall_app;split;[exact(hot_valid _ _ E)|exact(Ykf2 _ _ _ _ G)].
Qed.
End QDP.
Module Qu1.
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
Import Qbb QT Qao QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa6 QuP QbY.
Import QcX Qab.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qg1 QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork QbQ Qv2 Qa3 Qe7.
Import QcO Qgr QlF QAQ QaR QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QAR QBU QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QBd QyV QB5 QBM QBR QfM.
Import QzC QkB Qki Ql7 Qfc FrameIterationWork Qbe.
Import QCw.
Import QiX QpF QcL Qka QDA.
Import QcX QtY QMi Qf5.
Import Quy QMm QL5 QDP.
Definition YkiE:=(strlit "incorporate_child_on_success",Yki6)::Yfe.
Definition YkiF:N:=348951820471369690961.
Lemma YkiG:Ydr(YaN(Yb8 YkiE))Ybq=Some YkiF.
Proof. vm_cast_no_check(eq_refl(Some YkiF)). Qed.
Definition select_quote:=paid_quote(YaN(Yb8 Yfe)) [(dispatch_name,YkiB)]Ye2.
Definition select_flat:N:=190449326950711034296.
Local Transparent Yi guestAst.
Lemma select_computed:select_quote=Some select_flat.
Proof. vm_cast_no_check(eq_refl(Some select_flat)). Qed.
Definition YkiH:=2+(1+(28+YkiF)).
Local Opaque normal_quote_using Yb8 YaN Ybq.
Theorem YkiI:YjJ Yfe ->YAy round_rate YR YkiH.
Proof.
intro Given;refine(Ybn _ _ _(Yae _ _ Given(Yae _ _ hot_environment YZK))).
intros input ctxt s0 k(G&E&Logs)s At M H.
specialize(G s At).
assert(B:Ycu witness_rate YR s(QfM.Ybu hot_layers)).
{ intros f ps body rt n D Q;exact(YiE _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
assert(P:Ycu round_rate YR s(QfM.Ybu[(dispatch_name,YkiB)])).
{ apply Yz8.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite YXZ in D;injection D as _<- _;exact(YkiD _ _ G B). }
pose proof(YHA _ _ _ G)as Env.
assert(G2:List.Forall(Ya9 YR s)YkiE).
{ constructor;[|exact G].
refine(Yeq _ _ "incorporate_child_on_success" YNw Yki6 _(YkiA _ _ G(Logs s At))).
vm_compute;reflexivity. }
pose proof(YHA _ _ _ G2)as Env2.
assert(Sq:reached YR s(Seq Ye2 Ybq) (YaX s)).
{ refine(reached_child _ _ _ _ _ _(reached_root _ _) (QJ.dec_run(strlit "done")One(panLang.Const(n2w 0)) (Seq Ye2 Ybq)s(ValWord(n2w 0))eq_refl eq_refl)). }
refine(dec_at round_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq Ye2 Ybq) (1+(28+YkiF))eq_refl _).
refine(YX7 _ s select_flat YkiF _(proj1 M)M H _(N.le_refl _)_ _).
- vm_compute;discriminate.
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P select_computed _(reached_child _ _ _ _ _ _ Sq(seq_left_run _ _ _))M H).
- intros u L Hu.
assert(Fl:floor_ok Ybq=true)by(vm_compute;reflexivity).
refine(Ys1 round_rate YR s _ _ Fl _ u(reached_child _ _ _ _ _ _ Sq(seq_right_run _ _ _ _ L)) (YI _ _ _ _ L(M:mapped(YaX s)))Hu).
refine(YND YR s _ _ Env2 Ybq YkiF(YSo _)_).
change(Ydr(YaN(Yb8 YkiE))Ybq=Some YkiF).
exact YkiG.
Qed.
End Qu1.
Module Qu4.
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
Import Qbb QT Qao QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa6 QuP QbY.
Import Qab.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qg1 QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork QbQ Qv2 Qa3 Qe7.
Import Qgr QlF QAQ QaR QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QAR QBU Qyh QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QBd QB5 QBM QBR.
Import QzC QkB Qki Ql7 Qfc FrameIterationWork Qbe.
Import QCw.
Import QiX Qln QcL QDA.
Import QMi Qf5.
Import Quy QL5 QDP Qu1.
Definition YNm:=List.map(fun f=>(strlit f,tops f)) ["set_code";"create_finish";"finish_child"].
Definition exit_rows m:=Yff round_rate(known m sharp_rows)Yfb 200 YNm[].
Definition exit_cost m:=walk round_rate(known m sharp_rows)Yfb(exit_rows m)200[]Ybq.
Definition exit_flat:N:=162441735324450576226.
Lemma exit_checked:Yei(exit_cost(Yb8 YkiE))exit_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque normal_quote_using Yb8 YaN Ybq walk known Yfb.
Lemma exit_paid {F} root(start:state 64 F):List.Forall(Ya9 root start)YkiE ->YbF round_rate root start Ybq exit_flat.
Proof.
intros G s At M H.
refine(walk_ok round_rate _ Yfb _ root start(Yi1 _ _ _ G) (YjR root start)_ 200%nat _[]_ s(YeG _ _ exit_checked)At M H _).
- unfold exit_rows;apply Ynw;[exact(Yi1 _ _ _ G)|apply YjR|constructor].
- intros x a v A;discriminate A.
Qed.
Definition exit_price:=2+(1+(select_flat+5)).
End Qu4.
Module QdL1.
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
Import QaR Qe3 QaA QbY Qap QT QN QdW QsF QrR QoU Qkw Qe7 Qbu.
Open Scope N_scope.
Local Opaque evaluate Yi source_work YtB.
  Import QcJV.
Lemma key_budget F:@Yb9 F YF(Yh guestFn_sk_make)1700.
Proof.
refine(Yhx9[(strlit "memcpy",_)]20 _[strlit "addr";strlit "key"]_ _ _);[tables;exact(Y7V F)|].
intros[|a[|b[|? ?]]]w kx L Hx;try discriminate L;clear L.
destruct a as[[?]|?|? ?],b as[[?]|?|? ?];unfold guestFn_sk_make;walk.
all:apply Hx;unfold after,YiH in*;change(w2n(n2w(a:=64)20))with 20 in*;change(w2n(n2w(a:=64)32))with 32 in*;lia.
Qed.
End QdL1.
Module QdL2.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qaz QQ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QbAH Qjs Qeg QT7.
Import Parameters.
Import Qdk QdJz Qnr Qau Qc6 QcL QbY Qap QaA QJ.
Open Scope N_scope.
Import QdK0 QdL1 QVM.
Definition YkiJ:=match YkTH with DecCall _ _ _ _ p=>p|_=>Skip end.
Definition YkiK:=match YkiJ with Seq p _=>p|_=>Skip end.
Definition YkiL:=match YkiK with If e _ _=>e|_=>Const(n2w 0)end.
Definition mark_bind:=match YkiK with If _ p _=>p|_=>Skip end.
Definition mark_args:=match mark_bind with DecCall _ _ _ _(Call _ _ xs)=>xs|_=>[]end.
Definition YkiM:prog 64:=Call(Some(None,None))(strlit "htab_set")mark_args.
Lemma mark_shape:mark_bind=DecCall(strlit "k")One(strlit "sk_make")[Var Local(strlit "addr");RField 1(Var Local(strlit "s"))]YkiM.
Proof. reflexivity. Qed.
Theorem YkiN {F} root(start s t:state 64 F)k rate:YkZZ root start ->reached root start YkiM s ->mapped s ->12<=rate ->evaluate(YkiM,s)=(None,t) ->source_work YF YkiM s=Some k ->k+rate*room t<=60728+rate*room s.
Proof.
intros P At M Rate Run Work.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&rv&z&Args&Look&Exec&_& ->).
rewrite(proj1 M)in Look;lookup_merge_table_body Look(Yh guestFn_htab_set).
assert(Entry:QJ.entry_call s(strlit "htab_set")mark_args(Yh guestFn_htab_set)ls rt).
{ exists vs;split;[exact Args|rewrite(proj1 M);exact(conj Look(Ykw _ _ _ _ Run))]. }
destruct(P _(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ Entry)))as(hp&row&Ready).
destruct(Y2p _ _ _ Look)as(tab&key&val&_&T&K&V).
set(en:=set_locals ls(dec_clock s))in*.
destruct(YaD YF(Yh guestFn_htab_set)en)as(j&J).
pose proof(YkZX en z hp row(Word val)rv j rate Ready V Rate Exec J)as Cost.
pose proof(YkZY _(proj1(proj2(proj2(proj2(proj2(proj2 Ready)))))))as Flat.
unfold YkiM in Work;rewrite YaW in Work;cbn[work_layer]in Work;unfold Yhk in Work.
rewrite Args,(proj1 M),Look in Work;fold en in Work;rewrite(proj2(N.eqb_neq _ _)(Ykw _ _ _ _ Run)),Exec,J in Work;injection Work as<-.
change(7+(j+0)+rate*room z<=60728+rate*room en);lia.
Qed.
Theorem YkiO {F} root(start s t:state 64 F)k rate:YkZZ root start ->reached root start mark_bind s ->mapped s ->has_heap s ->12<=rate ->evaluate(mark_bind,s)=(None,t) ->source_work YF mark_bind s=Some k ->k+rate*room t<=62432+rate*room s.
Proof.
intros P At M Heap Rate E W;rewrite mark_shape in At,E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|];rewrite fix_clock_evaluate in E.
assert(Entry:QJ.entry_call s(strlit "sk_make")[Var Local(strlit "addr");RField 1(Var Local(strlit "s"))]b ls rt).
{exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]. }
rewrite(proj1 M)in L;lookup_merge_table_body L(Yh guestFn_sk_make).
set(entry:=set_locals ls(dec_clock s))in*.
destruct(evaluate(_,entry))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Shapes;[|discriminate E].
apply Bool.andb_true_iff in Shapes as(S1&S2);apply bool_decide_spec in S1,S2.
lazymatch type of E with context[evaluate(YkiM,?st)]=>set(cont:=st)in*end.
destruct(evaluate(YkiM,cont))as[o u]eqn:Q;injection E as -> <-.
destruct(YaD YF(Yh guestFn_sk_make)entry)as(j&J);rewrite J in W.
destruct(YaD YF YkiM cont)as(h&H);rewrite H in W;injection W as<-.
assert(C:reached root start YkiM cont)by(eapply reached_child;[exact At|eapply continuation_run;eassumption]).
pose proof(YkiN root start cont u h rate P C(YI _ _ _ _ B M)Rate Q H).
pose proof(key_budget F entry _ _ j M B ltac:(discriminate)J).
assert(D:rate*room cont<=rate*room s)by(exact(N.mul_le_mono_l _ _ rate(proj1(YeC(Yh guestFn_sk_make)entry z _ eq_refl M Heap B eq_refl)))).
change(4+(j+h)+rate*room u<=62432+rate*room s);lia.
Qed.
End QdL2.
Module QdL3.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ QlH.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QaDs QaZ QbAH Qeg QT7 QI4.
Import Parameters.
Import Qnr Qau Qc6 QcL QbY Qap QaA QJ.
Open Scope N_scope.
Import QdK0 Qbe.
Import QdL2 QVM.
Lemma YkiP:YkiJ=Seq YkiK Ybka.
Proof. reflexivity. Qed.
Lemma YkiQ:YkiK=If YkiL mark_bind Skip.
Proof. reflexivity. Qed.
Lemma YkiR:YkTH=DecCall(strlit "s")(Comb[One;One;One])(strlit "htab_item") [Var Local(strlit "inner");Var Local(strlit "i")]YkiJ.
Proof. reflexivity. Qed.
Lemma select_credit {F} root(start s t:state 64 F)k rate:YkZZ root start ->reached root start YkiK s ->mapped s ->has_heap s ->12<=rate ->evaluate(YkiK,s)=(None,t) ->source_work YF YkiK s=Some k ->k+rate*room t<=62437+rate*room s.
Proof.
intros P A M Heap Rate E W;rewrite YkiQ in A,E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite YaW in W;cbn[work_layer]in W.
destruct(eval s YkiL)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ A(branch_run _ mark_bind Skip s w G))as At.
destruct(negb _).
- rewrite<-YaW in W.
destruct(YaD YF mark_bind s)as(j&J);rewrite J in W;injection W as<-.
pose proof(YkiO root start s t j rate P At M Heap Rate E J).
change(5+j+rate*room t<=62437+rate*room s);lia.
- rewrite evaluate_eqn in E;injection E as<-;injection W as<-.
change(6+rate*room s<=62437+rate*room s);lia.
Qed.
Lemma YkiS {F} root(start s t:state 64 F)k rate:YkZZ root start ->reached root start YkiJ s ->mapped s ->has_heap s ->12<=rate ->evaluate(YkiJ,s)=(None,t) ->source_work YF YkiJ s=Some k ->k+rate*room t<=62442+rate*room s.
Proof.
intros P A M Heap Rate E W;rewrite YkiP in A,E,W.
destruct(Ya1 _ _ _ _ E)as(u&L&R).
rewrite YaW in W;cbn[work_layer]in W;rewrite L,<- !YaW in W.
destruct(YaD YF YkiK s)as(j&J).
destruct(YaD YF Ybka u)as(h&H).
rewrite J,H in W;injection W as<-.
pose proof(select_credit root start s u j rate P(reached_child _ _ _ _ _ _ A(seq_left_run _ _ _))M Heap Rate L J).
pose proof(YeF Yvu Yzf Ybka 4 eq_refl u _ _ h(YI _ _ _ _ L M)R ltac:(discriminate)H).
assert(Same:room t=room u)by(unfold room;rewrite(proj2(Yb8O Ybka eq_refl _ _ R));reflexivity).
change(1+(j+h)+rate*room t<=62442+rate*room s);rewrite Same;lia.
Qed.
Theorem row_credit {F} root(start s t:state 64 F)k rate:YkZZ root start ->reached root start YkTH s ->mapped s ->has_heap s ->12<=rate ->evaluate(YkTH,s)=(None,t) ->source_work YF YkTH s=Some k ->k+rate*room t<=62498+rate*room s.
Proof.
intros P At M Heap Rate E W;rewrite YkiR in At,E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|];rewrite fix_clock_evaluate in E.
assert(Entry:QJ.entry_call s(strlit "htab_item")[Var Local(strlit "inner");Var Local(strlit "i")]b ls rt).
{exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]. }
rewrite(proj1 M)in L;lookup_merge_table_body L(Yh guestFn_htab_item).
set(entry:=set_locals ls(dec_clock s))in*.
destruct(evaluate(_,entry))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Shapes;[|discriminate E].
apply Bool.andb_true_iff in Shapes as(S1&S2);apply bool_decide_spec in S1,S2.
lazymatch type of E with context[evaluate(YkiJ,?st)]=>set(cont:=st)in*end.
destruct(evaluate(YkiJ,cont))as[o u]eqn:Q;injection E as -> <-.
destruct(YaD YF(Yh guestFn_htab_item)entry)as(j&J);rewrite J in W.
destruct(YaD YF YkiJ cont)as(h&H);rewrite H in W;injection W as<-.
assert(C:reached root start YkiJ cont)by(eapply reached_child;[exact At|eapply continuation_run;eassumption]).
pose proof(YkiS root start cont u h rate P C(YI _ _ _ _ B M) (proj2(YeC(Yh guestFn_htab_item)entry z _ eq_refl M Heap B eq_refl))Rate Q H).
pose proof(YeF Yvu Yzf(Yh guestFn_htab_item)53 eq_refl entry _ _ j M B ltac:(discriminate)J).
assert(D:rate*room cont<=rate*room s)by(exact(N.mul_le_mono_l _ _ rate(proj1(YeC(Yh guestFn_htab_item)entry z _ eq_refl M Heap B eq_refl)))).
change(3+(j+h)+rate*room u<=62498+rate*room s);lia.
Qed.
End QdL3.
Module QdL4.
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
Import QT Qap QQ QN QbY QaA QaR QJ Qc6 QcL.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Theorem paid_early_exit {F} C root(start:state 64 F)g body(inv:state 64 F ->N ->Prop)price terminal:YbF C root start body terminal -> (forall s r t k,reached root start body s ->mapped s ->has_heap s ->evaluate(body,s)=(r,t) ->(r=None \/r=Some panSem.Continue) ->source_work YF body s=Some k ->k+C*room t<=price+C*room s) -> (forall s n v r u,reached root start(While g body)s ->mapped s ->inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->match r with None|Some panSem.Continue=>exists m,m<n/\inv u m|_=>0<n end) ->forall n s,reached root start(While g body)s ->mapped s ->has_heap s ->inv s n ->Yeh C s(While g body) (terminal+YF(While g body)+(YF(While g body)+price)*n).
Proof.
intros Pay Back step;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s Re M H I r t k E good W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yan in W.
pose proof(evaluate_eqn(While g body)s)as E0;rewrite E in E0;cbn[evaluate_body]in E0;rewrite fix_clock_evaluate in E0.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E0,W;[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|intros _;exact H]|].
destruct(clock s=?0)eqn:K;[injection E0 as -> ->;contradiction|apply N.eqb_neq in K].
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E0 as ->_;contradiction).
pose proof(step _ _ _ _ _ Re M I G Nz ltac:(lia)B nt)as next.
destruct(YaD YF body(dec_clock s))as[j J].
destruct(Pay(dec_clock s) (reached_child _ _ _ _ _ _ Re(while_body_run g body s v G Nz K))M H _ _ _ B nt J)as(X&Y);change(room(dec_clock s))with(room s)in X.
rewrite<-YaW,J in W.
destruct res as[res|];[destruct res|];cbn[YkU]in W;cbn[owed resumes]in X;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];nia|first[discriminate|intros _;exact(Y eq_refl)]]].
all:pose proof(Back(dec_clock s)_ u j(reached_child _ _ _ _ _ _ Re(while_body_run g body s v G Nz K))M H B ltac:(auto)J)as Stay;change(room(dec_clock s))with(room s)in Stay;destruct next as(m&smaller&next);destruct(YaD YF(While g body)u)as[h Hw];destruct(IH _ smaller u(reached_child _ _ _ _ _ _ Re(while_next_run g body s v _ u G Nz K B ltac:(auto))) (YI _ _ _ _ B M) (Y eq_refl)next _ _ _(eq_sym E0)good Hw)as(X2&Y2);rewrite Hw in W;injection W as<-;split;[nia|exact Y2].
Qed.
End QdL4.
Module QdL5.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QmX QQ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QdB QaO QbAH Qeg QT7.
Import Parameters.
Import Qnr Qau QcL QbY QJ.
Open Scope N_scope.
Import QdK0 Qbe QcZ QcE QdL3 QdL4 QdJG QVM.
Import lemmas.
Definition scan_guard:exp 64:=Cmp Less(Var Local(strlit "i")) (Var Local(strlit "cap")).
Definition YkiT:=While scan_guard YkTH.
Theorem scan_credit {F} root(start s:state 64 F)count rate:YkZZ root start ->reached root start YkiT s ->mapped s ->has_heap s ->12<=rate ->Ya s(strlit "cap")count ->Ya s(strlit "i")(n2w 0) ->Yeh rate s YkiT(YkTJ+4+62502*YGz count).
Proof.
intros P A M H Rate Count Start.
set(index_key:=strlit "i");set(bound:=strlit "cap");set(body:=YkTH).
assert(Stride:nested_stride index_key body=Some 1)by reflexivity.
assert(Keeps:framed bound body=true)by reflexivity.
assert(Falls:falls_through body=true)by reflexivity.
set(Inv:=fun(st:state 64 F)fuel=>Ya st bound count/\ exists i,Ya st index_key i/\ fuel=Ye6 count-Ye6 i).
refine(paid_early_exit rate root start scan_guard body Inv 62498 YkTJ _ _ _(YGz count)s A M H _).
- apply Ys1;[vm_compute;reflexivity|].
intros x r t k _;exact(@YeF F _ YLu _ _ YkTK x r t k).
- intros x r t k R Map Hp E[->| ->]Work.
+exact(row_credit root start x t k rate P R Map Hp Rate E Work).
+exfalso;exact(YiI body Falls _ _ _ E).
- intros st fuel flag res u _ Ms(Nval&i&Ival& ->)G NZ Live B Good.
change(eval st(Cmp Less(Var Local index_key) (Var Local bound))=Some(ValWord flag))in G.
cbn[eval]in G;rewrite Ival,Nval in G;cbn[word_cmp ValWord]in G;rewrite word_lt_Zs in G.
destruct(Z.ltb_spec(Zs i) (Zs count));[|injection G as<-;contradiction].
assert(Lt:Ye6 i<Ye6 count)by(pose proof(signed_index_Z i);pose proof(signed_index_Z count);lia).
destruct res as[res|];[destruct res;try lia;exfalso;exact(YiI body Falls _ _ _ B)|].
pose proof(YhZ index_key body 1 Stride(dec_clock st)i Ival)as Next;rewrite B in Next.
pose proof(YQT i 1(Ye6 count)Lt ltac:(rewrite N.add_0_r;unfold Ye6;apply N.mod_lt;discriminate))as Step.
exists(Ye6 count-Ye6(i+n2w 1)%w);split;[lia|].
split;[unfold Ya;rewrite(Ybf bound body Keeps _ _ _ B Logic.I);exact Nval|].
exists(i+n2w 1)%w;auto.
- split;[exact Count|exists(n2w 0);auto].
Qed.
End QdL5.
Module QdL6.
Import words.
Import lemmas.
Import asm.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QU QZ Qab QaZh QaN QaX QaP Qad Qau QaCl ProtectedGlobal QaA.
Import QN QT QQ QJ Qe7 QfA Qgr.
Open Scope N_scope.
Import QN QT QQ QJ Qe7 QfA QdJ8 QdJ9 Qgr.
Open Scope N_scope.
Import QbX QdJ8 QdJA QdJG Qjf Qbe FrameIterationWork.
Import QU QQ ProtectedGlobal QaA QbY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qa7 Qau Qad QT QU QQ QN Qhi Qab QaT QJ.
Import Qeg.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qiq QZ QaP.
Import QbJ QaN.
Import Qb5 QmX Qq5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdK0 QdL5 QVM QcL Qad.
Theorem YkiU {F} root(start s:state 64 F)inner count n:reached root start YZk s ->YkZZ root start ->has_heap s ->mapped s ->FLOOKUP(locals s)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);ValWord inner]) ->Yj s inner 24=panSem.Word count ->w2n count<=n ->n<2^63 ->Qb5.Ybr s YZk(30+YkTJ+12*(1+w2n Yy)+62502*n+YN5).
Proof.
intros At P Heap M Name Count Le Small.
set(loop:=While(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap")))YkTH).
set(work:=YkTJ+4+62502*YGz count+12*(1+w2n Yy)).
pose proof(YkTN count n Le Small)as V.
assert(Exact:Qb5.Ybr s YZk(declaration_work YZk(1+(work+YN5)))).
{ apply(YTJ YZk s(1+(work+YN5)));intros v In.
pose proof In as Iv;cbn[eval]in In;rewrite Name in In;injection In as<-.
intros cap A.
assert(T:Ya(set_var(strlit "inner")(ValWord inner)s)(strlit "inner")inner)by(unfold Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YtG _ _ _ _ _ _ T Count A)as ->;intros i[= <-].
set(entry:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord count)(set_var(strlit "inner")(ValWord inner)s))).
apply(YGP loop YkTI work YN5 entry M);[|exact(@YeF F _ YLu _ _ YkTL)].
assert(R:reached root start YkiT entry).
{ unfold entry;eapply reached_child;[|apply seq_left_run with(q:=YkTI)].
eapply reached_child;[|exact(dec_run _ One(Const(n2w 0))_ _ _ eq_refl eq_refl)].
eapply reached_child;[|exact(dec_run _ One _ _ _ _ A eq_refl)].
eapply reached_child;[exact At|exact(dec_run _ One _ _ _ _ Iv eq_refl)]. }
assert(Q:Yeh 12 entry YkiT(YkTJ+4+62502*YGz count)).
{ apply(scan_credit root start entry count 12 P R M Heap ltac:(lia));unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
intros r t k E Ok W;destruct(Q r t k E Ok W)as(B&_).
destruct Heap as(low&Floor);pose proof(YkUm low entry Floor);unfold work;lia. }
intros r t k E Ok W;pose proof(Exact r t k E Ok W)as B.
first[change(declaration_work YZk(1+(work+YN5)))with(2+(5+(2+(1+(work+YN5)))))in B|change(declaration_work YZk(1+(work+YN5)))with(3+(5+(2+(1+(work+YN5)))))in B|change(declaration_work YZk(1+(work+YN5)))with(4+(5+(2+(1+(work+YN5)))))in B|change(declaration_work YZk(1+(work+YN5)))with(5+(5+(2+(1+(work+YN5)))))in B|change(declaration_work YZk(1+(work+YN5)))with(6+(5+(2+(1+(work+YN5)))))in B].
unfold work in*;lia.
Qed.
End QdL6.
Module QdL7.
Import Qc4p.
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
Import Qju Qau Qfq QaT Qa7 QT QJ QaP Qiq Qdr Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Qiq Qab QJ.
Open Scope N_scope.
Import Qa7 Qa8 Qyj Qag Qzv.
Local Abbreviation Yhz:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")Ydu Yhz=true/\keeps_key(strlit "ts")YA7 Yhz=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qb6b.
Import panLang.
Import QaP Qb6c QEo Qc4k QfA Qat Qc4l Qc4q Qc4n Qc4o.
Import Qc4w QbZv SiteTracker Qeg.
Lemma YkiV {F} g p(s:state 64 F)(Inv:state 64 F->Prop)(q:prog 64)(u:state 64 F):Inv s -> (forall x y r w,Inv x ->eval x g=Some(ValWord w) ->w<>n2w 0 ->clock x<>0 ->evaluate(p,dec_clock x)=(r,y) ->(r=None \/r=Some panSem.Continue) ->Inv y) ->lreach(While g p)s q u ->(q=While g p/\Inv u) \/exists x w,Inv x/\eval x g=Some(ValWord w) /\w<>n2w 0/\clock x<>0/\lreach p(dec_clock x)q u.
Proof.
intros I0 Step R;induction R as[|p0 s0 q u R IH L];[left;split;[reflexivity|exact I0]|].
destruct IH as[(-> &I1)|(x&w&Ix&G&Nz&Ck&Rp)].
- inversion L;subst;[right;exists s0,w;split;[exact I1|split;[assumption|split;[assumption|split;[assumption|apply lr0]]]]|left;split;[reflexivity|eapply Step;eassumption]].
- right;exists x,w;split;[exact Ix|split;[exact G|split;[exact Nz|split;[exact Ck|exact(lrs _ _ _ _ _ _ Rp L)]]]].
Qed.
End QdL7.
Module QdL8.
Import words.
Import lemmas.
Import asm.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QU QZ Qab QaN QaX QaP Qau QaCl ProtectedGlobal Qap QaA.
Import QN QT QQ QJ Qe7 QfA Qgr QyP.
Open Scope N_scope.
Import QN QT QQ QJ Qe7 QfA QyP QdIy QdJ8 QdJ9 Qgr.
Open Scope N_scope.
Import QbX QdJ8 QdJA QdJG Qjf Qbe FrameIterationWork.
Import QU QQ QdIr ProtectedGlobal Qap QaA QbY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qa7 Qau QT QU QQ QN Qhi Qab QaT QJ.
Import Qeg.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qiq QZ QaP.
Import QbJ QaN.
Import Qb5 Qq5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation listing:=(listed(YkRj++YkRh)).
Import QmH Qasb QVM QlF.
Open Scope N_scope.
  Definition merge_program:prog 64:=Yh guestFn_merge_tx_into_block.
Definition cap_stage(p:prog 64):bool:=match p with Dec k _(panLang.Load One _)(Dec i _ _ _)=>bool_decide(k=strlit "cap") &&bool_decide(i=strlit "i")|_=>false end.
Fixpoint stage_of(p:prog 64):prog 64:=if cap_stage p then p else match p with Seq _ q|Dec _ _ _ q=>stage_of q|_=>Skip end.
Definition merge_stage:prog 64:=Eval vm_compute in stage_of merge_program.
Definition merge_scan:prog 64:=match merge_stage with Dec _ _ _(Dec _ _ _(Seq l _))=>l|_=>Skip end.
Definition merge_round:prog 64:=match merge_scan with While _ b=>b|_=>Skip end.
Local Abbreviation merge_guard:=(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap"))).
Local Abbreviation finish:=(panLang.Return(Const(n2w 0))).
Example merge_stage_shape:merge_stage=Dec(strlit "cap")One(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)])) (Dec(strlit "i")One(Const(n2w 0))(Seq(While merge_guard merge_round)finish)).
Proof. reflexivity. Qed.
  Definition merge_callee(x:N)(f:mlstring):option N:=if decide(f=strlit "htab_union_into")then Some x else if decide(f=strlit "htab_item")then Some 53 else if decide(f=strlit "htab_get")then Some 1255862677210 else if decide(f=strlit "htab_new")then Some 441 else if decide(f=strlit "htab_set")then Some 51638118288547 else None.
  Definition merge_step:N:=52893980966300.
Definition merge_counted n M:N:=100+5*union_counted n+(merge_step+union_counted n)*M.
Lemma merge_listing f n x:merge_callee x f=Some n ->f<>strlit "htab_union_into" ->listing f=Some n.
Proof.
unfold merge_callee;intros H N;destruct(decide _)as[E|_];[contradiction|].
repeat(destruct(decide _)as[->|_];[injection H as<-;vm_compute;reflexivity|]);discriminate H.
Qed.
Lemma unmarked {F}(valid:prog 64 ->state 64 F ->Prop):forall p,region_checks valid no_marks p.
Proof.
fix rec 1;intros p;destruct p;cbn[region_checks no_marks];try exact Logic.I;try solve[apply rec|split;apply rec].
destruct o as[[dst[[tag[key h]]|]]|];try exact Logic.I;apply rec.
Qed.
Section Count.
Context {F:Type}(s:state 64 F)(n:N).
Definition union_sites(n:N):Prop:=forall u,reached merge_program s Yzz u ->exists src c,Ya u(strlit "src")src/\Yj u src 24=panSem.Word c/\w2n c<=n.
Lemma merge_env:n<2^63 ->union_sites n ->@Yik F merge_program s(merge_callee(union_counted n)).
Proof.
intros Small Sites f ps p sh k D P;destruct(decide(f=strlit "htab_union_into"))as[->|N].
- unfold merge_callee in P;destruct(decide _)as[_|X]in P;[injection P as<-|contradiction].
assert(E:p=Yzz).
{ assert(D0:FLOOKUP Yi(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(Yzz,One)))by(vm_compute;reflexivity).
rewrite D0 in D;injection D as _<- _;reflexivity. }
subst p;intros u r t k At M;destruct(Sites u At)as(src&c&Src&C&Le).
exact(counted_union_work u src c n M Src C Le Small r t k).
- exact(YdP _ _ _ _(YLu _ _ _ _ _ D(merge_listing f k _ P N))).
Qed.
Definition outer_entries(M:N):Prop:=forall u v,reached merge_program s merge_stage u ->eval u(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]))=Some v ->exists c,v=ValWord c/\w2n c<=M.
Lemma round_quote x:exists k,region_quote no_marks no_loops(merge_callee x)merge_round=Some k/\k+4<=merge_step+x.
Proof.
eexists;split;[cbv -[N.max N.add N.mul];reflexivity|unfold merge_step;lia].
Qed.
Lemma round_budget:n<2^63 ->union_sites n ->Yb0 merge_program s merge_round(merge_step+union_counted n-4).
Proof.
intros Small Sites;destruct(round_quote(union_counted n))as(k&Q&Le).
intros u r t j At M E Good W.
pose proof(YQL merge_program s no_marks _ _ _(merge_env Small Sites)(unmarked _ _)Q u r t j At M E Good W);lia.
Qed.
Lemma stage_budget M:n<2^63 ->union_sites n ->outer_entries M ->Yb0 merge_program s merge_stage(20+(merge_step+union_counted n)*M).
Proof.
intros Small Sites Outer u r t k At Map;revert r t k.
assert(Go:Qb5.Ybr u merge_stage(20+(merge_step+union_counted n)*M));[|exact Go].
pose proof At as At0;rewrite merge_stage_shape in At0|-*.
set(row:=merge_step+union_counted n)in*.
assert(Exact:Qb5.Ybr u(Dec(strlit "cap")One(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)])) (Dec(strlit "i")One(Const(n2w 0))(Seq(While merge_guard merge_round)finish))) ((1+operand_steps(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]):exp 64))+((1+operand_steps(Const(n2w 0):exp 64))+ (1+((YF(While merge_guard merge_round)+(YF(While merge_guard merge_round)+(row-4))*M)+2))))).
{ apply YkTO;intros v V.
destruct(Outer u v At V)as(c& -> &Le).
pose proof(reached_child _ _ _ _ _ _ At0(dec_run _ _ _ _ _ _ V eq_refl))as A1.
apply YkTO;intros z Z;cbn[eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ A1(dec_run(strlit "i")One(Const(n2w 0))(Seq(While merge_guard merge_round)finish)(set_var(strlit "cap")(ValWord c)u)(ValWord(n2w 0))eq_refl eq_refl))as A2.
set(x:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord c)u))in*.
assert(Mx:mapped x)by exact Map.
apply(YGP _ finish _ 2 x Mx);[|exact(@YeF F _ YLu finish 2 eq_refl)].
intros r t k Run Good W.
pose proof(reached_child _ _ _ _ _ _ A2(seq_left_run _ _ _))as A3.
eapply N.le_trans;[|apply N.add_le_mono_l,N.mul_le_mono_l;exact(N.le_trans _ _ _(Ye5H c)Le)].
refine(@Ye5I F merge_program s(strlit "i")(strlit "cap")merge_round(row-4)(fun _=>True)_ _ _ _ x t(n2w 0)c r k A3 Mx Logic.I _ _ _ Run Good W).
- intros;exact Logic.I.
- intros;exact Logic.I.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- unfold x,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- unfold x,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros st v Rs Ms _ _ _ _ r1 t1 j1 E1 G1 W1;exact(round_budget Small Sites st r1 t1 j1 Rs Ms E1 G1 W1). }
intros r t k Run Good W;pose proof(Exact r t k Run Good W)as B.
assert(S1:operand_steps(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]):exp 64)=4)by reflexivity.
assert(S2:operand_steps(Const(n2w 0):exp 64)=1)by reflexivity.
assert(S3:YF(While merge_guard merge_round)=4)by reflexivity.
rewrite S1,S2,S3 in B;assert(4<=row)by(unfold row,merge_step;lia).
replace(4+(row-4))with row in B by lia;lia.
Qed.
Definition stage_mark(k:N)(p:prog 64):option N:=if cap_stage p then Some k else None.
Lemma program_quote k x:exists m,region_quote(stage_mark k)no_loops(merge_callee x)merge_program=Some m/\m<=80+5*x+k.
Proof.
eexists;split;[cbv -[N.max N.add N.mul];reflexivity|lia].
Qed.
  Theorem merge_counted_work M:mapped s ->n<2^63 ->union_sites n ->outer_entries M ->Qb5.Ybr s merge_program(merge_counted n M).
Proof.
intros Map Small Sites Outer r t j E Good W.
set(k:=20+(merge_step+union_counted n)*M).
destruct(program_quote k(union_counted n))as(m&Q&Le).
assert(Marks:region_checks(reached merge_program s)(stage_mark k)merge_program).
{ apply YSN;intros q c In.
assert(L:marked_regions(stage_mark k)merge_program=[(merge_stage,k)])by reflexivity.
rewrite L in In;destruct In as[X|[]];injection X as<- <-;exact(stage_budget M Small Sites Outer). }
pose proof(YQL merge_program s(stage_mark k)_ _ _(merge_env Small Sites)Marks Q s r t j(reached_root _ _)Map E Good W)as B.
unfold merge_counted,k in*;lia.
Qed.
End Count.
End QdL8.
Module QdL9.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ QlH.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QaDs QaZ QbAH Qeg QT7 QI4.
Import Parameters.
Import Qnr Qau Qc6 QcL QbY Qap QaA QJ.
Open Scope N_scope.
Import QdK0 Qbe.
Lemma select_credit {F} root(start s t:state 64 F)k rate:YkZZ root start ->reached root start item_if s ->mapped s ->12<=rate ->evaluate(item_if,s)=(None,t) ->source_work YF item_if s=Some k ->k+rate*room t<=60733+rate*room s.
Proof.
intros P A M Rate E W;rewrite guard_shape in A,E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite YaW in W;cbn[work_layer]in W.
destruct(eval s item_guard)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ A(branch_run _ YIe Skip s w G))as At.
destruct(negb _).
- rewrite<-YaW in W.
destruct(YaD YF YIe s)as(j&J);rewrite J in W;injection W as<-.
pose proof(union_write_credit root start s t j rate P At M Rate E J).
change(5+j+rate*room t<=60733+rate*room s);lia.
- rewrite evaluate_eqn in E;injection E as<-;injection W as<-.
change(6+rate*room s<=60733+rate*room s);lia.
Qed.
Lemma item_seq_credit {F} root(start s t:state 64 F)k rate:YkZZ root start ->reached root start YMs s ->mapped s ->12<=rate ->evaluate(YMs,s)=(None,t) ->source_work YF YMs s=Some k ->k+rate*room t<=60738+rate*room s.
Proof.
intros P A M Rate E W;rewrite Ybkc in A,E,W.
destruct(Ya1 _ _ _ _ E)as(u&L&R).
rewrite YaW in W;cbn[work_layer]in W;rewrite L,<- !YaW in W.
destruct(YaD YF item_if s)as(j&J).
destruct(YaD YF Ybka u)as(h&H).
rewrite J,H in W;injection W as<-.
pose proof(select_credit root start s u j rate P(reached_child _ _ _ _ _ _ A(seq_left_run _ _ _))M Rate L J).
pose proof(YeF Yvu Yzf Ybka 4 eq_refl u _ _ h(YI _ _ _ _ L M)R ltac:(discriminate)H).
assert(Same:room t=room u)by(unfold room;rewrite(proj2(Yb8O Ybka eq_refl _ _ R));reflexivity).
change(1+(j+h)+rate*room t<=60738+rate*room s);rewrite Same;lia.
Qed.
Theorem row_credit {F} root(start s t:state 64 F)k rate:YkZZ root start ->reached root start YCU s ->mapped s ->has_heap s ->12<=rate ->evaluate(YCU,s)=(None,t) ->source_work YF YCU s=Some k ->k+rate*room t<=60794+rate*room s.
Proof.
intros P At M Heap Rate E W;rewrite Ybkb in At,E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|];rewrite fix_clock_evaluate in E.
assert(Entry:QJ.entry_call s(strlit "htab_item")[Var Local(strlit "src");Var Local(strlit "i")]b ls rt).
{exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]. }
rewrite(proj1 M)in L;lookup_merge_table_body L(Yh guestFn_htab_item).
set(entry:=set_locals ls(dec_clock s))in*.
destruct(evaluate(_,entry))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Shapes;[|discriminate E].
apply Bool.andb_true_iff in Shapes as(S1&S2);apply bool_decide_spec in S1,S2.
lazymatch type of E with context[evaluate(YMs,?st)]=>set(cont:=st)in*end.
destruct(evaluate(YMs,cont))as[o u]eqn:Q;injection E as -> <-.
destruct(YaD YF(Yh guestFn_htab_item)entry)as(j&J);rewrite J in W.
destruct(YaD YF YMs cont)as(h&H);rewrite H in W;injection W as<-.
assert(C:reached root start YMs cont)by(eapply reached_child;[exact At|eapply continuation_run;eassumption]).
pose proof(item_seq_credit root start cont u h rate P C(YI _ _ _ _ B M)Rate Q H).
pose proof(YeF Yvu Yzf(Yh guestFn_htab_item)53 eq_refl entry _ _ j M B ltac:(discriminate)J).
assert(D:rate*room cont<=rate*room s)by(exact(N.mul_le_mono_l _ _ rate(proj1(YeC(Yh guestFn_htab_item)entry z _ eq_refl M Heap B eq_refl)))).
change(3+(j+h)+rate*room u<=60794+rate*room s);lia.
Qed.
End QdL9.
Module QdLA.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QmX QQ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QaDs QdB QaO QbAH Qeg QT7.
Import Parameters.
Import Qnr Qau QcL QbY QJ.
Open Scope N_scope.
Import QdK0 Qbe QcZ QcE QdL9 QdL4 QdJG QVM.
Import lemmas.
Definition scan_guard:exp 64:=Cmp Less(Var Local(strlit "i")) (Var Local(strlit "cap")).
Definition union_scan:=While scan_guard YCU.
Theorem scan_credit {F} root(start s:state 64 F)count rate:YkZZ root start ->reached root start union_scan s ->mapped s ->has_heap s ->12<=rate ->Ya s(strlit "cap")count ->Ya s(strlit "i")(n2w 0) ->Yeh rate s union_scan(union_step+4+60798*YGz count).
Proof.
intros P A M H Rate Count Start.
set(index_key:=strlit "i");set(bound:=strlit "cap");set(body:=YCU).
assert(Stride:nested_stride index_key body=Some 1)by reflexivity.
assert(Keeps:framed bound body=true)by reflexivity.
assert(Falls:falls_through body=true)by reflexivity.
set(Inv:=fun(st:state 64 F)fuel=>Ya st bound count/\ exists i,Ya st index_key i/\ fuel=Ye6 count-Ye6 i).
refine(paid_early_exit rate root start scan_guard body Inv 60794 union_step _ _ _(YGz count)s A M H _).
- apply Ys1;[vm_compute;reflexivity|].
intros x r t k _;exact(@YeF F _ YLu _ _ union_step_checked x r t k).
- intros x r t k R Map Hp E[->| ->]Work.
+exact(row_credit root start x t k rate P R Map Hp Rate E Work).
+exfalso;exact(YiI body Falls _ _ _ E).
- intros st fuel flag res u _ Ms(Nval&i&Ival& ->)G NZ Live B Good.
change(eval st(Cmp Less(Var Local index_key) (Var Local bound))=Some(ValWord flag))in G.
cbn[eval]in G;rewrite Ival,Nval in G;cbn[word_cmp ValWord]in G;rewrite word_lt_Zs in G.
destruct(Z.ltb_spec(Zs i) (Zs count));[|injection G as<-;contradiction].
assert(Lt:Ye6 i<Ye6 count)by(pose proof(signed_index_Z i);pose proof(signed_index_Z count);lia).
destruct res as[res|];[destruct res;try lia;exfalso;exact(YiI body Falls _ _ _ B)|].
pose proof(YhZ index_key body 1 Stride(dec_clock st)i Ival)as Next;rewrite B in Next.
pose proof(YQT i 1(Ye6 count)Lt ltac:(rewrite N.add_0_r;unfold Ye6;apply N.mod_lt;discriminate))as Step.
exists(Ye6 count-Ye6(i+n2w 1)%w);split;[lia|].
split;[unfold Ya;rewrite(Ybf bound body Keeps _ _ _ B Logic.I);exact Nval|].
exists(i+n2w 1)%w;auto.
- split;[exact Count|exists(n2w 0);auto].
Qed.
End QdLA.
Module QdLB.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Q2q Qau QlP Qa7 QQ QG QJ Qaf QY Qab Qac QU Qad Qae QT QN QaL QEc QT7 Qav Qnr Qao Qjs QcB Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Section UnionReady.
Context {F:Type}(initial start:state 64 F)(hp:word 64)(owns:word 64->N->Prop)(dst:table_instance)(rows:list table_instance)(src:table_instance).
Hypothesis M:mapped initial.
Hypothesis Root:reached QG.entry_call initial(Yh guestFn_htab_union_into)start.
Hypothesis Src:Ya start(strlit "src")(Yq src).
Hypothesis Dst:Ya start(strlit "dst")(Yq dst).
Hypothesis Peer:List.In src rows.
Hypothesis Width:Yav src=Yav dst.
Hypothesis Unique:forall q,List.In q rows ->Yq dst<>Yq q.
Hypothesis Bounds:forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp.
Theorem YkiW:Yn start hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YaC start hp dst ->Ydc start hp owns(dst::rows) ->forall u,reached(Yh guestFn_htab_union_into)start(Yh guestFn_htab_set)u ->exists h r,YIb u h r.
Proof.
intros H A Hi Strong G u R.
assert(Code:code start=Yi)by exact(YJ _ _(proj1 M)_ _ Root).
assert(Seed:YeFe start hp owns dst rows(Yl start)).
{ exists hp,(table_arrays_at dst);split;[exact H|split;[exact A|split;[lia|split;[left;destruct dst;reflexivity|split;[destruct dst;exact Strong|split;[|intros;reflexivity]]]]]].
destruct dst;exact(YXa start(Yl start)hp owns _ eq_refl G). }
destruct(Ygd YGd(fun _=>false)YJj(proj1 setter_incoming_checked) (proj2 setter_incoming_checked)(Yh guestFn_htab_union_into)start u(Yh guestFn_htab_set)Code eq_refl eq_refl R eq_refl)as(site&caller&At&Edge& [Bad|(fn&args&ls&rt&Name&Here&Enter&Eu)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
destruct(YbkV site args Here(YaS _ _(proj1 union_set_arguments_checked)_ _ _ _ Code(proj2 union_set_arguments_checked)At))as[-> ->].
pose proof(YbkP start(YeFe start hp owns dst rows)Code(YeFf initial start hp owns dst rows src M Root Src Dst Peer Width Unique Bounds)YIe caller Seed At eq_refl)as(h&a&Hc&Ac& (Lo&Hh) &_&_&Group&_).
assert(Fr:Yl u=Yl(Yl caller))by(rewrite Eu;reflexivity).
pose proof(YXa(Yl caller)u h owns _ Fr Group)as Gu.
destruct(YbkW start u(Yq dst)Code Dst R)as(cl&key&val&_&T&_).
exists h,(YdN dst a);split;[exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root R))|split;[destruct dst;exact T|split;[|split;[exact Hh|exact(proj1(proj1 Gu _(or_introl eq_refl)))]]]].
unfold Yn;change(FLOOKUP(globals(Yl u))(strlit "heap_ptr")=Some(ValWord h));rewrite Fr;exact Hc.
Qed.
End UnionReady.
  End QdLB.
Module QdLC.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QZ QmX QQ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QbAH Qeg QT7.
Import Parameters.
Import Qnr Qau QcL QbY QaA QJ.
Open Scope N_scope.
Import QdK0 Qbe QdL9 QdJG QVM Qb5.
Import lemmas.
Import QdLA Qq5 Qad.
Definition union_allowance n:=union_step+14+60798*n+12*(1+w2n Yy).
Theorem union_credit_work {F}(s:state 64 F)src count n:mapped s ->has_heap s ->YkZZ Yzz s ->Ya s(strlit "src")src ->Yj s src 24=panSem.Word count ->w2n count<=n ->n<2^63 ->Qb5.Ybr s Yzz(union_allowance n).
Proof.
intros M H P Src Count Le Small.
set(work:=union_step+4+60798*n+12*(1+w2n Yy)).
replace(union_allowance n)with(declaration_work Yzz(1+(work+2)))by(unfold union_allowance;change(5+(2+(1+(work+2)))=union_step+14+60798*n+12*(1+w2n Yy));unfold work;lia).
apply(YTJ Yzz s(1+(work+2)));intros cap A.
pose proof(YtG _ _ _ _ _ _ Src Count A)as ->;intros i[= <-].
set(entry:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord count)s)).
apply(YGP union_scan(panLang.Return(Const(n2w 0)))work 2 entry M);[|exact(@YeF F _ YLu(panLang.Return(Const(n2w 0)))2 eq_refl)].
assert(At:reached Yzz s union_scan entry).
{ unfold entry.
eapply reached_child;[|apply seq_left_run with(q:=panLang.Return(Const(n2w 0)))].
eapply reached_child;[|exact(dec_run _ One(Const(n2w 0))_ _ _ eq_refl eq_refl)].
eapply reached_child;[|exact(dec_run _ One _ _ _ _ A eq_refl)].
apply reached_root. }
assert(Ready:Yeh 12 entry union_scan(union_step+4+60798*YGz count)).
{ apply(scan_credit Yzz s entry count 12 P At M H ltac:(lia));unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
intros r t k E Ok W;destruct(Ready r t k E Ok W)as(B&_).
pose proof(YkTN count n Le Small).
destruct H as(low&Floor);pose proof(YkUm low entry Floor).
unfold work;lia.
Qed.
Import alignment.
Import Q2q Qau QdZ Qnl QlP Qa7 QQ QG QJ Qab Qac QU Qad Qae QT QN QaL QT7 Qnk Qnr Qao Qeg.
Import QdLB.
Theorem grouped_union_work {F} (initial s:state 64 F)hp owns dst rows src count n:mapped initial ->reached QG.entry_call initial Yzz s ->Ya s(strlit "src")(Yq src) ->Ya s(strlit "dst")(Yq dst) ->List.In src rows ->Yav src=Yav dst -> (forall q,List.In q rows ->Yq dst<>Yq q) -> (forall b m,owns b m ->88<=w2n b/\24<=m/\w2n b+m<=w2n hp) ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YaC s hp dst ->Ydc s hp owns(dst::rows) ->Yj s(Yq src)24=panSem.Word count ->w2n count<=n ->n<2^63 ->Qb5.Ybr s Yzz(union_allowance n).
Proof.
intros M R Src Dst Peer Width Unique Bounds H A Hi Strong G.
refine(union_credit_work s(Yq src)count n(path_mapped _ _ _ _ M R)_(YkiW initial s hp owns dst rows src M R Src Dst Peer Width Unique Bounds H A Hi Strong G)Src).
exists 0,hp;split;[exact H|lia].
Qed.
End QdLC.
Module QdLD.
Import QaX QaCl.
Import Qe7 QfA QX9 QdJ9 Qgr QbX QdJ8 QdJA Qjf.
Import ProtectedGlobal QbY.
Import Qa7 Qau QaL QT QQ QN Qhi Qab QaT Qaq Qa0 QJ Qaf QY Qeg QEc.
Import SiteTracker.
Import Qiq QZ QaP.
Import Qav QG QbJ QaN QuL Qwq QAk QD2 Q2b Qbr QiH Qgw Qad.
Import Qa5 Qao FrameIterationWork QaI QaR.
Import Qv6.
Import words.
Import lemmas.
Import asm.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qaf QZ Qab QaN QaX QaP Qad Qau Qav Qaq QaCl.
Import QN QT QJ Qe7 QfA QX9 QdJ9 Qgr.
Import QbX QdJ8 QdJA Qjf QY FrameIterationWork QG.
Import QQ ProtectedGlobal QbY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qa7 Qau QaL Qad QT QQ QN Qhi Qab QaT Qaq Qa0 QJ Qaf QY.
Import Qeg QEc.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qiq QZ QaP.
Import Qav QG QbJ QaN.
  Import Qasb.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qau QZ QJ Qaf QQ QY QbX Qab Qad QiG QH3 QN QT QaX Qw9 QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa7 Qbk Qad QaT Qau QJ Qeg.
Import alignment.
Import QaL.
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
Import QN QT QQ QaP Qad QhS Qeg QJ Qaf Qms QG Qhi Qgq QY Qj0 Qab.
Import alignment.
Import Qh8 QZ.
Import QaZ Qj0 QRM QEc Qa0 Qa7 Qau Qbk QaT QaX QJ.
Import QeN QbEn Qb9K QwS Qo9 Qnk Qat4 Qra Q0M QdL8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation YBI:=(Yh guestFn_htab_union_into).
Lemma YkiX {F}(s:state 64 F)hp r:Ybj s hp r ->exists c,Yj s(Qau.Yq r)24=panSem.Word c/\w2n c<=inner_limit.
Proof.
intros(Base&_&_&_&_&_&_&_&pos&next&live&slots&Layout&_&_&Balance& (_&Next) &_).
destruct Layout as((A1&A2&A3) &_&_&_&_&_&_&_&_& (_&Cell) &_).
exists pos;split;[exact Cell|unfold inner_limit].
change(w2n Yy)with 2952790016 in A3;change(2701131776<=w2n(Qau.Yq r))in Base.
set(c:=Yc9(table_arrays_at r))in*.
assert(Half:2*w2n pos<=c).
{ unfold Yuu in Balance;destruct(w2n pos=?0)eqn:Z;[apply N.eqb_eq in Z;rewrite Z;clear;lia|clear -Balance Next;lia]. }
clear -Base A1 A2 A3 Half;lia.
Qed.
Lemma YkiY {F}(s:state 64 F)h owns bs ts arr old others q:Yh1 s h owns bs ts arr old others ->List.In q others ->exists c,Yj s(Qau.Yq q)24=panSem.Word c/\w2n c<=inner_limit.
Proof.
intros(_&_&_&_&_&_&_&_& (Items&_) &_)I;exact(YkiX s h q(proj1(Items q(List.in_or_app _ _ _(or_intror I))))).
Qed.
  Fixpoint calls_ok(chk:mlstring ->list(exp 64) ->bool)(p:prog 64):bool:=match p with|Seq a b|If _ a b=>calls_ok chk a&&calls_ok chk b|Dec _ _ _ b|While _ b=>calls_ok chk b|DecCall _ _ f xs b=>chk f xs&&calls_ok chk b|panLang.Call(Some(_,Some(_,(_,b))))f xs=>chk f xs&&calls_ok chk b|panLang.Call _ f xs=>chk f xs|_=>true end.
Lemma YkiZ {F}chk p(s:state 64 F)q u:lchild p s q u ->calls_ok chk p=true ->calls_ok chk q=true.
Proof.
destruct 1;cbn[calls_ok];intros C;rewrite ?Bool.andb_true_iff in C;try tauto.
destruct(negb _);tauto.
Qed.
Lemma Ykia {F}chk p(s:state 64 F)q u:lreach p s q u ->calls_ok chk p=true ->calls_ok chk q=true.
Proof. induction 1 as[|p0 s0 q u R IH L];intros C;[exact C|exact(YkiZ _ _ _ _ _ L(IH C))]. Qed.
Lemma Ykib chk q f args:YN q f args ->calls_ok chk q=true ->chk f args=true.
Proof.
destruct q;cbn;try contradiction.
- intros(-> & ->);rewrite ?Bool.andb_true_iff;repeat match goal with|-context[match ?o with _=>_ end]=>destruct o end;rewrite ?Bool.andb_true_iff;tauto.
- intros(-> & ->);rewrite ?Bool.andb_true_iff;tauto.
Qed.
  Definition Ykic:=Eval vm_compute in List.map strlit["htab_item";"htab_get";"htab_new";"htab_set"]++Yob(Yh guestFn_htab_set)++Yob(Yh guestFn_htab_item)++Yob(Yh guestFn_htab_get)++Yob(Yh guestFn_htab_new).
Definition Ykid(p:prog 64):bool:=match p with Dec k One(panLang.Load One(Op asm.Add[Var Local o;_]))_=>bool_decide(k=strlit "cap")&&bool_decide(o=strlit "outer")|_=>false end.
Definition Ykie(p:prog 64):bool:=union_header p||Ykid p.
Definition Ykif f:=in_list Ykic f.
Example count_table:forallb(Qav.YaG Ykie Ykif)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition merge_name(f:mlstring)(_:list(exp 64)):=Ykif f||bool_decide(f=strlit "htab_union_into").
Example merge_calls:calls_ok merge_name merge_program=true.
Proof. vm_compute;reflexivity. Qed.
Definition Ykig:=match YBI with Dec _ _ _ q=>q|_=>Skip end.
Example union_shape:match YBI with Dec _ _ _ q=>q=Ykig|_=>False end/\Qav.excludes_site Ykie Ykif Ykig=true/\Ykie YBI=true.
Proof. vm_compute;repeat split. Qed.
Lemma reached_step {F}p(s:state 64 F)q u:reached p s q u ->q=p/\u=s \/exists p1 s1,child_run p s p1 s1/\reached p1 s1 q u.
Proof.
intro R;induction R as[|a v q u R IH E];[now left|right].
destruct IH as[[-> ->]|(p1&s1&First&Later)];[exists q,u;split;[exact E|constructor]|].
exists p1,s1;split;[exact First|exact(reached_child _ _ _ _ _ _ Later E)].
Qed.
Lemma Ykih {F}(s:state 64 F)q u:code s=Yi ->Ykie q=true ->reached YBI s q u ->q=YBI/\u=s.
Proof.
intros C P R;destruct(reached_step _ _ _ _ R)as[[-> ->]|(p1&s1&E&Later)];[auto|exfalso].
assert(p1=Ykig)by(unfold YBI in E;inversion E;reflexivity);subst p1.
assert(C1:code s1=Yi)by exact(YJ _ _ C _ _(reached_child _ _ _ _ _ _(reached_root _ _)E)).
rewrite(Qav.YaS _ _ count_table Ykig s1 q u C1(proj1(proj2 union_shape))Later)in P;discriminate P.
Qed.
  Lemma Ykii {F}(x:state 64 F)q u:code x=Yi ->Ykie q=true ->reached merge_program x q u ->lreach merge_program x q u \/exists site c args ls rt,lreach merge_program x site c/\YN site(strlit "htab_union_into")args/\ QJ.entry_call c(strlit "htab_union_into")args YBI ls rt/\u=set_locals ls(dec_clock c) /\q=YBI.
Proof.
intros C P R;destruct(YfUn _ _ _ _ R)as[L|(p&c&f&args&b&ls&rt&L&Here&En&In)];[now left|right].
pose proof(Ykib _ _ _ _ Here(Ykia _ _ _ _ _ L merge_calls))as Name;unfold merge_name in Name;apply Bool.orb_true_iff in Name.
assert(Cc:code c=Yi)by exact(YJ _ _ C _ _(Yaa _ _ _ _ L)).
destruct Name as[Help|Is].
- exfalso;pose proof(Qav.YeL _ _ count_table c _ _ _ _ _ Cc En Help)as X.
rewrite(Qav.YaS _ _ count_table b(set_locals ls(dec_clock c))q u Cc X In)in P;discriminate P.
- apply bool_decide_spec in Is;subst f.
assert(B:b=YBI)by exact(Qch.entry_body _ _ _ _ _ _ Cc En);subst b.
destruct(Ykih(set_locals ls(dec_clock c))q u Cc P In)as(-> & ->).
exists p,c,args,ls,rt;auto.
Qed.
Lemma Ykij {F}(x:state 64 F)e1 e2 body ls rt:code x=Yi ->QJ.entry_call x(strlit "htab_union_into")[e1;e2]body ls rt ->exists sw,eval x e2=Some(ValWord sw) /\FLOOKUP ls(strlit "src")=Some(ValWord sw).
Proof.
intros C(vs&Args&Look&Tick);cbn[extra.OPT_MMAP]in Args.
destruct(eval x e1)as[a|]eqn:A in Args;[|discriminate Args].
destruct(eval x e2)as[k|]eqn:K in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite C,union_decl in Look;destruct(_&&_)%bool eqn:Shape in Look;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in Shape as(_&R);apply bool_decide_spec in R;inversion R;subst;match goal with H:list.LIST_REL _[_;_] [_;_] |- _=>inversion H;subst end;match goal with H:list.LIST_REL _[_] [_] |- _=>inversion H;subst end.
match goal with H:snd(_,One)=shape_of k|- _=>destruct(YfC k(eq_sym H))as[sw ->]end.
exists sw;split;[exact K|reflexivity].
Qed.
Fixpoint no_union(p:prog 64):bool:=negb(union_header p)&&match p with|Seq a b|If _ a b=>no_union a&&no_union b|Dec _ _ _ b|While _ b|DecCall _ _ _ _ b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>no_union b|_=>true end.
Lemma Ykik {F}p(s:state 64 F)q u:lchild p s q u ->no_union p=true ->no_union q=true.
Proof.
destruct 1;intros C;try exact C;cbn[no_union]in C;repeat match goal with H:(_&&_)%bool=true|-_=>apply andb_true_iff in H as[? ?]end;try assumption.
match goal with|-_(if ?c then _ else _)=true=>destruct c end;assumption.
Qed.
Lemma Ykil {F}p(s:state 64 F)q u:lreach p s q u ->no_union p=true ->no_union q=true.
Proof. induction 1 as[|p0 s0 q u R IH L];intros C;[exact C|exact(Ykik _ _ _ _ L(IH C))]. Qed.
Lemma Ykim {F}(x:state 64 F)u:lreach merge_program x YBI u ->False.
Proof.
intros R;assert(Q:no_union YBI=true).
{ exact(Ykil _ _ _ _ R eq_refl). }
vm_compute in Q;discriminate Q.
Qed.
  Definition Ykin(q:prog 64):bool:=match q with Seq _ _=>false|_=>true end.
Section Direct.
Context {F:Type}(Good:state 64 F ->Prop)(initial:state 64 F).
Hypothesis step:forall off s t,List.In off Y03 ->reached QG.entry_call initial(YBt off)s ->Good s ->evaluate(YBt off,s)=(None,t) ->Good t.
Lemma Ykio tail:forall offs s q c,(forall off,List.In off offs ->List.In off Y03) ->reached QG.entry_call initial(fold_right(fun off tail=>Seq(YBt off)tail)tail offs)s ->Good s ->Ykin q=true ->lreach(fold_right(fun off tail=>Seq(YBt off)tail)tail offs)s q c -> (exists off,List.In off offs/\q=YBt off/\Good c) \/exists y,reached(fold_right(fun off tail=>Seq(YBt off)tail)tail offs)s tail y/\Good y/\lreach tail y q c.
Proof.
induction offs as[|off offs IH];intros s q c Sub At G N L.
- right;exists s;split;[apply reached_root|exact(conj G L)].
- cbn[fold_right]in At,L|-*.
destruct(QeN.lreach_first _ _ _ _ L)as[(-> &_)|(p&u&Edge&Rest)];[discriminate N|].
inversion Edge;subst.
+left;exists off;split;[now left|].
destruct(QeN.lreach_first _ _ _ _ Rest)as[(-> & ->)|(p5&u5&Edge5&_)];[exact(conj eq_refl G)|unfold YBt in Edge5;inversion Edge5].
+match goal with H:evaluate(YBt off,s)=(None,u)|-_=>rename H into Run end.
assert(Gu:Good u).
{ refine(step off s u(Sub off(or_introl eq_refl))_ G Run);eapply reached_child;[exact At|apply seq_left_run]. }
destruct(IH u q c(fun o I=>Sub o(or_intror I))(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Run))Gu N Rest)as[(o&I&E&Gc)|(y&Ry&Gy&Ly)].
*left;exists o;split;[now right|exact(conj E Gc)].
*right;exists y;split;[|exact(conj Gy Ly)].
refine(reached_trans _ _ _ _ _ _ _ Ry);eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Run)].
Qed.
End Direct.
Lemma Ykip off:List.In off Y03 ->exists bspec tspec,List.In bspec(block_rows++[YaJ]) /\record_offset bspec=off/\List.In tspec tx_rows/\record_offset tspec=off/\record_key_size tspec=record_key_size bspec/\off<>32.
Proof.
intros[<-|[<-|[<-|[<-|[<-|[]]]]]].
- exists(Build_record_table 24 52 56 128),(Build_record_table 24 52 56 32);cbn;repeat split;try tauto;discriminate.
- exists(Build_record_table 8 20 24 128),(Build_record_table 8 20 24 32);cbn;repeat split;try tauto;discriminate.
- exists(Build_record_table 40 52 56 32),(Build_record_table 40 52 56 8);cbn;repeat split;try tauto;discriminate.
- exists(Build_record_table 16 20 24 128),(Build_record_table 16 20 24 32);cbn;repeat split;try tauto;discriminate.
- exists(Build_record_table 48 32 32 32),(Build_record_table 48 32 32 8);cbn;repeat split;try tauto;discriminate.
Qed.
  Lemma Ykiq {F}(c:state 64 F)h owns bs ts arr old others off args ls rt:code c=Yi ->Yh1 c h owns bs ts arr old others ->List.In off Y03 ->YN(YBt off)(strlit "htab_union_into")args ->QJ.entry_call c(strlit "htab_union_into")args YBI ls rt ->exists src n,FLOOKUP ls(strlit "src")=Some(ValWord src) /\Yj c src 24=panSem.Word n/\w2n n<=inner_limit.
Proof.
intros C T I(_& <-)En.
destruct(Ykip off I)as(bs0&tspec&_&_&It&Ot&_).
pose proof T as(_&_&_&_&Ts&_&Fresh&_).
destruct(Fresh tspec It)as(q&Iq& (Slot&_));rewrite Ot in Slot.
destruct(Ykij c _ _ _ _ _ C En)as(sw&Es&Ls).
rewrite(Y8r c(strlit "ts")ts off _ Ts Slot)in Es;injection Es as<-.
destruct(YkiY c h owns bs ts arr old others q T Iq)as(n&Cell&Le).
exists(Qau.Yq q),n;auto.
Qed.
Definition Ykir {F}owns bs ts arr others(s:state 64 F):Prop:=exists h old,Yh1 s h owns bs ts arr old others.
Lemma Ykis {F}(initial:state 64 F)owns bs ts arr others:mapped initial ->forall off s t,List.In off Y03 ->reached QG.entry_call initial(YBt off)s ->Ykir owns bs ts arr others s ->evaluate(YBt off,s)=(None,t) ->Ykir owns bs ts arr others t.
Proof.
intros M off s t I At(h&old&T)Run;destruct(Ykip off I)as(b&x&Ib&Ob&Ix&Ox&Wd&_).
destruct(Yew5 initial s t h owns bs ts arr old others off b x M At Ib Ob Ix Ox Wd T Run)as(h2&old2&_&T2);exists h2,old2;exact T2.
Qed.
  Theorem Ykit {F}(initial x:state 64 F)hp owns bs ts arr old others q c:mapped initial ->reached QG.entry_call initial merge_program x ->Yh1 x hp owns bs ts arr old others ->Ykin q=true ->lreach merge_program x q c -> (exists off,List.In off Y03/\q=YBt off/\ forall args ls rt,YN q(strlit "htab_union_into")args ->QJ.entry_call c(strlit "htab_union_into")args YBI ls rt ->exists src n,FLOOKUP ls(strlit "src")=Some(ValWord src) /\Yj c src 24=panSem.Word n/\w2n n<=inner_limit) \/exists y,reached merge_program x Ywx y/\Ykir owns bs ts arr others y/\lreach Ywx y q c.
Proof.
intros M At T N L.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ At(Yaa _ _ _ _ L)))as Cc.
change merge_program with(Yh guestFn_merge_tx_into_block)in At,L|-*.
rewrite installed_union_order in At,L|-*.
destruct(Ykio(Ykir owns bs ts arr others)initial(Ykis initial owns bs ts arr others M)Ywx Y03 x q c(fun _ I=>I)At(ex_intro _ hp(ex_intro _ old T))N L)as[(off&I& -> &h&old2&Tc)|R];[left|right;exact R].
exists off;split;[exact I|split;[reflexivity|]];intros args ls rt Here En.
exact(Ykiq c h owns bs ts arr old2 others off args ls rt Cc Tc I Here En).
Qed.
  Example tail_shape:Ywx=Dec(strlit "outer")One Yf2D(Dec(strlit "bouter")One Yf2E merge_stage).
Proof. reflexivity. Qed.
Fixpoint no_stage(p:prog 64):bool:=negb(Ykid p)&&match p with|Seq a b|If _ a b=>no_stage a&&no_stage b|Dec _ _ _ b|While _ b|DecCall _ _ _ _ b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>no_stage b|_=>true end.
Lemma Ykiu {F}p(s:state 64 F)q u:lchild p s q u ->no_stage p=true ->no_stage q=true.
Proof.
destruct 1;intros C;try exact C;cbn[no_stage]in C;repeat match goal with H:(_&&_)%bool=true|-_=>apply andb_true_iff in H as[? ?]end;try assumption.
match goal with|-_(if ?c then _ else _)=true=>destruct c end;assumption.
Qed.
Lemma Ykiv {F}p(s:state 64 F)q u:lreach p s q u ->no_stage p=true ->Ykid q=false.
Proof.
intros R C;assert(Q:no_stage q=true)by(induction R as[|p0 s0 q u R IH L];[exact C|exact(Ykiu _ _ _ _ L IH)]).
destruct q;cbn[no_stage]in Q;apply andb_true_iff in Q as[Q _];apply negb_true_iff;exact Q.
Qed.
Definition Ykiw:=match merge_stage with Dec _ _ _ q=>q|_=>Skip end.
Example stage_rest_clean:no_stage Ykiw=true/\Ykid merge_stage=true/\Ykid(Dec(strlit "bouter")One Yf2E merge_stage)=false/\Ykid Ywx=false.
Proof. vm_compute;repeat split. Qed.
Definition Ykix:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]).
  Lemma tail_entry {F}(y:state 64 F)q c:Ykin q=true ->(q=merge_stage \/exists args,YN q(strlit "htab_union_into")args) ->lreach Ywx y q c ->exists o b,eval y Yf2D=Some o/\One=shape_of o/\eval(set_var(strlit "outer")o y)Yf2E=Some b/\ let e:=set_var(strlit "bouter")b(set_var(strlit "outer")o y)in reached Ywx y merge_stage e/\((q=merge_stage/\c=e) \/exists v,eval e Ykix=Some v/\lreach(While(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap")))merge_round) (set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")v e))q c).
Proof.
intros Ns Kind L;rewrite tail_shape in L|-*.
assert(Case:forall k sh e p,q=Dec k sh e p ->q=merge_stage)by(intros k sh e p ->;destruct Kind as[E|(a& [])];exact E).
destruct(QeN.lreach_first _ _ _ _ L)as[(E&_)|(p1&u1&E1&L1)];[exfalso;pose proof(Case _ _ _ _ E)as X;rewrite E in X;discriminate X|].
inversion E1;subst;rename val into o.
destruct(QeN.lreach_first _ _ _ _ L1)as[(E&_)|(p2&u2&E2&L2)];[exfalso;pose proof(Case _ _ _ _ E)as X;rewrite E in X;discriminate X|].
inversion E2;subst;rename val into b.
exists o,b;split;[assumption|split;[assumption|split;[assumption|]]].
split.
{ eapply reached_child;[eapply reached_child;[apply reached_root|exact(Yur _ _ _ _ E1)]|exact(Yur _ _ _ _ E2)]. }
rewrite merge_stage_shape in L2.
destruct(QeN.lreach_first _ _ _ _ L2)as[(E&Ec)|(p3&u3&E3&L3)];[left;split;[exact E|exact Ec]|right].
inversion E3;subst;rename val into v;exists v;split;[assumption|].
assert(Nm:q<>merge_stage).
{ intros ->;pose proof(Ykiv _ _ _ _ L3(proj1 stage_rest_clean))as X;rewrite(proj1(proj2 stage_rest_clean))in X;discriminate X. }
destruct Kind as[E|(args&Here)];[contradiction|].
destruct(QeN.lreach_first _ _ _ _ L3)as[(-> &_)|(p4&u4&E4&L4)];[contradiction|].
inversion E4;subst.
match goal with H:eval _(Const(n2w 0))=Some ?z|-_=>cbn[eval]in H;injection H as<- end.
destruct(QeN.lreach_first _ _ _ _ L4)as[(-> &_)|(p5&u5&E5&L5)];[contradiction|].
inversion E5;subst;[exact L5|exfalso].
destruct(QeN.lreach_first _ _ _ _ L5)as[(-> &_)|(p6&u6&E6&_)];[contradiction|inversion E6].
Qed.
  Theorem Ykiy {F}(initial x:state 64 F)hp owns bs ts arr old others:mapped initial ->reached QG.entry_call initial merge_program x ->Yh1 x hp owns bs ts arr old others ->outer_entries x 0 ->union_sites x inner_limit.
Proof.
intros M At T Empty u Ru.
pose proof(YJ _ _(proj1 M)_ _ At)as Cx.
destruct(Ykii x YBI u Cx(proj2(proj2 union_shape))Ru)as[L|(site&c&args&ls&rt&L&Here&En& -> &_)].
{ exfalso;exact(Ykim x u L). }
assert(Ns:Ykin site=true)by(destruct site;try reflexivity;contradiction).
assert(Goal1:exists src n,FLOOKUP ls(strlit "src")=Some(ValWord src) /\Yj c src 24=panSem.Word n/\w2n n<=inner_limit).
{ destruct(Ykit initial x hp owns bs ts arr old others site c M At T Ns L)as[(off&_&_&H)|(y&Ry&_&Ly)];[exact(H args ls rt Here En)|exfalso].
destruct(tail_entry y site c Ns(or_intror(ex_intro _ args Here))Ly)as(o&b&_&_&_&Re& [(-> &_)|(v&Ev&Lw)]);[rewrite merge_stage_shape in Here;contradiction|].
destruct(Empty _ _(reached_trans _ _ _ _ _ _ Ry Re)Ev)as(n& -> &Le).
destruct(QeN.lreach_first _ _ _ _ Lw)as[(-> &_)|(p6&u6&E6&_)];[contradiction|].
assert(Z:n=n2w 0)by(rewrite<-(n2w_w2n n);f_equal;lia);subst n.
inversion E6;subst;match goal with H:eval _(Cmp _ _ _)=Some(ValWord ?w),W:?w<>_|-_=>apply W;cbn[eval set_var set_locals locals]in H;rewrite !FLOOKUP_UPDATE in H;cbn in H;injection H as<-;reflexivity end. }
destruct Goal1 as(src&n&Ls&Cell&Le);exists src,n;split;[exact Ls|exact(conj Cell Le)].
Qed.
End QdLD.
Module QdLE.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qau QZ QJ QQ Qac QbX Qab QiG Qay Qg2 QN QT QaX Qw9.
Import finite_map.
Import string.
Import mlstring.
Import Qa7 Qjj Qbk Qay QaT Qau Qg2 QJ Qeg.
Import alignment.
Import Q2q.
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
Import QN QT QQ QaP QhS Qeg QJ Qms Qhi Qgq Qj0 Qab.
Import alignment.
Import Qh8 QlP QnZ Qn0 QZ.
Import Qp2 Q0a QZO QaN7 Qnk Qj0 QRM Qo9 QbA Qa0 Qa7 Qau Qbk QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QeN Qc5p Qb9Q Qb9N Qb9O QwS Qo9 Qnk Qat4 QVM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation YBI:=(Yh guestFn_htab_union_into).
Import SiteTracker QdLC QdLD.
Import Qb0c QaQ Qnr QdK0.
Theorem mark_ready {F} (s u:state 64 F)bs tx msg fence first owns:mapped s ->reached YKw s(Yh guestFn_htab_set)u ->YZ u bs tx msg fence first owns ->exists h q,YIb u h q.
Proof.
intros M A(h&old&fresh&warm&Ptr&_&Hi&_&_&_&_&_&_&Ts&_&Bind&_&Grp&_).
destruct(Y2X s u tx(proj1 M)A Ts)as(tab&key&_&Cell&T&_).
set(spec:=Build_record_table 24 52 56 32).
assert(In:List.In spec tx_rows)by(unfold spec,tx_rows;cbn;tauto).
destruct(Ybo u tx _ fresh spec Bind In)as(pre&q&post& -> & (_&Field) &_).
change(Yj u tx 24=Word(Yq q))in Field;rewrite Cell in Field;injection Field as ->.
exists h,q;split;[exact(path_mapped _ _ _ _ M A)|split;[exact T|split;[exact Ptr|split;[exact Hi|]]]].
refine(proj1(proj1 Grp q _)).
apply List.in_or_app;left;apply List.in_or_app;right;apply List.in_or_app;right;left;reflexivity.
Qed.
End QdLE.
Module QFx.
Import words.
Import lemmas.
Import asm.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qam QHP QU QZ Qab QaN QaX QaP Qad Qau QaCl ProtectedGlobal Qap QaA.
Import QN QT QG QQ QJ Qe7 QfA Qgr QX9.
Open Scope N_scope.
Import QN QT QG QQ QJ Qe7 QfA QX9 QdJ8 QdJ9 Qgr.
Open Scope N_scope.
Import QbX QdJ8 QdJA QdJG Qjf Qbe FrameIterationWork QG.
Import QU QQ ProtectedGlobal Qap QaA QbY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qa7 Qau Qad QT QU QQ QN Qhi Qab QaT QJ.
Import Qeg QEc.
Import QwM SiteTracker.
Import Permutation.
Import lemmas.
Import Qiq QZ QaP.
Import QG QHP QbJ QwM QaN Qam.
Import Qpt Qb5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdK0 QVM QcL Qad QdL6.
Definition Ykiz n:=68000000000000+62502*n+12*(1+w2n Yy).
Theorem Ykj0 {F}(s:state 64 F)n:YkZZ YKw s ->has_heap s ->mapped s ->YkTR s n ->n<2^63 ->Qb5.Ybr s YKw(Ykiz n).
Proof.
intros P Heap M(tx&outer&addr&Ts&Slot&Addr&Values)Small.
set(scan:=30+YkTJ+12*(1+w2n Yy)+62502*n+YN5).
assert(Exact:Qb5.Ybr s YKw(5+(YF YkTF+(get_price+(1+(7+scan)))))).
{ apply(YkTO s(strlit "outer")One(Ybb(strlit "ts")32)YkTF);intros v V.
assert(v=ValWord outer)as ->.
{ cbn[Ybb YfK eval extra.OPT_MMAP]in V;rewrite Ts in V;change(mem_load One(tx+(n2w 32+n2w 0))%w(memaddrs s)(memory s)(structs s)=Some v)in V.
rewrite(proj1 WORD_ADD_0)in V;cbn[mem_load mem_load_f]in V;destruct(classical_dec _)in V;[|discriminate V];unfold Yj in Slot;rewrite Slot in V;injection V as<-;reflexivity. }
set(en:=set_var(strlit "outer")(ValWord outer)s).
assert(O:Ya en(strlit "outer")outer)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(A:Ya en(strlit "addr")addr)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
assert(Entry:forall body ls rt,QJ.entry_call en(strlit "htab_get")[Var Local(strlit "outer");Var Local(strlit "addr")]body ls rt ->body=Yh guestFn_htab_get/\rt=Comb[One;One] /\FLOOKUP ls(strlit "t")=Some(ValWord outer) /\FLOOKUP ls(strlit "key")=Some(ValWord addr)).
{ intros body ls rt(vs&Args&Look&_);cbn[extra.OPT_MMAP eval]in Args;rewrite O,A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;change(code en)with(code s)in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as<- <- <-;repeat split;reflexivity. }
change YkTF with(DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Local(strlit "outer");Var Local(strlit "addr")]destroy_rest).
apply(YkTP _ _ _ _ _ get_price(1+(7+scan))en M).
- intros body ls rt E;destruct(Entry body ls rt E)as(-> &_).
assert(Fn:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
intros r t k Run Ok W;exact(@YLu F _ _ _ _ _ Fn YkTV(set_locals ls(dec_clock en))r t k M Run Ok W).
- intros body ls rt v u E Run Shape;destruct(Entry body ls rt E)as(-> & -> &Lt&Lk).
set(st:=set_locals ls(dec_clock en))in*.
pose proof(YwX st u v(proj1 M)Run)as Fr;change(Yl st)with(Yl s)in Fr.
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
set(af:=set_var(strlit "m")v(set_locals(locals en)u)).
assert(Name:FLOOKUP(locals af)(strlit "m")=Some v)by(unfold af;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change destroy_rest with(Seq destroy_guard YZk).
apply(YrZ af destroy_guard YZk 7 scan).
+intros r t k Ru Ok W;exact(@YeF F _ YLu _ _ YkTW af r t k Mu Ru Ok W).
+intros w Go;destruct(YMw st u v Run)as[Miss|(x&val&_&_&Hit)].
*exfalso;rewrite Miss in Name;exact(YkTU af w Name Go).
*destruct(YIH v Shape)as(flag&value&Pair);pose proof Hit as Both;rewrite Pair in Both;injection Both as _ Value;subst val.
assert(Found:evaluate(Yh guestFn_htab_get,st)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord value])),u))by(rewrite<-Hit;exact Run).
destruct(YkTX s af n value Fr(YOr st u outer addr value _(proj1 M)Lt Lk Values Found))as(c&G&Le).
rewrite Hit in Name;pose proof(YkTT af w value Name Go)as ->.
assert(R:reached YKw s YZk af).
{ eapply reached_child;[|exact(seq_right_run destroy_guard _ af af Go)].
eapply reached_child;[|exact(continuation_run(strlit "m")_ _ _ destroy_rest en _ _ _ _ _ E Run Shape Shape)].
eapply reached_child;[apply reached_root|exact(dec_run _ One _ _ _ _ V eq_refl)]. }
assert(Haf:has_heap af)by(change(has_heap(Yl u));rewrite Fr;exact Heap).
exact(YkiU YKw s af value c n R P Haf Mu Name G Le Small). }
intros r t k E Ok W;pose proof(Exact r t k E Ok W)as B;unfold scan,Ykiz in*.
change(YF YkTF)with 3 in B||(let x:=eval vm_compute in(YF YkTF)in change(YF YkTF)with x in B).
unfold get_price,YN5,YkTJ in*;lia.
Qed.
Import QdLE Q0M QAH QaQ.
Definition YiB:=Ykiz inner_limit.
Theorem Ykj1 {F}(s:state 64 F)tx hp log key outer prior addr:mapped s ->Ynr s tx hp log key outer prior ->Ya s(strlit "addr")addr -> (forall u,reached YKw s(Yh guestFn_htab_set)u ->exists bs tx' msg fence first owns,YZ u bs tx' msg fence first owns) ->Qb5.Ybr s YKw YiB.
Proof.
intros M D A Sites.
refine(Ykj0 s inner_limit _ _ M(YkhK s tx hp log key outer prior addr D A)eq_refl).
- intros u R;destruct(Sites u R)as(bs&tx' &msg&fence&first&owns&G).
exact(mark_ready s u bs tx' msg fence first owns M R G).
- destruct D as(_&_&_&_&H&Hi&_);exists 0,hp;split;[exact H|lia].
Qed.
End QFx.
Module Qmm.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qah Qaw QcH Qb6 Qe7 QaJ QbV QfA QcN QcO Qgr Qwh Qzn Qxd Qa3 QJG Qdw QjP Qgw Qvx Qdq Qfe.
Import Qbr Qa5 FrameIterationWork QaR.
Import QuL Qwq Qdr Qag Qmi QcoU Qbs QaI Qaa.
Import words.
Import finite_map.
Import Ast.
Import QN QT QJ QaN Qag Qc4 ProtectedGlobal.
Import QG Qam QQ QY Qby QaX Qad Qac Qah QaT.
Import lemmas.
Import Qaw QZ QgU QaJ QbX Qab Qau Qfq Qa7.
Import alignment.
Import QbJ Qfp Qfx Qao.
Import Qet.
Import extra.
Import option.
Import QbY QaP Qat QtL.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK.
Import QhK Qa3 Qa6 Qbb Qhi.
Import Qb6 QcH.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO Qaa Qam Qgq.
Import ffi.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QaJ QN1 QKQ.
Import words alignment.
Import SourceSemantics.
Import Qat QZ Qby Qau Qbs QN QT QJ Qag QG QQ QY QaX Qac Qah QaT Qaw Qab QbJ.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbJ QaX.
Import QaJ QN1 Qb0z QZ QQ QaI Qfx Qac QJ Qab Qfp QY QN Qbs.
Import Base.
Import Qaw Qat QZ QaN Qfx Qfp Qau Qad Qam Qbs QhK QcYT QcYU QT Qaa Qah QQ QaI Qac QJ Qab QY QN QG.
Import HostMemory.
Import pan_commonProps.
Import Qat Qb4 Qau QhK QT QYQ QcoY QN1 Qao Qcoi QZ.
Import Qaw Qgi Qkh Qaa FrameIterationWork Qa5 Qam Qah Qcs Qbr QaR QQ QaI QbF Qb8 Qac QJ Qab QhE QcKa QY QN QG Qa3.
Import QcM.
Import BBCopy.
Import BBPc.
Import SourceSemantics.
Import Qat.
Import QnS QkI QgA QfJ QmF Qet Qkn Qaw QcM Qh0.
Import BBCopy.
Import Qac Qby Qb8 Qah Qag Qcl QY QaI QbF Qa3.
Import QO2 QPC Qof Qsu QbJ QBm.
Import Qr6 Qj5 QUU QEN Qada Qcw QdQ QJ QG QaX Ql3 Qbb QT Qao QN QQ Qam QZ Qa6 QuP QbY Qab.
Import FrameIterationWork QfC QaR.
Import Qa5.
Import Qer QYQ Qbr Qge Qcoj Qgc Qjx Qkm Qaa Qad Qcs QaJ.
Import SourceAllocation.
Import Classical.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import list rich_list.
Import QnS Qwq Qfg QJ Qi6 QcTF QuC QcU QN QG QbV QuL Qkm Qjx QaI Qbr Qa5 QaR Qcs Qge QcZW Qgc QdKq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Definition scratchStart:N:=2952790016.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation finish_code:=(Yh guestFn_finish_child).
    Lemma Ykj2 input ctxt s0 k lower(s site en:S)rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgR start(lower+1) ->reached QG.entry_call start driver s ->Yn2 s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->w2n Yy<=w2n(rec+n2w 16)%w ->Yan Yaq(Yc8 s)=true ->lower+1+1<=clock(Yc8 s) ->follows_route YwW YR(dec_clock(Yc8 s))YmS site ->child_run YmS site Qcw.finish_body en ->False.
Proof.
intros D start Layout At Root Cur High On Late Route Edge.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(prefix_entry s)as Pre.
pose proof(reached_trans _ _ _ _ _ _ At(Yck s _ Pre))as Loop.
destruct(Ye8 _ On)as(w&G&Pos&Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl))as Iter.
set(x:=dec_clock(Yc8 s))in*.
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
destruct(Yieq x site(proj1 Mx)Route)as(mid&ep&Sel&Same&Epi&Kind&Frame).
pose proof(epilogue_high_from_heads input ctxt s0 k(lower+1)s(Yc8 s)_ en(rec+n2w 16)%w D Layout At Pre On Late Iter Route Edge High)as Keep.
destruct Root as(ev&rec0&Ev&Cur0&Tag).
rewrite Cur in Cur0;injection Cur0 as<-.
assert(Fe:Yl en=Yl ep).
{ rewrite<-Frame;inversion Edge;subst;reflexivity. }
assert(Mid:mapped mid)by(change(mapped(Yl mid));rewrite Same;exact Mx).
assert(CurE:FLOOKUP(globals ep)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite(Yap _ _(proj2 active_writer_table)(QdQ.epilogue_call,mid)(proj1 Mid)eq_refl _ _ Epi).
change(FLOOKUP(globals(Yl mid))(strlit "cur_cont")=Some(ValWord rec));rewrite Same;exact Cur. }
assert(TagE:Yj ep rec 16=panSem.Word(n2w 0)).
{ unfold Yj;change(memory(Yl ep)(rec+n2w 16)%w=panSem.Word(n2w 0));rewrite<-Fe.
change(memory en(rec+n2w 16)%w=panSem.Word(n2w 0));rewrite Keep;exact Tag. }
unfold YlE in Kind;cbn[eval]in Kind.
destruct(eval ep(Ybb(strlit "cur_cont")16))as[[[v]| | ]|]eqn:Read;try discriminate Kind.
pose proof(Ym0 ep _ _ _(YdJ ep _ rec 16 CurE)Read)as Cell.
change(Yj ep rec 16=panSem.Word v)in Cell;rewrite TagE in Cell;injection Cell as<-.
vm_compute in Kind;discriminate Kind.
Qed.
  Definition YmF(start x:S)bs pl rows n bo arr tx log buf msg fence first floor:=YbV bs tx log bo arr floor/\YbX start x/\You bs tx msg fence first x/\ Qp1.payment_packet start bs tx msg fence first x/\ QqM.receipt_journal x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Yip bs pl rows n bo arr tx log buf msg fence first x.
Lemma Ykj3(start head x:S):Yj3H start head 2 ->Qbr.driver_prefix head x ->Yan Yaq x=true ->2<=clock x ->exists bs pl rows n bo arr tx log buf msg fence first floor,YmF start x bs pl rows n bo arr tx log buf msg fence first floor.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&Live&Bounds&Past&Paid&Chains)Pre On Time.
destruct(Past x Pre On Time)as(Hist&Here).
destruct(Paid x Hist On Time)as((Bank&Keys) &Packet&_&Journal).
exists bs,pl,rows,n,bo,arr,tx,log,buf,msg,fence,first,floor.
exact(conj Bounds(conj Bank(conj Keys(conj Packet(conj(Journal Pre Here x eq_refl)(Chains x Hist On Time)))))).
Qed.
Definition Ykj4(start en:S):=exists head x site bs pl rows n bo arr tx log buf msg fence first floor,reached QG.entry_call start driver head/\Qbr.driver_prefix head x/\Yan Yaq x=true/\2<=clock x/\ follows_route YwW YR(dec_clock x)YmS site/\child_run YmS site Qcw.finish_body en/\ Yl en=Yl site/\YmF start x bs pl rows n bo arr tx log buf msg fence first floor.
Theorem Ykj5:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall en,reached QG.entry_call start finish_code en ->2<=clock en ->Ykj4 start en).
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _ YcE(Yae _ _ YeR YkhH)))).
intros input ctxt s0 k(D&Facts& (Meter&_) &Heads);cbv zeta;intros en At Time.
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
set(start:=set_clock k s0)in*.
pose proof(Yab _ _ _ D)as B.
destruct(Ygb start M B(Ygc _(proj1 M)Sites))as(U0&P0).
destruct(Ycn _ _ _ U0 P0)as(U&P).
destruct(YdCd start en(proj1 M)At)as(head&x&site&Hd&Pre&On&Route&Edge&Frame).
assert(Late:2<=clock x).
{ pose proof(Yay _ _ _ _(reached_child _ _ _ _ _ _(Qby.YdG _ _ _ _ _ Route)Edge))as X.
change(clock en<=clock x-1)in X;lia. }
pose proof(Yay _ _ _ _(Qcs.Yck head x Pre))as Bs.
change(clock x<=clock head)in Bs.
destruct(classic(YmV head))as[Done|Open].
- exfalso.
destruct(proj2 Meter 0 U P)as((_&Inside) &_&Layout&_).
destruct(Inside(N.le_0_l _))as(_&Setters&Auth&_).
assert(Roots:YQc start(0+1))by(intros s L R;exact(YHZ input ctxt s0 k(0+1)D(Yiv _ _ Setters) (proj1(YmU start 0(0+1)ltac:(lia)Auth)) (proj1 Meter _ U P)U P s ltac:(lia)R)).
destruct(Yj3M input ctxt s0 k 0 head x D U P Roots Layout Hd Done Pre On ltac:(lia))as(Root& ->).
pose proof Root as(ev0&rec0&_&Cur0&_).
destruct(Yj2G input ctxt s0 k head(0+1)rec0 D U P Hd ltac:(lia)Cur0)as(Low0&High0).
refine(Ykj2 input ctxt s0 k 0 head site en rec0 D Layout Hd Root Cur0 _ On ltac:(lia)Route Edge).
change(w2n Yy)with scratchStart;change(2952790016<=w2n rec0)in Low0;change scratchStart with 2952790016;rewrite Yo by lia;lia.
- destruct(Ykj3 start head x(Heads head Hd ltac:(lia)Open)Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&H).
exists head,x,site,bs,pl,rows,n,bo,arr,tx,log,buf,msg,fence,first,floor.
exact(conj Hd(conj Pre(conj On(conj Late(conj Route(conj Edge(conj Frame H))))))).
Qed.
End Qmm.
Module QIx.
Import QcVR Qtk QEF.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import QUl Qbl1 Qbfi Qbf8 QdU Q1d Qat QT QbO QJ Qab QcRE QmM QfL Qpv QN.
Open Scope N_scope.
Import QlU Qkf Qau QJ QIH QJd QcK Qra QHl.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Section TrackCache.
Context(cacheTag:Ygv).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Definition no_destroy(l:list funname)f:=in_list l f&&negb(bool_decide(f=strlit "destroy_storage")||bool_decide(f=strlit "destroy_account")).
End TrackCache.
End QIx.
Module QCK.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QajD QT Qab QJ QN Qbs.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QbMZ Q62 QaN Q4M Qaq QJ QN.
Import Qbl3 Qbs QcK QfH.
Import alignment.
Import Qab QcVR.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.
Import Qbl1 QTd Q1d Qbl4 Qat QT QbO QfH QJ QmG QN QEJ QbMY Q2A QIH QJd QcK QW5 Qra QHl QhM QIx.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Section Unique.
Variables(mark:prog 64->bool)(outside allow:funname->bool)(root:prog 64).
Hypothesis closed:forallb(Qav.YaG mark outside)(functions guestAst)=true.
Hypothesis table:forallb(Qav.YaG(fun a=>negb(separated mark outside a))allow)(functions guestAst)=true.
Hypothesis start_ok:Qav.excludes_site(fun a=>negb(separated mark outside a))allow root=true.
End Unique.
Section Receiver.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation fields:=(Comb[One;One;One;One]).
Local Abbreviation end_return:=(panLang.Return(Const(n2w 0))).
Local Definition receiver_add:prog 64:=panLang.Call(Some(Some(Local,strlit "nb"),None))(strlit "u256_add") [panLang.Load fields(Op asm.Add[Var Local(strlit "r");Const(n2w 8)]);Var Local(strlit "amount")].
Local Definition commit_receiver:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit") [Var Local(strlit "recipient");Var Local(strlit "r")].
Local Definition receiver_balance_suffix:prog 64:=DecCall(strlit "r")One(strlit "get_account")[Var Local(strlit "recipient")] (Seq(Ydal(strlit "r")) (Seq receiver_add(Seq(Ydaj(strlit "r"))(Seq commit_receiver end_return)))).
Local Example receiver_callees:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\ FLOOKUP Yi(strlit "u256_add")=Some([(strlit "a",fields);(strlit "b",fields)], (Yh guestFn_u256_add,fields)) /\ FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
End Receiver.
Section Walk.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation getter:= (strlit "get_account").
Local Abbreviation recipient_args:= ([Var Local(strlit "recipient")]).
Definition move_reach:=Eval vm_compute in Yob move.
Definition move_commit key account(p:prog 64):bool:=match p with|panLang.Call(Some(None,None))f[Var Local k;Var Local v]=>bool_decide(f=strlit "modify_state_commit") &&bool_decide(k=key) &&bool_decide(v=account) |_=>false end.
Definition receiver_point:=move_commit(strlit "recipient")(strlit "r").
Definition invokes(f:funname)(p:prog 64):bool:=match p with panLang.Call _ g _|DecCall _ _ g _ _=>bool_decide(g=f)|_=>false end.
Definition other_point p:=invokes(strlit "modify_state_commit")p&&negb(Y2E p||receiver_point p).
Definition commit_mark(p:prog 64):bool:=Ylo p commit.
Example move_through_table:forallb(YtM[strlit "modify_state_commit"]commit_mark(in_list move_reach))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example move_through:Qav.excludes_site commit_mark(in_list move_reach)move=true.
Proof. vm_compute;reflexivity. Qed.
Example commit_marked:commit_mark commit=true.
Proof. vm_compute;reflexivity. Qed.
Example receiver_point_table:forallb(Qav.YaG receiver_point(in_list move_reach))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example other_point_table:forallb(Qav.YaG other_point(in_list move_reach))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example other_point_move:Qav.excludes_site other_point(in_list move_reach)move=true.
Proof. vm_compute;reflexivity. Qed.
Local Example recipient_suffix_checked:prefix_target YdaU[]move=Some receiver_balance_suffix/\ YdaU receiver_balance_suffix=true/\YN receiver_balance_suffix getter recipient_args.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example move_writer_decls:FLOOKUP Yi(strlit "acct_copy")=Some([(strlit "a",One)],(Yh guestFn_acct_copy,One)) /\ FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)) /\ YeV(strlit "acct_copy")=true/\YeV(strlit "modify_state_commit")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example move_destroy_table:forallb(YtM[strlit "modify_state_commit"]Yll(no_destroy move_reach))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example move_destroy_root:Qav.excludes_site Yll(no_destroy move_reach)move=true.
Proof. vm_compute;reflexivity. Qed.
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).
Local Example get_declaration:FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeV get=true.
Proof. vm_compute;split;reflexivity. Qed.
End Walk.
End QCK.
Module Qjl.
Import QS4 QcVR Qtk Qda QEF.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import QjC QgW QUl Qbl1 QBK Qbfi Qbf8 QGC QdU QE2 Qb3 Q1d QFh QeB Qat QT QD4 QU Qan QaF Qah Qvg QQ QbO Qt5 Qod Qac Qai QJ Qb0 Qab Qaj QcRE QTr QmM QfL Qpv QnN QY QN Qar Qdm QG Qay QcTd QhU Qag Qa8 Qm0 QdV QcR Qj3 QiT QlY Qbg QaV Qaf.
Open Scope N_scope.
Import QlU Qkf Qau QJ QIH QJd QcK QW5 Qra QHl QhM.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaN QQ Qac Qab Qaf QJ QY Qae Qbs Qad QN.
Import QTd QaO QU Qaa QdO QIx QCK QajD QajE.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation copy:=(Ydal(strlit "a")).
Definition writer_commit:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")].
Definition writer_body(T:prog 64):prog 64:=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")](Seq copy T).
Definition writer_point(p:prog 64):bool:=match p with|panLang.Call(Some(None,None))f[Var Local k;Var Local v]=>bool_decide(f=strlit "modify_state_commit") &&bool_decide(k=strlit "addr") &&bool_decide(v=strlit "a") |_=>false end.
Lemma writer_point_shape p:writer_point p=true ->p=writer_commit.
Proof.
destruct p;try discriminate;cbn[writer_point].
repeat match goal with|-context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro H;apply andb_true_iff in H as[H C];apply andb_true_iff in H as[A B];apply bool_decide_spec in A,B,C;subst;reflexivity.
Qed.
  Lemma reached_step {F}p(s:state 64 F)q u:reached p s q u ->q=p/\u=s \/exists p1 s1,child_run p s p1 s1/\reached p1 s1 q u.
Proof.
intro R;induction R as[|a v q u R IH E];[now left|right].
destruct IH as[[-> ->]|(p1&s1&First&Later)];[exists q,u;split;[exact E|constructor]|].
exists p1,s1;split;[exact First|exact(reached_child _ _ _ _ _ _ Later E)].
Qed.
Definition late_run {F}lower p(s:state 64 F):Prop:=forall r t,evaluate(p,s)=(r,t) ->lower<=clock t.
Lemma late_reached {F}lower p(s:state 64 F)q u:late_run lower p s ->reached p s q u ->late_run lower q u.
Proof.
intros L R;induction R as[|a v q u R IH E];[exact L|intros r t Run].
pose proof(Qgq.YFb _ _ _ _ E)as X;rewrite Run in X;cbn[snd]in X.
destruct(evaluate(a,v))as[r0 t0]eqn:Z;pose proof(IH _ _ Z);cbn[snd]in X;lia.
Qed.
Lemma step_seq {F}a b(s:state 64 F)mark q u:mark(Seq a b)=false ->mark q=true ->reached(Seq a b)s q u ->reached a s q u \/exists m,evaluate(a,s)=(None,m) /\reached b m q u.
Proof.
intros N Q R;destruct(reached_step _ _ _ _ R)as[[->_]|(p1&s1&E&Later)];[rewrite N in Q;discriminate Q|].
inversion E;subst;[now left|right;eauto].
Qed.
Lemma step_call {F}key sh f args b(s:state 64 F)(mark:prog 64->bool)q u:mark(DecCall key sh f args b)=false ->mark q=true ->reached(DecCall key sh f args b)s q u -> (exists body ls rt,QJ.entry_call s f args body ls rt/\reached body(set_locals ls(dec_clock s))q u) \/exists body ls rt val m,QJ.entry_call s f args body ls rt/\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),m) /\shape_of val=sh/\shape_of val=rt/\ reached b(set_var key val(set_locals(locals s)m))q u.
Proof.
intros N Q R;destruct(reached_step _ _ _ _ R)as[[->_]|(p1&s1&E&Later)];[rewrite N in Q;discriminate Q|].
inversion E;subst;[left;eauto 7|right;do 5 eexists;repeat split;eauto].
Qed.
Definition amount_shaped {F}(s:state 64 F):Prop:= (forall v,FLOOKUP(locals s)(strlit "amount")=Some v ->shape_of v=Comb[One;One;One;One]) /\ (forall v,FLOOKUP(locals s)(strlit "h")=Some v ->shape_of v=One) /\ (forall v,FLOOKUP(globals s)(strlit "empty_code_hash")=Some v ->shape_of v=One).
Record changed_copy {F}(hp:word 64)(s u:state 64 F):Prop:=Build_changed_copy { copy_names:globals u=globals s;copy_domain:memaddrs u=memaddrs s;copy_bytes:be u=be s;YaXM:FLOOKUP(locals u)(strlit "addr")=FLOOKUP(locals s)(strlit "addr");copy_pointer:FLOOKUP(locals u)(strlit "a")=FLOOKUP(locals s)(strlit "a");copy_amount:FLOOKUP(locals u)(strlit "amount")=FLOOKUP(locals s)(strlit "amount");copy_hash:FLOOKUP(locals u)(strlit "h")=FLOOKUP(locals s)(strlit "h");copy_other:forall a,w2n a+8<=w2n hp \/w2n hp+56<=w2n a ->memory u a=memory s a }.
Definition writer_tail(T:prog 64):Prop:=forall F(s u:state 64 F)hp,mapped s ->Ya s(strlit "a")hp ->w2n hp+56<=2952790016 ->amount_shaped s ->reached T s writer_commit u ->changed_copy hp s u.
Definition point_reach:=Eval vm_compute in Yob getter.
Local Example point_table:forallb(Qav.YaG writer_point(in_list point_reach))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example point_getter:Qav.excludes_site writer_point(in_list point_reach)getter=true.
Proof. vm_compute;reflexivity. Qed.
Local Example empty_hash_table:forallb(fun d=>negb(in_list point_reach(fst d))||keeps_key(strlit "empty_code_hash")(in_list point_reach)(fst(snd(snd d))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example empty_hash_getter:keeps_key(strlit "empty_code_hash")(in_list point_reach)getter=true.
Proof. vm_compute;reflexivity. Qed.
Lemma getter_no_point {F}(s:state 64 F)u:code s=Yi ->reached getter s writer_commit u ->False.
Proof. intros C R;pose proof(Qav.YaS _ _ point_table getter s writer_commit u C point_getter R)as X;vm_compute in X;discriminate X. Qed.
Local Example writer_callees:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\ FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;split;reflexivity. Qed.
Lemma changed_copy_refl {F}hp(s:state 64 F):changed_copy hp s s.
Proof. constructor;reflexivity. Qed.
Lemma changed_copy_trans {F}hp(s t u:state 64 F):changed_copy hp s t ->changed_copy hp t u ->changed_copy hp s u.
Proof. intros[A1 A2 A3 A4 A5 A6 A7 A8][B1 B2 B3 B4 B5 B6 B7 B8];constructor;try congruence;intros a W;rewrite(B8 a W);exact(A8 a W). Qed.
Lemma changed_store {F}(s t:state 64 F)hp off e(W:N):off+W<=56 ->w2n hp+56<=2952790016 ->Ya s(strlit "a")hp -> (forall w,eval s e=Some w ->8*N.of_nat(length(flatten w))<=W) ->evaluate(Store(Op asm.Add[Var Local(strlit "a");Const(n2w off)])e,s)=(None,t) ->changed_copy hp s t.
Proof.
intros Fit Room Ptr Width Run.
assert(Off:w2n(hp+n2w off)%w=w2n hp+off)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Address:eval s(Op asm.Add[Var Local(strlit "a");Const(n2w off)])=Some(ValWord(hp+n2w off)%w))by exact(Ybh s _ hp(n2w off)Ptr).
destruct(YM8 _ e s t None(hp+n2w off)%w W Address ltac:(change(dimword 64)with 18446744073709551616;lia)Width Run)as(G&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
constructor;[exact G|exact D|exact B| | | | |].
1-4:exact(Ybf _(Store(Op asm.Add[Var Local(strlit "a");Const(n2w off)])e)eq_refl _ _ _ Run Logic.I).
intros a H;apply Keep;unfold Ymu;rewrite Off;lia.
Qed.
Definition copy_reach:=Eval vm_compute in Yob(Yh guestFn_acct_copy).
Definition copy_allow f:=in_list copy_reach f||bool_decide(f=strlit "acct_copy").
Local Example YNf:forallb(Qav.YaG writer_point copy_allow)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example copy_root:Qav.excludes_site writer_point copy_allow copy=true.
Proof. vm_compute;reflexivity. Qed.
Lemma copy_no_point {F}(s:state 64 F)u:code s=Yi ->reached copy s writer_commit u ->False.
Proof. intros C R;pose proof(Qav.YaS _ _ YNf copy s writer_commit u C copy_root R)as X;vm_compute in X;discriminate X. Qed.
Section Path.
Variable T:prog 64.
Hypothesis tail:writer_tail T.
Local Abbreviation body:=(writer_body T).
Theorem writer_to_commit {F}(s w:state 64 F)addr:mapped s ->Ya s(strlit "addr")addr ->amount_shaped s -> (forall en loaded value,reached body s getter en ->Yl en=Yl s ->Ya en(strlit "addr")addr ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->exists hp,Yn loaded hp/\aligned 3 hp/\w2n hp<=w2n Yy) ->reached body s writer_commit w ->exists en loaded value hp next,reached body s getter en/\Yl en=Yl s/\Ya en(strlit "addr")addr/\ evaluate(getter,en)=(Some(panSem.Return value),loaded) /\ Ya w(strlit "addr")addr/\Ya w(strlit "a")hp/\fresh_output loaded w hp next/\table_heap_frame loaded w hp next.
Proof.
intros Map Addr Amount Position Way.
unfold writer_body at 1 in Way.
assert(Arg:forall ls rt b,QJ.entry_call s(strlit "get_account")[Var Local(strlit "addr")]b ls rt ->b=getter/\Ya(set_locals ls(dec_clock s))(strlit "addr")addr).
{ intros ls rt b(vs&Args&Lookup&_);rewrite(proj1 Map)in Lookup;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
destruct(Qbw.Yd8 _ _ _ _ _ _ _ _(proj1 writer_callees)Lookup)as(x&E&Name& ->).
injection E as<-;split;[reflexivity|exact Name]. }
destruct(step_call _ _ _ _ _ _ writer_point writer_commit w eq_refl eq_refl Way)as[(b&ls&rt&En&In)|(b&ls&rt&value&loaded&En&ReadRun&Shape&Ret&AtCopy)].
{ destruct(Arg _ _ _ En)as(-> &_);exfalso;refine(getter_no_point _ _ _ In);exact(proj1 Map). }
destruct(Arg _ _ _ En)as(-> &AddrIn).
assert(ReadAt:reached body s getter(set_locals ls(dec_clock s)))by(eapply reached_child;[constructor|eapply bound_run;exact En]).
destruct(Position _ _ _ ReadAt eq_refl AddrIn ReadRun)as(hp&Heap&Align&Cap).
assert(ToCopy:reached body s(Seq copy T)(set_var(strlit "a")value(set_locals(locals s)loaded)))by(eapply reached_child;[constructor|exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ En ReadRun Shape Ret)]).
set(before:=set_var(strlit "a")value(set_locals(locals s)loaded))in*.
pose proof(path_mapped _ _ _ _ Map ToCopy)as Mb.
destruct(step_seq _ _ _ writer_point writer_commit w eq_refl eq_refl AtCopy)as[In|(copied&Copy&Later)].
{ exfalso;refine(copy_no_point _ _ _ In);exact(proj1 Mb). }
destruct(Ydan before copied(strlit "a")hp Mb Heap Align Cap Copy)as(Ptr&Fit&NamesCopy&Frame&HighCopy).
pose proof(reached_child _ _ _ _ _ _ ToCopy(seq_right_run _ _ _ _ Copy))as AtTail.
assert(Room:w2n hp+56<=2952790016)by(pose proof(proj2(table_heap_span _ _ _ _ Frame))as Limit;change(w2n Yy)with 2952790016 in Limit;lia).
assert(Shaped:amount_shaped copied).
{ destruct Amount as(Am&Ha&Em).
split;[|split];intros x0 W.
- rewrite(Ybf(strlit "amount")copy eq_refl _ _ _ Copy Logic.I)in W.
unfold before in W;cbn[set_var set_locals locals]in W;rewrite FLOOKUP_UPDATE in W;exact(Am x0 W).
- rewrite(Ybf(strlit "h")copy eq_refl _ _ _ Copy Logic.I)in W.
unfold before in W;cbn[set_var set_locals locals]in W;rewrite FLOOKUP_UPDATE in W;exact(Ha x0 W).
- rewrite NamesCopy,FLOOKUP_UPDATE in W;cbn[set_var set_locals globals]in W.
apply(Em x0);rewrite<-W;symmetry.
exact(Yap(strlit "empty_code_hash")(in_list point_reach)empty_hash_table(getter,set_locals ls(dec_clock s))(proj1 Map)empty_hash_getter _ _ ReadRun). }
destruct(tail F copied w hp(path_mapped _ _ _ _ Map AtTail)Ptr Room Shaped Later)as[Names Dm By La Lp _ _ Other].
assert(Address:Ya w(strlit "addr")addr).
{ unfold Ya;rewrite La,(Ybf(strlit "addr")copy eq_refl _ _ _ Copy Logic.I).
unfold before;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr. }
assert(Account:Ya w(strlit "a")hp)by(unfold Ya;rewrite Lp;exact Ptr).
destruct Frame as[OldPtr Next Al Span Block Tx Domain Byte Older].
assert(High:forall a,2952790016<=w2n a ->memory w a=memory before a).
{ intros a Sa;rewrite(Other a)by(right;lia);exact(HighCopy a Sa). }
exists(set_locals ls(dec_clock s)),loaded,value,hp,(Yac hp(n2w 56)).
refine(conj ReadAt(conj eq_refl(conj AddrIn(conj ReadRun(conj Address(conj Account(conj _ _))))))).
- constructor;cbn[set_locals dec_clock globals memory].
+exact OldPtr.
+change(Yn w(Yac hp(n2w 56)));unfold Yn;rewrite Names;exact Next.
+exact Al.
+exact Span.
+intros key Ne;change(FLOOKUP(globals w)key=FLOOKUP(globals before)key);rewrite Names,NamesCopy,FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|try reflexivity];destruct(decide(strlit "heap_ptr"=key));congruence.
+exact(eq_trans Dm Domain).
+exact(eq_trans By Byte).
+intros a _ Below;change(memory w a=memory before a);rewrite(Other a)by(left;exact Below);exact(Older a Below).
+exact High.
- constructor.
+exact OldPtr.
+change(Yn w(Yac hp(n2w 56)));unfold Yn;rewrite Names;exact Next.
+exact Al.
+exact Span.
+change(FLOOKUP(globals w)(strlit "bs")=FLOOKUP(globals before)(strlit "bs"));rewrite Names;exact Block.
+change(FLOOKUP(globals w)(strlit "ts")=FLOOKUP(globals before)(strlit "ts"));rewrite Names;exact Tx.
+exact(eq_trans Dm Domain).
+exact(eq_trans By Byte).
+intros a Below;change(memory w a=memory before a);rewrite(Other a)by(left;exact Below);exact(Older a Below).
Qed.
End Path.
  Definition other_commit p:=invokes(strlit "modify_state_commit")p&&negb(writer_point p).
Section Pinned.
Context(cacheTag:Ygv).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variables(T:prog 64)(reach:list funname)(unique:prog 64->bool).
Hypothesis tail:writer_tail T.
Local Abbreviation body:=(writer_body T).
Hypothesis through_table:forallb(YtM[strlit "modify_state_commit"]Yll(no_destroy reach))(functions guestAst)=true.
Hypothesis through_root:Qav.excludes_site Yll(no_destroy reach)body=true.
Hypothesis YjNo:forallb(Qav.YaG other_commit(in_list reach))(functions guestAst)=true.
Hypothesis site_root:Qav.excludes_site other_commit(in_list reach)body=true.
Theorem attempt_writer_destroys sel ws kb input ctxt initial k d(s:S)ca lower bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let builder:=BuilderKeyBuffer buf in let Tables:=fun u:S=>Ybw u bs pl rows n bo arr tx log builder msg fence first in let Key:=fun u:S=>Ycv bs tx msg fence first u ca in reached QG.entry_call boot YeB d ->reached YeB d body s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->mapped s ->amount_shaped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->late_run lower body s ->Ydh cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->cheap_destroys body s.
Proof.
intros D boot builder Tables Key Root Rd U P M Amount I Addr K J Floor Late Seed.
assert(Map:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(YJ _ _(proj1 Map)_ _ Root)as C.
assert(Origin:forall p u,reached YeB d p u ->FLOOKUP(globals u)YaF=FLOOKUP(globals(YcG boot))YaF).
{ intros p u Route.
assert(Stable:keeps_key YaF Ytk YeB=true)by(vm_compute;reflexivity).
rewrite(proj2(Yaj _ _(proj1 nibble_key_checked)_ _ _ _ C Stable Route)).
exact(Y5q input ctxt initial k d D Root). }
pose proof Seed as(_&i0&a0&l0& (_& (h0&_&_&_&_& (Ws&_)) &_) &_).
rewrite(proj2(Yaj _ _(proj1 ws_pointer_after_init)_ d _ s C(proj2 ws_pointer_after_init)Rd))in Ws.
destruct(Y7F input ctxt initial k d D Root)as(h_init&other&block&row&_&_&_&_&_&Work& (Other&_) &_).
rewrite Ws in Other;injection Other as<-.
destruct(YiQx input ctxt initial k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd(proj1 I)J)as(High&Order&_&Before&After&_).
pose proof(YiK5 s bs pl rows n bo arr tx log builder msg fence first I Order)as IxS.
pose proof(reached_trans _ _ _ _ _ _ Root Rd)as Site.
assert(Read:forall g z val,reached body s(Yh guestFn_get_account)g ->Yl g=Yl s ->Ya g(strlit "addr")ca ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->Tables z/\Key z/\Ydh cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel/\account_snapshot s z bs tx).
{ intros g z val At E Arg Get.
pose proof(Yeg s g bs pl rows n bo arr tx log builder msg fence first(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(late_reached _ _ _ _ _ Late At _ _ Get)as Tl.
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
assert(Kg:Key g).
{ destruct K as[Sep|Created];[now left|right].
exact(Ycf s g _ _ _ _ _ _(Ya3 s g _ _ _ _ _ E)Created). }
assert(Both:Tables z/\Ycc g z bs tx msg fence first/\ (forall a,YA msg 176 a ->memory z a=memory g a)).
{ destruct Kg as[Sep|Created].
- destruct(YXe input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val D Visit U P L Arg Sep Floor Get ltac:(lia))as(New&Keep&Words);auto.
- destruct(Y0W input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val D Visit U P L Arg Created Floor Get ltac:(lia))as(New&Keep&Words);auto. }
destruct Both as(New&Keep&Words).
split;[exact New|split].
- destruct Kg as[Sep|Created];[now left|right];exact(Ycf g z _ _ _ _ _ _ Keep Created).
- destruct(pinned_frame cacheTag s g bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After E Seed)as(RT&item&address&items&Place&Gap0&Loc&Above&Rows&Sep).
pose proof(YiK5 g bs pl rows n bo arr tx log builder msg fence first L Order)as Ig.
assert(Mode:account_key_phase true g tx ca/\ Yfm g bs ca \/Yfr g tx 8 20 ca/\Yfr g bs 72 20 ca).
{ destruct(Yw7 bs tx msg fence first g ca Kg(proj2(proj2 Ig)))as[SepKey|Res];[left|now right].
apply(Ygl g bs tx ca(proj2(proj2 Ig))).
destruct SepKey as[KeyLow|Upper];[exact(YpH g bs pl rows n bo arr tx log builder msg fence first ca Ig KeyLow)|now left]. }
destruct(YiQv input ctxt initial k lower YeB d g z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yrz tx cacheTag)items ca val ws item kb D Origin Map Root(reached_trans _ _ _ _ _ _ Rd At)U P(conj Place Rows)Before After Floor Work Mode Arg Get ltac:(lia))as(Post&Next).
split;[split;[exact(Keep sel RT)|]|].
2:{ exact(Ycg s g z bs tx(Yd3 s s g bs tx E(Yji s bs tx)) (Y3n input ctxt initial k g z val lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Get ltac:(lia)Floor(proj1 Ig)ca Mode Arg)). }
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))). }
refine(cheap_through[strlit "modify_state_commit"](no_destroy reach)body s through_table through_root(proj1 M)_).
intros f x0 x args b0 ls0 rt0 N0 Ac Here En.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
pose proof(Qch.entry_body _ _ _ _ _ _(YJ _ _(proj1 M)_ _ Ac)En)as Id;change(b0=commit)in Id;subst b0.
pose proof(YbI _ _ _ _ _ _ _ _ _ Ac Here En)as At.
assert(Point:x0=writer_commit).
{ pose proof(Qav.YaS _ _ YjNo body s x0 x(proj1 M)site_root Ac)as Not;unfold other_commit in Not.
assert(Inv:invokes(strlit "modify_state_commit")x0=true)by(destruct x0;try contradiction Here;destruct Here as(-> &_);reflexivity).
rewrite Inv in Not;cbn[andb]in Not;apply Bool.negb_false_iff in Not;exact(writer_point_shape _ Not). }
subst x0.
unshelve epose proof(writer_to_commit T tail s x ca M Addr Amount _ Ac)as Case.
2:destruct Case as(g&z&val&hp&top&Visit&E&Arg&Get&Ax&Ap&Fresh0&Frame0).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
set(u:=set_locals ls0(dec_clock x))in*.
assert(Fresh:fresh_output z u hp top)by(destruct Fresh0;constructor;assumption).
assert(Frame:table_heap_frame z u hp top)by(destruct Frame0;constructor;assumption).
assert(A:Ya u(strlit "addr")ca).
{ pose proof En as(vs' &Args' &Lookup' &_);destruct Here as(_& <-).
cbn[extra.OPT_MMAP eval]in Args';rewrite Ax,Ap in Args';injection Args' as<-.
unfold lookup_code in Lookup';rewrite(YJ _ _(proj1 M)_ _ Ac),(proj2 writer_callees)in Lookup'.
destruct(_&&_)%bool in Lookup';[|discriminate Lookup'];injection Lookup' as<- <-;reflexivity. }
destruct(Read g z val Visit E Arg Get)as((Live&Ix&Ord&Links) &Kz&Rz&Snap).
pose proof(Ysn z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Ku:Key u).
{ destruct Kz as[Sep|Created];[now left|right].
exact(Ycf z u _ _ _ _ _ _(fun X H=>proj1(Yxq z u _ _ _ _ _ hp top Frame X H))Created). }
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Path.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)).
{ destruct(proj1 journal_globals_fixed)as(StableJ&JK).
rewrite(proj2(Yaj _ _ JK _ _ _ _ C StableJ Path)), <-(proj2(Yaj _ _ JK _ _ _ _ C StableJ Rd));exact J. }
destruct(YiQx input ctxt initial k d _ u bs pl rows n bo arr tx log builder msg fence first D Root Path(proj1 New)Ju)as(_&_&Buf&_&_&Cap).
assert(Su:account_snapshot s u bs tx).
{ destruct Fresh as[Ptr Stop Al Span G Dom Byte Keep _].
refine(Ycg s z u bs tx Snap(YiQn cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel z u hp Rz Ptr Dom Byte _)).
intros cell Start UpperBound;apply Keep;[pose proof(proj1 Work);lia|exact UpperBound]. }
assert(Bu:Ydh cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ destruct Fresh as[Ptr Stop Al Span G Dom Byte Keep _].
refine(YJu cacheTag z u hp top bs pl rows n bo arr tx log buf msg fence first ws kb sel Ptr Stop Al Span Dom Byte _ Before After _ Rz).
- intros key Q;apply G;cbn in Q;repeat destruct Q as[<-|Q];try contradiction;discriminate.
- intros cell Start UpperBound;apply Keep;[pose proof(proj1 Work);lia|exact UpperBound]. }
destruct Bu as(RT&item&address&inner& (Placed&Cache) &Gap0&JGap&Above&Rows&Sep).
assert(ReadTx:YoB tx ca \/Yci u bs tx msg fence first ca).
{ destruct Ku as[[Older|Upper]|Owned];[left;left;lia|left;now right|now right]. }
pose proof New as(Rm&Idx&Floors&All).
assert(Gap:YsA log inner item).
{ intros b0 len c0 size[(-> & ->)|(q0&In0&Seg)]Cell.
- exact(JGap c0 size Cell).
- pose proof(proj1 Sep q0 In0 c0 size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YU in*;tauto. }
destruct(Ylq u ws bs item(proj1 Cache)Placed)as(Base&Span).
pose proof(commit_cheap_destroys boot u bs pl rows n bo arr tx log buf address msg fence first(Yrz tx cacheTag)inner ws item kb ca Map(reached_trans _ _ _ _ _ _ Root Path)Base Span Gap Order High After New Buf Rows Cache A(YHm _ _ _ _ _ _ _ Ku))as Cheap.
exact Cheap.
Qed.
Theorem indexed_writer_destroys sel ws kb input ctxt initial k d(s:S)ca lower bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let builder:=BuilderKeyBuffer buf in Ya5 boot ws ->w2n(YD bs)+64<=w2n log ->let Tables:=fun u:S=>Ybw u bs pl rows n bo arr tx log builder msg fence first in let Key:=fun u:S=>Ycv bs tx msg fence first u ca in reached QG.entry_call boot Yz d ->reached Yz d body s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->mapped s ->amount_shaped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->late_run lower body s ->Ydh cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->cheap_destroys body s.
Proof.
intros D boot builder Work High Tables Key Root Rd U P M Amount I Addr K J Floor Late Seed.
pose proof(evaluate_decls_functions _ guestAst initial D:code boot=Yi)as C.
destruct dispatch_after_init_checked as(Closed&Base&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Base Bad Root)as(q&st&Q&Init&From).
pose proof(Yc3 Yd7 _ _ _ _ C Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
exact(attempt_writer_destroys sel ws kb input ctxt initial k st s ca lower bs pl rows n bo arr tx log buf msg fence first D Init(reached_trans _ _ _ _ _ _ From Rd)U P M Amount I Addr K J Floor Late Seed).
Qed.
End Pinned.
End Qjl.
Module QFA.
Import QcVR Qtk.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qbl1 QdU Qat QT QbO QJ Qab QmM Qpv QN.
Open Scope N_scope.
Import QlU Qau QJ QIH QJd QcK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Import SiteTracker.
  Fixpoint plain_calls(p:prog 64):bool:=match p with|Seq a b|If _ a b=>plain_calls a&&plain_calls b|While _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>plain_calls b|Call(Some(_,Some _))_ _=>false|_=>true end.
  End QFA.
Module QdLF.
Import QcVR Qtk.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qbl1 QdU Qat QT QbO QJ Qab QmM Qpv QnN QN QG Qay.
Open Scope N_scope.
Import QlU Qau QJ QIH QJd QcK Qra.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qav Qra QCK QIx Qjl.
Import SiteTracker Qaq QN Qcw.
Open Scope N_scope.
Import lemmas.
Import Qab.
Open Scope N_scope.
  Lemma call_marked f c args:YN c f args ->invokes f c=true.
Proof. intro H;destruct c;cbn in H;try contradiction;destruct H as[->_];apply bool_decide_spec;reflexivity. Qed.
Lemma run_code {F}p(s t:state 64 F)r:evaluate(p,s)=(r,t) ->code s=Yi ->code t=Yi.
Proof. intros E C;rewrite<-C;exact(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ E)))))))). Qed.
Section Down.
Variables(mark:prog 64->bool)(allowed:funname->bool).
Hypothesis closed:forallb(YaG mark allowed)(functions guestAst)=true.
Context {F:Type}.
Lemma outside_run p(s:state 64 F)q u:code s=Yi ->excludes_site mark allowed p=true ->mark q=true ->reached p s q u ->False.
Proof. intros C X Q R;pose proof(YaS mark allowed closed p s q u C X R);congruence. Qed.
Lemma down_dec v sh e b(s:state 64 F)q u:mark(Dec v sh e b)=false ->mark q=true ->reached(Dec v sh e b)s q u ->exists val,eval s e=Some val/\reached b(set_var v val s)q u/\fst(evaluate(Dec v sh e b,s))=fst(evaluate(b,set_var v val s)) /\reached(Dec v sh e b)s b(set_var v val s).
Proof.
intros N Q R;destruct(reached_step _ _ _ _ R)as[[->_]|(p1&s1&E&Later)];[congruence|].
inversion E;subst.
match goal with H:eval s e=Some ?v0|-_=>rename v0 into val;rename H into Ev end;exists val;split;[exact Ev|split;[exact Later|split;[|exact(reached_child _ _ _ _ _ _(reached_root _ _)E)]]].
rewrite(evaluate_eqn _ _)at 1;cbn[evaluate_body];rewrite Ev;rewrite(proj2(bool_decide_spec _)eq_refl).
match goal with|-_=fst(evaluate(?p,_))=>destruct(evaluate(p,set_var v val s))as[r0 t0]eqn:Run;change(evaluate(p,set_locals(locals s|+(v,val))s)=(r0,t0))in Run end.
rewrite Run;reflexivity.
Qed.
Lemma down_seq a b(s:state 64 F)q u:reached(Seq a b)s q u ->code s=Yi ->mark(Seq a b)=false ->mark q=true ->excludes_site mark allowed a=true ->exists m,evaluate(a,s)=(None,m) /\reached b m q u/\fst(evaluate(Seq a b,s))=fst(evaluate(b,m)).
Proof.
intros R C N Q X;destruct(step_seq _ _ _ mark _ _ N Q R)as[In|(m&Run&In)];[destruct(outside_run _ _ _ _ C X Q In)|].
exists m;split;[exact Run|split;[exact In|]].
rewrite(evaluate_eqn _ _)at 1;cbn[evaluate_body];rewrite Run.
assert(Fix:fix_clock s(None,m)=(None,m))by(rewrite<-Run;apply fix_clock_evaluate);rewrite Fix;reflexivity.
Qed.
Lemma down_left a b(s:state 64 F)q u:reached(Seq a b)s q u ->code s=Yi ->mark(Seq a b)=false ->mark q=true ->excludes_site mark allowed b=true ->reached a s q u.
Proof.
intros R C N Q X;destruct(step_seq _ _ _ mark _ _ N Q R)as[In|(m&Run&In)];[exact In|].
destruct(outside_run b m _ _(run_code _ _ _ _ Run C)X Q In).
Qed.
Lemma down_call key sh f args b(s:state 64 F)q u:reached(DecCall key sh f args b)s q u ->code s=Yi ->mark(DecCall key sh f args b)=false ->mark q=true ->allowed f=true ->exists val m,reached b(set_var key val(set_locals(locals s)m))q u/\code m=Yi/\fst(evaluate(DecCall key sh f args b,s))=fst(evaluate(b,set_var key val(set_locals(locals s)m))).
Proof.
intros R C N Q A;destruct(step_call _ _ _ _ _ _ mark _ _ N Q R)as[(body&ls&rt&En&In)|(body&ls&rt&val&m&En&Run&S1&S2&In)].
- destruct(outside_run body(set_locals ls(dec_clock s))_ _ C(YeL mark allowed closed s f args body ls rt C En A)Q In).
- exists val,m;split;[exact In|split;[exact(run_code _ _ _ _ Run C)|]].
destruct En as(vs&Args&Lookup&Nonzero).
rewrite(evaluate_eqn _ _)at 1;cbn[evaluate_body];rewrite Args,Lookup,(proj2(N.eqb_neq _ _)Nonzero),fix_clock_evaluate,Run.
rewrite(proj2(bool_decide_spec _)S1),(proj2(bool_decide_spec _)S2).
match goal with|-_=fst ?e'=>destruct e' as[r0 t0]eqn:Last end.
reflexivity.
Qed.
Lemma down_if e a b(s:state 64 F)q u:mark(If e a b)=false ->mark q=true ->reached(If e a b)s q u ->exists w,eval s e=Some(ValWord w) /\reached(if negb(bool_decide(w=n2w 0))then a else b)s q u/\ fst(evaluate(If e a b,s))=fst(evaluate(if negb(bool_decide(w=n2w 0))then a else b,s)) /\reached(If e a b)s(if negb(bool_decide(w=n2w 0))then a else b)s.
Proof.
intros N Q R;destruct(reached_step _ _ _ _ R)as[[->_]|(p1&s1&E&Later)];[congruence|].
inversion E;subst;eexists;split;[eassumption|split;[exact Later|split;[|exact(reached_child _ _ _ _ _ _(reached_root _ _)E)]]].
rewrite(evaluate_eqn _ _)at 1;cbn[evaluate_body];match goal with H:eval _ e=_|-_=>rewrite H;cbn[ValWord];destruct(negb _);reflexivity end.
Qed.
Lemma down_handled dst tag key h f args(s:state 64 F)q u:reached(panLang.Call(Some(dst,Some(tag,(key,h))))f args)s q u ->code s=Yi ->mark(panLang.Call(Some(dst,Some(tag,(key,h))))f args)=false ->mark q=true ->excludes_site mark allowed h=true ->exists body ls rt,QJ.entry_call s f args body ls rt/\reached body(set_locals ls(dec_clock s))q u/\reached(panLang.Call(Some(dst,Some(tag,(key,h))))f args)s body(set_locals ls(dec_clock s)).
Proof.
intros R C N Q X;destruct(reached_step _ _ _ _ R)as[[->_]|(p1&s1&E&Later)];[congruence|].
inversion E;subst;[do 3 eexists;split;[eassumption|split;[exact Later|exact(reached_child _ _ _ _ _ _(reached_root _ _)E)]]|].
match goal with H:evaluate(_,_)=(Some(Exception _ _),_) |-_=>pose proof(run_code _ _ _ _ H C)as Cu end.
refine(match outside_run _ _ _ _ _ X Q Later with end);exact Cu.
Qed.
End Down.
  Local Abbreviation create_body:=(Yh guestFn_create_finish).
Local Abbreviation setter:=(Yh guestFn_set_code).
Local Abbreviation code_call:=(invokes(strlit "set_code")).
Definition create_family:=Eval vm_compute in Yob create_body.
Example create_family_checked:forallb(YaG code_call(in_list create_family))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example setter_allowed:in_list create_family(strlit "set_code")=true.
Proof. vm_compute;reflexivity. Qed.
End QdLF.
Module QdLG.
Import QcVR Qtk.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qbl1 QdU Qat QT QU QbO QJ Qab QmM Qpv QnN QN.
Open Scope N_scope.
Import QlU Qau QJ QIH QJd QcK Qra.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qav Qra QCK QIx Qjl.
Import SiteTracker QN Qcw.
Open Scope N_scope.
Import lemmas.
Import QZ QU Qab.
Open Scope N_scope.
Import QdLF.
Local Abbreviation create_body:=(Yh guestFn_create_finish).
Local Abbreviation code_call:=(invokes(strlit "set_code")).
Lemma slot_here {F}k w(s:state 64 F):Ya(set_var k(ValWord w)s)k w.
Proof. unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]. Qed.
Lemma slot_next {F}k x v w(s:state 64 F):k<>x ->Ya s x w ->Ya(set_var k v s)x w.
Proof. intros N H;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H]. Qed.
Ltac slot:=repeat first[eassumption|apply slot_here|apply slot_next;[discriminate|]].
  Local Abbreviation finish_code:=(Yh guestFn_finish_child).
Definition finish_family:=Eval vm_compute in Yob finish_code.
Definition no_create f:=in_list finish_family f&&negb(bool_decide(f=strlit "create_finish")).
Example no_create_checked:forallb(YaG code_call no_create)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma loaded_word {F}(s:state 64 F)x base off val:eval s(panLang.Load One(Op asm.Add[Var Local x;panLang.Const(n2w off)]))=Some val ->Ya s x base ->exists w,val=ValWord w/\Yj s base off=panSem.Word w.
Proof.
intros E H.
assert(A:eval s(Op asm.Add[Var Local x;panLang.Const(n2w off)])=Some(ValWord(base+n2w off)%w)).
{ exact(QU.Ybh s x base(n2w off)H). }
assert(W:exists w,val=ValWord w).
{ cbn[eval]in E;change(match eval s(Op asm.Add[Var Local x;panLang.Const(n2w off)])with Some(Val(Word w0))=>mem_load One w0(memaddrs s)(memory s)|_=>None end=Some val)in E||idtac.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c eqn:?;try discriminate E end.
cbn in E;repeat match type of E with context[match ?c with _=>_ end]=>destruct c eqn:?;try discriminate E end.
injection E as<-;match goal with|-exists w,Val ?m=_=>let q:=fresh in destruct m as[q];exists q;reflexivity end. }
destruct W as(w& ->);exists w;split;[reflexivity|exact(Ym0 s _ _ _ A E)].
Qed.
Lemma cmp_equal {F}(s:state 64 F)e k w:eval s(panLang.Cmp asm.Equal e(panLang.Const k))=Some(ValWord w) ->exists x,eval s e=Some(ValWord x) /\w=if bool_decide(x=k)then n2w 1 else n2w 0.
Proof.
intro E;cbn[eval]in E;destruct(eval s e)as[val|]eqn:V;[|discriminate E].
destruct val as[m| |];try discriminate E;destruct m as[x].
exists x;split;[reflexivity|];injection E as<-;try reflexivity;unfold asm.word_cmp;cbn;reflexivity.
Qed.
Local Ltac settle B H:=match type of H with context[if negb ?b then _ else _]=>let E:=fresh in assert(E:negb b=true)by exact B;rewrite E in H;clear E end.
Local Ltac settle_no B H:=match type of H with context[if negb ?b then _ else _]=>let E:=fresh in assert(E:b=true)by exact B;rewrite E in H;cbn[negb]in H;clear E end.
Definition first_part:prog 64:=match finish_code with Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq a _))))))))))) =>a|_=>panLang.Skip end.
End QdLG.
Module QdLH.
Import QcVR Qtk.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qbl1 QdU Qat QT QU QQ QbO Qac QJ Qab QmM Qpv QnN QY QN QG Qay.
Open Scope N_scope.
Import QlU Qau QJ QIH QJd QcK.
Open Scope N_scope.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q88 Qxk QZ QT QU Qao QaG QrP QQ Qac QQq QJ QN.
Import extra.
Import words.
Import QZ QT QqB QU Qao QQ QQq QJ Qab QN Qbs.
Import lemmas.
Import alignment.
Import asm.
Import alist.
Import Qxk Qbgj QT Qac QJ QY Qbs QbjC Qav QCK QIx Qjl.
Import SiteTracker Qaq QQ QN Qcw QZ QaG QU Qab.
Import QdLF QdLG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Definition scratchStart:N:=2952790016.
Local Abbreviation create_body:=(Yh guestFn_create_finish).
Local Abbreviation code_call:=(invokes(strlit "set_code")).
Local Abbreviation setter:=(Yh guestFn_set_code).
  Lemma guard_passed {F}e p(s m:state 64 F):(forall n,evaluate(p,s)=(None,n) ->n=s) ->evaluate(If e p panLang.Skip,s)=(None,m) ->m=s/\exists w,eval s e=Some(ValWord w) /\(w<>n2w 0 ->evaluate(p,s)=(None,s)).
Proof.
intros P E;rewrite(evaluate_eqn _ _)in E;cbn[evaluate_body]in E.
destruct(eval s e)as[val|]eqn:V;[|discriminate E].
destruct val as[a|a|a];try discriminate E;destruct a as[w].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
- rewrite(evaluate_eqn panLang.Skip _)in E;cbn[evaluate_body]in E;injection E as<-.
split;[reflexivity|exists w;split;[reflexivity|intro N;apply bool_decide_spec in Z;contradiction]].
- pose proof(P _ E)as ->;split;[reflexivity|exists w;split;[reflexivity|intros _;exact E]].
Qed.
Lemma raise_ends {F}t e(s m:state 64 F):evaluate(panLang.Raise t e,s)=(None,m) ->False.
Proof.
intro E;rewrite(evaluate_eqn _ _)in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c;try discriminate E end.
Qed.
Lemma down_bound {F} mark allowed(closed:forallb(YaG mark allowed)(functions guestAst)=true)key sh f args b(s:state 64 F)q u:reached(DecCall key sh f args b)s q u ->code s=Yi ->mark(DecCall key sh f args b)=false ->mark q=true ->allowed f=true ->exists body ls rt val m,QJ.entry_call s f args body ls rt/\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),m) /\ reached b(set_var key val(set_locals(locals s)m))q u/\reached(DecCall key sh f args b)s b(set_var key val(set_locals(locals s)m)).
Proof.
intros R C N Q A;destruct(step_call _ _ _ _ _ _ mark _ _ N Q R)as[(body&ls&rt&En&In)|(body&ls&rt&val&m&En&Run&S1&S2&In)].
- destruct(outside_run mark allowed closed body(set_locals ls(dec_clock s))_ _ C(YeL mark allowed closed s f args body ls rt C En A)Q In).
- exists body,ls,rt,val,m;split;[exact En|split;[exact Run|split;[exact In|]]].
exact(reached_child _ _ _ _ _ _(reached_root _ _)(continuation_run _ _ _ _ _ _ _ _ _ _ _ En Run S1 S2)).
Qed.
Lemma limit_checked {F}(x:state 64 F)n w:Ya x(strlit "n")n ->eval x(Cmp Lower(panLang.Const(n2w 65536))(Var Local(strlit "n")))=Some(ValWord w) -> (w<>n2w 0 ->False) ->w2n n<=65536.
Proof.
intros Nx W No;destruct(N.le_gt_cases(w2n n)65536)as[L|G];[exact L|exfalso;apply No;intros ->].
cbn[eval]in W;unfold Ya in Nx;rewrite Nx in W;cbn[ValWord word_cmp]in W.
assert(B:word_lo(n2w 65536)n=true).
{ rewrite word_lo_w2n;change(w2n(n2w 65536:word 64))with 65536;apply N.ltb_lt;exact G. }
change(Some(ValWord(if word_lo(n2w 65536)n then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in W.
rewrite B in W;injection W as E.
try(apply(f_equal w2n)in E;vm_compute in E);discriminate E.
Qed.
Lemma down_seq_at {F} mark allowed(closed:forallb(YaG mark allowed)(functions guestAst)=true)a b(s:state 64 F)q u:reached(Seq a b)s q u ->code s=Yi ->mark(Seq a b)=false ->mark q=true ->excludes_site mark allowed a=true ->exists m,evaluate(a,s)=(None,m) /\reached b m q u/\reached(Seq a b)s b m.
Proof.
intros R C N Q X;destruct(down_seq mark allowed closed _ _ _ _ _ R C N Q X)as(m&E&In&_).
exists m;split;[exact E|split;[exact In|exact(reached_child _ _ _ _ _ _(reached_root _ _)(seq_right_run a b s m E))]].
Qed.
Theorem create_tail_reached {F}(s u:state 64 F)c args child message:mapped s ->YE s child ->Ya s(strlit "child")child ->Ya s(strlit "msg")message ->reached create_body s c u ->YN c(strlit "set_code")args ->exists n cc,reached create_body s YEI cc/\reached YEI cc c u/\ Ya cc(strlit "n")n/\w2n n<=65536/\Yj s child 128=panSem.Word n/\ Ya cc(strlit "msg")message/\YE cc child/\YTE s cc child.
Proof.
intros M A Kid Msg R Here.
pose proof(call_marked _ _ _ Here)as Q.
pose proof create_family_checked as T.
pose proof(proj1 M)as C.
destruct(down_dec code_call _ _ _ _ s c u eq_refl Q R)as(v1&_&R1&_&P1).
destruct(down_dec code_call _ _ _ _ _ c u eq_refl Q R1)as(v2&V2&R2&_&P2).
destruct(loaded_word _ _ child _ _ V2 ltac:(apply slot_next;[discriminate|exact Kid]))as(n& -> &Length).
change(Yj s child 128=panSem.Word n)in Length.
destruct(down_seq_at code_call _ T _ _ _ c u R2 ltac:(exact C)eq_refl Q ltac:(vm_compute;reflexivity))as(m3&E3&R3&P3).
apply guard_passed in E3;[|intros m E;apply guard_passed in E;[exact(proj1 E)|intros;exfalso;eapply raise_ends;eassumption]].
destruct E3 as(-> &_).
match type of R3 with reached _ ?st _ _=>set(x:=st)in*end.
assert(Cx:code x=Yi)by exact C.
destruct(down_seq_at code_call _ T _ _ _ c u R3 Cx eq_refl Q ltac:(vm_compute;reflexivity))as(m4&E4&R4&P4).
assert(Nx:Ya x(strlit "n")n)by(unfold x;apply slot_here).
assert(Hx:Ya x(strlit "msg")message)by(unfold x;apply slot_next;[discriminate|apply slot_next;[discriminate|exact Msg]]).
apply guard_passed in E4;[|intros;exfalso;eapply raise_ends;eassumption].
destruct E4 as(-> &w&W&No).
pose proof(limit_checked x n w Nx W(fun N=>raise_ends _ _ _ _(No N)))as Size.
pose proof(reached_trans _ _ _ _ _ _ P1(reached_trans _ _ _ _ _ _ P2(reached_trans _ _ _ _ _ _ P3 P4)))as Site.
clear P1 P2 P3 P4 R1 R2 R3 V2 No W.
pose proof(path_mapped _ _ _ _ M Site)as Mx.
assert(Ps:YTE s s child)by(repeat split;intros;reflexivity).
pose proof(ProofBatch0100.Qxk.Move s child s x M eq_refl eq_refl eq_refl Ps)as Px.
destruct(down_bound code_call _ T _ _ _ _ _ _ c u R4 Cx eq_refl Q ltac:(vm_compute;reflexivity))as(p&ls&rt&val&z&En&Words&R5&P5).
destruct En as(vs&Args&Look&_).
rewrite Cx in Look.
pose proof(YbSs(strlit "words_of")eq_refl _ _ _ _ Look(set_locals ls(dec_clock x))z _ Cx Words)as Read.
match type of R5 with reached _ ?st _ _=>set(a:=st)in*end.
pose proof(path_mapped _ _ _ _ Mx P5)as Ma.
destruct(evaluate_invariants _ _ _ _ Words)as(D&_&B&_).
assert(Pa:YTE s a child)by(exact(ProofBatch0100.Qxk.Move s child x a Mx Read D B Px)).
assert(Aa:YE a child)by(unfold YE;change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord child));rewrite(f_equal snd Read:globals z=globals x);exact A).
assert(Na:Ya a(strlit "n")n)by(unfold a;apply slot_next;[discriminate|exact Nx]).
destruct(down_seq_at code_call _ T _ _ _ c u R5(proj1 Ma)eq_refl Q ltac:(vm_compute;reflexivity))as(b&Reg&R6&P56).
pose proof(reached_trans _ _ _ _ _ _ P5 P56)as P6.
pose proof(YI _ _ _ _ Reg Ma)as Mb.
destruct(down_seq_at code_call _ T _ _ _ c u R6(proj1 Mb)eq_refl Q ltac:(vm_compute;reflexivity))as(cc&Bank&R7&P67).
pose proof(reached_trans _ _ _ _ _ _ P6 P67)as P7.
lazymatch type of Reg with evaluate(?q,_)=_=>pose proof(ProofBatch0100.Qxk.fee_fields s child q eq_refl a None b Ma(conj Pa Aa)Reg Logic.I)as Pb end.
lazymatch type of Bank with evaluate(?q,_)=_=>pose proof(ProofBatch0100.Qxk.fee_fields s child q eq_refl b None cc Mb Pb Bank Logic.I)as Pc end.
exists n,cc;split;[exact(reached_trans _ _ _ _ _ _ Site P7)|split;[exact R7|]].
split;[|split;[exact Size|split;[exact Length|split;[|split;[exact(proj2 Pc)|exact(proj1 Pc)]]]]].
- unfold Ya;lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(Ymr(strlit "n")q eq_refl _ _ _ Bank Logic.I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(Ymr(strlit "n")q eq_refl _ _ _ Reg Logic.I)end;exact Na.
- unfold Ya;lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(Ymr(strlit "msg")q eq_refl _ _ _ Bank Logic.I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(Ymr(strlit "msg")q eq_refl _ _ _ Reg Logic.I)end.
change(Ya a(strlit "msg")message);unfold a;apply slot_next;[discriminate|exact Hx].
Qed.
End QdLH.
Module Qxc.
Import QcVR Qtk.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qbl1 QdU Qat QT QU QbO QJ Qab QmM Qpv QnN QN QG.
Open Scope N_scope.
Import QlU Qau QJ QIH QJd QcK.
Open Scope N_scope.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qxk QT QU Qao QJ QN.
Import extra.
Import words.
Import QT QqB QU Qao QJ Qab QN Qbs.
Import lemmas.
Import alignment.
Import asm.
Import alist.
Import Qxk Qbgj QT QJ Qbs Qav QCK QIx Qjl.
Import SiteTracker QN Qcw QU Qab.
Import QdLF QdLG.
Import FrameIterationWork QdLH.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Definition scratchStart:N:=2952790016.
    Fixpoint ends_here(p:prog 64):bool:=match p with panLang.Return _|panLang.Raise _ _=>true|Seq a b=>ends_here a||ends_here b|If _ a b=>ends_here a&&ends_here b|_=>false end.
Fixpoint idle(p:prog 64):bool:=ends_here p||match p with panLang.Skip=>true|Seq a b|If _ a b=>idle a&&idle b|_=>false end.
Definition aims(mark:prog 64->bool)(allowed:funname->bool)(p:prog 64):bool:=negb(mark p)&&match p with Seq(panLang.Call(Some(None,None))g args)r=>allowed g&&excludes_site mark allowed r|_=>false end.
Fixpoint gated(mark:prog 64->bool)(allowed:funname->bool)(k:N)(p:prog 64):bool:=negb(mark p)&&match p with|If(Cmp asm.Equal(Var Local v)(panLang.Const c))a b=>if bool_decide(v=strlit "op")&&bool_decide(c=n2w k)then aims mark allowed a&&excludes_site mark allowed b else excludes_site mark allowed p||(gated mark allowed k a&&gated mark allowed k b) |If _ a b=>gated mark allowed k a&&gated mark allowed k b|Seq a b=>excludes_site mark allowed p||(idle a&&gated mark allowed k a&&gated mark allowed k b) |_=>excludes_site mark allowed p end.
Lemma seq_run {F}a b(s u:state 64 F)r:evaluate(Seq a b,s)=(r,u) ->exists o m,evaluate(a,s)=(o,m) /\((o<>None/\r=o/\u=m) \/(o=None/\evaluate(b,m)=(r,u))).
Proof.
intro E;rewrite(evaluate_eqn _ _)in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(a,s))as[o m];exists o,m;split;[reflexivity|].
destruct o;[left;injection E as<- <-;repeat split;discriminate|right;split;[reflexivity|exact E]].
Qed.
Lemma if_run {F}e a b(s u:state 64 F)r:evaluate(If e a b,s)=(r,u) ->r=Some panSem.Error \/evaluate(a,s)=(r,u) \/evaluate(b,s)=(r,u).
Proof.
intro E;rewrite(evaluate_eqn _ _)in E;cbn[evaluate_body]in E;destruct(eval s e)as[[[w]|?|?]|];try(left;injection E as<- <-;reflexivity).
destruct(negb _)in E;[right;left;exact E|right;right;exact E].
Qed.
Lemma ends_here_sound {F}p:forall(st un:state 64 F),ends_here p=true ->evaluate(p,st)=(None,un) ->False.
Proof.
induction p;intros st un Ok Ev;try discriminate Ok;cbn[ends_here]in Ok.
- destruct(seq_run _ _ _ _ _ Ev)as(oo&mm&E1& [(N&R&_)|(-> &E2)]);[congruence|].
apply orb_true_iff in Ok as[Ok|Ok];eauto.
- apply andb_true_iff in Ok as[A B];destruct(if_run _ _ _ _ _ _ Ev)as[N|[N|N]];[discriminate N|eauto|eauto].
- exact(raise_ends _ _ _ _ Ev).
- rewrite(evaluate_eqn _ _)in Ev;cbn[evaluate_body]in Ev;repeat match type of Ev with context[match ?c with _=>_ end]=>destruct c;try discriminate Ev end.
Qed.
Lemma idle_sound {F}p:forall(st un:state 64 F),idle p=true ->evaluate(p,st)=(None,un) ->un=st.
Proof.
induction p;intros st un Ok Ev;cbn[idle ends_here orb]in Ok;try discriminate Ok;try(exfalso;refine(ends_here_sound _ st un _ Ev);reflexivity).
- rewrite(evaluate_eqn _ _)in Ev;cbn[evaluate_body]in Ev;injection Ev as<-;reflexivity.
- apply orb_true_iff in Ok as[Ok|Ok];[exfalso;refine(ends_here_sound _ st un _ Ev);exact Ok|].
apply andb_true_iff in Ok as[A B];destruct(seq_run _ _ _ _ _ Ev)as(oo&mm&E1& [(N&R&_)|(-> &E2)]);[congruence|].
rewrite(IHp1 _ _ A E1)in E2;exact(IHp2 _ _ B E2).
- apply orb_true_iff in Ok as[Ok|Ok];[exfalso;refine(ends_here_sound _ st un _ Ev);exact Ok|].
apply andb_true_iff in Ok as[A B];destruct(if_run _ _ _ _ _ _ Ev)as[N|[N|N]];[discriminate N|eauto|eauto].
Qed.
Section Gate.
Variables(mark:prog 64->bool)(allowed:funname->bool).
Hypothesis closed:forallb(YaG mark allowed)(functions guestAst)=true.
Context {F:Type}.
Lemma aims_sound a(s:state 64 F)c x:aims mark allowed a=true ->code s=Yi ->mark c=true ->reached a s c x ->x=s.
Proof.
intros Ok C Q R;unfold aims in Ok;apply andb_true_iff in Ok as[N Ok];apply negb_true_iff in N;destruct a;try discriminate Ok.
destruct a1;try discriminate Ok;destruct o as[[[?|] [?|]]|];try discriminate Ok;apply andb_true_iff in Ok as[G Rest].
pose proof(down_left mark allowed closed _ _ s c x R C N Q Rest)as L.
destruct(reached_step _ _ _ _ L)as[[_ E]|(p1&s1&E&Later)];[exact E|exfalso].
inversion E;subst.
match goal with H:QJ.entry_call s _ _ _ _ _|-_=>pose proof(YeL mark allowed closed s _ _ _ _ _ C H G)as X end.
refine(outside_run mark allowed closed _ _ _ _ _ X Q Later);exact C.
Qed.
Lemma gated_sound k p:forall(st:state 64 F)cc xx ww,gated mark allowed k p=true ->code st=Yi ->Ya st(strlit "op")ww ->mark cc=true ->reached p st cc xx ->ww=n2w k/\xx=st.
Proof.
induction p;intros st cc xx ww Ok C W Q R.
all:try(exfalso;match type of R with reached ?q _ _ _=>refine(outside_run mark allowed closed q st cc xx C _ Q R)end;cbn[gated]in Ok;apply andb_true_iff in Ok;exact(proj2 Ok)).
- cbn[gated]in Ok;apply andb_true_iff in Ok as[N Ok];apply negb_true_iff in N;apply orb_true_iff in Ok as[Ok|Ok];[exfalso;exact(outside_run mark allowed closed(Seq p1 p2)st cc xx C Ok Q R)|];apply andb_true_iff in Ok as[Ok B];apply andb_true_iff in Ok as[I A].
destruct(step_seq _ _ _ mark _ _ N Q R)as[In|(mm&Run&In)];[exact(IHp1 _ _ _ _ A C W Q In)|].
rewrite(idle_sound _ _ _ I Run)in In;exact(IHp2 _ _ _ _ B C W Q In).
- assert(N:mark(If e p1 p2)=false)by(cbn[gated]in Ok;apply andb_true_iff in Ok as[N _];apply negb_true_iff in N;exact N).
destruct(down_if mark _ _ _ _ _ _ N Q R)as(vv&Ev&In&_).
assert(Both:gated mark allowed k p1&&gated mark allowed k p2=true ->ww=n2w k/\xx=st).
{ intro G;apply andb_true_iff in G as[A B];destruct(negb _)in In;[exact(IHp1 _ _ _ _ A C W Q In)|exact(IHp2 _ _ _ _ B C W Q In)]. }
assert(Cases:gated mark allowed k p1&&gated mark allowed k p2=true \/excludes_site mark allowed(If e p1 p2)=true \/ (e=Cmp asm.Equal(Var Local(strlit "op"))(panLang.Const(n2w k)) /\aims mark allowed p1=true/\excludes_site mark allowed p2=true)).
{ cbn[gated]in Ok;apply andb_true_iff in Ok as[_ Ok].
repeat match type of Ok with context[match ?t with _=>_ end]=>is_var t;destruct t;try(left;exact Ok)end.
match type of Ok with context[if ?t then _ else _]=>destruct t eqn:Z end.
- right;right;apply andb_true_iff in Z as[Z1 Z2];apply bool_decide_spec in Z1,Z2;subst;apply andb_true_iff in Ok as[A B];auto.
- apply orb_true_iff in Ok as[Ok|Ok];[right;left;exact Ok|left;exact Ok]. }
destruct Cases as[G|[G|(-> &A&B)]];[exact(Both G)|exfalso;exact(outside_run mark allowed closed _ st cc xx C G Q R)|].
destruct(cmp_equal _ _ _ _ Ev)as(oo&O&V).
change(FLOOKUP(locals st)(strlit "op")=Some(ValWord oo))in O;unfold Ya in W;rewrite W in O;injection O as<-.
destruct(bool_decide(ww=n2w k))eqn:Z.
+apply bool_decide_spec in Z;split;[exact Z|].
destruct(negb(bool_decide(vv=n2w 0)))eqn:Y;[|exfalso;exact(outside_run mark allowed closed _ st cc xx C B Q In)].
exact(aims_sound _ st cc xx A C Q In).
+exfalso;subst vv;rewrite(proj2(bool_decide_spec _)eq_refl)in In;exact(outside_run mark allowed closed _ st cc xx C B Q In).
Qed.
End Gate.
End Qxc.
Module QwF.
Import QcVR Qtk.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qbl1 QdU Qat QT QU QaF QbO QJ Qab QmM Qpv QnN QY QN QG Qxc.
Open Scope N_scope.
Import QlU Qau QJ QIH QJd QcK Qra.
Open Scope N_scope.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qxk QT QU Qao QJ QN.
Import extra.
Import words.
Import QT QqB QU Qao QJ Qab QN Qbs.
Import lemmas.
Import alignment.
Import asm.
Import alist.
Import Qxk Qbgj QT QJ QY Qbs Qav Qra QCK QIx Qjl.
Import SiteTracker Qaq QN Qcw QU Qab.
Import QdLF QdLG.
Import QaF QcX FrameIterationWork QbU QdLH.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Definition scratchStart:N:=2952790016.
Lemma byte_word {F}e(s:state 64 F)v:eval s(LoadByte e)=Some v ->exists w,v=ValWord w.
Proof.
intro E;cbn[eval]in E;repeat match type of E with context[match ?c with _=>_ end]=>destruct c;try discriminate E end;injection E as<-;eexists;reflexivity.
Qed.
  Local Abbreviation dispatcher:=(Yh guestFn_op_dispatch).
  Definition dispatching:list funname:=[strlit "attempt_l1";strlit "attempt_l2";strlit "attempt_l3";strlit "attempt_l4";strlit "attempt_l5";strlit "attempt_l6";strlit "attempt_l7";strlit "execute_block";strlit "main";strlit "op_dispatch";strlit "process_checked_system_transaction";strlit "process_create_message";strlit "process_general_purpose_requests";strlit "process_message";strlit "process_message_call";strlit "process_transaction";strlit "process_unchecked_system_transaction";strlit "run_attempt";strlit "run_frames";strlit "verify_stateless_new_payload"].
Definition no_dispatch f:=negb(in_list dispatching f).
Definition stop_test:exp 64:=match Ye2 with If e _ _=>e|_=>panLang.Const(n2w 0)end.
Definition round_check(f:funname)k:bool:=forallb(YaG(invokes f)no_dispatch)(functions guestAst)&&gated(invokes f)no_dispatch k dispatcher&&excludes_site(invokes f)no_dispatch Ybq&&excludes_site(invokes f)no_dispatch YwF&&negb(bool_decide(f=strlit "op_dispatch")).
Theorem opcode_from_round {F} f k(h x:state 64 F)c args b ls rt:round_check f k=true ->code h=Yi ->reached YR h c x ->YN c f args ->QJ.entry_call x f args b ls rt ->exists pc,let s:=Ybg(YaX h)pc in reached YR h Yz s/\eval h stop_test=Some(ValWord(n2w 0)) /\ eval s Yar=Some(ValWord(n2w k)) /\reached Yz s b(set_locals ls(dec_clock x)) /\ Yl(set_locals ls(dec_clock x))=Yl s.
Proof.
intros Check C R Here En;unfold round_check in Check;apply andb_true_iff in Check as[Check Nd];apply andb_true_iff in Check as[Check Han];apply andb_true_iff in Check as[Check Fin];apply andb_true_iff in Check as[T Gate].
pose proof(call_marked _ _ _ Here)as Q.
assert(Dead:forall p,(match p with panLang.Assign _ _ _=>true|_=>false end)=true ->excludes_site(invokes f)no_dispatch p=true)by(intros[];try discriminate;reflexivity).
destruct(down_dec(invokes f)_ _ _ _ h c x eq_refl Q R)as(v0&V0&R0&_&P0).
injection V0 as<-.
pose proof(down_left(invokes f)_ T _ _ _ c x R0 C eq_refl Q Fin)as R1.
pose proof(reached_child _ _ _ _ _ _ P0(seq_left_run _ _ _))as P1.
destruct(down_if(invokes f)_ _ _ _ c x eq_refl Q R1)as(w1&G1&I1&_&P2).
destruct(bool_decide(w1=n2w 0))eqn:Z1;cbn[negb]in I1,P2;[|exfalso;refine(outside_run(invokes f)_ T _ _ c x _ _ Q I1);[exact C|reflexivity]].
apply bool_decide_spec in Z1;subst w1.
destruct(down_if(invokes f)_ _ _ _ c x eq_refl Q I1)as(w2&_&I2&_&P3).
destruct(bool_decide(w2=n2w 0))eqn:Z2;cbn[negb]in I2,P3;[|exfalso;refine(outside_run(invokes f)_ T _ _ c x _ _ Q I2);[exact C|reflexivity]].
destruct(down_dec(invokes f)_ _ _ _ _ c x eq_refl Q I2)as(pc&Pc&I3&_&P4).
destruct(down_if(invokes f)_ _ _ _ c x eq_refl Q I3)as(w3&_&I4&_&P5).
destruct(bool_decide(w3=n2w 0))eqn:Z3;cbn[negb]in I4,P5;[|exfalso;refine(outside_run(invokes f)_ T _ _ c x _ _ Q I4);[exact C|reflexivity]].
destruct(down_dec(invokes f)_ _ _ _ _ c x eq_refl Q I4)as(er&Er&I5&_&P6).
injection Er as<-.
exists pc;cbv zeta.
change(reached Yz(Ybg(YaX h)pc)c x)in I5.
set(s:=Ybg(YaX h)pc)in*.
assert(Cs:code s=Yi)by exact C.
pose proof(reached_trans _ _ _ _ _ _ P1(reached_trans _ _ _ _ _ _ P2(reached_trans _ _ _ _ _ _ P3(reached_trans _ _ _ _ _ _ P4(reached_trans _ _ _ _ _ _ P5 P6)))))as Site.
split;[exact Site|split;[exact G1|]].
assert(Nm:invokes f Yz=false).
{ change(bool_decide(strlit "op_dispatch"=f)=false);destruct(bool_decide(strlit "op_dispatch"=f))eqn:Z;[|reflexivity].
apply bool_decide_spec in Z;subst f;rewrite(proj2(bool_decide_spec _)eq_refl)in Nd;discriminate Nd. }
destruct(down_handled(invokes f)_ T _ _ _ _ _ _ s c x I5 Cs Nm Q Han)as(b0&l0&r0&E0&Hit&P7).
pose proof(Qch.entry_body _ _ _ _ _ _ Cs E0)as Bd.
assert(b0=dispatcher)as ->by(first[exact Bd|exact(eq_sym Bd)]).
destruct E0 as(vs&Args&Look&_).
cbn[extra.OPT_MMAP]in Args;destruct(eval s Yar)as[val|]eqn:Fetch;[|discriminate Args];injection Args as<-.
destruct(byte_word _ _ _ Fetch)as(w& ->).
assert(Op:Ya(set_locals l0(dec_clock s))(strlit "op")w).
{ assert(Fn:FLOOKUP Yi(strlit "op_dispatch")=Some([(strlit "op",One)],(dispatcher,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cs,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look];reflexivity. }
pose proof(gated_sound(invokes f)_ T k dispatcher(set_locals l0(dec_clock s))c x w Gate Cs)as G9;destruct(G9 Op Q Hit)as(Wk&Xk);clear G9;subst w x.
split;[reflexivity|split;[exact(reached_trans _ _ _ _ _ _ P7(YbI _ _ _ _ _ _ _ _ _ Hit Here En))|reflexivity]].
Qed.
End QwF.
Module QGn.
Import QcVR Qtk.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qbl1 QdU Qat QT QbO QJ Qab QmM Qpv QN QG.
Open Scope N_scope.
Import QlU Qau QJ QIH QJd QcK Qra QhM.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Import Qaq QhM QIx.
  Local Abbreviation destruct_body:=(Yh guestFn_op_selfdestruct).
Local Abbreviation finish_body:=(Yh guestFn_finish_child).
Definition destruct_reach:=Eval vm_compute in Yob destruct_body.
Definition finish_reach:=Eval vm_compute in Yob finish_body.
  Definition cut_before l f:=no_destroy l f&&negb(bool_decide(f=strlit "modify_state_commit")).
Lemma destruct_through {F}(s:state 64 F):code s=Yi -> (forall x args b ls rt c,reached destruct_body s c x ->YN c(strlit "move_ether")args ->QJ.entry_call x(strlit "move_ether")args b ls rt ->cheap_destroys b(set_locals ls(dec_clock x))) ->cheap_destroys destruct_body s.
Proof.
intros C All;refine(cheap_through[strlit "move_ether"](cut_before destruct_reach)destruct_body s ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)C _).
intros f c x args b ls rt N Ac Here En;unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
exact(All x args b ls rt c Ac Here En).
Qed.
Lemma finish_through {F}(s:state 64 F):code s=Yi -> (forall x args b ls rt c,reached finish_body s c x ->YN c(strlit "set_code")args ->QJ.entry_call x(strlit "set_code")args b ls rt ->cheap_destroys b(set_locals ls(dec_clock x))) ->cheap_destroys finish_body s.
Proof.
intros C All;refine(cheap_through[strlit "set_code"](cut_before finish_reach)finish_body s ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)C _).
intros f c x args b ls rt N Ac Here En;unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
exact(All x args b ls rt c Ac Here En).
Qed.
End QGn.
Module QdLI.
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
Import QA3 QIh QdU Qat QT QJ QmG QFC QHx QN SiteTracker.
Import QEF Qab QBG QrB Qsx QpX Qdu QbO QCK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
End QdLI.
Module QdLJ.
Import QrB.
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
Import QdU Qat Qqe QJ QcVK QcVM QmG QcVT QFC QN Qau QG.
Import Qab QrB QpX Qdu Qav Qaq QbO SiteTracker Qaf QT.
Import QBG Qao QbF QcK Qsx Qra QCK QGn QdLI.
Open Scope N_scope.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
  Definition move_mark(p:prog 64):bool:=match p with DecCall _ _ f _ _|panLang.Call _ f _=>bool_decide(f=strlit "move_ether")|_=>false end.
Example move_calls_table:forallb(YaG move_mark(in_list destruct_reach))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example destruct_calls_known:forallb(YaG(fun _=>false)(in_list destruct_reach))(functions guestAst)=true/\excludes_site(fun _=>false)(in_list destruct_reach)opcode=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma move_marked c args:YN c(strlit "move_ether")args ->move_mark c=true.
Proof. destruct c;cbn[YN move_mark];try contradiction;intros[E _];try subst;try(apply bool_decide_spec;congruence). Qed.
Lemma excluded_inside {F} mark allow root(h:state 64 F)c x:forallb(YaG mark allow)(functions guestAst)=true ->code h=Yi ->excludes_site mark allow root=true ->reached root h c x ->excludes_site mark allow c=true.
Proof.
intros Table C Ok At;induction At as[|p s q u At IH Edge];[exact Ok|exact(YBS mark allow Table p s q u(YJ _ _ C _ _ At)Edge IH)].
Qed.
Lemma call_allowed mark allow c f args:excludes_site mark allow c=true ->YN c f args ->allow f=true.
Proof.
destruct c;cbn[YN excludes_site];try contradiction;intros Ok[<- _];apply andb_true_iff in Ok as[_ Ok].
- destruct o as[[? [[? [? ?]]|]]|];try exact Ok;apply andb_true_iff in Ok;exact(proj1 Ok).
- apply andb_true_iff in Ok;exact(proj1 Ok).
Qed.
Lemma no_move_inside {F}(h:state 64 F)a v f xs b ls rt c x args:code h=Yi ->reached opcode h a v ->YN a f xs ->QJ.entry_call v f xs b ls rt ->reached b(set_locals ls(dec_clock v))c x ->YN c(strlit "move_ether")args ->False.
Proof.
intros C At Here En In Call.
pose proof(call_allowed _ _ _ _ _(excluded_inside _ _ _ _ _ _(proj1 destruct_calls_known)C(proj2 destruct_calls_known)At)Here)as A.
pose proof(YJ _ _ C _ _ At)as Cv.
pose proof(YeL move_mark(in_list destruct_reach)move_calls_table v f xs b ls rt Cv En A)as Body.
pose proof(YaS move_mark(in_list destruct_reach)move_calls_table b(set_locals ls(dec_clock v))c x Cv Body In)as No.
rewrite(move_marked c args Call)in No;discriminate No.
Qed.
Lemma leaf_alone {F} a(v:state 64 F)c x:YN6 a=true ->reached a v c x ->c=a.
Proof.
intros Leaf At;induction At as[|p s q u At IH Edge];[reflexivity|subst p].
destruct a;try discriminate Leaf;inversion Edge.
Qed.
Lemma leaf_no_call a f args:YN6 a=true ->YN a f args ->False.
Proof. destruct a;cbn[YN];try contradiction;intros Leaf _;discriminate Leaf. Qed.
  End QdLJ.
Module QdLK.
Import QrB.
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
Import Qjr QcC QBK QdU QJN Qat Qb1 Qd5 Qnn QaF QbR QbI Qah QaE Qhy Qqe QQ QbF Qac Qai QJ Qb0 QcVK QcVM QmG QcVT QFC QeK QN Qar Qdm Qau QG Qae.
Open Scope N_scope.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Ykj6 input ctxt s0 k(s:S)ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner lo:let builder:=BuilderKeyBuffer buf in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->lower<=clock(snd(evaluate(Yz,s))) ->YfS s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YcD bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yva s ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yn s hp ->Yad s ev ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Ykp s bs tx msg fence first ev ->Ya5 start ws -> (forall c k,YV item c k ->YU log YP c k) -> (forall q,List.In q inner ->Yau(fun b len=>YcK s ev b len \/Yop ws item b len)q) -> (forall b len,YcK s ev b len ->forall c k,YV item c k ->YU b len c k) ->YiTs s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner Yz s lower.
Proof.
intros builder D start U P Site Fetch Cut(Floor&Order&Handles)Links Target Journal(rt&sk&rest&ll&bs0&pl0&rows0&n0&bo0&arr0&tx0&lg&tag&old&f&low&a&b& (_&_& (Startup&_&Access&_) &_) &_& (R0&Reads&Fields&Linked) &_)Before After Chain Nest X Hp Buf C Log Work JGap Sep SepCache.
pose proof(proj1(proj1 Handles))as Tables.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct R0 as(_&_&_&_&_&_&_&_&_&_&_&_&Bs0&Ts0&_).
rewrite Bs in Bs0;injection Bs0 as<-.
rewrite Ts in Ts0;injection Ts0 as<-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(B:Ycj s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s).
{ exact(conj Nest(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj Startup(conj Tables(conj Access Links)))Handles))). }
assert(Init:Ybw s bs pl rows n bo arr tx log builder msg fence first)by exact(conj Tables(conj Reads(conj Fields Linked))).
assert(Gap:YsA log inner item).
{ intros b0 len c size[(-> & ->)|(q&I&Seg)]Cell.
- exact(JGap c size Cell).
- pose proof(Sep q I c size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YU in*;tauto. }
assert(SepRows:forall q,List.In q inner ->Yau(YcK s ev)q).
{ intros q I d sz c size A;exact(Sep q I d sz c size(or_introl A)). }
refine(YiU2 s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner input ctxt s0 k root stack ev rec tail l a b lower D Site U P Floor Before After Work Ms B Target Order _ _ _).
- exact(YiUG input ctxt s0 k address lo kb ws item inner s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Work Gap Site U P Before After Ms Fetch B Target Order Floor Cut Init Journal).
- exact(YiU5 input ctxt s0 k address lo kb ws item inner s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Log SepRows SepCache Site U P Before After Ms Fetch B Target Order Floor Cut Init Journal).
- exact(YiU3 input ctxt s0 k address lo kb ws item inner s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Log SepRows SepCache Site U P Before After Ms Fetch B Target Order Floor Cut Init Journal).
Qed.
End QdLK.
Module QIX.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QajD QfW QT QU Qvg QQ Qac Qab Qaj Qaf QJ Qbl QN Qdm Qa2b Qae Qbs Qak QajE Qad.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qagf QT QD4 QU QbMZ Q62 QaE QaN QQ Qa9 Qac QdH Qaj Q4M Qaf Qaq QJ QbD QY QN Qdm Qay Qbx Qak.
Import Qbl3 QbMX QajG Qbs Qae Qad QcK QfH.
Import alignment.
Import Qab QS4 QcVR QY9 QOR Qda.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.
Import QjC Qbl1 Qbl2 QBK Qbfi QTd Qyx QbZK QE2 Qb3 Q1d Q0u Qbl4 QFw QFh Qat QT QD4 QU Qan Qah Qvg Qni QaE Qgy QQ QbO Qa9 QfH Qt5 Qod Qac Qai Qaf QJ Qb0 QmG QTr QcVS QnN QY QN Qdm QG Ql9 QcIh Qay Qbx Qae Qak QEJ QbMY Q2A QIH QJd QdH QcK Qra QHl QhM QIx.
Open Scope N_scope.
Import QCK Q1d QHx Qjl.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Section Any.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation fields:=(Comb[One;One;One;One]).
Local Abbreviation end_return:=(panLang.Return(Const(n2w 0))).
Local Definition receiver_add:prog 64:=panLang.Call(Some(Some(Local,strlit "nb"),None))(strlit "u256_add") [panLang.Load fields(Op asm.Add[Var Local(strlit "r");Const(n2w 8)]);Var Local(strlit "amount")].
Local Definition commit_receiver:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit") [Var Local(strlit "recipient");Var Local(strlit "r")].
Local Definition receiver_balance_suffix:prog 64:=DecCall(strlit "r")One(strlit "get_account")[Var Local(strlit "recipient")] (Seq(Ydal(strlit "r")) (Seq receiver_add(Seq(Ydaj(strlit "r"))(Seq commit_receiver end_return)))).
Local Example receiver_callees:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\ FLOOKUP Yi(strlit "u256_add")=Some([(strlit "a",fields);(strlit "b",fields)], (Yh guestFn_u256_add,fields)) /\ FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma callee_no_point {F}(s:state 64 F)f args b ls rt u:code s=Yi ->in_list move_reach f=true ->QJ.entry_call s f args b ls rt ->reached b(set_locals ls(dec_clock s))commit_receiver u ->False.
Proof.
intros C A En R;pose proof(Qav.YeL _ _ receiver_point_table s f args b ls rt C En A)as X.
pose proof(Qav.YaS _ _ receiver_point_table b(set_locals ls(dec_clock s))commit_receiver u C X R)as Y;vm_compute in Y;discriminate Y.
Qed.
Lemma part_no_point {F}p(s:state 64 F)u:code s=Yi ->Qav.excludes_site receiver_point(in_list move_reach)p=true ->reached p s commit_receiver u ->False.
Proof. intros C X R;pose proof(Qav.YaS _ _ receiver_point_table p s commit_receiver u C X R)as Y;vm_compute in Y;discriminate Y. Qed.
Theorem receiver_ready_any {F}(s w:state 64 F)(R:state 64 F->Prop): (forall u v,Yl v=Yl u ->R u ->R v) -> (forall u,R u ->exists hp,Yn u hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yy) -> (forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,2952790016<=w2n a ->memory v a=memory u a) -> (forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals v)key=FLOOKUP(globals u)key) ->R v) ->mapped s ->R s -> (forall ls rt last v,QJ.entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls rt ->evaluate(getter,set_locals ls(dec_clock s))=(Some(panSem.Return v),last) ->R last) ->reached receiver_balance_suffix s commit_receiver w ->R w.
Proof.
intros Same GetHeap Carry Map Ready Read Way.
unfold receiver_balance_suffix at 1 in Way.
destruct(step_call _ _ _ _ _ _ receiver_point commit_receiver w eq_refl eq_refl Way)as[(b&ls&rt&En&In)|(b&ls&shape&value&loaded&En&ReadRun&Shape&Ret&AtTail)].
{ exfalso;refine(callee_no_point _ _ _ _ _ _ _ _ _ En In);[exact(proj1 Map)|vm_compute;reflexivity]. }
pose proof(Qch.entry_body _ _ _ _ _ _(proj1 Map)En)as Id;change(b=getter)in Id;subst b.
assert(ToCopy:reached receiver_balance_suffix s _ _)by(eapply reached_child;[constructor|exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ En ReadRun Shape Ret)]).
lazymatch type of ToCopy with reached _ _ _ ?pre=>set(before:=pre)in*end.
assert(Live:R before)by exact(Same loaded before eq_refl(Read _ _ _ _ En ReadRun)).
pose proof(path_mapped _ _ _ _ Map ToCopy)as Mb.
destruct(GetHeap _ Live)as(hp&Ptr&Align&Hi).
destruct(step_seq _ _ _ receiver_point commit_receiver w eq_refl eq_refl AtTail)as[In|(copied&Copy&Later)].
{ exfalso;refine(part_no_point _ _ _ _ _ In);[exact(proj1 Mb)|vm_compute;reflexivity]. }
destruct(Ydan before copied(strlit "r")hp Mb Ptr Align Hi Copy)as(Address&Fit&GlCopy&Heap&CopyHigh).
pose proof(reached_child _ _ _ _ _ _ ToCopy(seq_right_run _ _ _ _ Copy))as AtAdd.
destruct(step_seq _ _ _ receiver_point commit_receiver w eq_refl eq_refl Later)as[In|(sum&Add&Rest)].
{ exfalso;refine(part_no_point _ _ _ _ _ In);[exact(YJ _ _(proj1 Map)_ _ AtAdd)|vm_compute;reflexivity]. }
destruct(Ydi copied sum(Some(strlit "nb"))(strlit "u256_add")_ Add)as(fn&ls' &sh&v&out& (vals&Operands&L&Tick) &Calc&Data&Bind).
pose proof(YJ _ _(proj1 Map)_ _ AtAdd)as C.
rewrite C in L.
pose proof(@YtP F 8(strlit "u256_add")eq_refl vals fn ls' sh L(set_locals ls'(dec_clock copied))out _ C Calc)as Pure.
assert(Arithmetic:Yx sum=Yx copied).
{ change(Yx(Yl sum)=Yx copied);rewrite Data;exact Pure. }
assert(SumPtr:Ya sum(strlit "r")hp).
{ unfold Ya in*;rewrite Bind;cbn[YEY];rewrite FLOOKUP_UPDATE;exact Address. }
destruct(YaUL copied sum(strlit "nb")(strlit "u256_add")_ _ _ _ ltac:(rewrite C;exact(proj1(proj2 receiver_callees)))Add)as(word&Bound&Width).
destruct(step_seq _ _ _ receiver_point commit_receiver w eq_refl eq_refl Rest)as[In|(updated&Write&CommitTail)].
{ exfalso;refine(part_no_point _ _ _ _ _ In);[exact(YJ _ _(proj1 Map)_ _(reached_child _ _ _ _ _ _ AtAdd(seq_right_run _ _ _ _ Add)))|vm_compute;reflexivity]. }
assert(Room:w2n hp+56<dimword 64).
{ pose proof(proj2(table_heap_span _ _ _ _ Heap))as Limit.
change(w2n Yy)with 2952790016 in Limit.
change(dimword 64)with 18446744073709551616;lia. }
destruct(Ydap sum updated(strlit "r")hp word SumPtr Bound Width Room Write)as(Globals&Older).
destruct(evaluate_invariants _ _ _ _ Add)as(D1&_&E1&_).
destruct(evaluate_invariants _ _ _ _ Write)as(D2&_&E2&_).
destruct Heap as[Old Next Al Span Block Tx Dom Byte CopyKeep].
assert(Frame:table_heap_frame before updated hp(Yac hp(n2w 56))).
{ constructor.
- exact Old.
- unfold Yn;rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Next.
- exact Al.
- exact Span.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Block.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Tx.
- rewrite D2,D1;exact Dom.
- rewrite E2,E1;exact Byte.
- intros a Low;rewrite(Older a Low),(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyKeep a Low). }
assert(Names:globals updated=globals before|+(strlit "heap_ptr",ValWord(Yac hp(n2w 56)))).
{ rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact GlCopy. }
assert(HighFrame:forall a,2952790016<=w2n a ->memory updated a=memory before a).
{ intros a High;rewrite(Ydak sum updated(strlit "r")hp word a SumPtr Bound Width ltac:(change(w2n hp+56<=w2n Yy);lia)High Write).
rewrite(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyHigh a High). }
assert(Updated:R updated).
{ apply(Carry before updated hp _(path_mapped _ _ _ _ Map ToCopy) (YI _ _ _ _ Write(YI _ _ _ _ Add(YI _ _ _ _ Copy(path_mapped _ _ _ _ Map ToCopy))))Live Frame HighFrame);intros name Diff;rewrite Names,FLOOKUP_UPDATE;destruct(decide _);congruence. }
pose proof(reached_child _ _ _ _ _ _ AtAdd(seq_right_run _ _ _ _ Add))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ Write))as AtCommit.
destruct(step_seq _ _ _ receiver_point commit_receiver w eq_refl eq_refl CommitTail)as[In|(m&_&In)].
- destruct(reached_step _ _ _ _ In)as[[_ ->]|(p1&s1&E&More)];[exact Updated|exfalso].
unfold commit_receiver in E;inversion E;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>refine(callee_no_point _ _ _ _ _ _ _ _ _ H More);[exact(YJ _ _(proj1 Map)_ _ AtCommit)|vm_compute;reflexivity]end.
- exfalso;destruct(reached_step _ _ _ _ In)as[[E _]|(p1&s1&E&_)];[discriminate E|inversion E].
Qed.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation getting:= (strlit "get_account").
Local Abbreviation recipient_args:= ([Var Local(strlit "recipient")]).
Lemma receiver_point_shape p:receiver_point p=true ->p=commit_receiver.
Proof.
unfold receiver_point,move_commit;destruct p;try discriminate.
repeat match goal with|-context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro H;apply andb_true_iff in H as[H C];apply andb_true_iff in H as[A B];apply bool_decide_spec in A,B,C;subst;reflexivity.
Qed.
Local Example receiver_getter_site:YN receiver_balance_suffix getting recipient_args.
Proof. split;reflexivity. Qed.
Lemma move_to_receiver {F}(en v:state 64 F):code en=Yi ->reached move en commit_receiver v ->exists s,reached move en receiver_balance_suffix s/\reached receiver_balance_suffix s commit_receiver v.
Proof.
intros C R.
assert(Go:forall p s,reached move en p s ->reached p s commit_receiver v -> (match p with|Seq a b=>Qav.excludes_site receiver_point(in_list move_reach)a=true/\(forall m,reached move en b m ->reached b m commit_receiver v ->exists s,reached move en receiver_balance_suffix s/\reached receiver_balance_suffix s commit_receiver v) |DecCall _ _ f _ b=>in_list move_reach f=true/\(forall m,reached move en b m ->reached b m commit_receiver v ->exists s,reached move en receiver_balance_suffix s/\reached receiver_balance_suffix s commit_receiver v) |_=>False end) ->exists s,reached move en receiver_balance_suffix s/\reached receiver_balance_suffix s commit_receiver v).
{ intros p s At Later Shape;pose proof(YJ _ _ C _ _ At)as Cs;destruct p;try contradiction Shape;destruct Shape as[Ok Next].
- destruct(step_seq _ _ _ receiver_point commit_receiver v eq_refl eq_refl Later)as[In|(m&Run&In)].
+exfalso;exact(part_no_point _ _ _ Cs Ok In).
+exact(Next m(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Run))In).
- destruct(step_call _ _ _ _ _ _ receiver_point commit_receiver v eq_refl eq_refl Later)as[(bb&lsb&rtb&En&In)|(bb&lsb&rtb&valb&mb&En&Run&Sh&Rt&In)].
+exfalso;exact(callee_no_point _ _ _ _ _ _ _ Cs Ok En In).
+exact(Next _(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ _ _ _ _ _ _ En Run Sh Rt))In). }
refine(Go _ _(reached_root move en)R _);clear R;split;[vm_compute;reflexivity|intros s At R].
repeat(first[exists s;split;[exact At|exact R]|refine(Go _ _ At R _);split;[vm_compute;reflexivity|clear R At s;intros s At R]]).
Qed.
Theorem transfer_commits_any {F}(en:state 64 F)(R:state 64 F->Prop):mapped en ->R en -> (forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v) -> (forall u,R u ->exists hp,Yn u hp/\aligned 3 hp/\w2n hp<=w2n Yy) -> (forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,2952790016<=w2n a ->memory v a=memory u a) -> (forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals v)key=FLOOKUP(globals u)key) ->R v) -> (forall p args,YN p getting args ->YcQ move en R p getting args) -> (forall u v value,reached move en commit u ->R u ->evaluate(commit,u)=(Some(panSem.Return value),v) ->R v) ->forall e,reached move en commit e ->R e.
Proof.
intros M Init Same Heap Carry Read Commit e At.
assert(Pre:forall site x,reached move en site x ->Y2E site=true ->R x).
{ intros site x0 Vis Mk;refine(Ydac en x0 site R M Init Same _ _ Vis Mk).
- intros p Store x outcome y Site _ StoreRun Flow.
pose proof(fun pre At=>Ydb7 en pre R M Init Same Read At)as Before.
destruct(Ydb8 en x y p outcome M(fun pre At=>Heap _(Before pre At))Store Site StoreRun Flow)as(pre&hp&Entry&Gl&High&Frame).
apply(Carry pre y hp _(path_mapped _ _ _ _ M Entry) (YI _ _ _ _ StoreRun(path_mapped _ _ _ _ M Site)) (Before _ Entry)Frame High);intros name Diff;rewrite Gl,FLOOKUP_UPDATE;destruct(decide _);congruence.
- intros p f args Kind Here;unfold transfer_writer in Kind;repeat rewrite orb_true_iff in Kind.
destruct Kind as[[A|A]|A];apply bool_decide_spec in A;subst f;[exact(Read p args Here)| |].
all:intros x b ls rt r y Site Rx Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
+destruct(YcN x y _ args b ls rt r(proj1 Mx)(proj1(proj2(proj2 QCK.move_writer_decls)))Enter Body Flow)as(v& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yak x _ _ _ _ _ _ _ _(proj1 Mx)(proj1 QCK.move_writer_decls)L)as ->.
set(u:=set_locals ls(dec_clock x))in*;assert(Ru:R u)by(exact(Same x u eq_refl eq_refl eq_refl Rx)).
destruct(Heap _ Ru)as(h&Ptr&Al&Max).
pose proof(Yfsg u y h v Mx Ptr Al Max Body)as Frame.
destruct(YdTZ u y h v Mx Ptr Max Body)as(_&Span&Gl&Range).
assert(High:forall a,2952790016<=w2n a ->memory y a=memory u a).
{ intros a A;apply Range;right;change(w2n Yy<=w2n a)in A;lia. }
apply(Carry u y h _ Mx(YI _ _ _ _ Body Mx)Ru Frame High);intros name Diff;rewrite Gl,FLOOKUP_UPDATE;destruct(decide _);congruence.
+destruct(YcN x y _ args b ls rt r(proj1 Mx)(proj2(proj2(proj2 QCK.move_writer_decls)))Enter Body Flow)as(v& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yak x _ _ _ _ _ _ _ _(proj1 Mx)(proj1(proj2 QCK.move_writer_decls))L)as ->.
exact(Commit _ y v(YbI _ _ _ _ _ _ _ _ _ Site Here Enter)(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)Body). }
destruct(YoH[strlit "modify_state_commit"]commit_mark(in_list move_reach)move_through_table move en commit e(proj1 M)move_through At commit_marked)as(f&c&v&args&b&ls&rt&Nm&Ac&Here&Enter&In).
unfold named in Nm;cbn[existsb]in Nm;apply orb_true_iff in Nm as[Nm|Nm];[|discriminate Nm];apply bool_decide_spec in Nm;subst f.
pose proof(Qch.entry_body _ _ _ _ _ _(YJ _ _(proj1 M)_ _ Ac)Enter)as Id;change(b=commit)in Id;subst b.
pose proof(YjOS(set_locals ls(dec_clock v))e(YJ _ _(proj1 M)_ _ Ac)In)as ->.
apply(Same v(set_locals ls(dec_clock v))eq_refl eq_refl eq_refl).
assert(NotOther:other_point c=false).
{ pose proof(Qav.YaS _ _ other_point_table move en c v(proj1 M)other_point_move Ac)as X;exact X. }
unfold other_point in NotOther.
assert(Inv:invokes(strlit "modify_state_commit")c=true)by(destruct c;try contradiction Here;destruct Here as(-> &_);reflexivity).
rewrite Inv in NotOther;cbn[andb]in NotOther;apply Bool.negb_false_iff,orb_true_iff in NotOther as[P0|P0].
+exact(Pre _ _ Ac P0).
+pose proof(receiver_point_shape _ P0);subst c.
destruct(move_to_receiver en v(proj1 M)Ac)as(s&Found&Later).
refine(receiver_ready_any s v R _ Heap Carry(path_mapped _ _ _ _ M Found)(Pre _ _ Found eq_refl)_ Later).
*intros u w E;exact(Same u w(f_equal(@Yx F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)).
*intros ls0 rt0 out r0 Enter0 Body;exact(Read _ _ receiver_getter_site s _ ls0 rt0 _ out Found(Pre _ _ Found eq_refl)Enter0 Body Logic.I).
Qed.
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).
Local Example get_declaration:FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeV get=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem transfer_destroys_any input ctxt initial k ws item L en lower buf address lo kb bs pl rows n bo arr tx log msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let builder:=BuilderKeyBuffer buf in let Step:=@Yya HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L in let R:=fun s=>Ybw s bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start move en ->Ya5 start ws ->YsA log L item ->w2n(YD bs)+64<=w2n log ->Step en ->R en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->late_run lower move en ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient -> (YcL bs sender \/Yh9 en bs tx msg fence first sender) -> (YcL bs recipient \/Yh9 en bs tx msg fence first recipient) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->cheap_destroys move en.
Proof.
intros D start builder Step R Root Work Gap High Initial Live Releases Saved Late Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>(Step x/\account_snapshot en x bs tx) /\ R x/\ Ycc en x bs tx msg fence first).
assert(Range:forall addr,YcL bs addr ->YoB tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
assert(All:forall e,reached move en commit e ->P e).
{
apply(transfer_commits_any en P M(conj(conj Initial(Yji en bs tx))(conj Live(fun X V=>V))));[| | | |].
- intros x y Same Domain Byte((Old&Snap) &Tables&Word);split.
{ split;[|exact(Ycg en x y bs tx Snap(Y0s x y bs tx(f_equal fst Same)Domain Byte))].
apply(Y49 bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After x y);[|exact Old].
exact(conj(f_equal snd Same)(conj Domain(conj Byte(fun a _=>f_equal(fun p=>fst p a)Same)))). }
split.
+exact(Yeg x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+intros X V;exact(proj1(proj2(Yuh x y bs tx msg fence first Same Domain Byte)X(Word X V))).
- intros x(_& (Tables&_) &_);destruct Tables as(hp&old&fresh&warm&Ptr&Al&Max&_);exists hp;auto.
- intros x y hp top Mx My((Old&Snap) & (Tables&Idx&Floor&Links) &Word)Frame Upper Keys;split.
{ destruct Old as(Rows&Place&Cache).
destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
split.
2:{ refine(Ycg en x y bs tx Snap(Y9S x y bs pl rows n bo arr tx log builder msg fence first _ Tables(fun _ _ W=>W)Dom Byte _)).
intros h a Hh _ End _ _;unfold Yn in Ptr,Hh;rewrite Ptr in Hh;injection Hh as<-;exact(Below a End). }
destruct(fresh_layout x y hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb(@Build_fresh_output _ _ _ _ _ Ptr Pt Al Span Keys Dom Byte(fun a _=>Below a)Upper)Sponge(proj1 Work)Before After Rows Cache)as(Ry&Cy).
refine(conj Ry(conj _ Cy)).
pose proof Cache as(_&_&_&h&_&_&_& (H&_&_&BT&TF&FM&MF&FH&_) &_).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
apply(Yhn x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place).
intros q _ Bound;apply Below;lia. }
split.
+exact(Ysn x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+intros X V;exact(proj1(Yxq x y bs tx msg fence first hp top Frame X(Word X V))).
- intros site args Here x body ls rt r y At((Old&Snap) &Tables&Word)Enter Run Flow.
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YcN x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs&_&Lookup&_);pose proof(Yak x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in*.
pose proof(YbI _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Root Seen)as Visit.
pose proof(late_reached _ _ _ _ _ Late Seen _ _ Run)as Time.
pose proof(Yeg x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:Ycc en z bs tx msg fence first).
{ intros X V;exact(Ya3 x z _ _ _ _ _ eq_refl X(Word X V)). }
assert(Case:exists key,Ya z(strlit "addr")key/\ (YcL bs key \/Yh9 z bs tx msg fence first key)).
{ destruct(YPS en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(YoM en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(YoM en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key&Addr&Safe).
assert(Out:R y/\Ycc z y bs tx msg fence first).
{ destruct Safe as[K|K].
- split.
+exact(proj1(YXe input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v D Visit Releases Saved Tz Addr K Sponge Run Time)).
+intros X V;exact(proj1(Y9Q input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key D Visit Releases Saved Run Time Sponge Addr K Tz X V)).
- destruct(YhrI input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v D Visit Releases Saved Tz Addr K Sponge Run Time)as(Post&Rel&_).
split;[exact Post|intros X V;exact(proj1(Rel X V))]. }
split.
{ destruct(YI1 bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After x z eq_refl Old)as(Rows&Cache).
pose proof Tz as(Rm&Ix&_).
assert(Mode:account_key_phase true z tx key/\Yfm z bs key \/Yfr z tx 8 20 key/\Yfr z bs 72 20 key).
{ destruct Safe as[Sep|NewKey].
- assert(Look:Yec z bs tx key).
{ destruct Sep as[Small|Hi];[exact(Q0u.transfer_low_key z bs pl rows n bo arr tx log builder msg fence first key(conj Rm Ix)Small)|now left]. }
left;exact(Ygl z bs tx key Ix Look).
- right;exact(Ygs6 z bs tx msg fence first key NewKey Ix). }
split.
2:{ exact(Ycg en z y bs tx(Yd3 en x z bs tx eq_refl Snap) (Y3n input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first D Visit Releases Saved Run Time Sponge Rm key Mode Addr)). }
destruct(YiQv input ctxt initial k lower move en z y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L key v ws item kb D(fun p u=>YiUC input ctxt initial k en p u D Root)Map Root Seen Releases Saved(conj Cache Rows)Before After Sponge Work Mode Addr Run Time)as(Cy&Ry).
exact(conj Ry Cy). }
exact(conj(proj1 Out)(fun X V=>proj2 Out X(Oz X V))).
- intros u last rv Seen((Old&Snap) &Ready&Word)Run.
pose proof(Ynz en u move(Yh guestFn_modify_state_commit) (or_intror(or_intror eq_refl))(proj1 M)Seen)as Bind.
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)))by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(Addr:exists key,Ya u(strlit "addr")key/\(YcL bs key \/Yh9 u bs tx msg fence first key)).
{ destruct(YL7 en u sender recipient(proj1 M)Sender Recipient Seen)as[From|To].
- exists sender;split;[exact From|];destruct SenderRange as[K0|K0];[now left|right;exact(YoM en u _ _ _ _ _ _(fun X V=>Word X V)K0)].
- exists recipient;split;[exact To|];destruct RecipientRange as[K0|K0];[now left|right;exact(YoM en u _ _ _ _ _ _(fun X V=>Word X V)K0)]. }
destruct Addr as(key&A&Read).
pose proof Old as(Rows&Placed&Cache).
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|do 3 right;left;reflexivity]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbN)))by(rewrite Bind;[exact Cap|do 4 right;left;reflexivity]).
assert(ReadTx:YoB tx key \/Yh9 u bs tx msg fence first key).
{ destruct Read as[Small|Own];[left;exact(Range _ Small)|now right]. }
destruct Ready as(Rm&Ix&Floors&Links).
destruct(YgxI u last bs pl rows n bo arr tx log builder msg fence first rv key(path_mapped _ _ _ _ M Seen)Rm Ix Floors Links Order K Before After J C A ReadTx Run)as(Post&Idx&Order2&Links2&Pass&_&Early).
split.
{ destruct(Ylq u ws bs item(proj1 Cache)Placed)as(Base&Span).
destruct(YiUB bs pl rows n bo arr tx log buf address msg fence first lo start u last rv key L ws item kb Map(reached_trans _ _ _ _ _ _ Root Seen)Base Span Gap Order High After(conj Rm(conj Ix(conj Floors Links)))K Rows Cache A Read Run)as(Scommit&Rend&Cend).
split;[|exact(Ycg en u last bs tx Snap Scommit)].
refine(conj Rend(conj _ Cend)).
apply(Yhn u last ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros p LowP Top;assert(Min:88<=w2n p)by lia;exact(Early p(conj Min Top)). }
exact(conj(conj Post(conj Idx(conj Order2 Links2))) (fun X V=>Pass X(Word X V))). }
refine(cheap_through[strlit "modify_state_commit"](no_destroy move_reach)move en move_destroy_table move_destroy_root(proj1 M)_).
intros f c x args b ls rt N0 Ac Here En.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
pose proof(Qch.entry_body _ _ _ _ _ _(YJ _ _(proj1 M)_ _ Ac)En)as Id;change(b=commit)in Id;subst b.
pose proof(YbI _ _ _ _ _ _ _ _ _ Ac Here En)as Seen.
set(u:=set_locals ls(dec_clock x))in*.
destruct(All u Seen)as((Old&_) &Ready&Word).
pose proof(Ynz en u move commit(or_intror(or_intror eq_refl))(proj1 M)Seen)as Bind.
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)))by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(Addr:exists key,Ya u(strlit "addr")key/\(YcL bs key \/Yh9 u bs tx msg fence first key)).
{ destruct(YL7 en u sender recipient(proj1 M)Sender Recipient Seen)as[From|To].
- exists sender;split;[exact From|];destruct SenderRange as[K0|K0];[now left|right;exact(YoM en u _ _ _ _ _ _(fun X V=>Word X V)K0)].
- exists recipient;split;[exact To|];destruct RecipientRange as[K0|K0];[now left|right;exact(YoM en u _ _ _ _ _ _(fun X V=>Word X V)K0)]. }
destruct Addr as(key&A&Read).
destruct Old as(Rows&Placed&Cache).
destruct(Ylq u ws bs item(proj1 Cache)Placed)as(Base&Span).
exact(commit_cheap_destroys start u bs pl rows n bo arr tx log buf address msg fence first lo L ws item kb key Map(reached_trans _ _ _ _ _ _ Root Seen)Base Span Gap Order High After Ready K Rows Cache A Read).
Qed.
End Any.
End QIX.
Module QdLL.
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
Import QCN Qjr QBK QA3 QIJ QIh QdU Qb3 Qih Qgf QeB Qat QT Qag QU Qaw Qan QaF QaV Qah Qa8 Qni QaE Qxn Qce Qbg QQ Qa9 Qac Qai Qdh Qaf QsM QJ Qb0 Qaj QmG QFC QHx QY QN Qdm SiteTracker QG Qay Qbx.
Import QEF Qab QBG QrB Qsx QpX Qdu Qaq QbO QhM QCK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics.
Import extra.
Import QIX Qjl.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem move_entry_destroys_any input ctxt s0 k sys ws item items address lo kb lower en bs pl rows n bo arr tx log buf msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in let builder:=BuilderKeyBuffer buf in let Step:=@Yya HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in reached QG.entry_call start main sys ->reached main sys move en ->Ya5 start ws ->YsA log items item ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->late_run lower move en ->Ybw en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycv bs tx msg fence first en sender ->YcL bs recipient ->Step en ->cheap_destroys move en.
Proof.
intros D start main builder Step Sys Site Work Gap U P Cut Live Journal Sender Recipient SR RR Old.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0087.QsM.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Good move_initialized Pro)as(q&st&Q&Init&Path).
pose proof(Yc3 Yd7 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YJ _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YBH input ctxt s0 k st move en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yaj _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YGr input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(Yz5 start st M(Yab _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YD block))by(apply YlJ;lia).
assert(Order:Yal block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YD block)))by(rewrite(proj2(Yaj _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yaj _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)))by(rewrite(proj2(Yaj _ _ CK _ _ _ _ C CapStable Path));exact Cap).
exact(transfer_destroys_any input ctxt s0 k ws item items en lower buf address lo kb block pl rows n bo arr tx j msg fence first sender recipient D Pro Work Gap AfterKey Old Live U P Cut Sponge Sender Recipient(YHm _ _ _ _ _ _ _ SR) (or_introl RR)Order Buf Before BeforeTx Log Cap0).
Qed.
Theorem destruct_call_destroys_any input ctxt initial k address lo kb ws item items s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yz in let builder:=BuilderKeyBuffer buf in let Step:=@Yya HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in Ya5 boot ws ->YsA log items item ->reached QG.entry_call boot main s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->eval s Yar=Some(ValWord(n2w 255)) ->Ycj s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcD bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->forall h site args x body ls rt,reached Yz s opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "move_ether")args ->Step x ->QJ.entry_call x(strlit "move_ether")args body ls rt ->late_run lower body(set_locals ls(dec_clock x)) ->cheap_destroys body(set_locals ls(dec_clock x)).
Proof.
intros D boot main builder Step Work Gap Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt Hit Eq At Here Old En Late.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yeg s h bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)as Ih.
destruct(YgnH input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower D Sys Hit U P Mh Eq(Ygr s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)Loc Floor Order Time Ih At Here)as(Ix&key&Sender&SR&Recipient&RR& ->).
pose proof(Yaa _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(YeS _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")Ydu opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(Yaj _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 Mh)Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as<-|discriminate Read].
assert(Fn:FLOOKUP Yi(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Late with late_run _ _ ?st=>set(y:=st)in*end.
exact(move_entry_destroys_any input ctxt initial k s ws item items address lo kb lower y bs pl rows n bo arr tx log buf msg fence first key(ev+n2w 240)%w D Sys(reached_trans _ _ _ _ _ _ Hit Into)Work Gap U P Late(Yeg x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)Jx eq_refl eq_refl(YgU x y bs tx msg fence first key(Ya3 x y bs tx msg fence first eq_refl)SR)RR(YI1 bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After x y eq_refl Old)).
Qed.
End QdLL.
Module Qyo.
Import QrB.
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
Import Qjr QcC QBK QdU QJN Qat Qb1 Qd5 Qnn QaF QbR QbI Qhy Qqe Qac Qai QJ Qb0 QcVK QcVM QmG QcVT QFC QeK QN Qar Qdm Qau QG Qae.
Import Qab QrB QFi QpX Qdu QaU Qaq QbO SiteTracker QQ Qah QT QaE.
Import Qbf QBG QPE QbUv Qcl Qao Qcd Qbm QAJ QbF QdH Qaj QcK Qsx QhM QCK QGn QdLI.
Open Scope N_scope.
Import SourceSemantics.
Import Qjl QdLJ QdLK QdLL.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
  Theorem destruct_destroys_any input ctxt s0 k(s h:S)ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner lo:let builder:=BuilderKeyBuffer buf in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->late_run lower Yz s ->YfS s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YcD bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yva s ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yn s hp ->Yad s ev ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Ykp s bs tx msg fence first ev ->Ya5 start ws -> (forall c k,YV item c k ->YU log YP c k) -> (forall q,List.In q inner ->Yau(fun b len=>YcK s ev b len \/Yop ws item b len)q) -> (forall b len,YcK s ev b len ->forall c k,YV item c k ->YU b len c k) -> @Yya HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner s ->reached Yz s opcode h ->Yl h=Yl s ->cheap_destroys opcode h.
Proof.
intros builder D start U P Site Fetch Late0 Handler Links Target Journal Fields Before After Chain Nest X Hp Buf C Log Work JGap Sep SepCache Seed Hit Eq.
assert(Cut:lower<=clock(snd(evaluate(Yz,s))))by(destruct(evaluate(Yz,s))as[o0 z0]eqn:E0;exact(Late0 _ _ E0)).
pose proof(late_reached _ _ _ _ _ Late0 Hit)as Late.
pose proof(Ykj6 input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner lo D U P Site Fetch Cut Handler Links Target Journal Fields Before After Chain Nest X Hp Buf C Log Work JGap Sep SepCache)as Writers.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms;pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof Handler as(Floor&Order&Handles).
pose proof Fields as(rt0&sk&rest&ll&bs0&pl0&rows0&n0&bo0&arr0&tx0&lg&tag&old&f0&low&a0&b0& (_&_& (Startup&_&Access&_) &_) &_& (R0&Reads&FieldsR&Linked) &_).
pose proof(proj1(proj1 Handles))as Tables.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct R0 as(_&_&_&_&_&_&_&_&_&_&_&_&Bs0&Ts0&_).
rewrite Bs in Bs0;injection Bs0 as<-;rewrite Ts in Ts0;injection Ts0 as<-.
assert(B:Ycj s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a0 b0 s).
{ exact(conj Nest(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj Startup(conj Tables(conj Access Links)))Handles))). }
assert(Init:Ybw s bs pl rows n bo arr tx log builder msg fence first)by exact(conj Tables(conj Reads(conj FieldsR Linked))).
assert(Gap:YsA log inner item).
{ intros b1 len c size[(-> & ->)|(q&I&Seg)]Cell.
- exact(JGap c size Cell).
- pose proof(Sep q I c size b1 len(or_intror(or_intror Cell))Seg)as Away;unfold YU in*;tauto. }
assert(Fr:YH ev)by exact(proj1(proj1(YaM _ _ _ Nest))).
set(Step:=@Yya HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner)in*.
pose proof(@YI1 HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner Before After)as Keep.
pose proof(@Y49 HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner Before After)as Move.
fold Step in Keep,Move.
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1 Startup)).
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(YpE _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Ywi L))Ev). }
assert(Same:forall x z:S,mapped x ->Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Step x ->Step z).
{ intros x z Mx G Dm Be0;apply(Move x z);refine(conj(f_equal snd G)(conj Dm(conj Be0 _)));intros;now rewrite(f_equal fst G:memory z=memory x). }
assert(Atom:forall q x o z,YN6 q=true ->lreach opcode h q x ->evaluate(q,x)=(o,z) ->YaZ o ->lower<=clock z ->Step x ->Step z).
{ intros q x o z Check L Bd Fl _;exact(Move x z(YgPJ h x z ev q o(proj1 Mh)(Active q x L)Fr Check L Bd Fl)). }
assert(Calls:forall q f xs u b1 ls rt o z,YCg f=true ->lreach opcode h q u ->YN q f xs ->QJ.entry_call u f xs b1 ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b1,call)=(o,z) ->Yah o ->lower<=clock z ->Step call ->Step z).
{ intros site f args x body ls rt o z Check L Here En call Bd Fl Lz Pc.
pose proof(Yaa _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
assert(Px:Step x)by(exact(Keep call x eq_refl Pc)).
unfold YCg in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[[Read|Gas]|Mask]|W].
+destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
pose proof(Yb2 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Bd)as Eq1.
destruct(evaluate_invariants _ _ _ _ Bd)as(D1&_&B1&_).
refine(Move x z(conj(f_equal snd Eq1)(conj D1(conj B1 _)))Px);intros;now rewrite(f_equal fst Eq1:memory z=memory x).
+exact(Move x z(Y2v x z ev f args body ls rt o Mx Fr(Active site x L)Gas En Bd Fl)Px).
+apply bool_decide_spec in Mask;subst f.
exact(Move x z(YWm x ev(strlit "to_address_masked")args 0 body ls rt o z eq_refl Mx Fr(Active site x L)En Bd Fl)Px).
+apply YmZ in W.
pose proof((proj1(List.forallb_forall _ _))YgPK f W)as Quiet.
destruct(YcN _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Bd Fl)as(v& ->).
exact(proj1(Writers h site f args x body ls rt v z Hit Eq W L Here Px En Bd Lz)). }
pose proof(Keep s h Eq Seed)as Ph.
refine(destruct_through h(proj1 Mh)_);intros x args b1 ls rt c Ac Here En.
pose proof(YbI _ _ _ _ _ _ _ _ _ Ac Here En)as Inside.
assert(Lx:lower<=clock x).
{ destruct(evaluate(c,x))as[o z]eqn:Ex;pose proof(evaluate_clock _ _ _ _ Ex);pose proof(late_reached _ _ _ _ _ Late Ac _ _ Ex);lia. }
destruct(YiO5 opcode h Step lower YN6 YCg Mh Same Atom Calls c x destruct_checked Ph Ac Lx)as[(L&_&Px)|[(a&v&Leaf&_&_&_&In)|(a&v&f&xs&b2&ls2&rt2&_&Lex&Here2&En2&_&_&In)]].
- exact(destruct_call_destroys_any input ctxt s0 k address lo kb ws item inner s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a0 b0 lower D Work Gap Site U P Before After Ms Fetch B Target Order Floor Cut Init Journal h c args x b1 ls rt Hit Eq L Here Px En(late_reached _ _ _ _ _ Late Inside)).
- rewrite(leaf_alone a v c x Leaf In)in Here;destruct(leaf_no_call a _ args Leaf Here).
- destruct(no_move_inside h a v f xs b2 ls2 rt2 c x args(proj1 Mh)(Yaa _ _ _ _ Lex)Here2 En2 In Here).
Qed.
End Qyo.
Module Qyd.
Import QrB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import Qrp QdU Qb3 Qat Qja Qd5 Qnn QaF Qa5 Qao QbR QaG QbI Qah Qbr QaR QQ QaI QbF Qh3 Qji Qai QpS QJ Qab Qaj QeG Qsx QmG Qtz Qty Qtl QtA QiH QhE QlL Qgw Qgz QfL QaQ QN QG QlX Qov Qhy Qj1 Qk0 QT QaL Qxf QtF Qcu QfR Qeq Qdm QdN Qjl QhM Qmm Qyo.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
  Theorem destruct_round input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YmF start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaI x ev rec tail ->YjH bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yl s=Yl x ->eval s Yar=Some(ValWord(n2w 255)) ->late_run lower Yz s ->reached Yz s opcode h ->Yl h=Yl s ->cheap_destroys opcode h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Fetch Late Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YE in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaI x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Ygw x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(YgL bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfD bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yho start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yi3 x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
pose proof(Ys3 x s bs tx msg fence first ev Begin(Logs ev rec tail Chain ev rec(or_introl eq_refl)))as Log.
  assert(Runtime:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YlC s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:Yme s)by exact(Yl1 x s Begin Core0).
assert(Links:Yaw s)by exact(Ycb x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(YjQ input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Yhc s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaI s ev rec tail).
{ unfold YaI;rewrite Eg;exact(conj Ev(conj Cur(YhJ x s ev rec _ Em Spill))). }
assert(Reads:Yb1 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybw s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:YgH s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yhw x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
assert(Os:YuH s).
{ exact(YEW x s Begin Order). }
assert(Fields:Yva s ev rec).
{ exists root,stack,tail,l,bs,pl,rows,n,bo,arr,tx,log,(BuilderKeyBuffer buf),msg,fence,first,aa,ak.
split;[exact(conj Nest(conj(conj X(conj Res(fun _ _=>eq_refl)))(conj Ls(proj2(proj2 Layout)))))|].
exact(conj Ta(conj Indexed(conj Jn(conj Log(proj1(Yi1E s ev rec tail l Os Ca X)))))). }
  destruct(Yim input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(YkC input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,YZ s bs tx msg fence first own/\ forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcK s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya3 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcK(Yl s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YEb s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(_&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
refine(destruct_destroys_any input ctxt s0 k s h ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner(w2n tx)D U Prior Site Fetch Late Layout(proj2(proj2(proj2 Ls)))Ta Jn Fields Before After Ca Nest X Ptr Buf Res Log Work Loc _ _(conj Rows Place)Hit Eq).
- intros q I d size b len[Pkt|Part]Seg.
+apply(Sep q I d size b len);[left;exists ev,rec;split;[now left|exact Pkt]|exact Seg].
+exact(Sep q I d size b len(or_intror Part)Seg).
- intros b len Pkt;apply(High b len);exists ev,rec;split;[now left|exact Pkt].
Qed.
End Qyd.
Module Qxl.
Import BBCopy QaJ.
Import Qab QsD QpI Qsc Qpz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qat Qdw FrameIterationWork Qa5 QaR QQ QaI Qai Qb9 QJ Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO Qjp Qj1 QcF QbV QaQ QN QG Qa3 Qcu.
Import Qrc Qo7 QcU Qgw QjE Qpe Qah Qh0 Qe4 Qbr Qac QT QsI Qcs Qjg.
Import ffi.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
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
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qao.
Import SiteTracker.
Import Qgp QbF QbR QdP Qcw Qkm QaX QiV Qcu Qkc QcF Qkq QcU QwA Qjw Qtg QjE Qp4 Qjg QrX QrO QrM QrN QaJ.
Import Qat.
Import FrameIterationWork.
Import Qa5 Qcs Qjv QkI QgA QfJ QmF QgG Qa3 QpW Qb9 Qbr QaR Qkn Qh0.
Import QT Qjd Qjt QoS Qng Qo6 QbO QaI Qac QnL QjS Qob QJ Qab Qoj Qaw Qah QQ Qai QN QG.
Import BBPc BBJump BBSwap BBCopy Qet QbV Qkh.
Import QuL Qtd Qth Qs9 Qkv Qrq Qe4.
Import panSem.
Import Qwq Qb6 Qk0 Qmm QcN QcO Qdq Qfe QcH Qah QQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst evaluate_decls.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
  Definition Ykj7(start s:T)(cut:N):Prop:=exists bs pl rows n bo arr tx log buf msg fence first floor owns(Live:T->Prop),YbV bs tx log bo arr floor/\ (forall x,Qbr.driver_prefix s x ->Yan Yaq x=true ->cut<=clock x ->live_history Live s x/\Live x) /\ (forall x,live_history Live s x ->Yan Yaq x=true ->cut<=clock x ->YhO start s bs pl rows n bo arr tx log buf msg fence first Live x) /\ (forall x,live_history Live s x ->Yan Yaq x=true ->cut<=clock x ->Yip bs pl rows n bo arr tx log buf msg fence first x) /\ Yjv s msg owns/\(forall x,Live x ->YZ x bs tx msg fence first owns).
Theorem Ykj8 input ctxt s0 k c(s:state 64 HostMemory.HostMemory):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start c ->YB QG.entry_call start c ->YbO start c ->Yq4 start c ->reached QG.entry_call start driver s ->c+1<=clock s ->~YmV s ->Yq6 s c ->Ykj7 start s(c+1).
Proof.
intros D start U P Seeds Heads At Low Open Meter.
destruct(Heads s At Low Open)as(bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&msg&fence&first&packet&stop&owns&Facts).
cbv zeta in Facts.
destruct Facts as(H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12&H13&H14&H15&H16&H17&H18&H19&Nib&Under&SubR&Init& (sel&Cover&ClearSel&Incl&Sizes)).
assert(Balance:YAL bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns s(c)).
{ intros a u op Here Fetch Byte Own71 Rn Tm La.
exact(YQD input ctxt s0 k(c)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns driver s a u op D U P H1 Nib H2 H3 H4 H5 Under At Here H17 SubR H7 H8 Fetch Byte Own71 Rn Tm La). }
pose proof(YVh s(c) (fun s:state 64 HostMemory.HostMemory=>(YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw s) /\Ycp s)Meter)as Fuel.
pose proof(evaluate_decls_functions _ guestAst s0 D)as Code.
pose proof(path_mapped _ _ _ _(conj Code(YQ _ _ _ D):mapped start)At)as Mapped0.
assert(Handlers:YLg bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns start s(c)).
{ refine(YFi bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns start s(c)Mapped0(YFk bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns input ctxt s0 k s(c)stop D(conj Code(YQ _ _ _ D))At eq_refl SubR H17 H8 H9(YFj bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns input ctxt s0 k s(c)D(conj Code(YQ _ _ _ D))At U P(YFh bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns input ctxt s0 k s(c)stop D Under U P Nib H2 H3 H8 eq_refl H17 SubR H11)))). }
destruct(Yj19 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns sel input ctxt s0 k s(c)D U P Seeds Code At H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18(fun _=>H19)Fuel Nib Under SubR Init Cover ClearSel Incl Sizes Handlers)as(Dispatch&Inputs&Restore).
destruct(Ycn _ _ _ U P)as(Uz&Pz).
assert(Keep:forall x,Qbr.driver_prefix s x ->Yan Yaq x=true ->c+1<=clock x ->live_history(fun x:state 64 HostMemory.HostMemory=>(YbB x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw x) /\Ycp x)s x/\(fun x:state 64 HostMemory.HostMemory=>(YbB x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw x) /\Ycp x)x).
{ intros x0 Px Ox Tx.
refine(Yj18 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns input ctxt s0 k s(c+1)D Uz Pz(fun h B=>Seeds h ltac:(lia))Code At H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 _(fun _=>H19)_ _ Nib Under SubR Init _ _ x0 Px Ox Tx).
- intros a u op Here Fetch Byte Own71 Rn Tm La;exact(Balance a u op Here Fetch Byte Own71 Rn ltac:(lia)La).
- intros z Pz0 Oz Tz;exact(Fuel z Pz0 Oz ltac:(lia)).
- intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Tm O Live0 Writer wide W SubW steps dest fn args ret Route Here res z Rn Flow EndTime.
exact(Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E ltac:(lia)(Ymn _ _ _ _ O)Live0 Writer wide W SubW steps dest fn args ret Route Here res z Rn Flow ltac:(lia)).
- intros a b Hit Dn E Tm O La ep Epi Kind Arm Ge en r z Rn Cr Same Ev Fr Tz Gn.
destruct(Inputs a b Hit Dn E ltac:(lia)(Ymn _ _ _ _ O)La ep Epi Kind Arm Ge en r z Rn Cr Same Ev Fr ltac:(lia)Gn)as(Wr&St).
split;[|exact St].
intros site f args w body ls rt r0 z0 Al Rs Calls Ent call Evb Fr0 T0;exact(Wr site f args w body ls rt r0 z0 Al Rs Calls Ent Evb Fr0 ltac:(lia)).
- intros a b Hit Dn E Tm O La ep Epi Tep;exact(Restore a b Hit Dn E ltac:(lia)(Ymn _ _ _ _ O)La ep Epi ltac:(lia)). }
destruct(Yj3S bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns input ctxt s0 k s c D U P Seeds Code At H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 Balance(fun _=>H19)Fuel Dispatch)as(Active&Every).
exists bs,pl,rows,n,bo,arr,tx,log,buf,msg,fence,first,floor,owns, (fun x:state 64 HostMemory.HostMemory=>(YbB x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw x) /\Ycp x).
split;[exact H8|split;[exact Keep|split;[exact Active|split;[exact Every|split;[exact H11|]]]]].
intros x((H&_) &_);exact(proj1 H).
Qed.
  Theorem Ykj9:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall s,reached QG.entry_call start driver s ->2<=clock s ->~YmV s ->Ykj7 start s 2).
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _ YcE YeR))).
intros input ctxt s0 k(D&Facts&Meter&_);cbv zeta;intros head At Time Open.
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as B.
destruct(Ygb(set_clock k s0)M B(Ygc _(proj1 M)Sites))as(U&P).
destruct(Ycn _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as(((_&_&Later) &Late) &_).
destruct(Late(N.le_0_l _))as((Seeds&_) &Replay).
destruct Replay as(_&_&Heads&_).
exact(Ykj8 input ctxt s0 k(0+1)head D U1 P1 Seeds Heads At Time Open(Y5J input ctxt s0 k(0+1)D U1 P1 Seeds Heads Later head At Time Open)).
Qed.
  Lemma YkjA(start head x:T):Ykj7 start head 2 ->Qbr.driver_prefix head x ->Yan Yaq x=true ->2<=clock x ->exists bs pl rows n bo arr tx log buf msg fence first floor,YmF start x bs pl rows n bo arr tx log buf msg fence first floor/\ forall ev rec tail,YaI x ev rec tail ->YjH bs tx msg fence first x ev.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&owns&Live&Bounds&Past&Paid&Chains&Query&Tables)Pre On Time.
destruct(Past x Pre On Time)as(Hist&Here).
destruct(Paid x Hist On Time)as((Bank&Keys) &Packet& (Targets&_) &Journal).
exists bs,pl,rows,n,bo,arr,tx,log,buf,msg,fence,first,floor;split.
- exact(conj Bounds(conj Bank(conj Keys(conj Packet(conj(Journal Pre Here x eq_refl)(Chains x Hist On Time)))))).
- intros ev rec tail Chain;destruct(classic(YtK x ev rec tail))as[Saved|Missing].
+exact(YuJ x bs tx msg fence first ev rec tail Chain Keys Saved).
+exact(YuT head x bs tx msg fence first ev owns Query(Tables x Here) (YuU head bs msg x ev rec tail Targets Chain Missing)).
Qed.
Theorem Yos:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall head x,reached QG.entry_call start driver head ->~YmV head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->2<=clock x ->exists bs pl rows n bo arr tx log buf msg fence first floor,YmF start x bs pl rows n bo arr tx log buf msg fence first floor/\ forall ev rec tail,YaI x ev rec tail ->YjH bs tx msg fence first x ev).
Proof.
refine(Ybn _ _ _ Ykj9).
intros input ctxt s0 k Heads;cbv zeta;intros head x At Open Pre On Time.
pose proof(Yay _ _ _ _(Qcs.Yck head x Pre))as Bs.
change(clock x<=clock head)in Bs.
exact(YkjA _ head x(Heads head At ltac:(lia)Open)Pre On Time).
Qed.
End Qxl.
Module QdLM.
Import QcVR Qtk QEF.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qbl1 Qbf8 QdU Q1d Qat QT QU QQ QbO QJ Qab QmM Qpv QnN QN QG.
Open Scope N_scope.
Import QlU Qau QJ QIH QJd QcK Qra QHl QhM.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaN QQ Qab QJ Qbs QN.
Import QTd QU QIx QCK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QfW Qjl.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation finish:=(panLang.Return(Const(n2w 0))).
Local Abbreviation field off:=(Op asm.Add[Var Local(strlit "a");Const(n2w off)]).
Definition account_reach:=Eval vm_compute in Yob commit++(strlit "modify_state_commit"::Yob(Yh guestFn_create_ether)).
Local Example commit_point_table:forallb(Qav.YaG writer_point(in_list account_reach))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma finish_tail:writer_tail(Seq writer_commit finish).
Proof.
intros F s u hp M Ptr Room Shape R.
destruct(step_seq _ _ _ writer_point writer_commit u eq_refl eq_refl R)as[In|(m&_&In)].
- destruct(reached_step _ _ _ _ In)as[[_ ->]|(p1&s1&E&Later)];[apply changed_copy_refl|exfalso].
pose proof(Qav.YaS _ _ commit_point_table p1 s1 writer_commit u)as X.
unfold writer_commit in E;inversion E;subst.
assert(B:p1=commit)by(match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>exact(Qch.entry_body _ _ _ _ _ _(proj1 M)H)end);subst.
specialize(X(proj1 M)ltac:(vm_compute;reflexivity)Later);vm_compute in X;discriminate X.
- exfalso;destruct(reached_step _ _ _ _ In)as[[E _]|(p1&s1&E&_)];[discriminate E|inversion E].
Qed.
Lemma store_tail off W e T:off+W<=56 ->(forall F(s:state 64 F)w,amount_shaped s ->eval s e=Some w ->8*N.of_nat(length(flatten w))<=W) ->writer_tail T ->writer_tail(Seq(Store(field off)e)T).
Proof.
intros Fit Width Tail F s u hp M Ptr Room Shape R.
destruct(step_seq _ _ _ writer_point writer_commit u eq_refl eq_refl R)as[In|(m&Run&In)].
- exfalso;destruct(reached_step _ _ _ _ In)as[[E _]|(p1&s1&E&_)];[discriminate E|inversion E].
- pose proof(changed_store s m hp off e W Fit Room Ptr(fun w=>Width F s w Shape)Run)as C.
refine(changed_copy_trans hp s m u C(Tail F m u hp(YI _ _ _ _ Run M)_ Room _ In)).
+unfold Ya;rewrite(copy_pointer _ _ _ C);exact Ptr.
+destruct Shape as(A&B&D);split;[|split];intros v V;[rewrite(copy_amount _ _ _ C)in V;exact(A v V)|rewrite(copy_hash _ _ _ C)in V;exact(B v V)|rewrite(copy_names _ _ _ C)in V;exact(D v V)].
Qed.
Lemma flat_width(v:panSem.v 64)sh:shape_of v=sh ->sh=One \/sh=Comb[One;One;One;One] ->8*N.of_nat(length(flatten v))<=match sh with One=>8|_=>32 end.
Proof.
intros E K;assert(L:N.of_nat(length(flatten v))=size_of_shape sh).
{ rewrite<-LENGTH_length,<-E;apply length_flatten_eq_size_of_shape;rewrite E;destruct K as[->| ->];reflexivity. }
rewrite L;destruct K as[->| ->];vm_compute;discriminate.
Qed.
Lemma balance_tail:writer_tail(Seq(Store(field 8)(Var Local(strlit "amount")))(Seq writer_commit finish)).
Proof.
refine(store_tail 8 32 _ _ ltac:(lia)_ finish_tail);intros F s w(A&_)E.
exact(flat_width w _(A w E)(or_intror eq_refl)).
Qed.
Lemma nonce_tail:writer_tail(Seq(Store(field 0)(Op asm.Add[panLang.Load One(field 0);Const(n2w 1)]))(Seq writer_commit finish)).
Proof.
refine(store_tail 0 8 _ _ ltac:(lia)_ finish_tail);intros F s w _ E.
cbn[eval extra.OPT_MMAP]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:?;try discriminate E end;try(injection E as<-;cbn;lia).
Qed.
Lemma hash_tail:writer_tail(Seq(Store(field 48)(Var Local(strlit "h")))(Seq writer_commit finish)).
Proof.
refine(store_tail 48 8 _ _ ltac:(lia)_ finish_tail);intros F s w(_&A&_)E.
exact(flat_width w _(A w E)(or_introl eq_refl)).
Qed.
Lemma cleared_tail:writer_tail(Seq(Store(field 0)(Const(n2w 0)))(Seq(Store(field 48)(Var Global(strlit "empty_code_hash")))(Seq writer_commit finish))).
Proof.
refine(store_tail 0 8 _ _ ltac:(lia)_(store_tail 48 8 _ _ ltac:(lia)_ finish_tail)).
- intros F s w _ E;cbn[eval]in E;injection E as<-;cbn;lia.
- intros F s w(_&_&A)E;exact(flat_width w _(A w E)(or_introl eq_refl)).
Qed.
Lemma nb_store {F}(s t:state 64 F)hp v:w2n hp+56<=2952790016 ->Ya s(strlit "a")hp ->FLOOKUP(locals s)(strlit "nb")=Some v ->shape_of v=Comb[One;One;One;One] ->evaluate(Store(field 8)(Var Local(strlit "nb")),s)=(None,t) ->changed_copy hp s t.
Proof.
intros Room Ptr Nb Sh Run;refine(changed_store s t hp 8 _ 32 ltac:(lia)Room Ptr _ Run).
intros w E;change(FLOOKUP(locals s)(strlit "nb")=Some w)in E;rewrite Nb in E;injection E as<-;exact(flat_width v _ Sh(or_intror eq_refl)).
Qed.
Lemma create_tail:writer_tail(DecCall(strlit "nb")(Comb[One;One;One;One])(strlit "u256_add")[panLang.Load(Comb[One;One;One;One])(field 8);Var Local(strlit "amount")](Seq(Store(field 8)(Var Local(strlit "nb")))(Seq writer_commit finish))).
Proof.
intros F s u hp M Ptr Room Shape R.
destruct(step_call _ _ _ _ _ _ writer_point writer_commit u eq_refl eq_refl R)as[(b&ls&rt&En&In)|(b&ls&rt&v&m&En&Run&Sh&_&In)].
- exfalso;assert(Ok:in_list account_reach(strlit "u256_add")=true)by(vm_compute;reflexivity).
pose proof(Qav.YeL _ _ commit_point_table s _ _ _ _ _(proj1 M)En Ok)as X.
assert(Cb:code(set_locals ls(dec_clock s))=Yi)by exact(proj1 M).
pose proof(Qav.YaS _ _ commit_point_table b _ writer_commit u Cb X In)as Y;vm_compute in Y;discriminate Y.
- pose proof En as(vs&_&L&_);rewrite(proj1 M)in L.
assert(Cb:code(set_locals ls(dec_clock s))=Yi)by exact(proj1 M).
pose proof(@YtP F 8(strlit "u256_add")eq_refl vs b ls rt L(set_locals ls(dec_clock s))m _ Cb Run)as Pure.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
set(x:=set_var(strlit "nb")v(set_locals(locals s)m))in*.
assert(Mx:mapped x)by exact(YI _ _ _ _ Run(M:mapped(set_locals ls(dec_clock s)))).
assert(C0:changed_copy hp s x).
{ constructor.
- exact(f_equal snd Pure).
- exact D.
- exact B.
- unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- intros a _;exact(f_equal(fun p=>fst p a)Pure). }
destruct(step_seq _ _ _ writer_point writer_commit u eq_refl eq_refl In)as[I2|(m2&Run2&I2)].
{ exfalso;destruct(reached_step _ _ _ _ I2)as[[E _]|(p1&s1&E&_)];[discriminate E|inversion E]. }
assert(Px:Ya x(strlit "a")hp)by(unfold Ya;rewrite(copy_pointer _ _ _ C0);exact Ptr).
assert(Nb:FLOOKUP(locals x)(strlit "nb")=Some v)by(unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(nb_store x m2 hp v Room Px Nb Sh Run2)as C2.
pose proof(changed_copy_trans hp s x m2 C0 C2)as C3.
refine(changed_copy_trans hp s m2 u C3(finish_tail F m2 u hp(YI _ _ _ _ Run2 Mx)_ Room _ I2)).
+unfold Ya;rewrite(copy_pointer _ _ _ C3);exact Ptr.
+destruct Shape as(A1&B1&D1);split;[|split];intros w V;[rewrite(copy_amount _ _ _ C3)in V;exact(A1 w V)|rewrite(copy_hash _ _ _ C3)in V;exact(B1 w V)|rewrite(copy_names _ _ _ C3)in V;exact(D1 w V)].
Qed.
  Definition nonce_rest:prog 64:=Seq(Store(field 0)(Op asm.Add[panLang.Load One(field 0);Const(n2w 1)]))(Seq writer_commit finish).
Example nonce_through:forallb(YtM[strlit "modify_state_commit"]Yll(no_destroy account_reach))(functions guestAst)=true/\ Qav.excludes_site Yll(no_destroy account_reach)(writer_body nonce_rest)=true/\ forallb(Qav.YaG other_commit(in_list account_reach))(functions guestAst)=true/\ Qav.excludes_site other_commit(in_list account_reach)(writer_body nonce_rest)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition nonce_pinned_destroys cacheTag:=indexed_writer_destroys cacheTag nonce_rest account_reach(fun _=>false)nonce_tail(proj1 nonce_through)(proj1(proj2 nonce_through))(proj1(proj2(proj2 nonce_through)))(proj2(proj2(proj2 nonce_through))).
Example nonce_body:Yh guestFn_increment_nonce=writer_body nonce_rest.
Proof. reflexivity. Qed.
Definition balance_rest:prog 64:=Seq(Store(field 8)(Var Local(strlit "amount")))(Seq writer_commit finish).
Definition create_rest:prog 64:=DecCall(strlit "nb")(Comb[One;One;One;One])(strlit "u256_add")[panLang.Load(Comb[One;One;One;One])(field 8);Var Local(strlit "amount")](Seq(Store(field 8)(Var Local(strlit "nb")))(Seq writer_commit finish)).
Example create_through:forallb(YtM[strlit "modify_state_commit"]Yll(no_destroy account_reach))(functions guestAst)=true/\ Qav.excludes_site Yll(no_destroy account_reach)(writer_body create_rest)=true/\ forallb(Qav.YaG other_commit(in_list account_reach))(functions guestAst)=true/\ Qav.excludes_site other_commit(in_list account_reach)(writer_body create_rest)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example create_body:Yh guestFn_create_ether=writer_body create_rest.
Proof. reflexivity. Qed.
Definition code_rest:prog 64:=Seq(Store(field 48)(Var Local(strlit "h")))(Seq writer_commit finish).
Example code_through:forallb(YtM[strlit "modify_state_commit"]Yll(no_destroy account_reach))(functions guestAst)=true/\ Qav.excludes_site Yll(no_destroy account_reach)(writer_body code_rest)=true/\ forallb(Qav.YaG other_commit(in_list account_reach))(functions guestAst)=true/\ Qav.excludes_site other_commit(in_list account_reach)(writer_body code_rest)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition cleared_rest:prog 64:=Seq(Store(field 0)(Const(n2w 0)))(Seq(Store(field 48)(Var Global(strlit "empty_code_hash")))(Seq writer_commit finish)).
Example cleared_through:forallb(YtM[strlit "modify_state_commit"]Yll(no_destroy account_reach))(functions guestAst)=true/\ Qav.excludes_site Yll(no_destroy account_reach)(writer_body cleared_rest)=true/\ forallb(Qav.YaG other_commit(in_list account_reach))(functions guestAst)=true/\ Qav.excludes_site other_commit(in_list account_reach)(writer_body cleared_rest)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QdLM.
Module QdLN.
Import QcVR Qtk.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qbl1 QdU Qat QT QbO QJ Qab QmM Qpv QN.
Open Scope N_scope.
Import QlU Qau QJ QIH QJd QcK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QCK QIx Qjl.
Import SiteTracker QN Qcw.
Open Scope N_scope.
Import lemmas.
Import Qab.
Open Scope N_scope.
Import QdLF.
Local Abbreviation create_body:=(Yh guestFn_create_finish).
Local Abbreviation code_call:=(invokes(strlit "set_code")).
Import QdLG.
Local Abbreviation finish_code:=(Yh guestFn_finish_child).
  End QdLN.
Module QdLO.
Import Qtk.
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
Import extra.
Import alist.
Import Qt4 QbjT Qat QZ QT QU QvH QQ QJ Qab QmM QcWa QcTc QcQO QfL QY QN QJj Qbs QlU Qkf Qau.
Import words alignment.
Import QbLv Q6m QbLx QbB Qab QJj Qae QcQP QZ QT QU Qcw Qao QQ QJ QcQZ QcQO QY QN Qbs Qad QcWW QcWX QcWZ QcWb QcTc QfL Qat.
Import SourceAllocation.
Import SourceSemantics.
Import Qag Qcex QW5 Qbg QJd QIH QaV Qav Qra QbjT QdU QhM QIx Qjl QdLM QGn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Definition scratchStart:N:=2952790016.
  Local Abbreviation root:=(Yh guestFn_set_code).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation guard_step:=(If Y66 YIY panLang.Skip).
Local Abbreviation account_step:=(writer_body code_rest).
  Section Middle.
Context {F:Type}(s:state 64 F)(P:state 64 F->Prop)(tx ptr n hash:word 64).
Hypothesis M:mapped s.
Hypothesis Same:forall x y,mapped y ->Yl y=Yl x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,Yn x hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yy.
Hypothesis Transfer:forall x y hp top,mapped x ->table_heap_frame x y hp top -> (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall a,scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y.
Hypothesis Publish:forall x y v tab desc,reached Yjc s(Yh guestFn_jset)x ->Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->Yj x tx 48=Word tab ->P x ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->P y.
Lemma setter_middle u:FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Ya s(strlit "h")hash ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")n ->evaluate(guard_step,s)=(None,u) ->P s ->P u.
Proof.
intros Ts Hash Code Len Test Ps.
pose proof(reached_root Yjc s)as Root.
pose proof(reached_child _ _ _ _ _ _ Root(seq_left_run guard_step account_step s))as Guard.
destruct(Yq3 _ _ _ _ Test)as[(flag&V&NZ&Install)| ->];[|exact Ps].
assert(Site:reached Yjc s YIY s).
{ eapply reached_child;[exact Guard|];pose proof(branch_run Y66 YIY panLang.Skip s flag V)as B.
destruct(bool_decide(flag=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|exact B]. }
destruct(Heap s Ps)as(hp&H&Al&Max).
destruct(Yfqb s u hp tx hash ptr n M H Max Ts Hash Code Len Install)as(x&fin&v&tab&Visit&T&K&Val&Slot&Fm&G&Ev&Back&Hi).
assert(HS:w2n Yy<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
apply(Same fin u(YI _ _ _ _ Test M)Back).
exact(Publish x fin v tab hp(reached_trans _ _ _ _ _ _ Site Visit)T K Val Slot(Transfer s x _ _ M Fm G(fun a0 A0=>Hi a0 ltac:(change(scratchStart<=w2n a0)in A0;lia))Ps)Ev).
Qed.
End Middle.
  Definition updates_mark(p:prog 64):bool:=Ylo p Yjc.
Definition code_reach:=Eval vm_compute in Yob root.
Example updates_shape:Yjc=Seq guard_step account_step.
Proof. reflexivity. Qed.
Example code_cut_checked:forallb(cut_entry updates_mark Yll(cut_before code_reach))(functions guestAst)=true/\ Yft updates_mark Yll(cut_before code_reach)root=true/\ Yft updates_mark Yll(cut_before code_reach)(Yh guestFn_destroy_storage)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example code_selected:YeI updates_mark root=[Yjc;Yjc].
Proof. vm_compute;reflexivity. Qed.
Example updates_separate:forallb(YaG updates_mark(in_list code_reach))(functions guestAst)=true/\ forallb(fun f=>membc f code_reach)(Qch.callees root)=true/\ forallb(fun g=>forallb(fun f=>membc f code_reach)(Qch.callees(Qch.bodyof g)))code_reach=true/\ forallb(separated updates_mark(in_list code_reach))(Qch.subs root)=true/\ forallb(fun g=>forallb(separated updates_mark(in_list code_reach))(Qch.subs(Qch.bodyof g)))code_reach=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example updates_marked:updates_mark Yjc=true.
Proof. vm_compute;reflexivity. Qed.
Example YkTW:forallb(YaG Yll(cut_before code_reach))(functions guestAst)=true/\excludes_site Yll(cut_before code_reach)guard_step=true.
Proof. vm_compute;split;reflexivity. Qed.
Example code_hash_checked:forallb(fun d=>negb(cut_before code_reach(fst d))||keeps_key(strlit "empty_code_hash")(cut_before code_reach)(fst(snd(snd d))))(functions guestAst)=true/\keeps_key(strlit "empty_code_hash")(cut_before code_reach)guard_step=true.
Proof. vm_compute;split;reflexivity. Qed.
Example route_marks:Yll(Seq guard_step account_step)=false/\Yll(Yh guestFn_destroy_storage)=true.
Proof. vm_compute;split;reflexivity. Qed.
Section TrackCache.
Context(cacheTag:Ygv).
End TrackCache.
End QdLO.
Module QdLP.
Import Qtk.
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
Import extra.
Import alist.
Import Qt4 QbjT Qat QT QvH QJ Qab QmM QcWa QcTc QcQO QfL QN QJj Qbs QlU Qkf Qau.
Import words alignment.
Import QbLv Q6m QrP QbLx Qaf Qab QJj QcQP Qay QT Qcw Qao QJ QcQO QN Qbs QcWW QcWX QcWZ QcWb QcTc QfL Qat.
Import SourceAllocation.
Import SourceSemantics.
Import Qag QW5 QJd QIH Qav Qra QbjT QdU QcK QIx Qjl QdLM Qtk Qat QT QJ QfL Qud QN Qbs QlU Qkf Qau.
Import Qbgj QjP SiteTracker Qaq Qcw Qao QcTc.
Import QCK QdLF QdLG QdLN QdLO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Definition scratchStart:N:=2952790016.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation finish_code:=(Yh guestFn_finish_child).
Local Abbreviation create_body:=(Yh guestFn_create_finish).
Local Abbreviation setter:=(Yh guestFn_set_code).
Local Abbreviation code_call:=(invokes(strlit "set_code")).
    Example hash_name_kept:forallb(fun d=>negb(in_list code_reach(fst d))||keeps_key(strlit "empty_code_hash")(in_list code_reach)(fst(snd(snd d))))(functions guestAst)=true/\keeps_key(strlit "empty_code_hash")(in_list code_reach)setter=true.
Proof. vm_compute;split;reflexivity. Qed.
Example updates_inside:excludes_site updates_mark(in_list code_reach)(If Y66 YIY panLang.Skip)=true/\excludes_site updates_mark(in_list code_reach)(writer_body code_rest)=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition after_alloc:prog 64:=match setter with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition after_hash:prog 64:=match after_alloc with Seq _ b=>b|_=>panLang.Skip end.
Example updates_later:updates_mark setter=false/\updates_mark after_alloc=false/\updates_mark after_hash=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma setter_shaped {F}(e u:state 64 F):code e=Yi ->FLOOKUP(locals e)(strlit "amount")=None -> (forall v,FLOOKUP(globals e)(strlit "empty_code_hash")=Some v ->shape_of v=One) ->reached setter e Yjc u ->amount_shaped u.
Proof.
intros C NoAmount Hash R.
pose proof(Yaj _ _(proj1 hash_name_kept)setter e _ u C(proj2 hash_name_kept)R)as(_&Keep).
destruct(step_call _ _ _ _ _ e updates_mark _ u(proj1 updates_later)updates_marked R)as[(b&ls&rt&En&In)|(b&ls&rt&hv&m&En&Run&Sh&_&R1)].
{ exfalso;refine(outside_run updates_mark(in_list code_reach)(proj1 updates_separate)b _ _ _ _ _ updates_marked In);[exact C|].
refine(YeL _ _(proj1 updates_separate)e _ _ _ _ _ C En _);vm_compute;reflexivity. }
pose proof(run_code _ _ _ _ Run C)as Cm.
destruct(down_seq updates_mark _(proj1 updates_separate)_ _ _ _ u R1 ltac:(exact Cm)(proj1(proj2 updates_later))updates_marked ltac:(vm_compute;reflexivity))as(m2&Hashed&R2&_).
assert(C2:code m2=Yi)by(exact(run_code _ _ _ _ Hashed Cm)).
destruct(down_call updates_mark _(proj1 updates_separate)_ _ _ _ _ _ _ u R2 C2(proj2(proj2 updates_later))updates_marked ltac:(vm_compute;reflexivity))as(ev&m3&R3&C3&_).
match type of R3 with reached _ ?st _ _=>assert(u=st)as Same end.
{ destruct(reached_step _ _ _ _ R3)as[[_ E]|(p1&s1&E&Later)];[exact E|exfalso].
change(child_run(Seq(If Y66 YIY panLang.Skip)(writer_body code_rest))(set_var(strlit "eq")ev(set_locals(locals m2)m3))p1 s1)in E.
inversion E;subst.
- refine(outside_run updates_mark(in_list code_reach)(proj1 updates_separate)_ _ _ _ _(proj1 updates_inside)updates_marked Later);exact C3.
- match goal with H:evaluate(_,_)=(None,s1) |-_=>pose proof(run_code _ _ _ _ H C3)as C4 end.
exact(outside_run updates_mark(in_list code_reach)(proj1 updates_separate)_ _ _ _ C4(proj2 updates_inside)updates_marked Later). }
assert(L1:FLOOKUP(locals m2)(strlit "amount")=None/\FLOOKUP(locals m2)(strlit "h")=Some hv).
{ match type of Hashed with evaluate(?q,?st)=_=>pose proof(Ymr(strlit "amount")q eq_refl _ _ _ Hashed Logic.I)as A1;pose proof(Ymr(strlit "h")q eq_refl _ _ _ Hashed Logic.I)as A2 end.
rewrite A1,A2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact NoAmount|reflexivity]. }
split;[|split].
- intros v V;rewrite Same in V;cbn[set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(FLOOKUP(locals m2)(strlit "amount")=Some v)in V;rewrite(proj1 L1)in V;discriminate V.
- intros v V;rewrite Same in V;cbn[set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(FLOOKUP(locals m2)(strlit "h")=Some v)in V;rewrite(proj2 L1)in V;injection V as<-;exact Sh.
- intros v V;rewrite Keep in V;exact(Hash v V).
Qed.
  Definition setter_mark(p:prog 64):bool:=Ylo p setter.
Definition no_setter f:=in_list finish_family f&&negb(bool_decide(f=strlit "create_finish")||bool_decide(f=strlit "set_code")).
Lemma excluded_inside {F} mark allow root(h:state 64 F)c x:forallb(YaG mark allow)(functions guestAst)=true ->code h=Yi ->excludes_site mark allow root=true ->reached root h c x ->excludes_site mark allow c=true.
Proof.
intros Table C Ok At;induction At as[|p s q u At IH Edge];[exact Ok|exact(YBS mark allow Table p s q u(YJ _ _ C _ _ At)Edge IH)].
Qed.
Lemma call_allowed mark allow c f args:excludes_site mark allow c=true ->YN c f args ->allow f=true.
Proof.
destruct c;cbn[YN excludes_site];try contradiction;intros Ok[<- _];apply andb_true_iff in Ok as[_ Ok].
- destruct o as[[? [[? [? ?]]|]]|];try exact Ok;apply andb_true_iff in Ok;exact(proj1 Ok).
- apply andb_true_iff in Ok;exact(proj1 Ok).
Qed.
Section TrackCache.
Context(cacheTag:Ygv).
End TrackCache.
End QdLP.
Module QdLQ.
Import Qtk.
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
Import extra.
Import alist.
Import Qt4 Qat QT QvH QJ Qab QmM QcWa QcTc QfL QN Qbs QlU Qkf Qau.
Import words alignment.
Import Qab QcQP QT Qcw Qao QJ QN QG Qbs QcWW QcWX QcWZ QcWb QcTc QfL Qat.
Import SourceAllocation.
Import SourceSemantics.
Import QJd QIH QdU QcK QIx Qjl Qtk Qat QT QJ QfL Qud QN Qbs QlU Qkf Qau.
Import Qbgj QjP SiteTracker Qcw Qao QcTc.
Import QCK QdLF QdLG QdLN QdLO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Definition scratchStart:N:=2952790016.
Import Qyp QbK QdLP.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation finish_code:=(Yh guestFn_finish_child).
  Lemma code_hash_word input ctxt s0 k p(s:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)p s ->forall v,FLOOKUP(globals s)(strlit "empty_code_hash")=Some v ->shape_of v=One.
Proof.
intros D R v V.
destruct(YrK _ _ _ _(strlit "empty_code_hash")R(YZA input ctxt s0 k D _ ltac:(right;left;reflexivity)))as(w&W).
rewrite W in V;injection V as<-;reflexivity.
Qed.
Section TrackCache.
Context(cacheTag:Ygv).
End TrackCache.
End QdLQ.
Module QdLR.
Import Qtk Qda.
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
Import extra.
Import alist.
Import QaC QfR Qct QLn QbjB Qb3 Qt4 QbgK QbjT QbgL Qat QT QU QvH QaE Qcm QQ Qac QJ Qab QmM QEP QcWa QcTc QcQO QfL QjQ QY QaL QN Qar QJj Qbs Qcu QlU Qkf Qau.
Import words alignment.
Import QbLv Q6m QrP QbLx Qaf Qab Qbl QJj Qae Qda QcQP Qb3 QgW Qay Qdw Qac QaC Qct QT QU Qcw Qan Qao QQ QJ Q28 QcQZ QcQO QY QaL QN Qar QG Qbs Qcu Qad QcWV QcWW QcWX QcWZ QcWb QcTc QfL QFh Qat Qb0 Qai QaE.
Import SourceAllocation.
Import SourceSemantics.
Import Qah Qag Qbg QJd QIH QaV Qav Qra QbjT Qa8 QTX Qdm QdU QcK QhM QIx Qjl QdLM QGn Qtk Qda Qb3 Qat QT QU QaE QQ QJ QEP QfL Qud QN Qbs Qcu Qad QlU Qkf Qau.
Import Qbgj QbjB QjP SiteTracker Qcw Qao QcTc.
Import QCK QdLF QdLG QdLO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qrn Qao QDn Qcm QQ Q61 Qaf QJ Qab Qbl QN QJj Qae Qad.
Import lemmas.
Import extra.
Import Qtk Qda.
Import asm.
Import alignment.
Import alist.
Import QaC Qct QLn QbjA Qc0b Qt4 QeY QbgL Qat QT QU Qlf QvH QaE Qcm QQ Qac Qog QJ Qab Qyr QfL QbN4 Qvm QaL QN Qar QJj Qae Qcu Qad QlU Qkf Qau QdLP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Definition scratchStart:N:=2952790016.
  Local Abbreviation setter:=(Yh guestFn_set_code).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma code_prefix {F}(s en:state 64 F):mapped s ->reached setter s Yjc en ->exists ab als art hv z u mb mls mrt mv mid,QJ.entry_call s(strlit "alloc")[panLang.Const(n2w 32)]ab als art/\evaluate(ab,set_locals als(dec_clock s))=(Some(panSem.Return hv),z) /\ evaluate(panLang.Call(Some(None,None))(strlit "keccak256")[Var Local(strlit "code");Var Local(strlit "code_len");Var Local(strlit "h")],set_var(strlit "h")hv(set_locals(locals s)z))=(None,u) /\ QJ.entry_call u(strlit "memeq")[Var Local(strlit "h");Var Global(strlit "empty_code_hash");panLang.Const(n2w 32)]mb mls mrt/\ evaluate(mb,set_locals mls(dec_clock u))=(Some(panSem.Return mv),mid) /\ en=set_var(strlit "eq")mv(set_locals(locals u)mid) /\ reached setter s(after_alloc)(set_var(strlit "h")hv(set_locals(locals s)z)) /\reached setter s after_hash u.
Proof.
intros M R;pose proof(proj1 M)as C.
destruct(step_call _ _ _ _ _ s updates_mark _ en(proj1 updates_later)updates_marked R)as[(b&ls&rt&En&In)|(b&ls&rt&hv&z&En&Al&Sh&Sr&R1)].
{ exfalso;refine(outside_run updates_mark(in_list code_reach)(proj1 updates_separate)b _ _ _ _ _ updates_marked In);[exact C|].
refine(YeL _ _(proj1 updates_separate)s _ _ _ _ _ C En _);vm_compute;reflexivity. }
pose proof(reached_child _ _ _ _ _ _(reached_root setter s)(continuation_run _ _ _ _ _ _ _ _ _ _ _ En Al Sh Sr))as T1.
pose proof(run_code _ _ _ _ Al C)as Cm.
destruct(down_seq updates_mark _(proj1 updates_separate)_ _ _ _ en R1 ltac:(exact Cm)(proj1(proj2 updates_later))updates_marked ltac:(vm_compute;reflexivity))as(u&Hashed&R2&_).
pose proof(reached_child _ _ _ _ _ _ T1(seq_right_run _ _ _ u Hashed))as T2.
assert(C2:code u=Yi)by(exact(run_code _ _ _ _ Hashed Cm)).
destruct(step_call _ _ _ _ _ u updates_mark _ en(proj2(proj2 updates_later))updates_marked R2)as[(b2&ls2&rt2&En2&In)|(b2&ls2&rt2&mv&mid&En2&Eq&_&_&R3)].
{ exfalso;refine(outside_run updates_mark(in_list code_reach)(proj1 updates_separate)b2 _ _ _ _ _ updates_marked In);[exact C2|].
refine(YeL _ _(proj1 updates_separate)u _ _ _ _ _ C2 En2 _);vm_compute;reflexivity. }
assert(C3:code mid=Yi)by(exact(run_code _ _ _ _ Eq C2)).
exists b,ls,rt,hv,z,u,b2,ls2,rt2,mv,mid.
split;[exact En|split;[exact Al|split;[exact Hashed|split;[exact En2|split;[exact Eq|split;[|split;[exact T1|exact T2]]]]]]].
destruct(reached_step _ _ _ _ R3)as[[_ E]|(p1&s1&E&Later)];[exact E|exfalso].
change(child_run(Seq(If Y66 YIY panLang.Skip)(writer_body code_rest))(set_var(strlit "eq")mv(set_locals(locals u)mid))p1 s1)in E.
inversion E;subst.
- refine(outside_run updates_mark(in_list code_reach)(proj1 updates_separate)_ _ _ _ _(proj1 updates_inside)updates_marked Later);exact C3.
- match goal with H:evaluate(_,_)=(None,s1) |-_=>pose proof(run_code _ _ _ _ H C3)as C4 end.
exact(outside_run updates_mark(in_list code_reach)(proj1 updates_separate)_ _ _ _ C4(proj2 updates_inside)updates_marked Later).
Qed.
Theorem hash_at_updates {F}(s en:state 64 F)hp n st pad frontier:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "code_len")n ->Yb5 s st pad frontier ->reached setter s Yjc en ->Ya en(strlit "h")hp/\Ya en(strlit "code_len")n/\ (forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\ Yn en(Yac hp(n2w 32)) /\w2n hp+32<=w2n(Yac hp(n2w 32))<=w2n Yy/\ globals en=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w 32))) /\ memaddrs en=memaddrs s/\be en=be s/\ (forall a,w2n frontier<=w2n a ->(w2n a+8<=w2n hp \/w2n hp+32<=w2n a) ->memory en a=memory s a).
Proof.
intros M Ptr Fit Len Scratch Run.
destruct(code_prefix s en M Run)as(body&ls&rt&val&z&u&mb&mls&mrt&mv&mid&En&Al&Hash&En2&Eq&Same&At&Visit).
destruct En as(vs&Args&Look&_).
change(Some[ValWord(n2w 32)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?en0)=_=>destruct(YdU en0 z(n2w 32)val(proj1 M)eq_refl Al)as(p&P&Grow&Limit& -> &Mem&G)end.
change(Yn s p)in P;unfold Yn in Ptr,P;rewrite Ptr in P;injection P as<-.
specialize(Grow Fit);change(w2n hp+32<=w2n(Yac hp(n2w 32)))in Grow.
lazymatch type of Hash with evaluate(_,?x)=_=>set(c:=x)in*end.
assert(D:Ya c(strlit "h")hp)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nc:Ya c(strlit "code_len")n)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
assert(Scr:Yb5 c st pad frontier).
{ destruct Scratch as(St&Pd&Rest);unfold Yb5;unfold c;cbn[set_var set_locals globals];rewrite G;cbn[set_locals dec_clock globals];rewrite !FLOOKUP_UPDATE;exact(conj St(conj Pd Rest)). }
pose proof(evaluate_invariants _ _ _ _ Al)as(Dz&_&Bz&_).
destruct(Ydi c u None _ _ Hash)as(hbody&hls&hsh&hval&hfin&Hen&Hrun&Hframe&Names).
change(locals u=locals c)in Names.
pose proof(YJ _ _(proj1 M)_ _ Visit)as Cu.
destruct En2 as(vs2&_&L&_);rewrite Cu in L.
pose proof(YPi(strlit "memeq")eq_refl vs2 mb mls mrt L(set_locals mls(dec_clock u))mid _ Cu Eq)as Obs.
rewrite Same;lazymatch goal with|-Ya ?x _ _/\_=>set(e1:=x)in*end.
assert(V:forall k w,k<>strlit "eq" ->Ya c k w ->Ya e1 k w).
{ intros k w Ne H;unfold e1,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names;exact H]. }
pose proof(evaluate_invariants _ _ _ _ Eq)as(Dm&_&Bm&_).
assert(Gu:globals u=globals c)by(exact(YfO9 c u _ _(YJ _ _(proj1 M)_ _ At)Hash)).
pose proof(evaluate_invariants _ _ _ _ Hash)as(Du&_&Bu&_).
assert(Ge:globals e1=globals u)by exact(f_equal snd Obs).
split;[exact(V(strlit "h")hp ltac:(discriminate)D)|split;[exact(V(strlit "code_len")n ltac:(discriminate)Nc)|]].
split.
- intros k Neh Nee;unfold e1;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names].
unfold c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- split.
{ unfold Yn;rewrite Ge,Gu;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yac hp(n2w 32))));rewrite G,FLOOKUP_UPDATE;reflexivity. }
split;[lia|split].
+rewrite Ge,Gu;exact G.
+split;[exact(eq_trans Dm(eq_trans Du Dz))|split;[exact(eq_trans Bm(eq_trans Bu Bz))|]].
intros a Low Old;rewrite(f_equal(fun m=>m a)(f_equal fst Obs):memory e1 a=memory u a).
transitivity(memory c a);[|exact(f_equal(fun m=>m a)Mem)].
destruct Scr as(St&Pad&Ast&Ap&Sp&Pf).
eapply(Yfqf c u(Var Local(strlit "code")) (Var Local(strlit "code_len")) (Var Local(strlit "h"))st pad hp n a(YJ _ _(proj1 M)_ _ At)St Pad D Nc Ast Ap);try exact Hash;try lia.
pose proof(w2n_lt Yy);lia.
Qed.
Local Abbreviation guard_step:=(If Y66 YIY panLang.Skip).
Local Abbreviation account_step:=(writer_body code_rest).
Local Abbreviation root:=(Yh guestFn_set_code).
Section TrackCache.
Context(cacheTag:Ygv).
Lemma hash_bundle_any(s en:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first ws0 kb X ptr len key st pad frontier:let builder:=BuilderKeyBuffer buf in let Tables:=fun u:state 64 HostMemory.HostMemory=>Yam u bs pl rows n bo arr tx log builder msg fence first in w2n frontier<=w2n ws0 ->w2n ws0<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ydh cacheTag s bs pl rows n bo arr tx log buf msg fence first ws0 kb X ->mapped s ->Tables s ->Yaw s ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb5 s st pad frontier ->w2n frontier<=w2n bs ->reached setter s Yjc en ->exists hp,account_snapshot s en bs tx/\ Ydh cacheTag en bs pl rows n bo arr tx log buf msg fence first ws0 kb X/\ mapped en/\Tables en/\Yaw en/\ Ya en(strlit "h")hp/\Ya en(strlit "code_len")len/\ Ya en(strlit "code")ptr/\Ya en(strlit "addr")key/\ (forall a,YcJ hp 32 a ->YA hp 32 a) /\ YgpI s en bs tx msg fence first hp/\YfV s en tx msg/\YrN s en bs tx msg/\ YkO s en/\YFz s en bs tx msg fence first.
Proof.
intros builder Tables Low0 Ws BL LT Seed M R Links Code Len Addr Scratch Low Run.
pose proof R as(hp&os&fs&ws&H&Al&Cap&BT&TF&FM&MF&FH&_).
pose proof Run as Visit.
destruct(hash_at_updates s en hp len st pad frontier M H Cap Len Scratch Run)as(Hash&Narg&Loc&Top&Span&Gl&D&B&W).
set(next:=Yac hp(n2w 32))in*.
assert(Align:aligned 3 next)by exact(Yl7 _ _).
assert(Above:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)by(intros a L U;apply W;[lia|now left]).
assert(Bs:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Ts:FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
pose proof(YfuB s en bs pl rows n bo arr tx log builder msg fence first hp next R H Top Align ltac:(lia)Bs Ts D B Above)as Re.
pose proof(YOt s en bs tx msg fence first hp next(YS bs pl rows n bo arr tx log builder fence first)hp 0(w2n bs)R H Top ltac:(lia)ltac:(left;lia) (or_intror eq_refl)Bs Ts D B(N.le_refl _) (or_intror(YkT bs pl rows n bo arr tx log builder fence first)) (fun a L U _=>Above a L U)Links)as Le.
destruct(YgpJ s en bs pl rows n bo arr tx log builder msg fence first hp next R Re H Top Align Span Gl D B Above)as(P&C&Ext).
exists hp;split.
{ refine(YiQn cacheTag bs pl rows n bo arr tx log buf msg fence first ws0 kb X s en hp Seed H D B _).
intros a A U;apply W;[lia|now left]. }
split.
{ destruct Seed as(Rx&item&address&L& (Placed&Prefix) &Gaps&Loc0&High&Rows&Saved).
split;[exact(Yet en bs tx msg fence first X _(P X Rx)(fun b k I=>or_introl I))|].
exists item,address,L;refine(conj _(conj Gaps(conj Loc0(conj High(conj _ Saved))))).
- refine(YiWo s en ws0 item kb bs pl rows n bo arr tx log builder msg fence first hp next Ws Placed Prefix H Top Align ltac:(lia)_ D B _).
+intros k Ne;rewrite Gl,FLOOKUP_UPDATE;destruct(decide _);congruence.
+intros a A U;apply W;[lia|now left].
- exact(YhLi s en bs pl rows n bo arr tx log buf address msg fence first(Yrz tx cacheTag)hp next L BL LT H Align ltac:(lia)Gl D B Above Rows). }
refine(conj(path_mapped _ _ _ _ M Visit)(conj Re(conj Le(conj Hash(conj Narg(conj _(conj _(conj _(conj P(conj C(conj Ext(conj _(YgiU s en bs tx msg fence first hp H Above))))))))))))).
- unfold Ya;rewrite Loc by discriminate;exact Code.
- unfold Ya;rewrite Loc by discriminate;exact Addr.
- intros x(j&Jj& ->);unfold YA.
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt Yy);lia).
rewrite(Yov hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
- split;[intros a High;apply W;[lia|right;lia]|split].
+intros k I;rewrite Gl;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite FLOOKUP_UPDATE;reflexivity.
+split;[exact D|intros low(p&Ptr&Bound)].
exists next;split;[exact Top|rewrite(Yde s hp p H Ptr)in Bound;lia].
Qed.
Theorem set_code_destroys_any input ctxt s0 k d lower(x:S)hp len key bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in base_addr start=n2w 2701131776 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YeB d ->reached YeB d root x ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya5 start ws ->YbC x log ->Yci x bs tx msg fence first key ->Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->Ya x(strlit "addr")key ->Yaw x ->late_run lower root x ->Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X -> (forall u,reached root x Yjc u ->amount_shaped u) ->cheap_destroys root x.
Proof.
intros D start Base U P Rd Rx0 Before After Work Jx Made Code Len Addr Links LateX Seed Shaped e At.
pose proof(reached_trans _ _ _ _ _ _ Rd Rx0)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mx.
pose proof Seed as(_&item&address&L& (Placed&Cache) &_&_&_& (_& (_&_&_&_&_&Rx&_) &_) &_).
destruct(Ylq x ws bs item(proj1 Cache)Placed)as(Wbase&Span).
set(builder:=BuilderKeyBuffer buf).
pose proof Rx as(_&_&_&_&_&_&_&BL&_&_&_&_&Bs&Ts&_).
assert(Low:w2n YG<=w2n bs)by(pose proof(proj1 Work);lia).
pose proof(proj2(YiWi input ctxt s0 k x root x bs tx log D Root(reached_root _ _)Bs Ts(proj1 Jx)BL))as Gap.
assert(KeyRoom:w2n(YD bs)+59<=w2n tx)by lia.
  destruct code_cut_checked as(Closed&Init&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 Mx)Init Bad At)as(q&st&Q&There&From).
pose proof(Yc3 updates_mark _ _ _ _(proj1 Mx)There Q)as In;rewrite code_selected in In;assert(q=Yjc)as ->by(destruct In as[<-|[<-|[]]];reflexivity);clear In.
rename st into en;rename There into Visit.
destruct(hash_bundle_any x en bs pl rows n bo arr tx log buf msg fence first ws kb X hp len key _ _ _(proj1 Work)ltac:(lia)Before After Seed Mx Rx Links Code Len Addr(Yfqk start x M Base Root)Low Visit)as(hash&Snap&Held&Me&Ge&Le&Hash&Narg&Ptr&Key&Words&Own&C&Ext&High&Preserved).
assert(Initial:YiIG bs tx msg fence first x en hash).
{ split;[|exact Own].
refine(conj Le(conj(YMS x en High)(conj _(conj Preserved C)))).
intros owns T;exact(YdZ en bs tx msg fence first _ owns(fun b len I=>or_introl I)(Own owns T)). }
assert(TsE:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ destruct(Ge)as(_&_&_&_&_&_&_&_&_&_&_&_&_&T&_);exact T. }
pose(Hold:=fun u:S=>Ydh cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb X).
pose(I:=fun u:S=>YiIG bs tx msg fence first x u hash/\Hold u).
assert(Current:forall u,I u ->Yam u bs pl rows n bo arr tx log builder msg fence first).
{ intros u(((_&_&Pu&_) &_) &_);exact(Pu(YS bs pl rows n bo arr tx log builder fence first)Rx). }
pose proof(late_reached _ _ _ _ _ LateX Visit)as LateE.
rewrite updates_shape in From.
destruct(step_seq _ _ _ Yll(Yh guestFn_destroy_storage)e(proj1 route_marks)(proj2 route_marks)From)as[Inside|(u&Test&Rest)].
{ exfalso;pose proof(YaS _ _(proj1 YkTW)_ _ _ _(proj1 Me)(proj2 YkTW)Inside)as Z;vm_compute in Z;discriminate Z. }
assert(Middle:reached Yjc en account_step u)by(exact(reached_child _ _ _ _ _ _(reached_root Yjc en)(seq_right_run guard_step account_step en u Test))).
assert(Iu:I u).
{ refine(setter_middle en I tx hp len hash Me _ _ _ _ u TsE Hash Ptr Narg Test(conj Initial Held)).
- intros a b My E(Px&Hx);split;[|exact(pinned_frame cacheTag a b bs pl rows n bo arr tx log buf msg fence first ws kb X Before After E Hx)];pose proof Px as((L0&_) &_).
apply(YiIH bs tx msg fence first x a b hash Px).
refine(conj(Ycb a b E L0)(conj(YMS a b(Ynk a b E)) (conj(Ya3 a b _ _ _ _ _ E)(conj _(YgP a b _ _ E))))).
intros owns Rt b0 size O Lb a0 W;exact(f_equal(fun z:S=>memory z a0)E).
- intros a Pa;destruct(Current a Pa)as(h&_&_&_&H&A&Cap&_);exists h;auto.
- intros a b p top Ma Frame Keys Keep Pa.
pose proof(Current a Pa)as Ra.
destruct Pa as(Px&Hx);split;[|exact(YiQp cacheTag a b bs pl rows n bo arr tx log buf msg fence first ws kb X p top Before After Frame Keys Hx)].
apply(YiIH bs tx msg fence first x a b hash Px).
destruct(YgpK a b bs pl rows n bo arr tx log builder msg fence first p top Frame Ra)as(P0&Rec&Rep).
refine(conj(Yut a b bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)p top Ra Frame(proj1(proj1 Px)))(conj _(conj P0(conj _ Rec)))).
+apply YMS.
destruct Frame as[H T Al Span0 _ _ D0 _ _].
split;[exact Keep|split].
*intros k0 J;apply Keys;destruct J as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
*split;[exact D0|intros low(q&Q0&Bound)].
exists top;split;[exact T|rewrite(Yde a p q H Q0)in Bound;lia].
+apply(YgiU a b bs tx msg fence first p(table_heap_before _ _ _ _ Frame)).
intros a0 _;exact(table_older_words _ _ _ _ Frame a0).
- intros a b v tab desc Hit T K V Slot(Px&Hx)Body.
pose proof(reached_trans _ _ _ _ _ _ Visit Hit)as Site.
pose proof Px as((La&_) &HashA).
assert(Ja:YbC a log)by exact(Ymv root x _ a log(proj1 Mx)ltac:(split;reflexivity)Site Jx).
destruct(YiWl cacheTag start x a b bs pl rows n bo arr tx log buf msg fence first tab hash desc v ws kb X M(reached_trans _ _ _ _ _ _ Root Site)Rx La HashA Words Before After Ja Slot T K V Body Hx)as(E&Hy&_).
exact(conj(YiIH bs tx msg fence first x a b hash Px E)Hy). }
pose proof(reached_trans _ _ _ _ _ _ Visit Middle)as Site.
pose proof(Current u Iu)as Ru.
destruct Iu as(((Lu&_&Pu&_) &_) &Hu).
pose proof(path_mapped _ _ _ _ Mx Site)as Mu.
pose proof(Yvx u bs pl rows n bo arr tx log builder msg fence first Ru Lu KeyRoom)as Ix.
pose proof Ru as(_&_&_&_&_&_&_&_&_&_&_&_&BsU&TsU&_).
destruct(Lu bs tx BsU TsU)as(F&Fields&_).
assert(New:Ybw u bs pl rows n bo arr tx log builder msg fence first)by(exact(conj Ru(conj(proj2(proj2 Ix))(conj F Fields)))).
assert(Ku:Ycv bs tx msg fence first u key)by(right;exact(Ycf x u bs tx msg fence first key Pu Made)).
assert(Ju:YbC u log)by exact(Ymv root x _ u log(proj1 Mx)ltac:(split;reflexivity)Site Jx).
assert(Loc:Ya u(strlit "addr")key).
{ unfold Ya;rewrite(Ymr(strlit "addr")guard_step eq_refl _ _ _ Test Logic.I);exact Key. }
assert(Au:amount_shaped u).
{ destruct(Shaped en Visit)as(A1&A2&A3).
split;[|split];intros v V.
- rewrite(Ymr(strlit "amount")guard_step eq_refl _ _ _ Test Logic.I)in V;exact(A1 v V).
- rewrite(Ymr(strlit "h")guard_step eq_refl _ _ _ Test Logic.I)in V;exact(A2 v V).
- rewrite(Yap(strlit "empty_code_hash")(cut_before code_reach)(proj1 code_hash_checked)(guard_step,en)(proj1 Me)(proj2 code_hash_checked)_ _ Test)in V;exact(A3 v V). }
exact(attempt_writer_destroys cacheTag code_rest account_reach(fun _=>true)hash_tail(proj1 code_through)(proj1(proj2 code_through))(proj1(proj2(proj2 code_through)))(proj2(proj2(proj2 code_through)))X ws kb input ctxt s0 k d u key lower bs pl rows n bo arr tx log buf msg fence first D Rd(reached_trans _ _ _ _ _ _ Rx0 Site)U P Mu Au New Loc Ku(proj1 Ju)Low(late_reached _ _ _ _ _ LateX Site)Hu e Rest).
Qed.
End TrackCache.
End QdLR.
Module QdLS.
Import QcVR Qtk.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qbl1 QdU Qat QT QU QbO QJ Qab QmM Qpv QY QN Qay.
Open Scope N_scope.
Import QlU Qau QJ QIH QJd QcK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QCK QIx Qjl.
Import SiteTracker QN Qcw.
Open Scope N_scope.
Import lemmas.
Import QZ QU Qab.
Open Scope N_scope.
Import QdLF QdLG.
Local Abbreviation create_body:=(Yh guestFn_create_finish).
Local Abbreviation code_call:=(invokes(strlit "set_code")).
Local Abbreviation finish_code:=(Yh guestFn_finish_child).
Local Abbreviation setter:=(Yh guestFn_set_code).
  Local Ltac settle B H:=match type of H with context[if negb ?b then _ else _]=>let E:=fresh in assert(E:negb b=true)by exact B;rewrite E in H;clear E end.
Local Ltac settle_no B H:=match type of H with context[if negb ?b then _ else _]=>let E:=fresh in assert(E:b=true)by exact B;rewrite E in H;cbn[negb]in H;clear E end.
Lemma kind_route_any {F}(s1:state 64 F)kind message child c u:code s1=Yi ->Ya s1(strlit "kind")kind ->Ya s1(strlit "msg")message ->Ya s1(strlit "child")child ->code_call c=true ->reached first_part s1 c u ->exists d,reached first_part s1 create_body d/\reached create_body d c u/\Yl d=Yl s1/\ Ya d(strlit "child")child/\Ya d(strlit "msg")message/\kind=n2w 2/\Yj s1 child 160=panSem.Word(n2w 0).
Proof.
intros C1 Hk Hm1 Hc1 Q L1.
pose proof no_create_checked as T.
destruct(down_if code_call _ _ _ _ c u eq_refl Q L1)as(w1&G1&I1&Y1&P12).
assert(B0:bool_decide((n2w 0:word 64)=n2w 0)=true)by(apply bool_decide_spec;reflexivity).
assert(One0:(n2w 1:word 64)<>n2w 0)by(intro E;apply(f_equal w2n)in E;vm_compute in E;discriminate E).
destruct(cmp_equal _ _ _ _ G1)as(k0&K0&W1).
change(FLOOKUP(locals s1)(strlit "kind")=Some(ValWord k0))in K0;unfold Ya in Hk;rewrite Hk in K0;injection K0 as<-.
assert(K1:kind=n2w 2/\w1=n2w 1).
{ destruct(bool_decide(kind=n2w 2))eqn:Z;[apply bool_decide_spec in Z;split;assumption|exfalso].
subst w1;settle_no B0 I1.
refine(outside_run code_call _ T _ s1 c u C1 _ Q I1);vm_compute;reflexivity. }
destruct K1 as(-> &K1).
subst w1.
assert(B1:negb(bool_decide((n2w 1:word 64)=n2w 0))=true)by(destruct(bool_decide _)eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]).
settle B1 I1;settle B1 P12.
destruct(down_dec code_call _ _ _ _ _ c u eq_refl Q I1)as(v12&_&R12&Y2&P13).
match type of R12 with reached _ ?st _ _=>set(s2:=st)in*end.
destruct(down_if code_call _ _ _ _ c u eq_refl Q R12)as(w2&G2&I2&Y3&P14).
destruct(cmp_equal _ _ _ _ G2)as(h0&H0&W2).
destruct(loaded_word _ _ child _ _ H0 ltac:(unfold s2;slot))as(h1&H1&Halt).
injection H1 as<-.
assert(C2:code s2=Yi)by exact C1.
assert(K2:h0=n2w 0/\w2=n2w 1).
{ destruct(bool_decide(h0=n2w 0))eqn:Z;[apply bool_decide_spec in Z;split;assumption|exfalso].
subst w2;settle_no B0 I2.
refine(outside_run code_call _ T _ s2 c u C2 _ Q I2);vm_compute;reflexivity. }
destruct K2 as(-> & ->).
settle B1 I2;settle B1 P14.
destruct(down_dec code_call _ _ _ _ _ c u eq_refl Q I2)as(v13&_&R13&Y4&P15).
match type of R13 with reached _ ?st _ _=>set(s3:=st)in*end.
assert(C3:code s3=Yi)by exact C1.
destruct(down_handled code_call _ T _ _ _ _ _ _ _ c u R13 C3 eq_refl Q ltac:(vm_compute;reflexivity))as(b&ls&rt&En&Hit&P16).
pose proof(Qch.entry_body _ _ _ _ _ _ C3 En)as Bd.
change(b=create_body)in Bd||(symmetry in Bd;change(b=create_body)in Bd);subst b.
assert(Ls:FLOOKUP ls(strlit "msg")=Some(ValWord message) /\FLOOKUP ls(strlit "child")=Some(ValWord child)).
{ destruct En as(vs&Args&Look&_).
assert(Hm:Ya s3(strlit "msg")message)by(unfold s3,s2;slot).
assert(Hc:Ya s3(strlit "child")child)by(unfold s3,s2;slot).
unfold Ya in Hm,Hc;cbn[extra.OPT_MMAP eval]in Args;rewrite Hm,Hc in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "create_finish")=Some([(strlit "msg",One);(strlit "child",One)],(create_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C3,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
split;reflexivity. }
exists(set_locals ls(dec_clock s3)).
split;[exact(reached_trans _ _ _ _ _ _ P12(reached_trans _ _ _ _ _ _ P13(reached_trans _ _ _ _ _ _ P14(reached_trans _ _ _ _ _ _ P15 P16))))|].
split;[exact Hit|split;[reflexivity|split;[exact(proj2 Ls)|split;[exact(proj1 Ls)|split;[reflexivity|exact Halt]]]]].
Qed.
End QdLS.
Module QdLT.
Import QcVR Qtk.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qbl1 QdU Qat QT QU QbO QJ Qab QmM Qpv QnN QY QN Qay.
Open Scope N_scope.
Import QlU Qau QJ QIH QJd QcK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QCK QIx Qjl.
Import SiteTracker QN Qcw.
Open Scope N_scope.
Import lemmas.
Import QZ QU Qab.
Open Scope N_scope.
Import QdLF QdLG QdLS.
Local Abbreviation create_body:=(Yh guestFn_create_finish).
Local Abbreviation code_call:=(invokes(strlit "set_code")).
Local Abbreviation finish_code:=(Yh guestFn_finish_child).
Local Abbreviation setter:=(Yh guestFn_set_code).
  Definition on_path {F}(en:state 64 F)c u p s:Prop:=reached p s c u/\reached finish_code en p s.
Lemma path_dec {F}(en:state 64 F)c u v sh e b s:code_call(Dec v sh e b)=false ->code_call c=true ->on_path en c u(Dec v sh e b)s ->exists val,eval s e=Some val/\on_path en c u b(set_var v val s).
Proof.
intros N Q(R&P);destruct(down_dec code_call _ _ _ _ s c u N Q R)as(val&E&R1&_&P1).
exists val;split;[exact E|split;[exact R1|exact(reached_trans _ _ _ _ _ _ P P1)]].
Qed.
Theorem finish_route_any {F}(en:state 64 F)rec child c u:code en=Yi ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->code_call c=true ->reached finish_code en c u ->exists d message,reached finish_code en create_body d/\reached create_body d c u/\Yl d=Yl en/\ Ya d(strlit "child")child/\Ya d(strlit "msg")message/\Yj en rec 16=panSem.Word(n2w 2) /\Yj en rec 40=panSem.Word message/\ Yj en child 160=panSem.Word(n2w 0).
Proof.
intros C Rec Ev Q R.
pose proof no_create_checked as T.
pose proof(conj R(reached_root finish_code en):on_path en c u finish_code en)as W0.
destruct(path_dec en c u _ _ _ _ en eq_refl Q W0)as(v1&E1&W1).
assert(v1=ValWord rec)by(change(FLOOKUP(globals en)(strlit "cur_cont")=Some v1)in E1;congruence);subst v1.
destruct(path_dec en c u _ _ _ _ _ eq_refl Q W1)as(v2&E2&W2).
assert(v2=ValWord child)by(change(FLOOKUP(globals en)(strlit "ev")=Some v2)in E2;congruence);subst v2.
clear W0 W1 E1 E2 R.
destruct(path_dec en c u _ _ _ _ _ eq_refl Q W2)as(v3&_&W3);clear W2.
destruct(path_dec en c u _ _ _ _ _ eq_refl Q W3)as(v4&E4&W4);clear W3.
destruct(loaded_word _ _ rec _ _ E4 ltac:(slot))as(kind& -> &Kind);clear E4.
destruct(path_dec en c u _ _ _ _ _ eq_refl Q W4)as(v5&E5&W5);clear W4.
destruct(loaded_word _ _ rec _ _ E5 ltac:(slot))as(message& -> &Msg);clear E5.
destruct(path_dec en c u _ _ _ _ _ eq_refl Q W5)as(v6&_&W6);clear W5.
destruct(path_dec en c u _ _ _ _ _ eq_refl Q W6)as(v7&_&W7);clear W6.
destruct(path_dec en c u _ _ _ _ _ eq_refl Q W7)as(v8&_&W8);clear W7.
destruct(path_dec en c u _ _ _ _ _ eq_refl Q W8)as(v9&_&W9);clear W8.
destruct(path_dec en c u _ _ _ _ _ eq_refl Q W9)as(v10&_&W10);clear W9.
destruct(path_dec en c u _ _ _ _ _ eq_refl Q W10)as(v11&_&W11);clear W10.
destruct W11 as(R11&Path).
match type of R11 with reached _ ?st _ _=>set(s1:=st)in*end.
assert(C1:code s1=Yi)by exact C.
pose proof(down_left code_call _ T _ _ _ c u R11 C1 eq_refl Q ltac:(vm_compute;reflexivity))as L1.
pose proof(reached_child _ _ _ _ _ _ Path(seq_left_run _ _ s1))as Path1.
destruct(kind_route_any s1 kind message child c u C1 ltac:(unfold s1;slot)ltac:(unfold s1;slot)ltac:(unfold s1;slot)Q L1)as(d&V&W&Eq&Hc&Hm& -> &Halt).
exists d,message;split;[exact(reached_trans _ _ _ _ _ _ Path1 V)|].
split;[exact W|split;[exact Eq|split;[exact Hc|split;[exact Hm|split;[exact Kind|split;[exact Msg|exact Halt]]]]]].
Qed.
End QdLT.
Module QdLU.
Import QcVR Qtk.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qbl1 QdU Qat QT QU QQ QbO QJ Qab QmM Qpv QN QG Qay Qaf.
Open Scope N_scope.
Import QlU Qau QJ QIH QJd QcK.
Open Scope N_scope.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qxk QT QU Qao QQ QQq QJ QN.
Import extra.
Import words.
Import Qc8 QT QqB QU Qd8 Qaa Qao QQ QQq Qli Qaf QJ Qab Qbl QN Qae Qbs Qad.
Import lemmas.
Import alignment.
Import asm.
Import alist.
Import Qxk Qbgj QT QJ Qae Qbs Qad QbjC QbjD Qav QCK QIx Qjl.
Import SiteTracker Qaq QQ QN Qcw QU Qab.
Import QdLF QdLG QdLH.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Definition scratchStart:N:=2952790016.
Local Abbreviation create_body:=(Yh guestFn_create_finish).
Local Abbreviation code_call:=(invokes(strlit "set_code")).
Local Abbreviation setter:=(Yh guestFn_set_code).
Local Definition deposit_copy_args:list(exp 64):=[Var Local(strlit "stored_code");Var Local(strlit "code");Var Local(strlit "n")].
Local Definition deposit_setcode_args:list(exp 64):=[panLang.Load One(Op asm.Add[Var Local(strlit "msg");panLang.Const(n2w 32)]);Var Local(strlit "stored_code");Var Local(strlit "n")].
  Theorem install_target_any {F}(s v:state 64 F)c args bd env sh hp n:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "n")n ->w2n n<=65536 ->reached YEI s c v ->YN c(strlit "set_code")args ->QJ.entry_call v(strlit "set_code")args bd env sh ->let en:=set_locals env(dec_clock v)in bd=setter/\Ya en(strlit "code")hp/\Ya en(strlit "code_len")n/\ w2n hp+w2n n<=w2n Yy/\ table_heap_frame s en hp(Yac hp(n+n2w 8)%w) /\ globals en=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n+n2w 8)%w)) /\ YgpN s en/\ (forall addr,w2n Yy<=w2n addr ->memory en addr=memory s addr).
Proof.
intros M Hp Fit Narg Small Run Here Ent en.
pose proof(call_marked _ _ _ Here)as Q.
pose proof create_family_checked as T.
destruct(down_bound code_call _ T _ _ _ _ _ _ c v Run(proj1 M)eq_refl Q ltac:(vm_compute;reflexivity))as(body&ls&rt&val&z&En&Al&R1&At).
destruct En as(vs&Args&Look&_).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "n");panLang.Const(n2w 8)]]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Narg in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?st)=_=>destruct(YdU st z(n+n2w 8)%w val(proj1 M)ltac:(unfold Ya;cbn;rewrite ?(proj1 WORD_ADD_0);reflexivity)Al)as(p&Ptr&Grow&Limit& -> &Mem&G)end.
change(Yn s p)in Ptr;unfold Yn in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
assert(Range:w2n hp+w2n n<=w2n Yy).
{ specialize(Grow Fit);rewrite Yo in Grow by(change(dimword 64)with 18446744073709551616;lia);lia. }
match type of R1 with reached _ ?st _ _=>set(c0:=st)in*end.
assert(CodeAt:code c0=Yi)by exact(YJ _ _(proj1 M)_ _ At).
change(reached(Seq(panLang.Call(Some(None,None))(strlit "memcpy")deposit_copy_args)(Seq(panLang.Call(Some(None,None))(strlit "set_code")deposit_setcode_args)(panLang.Return(panLang.Const(n2w 0)))))c0 c v)in R1.
destruct(down_seq_at code_call _ T _ _ _ c v R1 CodeAt eq_refl Q ltac:(vm_compute;reflexivity))as(u&Copy&R2&_).
assert(Cu:code u=Yi)by exact(run_code _ _ _ _ Copy CodeAt).
  assert(Same:v=u/\args=deposit_setcode_args).
{ destruct(step_seq _ _ _ code_call c v eq_refl Q R2)as[In|(m&_&In)].
- destruct(reached_step _ _ _ _ In)as[[E1 E2]|(p1&s1&E&Later)].
+split;[exact E2|]. rewrite E1 in Here;exact(eq_sym(proj2 Here)).
+exfalso;inversion E;subst.
match goal with H:QJ.entry_call u _ _ _ _ _|-_=>pose proof(YeL code_call _ T u _ _ _ _ _ Cu H setter_allowed)as X9 end.
refine(outside_run code_call _ T _ _ _ _ _ X9 Q Later);exact Cu.
- exfalso;destruct(reached_step _ _ _ _ In)as[[E _]|(p1&s1&E&_)];[rewrite E in Q;discriminate Q|inversion E]. }
destruct Same as(-> & ->).
destruct(Ydi c0 u None _ _ Copy)as(bd0&lc&sc&rv&copied& (vs&A&L&_) &Eval&Frame&Names).
assert(Dst:Ya c0(strlit "stored_code")hp)by(unfold c0;apply slot_here).
assert(Nc:Ya c0(strlit "n")n)by(unfold c0;apply slot_next;[discriminate|exact Narg]).
cbn[deposit_copy_args extra.OPT_MMAP eval]in A;rewrite Dst,Nc in A;destruct(FLOOKUP(locals c0)(strlit "code"))as[src|]in A;[injection A as<-|discriminate A].
assert(Fc:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite CodeAt,Fc in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Eval with evaluate(_,?st)=_=>pose proof(YXV st copied hp(w2n n)rv eq_refl ltac:(rewrite n2w_w2n;reflexivity)ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(pose proof(w2n_lt Yy);lia)Eval)as Outside end.
pose proof(evaluate_invariants _ _ _ _ Al)as(Dz&_&Bz&_).
pose proof(evaluate_invariants _ _ _ _ Copy)as(Du&_&Bu&_).
destruct Ent as(vs&A&L&Tick).
change(locals u=locals c0)in Names;unfold deposit_setcode_args in A;cbn[extra.OPT_MMAP]in A.
destruct(eval u(panLang.Load One(Op asm.Add[Var Local(strlit "msg");panLang.Const(n2w 32)])))as[addr|]eqn:Read in A;[|discriminate A].
destruct(Yhi u _ _ Read)as(key& ->).
destruct(YJJ u(strlit "msg")32 key Read)as(msg&Message&Cell).
cbn[eval]in A;rewrite Names,Dst,Nc in A;injection A as<-.
assert(Fs:FLOOKUP Yi(strlit "set_code")=Some([(strlit "addr",One);(strlit "code",One);(strlit "code_len",One)],(Yh guestFn_set_code,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cu,Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
assert(Gu:globals u=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n+n2w 8)%w))).
{ assert(Eq:globals u=globals copied)by exact(f_equal(@globals _ _)Frame);rewrite Eq.
lazymatch type of Eval with evaluate(_,?st)=_=>rewrite(YOk st copied _ CodeAt Eval)end;exact G. }
assert(OutsideCopy:forall cell,w2n cell+8<=w2n hp \/scratchStart<=w2n cell ->memory u cell=memory s cell).
{ intros cell Bound;assert(Eq:memory u cell=memory copied cell)by exact(f_equal(fun x:state 64 F=>memory x cell)Frame);rewrite Eq.
transitivity(memory c0 cell);[apply Outside;destruct Bound;[left;lia|right;change(w2n Yy)with scratchStart in Range;lia]|exact(f_equal(fun m=>m cell)Mem)]. }
assert(Heap:table_heap_frame s u hp(Yac hp(n+n2w 8)%w)).
{ constructor.
- exact Hp.
- unfold Yn;rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- unfold Yac;apply aligned_align.
- specialize(Grow Fit);lia.
- rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- transitivity(memaddrs c0);[exact Du|exact Dz].
- transitivity(be c0);[exact Bu|exact Bz].
- intros;apply OutsideCopy;auto. }
refine(conj eq_refl(conj eq_refl(conj eq_refl(conj Range(conj _(conj Gu(conj _ _))))))).
- eapply(Yd31 s u);[reflexivity|exact Heap].
- exists msg,key;split;[|split;[reflexivity|]].
+unfold Ya in Message|-*;rewrite Names in Message;unfold c0 in Message;cbn[set_var set_locals locals]in Message;rewrite FLOOKUP_UPDATE in Message;exact Message.
+exact Cell.
- intros addr0 High;apply OutsideCopy;right;exact High.
Qed.
End QdLU.
Module QdLV.
Import Qtk.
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
Import extra.
Import alist.
Import QbjB Qb3 Qt4 Qat QZ QT QU QvH QaE QQ Qac QJ Qab QmM QEP QcWa QcTc QfL QY QN Qbs Qcu QlU Qkf Qau.
Import words alignment.
Import QbLv QbLx Qab Qae QcQP Qb3 QgW Qay Qdw Qac QZ QT QU Qcw Qaa Qao QaG QQ QJ QY QN QG Qbs Qcu QcWW QcWX QcWZ QcWb QcTc QfL Qat Qb0 Qai QaE.
Import SourceAllocation.
Import SourceSemantics.
Import Qah QJd QIH Qa8 QdU QcK Qxk QhM QIx QdLM QGn Qtk Qb3 Qat QZ QT QU Qaa QbAd QaE QQ QJ QEP QfL Qud QN Qbs Qcu QlU Qkf Qau.
Import Qbgj QbjB QjP SiteTracker Qcw QaG Qao QcTc.
Import QCK QdLF QdLG QdLN QdLO QdLP QdLQ QdLR QdLS QdLT QdLH QdLU Qjl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Definition scratchStart:N:=2952790016.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation finish_code:=(Yh guestFn_finish_child).
Local Abbreviation create_body:=(Yh guestFn_create_finish).
Local Abbreviation setter:=(Yh guestFn_set_code).
Section TrackCache.
Context(cacheTag:Ygv).
Theorem finish_destroys_any input ctxt s0 k dd lower(en:S)child rec bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in base_addr start=n2w 2701131776 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YeB dd ->reached YeB dd finish_code en ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya5 start ws ->YbC en log ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->YE en child ->YH child ->Yaw en ->Yi0A bs tx msg fence first en child rec ->late_run lower finish_code en ->Ydh cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->cheap_destroys finish_code en.
Proof.
intros D start Base U P Rd Rf BL LT Work Jn Rec A Fr Links Saved Late Seed.
pose proof(reached_trans _ _ _ _ _ _ Rd Rf)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
refine(finish_through en(proj1 Me)_);intros x args b ls rt c Ac Here En.
pose proof(call_marked _ _ _ Here)as Q.
destruct(finish_route_any en rec child c x(proj1 Me)Rec A Q Ac)as(d&message&V&W&Eq&Hc&Hm&Kind&Msg&Halt).
pose proof(path_mapped _ _ _ _ Me Ac)as Mc.
pose proof(YbI _ _ _ _ _ _ _ _ _ Ac Here En)as Inside.
pose proof(proj1 Seed)as R.
pose proof R as(hp&os&fs&warm&H&Al&Cap&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
pose proof(path_mapped _ _ _ _ Me V)as Md.
assert(Ad:YE d child)by(change(YE(Yl d)child);rewrite Eq;exact A).
destruct(create_tail_reached d x c args child message Md Ad Hc Hm W Here)as(len&cc&V1&V2&Narg&Small&Size&Msg1&_&Fee0).
pose proof(path_mapped _ _ _ _ Md V1)as Mcc.
assert(Fee:YTE en cc child)by(change(YTE(Yl d)cc child)in Fee0;rewrite Eq in Fee0;exact Fee0).
assert(Hcc:Yn cc hp)by(unfold Yn;rewrite(proj1 Fee);exact H).
destruct(install_target_any cc x c args b ls rt hp len Mcc Hcc Cap Narg Small V2 Here En)as(-> &Code&Len&Bound&Heap&Gl& (m0&key&LocalMsg&Addr&Cell) &High).
unfold Ya in Msg1,LocalMsg;rewrite Msg1 in LocalMsg;injection LocalMsg as<-.
set(x0:=set_locals ls(dec_clock x))in*.
assert(At:reached finish_code en setter x0)by exact Inside.
pose proof(path_mapped _ _ _ _ Me At)as Mx.
pose proof(YZq en cc x0 child _ _ Fr Fee Heap)as Step.
destruct(YgpL en cc x0 child _ Fee Gl High)as(Safe&Wd).
assert(Pass:Ycc en x0 bs tx msg fence first).
{ intros Q0 Tq;destruct Step as[Ptr P0 Alx Span Bs Ts D0 B W0].
exact(Y8u en x0 bs tx msg fence first _ _ Q0 Q0(fun _ _ I=>or_introl I)Tq Ptr P0 Alx Span Bs Ts D0 B W0). }
destruct(Saved Kind message Msg)as(key0&Slot&Above&Held).
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(MsgSame:Yj x0 message 32=Yj en message 32).
{ unfold Yj;apply Wd.
- pose proof(proj1 Fr)as L0;change(2952790016<=w2n child)in L0;change(2952790016<=w2n(message+n2w 32)%w);lia.
- intros i I Eq0;apply(f_equal w2n)in Eq0.
destruct Fr as(_&Roof&_);change(w2n child+280<=2965299200)in Roof.
cbn in I;rewrite(Yo child i)in Eq0 by lia;lia. }
assert(key0=key)as ->by(rewrite MsgSame,Slot in Cell;congruence).
assert(Keys:forall k0,k0<>strlit "heap_ptr" ->FLOOKUP(globals x0)k0=FLOOKUP(globals en)k0).
{ intros k0 Ne;rewrite Gl,FLOOKUP_UPDATE,(proj1 Fee).
unfold bool_decide;destruct(decide _);congruence||reflexivity. }
pose proof(YiQp cacheTag en x0 bs pl rows n bo arr tx log buf msg fence first ws kb X _ _ BL LT Step Keys Seed)as Sx.
pose proof(Yut en x0 bs tx msg fence first X _ _ R Step Links)as Lx.
assert(Jx:YbC x0 log)by exact(Ymv finish_code en _ x0 log(proj1 Me)ltac:(split;reflexivity)At Jn).
refine(set_code_destroys_any cacheTag input ctxt s0 k dd lower x0 hp len key bs pl rows n bo arr tx log buf msg fence first ws kb X D Base U P Rd(reached_trans _ _ _ _ _ _ Rf At)BL LT Work Jx(Ycf en x0 bs tx msg fence first key Pass Held)Code Len Addr Lx(late_reached _ _ _ _ _ Late At)Sx _).
intros u Ru;refine(setter_shaped x0 u(proj1 Mx)_ _ Ru).
- unfold x0;cbn[set_locals locals].
destruct En as(vs&Args&Look&_).
assert(Fn:FLOOKUP Yi(strlit "set_code")=Some([(strlit "addr",One);(strlit "code",One);(strlit "code_len",One)],(setter,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mc),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
destruct vs as[|v1[|v2[|v3 vs]]];reflexivity.
- exact(code_hash_word input ctxt s0 k _ x0 D(reached_trans _ _ _ _ _ _ Root At)).
Qed.
End TrackCache.
End QdLV.
Module Qx6.
Import Qjx QfL.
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
Import SourceSemantics.
Import asm.
Import QfR Qa5 Qah Qcs QaE Qbr QaR QaI Qb8 Qac Qai QmM QiH QhE QcWE QcWG QcW9 Qqt Qrc Qgw QY QlU Qkf Qau.
Import QgW Qbzu Qbzv Qat QZ QdQ Qdw Qgi Qfb Qcw Qgc Qaa FrameIterationWork Qao QbR QaG QaX QQ QbF QJ Qab QjP QlL QcWR QcQs QcQe Q5T QcQp QcTc QcQx QcWQ QcWH QwJ QfL QN QG Qa3 Qru Qad.
Import SourceSemantics.
Import HostMemory.
Import extra.
Import list.
Import pan_commonProps.
Import Qat QZ Qa5 QbR QaE Qbr QaR Qab Qpg QYA QeK Qau QhE QsM Qbg QcZW Qge Qgc Qqt QcWG Qkf QJG QT Qag Qcl Qam QaV Qjl QhM QdLV Qmm.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation finish_code:=(Yh guestFn_finish_child).
  Example finish_initialized:Yft Yd7 ProofBatch0087.QsM.Y3x ProofBatch0087.QsM.YfhV finish_code=false.
Proof. vm_compute;reflexivity. Qed.
  Lemma root_never_finishes input ctxt s0 k(head x site en:S)rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgR start 1 ->reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->2<=clock x ->reached QG.entry_call start YR(dec_clock x) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->Yj x rec 16=panSem.Word(n2w 0) ->w2n Yy<=w2n(rec+n2w 16)%w ->follows_route YwW YR(dec_clock x)YmS site ->child_run YmS site Qcw.finish_body en ->False.
Proof.
intros D start Layout At Pre On Late Iter Cur Tag High Route Edge.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
destruct(Yieq(dec_clock x)site(proj1 Mx)Route)as(mid&ep&Sel&Same&Epi&Kind&Frame).
pose proof(epilogue_high_from_heads input ctxt s0 k 1 head x _ en(rec+n2w 16)%w D Layout At Pre On Late Iter Route Edge High)as Keep.
assert(Fe:Yl en=Yl ep)by(rewrite<-Frame;inversion Edge;subst;reflexivity).
assert(Mid:mapped mid)by(change(mapped(Yl mid));rewrite Same;exact Mx).
assert(CurE:FLOOKUP(globals ep)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite(Yap _ _(proj2 active_writer_table)(QdQ.epilogue_call,mid)(proj1 Mid)eq_refl _ _ Epi).
change(FLOOKUP(globals(Yl mid))(strlit "cur_cont")=Some(ValWord rec));rewrite Same;exact Cur. }
assert(TagE:Yj ep rec 16=panSem.Word(n2w 0)).
{ unfold Yj;change(memory(Yl ep)(rec+n2w 16)%w=panSem.Word(n2w 0));rewrite<-Fe.
change(memory en(rec+n2w 16)%w=panSem.Word(n2w 0));rewrite Keep;exact Tag. }
unfold YlE in Kind;cbn[eval]in Kind.
destruct(eval ep(Ybb(strlit "cur_cont")16))as[[[v]| | ]|]eqn:Read;try discriminate Kind.
pose proof(Ym0 ep _ _ _(YdJ ep _ rec 16 CurE)Read)as Cell.
change(Yj ep rec 16=panSem.Word v)in Cell;rewrite TagE in Cell;injection Cell as<-.
vm_compute in Kind;discriminate Kind.
Qed.
Theorem finish_round input ctxt s0 k lower(en:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in base_addr start=n2w 2701131776 ->YgR start 1 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ykj4 start en ->late_run lower finish_code en ->cheap_destroys finish_code en.
Proof.
intros D start Base Layout U P(head&x&site&bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&Hd&Pre&On&Tx&Route&Edge&Frame&Geo&Bank&Keys&Packet&Journal&Chains)LateEn.
assert(Ms:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Hd(Yck head x Pre))as Site.
pose proof(path_mapped _ _ _ _ Ms Site)as M.
destruct(Qb8.Ye8 _ On)as(w&G&Pos&Cl).
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ w G Pos Cl))as Iter.
pose proof(reached_child _ _ _ _ _ _(Qby.YdG _ _ _ _ _ Route)Edge)as Visit.
pose proof(reached_trans _ _ _ _ _ _ Iter Visit)as Root.
destruct(Yieq(dec_clock x)site(proj1 M)Route)as(mid&ep&Sel&Mid0&Call&_&Fs).
assert(End:Yl en=Yl ep)by(rewrite Frame;exact Fs).
assert(Mid:Yl mid=Yl x)by exact Mid0.
pose proof Geo as(B&L&Bo&Arr&_).
assert(After:w2n log+YP<=w2n tx)by lia.
pose proof Bank as(child&rec&tail&root&stack&Ex&N&Spill&_).
pose proof(proj1 Ex)as(E&R&_).
assert(Chain:YaI x child rec tail)by exact(conj E(conj R Spill)).
pose proof(YcS _ _ _ Ex)as RecLow;change(2952790016<=w2n rec)in RecLow.
pose proof(proj1(proj1(YaM _ _ _ N)))as Fc.
pose proof(proj1(proj2(proj1(YaM _ _ _ N))))as RecEnd.
pose proof Fc as(Fl&Roof&_);change(2952790016<=w2n child)in Fl;change(w2n child+280<=2965299200)in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct tail as[|(parent,prev)rest].
{ exfalso;inversion Spill as[? ? Tag|? ? ? ? ? ? ? ? ? Bad];subst;[|inversion Bad].
refine(root_never_finishes input ctxt s0 k head x site en rec D Layout Hd Pre On Tx Iter R Tag _ Route Edge).
change(w2n Yy)with 2952790016;rewrite Yo by lia;lia. }
pose proof(Ymt _ _ _ _ _ N)as Older.
pose proof(proj2(Older parent prev(or_introl eq_refl)))as Fr.
pose proof(proj1(Older parent prev(or_introl eq_refl)))as Above.
destruct Packet as(Full&Floor&Own&Order).
pose proof Journal as(Rt&Low&_&_&Warm&_&Links&Jx).
  assert(Ready:YSZ x((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first).
{ destruct(Yho start x bs tx msg fence first Full Floor Own)as((_&Rs) &_).
destruct(Chains child rec _ Chain)as(_&_&_&address&lo&prior&LowP&State&FloorP&Gap).
pose proof(Rs child rec _ Chain)as All.
refine(YiMl x _ bs pl rows n bo arr tx log buf address msg fence first lo prior State FloorP _ _).
- refine(YfGX _ _ _ _ _ _ _ _ All _);intros p I;now right.
- intros hp q Hp Rq Reg b len c kk Watch Seg.
apply(Gap hp q Hp Rq Reg b len c kk);[|exact Seg].
destruct Watch as[(_&p&r&I&Rel)|Cache];[left|now right].
split;[exact All|exists p,r;split;[now right|left;exact Rel]]. }
destruct(YiJC start x mid ep en child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor M Chain Full Own Fr ltac:(change(2952790016<=w2n prev);lia) (fun p r I=>proj2(Older p r(or_intror I)))Links Geo Mid Call End(fun _ _ _ _ _ _=>Ready))as(_&LinksEn&Move&_&High&_).
  destruct(YiOe input ctxt s0 k x child rec _ bs pl rows n bo arr tx log buf msg fence first D Site Chain ltac:(lia) (conj Full(conj Floor(conj Own(conj Order Chains)))))as(ws&kb&Work&_&Old).
destruct(YYB bs pl rows n bo arr tx log buf msg fence first ws kb _ x Old)as(tag&Seed).
assert(Mm:mapped mid)by(change(mapped(Yl mid));rewrite Mid;exact M).
pose proof(QlU.pinned_frame tag x mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Mid Seed)as S1.
destruct(YiWB tag mid ep bs pl rows n bo arr tx log buf msg fence first floor ws kb _ Mm(Ycb x mid Mid Links)Geo Call S1)as(S2&_).
pose proof(QlU.pinned_frame tag ep en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After End S2)as S3.
pose proof High as(Mem&Names&_).
assert(EntryKey:Yi0A bs tx msg fence first en child rec).
{ intros Tag pm Field.
assert(KeepR:forall i,i<=40 ->Yj en rec i=Yj x rec i).
{ intros i Small;unfold Yj;apply Mem;change(w2n Yy)with 2952790016;rewrite Yo by lia;lia. }
rewrite KeepR in Tag,Field by lia.
destruct(Keys child rec _ Chain child rec(or_introl eq_refl)Tag pm Field)as(key&Cell&AboveKey&Held).
exists key;split;[|exact(conj AboveKey(Ycf x en bs tx msg fence first key Move Held))].
unfold Yj;rewrite Mem;[exact Cell|change(w2n Yy)with 2952790016;lia]. }
  destruct ProofBatch0087.QsM.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 Ms)Good finish_initialized Root)as(q&dd&Q&Init&Path).
pose proof(Yc3 Yd7 _ _ _ _(proj1 Ms)Init Q)as In0;rewrite unique_initialized_tail in In0;destruct In0 as[<-|[]].
refine(finish_destroys_any tag input ctxt s0 k dd lower en child rec bs pl rows n bo arr tx log buf msg fence first ws kb _ D Base U P Init Path B After Work _ _ _ Fc LinksEn EntryKey LateEn S3).
- exact(Ymv YR(dec_clock x)_ en log(proj1 M)ltac:(split;reflexivity)Visit Jx).
- rewrite Names by(cbn;tauto);exact R.
- unfold YE;rewrite Names by(cbn;tauto);exact E.
Qed.
End Qx6.
Module IRBackCapBuilderShift.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qg4 Qg1 QfZ QvI Qzy QaA Qap Qky QN QT QQ QJ Qah Qdf Qa3f Qv3 Qei Qa4v Qpq QtU Qzp QbX Qsl Qs7 QeX QcN QcO.
Open Scope N_scope.
Import QaR QaA QKg Qgq QY Qgr.
Import list.
Import words.
Import option.
Import extra.
Import Lia.
Open Scope N_scope.
  Section Raise.
Context {F:Type}.
Variable d:N.
Local Abbreviation S:=(state 64 F).
Definition raised(s:S):S:=set_clock(clock s+d)s.
Definition calm(p:prog 64)(s:S):Prop:=forall t,evaluate(p,s)=(Some TimeOut,t) ->False.
Lemma YkjB p s q u:calm p s ->child_run p s q u ->calm q u.
Proof.
intros C E t R;pose proof(YijM _ _ _ _ _ E R)as X.
destruct(evaluate(p,s))as[r v]eqn:Z;cbn[fst]in X;subst r;exact(C v Z).
Qed.
Lemma YZc root s q u:calm root s ->reached root s q u ->calm q u.
Proof. intros C R;induction R;[exact C|eapply YkjB;eauto]. Qed.
Lemma YCv p s r t:evaluate(p,s)=(r,t) ->r<>Some TimeOut ->evaluate(p,raised s)=(r,raised t).
Proof. intros R N;exact(evaluate_add_clock_eq p s r t d(conj R N)). Qed.
Lemma YkjC s e:eval(raised s)e=eval s e.
Proof. apply eval_upd_clock_eq. Qed.
Lemma YkjD s es:OPT_MMAP(eval(raised s))es=OPT_MMAP(eval s)es.
Proof. apply opt_mmap_eval_upd_clock_eq1. Qed.
Lemma YkjE s:clock s<>0 ->dec_clock(raised s)=raised(dec_clock s).
Proof.
intro Z;unfold raised,dec_clock;destruct s;cbn in*;unfold set_clock;cbn;f_equal;lia.
Qed.
Lemma YkjF ls s:clock s<>0 ->set_locals ls(dec_clock(raised s))=raised(set_locals ls(dec_clock s)).
Proof. intro Z;rewrite(YkjE s Z);reflexivity. Qed.
Lemma YkjG s f args b ls rt:QJ.entry_call s f args b ls rt ->QJ.entry_call(raised s)f args b ls rt.
Proof.
intros(vs&A&L&Z);exists vs;rewrite YkjD;split;[exact A|split;[exact L|]].
change(clock s+d<>0);lia.
Qed.
Lemma YkjH p s q u:child_run p s q u ->child_run p(raised s)q(raised u).
Proof.
intro E;destruct E.
- refine(dec_run x sh e p(raised s)val _ H0);now rewrite YkjC.
- constructor.
- constructor;exact(YCv _ _ _ _ H ltac:(discriminate)).
- constructor;now rewrite YkjC.
- pose proof H as(vs&_&_&Z);rewrite<-(YkjF ls s Z);econstructor;exact(YkjG _ _ _ _ _ _ H).
- pose proof H as(vs&_&_&Z);rewrite<-(YkjF ls s Z);econstructor;exact(YkjG _ _ _ _ _ _ H).
- rewrite<-(YkjE s H1);econstructor;[rewrite YkjC;exact H|exact H0|change(clock s+d<>0);lia].
- eapply while_next_run;[rewrite YkjC;exact H|exact H0|change(clock s+d<>0);lia| |exact H3].
rewrite(YkjE s H1);apply YCv;[exact H2|destruct H3;subst;discriminate].
- pose proof H as(vs&_&_&Z).
change(raised(set_var key exn(set_locals(locals s)u)))with(set_var key exn(set_locals(locals(raised s))(raised u))).
eapply handler_run;[exact(YkjG _ _ _ _ _ _ H)| |exact H1|exact H2|exact H3].
rewrite(YkjF ls s Z);apply YCv;[exact H0|discriminate].
- pose proof H as(vs&_&_&Z).
change(raised(set_var key val(set_locals(locals s)u)))with(set_var key val(set_locals(locals(raised s))(raised u))).
eapply continuation_run;[exact(YkjG _ _ _ _ _ _ H)| |exact H1|exact H2].
rewrite(YkjF ls s Z);apply YCv;[exact H0|discriminate].
Qed.
Theorem YxH root s q u:reached root s q u ->reached root(raised s)q(raised u).
Proof. intro R;induction R;[constructor|eapply reached_child;[eassumption|now apply YkjH]]. Qed.
End Raise.
Section Work.
Context {F:Type}.
Variables(charge:prog 64->N)(d:N).
Local Abbreviation up:=(@raised F d).
Lemma YkjI(low high:@subrun F)cap: (forall p t,clock t<cap ->calm p t ->high p(up t)=low p t) ->forall p s,clock s<=cap ->calm p s ->work_layer charge high p(up s)=work_layer charge low p s.
Proof.
intros Sub p;induction p;intros st Lim C;cbn[work_layer];try reflexivity;f_equal.
- rewrite YkjC;destruct(eval st e)as[v|]eqn:E;[|reflexivity].
destruct(bool_decide _)eqn:B;[|reflexivity];apply bool_decide_spec in B.
exact(IHp(set_var _ v st)Lim(YkjB _ _ _ _ C(dec_run _ _ _ _ _ _ E B))).
- destruct(evaluate(p1,st))as[r t]eqn:E.
assert(N:r<>Some TimeOut)by(intros ->;exact(YkjB _ _ _ _ C(seq_left_run _ _ _)_ E)).
rewrite(YCv d _ _ _ _ E N).
pose proof(IHp1 st Lim(YkjB _ _ _ _ C(seq_left_run _ _ _)))as L.
destruct r;[exact L|rewrite L;f_equal].
apply IHp2;[pose proof(evaluate_clock _ _ _ _ E);lia|exact(YkjB _ _ _ _ C(seq_right_run _ _ _ _ E))].
- rewrite YkjC;destruct(eval st e)as[[[w]|fs|name fs]|]eqn:E;try reflexivity.
pose proof(YkjB _ _ _ _ C(branch_run _ _ _ _ _ E))as X.
destruct(negb _);[exact(IHp1 _ Lim X)|exact(IHp2 _ Lim X)].
- unfold Yan;rewrite YkjC.
destruct(eval st e)as[[[w]|fs|name fs]|]eqn:E;try reflexivity.
destruct(bool_decide(w=n2w 0))eqn:W;cbn[negb andb];[reflexivity|].
destruct(clock st=?0)eqn:Z.
{ exfalso;apply N.eqb_eq in Z.
refine(C(empty_locals st)_);rewrite evaluate_eqn;cbn[evaluate_body];rewrite E,W;cbn[negb];rewrite Z;reflexivity. }
assert(Zu:(clock(up st)=?0)=false)by(apply N.eqb_neq in Z;apply N.eqb_neq;change(clock st+d<>0);lia).
rewrite Zu;cbn[negb];apply N.eqb_neq in Z.
assert(W0:w<>n2w 0)by(intro X;rewrite(proj2(bool_decide_spec _)X)in W;discriminate W).
rewrite(YkjE d st Z).
pose proof(YkjB _ _ _ _ C(while_body_run _ _ _ _ E W0 Z))as Cb.
destruct(evaluate(p,dec_clock st))as[r u]eqn:R.
assert(N:r<>Some TimeOut)by(intros ->;exact(Cb _ R)).
rewrite(YCv d _ _ _ _ R N);cbv beta iota zeta.
rewrite(IHp(dec_clock st)ltac:(change(clock st-1<=cap);lia)Cb);f_equal.
destruct(YkU r)eqn:K;[|reflexivity].
assert(Next:r=None \/r=Some Continue)by(destruct r as[[]|];try discriminate K;auto).
apply Sub;[pose proof(evaluate_clock _ _ _ _ R)as L;change(clock u<=clock st-1)in L;lia|].
exact(YkjB _ _ _ _ C(while_next_run _ _ _ _ _ _ E W0 Z R Next)).
- unfold Yhk;rewrite YkjD.
destruct(OPT_MMAP(eval st)_)as[vs|]eqn:A;[|reflexivity].
change(panSem.code(up st))with(panSem.code st);destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|reflexivity].
destruct(clock st=?0)eqn:Z.
{ exfalso;apply N.eqb_eq in Z.
refine(C(empty_locals st)_);rewrite evaluate_eqn;cbn[evaluate_body];rewrite A,L,Z;reflexivity. }
assert(Zu:(clock(up st)=?0)=false)by(apply N.eqb_neq in Z;apply N.eqb_neq;change(clock st+d<>0);lia).
rewrite Zu;apply N.eqb_neq in Z;cbv zeta.
assert(En:QJ.entry_call st _ _ b ls sh)by(exists vs;exact(conj A(conj L Z))).
rewrite(YkjF d ls st Z).
pose proof(YkjB _ _ _ _ C(called_run _ _ _ _ _ _ _ En))as Cb.
destruct(evaluate(b,set_locals ls(dec_clock st)))as[r u]eqn:R.
assert(N:r<>Some TimeOut)by(intros ->;exact(Cb _ R)).
rewrite(YCv d _ _ _ _ R N);cbv beta iota zeta.
assert(Lb:clock(set_locals ls(dec_clock st))<cap)by(change(clock st-1<cap);lia).
rewrite(Sub _ _ Lb Cb);f_equal.
destruct r as[[]|];try reflexivity.
destruct o as[[dst[[tag[key h]]|]]|];try reflexivity.
destruct(bool_decide(_=tag))eqn:T;[|reflexivity];apply bool_decide_spec in T;subst.
change(eshapes(up st))with(eshapes st);destruct(FLOOKUP(eshapes st)_)as[sh1|]eqn:Q;[|reflexivity].
change(is_valid_value(up st))with(is_valid_value st).
destruct(_&&_)%bool eqn:V;[|reflexivity];apply andb_true_iff in V as[V1 V2];apply bool_decide_spec in V1.
refine(Sub _ _ _(YkjB _ _ _ _ C(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ En R Q V1 V2))).
pose proof(evaluate_clock _ _ _ _ R)as X;change(clock u<=clock st-1)in X;change(clock u<cap);lia.
- unfold Yhk;rewrite YkjD.
destruct(OPT_MMAP(eval st)_)as[vs|]eqn:A;[|reflexivity].
change(panSem.code(up st))with(panSem.code st);destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|reflexivity].
destruct(clock st=?0)eqn:Z.
{ exfalso;apply N.eqb_eq in Z.
refine(C(empty_locals st)_);rewrite evaluate_eqn;cbn[evaluate_body];rewrite A,L,Z;reflexivity. }
assert(Zu:(clock(up st)=?0)=false)by(apply N.eqb_neq in Z;apply N.eqb_neq;change(clock st+d<>0);lia).
rewrite Zu;apply N.eqb_neq in Z;cbv zeta.
assert(En:QJ.entry_call st _ _ b ls sh)by(exists vs;exact(conj A(conj L Z))).
rewrite(YkjF d ls st Z).
pose proof(YkjB _ _ _ _ C(bound_run _ _ _ _ _ _ _ _ _ En))as Cb.
destruct(evaluate(b,set_locals ls(dec_clock st)))as[r u]eqn:R.
assert(N:r<>Some TimeOut)by(intros ->;exact(Cb _ R)).
rewrite(YCv d _ _ _ _ R N);cbv beta iota zeta.
assert(Lb:clock(set_locals ls(dec_clock st))<cap)by(change(clock st-1<cap);lia).
rewrite(Sub _ _ Lb Cb);f_equal.
destruct r as[[]|];try reflexivity.
destruct(_&&_)%bool eqn:V;[|reflexivity];apply andb_true_iff in V as[V1 V2];apply bool_decide_spec in V1;apply bool_decide_spec in V2.
refine(Sub _ _ _(YkjB _ _ _ _ C(continuation_run _ _ _ _ _ _ _ _ _ _ _ En R V1 V2))).
pose proof(evaluate_clock _ _ _ _ R)as X;change(clock u<=clock st-1)in X;change(clock u<cap);lia.
Qed.
Lemma YkjJ m:forall m' p s,(m<=m')%nat ->(N.to_nat(clock s)<=m)%nat ->calm p s ->Ybr charge m' p(up s)=Ybr charge m p s.
Proof.
induction m as[|m IH];intros m' p s Le Lim C.
- destruct m';cbn[Ybr];apply(YkjI _ _ 0);try exact C;try lia;intros;lia.
- destruct m' as[|m'];[lia|];cbn[Ybr];apply(YkjI _ _(N.of_nat(Datatypes.S m)));[|lia|exact C].
intros q t Lt Ct;apply IH;[lia|lia|exact Ct].
Qed.
Theorem Y1Z p s:calm p s ->source_work charge p(up s)=source_work charge p s.
Proof.
intro C;unfold source_work;apply YkjJ;[|lia|exact C].
change(clock(up s))with(clock s+d);lia.
Qed.
End Work.
  Definition YgB(d:N)(s0:state 64 HostMemory)(k:N):Prop:=exists res t,evaluate(QG.entry_call,set_clock k s0)=(res,t) /\res<>Some TimeOut/\d<=clock t.
Theorem YWA d(P Q:_ ->_ ->_ ->_ ->Prop):covered_starts(fun input ctxt s0 k=>YgB d s0 k ->P input ctxt s0 k) -> (forall input ctxt s0 k,calm QG.entry_call(set_clock k s0) ->P input ctxt s0(k+d) ->Q input ctxt s0 k) ->covered_starts Q.
Proof.
intros A Back input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good.
pose proof(YijO _ _ Good)as N.
pose proof(YCv d _ _ _ _ Run N)as Run2.
apply Back.
- intros v V;rewrite V in Run;injection Run as<- _;exact(N eq_refl).
- refine(A input Gas out events Beh Cover Req Payload Raw Len ctxt s0(k+d)res(raised d t)Decls D Run2 Good _).
exists res,(raised d t);split;[exact Run2|split;[exact N|]];change(d<=clock t+d);lia.
Qed.
Theorem YkjK d p n:covered_starts(fun _ _ s0 k=>YgB d s0 k ->Yb0 QG.entry_call(set_clock k s0)p n) ->Yjq p n.
Proof.
intro A;refine(YWA d _ _ A _).
intros input ctxt s0 k C B s r t w At M Run N W.
pose proof(YZc _ _ _ _ C At)as Cs.
refine(B(raised d s)r(raised d t)w(YxH d _ _ _ _ At)M(YCv d _ _ _ _ Run N)N _).
rewrite(Y1Z _ d p s Cs);exact W.
Qed.
Theorem YkjL d s0 k p s r t:YgB d s0 k ->reached QG.entry_call(set_clock k s0)p s ->evaluate(p,s)=(r,t) ->d<=clock t.
Proof.
intros(res&v&Run&_&Late)At R.
assert(X:clock(snd(evaluate(QG.entry_call,set_clock k s0)))<=clock(snd(evaluate(p,s)))).
{ clear R;induction At as[|q w a u Q IH E];[reflexivity|exact(N.le_trans _ _ _ IH(YFb _ _ _ _ E))]. }
rewrite Run,R in X;cbn[snd]in X;lia.
Qed.
End IRBackCapBuilderShift.
Module QwW.
Import BBCopy.
Import Qab QsD QpI Qsc Qpz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qat FrameIterationWork Qa5 QaR QaI Qai QJ Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO QcF QbV QN QG Qa3.
Import Qrc Qo7 QcU Qgw Qpe Qh0 Qbr QT QsI Qjg.
Import ffi.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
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
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qao.
Import SiteTracker.
Import Qgp QbF QdP Qcw QaX QiV Qkc QcF Qkq QcU QwA Qjx Qjw Qtg Qjg QrX QrO QrM QrN.
Import Qat.
Import FrameIterationWork.
Import Qa5 QkI QgA QfJ QmF Qa3 Qbr QaR Qkn Qh0.
Import QT Qjd Qjt QoS Qng Qo6 QbO QaI QnL QjS Qob QJ Qab Qoj Qaw Qai QN QG.
Import BBPc BBJump BBSwap BBCopy Qet QbV Qkh.
Import QuL Qtd Qth Qs9 Qrq.
Import panSem.
Import Qwq Qb6 Qmm QcN QcO Qdq Qfe QcH.
Open Scope N_scope.
Local Abbreviation finish_code:=(Yh guestFn_finish_child).
Import Qx6 IRBackCapBuilderShift QhM Qjl.
Local Opaque evaluate Yi guestAst evaluate_decls.
  Lemma run_clock {F}p(s:state 64 F)r t:evaluate(p,s)=(r,t) ->clock t<=clock s.
Proof. exact(evaluate_clock p s r t). Qed.
Lemma late_start {F}lower p(s:state 64 F):late_run lower p s ->lower<=clock s.
Proof. intro L;destruct(evaluate(p,s))as[r t]eqn:E;pose proof(L r t E);pose proof(run_clock p s r t E);lia. Qed.
Lemma late_everywhere d s0 k:YgB d s0 k ->forall p s,reached QG.entry_call(set_clock k s0)p s ->late_run d p s.
Proof. intros E p s At r t Run;exact(YkjL d s0 k p s r t E At Run). Qed.
Definition covered_ground input ctxt s0 k:Prop:=let start:=set_clock k s0 in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0/\code start=Yi/\base_addr start=n2w 2701131776/\ YC QG.entry_call start 1/\YB QG.entry_call start 1/\YgR start 1.
Theorem covered_ground_holds:covered_starts(fun input ctxt s0 k=>covered_ground input ctxt s0 k).
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _ YcE YeR))).
intros input ctxt s0 k(D&Facts&Meter&_);unfold covered_ground;cbv zeta.
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as B.
destruct(Ygb(set_clock k s0)M B(Ygc _(proj1 M)Sites))as(U0&P0).
destruct(Ycn _ _ _ U0 P0)as(U&P).
destruct(proj2 Meter 0 U P)as(_&_&Heads&_).
exact(conj D(conj(proj1 M)(conj B(conj U(conj P Heads))))).
Qed.
Theorem finish_covered:covered_starts(fun _ _ s0 k=>YgB 3 s0 k ->forall en,reached QG.entry_call(set_clock k s0)finish_code en ->cheap_destroys finish_code en).
Proof.
refine(Ybn _ _ _(Yae _ _ covered_ground_holds Ykj5)).
intros input ctxt s0 k((D&_&B&U&P&Heads) &Entries)E en At.
pose proof(late_everywhere 3 s0 k E _ en At)as L.
pose proof(late_start _ _ _ L)as T.
refine(finish_round input ctxt s0 k 1 en D B Heads U P(Entries en At ltac:(lia))_).
intros r t Run;pose proof(L r t Run);lia.
Qed.
End QwW.
Module Qv0.
Import BBCopy.
Import QY Qab QsD QpI Qsc Qpz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qat QaF FrameIterationWork Qa5 QaR QaI Qb8 QJ Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO QcF QbV QN QG Qa3.
Import Qrc Qo7 QcU Qgw Qpe Qh0 Qbr QT QsI Qjg.
Import ffi.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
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
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qao.
Import SiteTracker.
Import Qgp QbF QaZ QdP Qcw Qkm QaX QiV Qkc QcF Qkq QcU QwA Qjw Qtg Qjg QrX QrO QrM QrN.
Import Qat.
Import FrameIterationWork.
Import Qa5 Qjv QkI QaF QgA QfJ QmF QgG Qa3 Qbr Qb8 QaR Qam Qkn Qh0.
Import QZ QT Qch Qjd Qjt QoS Qng Qo6 QbO QaI QnL QjS Qob QJ Qab QY Qoj Qaw QN QG.
Import BBPc BBJump BBSwap BBCopy Qet QbV Qkh.
Import QuL Qtd Qth Qs9 Qrq.
Import panSem.
Import Qwq Qb6 QuC Qfg Qi6 Qm6 Qav QcK Qmm QcN QcO Qdq Qfe QcH Qhq.
Import QaF FrameIterationWork Qor Qb8.
Import Qxc QwF Qyd Qxl QwW.
Open Scope N_scope.
Local Abbreviation finish_code:=(Yh guestFn_finish_child).
Import Qx6 IRBackCapBuilderShift QhM Qjl.
Local Opaque evaluate Yi guestAst evaluate_decls.
    Theorem stopped_rounds:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall head x,reached QG.entry_call start driver head ->YmV head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->2<=clock x ->x=Yc8 head).
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _ YcE YeR))).
intros input ctxt s0 k(D&Facts&Meter&_);cbv zeta;intros head x Hd Done Pre On Late.
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
set(start:=set_clock k s0)in*.
pose proof(Yab _ _ _ D)as B.
destruct(Ygb start M B(Ygc _(proj1 M)Sites))as(U0&P0).
destruct(Ycn _ _ _ U0 P0)as(U&P).
destruct(proj2 Meter 0 U P)as((_&Inside) &_&Layout&_).
destruct(Inside(N.le_0_l _))as(_&Setters&Auth&_).
assert(Roots:YQc start(0+1))by(intros s L R;exact(YHZ input ctxt s0 k(0+1)D(Yiv _ _ Setters) (proj1(YmU start 0(0+1)ltac:(lia)Auth)) (proj1 Meter _ U P)U P s ltac:(lia)R)).
exact(proj2(Yj3M input ctxt s0 k 0 head x D U P Roots Layout Hd Done Pre On ltac:(lia))).
Qed.
Lemma gas_load_word {F}(s:state 64 F)key off base val:FLOOKUP(globals s)key=Some(ValWord base) ->eval s(Ybb key off)=Some val ->exists w,val=ValWord w/\Yj s base off=panSem.Word w.
Proof.
intros H E.
assert(A:eval s(Op asm.Add[Var Global key;panLang.Const(n2w off)])=Some(ValWord(base+n2w off)%w))by exact(YdJ s key base off H).
assert(W:exists w,val=ValWord w).
{ change(eval s(panLang.Load One(Op asm.Add[Var Global key;panLang.Const(n2w off)]))=Some val)in E.
cbn[eval]in E;repeat match type of E with context[match ?c with _=>_ end]=>destruct c eqn:?;try discriminate E end.
cbn in E;repeat match type of E with context[match ?c with _=>_ end]=>destruct c eqn:?;try discriminate E end.
injection E as<-;match goal with|-exists w,Val ?m=_=>let q:=fresh in destruct m as[q];exists q;reflexivity end. }
destruct W as(w& ->);exists w;split;[reflexivity|exact(Ym0 s _ _ _ A E)].
Qed.
Lemma stopped_no_dispatch {F}(head h:state 64 F):YmV head ->Yl h=Yl head ->eval h stop_test=Some(ValWord(n2w 0)) ->False.
Proof.
intros(rec&Cur&Cell)Eq E.
assert(Eg:globals h=globals head)by exact(f_equal(@globals 64 _)Eq).
change(Yj(Yl head)rec 32=panSem.Word(n2w 1))in Cell;rewrite<-Eq in Cell;change(Yj h rec 32=panSem.Word(n2w 1))in Cell.
rewrite<-Eg in Cur.
change stop_test with(Cmp NotEqual(Ybb(strlit "cur_cont")32)(panLang.Const(n2w 0:word 64)))in E.
cbn[eval]in E;destruct(eval h(Ybb(strlit "cur_cont")32))as[v|]eqn:V;[|discriminate E].
pose proof(gas_load_word h(strlit "cur_cont")32 rec v Cur V)as G.
destruct G as(w& -> &G);rewrite Cell in G;injection G as<-.
injection E as E;vm_compute in E;discriminate E.
Qed.
  Definition opcode_place(start head x s h:state 64 HostMemory.HostMemory)(op:prog 64)(k:N):Prop:=reached QG.entry_call start driver head/\~YmV head/\Qbr.driver_prefix head x/\Yan Yaq x=true/\2<=clock x/\ reached QG.entry_call start Yz s/\Yl s=Yl x/\eval s Yar=Some(ValWord(n2w k)) /\ reached Yz s op h/\Yl h=Yl s.
Definition opcode_cheap(f:funname)(k:N):Prop:=covered_starts(fun _ _ s0 r=>YgB 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof f)k ->cheap_destroys(bodyof f)h).
Theorem destruct_covered:opcode_cheap(strlit "op_selfdestruct")255.
Proof.
refine(Ybn _ _ _(Yae _ _ covered_ground_holds Yos)).
intros input ctxt s0 k((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&Fetch&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(destruct_round input ctxt s0 k 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin Fetch _ Hit Eq).
intros r t Run;pose proof(late_everywhere 3 s0 k E _ s Site r t Run);lia.
Qed.
  Definition launch_codes:list(funname*N):=[(strlit "op_create",240);(strlit "op_call",241);(strlit "op_callcode",242);(strlit "op_delegatecall",244);(strlit "op_create2",245);(strlit "op_staticcall",250)].
Definition round_names:list funname:=strlit "finish_child"::strlit "op_selfdestruct"::map fst launch_codes.
  Definition destroy_users:list funname:=[strlit "attempt_l1";strlit "attempt_l2";strlit "attempt_l3";strlit "attempt_l4";strlit "attempt_l5";strlit "attempt_l6";strlit "attempt_l7";strlit "clear_account_preserving_balance";strlit "create_ether";strlit "create_finish";strlit "depth0_prepare";strlit "destroy_account";strlit "destroy_storage";strlit "execute_block";strlit "frame_prologue";strlit "frame_start";strlit "generic_call";strlit "generic_create";strlit "increment_nonce";strlit "main";strlit "modify_state_commit";strlit "move_ether";strlit "process_checked_system_transaction";strlit "process_create_message";strlit "process_general_purpose_requests";strlit "process_message";strlit "process_message_call";strlit "process_transaction";strlit "process_unchecked_system_transaction";strlit "process_withdrawals";strlit "run_attempt";strlit "set_account_balance";strlit "set_code";strlit "set_delegation";strlit "start_child";strlit "verify_stateless_new_payload"].
Definition round_allow f:=negb(in_list destroy_users f).
Lemma covered_list {A}(Q:A ->InputBlob ->_ ->_ ->_ ->Prop)l:List.Forall(fun c=>covered_starts(Q c))l ->covered_starts(fun input ctxt s0 k=>forall c,List.In c l ->Q c input ctxt s0 k).
Proof.
induction l as[|c l IH];intro All.
- refine(Ybn _ _ _ Ygi);intros input ctxt s0 k _ c[].
- apply List.Forall_cons_iff in All as[H T];refine(Ybn _ _ _(Yae _ _ H(IH T))).
intros input ctxt s0 k[Here Rest]d[<-|I];[exact Here|exact(Rest d I)].
Qed.
Example round_codes_checked:List.forallb(fun c=>round_check(fst c)(snd c))((strlit "op_selfdestruct",255)::launch_codes)=true.
Proof. vm_compute;reflexivity. Qed.
Example round_names_checked:forallb(YtM round_names Yll round_allow)(functions guestAst)=true/\excludes_site Yll round_allow YR=true.
Proof. split;vm_compute;reflexivity. Qed.
Lemma named_code f:named round_names f=true ->f=strlit "finish_child" \/exists k,List.In(f,k)((strlit "op_selfdestruct",255)::launch_codes).
Proof.
intro N;unfold named in N;apply List.existsb_exists in N as(g&I&E);apply bool_decide_spec in E;subst g.
destruct I as[<-|I];[left;reflexivity|right].
unfold round_names,launch_codes in I;cbn[List.map fst List.In]in I;repeat destruct I as[<-|I];try contradiction;eexists;cbn[List.In launch_codes];eauto 12.
Qed.
Lemma entry_code {F}(s:state 64 F)f args b ls rt:code s=Yi ->QJ.entry_call s f args b ls rt ->b=bodyof f.
Proof. intros C E;pose proof(Qch.entry_body _ _ _ _ _ _ C E)as B;first[exact B|exact(eq_sym B)]. Qed.
  Theorem rounds_cheap:List.Forall(fun c=>opcode_cheap(fst c)(snd c))launch_codes ->covered_starts(fun _ _ s0 k=>YgB 3 s0 k ->forall h,reached QG.entry_call(set_clock k s0)YR h ->cheap_destroys YR h).
Proof.
intro Launch.
assert(Seven:List.Forall(fun c=>opcode_cheap(fst c)(snd c))((strlit "op_selfdestruct",255)::launch_codes))by(constructor;[exact destruct_covered|exact Launch]).
pose proof(covered_list(fun c _ _ s0 r=>YgB 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof(fst c))(snd c) ->cheap_destroys(bodyof(fst c))h)_ Seven)as All.
refine(Ybn _ _ _(Yae _ _ covered_ground_holds(Yae _ _ stopped_rounds(Yae _ _ finish_covered All)))).
intros input ctxt s0 r((D&C0&_) &Stopped&Finish&Codes)E h At.
set(start:=set_clock r s0)in*.
destruct(YtI start h C0 At)as(head&x&Hd&Pre&On&Eh).
assert(Ch:code h=Yi)by exact(Yhh start _ _ h C0 At).
assert(Late:2<=clock x).
{ pose proof(late_start _ _ _(late_everywhere 3 s0 r E _ h At))as L;rewrite Eh in L;change(3<=clock x-1)in L;lia. }
refine(cheap_through round_names round_allow YR h(proj1 round_names_checked)(proj2 round_names_checked)Ch _).
intros f c y args b ls rt N Ac Here En.
assert(Cy:code y=Yi)by exact(Yhh h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as Eb.
pose proof(YbI _ _ _ _ _ _ _ _ _ Ac Here En)as Ent.
destruct(named_code f N)as[->|(k&I)].
- assert(Fb:bodyof(strlit "finish_child")=finish_code)by(vm_compute;reflexivity).
rewrite Fb in Eb;subst b;exact(Finish E _(reached_trans _ _ _ _ _ _ At Ent)).
- subst b;pose proof(proj1(List.forallb_forall _ _)round_codes_checked(f,k)I)as Ck.
destruct(opcode_from_round f k h y c args(bodyof f)ls rt Ck Ch Ac Here En)as(pc&Site&Stop&Fetch&Hit&Eq).
refine(Codes(f,k)I E head x _ _ _).
split;[exact Hd|split].
{ intro Done;refine(stopped_no_dispatch head h Done _ Stop);rewrite Eh,(Stopped head x Hd Done Pre On Late);reflexivity. }
split;[exact Pre|split;[exact On|split;[exact Late|split;[exact(reached_trans _ _ _ _ _ _ At Site)|split;[|split;[exact Fetch|split;[exact Hit|exact Eq]]]]]]].
rewrite Eh;reflexivity.
Qed.
End Qv0.
Module QdLW.
Import BBCopy.
Import QY Qab QsD QpI Qsc Qpz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qat FrameIterationWork Qa5 QaR QaI QJ Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO QcF QN QG Qa3.
Import Qrc QcU Qgw Qpe Qh0 Qbr QT QsI Qjg.
Import ffi.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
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
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qao.
Import SiteTracker.
Import QbF QdP Qcw QaX QiV Qkc QcF Qkq QcU Qjw Qtg Qjg QrX QrO QrM QrN.
Import Qat.
Import FrameIterationWork.
Import Qa5 Qjv QkI QgA QfJ QmF QgG Qa3 Qbr QaR Qkn Qh0.
Import QT Qjd Qjt QoS Qng Qo6 QbO QaI QnL QjS Qob QJ Qab QY Qoj QN QG.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq.
Import panSem.
Import Qwq Qmm QcN.
Import FrameIterationWork QcO Qv0 QsT Qki Q0M.
Open Scope N_scope.
Local Abbreviation finish_code:=(Yh guestFn_finish_child).
Import Qx6 IRBackCapBuilderShift Qjl.
Local Opaque evaluate Yi guestAst evaluate_decls.
  Theorem budget_inside_late d region p n:covered_starts(fun _ _ s0 k=>YgB d s0 k ->forall s,reached QG.entry_call(set_clock k s0)region s ->Yb0 region s p n) ->YmA region p n.
Proof.
intro A;refine(YWA d _ _ A _).
intros input ctxt s0 k C B s Hs x r t w At M Run N W.
pose proof(YZc _ _ _ _ C(reached_trans _ _ _ _ _ _ Hs At))as Cs.
refine(B(raised d s)(YxH d _ _ _ _ Hs)(raised d x)r(raised d t)w(YxH d _ _ _ _ At)M(YCv d _ _ _ _ Run N)N _).
rewrite(Y1Z _ d p x Cs);exact W.
Qed.
Example destroy_price_fits:YkhL<=YCf.
Proof. vm_compute;discriminate. Qed.
Theorem YkjM:List.Forall(fun c=>opcode_cheap(fst c)(snd c))launch_codes ->YmA YR(Yh guestFn_destroy_storage)YCf.
Proof.
intro Launch;refine(budget_inside_late 3 _ _ _ _).
refine(Ybn _ _ _(rounds_cheap Launch)).
intros input ctxt s0 k Cheap E h At x r t w In _ Run N W.
pose proof(Cheap E h At x In r t w Run N W);pose proof destroy_price_fits;lia.
Qed.
End QdLW.
Module QdLX.
Import Qao.
Import QcZK Q7d QcWq Qgw QlO Qa5 QaR QhE SiteTracker QaP Qat QcM.
Import Qbr QiH Qt4 QcWv Qbgj.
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
Import Qdw Qcw Qcs QaI Qb8 Qac QJ Qab QcWz Q7t Qjg QcF QY QN Qcu.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.
Import QcZV QcZT QcZU QbR Qa3.
Import QcZW Qcoq Qcol QcU Qb1L Qa5 QaR Qgc FrameIterationWork QcZS Qai QcM Qbr Qna Qby QG QbV Qcdp Qcfh QV9 Qx1.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Definition cleanup_inputs(start head:T)cut:=exists bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns,Yj2J bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start head/\ YkM head(cut+1)(Yj2I bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns).
Import QaX.
Definition YkjN(start:T)lower:=forall head x,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->lower+1<=clock x ->YbX start x ->Yiem x/\ (forall child rec parent prev rest,YaI x child rec((parent,prev)::rest) ->forall ep en r z,follows_route YwW YR(dec_clock x)YmS(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmS(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcw.finish_body en ->evaluate(Qcw.finish_body,en)=(r,z) ->lower<=clock z ->Yied en parent prev).
Definition YkjO(x:T)lower:=(forall child rec parent prev rest,YaI x child rec((parent,prev)::rest) ->forall ep en r z,follows_route YwW YR(dec_clock x)YmS(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmS(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcw.finish_body en ->evaluate(Qcw.finish_body,en)=(r,z) ->lower<=clock z ->Yied en parent prev).
Theorem YkjP input ctxt s0 k cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in 0<cut ->YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbO start(cut+1) ->forall head x,reached QG.entry_call start driver head ->driver_prefix head x ->Yan Yaq x=true ->cut+1<=clock x ->Yiem x -> (forall child rec parent prev rest,YaI x child rec((parent,prev)::rest) ->cut+1+1<=clock x ->cleanup_inputs start head cut) ->YkjO x cut.
Proof.
intros D start Positive U0 P0 Seeds head x H Pre On Late Saved Data.
intros child rec parent prev rest Chain ep en r z Route Edge Run Time.
pose proof(YdG _ _ _ _ _ Route)as Path.
pose proof(Y55 _ _ _ _ Path)as L.
pose proof(evaluate_clock _ _ _ _ Run)as R.
assert(Spent:clock en=clock ep-1)by(inversion Edge;reflexivity).
change(clock ep<=clock x-1)in L.
assert(Tick:cut+1+1<=clock x)by lia.
destruct(Data child rec parent prev rest Chain Tick)as(bo&arr&pl&rows&n&bs&ws&msg&tx&log&buf&dir&floor&fence&first&packet&stop&owns&Pack&Fuel).
destruct(Ycn _ _ _ U0 P0)as(U&P).
destruct(Yj2U bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k head(cut+1)D U P Seeds Pack Fuel)as(Keep&Heads&_).
destruct(Keep x Pre On Tick)as(Hist&Live).
destruct(Heads x Hist On Tick)as(Active&Storage).
pose proof Pack as((Site&Origin&M) & (_&Nib&Sponge&Low&Floor&PL&Bound&Geo&Room) &_&Cover&_).
assert(HeapWords:forall enS,reached driver head Qcw.finish_body enS ->YbC enS log ->Yku bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns enS cut(history_setter_heap bs arr tx msg fence first)).
{ intros enS HereS Names xS yS hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx&Lx).
refine(history_publication_heap input ctxt s0 k cut Qcw.finish_body enS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns D U0 P0 Nib Sponge Low PL Floor Cover Bound Geo Names _ _(reached_trans _ _ _ _ _ _ Site HereS)Room xS yS hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver HereS)). }
assert(HighWords:forall enS,reached driver head Qcw.finish_body enS ->YbC enS log ->Yku bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns enS cut Yrx).
{ intros enS HereS Names xS yS hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx&Lx).
refine(YZz input ctxt s0 k cut Qcw.finish_body enS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns D U0 P0 Nib Sponge Low PL Floor Cover Bound Geo Names _ _(reached_trans _ _ _ _ _ _ Site HereS)Room xS yS hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver HereS)). }
assert(Setter:forall enS,reached driver head Qcw.finish_body enS ->YbC enS log ->Yku bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns enS cut(fun u v=>history_setter_heap bs arr tx msg fence first u v/\Yrx u v/\Yaw v)).
{ intros enS HereS Names xS yS hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu.
split;[exact(HeapWords enS HereS Names xS yS hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
split;[exact(HighWords enS HereS Names xS yS hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
assert(LocalOrigin:YgM start Qcw.finish_body enS).
{ destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver HereS)). }
exact(proj2(YIz input ctxt s0 k cut Qcw.finish_body enS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns D U0 P0 Nib Sponge Low PL Floor Cover Bound Geo Names ltac:(split;reflexivity)LocalOrigin(reached_trans _ _ _ _ _ _ Site HereS)Room xS yS hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)). }
pose proof(Yck head x Pre)as Loop.
destruct(Ye8 x On)as(w&G&Pos&Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl))as Iter.
destruct(Yieq _ _(proj1(path_mapped _ _ _ _ M Iter))Route)as(a&f&_&Same&Epi&Test&End).
assert(Eq:Yl en=Yl f)by(transitivity(Yl(set_var(strlit "err2")(ValWord(n2w 0))ep));[inversion Edge;reflexivity|exact End]).
exact(Yiep bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start head cut M(Cover _ _(or_intror(conj eq_refl eq_refl)))Room Bound Geo Setter x a f en z r child rec parent prev rest Pre On Late Hist Live Same Active Storage Saved Chain Epi Test Eq(reached_trans _ _ _ _ _ _ Iter(reached_child _ _ _ _ _ _ Path Edge))Run Time).
Qed.
Theorem YkjQ input ctxt s0 k cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in 0<cut ->YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbO start(cut+1) -> (forall head x,reached QG.entry_call start driver head ->driver_prefix head x ->Yan Yaq x=true ->cut+1<=clock x ->YbX start x ->Yiem x/\(forall child rec parent prev rest,YaI x child rec((parent,prev)::rest) ->cut+1+1<=clock x ->cleanup_inputs start head cut)) ->YkjN start cut.
Proof.
intros D start Positive U0 P0 Seeds Inputs head x H Pre On Late Bank.
destruct(Inputs head x H Pre On Late Bank)as(Saved&Data).
split;[exact Saved|].
exact(YkjP input ctxt s0 k cut D Positive U0 P0 Seeds head x H Pre On Late Saved Data).
Qed.
Import Qao.
Import QcZK Q7d QcWq Qgw QlO Qa5 QaR QhE SiteTracker QaP Qat QcM.
Import Qbr QiH Qt4 QcWv Qbgj.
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
Import Qdw Qcw Qcs QaI Qb8 Qac QJ Qab QcWz Q7t Qjg QcF QY QN Qcu.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.
Import QcZV QcZT QcZU QbR Qa3.
Import QcZW Qcoq Qcol QcU Qb1L Qa5 QaR Qgc FrameIterationWork QcZS Qai QcM Qbr Qna Qby QG QbV Qcdp Qcfh QV9 Qx1.
Import Qcor Qkv QkJ Qjx Qwq QuC.
Import Qcoy Qbbk.
Import Qcoz.
Theorem YkjR input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbO start(cut+1) ->Yq4 start(cut+1) ->YqO start(cut+1) ->YgR start cut ->YgR start(cut+1) ->Yj3X start cut ->YkjN start cut.
Proof.
intros D start cut U P Seeds Heads Later Layout Roll Saved.
apply(YkjQ input ctxt s0 k cut D ltac:(unfold cut;lia)U P Seeds).
intros head x At Pre On Time Bank.
split;[apply Yj3W;exact(Saved head x At Pre On Time Bank)|].
exact(Yj3V input ctxt s0 k cut D U P Seeds Heads Later Roll head x At Pre On).
Qed.
End QdLX.
Module QdLY.
Import QdLX.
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
Import QG QJ QaI Qbr QaR Qa5 FrameIterationWork Qcoz QaF Qab Qcp4 Qai QcU Qkv QkJ Qjx Qcp5 Qac QY Qcs QQ Qah QaA Qap QcpB.
Import QcpC.
Open Scope N_scope.
Theorem YkjS input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbO start(cut+1) ->Yq4 start(cut+1) ->YqO start(cut+1) ->YgR start cut ->YgR start(cut+1) ->Yj4k start cut ->YkjN start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Disp.
apply(YkjR input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
apply(Yj3v input ctxt s0 k cut D U P Seeds).
intros head x y At Pre On Run Ony Time Old.
destruct(Yj3w input ctxt s0 k cut D U P Seeds Heads Meter Roll head x y At Pre On Run Ony Time)as(Open&Bank).
pose proof(path_mapped _ _ _ _(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D):mapped start) (reached_trans _ _ _ _ _ _ At(Yck head x Pre)))as Mx.
destruct(YaD YF YR(dec_clock x))as(j&W).
destruct(YlL(dec_clock x)y j(proj1 Mx)Run W)as[Step|(pc&u&b&n&Pc&Byte&Call&_&End&_)].
- exact(Yj4j input ctxt s0 k cut head x y j D ltac:(unfold cut;lia)U P Seeds Heads Meter Roll At Pre On Run Ony Time Bank Step Old).
- exact(Disp head x y At Pre On Run Ony Time Old Open Bank pc u b Pc Byte Call End).
Qed.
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
Import QG QJ QaI Qbr QaR Qa5 FrameIterationWork Qcoz QaF Qab Qcp4 Qai QcU Qkv QkJ Qjx Qcp5 Qac QY Qcs QQ Qah QaA Qap QcpB.
Import lemmas.
Import QcpC.
Import QQ FrameIterationWork QaF Qab QaA Qap Qaa Qa6 QJ QG QaI Qbr Qcp4 Qah QY Qcs Qac Qa5 QbF.
Import QlQ QBF Qad Qfb Qaw QaP QcpE Qbbp Qbbu QbR Qgi QcpB Qcn Qlk QcpF Qb8 QaJ QuL Qwq QZ6 QiH Qgw Qat Qao QbV.
Import QcPX QVO Q6x BBCopy QrY.
Import QaG QcpG.
Open Scope N_scope.
Theorem YkjT input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbO start(cut+1) ->Yq4 start(cut+1) ->YqO start(cut+1) ->YgR start cut ->YgR start(cut+1) ->Yj4y start cut ->YkjN start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(YkjS input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
apply(Yj4u input ctxt s0 k cut D U P).
intros head x y H Pre On Run Ony Time Old Open Bank pc u b site Pc Fetch Call End Mark Ext.
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D):mapped start)as M.
pose proof(reached_trans _ _ _ _ _ _ H(Qcs.Yck head x Pre))as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Ye8 x On)as(w&G&Pos&Cl).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Cl))as Iter.
destruct(YaD YF YR(dec_clock x))as(j&W).
destruct(classic(YbE(dec_clock x)y j))as[Step|Go].
{ exact(Yj4j input ctxt s0 k cut head x y j D ltac:(unfold cut;lia)U P Seeds Heads Meter Roll H Pre On Run Ony Time Bank Step Old). }
pose proof(Yka _ _(dec_clock x)y j pc(proj1 Mx)Iter Run W Go Pc)as Site.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(Yay _ _ _ _(Qcs.Yck head x Pre))as Bs.
change(clock x<=clock head)in Bs.
destruct(Ycn _ _ _ U P)as(U1&P1).
pose proof(Yj3U input ctxt s0 k(cut+1)D U1 P1 Seeds Heads Meter head H ltac:(lia)Open)as Live.
pose proof Bank as(ev&rec&tail&root&stack&Ex&Nest&Ch&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(C:YaI x ev rec tail)by exact(conj Ev(conj Cur Ch)).
destruct(classic(Yj4v b))as[Plain|Other].
- destruct(Yj4w input ctxt s0 k site u ev rec b D Mx Site Plain Fetch Fr Gap Ex Call)as(Words&Slots).
exact(YGc x y site u ev rec tail root stack C Nest eq_refl End Words Slots).
- destruct(N.eq_dec(w2n b)64)as[Hash|Other64].
2:{ pose proof(Y5J input ctxt s0 k(cut+1)D U1 P1 Seeds Heads Meter head H ltac:(lia)Open)as Past.
destruct(Past x Pre On ltac:(lia))as(base&n& (G0&ev0&rec0&E&_&Al&_) &Cap).
assert(Pay:YiFf x).
{ split;[exists n;split;[exact G0|unfold Yayt;lia]|].
intros child A;unfold YE in A,E;rewrite E in A;injection A as<-;exact Al. }
destruct(YC6 _ _ _ Run W)as[Stop|Ready];[contradiction|].
destruct(YiFg x site Pay eq_refl Ready)as(Copy&Store&_).
assert(Ts:cut<=clock site)by(change(cut<=clock x-1);lia).
exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64(Ywh start site cut M(Yab _ _ _ D)U P Site Ts)Copy Store). }
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&L&_&Past&Active&_).
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_&_&_&Journal).
destruct(Journal Pre Here site eq_refl)as((hp&old&fresh&warm&_&_&Max&B&T&F&Msg&EndHeap&Ptr&_) &_).
change(w2n Yy)with scratchStart in Max.
change(eval site Yar=Some(ValWord(n2w(w2n b))))in Fetch;rewrite Hash in Fetch.
destruct(Yj4x input ctxt s0 k site u ev rec bs D Mx Site Fetch Fr Gap Ex Ptr ltac:(lia)Call)as(Words&Slots).
exact(YGc x y site u ev rec tail root stack C Nest eq_refl End Words Slots).
Qed.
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
Import QG QJ QaI Qbr QaR Qa5 FrameIterationWork Qcoz QaF Qab Qcp4 Qai QcU Qkv QkJ Qjx Qcp5 Qac QY Qcs QQ Qah QaA Qap QcpB.
Import lemmas.
Import QcpC.
Import QQ FrameIterationWork QaF Qab QaA Qap Qa6 QJ QG QaI Qbr Qcp4 Qah QY Qcs Qac Qa5 QbF.
Import QlQ QBF Qad Qfb Qaw QaP QcpE Qbbp Qbbu QbR Qgi QcpB Qcn Qlk QcpF Qb8 QaJ QuL Qwq QZ6 QiH Qgw Qat Qao QbV.
Import QcpG QgG Qbdi QgA Qaa QaG QcPX QVO Q6x BBCopy QrY QbI.
Import QcpH.
Open Scope N_scope.
Theorem YkjU input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbO start(cut+1) ->Yq4 start(cut+1) ->YqO start(cut+1) ->YgR start cut ->YgR start(cut+1) ->Yj53 start cut ->YkjN start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(YkjT input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store.
destruct(Yj52 site b Ext Other Other64 Copy Store)as[W|Test].
{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W). }
destruct Bank as(ev&rec&tail&root&stack&Ex&Nest&Ch&_&_&Buf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(C:YaI x ev rec tail)by exact(conj Ev(conj Cur Ch)).
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M Site)as Mx.
destruct(Yj50 input ctxt s0 k site u ev rec b D Mx Site Test Fetch Fr Gap Ex Buf Arena Call)as(Words&Slots).
exact(YGc x y site u ev rec tail root stack C Nest eq_refl End Words Slots).
Qed.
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
Import QG QJ QaI Qbr QaR Qa5 FrameIterationWork Qcoz QaF Qab Qcp4 Qai QcU Qkv QkJ Qjx Qcp5 Qac QY Qcs QQ Qah QaA Qap QcpB.
Import lemmas.
Import QcpC.
Import QQ FrameIterationWork QaF Qab QaA Qap Qa6 QJ QG QaI Qbr Qcp4 Qah QY Qcs Qac Qa5 QbF.
Import QlQ QBF Qad Qfb Qaw QaP QcpE Qbbp Qbbu QbR Qgi QcpB Qcn Qlk QcpF Qb8 QaJ QuL Qwq QZ6 QiH Qgw Qat Qao QbV.
Import QcpG QgG Qbdi QgA Qaa QaG QcPX QVO Q6x BBCopy QrY QbI.
Import QcpH QbSq QbgY Qd5 Qcq Qet QcpI.
Open Scope N_scope.
Theorem YkjV input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbO start(cut+1) ->Yq4 start(cut+1) ->YqO start(cut+1) ->YgR start cut ->YgR start(cut+1) ->saved_log_left start cut ->YkjN start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(YkjU input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W.
destruct(classic(160<=w2n b<=164))as[Hit|OtherLog].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog). }
destruct Bank as(ev&rec&tail&root&stack&Ex&N&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
assert(C:YaI x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M Site)as Men.
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&L&_&Past&Active&_).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_& ((_&Full) &_) &_).
destruct(Full ev rec tail C)as((l&X0) &_).
pose proof(Ygw x site root stack ev rec tail l N eq_refl eq_refl X0)as X.
change(eval site Yar=Some(ValWord(n2w(w2n b))))in Fetch.
assert(Buf:Yad site ev)by exact Bf.
destruct(Yvr site ev Buf Arena(Copy ev Ev))as(H32&H64&Gas&Align&_).
pose proof(Ybs site ev 16)as H16.
pose proof(ex_intro _ _(conj H32 Align):YdH site ev)as Al.
destruct(YgCM start site u root stack ev rec tail l(w2n b)_ _ M Site Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as(Bank&_).
apply(YGc x y site u ev rec tail root stack C N eq_refl End Bank).
intros i Choice;refine(YgjF start site u root stack ev rec tail l(w2n b)_ _ _ M Site Hit Fetch Men N X Buf Arena H16 H64 Gas Al _(proj2(YA9 ev rec i Fe Gap Choice))Call).
unfold saved_slot;rewrite Yo by(pose proof(w2n_lt ev);lia).
split;[lia|split;[lia|exists i;split;[lia|reflexivity]]].
Qed.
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
Import QG QJ QaI Qbr QaR Qa5 FrameIterationWork Qcoz QaF Qab Qcp4 Qai QcU Qkv QkJ Qjx Qcp5 Qac QY Qcs QQ Qah QaA Qap QcpB.
Import lemmas.
Import QcpC.
Import FrameIterationWork Qa6 QaI Qbr Qcp4 QY Qcs Qa5.
Import QlQ QBF Qaw QaP QcpE Qbbp Qbbu QbR QcpB Qcn Qlk QcpF Qb8 QaJ QuL Qwq QZ6 QiH Qgw Qat QbV.
Import QcpG QgG Qbdi QgA QaG QcPX QVO Q6x BBCopy QrY.
Import QcpH QbSq QbgY Qcq Qet QcpI.
Import QT Qaa QqW QaA Qab SiteTracker Qap QkI.
Import Qgi Qfb Qd5 QDr QaF Qao QbI Qah QyX QfJ QQ QbF Qac QJ QeK QlS QG Qad QcpJ.
Open Scope N_scope.
Theorem YkjW input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbO start(cut+1) ->Yq4 start(cut+1) ->YqO start(cut+1) ->YgR start cut ->YgR start(cut+1) ->Yj58 start cut ->YkjN start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(YkjV input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog.
destruct(N.eq_dec(w2n b)93)as[Hit|Other93].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93). }
destruct Bank as(ev&rec&tail&root&stack&Ex&N&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
assert(C:YaI x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M Site)as Men.
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&L&_&Past&Active&_).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_&_&_&Journal).
destruct(Journal Pre Here site eq_refl)as(Rt&_&Before&After&_&_&_&J&Cap).
change(eval site Yar=Some(ValWord(n2w(w2n b))))in Fetch;rewrite Hit in Fetch.
destruct(Yj57 input ctxt s0 k site u ev rec bs pl rows n bo arr tx log _ msg fence first D Site Fetch Call Ex Fe Gap Rt Before After J Cap)as(Words&Slots).
exact(YGc x y site u ev rec tail root stack C N eq_refl End Words Slots).
Qed.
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
Import QG QJ QaI Qbr QaR Qa5 FrameIterationWork Qcoz QaF Qab Qcp4 Qai QcU Qkv QkJ Qjx Qcp5 Qac QY Qcs QQ Qah QaA Qap QcpB.
Import lemmas.
Import QcpC.
Import QQ FrameIterationWork QaF Qab QaA Qap Qa6 QJ QG QaI Qbr Qcp4 Qah QY Qcs Qac Qa5 QbF.
Import QlQ QBF Qad Qfb Qaw QaP QcpE Qbbp Qbbu QbR Qgi QcpB Qlk QcpF Qb8 QaJ QuL QZ6 QiH Qgw Qat Qao QbV.
Import QcpG QgG Qbdi QgA Qaa QaG QcPX QVO Q6x BBCopy QrY QbI.
Import QcpH QbSq QbgY Qd5 Qcq Qet QcpJ QcpK QcpL Q15 Qtj QdU Qwq Qcn QcpM.
Open Scope N_scope.
Theorem YkjX input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbO start(cut+1) ->Yq4 start(cut+1) ->YqO start(cut+1) ->YgR start cut ->YgR start(cut+1) ->saved_self_left start cut ->YkjN start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(YkjW input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93.
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ H(Qcs.Yck head x Pre)))as Mx.
destruct(YaD YF YR(dec_clock x))as(j&Work).
destruct(Yj5C(dec_clock x)y u pc j(proj1 Mx)Run Work Pc Call)as[Step|Ty].
{ exact(Yj4j input ctxt s0 k cut head x y j D ltac:(unfold cut;lia)U P Seeds Heads Meter Roll H Pre On Run Ony Time Bank Step Old). }
destruct(N.eq_dec(w2n b)71)as[Hit|Other71].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 ltac:(lia)). }
destruct Bank as(ev&rec&tail&root&stack&Ex&N&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
assert(C:YaI x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(Yay _ _ _ _(Qcs.Yck head x Pre))as Bs.
change(clock x<=clock head)in Bs.
destruct(Ycn _ _ _ U P)as(U1&P1).
destruct(Yj5B input ctxt s0 k(cut+1)head D U1 P1 Seeds Heads H ltac:(lia)Open(Y5J input ctxt s0 k(cut+1)D U1 P1 Seeds Heads Meter head H ltac:(lia)Open)x Pre On ltac:(lia)ev rec tail C)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&Ix&Target).
pose proof(YfE x site _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(YfD bs tx msg fence first x site ev eq_refl Target)as T.
change(eval site Yar=Some(ValWord(n2w(w2n b))))in Fetch;rewrite Hit in Fetch.
destruct(YiAf input ctxt s0 k cut site u ev rec bs pl rows n bo arr tx log _ msg fence first D U P Site Fetch Call ltac:(lia)Ex Bf Fe Gap Index T)as(Words&_).
apply(YGc x y site u ev rec tail root stack C N eq_refl End Words).
intros i Choice;set(addr:=(rec+n2w i)%w).
assert(Clear:saved_slot ev rec addr).
{ unfold saved_slot,addr;rewrite Yo by(pose proof(w2n_lt ev);lia).
split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]. }
exact(Yj5A input ctxt s0 k cut site u ev rec bs pl rows n bo arr tx log _ msg fence first D U P Site Fetch Call ltac:(lia)Ex Fe Gap Index T addr Clear(proj2(YA9 ev rec i Fe Gap Choice)) (YK2 site ev rec addr _ Clear(conj Ex eq_refl))).
Qed.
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
Import QJ QG QaF Qai QbF Qbdi QOG QfJ QQ Qah Qac QY QaI Qbr QaR Qa5 FrameIterationWork Qcoz QuL Qab QlQ QcpF BBCopy QaG QcpH Qcp4 QcU Qkv QkJ Qjx QcpM QbR QlL Qd5 QyX QeK Qb3 QlS QbI Qji QcS7 Qaa Qbbp Qfb.
Import QcpN.
Open Scope N_scope.
Theorem YkjY input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbO start(cut+1) ->Yq4 start(cut+1) ->YqO start(cut+1) ->YgR start cut ->YgR start(cut+1) ->Yj5F start cut ->YkjN start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(YkjX input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu.
destruct(classic(w2n b=49 \/w2n b=63 \/w2n b=59))as[Acc|NotAcc].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc). }
destruct Bank as(ev&rec&tail&root&stack&Ex&Nest&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaM _ _ _ Nest)as((Fe&Gap&_) &_).
assert(Chain:YaI x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&LL&_&Past&Active&_).
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_& (Full&Floors&Own&_) &_&Journal).
destruct(Journal Pre Here site eq_refl)as(_&Floor&_&_& (e&rr&aa&ak&_&_&_&L) &Core&_).
pose proof(proj1(Yho start x bs tx msg fence first Full Floors Own))as Res.
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Ygw x site root stack ev rec tail l Nest eq_refl eq_refl X0)as X.
assert(Eq:Yl site=Yl x)by reflexivity.
pose proof L as((E&_) &T&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YE in E,A;rewrite A in E;injection E as<-.
pose proof T as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(YfN input ctxt s0 k site bs tx D Site Bs Ts Fit ltac:(lia))as Order.
unfold w2w in Fetch.
assert(C:Ycx site bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns&R&All).
exists owns;split;[exact(Ya3 x site bs tx msg fence first Eq owns R)|].
intros p rx I ptr len Item;apply(All p rx I ptr len).
change(YeP(Yl x)p ptr len);rewrite<-Eq;exact Item. }
assert(Ba:Yad site ev)by(change(Yad(Yl site)ev);rewrite Eq;exact Bf).
pose proof(Yhc site _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
destruct(YiLc input ctxt s0 k site u(w2n b)cut root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first aa ak D Acc Site U P Floor Order Nest X C Handles(proj2 L)Ba Fetch Call ltac:(lia))as(Post&Obs&_).
apply(YGc x y site u ev rec tail root stack Chain Nest eq_refl End(conj(proj1 Post)Obs)).
intros i Choice;set(addr:=(rec+n2w i)%w).
assert(Clear:saved_slot ev rec addr).
{ unfold saved_slot,addr;rewrite Yo by(pose proof(w2n_lt ev);lia).
split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]. }
destruct(YA9 ev rec i Fe Gap Choice)as(Unt&Hand).
exact(Yj5E input ctxt s0 k site u(w2n b)cut root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first aa ak addr D Acc Site U P ltac:(lia)Floor Order Nest(YcS site ev rec Ex) (conj X(conj C(fun _ _=>eq_refl)))Handles(proj2 L)Clear Hand Unt(proj1 Clear) (YK2 site ev rec addr _ Clear(conj Ex eq_refl))Fetch Call).
Qed.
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
Import QJ QG QaF Qai QbF Qbdi QOG QfJ QQ Qah Qac QY QaI Qbr QaR Qa5 FrameIterationWork Qcoz QuL Qab QlQ QcpF BBCopy QaG QcpH Qcp4 QcU Qkv QkJ Qjx QcpM QbR QlL Qd5 QyX QeK Qb3 QlS QbI Qji QcS7 Qaa Qbbp Qfb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import BBCopy Qgi Qfb Qd5 QaF Qaa QaG QbI Qah QfJ QQ QbF Qac Qai QJ Qab QeK QG.
Import QcpN QcSA QcpP.
Open Scope N_scope.
Theorem YkjZ input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbO start(cut+1) ->Yq4 start(cut+1) ->YqO start(cut+1) ->YgR start cut ->YgR start(cut+1) ->Yj5L start cut ->YkjN start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(YkjY input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc.
destruct(N.eq_dec(w2n b)60)as[Hit|Other60].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60). }
destruct Bank as(ev&rec&tail&root&stack&Ex&Nest&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaM _ _ _ Nest)as((Fe&Gap&_) &_).
assert(Chain:YaI x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&LL&_&Past&Active&_).
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_& (Full&Floors&Own&_) &_&Journal).
destruct(Journal Pre Here site eq_refl)as(_&Floor&_&_& (e&rr&aa&ak&_&_&_&L) &Core&_).
pose proof(proj1(Yho start x bs tx msg fence first Full Floors Own))as Res.
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Ygw x site root stack ev rec tail l Nest eq_refl eq_refl X0)as X.
assert(Eq:Yl site=Yl x)by reflexivity.
pose proof L as((E&_) &T&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YE in E,A;rewrite A in E;injection E as<-.
pose proof T as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(YfN input ctxt s0 k site bs tx D Site Bs Ts Fit ltac:(lia))as Order.
unfold w2w in Fetch.
assert(C:Ycx site bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns&R&All).
exists owns;split;[exact(Ya3 x site bs tx msg fence first Eq owns R)|].
intros p rx I ptr len Item;apply(All p rx I ptr len).
change(YeP(Yl x)p ptr len);rewrite<-Eq;exact Item. }
assert(Ba:Yad site ev)by(change(Yad(Yl site)ev);rewrite Eq;exact Bf).
pose proof(Yhc site _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
unfold w2w in Fetch;rewrite Hit in Fetch.
destruct(YiLe input ctxt s0 k site u cut root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first aa ak D Copy Site U P Floor Order Nest X C Handles(proj2 L)Ba Fetch Call ltac:(lia))as(Post&Obs&_).
apply(YGc x y site u ev rec tail root stack Chain Nest eq_refl End(conj(proj1 Post)Obs)).
intros i Choice;set(addr:=(rec+n2w i)%w).
assert(Clear:saved_slot ev rec addr).
{ unfold saved_slot,addr;rewrite Yo by(pose proof(w2n_lt ev);lia).
split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]. }
destruct(YA9 ev rec i Fe Gap Choice)as(Unt&Hand).
assert(Ne:forall j,j<=40 ->addr<>(ev+n2w j)%w).
{ intros j J EqA;apply(f_equal w2n)in EqA;pose proof(proj1(proj2 Fe))as Hi;change(w2n ev+280<=2965299200)in Hi.
destruct Clear as(_&Top&_).
rewrite Yo in EqA by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(Yj5K input ctxt s0 k site u cut root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first aa ak D Copy Site U P Floor Order Nest X C Handles(proj2 L)Ba Fetch Call ltac:(lia)addr(conj Clear(conj Unt(conj(proj1 Clear)(conj(Ne 32 ltac:(lia))(Ne 40 ltac:(lia))))))Hand(YK2 site ev rec addr _ Clear(conj Ex eq_refl))).
Qed.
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
Import QaF QlS QJ QT Qab SiteTracker QG Qao Qai QbI BBCopy QlQ QQ Qah QyX Qac Qbdi Qaa Qbbp Qfb QY Qet Qy7 Qbh9 QaI Qbr QaR Qa5 FrameIterationWork Qcoz QuL QcpF QaG QcpH Qcp4 QcU Qkv QkJ Qjx QcpP QbF QbR QlL Qd5 Qgz QcL3.
Import QcpQ.
Open Scope N_scope.
Theorem Ykja input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbO start(cut+1) ->Yq4 start(cut+1) ->YqO start(cut+1) ->YgR start cut ->YgR start(cut+1) ->Yj5N start cut ->YkjN start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(YkjZ input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60.
destruct(N.eq_dec(w2n b)84)as[Hit|Other84].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84). }
destruct Bank as(ev&rec&tail&root&stack&Ex&Nest&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaM _ _ _ Nest)as((Fe&Gap&_) &_).
assert(Chain:YaI x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&LL&_&Past&Active&Storage).
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_& (Full&Floors&Own&_) &_&Journal).
destruct(Journal Pre Here site eq_refl)as(_&Floor&_&_& (e&rr&aa&ak&_&_&_&L) &Core&_).
pose proof(proj1(Yho start x bs tx msg fence first Full Floors Own))as Res.
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Ygw x site root stack ev rec tail l Nest eq_refl eq_refl X0)as X.
assert(Eq:Yl site=Yl x)by reflexivity.
pose proof L as((E&_) &T&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YE in E,A;rewrite A in E;injection E as<-.
pose proof(Storage x Hist On ltac:(lia)ev rec tail Chain)as Stored.
pose proof(YgL bs pl rows n bo arr tx log buf msg fence first x site _ Eq Stored)as StorageSite.
destruct(Yi2Y input ctxt s0 k site ev rec bs pl rows n bo arr tx log _ msg fence first aa ak D Site(proj2 L) (proj1 StorageSite))as(Head&_).
unfold w2w in Fetch;rewrite Hit in Fetch.
destruct(saved_load_dispatch input ctxt s0 k cut site u ev rec bs pl rows n bo arr tx log _ msg fence first aa ak D Site Fetch Call Ex Fe Gap(proj2 L)U P ltac:(lia)Head Bf Copy Arena)as(Words&Slots).
exact(YGc x y site u ev rec tail root stack Chain Nest eq_refl End Words Slots).
Qed.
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
Import QlS SiteTracker QG Qai QbI BBCopy Qah QyX Qac Qbdi Qbbp QY Qet Qy7 Qbh9 QaI Qbr QaR Qcoz QuL QcpF QcpH Qcp4 QcU Qkv QkJ Qjx QcpP QlL Qd5 Qgz QcL3.
Import QcpQ Q1x Qd7 QcpB QcpE QOG Qb3 Qbbk Qgi QlQ Qfb QbR QaG QaP QbF Qb9 Q8S Qcn QJ Qa5 QbRx Qlk Qbb QT Qaa Qao QQ Qap QaA Qa6 QuP QbY QaF Qab.
Import FrameIterationWork.
Import QcpR.
Open Scope N_scope.
Theorem Ykjb input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbO start(cut+1) ->Yq4 start(cut+1) ->YqO start(cut+1) ->YgR start cut ->YgR start(cut+1) ->Yj5Q start cut ->YkjN start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(Ykja input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84.
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YaD YF YR(dec_clock x))as(j&Work).
destruct(classic(YbE(dec_clock x)y j))as[Step|Go].
{ exact(Yj4j input ctxt s0 k cut head x y j D ltac:(unfold cut;lia)U P Seeds Heads Meter Roll H Pre On Run Ony Time Bank Step Old). }
pose proof(Yj5P(dec_clock x)y u j pc(proj1 Ms)Run Work Go Pc Call)as Out.
destruct(classic(Ye5 site b))as[Price|No].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No(YCu(dec_clock x)y j pc b Pc Fetch No W)). }
destruct Price as[Paid|Short].
{ destruct(Yyj _ W)as(J&Ji&_).
exfalso;exact(Yi0e b Ext J Ji(fun E=>Other(or_intror(or_introl E)))Paid). }
destruct Bank as(ev&rec&tail&root&stack&Live0&Nest&Spill&_).
pose proof(proj1 Live0)as(Ev&Cur&_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Chain:YaI x ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(B:YdL site u ev rec).
{ destruct Short as[E|(other&Active&Test)].
- exact(Yfdw site u ev rec b E Fetch Ms Fr Gap Live0 Call).
- change(YE site ev)in Ev;unfold YE in Active,Ev;rewrite Ev in Active;injection Active as<-.
exact(Yg1p site u ev rec b Ms Fr Gap Live0 Test Fetch Call). }
apply(YGc x y site u ev rec tail root stack Chain Nest eq_refl End B).
intros i I;destruct(YA9 ev rec i Fr Gap I)as(A&C).
exact(proj2(Yfdy site u ev rec b Short Fetch Ms Fr Gap(proj1 Live0)Call)_ A C).
Qed.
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
Import QlS SiteTracker QG Qai QbI BBCopy Qah QyX Qac Qbdi Qbbp QY Qet Qy7 Qbh9 QaI Qbr QaR Qcoz QuL QcpF QcpH Qcp4 QcU Qkv QkJ Qjx QcpP QlL Qd5 Qgz QcL3.
Import QcpQ Q1x Qd7 QcpB QcpE QOG Qb3 Qbbk Qgi QlQ Qfb QbR QaG QaP QbF Qb9 Q8S Qcn QJ Qa5 QbRx Qlk Qbb QT Qaa Qao QQ Qap QaA Qa6 QuP QbY QaF Qab.
Import FrameIterationWork.
Import QcpR QcpS QrF QoW QcpJ Qhy QcpT QcpU.
Open Scope N_scope.
Theorem Ykjc input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbO start(cut+1) ->Yq4 start(cut+1) ->YqO start(cut+1) ->YgR start cut ->YgR start(cut+1) ->dispatch_ready 85(YxL cut)start cut ->Yj5a start cut ->YkjN start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Writes Rest.
apply(Ykjb input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After.
destruct(N.eq_dec(w2n b)85)as[Hit|Other85].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Other85). }
destruct(Yyj _ W)as(_&_&_&_&_&_&N1&N2&Skip&NK).
pose proof(Writes head x y j H Pre On Run Ony ltac:(lia)Bank Work pc u b After Go N1 N2(fun G=>Skip(proj1 G))NK Pc Site Call Out Fetch Hit)as Cells.
destruct Bank as(ev&rec&tail&root&stack&Ex&Nest&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaM _ _ _ Nest)as((Fe&Gap&_) &_).
assert(Chain:YaI x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&LL&_&Past&Active&Storage).
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_& (Full&Floors&Own&_) &_&Journal).
destruct(Journal Pre Here site eq_refl)as(_&Floor&_&_& (e&rr&aa&ak&_&_&_&L) &Core&_).
pose proof(proj1(Yho start x bs tx msg fence first Full Floors Own))as Res.
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Ygw x site root stack ev rec tail l Nest eq_refl eq_refl X0)as X.
assert(Eq:Yl site=Yl x)by reflexivity.
pose proof L as((E&_) &T&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YE in E,A;rewrite A in E;injection E as<-.
unfold w2w in Fetch;rewrite Hit in Fetch.
destruct(Yj5X input ctxt s0 k cut site u ev rec bs pl rows n bo arr tx log _ msg fence first tail l aa ak D Site Fetch Call X Fe Gap(proj2 L)U P ltac:(lia) (Cells ev rec Ex Fe Gap)Bf)as(Words&Slots).
exact(YGc x y site u ev rec tail root stack Chain Nest eq_refl End Words Slots).
Qed.
Theorem Ykjd input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbO start(cut+1) ->Yq4 start(cut+1) ->YqO start(cut+1) ->YgR start cut ->YgR start(cut+1) ->dispatch_ready 85(YxL cut)start cut ->dispatch_ready 255 Yva start cut ->Yj5c start cut ->YkjN start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Writes Destroy Rest.
apply(Ykjc input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll Writes).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Other85.
destruct(N.eq_dec(w2n b)255)as[Hit|Other255].
2:{ refine(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After _).
clear -W OtherLog Other93 Other71 NotAcc Other60 Other84 Other85 Other255.
unfold Yj51 in W;cbn[List.In]in W|-*;intuition lia. }
destruct(Yyj _ W)as(_&_&_&_&_&_&N1&N2&Skip&NK).
pose proof(Destroy head x y j H Pre On Run Ony ltac:(lia)Bank Work pc u b After Go N1 N2(fun G=>Skip(proj1 G))NK Pc Site Call Out Fetch Hit)as Cells.
destruct Bank as(ev&rec&tail&root&stack&Ex&Nest&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaM _ _ _ Nest)as((Fe&Gap&_) &_).
assert(Chain:YaI x ev rec tail)by exact(conj Ev(conj Cur Spill)).
unfold w2w in Fetch;rewrite Hit in Fetch.
destruct(Yj5Z input ctxt s0 k site u ev rec cut D U P Site Fetch Call ltac:(lia) (Cells ev rec Ex Fe Gap)Bf Fe Gap)as(Words&Slots).
exact(YGc x y site u ev rec tail root stack Chain Nest eq_refl End Words Slots).
Qed.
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
Import SiteTracker QbI BBCopy QyX Qbdi Qbbp Qet Qy7 Qbh9 QuL QcpF QcpH QcpP QlL Qd5 Qgz QcL3.
Import QcpQ Q1x Qd7 QcpE QOG Qb3 Qbbk Qgi QlQ Qfb QbR QaG QbF Qb9 Q8S Qcn QbRx Qlk Qbb QT Qaa Qao Qa6 QuP QbY QcpR QcpS QrF QoW QcpJ QcpU Qqv Qcp3 Qa3 QaP Qjp QlS Qhy QaQ.
Import QG QJ QaI Qbr QaR Qa5 FrameIterationWork Qcoz QaF Qab Qcp4 Qai QcU Qkv QkJ Qjx Qcp5 Qac QY Qcs QQ Qah QaA Qap QcpB.
Import lemmas.
Import QcpC.
Import QQ FrameIterationWork QaF Qab QaA Qap Qaa Qa6 QJ QG QaI Qbr Qcp4 Qah QY Qcs Qac Qa5 QbF.
Import QlQ QBF Qao Qad Qfb Qaw QaP QcpE Qbbp Qbbu QbR Qgi QcpB Qcn Qlk QcpV.
Open Scope N_scope.
Theorem Ykje input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbO start(cut+1) ->Yq4 start(cut+1) ->YqO start(cut+1) ->YgR start cut ->YgR start(cut+1) ->dispatch_ready 85(YxL cut)start cut ->dispatch_ready 255 Yva start cut ->Y1s start cut ->Yj5f start cut ->YkjN start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Writes Destroy Ready Rest.
apply(Ykjd input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll Writes Destroy).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Kind.
pose proof Bank as(ev&rec&tail&root&stack&Ex&Nest&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
assert(Chain:YaI x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&_).
destruct(Ready head bs pl rows n bo arr tx log buf msg fence first(fun z=>exists owns,YZ z bs tx msg fence first owns/\Yjv head msg owns)H(fun _ A=>A))as(_&_&_&Route&_).
pose proof(proj2(Route x y j Pre On Run Ony ltac:(lia)Bank Work pc u b Pc Site Fetch Call Go Out No W Kind Arena ev rec tail root stack Chain Ex Nest Bf))as Result.
exact(Yj5e start cut x y site u ev rec tail root stack Chain Nest eq_refl End Result(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Kind ev rec tail root stack Chain Nest Ex Bf Result)).
Qed.
End QdLY.
Module QdLZ.
Import QcpY QcTH.
Import Qqv Qd7 Qpk QEb.
Import Lia.
Import ffi.
Import pan_commonProps.
Import List.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory GasLimit.
Import Submission.
Import Qmo.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import QiK Qg1 Qb6 QYQ Qai Qfg QJ QcU QbV Qht QG Qmo QgO Qet Qrq QeD Qd05 Qd07 Qd09 Qq1 Qpk Qq4 QdLX QdLY.
Open Scope N_scope.
Lemma Ykjf input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YnE start(lower+1) ->YXb start lower ->Yrk start(lower+1) ->YB1 start(lower+1) ->YAV start(lower+1) ->YiBR start(lower+1) ->lower+1<=clock start ->YkjN start(lower+1).
Proof.
intros D start U P Hist(Warm&Roll&_)Light Paid Cr Memory.
intro In.
destruct(Ycn _ _ _ U P)as(Up&Pp).
destruct(proj2 Hist(lower+1)ltac:(lia)Up Pp)as(((_&_&Meter) &Sites) &_&NextRoll&_).
destruct(Sites In)as((Seeds&_) &_&_&Heads&_).
pose proof Light as(_&_&Destroy&_&_&Writes&Core).
pose proof(YiGI input ctxt s0 k(lower+1)D U P Warm Core Paid Cr)as Launch.
pose proof(YiOg input ctxt s0 k(lower+1)D U P Warm Light Paid Cr Memory)as Dispatch.
exact(Ykje input ctxt s0 k lower D U P Seeds Heads Meter Roll NextRoll Writes Destroy(YiUl input ctxt s0 k(lower+1)D U P Warm Paid Cr Launch Dispatch) (YjSF input ctxt s0 k(lower+1)D U P Seeds Heads Meter)).
Qed.
Lemma Ykjg input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in meter_steps start ->Yot start ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->lower+1<=clock start ->YkjN start(lower+1).
Proof.
intros D start Steps(T&Full).
pose proof(fun cut U P=>conj(proj1(proj1(Full cut U P)))(proj2(Full cut U P)))as Joint.
intros U P.
destruct(Steps lower U P)as((Core&Se&_) &Sender&Create&Self&Transient&Storage&_&Logs&Destruct&Writes).
pose proof(Y96 start(lower+1)(conj T Full))as HistL.
specialize(Core HistL);specialize(Sender HistL);specialize(Create HistL);specialize(Self HistL);specialize(Transient HistL);specialize(Storage HistL);specialize(Logs HistL);specialize(Destruct HistL);specialize(Writes HistL).
pose proof(conj Logs(conj Destruct Writes))as Other.
pose proof(proj1(proj1(Joint lower U P)))as StepsAt.
destruct(Ycn _ _ _ U P)as(Up&Pp).
assert(Paid:YB1 start(lower+1)).
{ exact(YjSH input ctxt s0 k lower D U P(proj1(proj2(Full lower U P)))Core Sender). }
exact(Ykjf input ctxt s0 k lower D U P HistL(proj2(Full lower U P)) (conj Self(conj Logs(conj Destruct(conj Transient(conj Storage(conj Writes Core))))))Paid Create(proj1(proj2(proj1(Joint lower U P))))).
Qed.
Import QEb.
Import Lia.
Import ffi.
Import pan_commonProps.
Import List.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory GasLimit.
Import Submission.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QAv Qg1 Qai Qfg QJ QcU QgO QiK Qq4 QID Qd1F.
Import QuC Qd0t Qd0q QaR FrameIterationWork Qa5 QaI Qbr.
Import Qd7 Qht QcN Qfe Qdq QtJ Qaw QbV QcH Qb6.
Theorem Ykjh:covered_starts(fun _ _ s0 k=>1<=k ->YkjN(set_clock k s0)1).
Proof.
intros input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good.
destruct(YkK8 input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)as(Sites&Steps&Later&Arrays&Merge).
assert(Metered:Qq4.meter_steps(set_clock k s0)).
{ intros lower U P;destruct(Steps lower U P)as(Core&Sender&Create&Self&Transient&Storage&Paid&Other).
refine((conj Core(conj Sender(conj Create(conj Self(conj Transient(conj Storage(conj _ Other)))))))).
intros Seeds Prior Meter Tr Au;destruct(Ycn _ _ _ U P)as(U1&P1).
apply(YjIO input ctxt s0 k(lower+1+1)D U1 P1).
refine(YjSm input ctxt s0 k D _ lower U P Seeds Prior Meter Tr Au).
intros cut Uc Pc;destruct(Steps cut Uc Pc)as(_&_&_&_&_&_&Pay&_).
exact Pay.
}
pose proof(YjSj input ctxt s0 k D Metered)as History.
destruct(YcE input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)as(M&Sites0&_).
pose proof(Yab _ _ _ D)as Bs.
destruct(Ygb(set_clock k s0)M Bs(Ygc _(proj1 M)Sites0))as(U&P).
destruct(Ycn _ _ _ U P)as(U1&P1).
exact(Ykjg input ctxt s0 k 0 D Metered History U1 P1).
Qed.
End QdLZ.
Module QdLa.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qaq Qav QcB QaV QsH QU QbJ Qab Qbv.
Open Scope N_scope.
Import Qam Ql8 Qcl Qag QaG.
Local Abbreviation root:=Ydl.
Local Abbreviation union:= (Yh guestFn_htab_union_into).
Import Q8Z.
Local Opaque Yi evaluate.
Theorem destination_exists {F}(start en:state 64 F)parent:code start=Yi ->YE start parent ->reached root start union en ->exists dst,Ya en(strlit "dst")dst.
Proof.
intros Code Ev R. destruct deletion_checks as(Decl&Parents&Closed&Sites&Check&Fn).
destruct(Ygd union_header(fun _=>false)named_union Decl Parents root start en union Code eq_refl eq_refl R eq_refl)as(site&caller&At&Edge& [Bad|(f&args&ls&rt&Name&Here&Enter& ->)]).
{ discriminate Bad. }
unfold named_union in Name;apply bool_decide_spec in Name;subst f.
assert(Mark:Yf7V site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
pose proof(YaS _ _ Closed root start site caller Code eq_refl At)as No.
cbn beta in No;rewrite Mark in No;cbn in No;apply Bool.negb_false_iff in No.
pose proof(Yc3 _ _ _ _ _ Code At No)as Found.
rewrite Sites in Found;destruct Found as[<-|[]].
pose proof(eq_trans(proj2(Yaj _ _(proj1 active_writer_table)_ _ _ _ Code Check At))Ev)as E.
destruct Here as[_ ArgsEq];subst args. destruct Enter as(vals&Args&Lookup&_).
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(Ybb(strlit "ev")136))as[tab|]eqn:T;[|discriminate].
destruct(eval caller(YlK 136))as[src|]eqn:S;[|discriminate].
injection Args as<-.
unfold Ybb in T;cbn[eval]in T;rewrite(YdJ caller _ parent 136 E)in T.
cbn[mem_load mem_load_f ValWord is_wf_shape]in T.
destruct(classical_dec _)as[Dom|];[|discriminate T].
rewrite(loaded_word(memory caller)(parent+n2w 136)%w)in T;injection T as<-.
unfold lookup_code in Lookup;rewrite(YJ _ _ Code _ _ At),Fn in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <-|discriminate].
exists(Y8(memory caller)parent 136);reflexivity.
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import QaG QJ Qaf QN QT Qao QQ ProtectedGlobal Qag QcK Qj6 Qcl SiteTracker Qaq QZ.
Import panSem.
Import Qj6 Qdu QpX.
Import QRT QQ3 QaG QU QN QT Qaf QQ QZ ProtectedGlobal Qaq Qat Qae Qab Qao.
Import Qb5f Q9O QaP Qbv Q9u Qb5g Qb5h Qam QaN Qav Qag QcK Q2i QJ.
Import SiteTracker Qr6 QCz.
Import lemmas.
Import QT QN QU Qao QaG Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae.
Import QZ Qaq Qaf.
Import RunInvCont.
Import SiteEm QiY Qav PlacedSites Qro HandlerFam3 Qul Qag CoreSites2 SiteTracker Qam QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import alignment.
Import alist.
Import QT QN QQ QZ Qfx QaG QaI QJ Qaf Qa5 QaR Qab QU.
Import Qao FrameIterationWork.
Import Qer Qam Qag Qcw Qkc QcF Qbs Qae Q2i QQ3 QcK Qaq.
Import extra.
Import QtQ.
Import QQ3.
Import QPR QTG SiteTracker QE7 QeN Qr6 Qzs Ql8 QZ QsH Qao QaG Qaq QQ Qae QN QT QJ QU Qbv Qab Qag.
Import Qj6 Qke Qav.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaP Qao.
Import QZ QaG Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ Qag ProtectedGlobal Qae.
Import Qam Qaq Qaf.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl QaV QcB Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT Qcl QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import Qbv QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qba Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import Qgp QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae QZ Qeg Qav.
Import Classical.
Import QbJ Qkz Qom.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import Qau.
Import Qiq QSz QaT QjZ QCy QRp QRT QcK Qdu Qbs Qaf.
Import Qer QaI FrameIterationWork Qab.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6 Qgp.
Import QIe LinDom LinRel.
Import QEg.
Import QPR Qr6 QU QsH QaG Qao QZ SiteTracker QbR1 QJ QQ QT QN Qbv Qzs ProtectedGlobal.
Import QaP Ql8 QRs QiV QcB QaV Qbr Qaq Qav QaX Qeg Qag Qcl Qba.
Import Qam Q73 Qae QbRb Qcw QbRT QH4 QD2 QbAG Q4Y Q8Z QOh QAZ QBo QgR.
Open Scope N_scope.
Theorem packet_destination {F}(u:state 64 F)child parent prev:mapped u ->YH parent ->w2n child+280<=w2n parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->YE u parent ->Ya u(strlit "child")child ->YCZ u parent prev ->forall en,reached root u union en ->exists dst keys nodes ord cap size stride,Ya en(strlit "dst")dst/\ YnC en dst keys nodes ord cap size stride.
Proof.
intros Mu Fr Above Low Gap Act Ch(tab&keys&nodes&ord&cap&size&stride&Htab&R&Order&Own&Rb&_).
pose proof Fr as(Pf&Roof&_);change(w2n parent+280<=2965299200)in Roof.
assert(Etab:Y8(memory u)parent 136=tab)by(unfold Y8;unfold Yj in Htab;now rewrite Htab).
destruct(ready_heap u tab keys nodes ord cap size stride R)as(hp&Ptr&Limit).
rewrite<-Etab in Own,R,Order.
intros en At;destruct(destination_exists u en parent(proj1 Mu)Act At)as(dst&D).
destruct(Yf7Y u en parent dst(proj1 Mu)Act At D)as(caller&Call&Mem2&Dom2& ->).
destruct(packet_deletion_origin u parent hp Mu Fr Act Ptr Limit(YfQD u parent child Mu Act Ch Above Fr)Own keys nodes ord cap size stride R Order caller Call)as(Field&Keep).
assert(E:Y8(memory caller)parent 136=tab)by(rewrite<-Etab;unfold Y8;now rewrite Field).
rewrite E in D;rewrite Etab in R,Order,Keep.
destruct(Yf6C u en _ hp Mu Ptr Limit At(proj1(proj2(proj2 collection_observers))))as(stop&Ptr' &Lo&Hi).
assert(Re:YnC en tab keys nodes ord cap size stride).
{ refine(YWn u en tab keys nodes ord cap size stride R(YbJ _ _ _ _ At)_ _).
- intros low(h&H&B&_);unfold Yn in Ptr;rewrite Ptr in H;injection H as<-.
exists stop;split;[exact Ptr'|lia].
- intros a A;rewrite Mem2;exact(Keep a A). }
exists tab,keys,nodes,ord,cap,size,stride;exact(conj D Re).
Qed.
End QdLa.
Module QdLb.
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
Import Qxk Qbgj Qzw QbjF Qat Qcw Qaa Qao QaG Qa3 QbjT QY Qbs Qt4 Qlf QvH Qad QHn QU Qab QZ QT QQ Qac QJ QcQP QcQO QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QQ QJ QcQQ QcQO QN QG QaT.
Import words alignment.
Import QcQP Qac QZ QT QU Qcw Qaa Qao QaG QQ QJ QcQZ QcQO QY QN QG Qbs Qad.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QdU QbO Qbb Qiq Qai QN QT QJ QaN Qc4 QQ QY QaX Qad Qah QG QU Qaa QgU QaJ Qby QbX Qab Qau Qfq Qa7.
Import Qha ProtectedGlobal.
Import Qao Qac QaT QZ.
Import panSem.
Import Qat QT QU QQ QQb Qac QJ Qab QN QaT Qad QnN Qao QG Qai QcQ Qa7 Qaa Qau QbaB QY Qah.
Import panProps.
Import QcQP QcQQ QbLn Qiq Qbgh QbXK Qbsc Qbgj Qt4 Qat QZ QT QU Q73 Qcw Qaa Qao QbR QaG QQ QJ Qab QcWu QcWq Q7d QcWt QcQr QcQv QN QG Qa3 Qbs Qad QY Qac QjZ Qjx Qcou Qcos.
Import SiteTracker QbRE Qxk QcQO.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qcos Qcow QbAW Q8Z Qac QaP Qao QQ QRs Q4Y QE7 QeN.
Import SiteTracker Qr6 QZ QT QU.
Import QaG Qab QJ.
Import QPR Ql8 QN QiV Qzs Qt4 Qad Qaa.
Import QuL Qjx Qgc QdKo QbF Qkm QfI Qcs Qa5 QaR QaI Qbr QwA Qwx QqS QyT Qvx QgZ Qfb Qjy Qai Qby FrameIterationWork QbR Qb8.
Open Scope N_scope.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
  Import QdKs QdLa QdLX QcpA QfI QbO QD2.
Lemma exact_site {F}(iter site:state 64 F):follows_route YwW YR iter YmS site ->exists ep,site=set_var(strlit "err2")(ValWord(n2w 0))ep.
Proof.
intros(q1&s1& [= <-] &E1&q2&mid& [= <-] &E2&q3&s3& [= <-] &E3&q4&s4& [= <-] &E4&q5&ep& [= <-] &E5&q6&s6& [= <-] &E6&q7&last& [= <-] &E7&_& ->).
exists s6;inversion E7;subst;match goal with H:eval _ _=Some ?v|- _=>change(Some(ValWord(n2w 0))=Some v)in H;injection H as<-;reflexivity end.
Qed.
Theorem finish_destination input ctxt s0 k(fin u en:T):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgR start 1 ->YkjN start 1 ->(exists r z,evaluate(QG.entry_call,start)=(r,z) /\ 2<=clock z) ->YC QG.entry_call start(0+1) ->YB QG.entry_call start(0+1) ->Ykhd start ->Ykhe start ->reached QG.entry_call start Qcw.finish_body fin ->2<=clock fin ->reached Qcw.finish_body fin Ydl u ->reached Ydl u(Yh guestFn_htab_union_into)en ->exists dst keys nodes ord cap size stride,Ya en(strlit "dst")dst/\ YnC en dst keys nodes ord cap size stride.
Proof.
intros D start Heads Price(r&z&Top&Ztime)U P Live Stop Fin Fclk Vu Ven.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(proj1 M)as C.
destruct(YdCd start fin C Fin)as(head&pre&site&Head&Prefix&On&Route&Edge&Fs).
pose proof(reached_trans _ _ _ _ _ _ Head(Yck head pre Prefix))as Loop.
destruct(Ye8 pre On)as(w&G&Nz&Tick).
assert(Iter:reached QG.entry_call start YR(dec_clock pre))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Nz Tick)).
pose proof(reached_child _ _ _ _ _ _(YdG _ _ _ _ _ Route)Edge)as Visit.
assert(Late:2<=clock pre)by(pose proof(Yay _ _ _ _ Visit)as Q;change(clock fin<=clock pre-1)in Q;lia).
pose proof(path_mapped _ _ _ _ M Loop)as Mp.
assert(Ci:code(dec_clock pre)=Yi)by exact(proj1 Mp).
assert(Hi:forall a,w2n Yy<=w2n a ->memory fin a=memory pre a)by(intros a A;exact(YiEP input ctxt s0 k 1 head pre site fin a D Heads Late Head Prefix On Iter Route Edge A)).
pose proof(Ydxt _ _(strlit "cur_cont")ltac:(cbn;tauto)Ci Visit)as Kc;change(FLOOKUP(globals fin)(strlit "cur_cont")=FLOOKUP(globals pre)(strlit "cur_cont"))in Kc.
pose proof(Ydxe _ _(strlit "ev")ltac:(left;reflexivity)Ci Visit)as Ke;change(FLOOKUP(globals fin)(strlit "ev")=FLOOKUP(globals pre)(strlit "ev"))in Ke.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(classic(YmV head))as[Done|Open].
{ exfalso;destruct(Stop head pre Head Prefix On Late Done)as((ev0&rec0&_&Cur0&Tag) & ->).
assert(LowC:1<=clock head)by(change(2<=clock head)in Late;lia).
destruct(Yj2G input ctxt s0 k head(0+1)rec0 D U P Head LowC Cur0)as(Lo&Up).
destruct(YZZ start fin rec0 C Fin(eq_trans Kc Cur0))as(kd&Kd&Nk).
unfold Yj in Kd,Tag;rewrite Hi in Kd by(change(w2n Yy)with scratchStart;rewrite Yo by lia;lia).
change(memory head(rec0+n2w 16)%w=panSem.Word kd)in Kd;rewrite Tag in Kd;injection Kd as<-;apply Nk;reflexivity. }
destruct(Live head pre Head Prefix On Late Open)as(Bank& (_&Full)).
pose proof Bank as Bank0.
destruct Bank as(child&rec&tail&root&stack&Ex&N&Ch&Lc&Pk&PB&fp&Fm&Buf).
pose proof(proj1 Ex)as(Ev&Cur&_).
pose proof(YcS _ _ _ Ex)as Rlo.
pose proof(proj1(YaM _ _ _ N))as Geo.
pose proof(proj1 Geo)as Fc;pose proof(proj1(proj2 Geo))as Gap.
pose proof Fc as(FcLo&FcHi&_);change(w2n child+280<=2965299200)in FcHi.
assert(CurF:FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Kc;exact Cur).
assert(ActF:YE fin child)by(unfold YE;rewrite Ke;exact Ev).
destruct(YZZ start fin rec C Fin CurF)as(kd&Kd&Nk).
assert(KdP:Yj pre rec 16=panSem.Word kd).
{ unfold Yj in Kd|-*;rewrite<-Kd;symmetry;apply Hi;change(w2n Yy)with scratchStart;rewrite Yo by lia;lia. }
assert(K:Yj pre rec 16<>panSem.Word(n2w 0))by(rewrite KdP;intros Z;apply Nk;injection Z as Z;exact Z).
destruct(Yg6i pre child rec tail root stack fp Ex N Ch Pk Fm Buf K)as(parent&prev&rest&base&sp&cap& -> &_&_&_&_&_&G0&_&Fp&Gp0&Gp1&Sc&_).
assert(Chain:YaI pre child rec((parent,prev)::rest))by exact(conj Ev(conj Cur Ch)).
pose proof(path_mapped _ _ _ _ M Fin)as Mf.
assert(Par:Yj fin rec 0=panSem.Word parent).
{ unfold Yj in G0|-*;rewrite Hi;[exact G0|change(w2n Yy)with scratchStart;rewrite Yo by lia;lia]. }
pose proof(QAZ.YieL fin u _(proj1 Mf)Vu(proj1 QAZ.YieM))as Lu.
destruct(Ykha fin u rec kd child parent Par CurF Kd ActF Lu)as(Flag&Kid&ActU&sn&m&v&ww&Psn&Fsn&Ks&Pre&Skip&Eq).
destruct(exact_site _ _ Route)as(ep0& ->).
destruct(evaluate(Qcw.finish_body,fin))as[rr zz]eqn:Run.
pose proof(Ya7 _ _ _ _ _ _ _ _ Fin Top Run)as End.
pose proof(proj2(Price head pre Head Prefix On Late Bank0)child rec parent prev rest Chain ep0 fin rr zz Route Edge Run ltac:(lia))as Ready.
exact(packet_destination u child parent prev(path_mapped _ _ _ _ Mf Vu)Fp ltac:(lia)Sc Gp1 ActU Kid(Yfg _ _ _(Yj4e fin u parent prev Ready Lu))en Ven).
Qed.
End QdLb.
Module QdLc.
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
Import QT QU QN Qap QaA QAK Qej QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QhS Qad QN QT Qa6 Qao Qbb Qn4.
Import alignment.
Import QbY Qc6 QcL QaK Qar Q7P.
  Theorem Ykji {F}(s t:state 64 F)(tab heap nodes:word 64)cap stride ret k:mapped s ->Ya s(strlit "t")tab ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->Yao s tab 80(n2w cap) ->Yao s tab 8(n2w stride) ->Yao s tab 40 nodes ->aligned 3 nodes ->YU tab 88 nodes((cap+1)*32) -> ((w2n Yy<=w2n nodes/\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->Yj8 cap stride ->Ykk cap stride ->evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->source_work YF(Yh guestFn_htab_grow)s=Some k ->forall C,96<=C ->k+C*room t<=471+C*room s.
Proof.
intros M T H L B End Cap Size Ns A Sep Place Fit Big Run Work C Rate.
pose proof(Yaaa s t tab cap stride ret k M T(proj1 Cap) (proj2 Cap) (proj1 Size) (proj2 Size)Fit Run Work)as Price.
unfold YaaY in Price.
destruct(Yf5B s t tab heap nodes cap stride ret(proj1 M)T H L B End Cap Size Ns A Sep Place Fit Big Run)as(ns&os&hp&_&_&_&Keys&Nodes&Ord&Lim&_&_&_&Ptr&_).
rewrite(Yv7 s heap H L),(Yv7 t hp Ptr Lim).
clear - Keys Nodes Ord Lim Price Rate.
assert(Units:forall n,Yt6 n<=n)by(intros n;unfold Yt6;lia).
pose proof Units as U.
pose proof(U((cap+1)*stride)).
pose proof(U((cap+1)*32)).
pose proof(U((cap+1)*8)).
assert(D:((cap+1)*(stride+40)) + (1+(w2n Yy-w2n hp)) <=1+(w2n Yy-w2n heap))by lia.
pose proof(N.mul_le_mono_l _ _ C D)as Pay.
rewrite N.mul_add_distr_l in Pay.
pose proof(N.mul_le_mono_r _ _(((cap+1)*(stride+40)))Rate)as Paid.
lia.
Qed.
End QdLc.
Module QdLd.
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
Import QT QU QN Qbb QaZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QqB Qbb Qap QaA Qr7 Qib QZ QbY Qbe QlH QoR QQ QcE QhS Qbc Qao Qej.
Import Qae Qad Qn4 Qrw Qc6 QcL QaK Qar QdLc QdJq.
Import alignment.
Definition scratch_room {F}(s:state 64 F)(tab heap:word 64)cap:=w2n Yy<=w2n tab/\w2n tab+88<=dimword 64/\exists nodes,Yao s tab 40 nodes/\aligned 3 nodes=true/\YU tab 88 nodes((cap+1)*32) /\ ((w2n Yy<=w2n nodes/\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap).
Lemma Ykjj {F} (s t:state 64 F)tab heap cap stride k:mapped s ->Ya s(strlit "t")tab ->memaddrs s(tab+n2w 80)%w ->Yj s tab 80=panSem.Word(n2w cap) ->memaddrs s(tab+n2w 8)%w ->Yj s tab 8=panSem.Word(n2w stride) ->Yj8 cap stride ->Ykk cap stride ->Yn s heap ->scratch_room s tab heap cap ->w2n heap<=w2n Yy ->evaluate(Yvb,s)=(None,t) ->source_work YF Yvb s=Some k ->forall rate,96<=rate ->k+rate*room t<=473+rate*room s.
Proof.
intros M T Dc C Ds S Fit Big Hp B Lim E W rate R12;unfold Yvb in E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
cbn[extra.OPT_MMAP eval]in E,W;rewrite T in E,W;cbn[option.OPTION_BIND Basics.compose]in E,W.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in E,W;rewrite(proj1 M),Fn in E,W;destruct(_&&_)%bool;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in*end.
destruct(evaluate(Yh guestFn_htab_grow,entry))as[[r|]z]eqn:R;[destruct r|];try discriminate E.
destruct(YaD YF(Yh guestFn_htab_grow)entry)as(j&J);rewrite J in W;injection W as<-.
destruct B as(Hi&End&ns&Slot&A&Sep&Place).
pose proof(Ykji entry z tab heap ns cap stride _ j M ltac:(reflexivity)Hp Lim Hi End(conj Dc C) (conj Ds S)Slot A Sep Place Fit Big R J rate R12)as Bound.
destruct(negb _)in E;[discriminate E|injection E as<-].
change(2+(j+0)+rate*room z<=473+rate*room entry);lia.
Qed.
Lemma Ykjk {F} (s t:state 64 F)tab heap cap stride ret k:mapped s ->Ya s(strlit "t")tab ->memaddrs s(tab+n2w 80)%w ->Yj s tab 80=panSem.Word(n2w cap) ->memaddrs s(tab+n2w 8)%w ->Yj s tab 8=panSem.Word(n2w stride) ->Yj8 cap stride ->Ykk cap stride ->Yn s heap ->scratch_room s tab heap cap ->w2n heap<=w2n Yy ->eval s YA2=Some(ValWord(n2w 1)) ->let p:=Seq(If YA2 Yvb panLang.Skip)YabY in evaluate(p,s)=(Some(panSem.Return ret),t) ->source_work YF p s=Some k ->forall rate,96<=rate ->k+rate*room t<=496+rate*room s.
Proof.
intros M T Dc C Ds S Fit Big Hp Low Lim G p E W rate Rate.
destruct(YaaU _ _ _ _ _ _(fun a b v R=>YiI(If YA2 Yvb panLang.Skip)eq_refl a b _ R)E W)as(u&j&h&Guard&J&End&H& ->).
pose proof(YI _ _ _ _ Guard M)as Mu.
assert(Hs:has_heap s)by(exists 0,heap;split;[exact Hp|lia]).
pose proof(proj2(YeC(If YA2 Yvb panLang.Skip)s u _ ltac:(vm_compute;reflexivity)M Hs Guard eq_refl))as Hu.
pose proof(proj1(YeC YabY u t _ ltac:(vm_compute;reflexivity)Mu Hu End eq_refl))as Lt.
pose proof(N.mul_le_mono_l _ _ rate Lt)as Lr.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite G in Guard.
rewrite YaW in J;cbn[work_layer]in J;rewrite G in J.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard,J.
rewrite<-YaW in J;destruct(YaD YF Yvb s)as(a&A);rewrite A in J;injection J as<-.
pose proof(Ykjj _ _ _ heap cap stride _ M T Dc C Ds S Fit Big Hp Low Lim Guard A rate Rate)as Cost.
pose proof(YeF _ Yzf _ _(eq_refl:Ydr Yvu YabY=Some 15)u _ _ _ Mu End ltac:(discriminate)H)as Last.
change(1+(7+a+h)+rate*room t<=496+rate*room s);lia.
Qed.
Theorem Ykjl {F} (s t:state 64 F)tab free next heap cap stride ret k:mapped s ->Ya s(strlit "t")tab -> (forall off w,(off,w)=(72,free) \/ (off,w)=(64,next) \/ (off,w)=(80,n2w cap) \/ (off,w)=(8,n2w stride) ->memaddrs s(tab+n2w off)%w/\ Yj s tab off=panSem.Word w) ->cap<dimword 64 ->Yj8 cap stride ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->source_work YF(Yh guestFn_htab_new_node)s=Some k ->Ykk cap stride ->Yn s heap ->scratch_room s tab heap cap ->w2n heap<=w2n Yy ->forall rate,96<=rate ->k+rate*room t<=512+rate*room s.
Proof.
intros M T Fields Small Fits E W Big Hp Low Lim rate Rate.
assert(Hs:has_heap s)by(exists 0,heap;split;[exact Hp|lia]).
pose proof(N.mul_le_mono_l _ _ rate(proj1(YeC(Yh guestFn_htab_new_node)s t _ ltac:(vm_compute;reflexivity)M Hs E eq_refl)))as Drop.
destruct(Fields _ _(or_introl eq_refl))as(Df&Fv).
destruct(Fields _ _(or_intror(or_introl eq_refl)))as(Dn&Nv).
destruct(Fields _ _(or_intror(or_intror(or_introl eq_refl))))as(Dc&Cv).
destruct(Fields _ _(or_intror(or_intror(or_intror eq_refl))))as(Ds&Sv).
rewrite Yaba in E,W.
destruct(YPd _ _ _ _ _ _ _ _ E W)as(f&last&a&Read&Body&A&Loc1& ->).
rewrite(Ydv _ _ _ _ T Df Fv)in Read;injection Read as<-.
set(one:=set_var(strlit "f") (ValWord free)s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(F1:Ya one(strlit "f")free)by apply YaT.
destruct(bool_decide(free=n2w 0))eqn:Z.
- apply bool_decide_spec in Z;subst free.
assert(G:eval one YI8=Some(ValWord(n2w 0)))by(cbn[YI8 eval];rewrite F1;reflexivity).
destruct(Yabb _ _ _ _ _ _ _ G Body A)as(b&Rest&B& ->).
destruct(YPd _ _ _ _ _ _ _ _ Rest B)as(v&u&c&Read&End&C&Loc2& ->).
change(eval one(YeX 64)=Some v)in Read;rewrite(Ydv _ _ _ _ T1 Dn Nv)in Read;injection Read as<-.
set(two:=set_var(strlit "next") (ValWord next)one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
assert(N2:Ya two(strlit "next")next)by apply YaT.
assert(Test:eval two YA2=Some(ValWord(if cap<?w2n next then n2w 1 else n2w 0))).
{ unfold YA2;cbn[eval];rewrite(Ydv two tab 80 _ T2 Dc Cv),N2;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,(N.mod_small _ _ Small);reflexivity. }
destruct(cap<?w2n next).
+pose proof(Ykjk two u tab heap cap stride ret c M T2 Dc Cv Ds Sv Fits Big Hp Low Lim Test End C rate Rate).
rewrite Loc1,Loc2;change(5+(6+(5+c))+rate*room u<=512+rate*room two);lia.
+destruct(Yabb _ _ _ _ _ _ _ Test End C)as(d&Fin&D& ->).
pose proof(YeF _ Yzf _ _(eq_refl:Ydr Yvu YabY=Some 15)two _ _ _ M Fin ltac:(discriminate)D).
change(5+(6+(5+(9+d)))+rate*room t<=512+rate*room s);lia.
- assert(G:eval one YI8=Some(ValWord(n2w 1)))by(cbn[YI8 eval];rewrite F1;cbn[ValWord word_cmp];rewrite Z;reflexivity).
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body]in Body;rewrite G in Body.
rewrite YaW in A;cbn[work_layer]in A;rewrite(evaluate_eqn(If _ _ _))in A;cbn[evaluate_body]in A;rewrite G in A.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Body,A.
destruct(evaluate(YabX,one))as[[r|]u]eqn:R;[injection Body as -> ->|exact(False_ind _(Yabc one u R))].
rewrite<-YaW in A;destruct(YaD YF YabX one)as(j&J);rewrite J in A;injection A as<-.
pose proof(YeF _ Yzf _ _(eq_refl:Ydr Yvu YabX=Some 21)one _ _ _ M R ltac:(discriminate)J).
change(5+(1+(4+j))+rate*room t<=512+rate*room s);lia.
Qed.
End QdLd.
Module QdLe.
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
Import QT QU QN Qap QaA QAK Qej QQ Qbe QlH QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QhS Qad QN QT QaZ Qao Qbb Qgv Qem Qn4 QcL Qc6 QbY QdJr QdLd QbA3 QaDh Qa6.
Lemma Ykjm {F} (s t:state 64 F)tab free next cap stride q ret k n heap rate:Ykk cap stride ->Yn s heap ->scratch_room s tab heap cap ->w2n heap<=w2n Yy ->96<=rate ->floor_ok q=true ->mapped s ->Ya s(strlit "t")tab ->Ydt s tab free next cap stride ->cap<dimword 64 ->Yj8 cap stride -> (forall(entry z:state 64 F)idx,mapped entry ->Ya entry(strlit "t")tab ->memory entry=memory s ->memaddrs entry=memaddrs s ->globals entry=globals s ->evaluate(Yh guestFn_htab_new_node,entry)=(Some(panSem.Return idx),z) ->let cont:=set_var(strlit "n")idx(set_locals(locals s)z)in forall u h,evaluate(q,cont)=(Some(panSem.Return ret),u) ->source_work YF q cont=Some h ->h<=n) ->let p:=DecCall(strlit "n")One(strlit "htab_new_node") [Var Local(strlit "t")]q in evaluate(p,s)=(Some(panSem.Return ret),t) ->source_work YF p s=Some k ->k+rate*room t<=2+512+n+rate*room s.
Proof.
intros Big Hp Low Lim C Fl M T Head Fit Sizes Post p E W.
destruct(bind_credit _ _ _ _ _ _ _ _ _ E W)as(vs&b&ls&rt&val&z&u&j&h&A&L&Call&J&Tail&H&End& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(Ykjl entry z tab free next heap cap stride val j M ltac:(reflexivity)Head Fit Sizes Call J Big Hp Low Lim rate C)as Price.
assert(Hs:has_heap entry)by(exists 0,heap;split;[exact Hp|lia]).
pose proof(proj2(YeC(Yh guestFn_htab_new_node)entry z _ ltac:(vm_compute;reflexivity)M Hs Call eq_refl))as Hz.
pose proof(YI _ entry _ _ Call M)as Mz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st)in*end.
pose proof(N.mul_le_mono_l _ _ rate(proj1(YeC q cont u _ Fl Mz Hz Tail eq_refl)))as Drop.
change(rate*room u<=rate*room z)in Drop.
pose proof(Post entry z val M ltac:(reflexivity)eq_refl eq_refl eq_refl Call u h Tail H).
rewrite End;change(2+(j+h)+rate*room u<=2+512+n+rate*room entry);lia.
Qed.
Theorem Ykjn {F} (s t:state 64 F)tab heap next cap stride size ret k:let free:word 64:=n2w 0 in mapped s ->Ya s(strlit "t")tab ->Ydt s tab free next cap stride ->Yn s heap ->scratch_room s tab heap cap ->w2n heap<=w2n Yy ->memaddrs s(tab+n2w 0)%w ->Yj s tab 0=panSem.Word(n2w size) ->cap<dimword 64 ->size+32<dimword 64 ->Yj8 cap stride ->Ykk cap stride ->evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->source_work YF(Yh guestFn_htab_new_leaf)s=Some k ->forall rate,96<=rate ->k+rate*room t<=643+96*Yt6 size+rate*room s.
Proof.
intros free Map T Header Hp Low Lim D Len Small Size Fits Large E W.
intros rate C;rewrite Y5y in E,W.
replace(643+96*Yt6 size)with(2+512+(129+96*Yt6 size))by lia.
eapply(Ykjm s t tab free next cap stride Y3B ret k _ heap rate Large Hp Low Lim C ltac:(vm_compute;reflexivity)Map T Header Small Fits);[|exact E|exact W].
intros entry z idx M Te Mem Dom Gl Run;cbv zeta;intros u h End Cost.
assert(Hd:Ydt entry tab free next cap stride).
{ intros off w O;unfold Yj;rewrite Dom,Mem;exact(Header off w O). }
assert(Hp':Yn entry heap)by(unfold Yn;rewrite Gl;exact Hp).
destruct Low as(Hi&Rt&_).
assert(Equal:Yj z tab 0=Yj entry tab 0).
{ apply(Yf4c entry z tab heap cap stride next idx(proj1 M)Te Hd Hp' Lim Hi Rt Small Fits Large Run).
- rewrite(proj1 WORD_ADD_0);exact Hi.
- intros off O Eq;unfold YHb in O;apply Ydy in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
lazymatch type of End with evaluate(_,?st)=_=>set(cont:=st)in*end.
assert(Tc:Ya cont(strlit "t")tab)by(unfold cont,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Dc:memaddrs cont(tab+n2w 0)%w)by(change(memaddrs z(tab+n2w 0)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Run)),Dom;exact D).
assert(Lc:Yj cont tab 0=panSem.Word(n2w size))by(change(Yj z tab 0=panSem.Word(n2w size));rewrite Equal;unfold Yj;rewrite Mem;exact Len).
exact(YaZE cont tab size(YI _ _ _ _ Run M)Tc Dc Lc Size _ _ _ End ltac:(discriminate)Cost).
Qed.
Theorem Ykjo {F} (s t:state 64 F)tab free next cap stride ret k:mapped s ->Ya s(strlit "t")tab ->Ydt s tab free next cap stride ->cap<dimword 64 ->Yj8 cap stride ->evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->source_work YF(Yh guestFn_htab_new_internal)s=Some k ->forall heap rate,Ykk cap stride ->Yn s heap ->scratch_room s tab heap cap ->w2n heap<=w2n Yy ->96<=rate ->k+rate*room t<=557+rate*room s.
Proof.
intros M T Fields Fit Sizes E W heap rate Big Hp Low Lim C.
eapply(Ykjm s t tab free next cap stride Yabd ret k 43 heap rate Big Hp Low Lim C ltac:(vm_compute;reflexivity)M T Fields Fit Sizes);[|exact E|exact W].
intros entry z idx Map _ _ _ _ Call;cbv zeta;intros u h End Work.
pose proof(YI _ _ _ _ Call Map)as Mz.
lazymatch type of End with evaluate(_,?st)=_=>exact(YeF Yvu Yzf _ _ Yabe st _ _ _ Mz End ltac:(discriminate)Work)end.
Qed.
End QdLe.
Module QdLf.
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
Import QT QU QN Qap QaA QAK Qej QQ Qbe QlH QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QhS Qad QN QT Qa6 Qao Qbb Qgv Qem Qn4 QyN.
Import QdJr QcL Qc6 QdLd QdLe QXj Qayr.
Theorem Ykjp {F} (s t:state 64 F)tab free next cap stride ret k:mapped s ->Ya s(strlit "t")tab ->Ydt s tab free next cap stride ->cap<dimword 64 ->Yj8 cap stride ->evaluate(Ypm,s)=(Some(panSem.Return ret),t) ->source_work YF Ypm s=Some k ->forall heap rate,Ykk cap stride ->Yn s heap ->scratch_room s tab heap cap ->w2n heap<=w2n Yy ->96<=rate ->k+rate*room t<=653+rate*room s.
Proof.
intros M T Head Fit Sizes E W heap rate Big Hp Low Lim C.
change Ypm with(DecCall(strlit "ni")One(strlit "htab_new_internal") [Var Local(strlit "t");Var Local(strlit "d")]Yvd)in E,W.
destruct(bind_credit _ _ _ _ _ _ _ _ _ E W)as(vs&b&ls&sh&val&z&u&j&h&A&L&Call&J&Tail&H&End& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;destruct(FLOOKUP(locals s) (strlit "d"));try discriminate A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(Ykjo st z tab free next cap stride val j M eq_refl Head Fit Sizes Call J heap rate Big Hp Low Lim C)as ACost;pose proof(YI _ st _ _ Call M)as Map end.
lazymatch type of Tail with evaluate(_,?st)=_=>pose proof(YeF Yvu Yzf Yvd 93 Yabg st _ _ _ Map Tail ltac:(discriminate)H)as Relink end.
assert(Hs:has_heap s)by(exists 0,heap;split;[exact Hp|lia]).
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(proj2(YeC(Yh guestFn_htab_new_internal)st z _ ltac:(vm_compute;reflexivity)M Hs Call eq_refl))as Hz end.
lazymatch type of Tail with evaluate(_,?st)=_=>pose proof(N.mul_le_mono_l _ _ rate(proj1(YeC Yvd st u _ ltac:(vm_compute;reflexivity)Map Hz Tail eq_refl)))as Drop end.
change(rate*room u<=rate*room z)in Drop.
change(j+rate*room z<=557+rate*room s)in ACost.
rewrite End;change(3+(j+h)+rate*room u<=653+rate*room s);lia.
Qed.
Theorem Ykjq {F} (s t:state 64 F)tab heap next cap stride size ret k keys nodes ord pos value:mapped s ->Ya s(strlit "t")tab ->Ydt s tab(n2w 0)next cap stride ->Yn s heap ->scratch_room s tab heap cap ->w2n heap<=w2n Yy ->memaddrs s(tab+n2w 0)%w ->Yj s tab 0=panSem.Word(n2w size) ->cap<dimword 64 ->size+32<dimword 64 ->Yj8 cap stride ->Ykk cap stride ->w2n next<=cap ->w2n pos<cap ->Ynt s tab keys nodes ord pos size stride cap ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Ykg,s)=(Some(panSem.Return ret),t) ->source_work YF Ykg s=Some k ->forall rate,96<=rate ->k+rate*room t<=1300+96*Yt6 size+rate*room s.
Proof.
intros M T Head Hp Low Lim D Cell Small Size Fit Large Bound Ps Lay V E W rate C.
change Ykg with(DecCall(strlit "nl")One(strlit "htab_new_leaf") [Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Ypm)in E,W.
destruct(bind_credit _ _ _ _ _ _ _ _ _ E W)as(vs&b&ls&sh&val&z&u&j&h&A&L&Call&J&Tail&H&End& ->).
pose proof A as Args;pose proof L as Lookup.
cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A.
destruct(FLOOKUP(locals s) (strlit "key"));try discriminate A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(Ykjn entry z tab heap next cap stride size val j M eq_refl Head Hp Low Lim D Cell Small Size Fit Large Call J rate C)as Leaf.
destruct(YeU1 entry z tab next size stride keys nodes ord pos cap value val M eq_refl eq_refl Head Bound Ps Lay Call)as(_&_&_&Gz&After&Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st)in*end.
assert(Tc:Ya cont(strlit "t")tab)by(unfold cont,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Hs:has_heap entry)by(exists 0,heap;split;[exact Hp|lia]).
destruct(YeC(Yh guestFn_htab_new_leaf)entry z _ ltac:(vm_compute;reflexivity)M Hs Call eq_refl)as(Down&lo&stop&Post&_&Max).
rewrite(Yv7 z stop Post Max),(Yv7 entry heap Hp Lim)in Down.
assert(Low2:scratch_room cont tab stop cap).
{ destruct Low as(Hi&R&ns&Slot&A1&Sep&Place).
pose proof Lay as(_&_&_&_&_&_&_&_&_&Ns&_).
assert(ns=nodes)by(destruct Slot as(_&X);destruct Ns as(_&Y);rewrite Y in X;congruence).
subst ns;destruct Layout as(_&_&_&_&_&_&_&_&_&Vn&_).
split;[exact Hi|split;[exact R|exists nodes;split;[exact Vn|split;[exact A1|split;[exact Sep|]]]]].
destruct Place;[left;assumption|right;lia]. }
pose proof(Ykjp cont u tab(n2w 0) (next+n2w 1)%w cap stride ret h(YI _ entry _ _ Call M)Tc After Small Fit Tail H stop rate Large Post Low2 Max C)as Internal.
change(h+rate*room u<=653+rate*room z)in Internal.
rewrite End;change(4+(j+h)+rate*room u<=1300+96*Yt6 size+rate*room entry);lia.
Qed.
End QdLf.
Module QdLg.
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
Import QQ Qap QaA QT QU QN QdP QNL QaR QwQ QAh QyN Qej Qem Qae QaK Q1H Qad Qr7 QZ Qab Qa37 QdJq Qc6 QAK.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdJt QdLd QdLf QXj Qrr QD2.
Theorem scratch_setup_credit {F} (s t:state 64 F)tail nodes root ret k:mapped s ->eval s(YxP 40)=Some(ValWord nodes) ->eval s(YxP 56)=Some(ValWord root) ->evaluate(YFY tail,s)=(Some(panSem.Return ret),t) ->source_work YF(YFY tail)s=Some k ->exists(u fin:state 64 F)h,mapped u/\ Yl u=Yl s/\ FLOOKUP(locals u)(strlit "t")=FLOOKUP(locals s)(strlit "t") /\ FLOOKUP(locals u)(strlit "value")=FLOOKUP(locals s)(strlit "value") /\ evaluate(tail,u)=(Some(panSem.Return ret),fin) /\ source_work YF tail u=Some h/\ room t=room fin/\ k<=13+Yhvs+h.
Proof.
intros M Nodes Root E W.
destruct(YPd _ _ _ _ _ _ _ _ E W)as(n&last&a&Read&Body&A&R1& ->).
change(eval s(YxP 40)=Some n)in Read;rewrite Nodes in Read;injection Read as<-.
destruct(YPd _ _ _ _ _ _ _ _ Body A)as(zero&next&b& [= <-] &More&B&R2& ->).
destruct(YPd _ _ _ _ _ _ _ _ More B)as(i&fin&c&Read&Run&C&R3& ->).
change(eval(set_var(strlit "p") (ValWord(n2w 0)) (set_var(strlit "nodes") (ValWord nodes)s)) (YxP 56)=Some i)in Read.
assert(Eq:eval(set_var(strlit "p") (ValWord(n2w 0)) (set_var(strlit "nodes") (ValWord nodes)s)) (YxP 56)=eval s(YxP 56))by(unfold YxP;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite Eq,Root in Read;injection Read as<-.
set(entry:=YabR s nodes root)in*.
destruct(YaaU _ _ _ _ _ _(@YacT F)Run C)as(u&j&h&Loop&J&End&H& ->).
pose proof(Yhvt entry None u j M Loop ltac:(discriminate)J)as Cost.
pose proof(proj1(YacS(strlit "t")Ys0 eq_refl entry u _ Loop)I)as Obs.
pose proof(proj1(YacS(strlit "value")Ys0 eq_refl entry u _ Loop)I)as Val.
unfold YacO in Obs,Val;pose proof(f_equal fst Obs)as Frame;pose proof(f_equal snd Obs)as Table;pose proof(f_equal snd Val)as Value;cbn[fst snd]in Frame,Table,Value.
unfold entry,YabR in Table,Value;cbn[set_var set_locals locals]in Table,Value;try rewrite !FLOOKUP_UPDATE in Table;try rewrite !FLOOKUP_UPDATE in Value.
exists u,fin,h;split;[exact(YI _ entry _ _ Loop M)|split;[exact Frame|split;[exact Table|split;[exact Value|split;[exact End|split;[exact H|]]]]]].
split;[congruence|].
change(5+(2+(5+(1+(j+h))))<=13+Yhvs+h);lia.
Qed.
Definition scratch_insert_fee size:=option_map(fun p=>8+p+(13+Yhvs)+(1300+96*Yt6 size)) (Yab7 size).
Theorem scratch_new_key_credit {F} (s t:state 64 F)tab heap idx size stride keys nodes order pos cap root value ret k price:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "klen") (n2w size) ->size*8<dimword 64 ->Yao s tab 56 root ->Ydt s tab(n2w 0)idx cap stride ->Yn s heap ->scratch_room s tab heap cap ->w2n heap<=w2n Yy ->2<=cap ->w2n idx<=cap ->w2n pos<cap ->cap<134217728 ->stride<1048576 ->Ynt s tab keys nodes order pos size stride cap ->scratch_insert_fee size=Some price ->evaluate(YacU,s)=(Some(panSem.Return ret),t) ->source_work YF YacU s=Some k ->forall rate,96<=rate ->k+rate*room t<=price+rate*room s.
Proof.
intros M T V K Wbit(Dr&R)Head Hp Low Limit Min Next Pos Cap Wide Layout Quote E W.
intros rate Rate;unfold scratch_insert_fee in Quote;destruct(Yab7 size)as[p|]eqn:Price;try discriminate Quote.
change(Some(8+p+(13+Yhvs)+(1300+96*Yt6 size))=Some price)in Quote.
assert(P:price=8+p+(13+Yhvs)+(1300+96*Yt6 size))by congruence.
destruct(YkZE _ _ _ _ _ _ _ M K Wbit Price E W)as(cont&z&d&j&Same&D&Bound&Map&Setup&J&R1&Search).
set(st:=set_clock(clock cont) (set_var(strlit "d") (ValWord d)s))in*.
assert(Ts:Ya st(strlit "t")tab)by(unfold st,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
pose proof Layout as(_&_&_&_&_&_&_&_&_& (Dn&N) &_).
rewrite Same in Setup,J,D,Map.
destruct(scratch_setup_credit st z Ykg nodes root ret j Map(Ydv st tab 40 nodes Ts Dn N) (Ydv st tab 56 root Ts Dr R)Setup J)as(u&fin&h&Mu&Frame&Tu&Vu&Alloc&H&R2&Prefix).
change(Yl u=Yl s)in Frame.
assert(Mem:memory u=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Globals:globals u=globals s)by exact(f_equal(@globals 64 F)Frame).
assert(Tu':Ya u(strlit "t")tab)by(unfold Ya;rewrite Tu;exact Ts).
assert(Vu':FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite Vu;unfold st;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Hu:Ydt u tab(n2w 0)idx cap stride)by(unfold Ydt,Yj in*;rewrite Mem,Dom;exact Head).
assert(Lu:Ynt u tab keys nodes order pos size stride cap)by(unfold Ynt,Yao,Yj in*;rewrite Mem,Dom;exact Layout).
destruct(Yf5Q cap stride Cap Wide)as(Fit&Large).
assert(Lo:scratch_room u tab heap cap)by(unfold scratch_room,Yao,Yj in*;rewrite Mem,Dom;exact Low).
pose proof Lu as(_&_&_&_&Sz&_& (D0&Len) &_).
pose proof(Ykjq u fin tab heap idx cap stride size ret h keys nodes order pos value Mu Tu' Hu ltac:(unfold Yn;rewrite Globals;exact Hp)Lo Limit D0 Len ltac:(change(cap<18446744073709551616);lia)Sz Fit Large Next Pos Lu Vu' Alloc H rate Rate)as Cost.
assert(Eq:room u=room s)by(unfold room;rewrite Globals;reflexivity).
rewrite R1,R2,<-Eq;lia.
Qed.
End QdLg.
Module QdLh.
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
Import QQ Qap QaA QT QU QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdP QaR Qem Qae QaK Qab Qad Qe3 QbY QQd Qc6 QcL QdJu QdLg QdLd QXj.
Definition scratch_compare_fee size:=match scratch_insert_fee size with Some rest=>Yaca size rest|None=>None end.
Theorem scratch_occupied_credit {F} (s t:state 64 F)tab heap idx size stride keys nodes order pos cap root value ret k price:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "klen") (n2w size) ->size*8<dimword 64 ->Yao s tab 56 root ->Ydt s tab(n2w 0)idx cap stride ->Yn s heap ->scratch_room s tab heap cap ->w2n heap<=w2n Yy ->2<=cap ->w2n idx<=cap ->w2n pos<cap ->cap<134217728 ->stride<1048576 ->Ynt s tab keys nodes order pos size stride cap ->scratch_compare_fee size=Some price ->evaluate(Yr0,s)=(Some(panSem.Return ret),t) ->source_work YF Yr0 s=Some k ->forall rate,96<=rate ->k+rate*room t<=price+rate*room s.
Proof.
intros M T V K Bits Slot Head Hp Low Limit Min Next Pos Cap Wide Layout Quote E W.
intros rate Rate;unfold scratch_compare_fee in Quote;destruct(scratch_insert_fee size)as[rest|]eqn:R;try discriminate Quote.
assert(Fit:size+32<dimword 64)by(change(dimword 64)with 18446744073709551616 in*;lia).
eapply(YkZI s t size rest price ret k rate ltac:(exists 0,heap;split;[exact Hp|lia])M K Fit);[|exact Quote|exact E|exact W].
intros fuel val u h;cbv zeta;intros Run Work;set(cont:=set_clock fuel(set_var(strlit "eq")val s))in*.
refine(scratch_new_key_credit cont u tab heap idx size stride keys nodes order pos cap root value ret h rest M _ _ _ Bits Slot Head Hp Low Limit Min Next Pos Cap Wide Layout R Run Work rate Rate).
all:unfold cont,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption.
Qed.
End QdLh.
Module QdLi.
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
Import QbQ QQ Qap QaA QT QU QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdP QaR Qem Qae QaK Qab Qad Qib Qr7 QZ QrI Qbe QlH Qe3 QbY QeL QxM Qn4 Qej QdJr QdJq Qc6 QcL QAK QdJw QdLd QdLe QdLh QXj QD2 QKp.
Lemma scratch_publish_credit {F} (s t:state 64 F)tab heap idx size stride cap ret k rate:96<=rate ->mapped s ->Ya s(strlit "t")tab ->Ydt s tab(n2w 0)idx cap stride ->Yn s heap ->scratch_room s tab heap cap ->w2n heap<=w2n Yy ->Yao s tab 0(n2w size) ->cap<dimword 64 ->size+32<dimword 64 ->Yj8 cap stride ->Ykk cap stride ->evaluate(Ysx,s)=(Some(panSem.Return ret),t) ->source_work YF Ysx s=Some k ->k+rate*room t<=655+96*Yt6 size+rate*room s.
Proof.
intros Rate Map T Head Hp Low Lim[Dom Cell]Small Size Fits Large E W.
destruct(bind_credit _ _ _ _ _ _ _ _ _ E W)as(vs&b&ls&rt&val&z&u&j&h&A&L&Call&J&Tail&H&Last& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A.
destruct(FLOOKUP(locals s) (strlit "key")), (FLOOKUP(locals s) (strlit "value"));try discriminate A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Map),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(Ykjn entry z tab heap idx cap stride size val j Map eq_refl Head Hp Low Lim Dom Cell Small Size Fits Large Call J rate Rate)as Bound.
pose proof(YI _ _ _ _ Call(Map:mapped entry))as Mz.
lazymatch type of Tail with evaluate(_,?st)=_=>pose proof(YeF Yvu Yzf _ _ YaaK st _ _ _ Mz Tail ltac:(discriminate)H)as Publish end.
assert(Hs:has_heap entry)by(exists 0,heap;split;[exact Hp|lia]).
pose proof(proj2(YeC(Yh guestFn_htab_new_leaf)entry z _ ltac:(vm_compute;reflexivity)Map Hs Call eq_refl))as Hz.
lazymatch type of Tail with evaluate(?q,?st)=_=>pose proof(N.mul_le_mono_l _ _ rate(proj1(YeC q st u _ ltac:(vm_compute;reflexivity)Mz Hz Tail eq_refl)))as Drop end.
change(rate*room u<=rate*room z)in Drop.
rewrite Last;change(4+(j+h)+rate*room u<=655+96*Yt6 size+rate*room entry);lia.
Qed.
Definition scratch_set_fee size:=option_map(fun comparison=>18+167189148973+N.max(5+(655+96*Yt6 size)) (6+comparison)) (scratch_compare_fee size).
Theorem scratch_set_credit {F} (s t:state 64 F)tab heap idx size stride keys nodes order pos cap root value ret k price:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Yao s tab 56 root ->Ydt s tab(n2w 0)idx cap stride ->Yn s heap ->scratch_room s tab heap cap ->w2n heap<=w2n Yy ->2<=cap ->w2n idx<=cap ->w2n pos<cap ->cap<134217728 ->stride<1048576 ->Ynt s tab keys nodes order pos size stride cap ->scratch_set_fee size=Some price ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->source_work YF(Yh guestFn_htab_set)s=Some k ->forall rate,96<=rate ->k+rate*room t<=price+rate*room s.
Proof.
intros M T V Root Head Hp Low Lim Min Next Pos Cap Wide Layout Quote E W.
intros rate Rate;unfold scratch_set_fee in Quote;destruct(scratch_compare_fee size)as[cmp|]eqn:Cmp;try discriminate Quote.
change(Some(18+167189148973+N.max(5+(655+96*Yt6 size)) (6+cmp))=Some price)in Quote.
assert(P:price=18+167189148973+N.max(5+(655+96*Yt6 size)) (6+cmp))by congruence.
pose proof Layout as(_&_&_&Width&_&_&Len&_).
pose proof(Yf5Q cap stride Cap Wide)as Fits.
assert(Small:cap<dimword 64/\ size+32<dimword 64/\ size*8<dimword 64)by(change(dimword 64)with 18446744073709551616;split;[lia|split;nia]).
destruct(YPd _ _ _ _ _ _ _ _ E W)as(len&u&a&Read&Body&A&R1& ->).
change(eval s(YeX 0)=Some len)in Read;rewrite(Ydv s tab 0 _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(YPd _ _ _ _ _ _ _ _ Body A)as(v&mid&b&_&B&J&R2& ->).
lazymatch type of B with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(bind_credit _ _ _ _ _ _ _ _ _ B J)as(vs&body&ls&sh&val&z&u2&j&h&Args&L&Call&Cost&Tail&H&R3& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Tb in Args;destruct(FLOOKUP(locals before)(strlit "key"));try discriminate Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Price:j<=167189148973).
{ exact(@YaJx F(Yh guestFn_htab_find_leaf) (2+YCp)167189148973(f_equal(fun p=>fst(fst p))checked_access_prices)YaYK entry _ z j M Call ltac:(discriminate)Cost). }
pose proof(YzD entry z _(proj1 M)Call)as Frame.
destruct(YPd _ _ _ _ _ _ _ _ Tail H)as(keyptr&last&h1&_&End&H1&R4& ->).
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(Mem:memory st0=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs st0=memaddrs s)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Gl:globals st0=globals s)by exact(f_equal(@globals 64 F)Frame).
assert(Map:mapped st0)by exact(YI _ entry _ _ Call M).
assert(Ts:Ya st0(strlit "t")tab)by(unfold st0,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Vs:FLOOKUP(locals st0)(strlit "value")=Some(Val value))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Len0:Ya st0(strlit "klen") (n2w size))by(unfold st0,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Hu:Ydt st0 tab(n2w 0)idx cap stride)by(unfold Ydt,Yj in*;rewrite Mem,Dom;exact Head).
assert(Hp0:Yn st0 heap)by(unfold Yn;rewrite Gl;exact Hp).
assert(Slots:forall off w,Yao s tab off w ->Yao st0 tab off w)by(unfold Yao,Yj;intros;rewrite Mem,Dom;assumption).
assert(Lu:Ynt st0 tab keys nodes order pos size stride cap)by(unfold Ynt,Yao,Yj in*;rewrite Dom,Mem;exact Layout).
assert(Lo:scratch_room st0 tab heap cap)by(unfold scratch_room,Yao,Yj in*;rewrite Mem,Dom;exact Low).
pose proof(YkZM st0 last ret h1(655+96*Yt6 size)cmp rate(fun u n=>scratch_publish_credit st0 u tab heap idx size stride cap ret n rate Rate Map Ts Hu Hp0 Lo Lim(Slots _ _ Len) (proj1 Small) (proj1(proj2 Small)) (proj1 Fits) (proj2 Fits)) (fun u n Run Work=>scratch_occupied_credit st0 u tab heap idx size stride keys nodes order pos cap root value ret n cmp Map Ts Vs Len0(proj2(proj2 Small)) (Slots _ _ Root)Hu Hp0 Lo Lim Min Next Pos Cap Wide Lu Cmp Run Work rate Rate)End H1)as Branch.
assert(Same:room st0=room s)by(unfold room;rewrite Gl;reflexivity).
rewrite R1,R2,R3,R4,<-Same;change(5+(5+(3+(j+(5+h1))))+rate*room last<=price+rate*room st0);lia.
Qed.
End QdLi.
Module QdLj.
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
Import QQ Qap QaA QT QU QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdP QaR Qab Qe3 QbY Qc6 QcL QdLd QD2 QdLi.
Definition scratch_fee:N:=346042673026.
Lemma scratch_sizes size:size=20 \/size=52 ->exists p,scratch_set_fee size=Some p/\p<=scratch_fee.
Proof. intros[->| ->];(eexists;split;[vm_compute;reflexivity|vm_compute;discriminate]). Qed.
Theorem deletion_set_credit {F}(s t:state 64 F)tab keys nodes ord cap size stride value ret k rate:YnC s tab keys nodes ord cap size stride ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->96<=rate ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->source_work YF(Yh guestFn_htab_set)s=Some k ->k+rate*room t<=scratch_fee+rate*room s.
Proof.
intros(ks&ns&os&pos&next&root&tag&c& (_&Head&Lay&Slot) &_&_&Shape&Next&_&Min&Cap&Wide&_&Sizes&Al&Hi& (heap&Hp&_&Lim) &Place)M T V Rate E W.
assert(Pos:w2n pos<c)by(clear -Shape Min Next;destruct Shape as[(_&_&Z)|(_&N)];lia).
assert(Lo:scratch_room s tab heap c).
{ pose proof Lay as((End&_&_&Apart&_) &_&_&_&_&_&_&_&_&Ns&_).
split;[exact Hi|split;[exact End|exists ns;split;[exact Ns|split;[exact Al|split;[exact Apart|]]]]].
destruct Place as[(_&_&_&_&P)|(_&_&B&hp&Ptr&L&_)].
- left;exact P.
- rewrite Hp in Ptr;injection Ptr as<-;right;lia. }
destruct(scratch_sizes _ Sizes)as(p&P&Bound).
pose proof(scratch_set_credit s t tab heap next size stride ks ns os pos c root value ret k p M T V Slot Head Hp Lo Lim Min Next Pos Cap Wide Lay P E W rate Rate)as Cost.
exact(N.le_trans _ _ _ Cost(proj1(N.add_le_mono_r _ _ _)Bound)).
Qed.
End QdLj.
Module QdLk.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qaz QQ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QbAH Qeg QT7.
Import Parameters.
Import Qdk Qnr Qau Qc6 QcL QbY Qap QaA QJ.
Open Scope N_scope.
Import QD2 QdLj QlP.
Definition scratch_setters {F} root(start:state 64 F):=forall u,reached root start YIe u ->exists tab ks ns os c size stride,code start=Yi/\Ya start(strlit "dst")tab/\YnC u tab ks ns os c size stride/\ root=Yh guestFn_htab_union_into.
Theorem union_write_credit {F} root(start s t:state 64 F)k rate:scratch_setters root start ->reached root start YIe s ->mapped s ->96<=rate ->evaluate(YIe,s)=(None,t) ->source_work YF YIe s=Some k ->k+rate*room t<=346042673036+rate*room s.
Proof.
intros P At M Rate Run Work.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&rv&z&Args&Look&Exec&_& ->).
rewrite(proj1 M)in Look;lookup_merge_table_body Look(Yh guestFn_htab_set).
assert(Entry:QJ.entry_call s(strlit "htab_set")YbkR(Yh guestFn_htab_set)ls rt).
{ exists vs;split;[exact Args|rewrite(proj1 M);exact(conj Look(Ykw _ _ _ _ Run))]. }
destruct(P s At)as(tab&ks&ns&os&c&size&stride&Code&Dst&Ready& ->).
set(en:=set_locals ls(dec_clock s))in*.
destruct(YbkW start en tab Code Dst(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ Entry)))as(caller&key&val&_&T&K&V&_).
destruct(YaD YF(Yh guestFn_htab_set)en)as(j&J).
pose proof(deletion_set_credit en z tab ks ns os c size stride(Word val)rv j rate Ready M T V Rate Exec J)as Cost.
unfold scratch_fee in Cost.
unfold YIe in Work;rewrite YaW in Work;cbn[work_layer]in Work;unfold Yhk in Work.
rewrite Args,(proj1 M),Look in Work;fold en in Work;rewrite(proj2(N.eqb_neq _ _)(Ykw _ _ _ _ Run)),Exec,J in Work;injection Work as<-.
change(6+(j+0)+rate*room z<=346042673036+rate*room en);lia.
Qed.
End QdLk.
Module QdLl.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ QlH.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QaDs QaZ QbAH Qeg QT7 QI4.
Import Parameters.
Import Qnr Qau Qc6 QcL QbY Qap QaA QJ.
Open Scope N_scope.
Import QdLk Qbe.
Lemma select_credit {F} root(start s t:state 64 F)k rate:scratch_setters root start ->reached root start item_if s ->mapped s ->96<=rate ->evaluate(item_if,s)=(None,t) ->source_work YF item_if s=Some k ->k+rate*room t<=346042673041+rate*room s.
Proof.
intros P A M Rate E W;rewrite guard_shape in A,E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite YaW in W;cbn[work_layer]in W.
destruct(eval s item_guard)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ A(branch_run _ YIe Skip s w G))as At.
destruct(negb _).
- rewrite<-YaW in W.
destruct(YaD YF YIe s)as(j&J);rewrite J in W;injection W as<-.
pose proof(union_write_credit root start s t j rate P At M Rate E J).
change(5+j+rate*room t<=346042673041+rate*room s);lia.
- rewrite evaluate_eqn in E;injection E as<-;injection W as<-.
change(6+rate*room s<=346042673041+rate*room s);lia.
Qed.
Lemma item_seq_credit {F} root(start s t:state 64 F)k rate:scratch_setters root start ->reached root start YMs s ->mapped s ->96<=rate ->evaluate(YMs,s)=(None,t) ->source_work YF YMs s=Some k ->k+rate*room t<=346042673046+rate*room s.
Proof.
intros P A M Rate E W;rewrite Ybkc in A,E,W.
destruct(Ya1 _ _ _ _ E)as(u&L&R).
rewrite YaW in W;cbn[work_layer]in W;rewrite L,<- !YaW in W.
destruct(YaD YF item_if s)as(j&J).
destruct(YaD YF Ybka u)as(h&H).
rewrite J,H in W;injection W as<-.
pose proof(select_credit root start s u j rate P(reached_child _ _ _ _ _ _ A(seq_left_run _ _ _))M Rate L J).
pose proof(YeF Yvu Yzf Ybka 4 eq_refl u _ _ h(YI _ _ _ _ L M)R ltac:(discriminate)H).
assert(Same:room t=room u)by(unfold room;rewrite(proj2(Yb8O Ybka eq_refl _ _ R));reflexivity).
change(1+(j+h)+rate*room t<=346042673046+rate*room s);rewrite Same;lia.
Qed.
Theorem row_credit {F} root(start s t:state 64 F)k rate:scratch_setters root start ->reached root start YCU s ->mapped s ->has_heap s ->96<=rate ->evaluate(YCU,s)=(None,t) ->source_work YF YCU s=Some k ->k+rate*room t<=346042673102+rate*room s.
Proof.
intros P At M Heap Rate E W;rewrite Ybkb in At,E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|];rewrite fix_clock_evaluate in E.
assert(Entry:QJ.entry_call s(strlit "htab_item")[Var Local(strlit "src");Var Local(strlit "i")]b ls rt).
{exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]. }
rewrite(proj1 M)in L;lookup_merge_table_body L(Yh guestFn_htab_item).
set(entry:=set_locals ls(dec_clock s))in*.
destruct(evaluate(_,entry))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Shapes;[|discriminate E].
apply Bool.andb_true_iff in Shapes as(S1&S2);apply bool_decide_spec in S1,S2.
lazymatch type of E with context[evaluate(YMs,?st)]=>set(cont:=st)in*end.
destruct(evaluate(YMs,cont))as[o u]eqn:Q;injection E as -> <-.
destruct(YaD YF(Yh guestFn_htab_item)entry)as(j&J);rewrite J in W.
destruct(YaD YF YMs cont)as(h&H);rewrite H in W;injection W as<-.
assert(C:reached root start YMs cont)by(eapply reached_child;[exact At|eapply continuation_run;eassumption]).
pose proof(item_seq_credit root start cont u h rate P C(YI _ _ _ _ B M)Rate Q H).
pose proof(YeF Yvu Yzf(Yh guestFn_htab_item)53 eq_refl entry _ _ j M B ltac:(discriminate)J).
assert(D:rate*room cont<=rate*room s)by(exact(N.mul_le_mono_l _ _ rate(proj1(YeC(Yh guestFn_htab_item)entry z _ eq_refl M Heap B eq_refl)))).
change(3+(j+h)+rate*room u<=346042673102+rate*room s);lia.
Qed.
End QdLl.
Module QdLm.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QmX QQ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QaDs QdB QaO QbAH Qeg QT7.
Import Parameters.
Import Qnr Qau QcL QbY QJ.
Open Scope N_scope.
Import QdLk Qbe QcZ QcE QdLl QdL4 QdJG QVM.
Import lemmas.
Definition scan_guard:exp 64:=Cmp Less(Var Local(strlit "i")) (Var Local(strlit "cap")).
Definition union_scan:=While scan_guard YCU.
Theorem scan_credit {F} root(start s:state 64 F)count rate:scratch_setters root start ->reached root start union_scan s ->mapped s ->has_heap s ->96<=rate ->Ya s(strlit "cap")count ->Ya s(strlit "i")(n2w 0) ->Yeh rate s union_scan(union_step+4+346042673106*YGz count).
Proof.
intros P A M H Rate Count Start.
set(index_key:=strlit "i");set(bound:=strlit "cap");set(body:=YCU).
assert(Stride:nested_stride index_key body=Some 1)by reflexivity.
assert(Keeps:framed bound body=true)by reflexivity.
assert(Falls:falls_through body=true)by reflexivity.
set(Inv:=fun(st:state 64 F)fuel=>Ya st bound count/\ exists i,Ya st index_key i/\ fuel=Ye6 count-Ye6 i).
refine(paid_early_exit rate root start scan_guard body Inv 346042673102 union_step _ _ _(YGz count)s A M H _).
- apply Ys1;[vm_compute;reflexivity|].
intros x r t k _;exact(@YeF F _ YLu _ _ union_step_checked x r t k).
- intros x r t k R Map Hp E[->| ->]Work.
+exact(row_credit root start x t k rate P R Map Hp Rate E Work).
+exfalso;exact(YiI body Falls _ _ _ E).
- intros st fuel flag res u _ Ms(Nval&i&Ival& ->)G NZ Live B Good.
change(eval st(Cmp Less(Var Local index_key) (Var Local bound))=Some(ValWord flag))in G.
cbn[eval]in G;rewrite Ival,Nval in G;cbn[word_cmp ValWord]in G;rewrite word_lt_Zs in G.
destruct(Z.ltb_spec(Zs i) (Zs count));[|injection G as<-;contradiction].
assert(Lt:Ye6 i<Ye6 count)by(pose proof(signed_index_Z i);pose proof(signed_index_Z count);lia).
destruct res as[res|];[destruct res;try lia;exfalso;exact(YiI body Falls _ _ _ B)|].
pose proof(YhZ index_key body 1 Stride(dec_clock st)i Ival)as Next;rewrite B in Next.
pose proof(YQT i 1(Ye6 count)Lt ltac:(rewrite N.add_0_r;unfold Ye6;apply N.mod_lt;discriminate))as Step.
exists(Ye6 count-Ye6(i+n2w 1)%w);split;[lia|].
split;[unfold Ya;rewrite(Ybf bound body Keeps _ _ _ B Logic.I);exact Nval|].
exists(i+n2w 1)%w;auto.
- split;[exact Count|exists(n2w 0);auto].
Qed.
End QdLm.
Module QdLn.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QZ QmX QQ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QbAH Qeg QT7.
Import Parameters.
Import Qnr Qau QcL QbY QaA QJ.
Open Scope N_scope.
Import QdLk Qbe QdLl QdJG QVM Qb5.
Import lemmas.
Import QdLm Qq5 Qad.
Definition union_allowance n:=union_step+14+346042673106*n+96*(1+w2n Yy).
Theorem union_credit_work {F}(s:state 64 F)src count n:mapped s ->has_heap s ->scratch_setters Yzz s ->Ya s(strlit "src")src ->Yj s src 24=panSem.Word count ->w2n count<=n ->n<2^63 ->Qb5.Ybr s Yzz(union_allowance n).
Proof.
intros M H P Src Count Le Small.
set(work:=union_step+4+346042673106*n+96*(1+w2n Yy)).
replace(union_allowance n)with(declaration_work Yzz(1+(work+2)))by(unfold union_allowance;change(5+(2+(1+(work+2)))=union_step+14+346042673106*n+96*(1+w2n Yy));unfold work;lia).
apply(YTJ Yzz s(1+(work+2)));intros cap A.
pose proof(YtG _ _ _ _ _ _ Src Count A)as ->;intros i[= <-].
set(entry:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord count)s)).
apply(YGP union_scan(panLang.Return(Const(n2w 0)))work 2 entry M);[|exact(@YeF F _ YLu(panLang.Return(Const(n2w 0)))2 eq_refl)].
assert(At:reached Yzz s union_scan entry).
{ unfold entry.
eapply reached_child;[|apply seq_left_run with(q:=panLang.Return(Const(n2w 0)))].
eapply reached_child;[|exact(dec_run _ One(Const(n2w 0))_ _ _ eq_refl eq_refl)].
eapply reached_child;[|exact(dec_run _ One _ _ _ _ A eq_refl)].
apply reached_root. }
assert(Ready:Yeh 96 entry union_scan(union_step+4+346042673106*YGz count)).
{ apply(scan_credit Yzz s entry count 96 P At M H ltac:(lia));unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
intros r t k E Ok W;destruct(Ready r t k E Ok W)as(B&_).
pose proof(YkTN count n Le Small).
destruct H as(low&Floor);pose proof(YkUm low entry Floor).
unfold work;lia.
Qed.
Import alignment.
Import Q2q Qau QdZ Qnl QlP Qa7 QQ QJ Qab QU Qad QT QN QT7 Qnk Qnr Qao Qeg.
End QdLn.
Module QLR.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QZ QQ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QbAH Qeg QT7.
Import Parameters.
Import Qnr Qau QcL QbY QaA QJ.
Open Scope N_scope.
Import QdLk QdLl QVM Qb5.
Import lemmas.
Import QdLm Qac Qab QD2 QdLn QlP Q0M.
Lemma live_setters {F}(s:state 64 F)tab ks ns os c size stride:mapped s ->Ya s(strlit "dst")tab ->YnC s tab ks ns os c size stride ->scratch_setters Yzz s.
Proof.
intros M Dst Ready u At.
exists tab,ks,ns,os,c,size,stride;split;[exact(proj1 M)|split;[exact Dst|split;[|reflexivity]]].
change(YnC(Yl u)tab ks ns os c size stride).
refine(YbkP s(fun a=>YnC a tab ks ns os c size stride) (proj1 M)_ YIe u Ready At eq_refl).
intros entry finish v R Run H.
destruct(YbkW s entry tab(proj1 M)Dst R)as(caller&key&val&_&T&K&V&_).
exact(proj1(Yf5S entry finish tab ks ns os key c size stride(Word val)v H(path_mapped _ _ _ _ M R)T K V Run)).
Qed.
Definition scratch_union_price:=union_allowance YkhN.
Theorem scratch_union_work {F}(s:state 64 F)tab ks ns os c size stride src count:mapped s ->Ya s(strlit "dst")tab ->YnC s tab ks ns os c size stride ->Ya s(strlit "src")src ->Yj s src 24=panSem.Word count ->w2n count<=YkhN ->Qb5.Ybr s Yzz scratch_union_price.
Proof.
intros M Dst Ready Src Cell Small.
refine(union_credit_work s src count YkhN M _(live_setters s tab ks ns os c size stride M Dst Ready)Src Cell Small eq_refl).
destruct Ready as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&hpinfo&_).
destruct hpinfo as(hp&H&Bounds);exists 0,hp;split;[exact H|lia].
Qed.
End QLR.
Module QMY.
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
Import Qxk Qbgj Qzw QbjF Qat Qcw Qao Qa3 QY Qbs Qt4 Qlf QvH QHn Qab QT QJ QcQP QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QJ QcQQ QN QaT.
Import words alignment.
Import QcQP QT Qcw Qao QJ QY QN Qbs.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QdU QbO Qbb Qiq QN QT QJ QaN Qc4 QY QaX Qaw QgU QaJ QbX Qab Qau Qfq Qa7.
Import Qha ProtectedGlobal.
Import Qao QaT Qaf.
Import panSem.
Import Qat QT QQb QJ Qab QN QaT QnN Qao QcQ Qa7 Qau QbaB QY Qaw.
Import panProps.
Import QcQP QcQQ QbLn Qiq Qbgh QbXK Qbsc Qbgj Qt4 Qat QT Q73 Qcw Qao QJ Qab QcWq QN Qa3 Qbs QY QjZ Qcou Qcos.
Import SiteTracker QbRE Qxk.
Import Qcos QaP Qao QRs QE7 QeN Qr6 Qab.
Import QPR QiV Qzs Qt4 QdKo QbF Qa5 QaR QaI Qbr.
Import QsT QdKs QcO Qdq Qfe Qgr QuL QN QT QJ Qcs Qaf QY QbJ QcH Qaw QdKq Qb6 Qfg Qi6 QuC QbV SiteTracker FrameIterationWork.
Import QtJ QdLW QdLZ QdLb QLR QbO.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem scratch_inside_rounds:YmA YR(Yh guestFn_htab_union_into)scratch_union_price.
Proof.
refine(budget_inside_late 3 _ _ _ _).
refine(Ybn _ _ _(Yae _ _ Ykjh(Yae _ _ Ygi(Yae _ _ YkhH(Yae _ _ YcE YeR))))).
intros input ctxt s0 k(Price&D&Open&Facts&Meter&_) (result&last&Top&_&Ztime)s At en r t j Inside Men Run Good Work.
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts,Open,Meter;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as Bs.
destruct(Ygb(set_clock k s0)M Bs(Ygc _(proj1 M)Sites))as(U&P).
set(start:=set_clock k s0)in*.
destruct(Ycn _ _ _ U P)as(U1&P1).
destruct(Ycn _ _ _ U1 P1)as(U2&P2).
pose proof Meter as(Tr&Hist).
destruct(Hist 0 U1 P1)as((_&Inn) &Above0).
destruct(Hist 1 U2 P2)as(_&Above1).
pose proof(proj1(proj2 Above0))as Heads1;pose proof(proj2(proj2 Above0))as Clean0.
pose proof(proj1(proj2 Above1))as Heads2.
destruct(Inn(N.le_0_l _))as(_&Setters&Auth&_).
assert(Roots1:YQc start(0+1))by(intros q Late R;exact(YHZ input ctxt s0 k(0+1)D(Yiv _ _ Setters) (proj1(YmU start 0(0+1)ltac:(lia)Auth)) (Tr _ U1 P1)U1 P1 q ltac:(lia)R)).
assert(Roots2:YQc start(1+1))by(intros q Late R;exact(Roots1 q ltac:(lia)R)).
pose proof(Yj3O input ctxt s0 k 1 D U2 P2 Roots2 Heads2 Open)as Made.
pose proof(Yj3F input ctxt s0 k 0 D Heads1 Made)as Facts0.
assert(Lv:Ykhd start).
{ intros head pre Hd Px On Late Op.
pose proof(Yay _ _ _ _(Qcs.Yck head pre Px))as Bd;change(clock pre<=clock head)in Bd.
destruct(Open head Hd ltac:(lia)Op)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&Live&_&Keep&Active&_).
destruct(Keep pre Px On Late)as(His&_).
destruct(Active pre His On Late)as((Bank&_) & (Pack&_) &_);exact(conj Bank Pack). }
assert(St:Ykhe start).
{ intros head pre Hd Px On Late Dn;exact(Yj3M input ctxt s0 k 0 head pre D U1 P1 Roots1 Heads1 Hd Dn Px On ltac:(lia)). }
destruct(Ykhu s en(YJ _ _(proj1 M:code(set_clock k s0)=Yi)_ _ At)Inside)as(fin&u&Fin&Vu&Ven).
pose proof(reached_trans _ _ _ _ _ _ At Fin)as LF.
destruct(evaluate(Qcw.finish_body,fin))as[rr zz]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ LF Top E)as End.
pose proof(Yay _ _ _ _ LF)as Hi;change(clock fin<=k)in Hi.
assert(Late:2<=clock fin)by(pose proof(evaluate_clock _ _ _ _ E);lia).
destruct(Ykhf input ctxt s0 k fin u en D Heads1 Facts0 Clean0 U1 P1 Lv St LF Late Vu Ven)as(src&count&Src&Cell&Small).
destruct(finish_destination input ctxt s0 k fin u en D Heads1(Price ltac:(lia)) (ex_intro _ result(ex_intro _ last(conj Top(N.le_trans 2 3 _ ltac:(lia)Ztime))))U1 P1 Lv St LF Late Vu Ven)as(dst&keys&nodes&ord&cap&size&stride&Dst&Ready).
exact(scratch_union_work en dst keys nodes ord cap size stride src count Men Dst Ready Src Cell Small r t j Run Good Work).
Qed.
End QMY.
Module QMN.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qg1 QaA QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork QbQ Qv2 Qa3 Qe7.
Import Qgr QlF QAQ QaR Qb5 QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QAR QBU QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QBd QB5 QBM QBR.
Import QzC QkB Qki Qfc FrameIterationWork Qbe.
Import QCw.
Import QiX QcL QDA.
Import QmH QmX QdKy QL5 QLR.
Definition scratch_given:=List.app Yfe[(strlit "htab_union_into",scratch_union_price)].
  Definition scratch_mc_tail m:=Ydr(YaN m)Yvg.
Definition scratch_merge_tail_flat:N:=Eval vm_compute in match scratch_mc_tail(Yb8 scratch_given)with Some n=>n|None=>0 end.
Definition scratch_mc_body m:=region_quote(Yki3 scratch_merge_tail_flat) (fun _ _=>None) (YaN m)YNw.
Definition scratch_merge_flat:N:=Eval vm_compute in match scratch_mc_body(Yb8 scratch_given)with Some n=>n|None=>0 end.
Lemma scratch_merge_checked:let m:=Yb8 scratch_given in andb(Qki.Yei(scratch_mc_tail m)scratch_merge_tail_flat) (Qki.Yei(scratch_mc_body m)scratch_merge_flat)=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque region_quote YaN Yb8 normal_quote_using Yvg.
Theorem scratch_merge_reached {F} root(start:state 64 F):List.Forall(Ya9 root start)scratch_given -> (forall s,reached root start Yki2 s ->Qb5.Ybr s Yo0 Ykhr) ->Yb0 root start YNw scratch_merge_flat.
Proof.
intros G Log.
pose proof(YHA _ _ _ G)as Env.
destruct(proj1(andb_true_iff _ _)scratch_merge_checked)as[H1 H2].
pose proof(Qki.YeG _ _ H1)as Tail;unfold scratch_mc_tail in Tail.
pose proof(Qki.YeG _ _ H2)as Quote;unfold scratch_mc_body in Quote.
refine(Y4f(Yki3 scratch_merge_tail_flat) (fun _ _=>None)_(reached root start) (fun _=>true) (fun p s q u _ _ R B=>reached_child _ _ _ _ _ _ R B)Env _ _ _ _ Quote).
- apply YSN;rewrite Yki4;intros q a[E|[]];injection E as<- <-.
intros s r t k At M.
refine(Yki9 Yo0 Yvg Ykhr scratch_merge_tail_flat s M(Log s At)_ r t k).
intros u L rr tt jj.
refine(YND root start _ _ Env Yvg scratch_merge_tail_flat(YSo _)_ u rr tt jj _ _).
+change(Ydr(YaN(Yb8 scratch_given))Yvg=Some scratch_merge_tail_flat);exact Tail.
+exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ L)).
+exact(YI _ _ _ _ L M).
- unfold YNw;cbv[Yh guestFn_incorporate_child_on_success body];cbn[context_checks];repeat split;intros;discriminate.
Qed.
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
Import Qbb QT Qao QN QQ QaA Qa6 QuP QbY Qab.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qg1 QaA QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork QbQ Qv2 Qa3 Qe7.
Import Qgr QlF QAQ QaR Qb5 QbY.
Import QAR QBU QJ QBd QB5 QBM QBR.
Import QzC QkB Qki Qfc FrameIterationWork Qbe.
Import QCw QiX QcL QDA QMi Qf5 Quy QL5 QDP Qu1 Qu4.
Definition new_given:=(strlit "incorporate_child_on_success",scratch_merge_flat)::Yfe.
Definition Ykjr:N:=Eval vm_compute in match exit_cost(Yb8 new_given)with Some n=>n|None=>0 end.
Print scratch_merge_flat.
Print Ykjr.
Local Opaque normal_quote_using Yb8 YaN Ybq walk known Yfb.
End QMN.
Module Qta.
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
Import Qbb QT Qao QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa6 QuP QbY.
Import QcX Qab.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qg1 QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork QbQ Qv2 Qa3 Qe7.
Import Qgr QlF QAQ QaR QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QAR QBU QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QBd QyV QB5 QBM QBR QfM.
Import QzC QkB Qki Ql7 Qfc FrameIterationWork.
Import QCw.
Import QiX QcL QDA.
Import QcX QMi Qf5.
Import Quy QL5 QDP Qu1 Qu4 QFx.
Definition YlO:=(strlit "destroy_storage",YiB)::List.tl Yfe.
Definition dispatch_quote:=let m:=Yb8 YlO in Yyg round_rate m(split_rows m)split_all.
Definition mark_flat:N:=3939428576834312937.
Lemma mark_checked:dispatch_quote=Some mark_flat.
Proof. vm_cast_no_check(eq_refl(Some mark_flat)). Qed.
Definition mark_select:N:=3939428576834313068.
Lemma mark_select_ok:paid_quote(YaN(Yb8 YlO)) [(dispatch_name,mark_flat)]Ye2=Some mark_select.
Proof. vm_cast_no_check(eq_refl(Some mark_select)). Qed.
Local Opaque walk known Yb8 Yfb.
Theorem marked_dispatch {F} root(start:state 64 F)gs q: (let m:=Yb8 gs in Yyg round_rate m(split_rows m)split_all=Some q) ->List.Forall(Ya9 root start)gs ->Ycu witness_rate root start(QfM.Ybu hot_layers) ->YbF round_rate root start(Yh guestFn_op_dispatch)q.
Proof.
intros Check G E.
refine(split_cost root start _ _ _(Yi1 _ _ _ G)_ Check).
unfold split_rows;apply Ynw;[exact(Yi1 _ _ _ G)|apply YjR|].
apply List.Forall_app;split;[exact(hot_valid _ _ E)|exact(Ykf2 _ _ _ _ G)].
Qed.
End Qta.
Module QdLo.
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
Import QaA QT QN Qb5 QdP QaR Qr7 Qab Qe3 QbY.
Import QcL Qnr Qau Qa7 Qdg Qd0.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QaA Qb5 Qr7 Qa2z Qa2y Qdg Qa30.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma small_deletion n:Ylf n ->forall root:word 64,root<>n2w 0 ->exists fee,Yaa0(YPu root(n*8))n=Some fee/\fee<=60720.
Proof.
intros W root NZ;unfold YPu,YaYh;destruct(bool_decide(root=n2w 0))eqn:C;[apply bool_decide_spec in C;contradiction|].
destruct W as[[->|[->|[->| ->]]]| ->];vm_compute;eexists;split;first[reflexivity|discriminate].
Qed.
Lemma Ykjs n:Ylf n ->exists fee,Yaa0 24 n=Some fee/\fee<=60720.
Proof. intros[[->|[->|[->| ->]]]| ->];vm_compute;eexists;split;first[reflexivity|discriminate]. Qed.
Theorem Ykjt {F}(s:state 64 F)hp r:YIb s hp r ->Qb5.Ybr s(Yh guestFn_htab_del)60720.
Proof.
intros Ready out t k E Good W.
pose proof Ready as(M&T&Hp&Lim&Base&Width&S8&Data).
destruct Data as(Half&Ak&An&Ao&End&pos&next&live&slots&Lay&Head&Pool&Bal&Nx&Before&Shape).
pose proof Lay as(_&_&_&_&_&Len&_&_&Nodes&_).
assert(Fit:Yav r+32<dimword 64)by(destruct Width as[[->|[->|[->| ->]]]| ->];vm_compute;reflexivity).
destruct Shape as[(_&Empty&_)|(_&root&tag& (Index&_))].
- destruct(Ykjs _ Width)as(fee&Q&Le);refine(N.le_trans _ _ _ _ Le).
refine(Yaa1 s(Yq r)_ 24 fee out t k _ _ T _ Fit _ Q E Good W).
+unfold YaZr;rewrite(proj1 M);vm_compute;reflexivity.
+unfold YaZx;rewrite(proj1 M);vm_compute;reflexivity.
+exact(Ydv _ _ _ _ T(proj1 Len)(proj2 Len)).
+intros ls entry Te;exact(YaZJ entry _ Te Empty).
- destruct Index as(_&_&_&_&_&_&Root& (Tree&Top&_) &_).
assert(NZ:root<>n2w 0)by(intro Eq;specialize(Before root Top);rewrite Eq in Before;change(0<0<w2n next)in Before;lia).
destruct(small_deletion _ Width root NZ)as(fee&Q&Le);refine(N.le_trans _ _ _ _ Le).
refine(Yaa2 s _ _(array_nodes(table_arrays_at r))root live tag fee out t k M T Fit _(fun _=>conj Tree Top)Q E Good W).
intros off w[[= -> ->]|[[= -> ->]|[= -> ->]]];[exact Len|exact Nodes|exact Root].
Qed.
End QdLo.
Module QdLp.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qeg.
Import Parameters.
Import Qnr Qau Qc6 QcL QbY Qap QaA QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Ykju {F} root(start:state 64 F)rate p fee:=forall s t k,reached root start p s ->mapped s ->evaluate(p,s)=(None,t) ->source_work YF p s=Some k ->k+rate*room t<=fee+rate*room s.
Lemma bind_credit {F} root(start:state 64 F)rate name sh e q fee:Ykju root start rate q fee ->Ykju root start rate(Dec name sh e q) (1+operand_steps e+fee).
Proof.
intros B s t k A M E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaW in W;cbn[work_layer]in W.
destruct(eval s e)as[v|]eqn:V;[|discriminate E];destruct(bool_decide _)eqn:H;[|discriminate E].
set(entry:=set_locals _ s)in*;rewrite<-YaW in W.
destruct(YaD YF q entry)as(j&J);rewrite J in W.
destruct(evaluate(q,entry))as[r u]eqn:R;injection E as -> <-;injection W as<-.
assert(C:reached root start q entry)by(eapply reached_child;[exact A|eapply QJ.dec_run;[exact V|exact(proj1(bool_decide_spec _)H)]]).
pose proof(B entry u j C M R J)as L;change(room entry)with(room s)in L;change(1+operand_steps e+j+rate*room u<=1+operand_steps e+fee+rate*room s);lia.
Qed.
End QdLp.
Module QdLq.
Import words.
Import lemmas.
Import asm.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qab QaN QaX QaP Qau QaCl.
Import QN QT QJ Qe7 QfA QdJ9 Qgr.
Import QbX QdJ8 QdJA Qjf FrameIterationWork.
Import ProtectedGlobal QbY.
Import QcL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Ykjv fee:=31+N.max 60728 fee.
End QdLq.
Module QdLr.
Import words.
Import lemmas.
Import asm.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qab QaN QaX QaP Qau QaCl.
Import QN QT QJ Qe7 QfA QdJ9 Qgr.
Import QbX QdJ8 QdJA Qjf FrameIterationWork.
Import ProtectedGlobal QbY.
Import Q2J QcL QdLq.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Ykjw fee n:=restore_pass+7+Ykjv fee*n+12*2952790017.
End QdLr.
Module QIy.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qeg.
Import Parameters.
Import Qnr Qau QcL QbY QJ QdLr.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YIM:=Ykjw 60723 524288.
Eval vm_compute in YIM.
End QIy.
Module QdLs.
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
Import Qxk Qbgj Qzw QbjF Qat Qcw Qao Qa3 Qbs Qt4 Qlf QvH QHn Qab QT QJ QcQP QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QJ QcQQ QN QaT.
Import words alignment.
Import QcQP QT Qcw Qao QJ QcQZ QN Qbs.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QdU QbO Qbb Qiq QN QT QJ QaN Qc4 Qav QaX Qaq Qak QgU QbX Qab Qau Qfq Qa7.
Import Qha ProtectedGlobal.
Import Qao QaT Qaf.
Import panSem.
Import Qat QT QJ Qab QN QaT Qao Qa7 Qaq Qau QbaB.
Import panProps.
Import QcQP QcQQ QbLn Qiq Qbgh QbXK Qbsc Qbgj Qt4 Qat QT Q73 Qcw Qao QJ Qab QcWu QcWq Q7d QcWt QcQr QcQv QN Qa3 Qbs QjZ Qcou Qcos.
Import SiteTracker QbRE Qxk.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qcos QaP Qao QRs QE7 QeN Qr6 Qab.
Import QPR QiV Qzs Qt4 QdKo QbF Qa5 QaR QaI Qbr QwA.
Import QhM QdKs Qgr QuL QEb QN QT QJ Qcow Qaf QbJ Qaq Qfg QuC Qk5 Qav Qak SiteTracker FrameIterationWork.
Open Scope N_scope.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
  Local Definition round_names:list funname:=Eval vm_compute in grow_preparation 30(source_callees YR).
Local Definition in_round(f:funname):bool:=existsb(fun g=>bool_decide(f=g))round_names.
Local Definition restore_body_mark(p:prog 64):=match p with|Seq(While(Cmp _(Var Local k)(Var Global m))_)_=>bool_decide(k=strlit "snap" /\m=strlit "journal_n") |_=>false end.
Local Definition Ykjx(f:funname):bool:=in_round f&&negb(bool_decide(f=strlit "state_restore")).
Example round_restore_routes:forallb(YtM[strlit "finish_child";strlit "frame_epilogue"]restore_body_mark Ykjx)(functions guestAst)=true/\ excludes_site restore_body_mark Ykjx YR=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Theorem Ykjy {F}(s en:state 64 F):code s=Yi ->reached YR s(Yh guestFn_state_restore)en ->exists b u,(b=Qcw.finish_body \/b=Yh guestFn_frame_epilogue) /\ reached YR s b u/\reached b u(Yh guestFn_state_restore)en.
Proof.
intros C At;destruct round_restore_routes as(R1&R2).
destruct(YoH _ _ _ R1 YR s _ en C R2 At eq_refl)as(f&c&x&args&b&ls&rt&Nm&Ac&Here&Enter&In).
exists b,(set_locals ls(dec_clock x));split.
- unfold named in Nm;cbn[existsb]in Nm;rewrite Bool.orb_false_r in Nm;apply Bool.orb_true_iff in Nm.
pose proof Enter as(vs&_&Look&_).
destruct Nm as[H|H];apply bool_decide_spec in H;subst f.
+left;assert(Fn:FLOOKUP Yi(strlit "finish_child")=Some([],(Qcw.finish_body,One)))by(vm_compute;reflexivity).
pose proof(Yak x _ _ _ _ _ _ _ _(YJ _ _ C _ _ Ac)Fn Look)as ->;reflexivity.
+right;assert(Fn:FLOOKUP Yi(strlit "frame_epilogue")=Some([],((Yh guestFn_frame_epilogue),One)))by(vm_compute;reflexivity).
pose proof(Yak x _ _ _ _ _ _ _ _(YJ _ _ C _ _ Ac)Fn Look)as ->;reflexivity.
- split;[|exact In];eapply reached_child;[exact Ac|].
destruct c;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];[eapply called_run|eapply bound_run];exact Enter.
Qed.
End QdLs.
Module QdLt.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QZ QU QN QT QJ QwT Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QQY Qm4 QaB QaZ Qab.
Import QM5 QbY Qap QaA QcL.
Lemma Ykjz {F} name sh e p(s t:state 64 F)k:evaluate(Dec name sh e p,s)=(None,t) ->source_work YF(Dec name sh e p)s=Some k ->exists v u j,eval s e=Some v/\ evaluate(p,set_var name v s)=(None,u) /\ t=YcU s u name/\ source_work YF p(set_var name v s)=Some j/\ k=1+operand_steps e+j.
Proof.
intros E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaW in W;cbn[work_layer]in W.
destruct(eval s e)as[v|];[|discriminate E];destruct(bool_decide _);[|discriminate E].
set(entry:=set_locals _ s)in*;rewrite<-YaW in W.
destruct(YaD YF p entry)as(j&J);rewrite J in W.
destruct(evaluate(p,entry))as[r u]eqn:R;injection E as -> <-;injection W as<-.
exists v,u,j;auto 8.
Qed.
Theorem Ykk0 {F}(s t:state 64 F)log n k:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->0<w2n n ->evaluate(journal_body,s)=(None,t) ->source_work YF journal_body s=Some k ->let i:=(n-n2w 1)%w in let slot:=YhA log i in exists en fin j,source_work YF YeHO en=Some j/\ k=19+j/\ w2n i+1=w2n n/\Ya en(strlit "r")slot/\ FLOOKUP(locals en)(strlit "t")=Some(Val(Yj s slot 0)) /\FLOOKUP(locals en)(strlit "key")=Some(Val(Yj s slot 8)) /\ memory en=memory s/\code en=code s/\Yl en=Yl(set_global journal_key(ValWord i)s) /\globals en=globals s|+(journal_key,ValWord i) /\ reached journal_body s YeHO en/\evaluate(YeHO,en)=(None,fin) /\Yl t=Yl fin.
Proof.
intros J N Pos Run Work;cbn zeta;rewrite YeHR in Run,Work.
destruct(Ya1 _ _ _ _ Run)as(mid&Dec&Tail).
rewrite YaW in Work;cbn[work_layer]in Work;rewrite Dec,<-YaW in Work.
destruct(YaD YF YeHQ mid)as(j0&J0);rewrite J0 in Work;injection Work as<-.
assert(Sub:eval s(Op asm.Sub[Var Global journal_key;Const(n2w 1)])=Some(ValWord(n-n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
pose proof Dec as Step;rewrite evaluate_eqn in Dec;cbn[evaluate_body]in Dec;rewrite Sub in Dec;destruct(is_valid_value _ _ _ _)in Dec;[injection Dec as<-|discriminate Dec].
set(i:=(n-n2w 1)%w)in*;set(u:=set_global journal_key(ValWord i)s)in*.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(unfold u,journal_key;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact J).
assert(Nu:FLOOKUP(globals u)(strlit "journal_n")=Some(ValWord i))by(unfold u,journal_key;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ykjz _ _ _ _ _ _ _ Tail J0)as(r&after&j1&Er&Tr& -> &J1& ->);rewrite(Yd2S u log i Ju Nu)in Er;injection Er as<-.
set(slot:=YhA log i)in*;set(a:=set_var(strlit "r")(ValWord slot)u)in*.
destruct(Ykjz _ _ _ _ _ _ _ Tr J1)as(tab&endtab&j2&Et&Tt& -> &J2& ->).
assert(R:Ya a(strlit "r")slot)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof Et as LoadTable;cbn[eval]in Et;rewrite R in Et;change(mem_load One slot(memaddrs a)(memory a)(structs a)=Some tab)in Et.
cbn[mem_load mem_load_f]in Et;destruct(classical_dec _)in Et;[injection Et as<-|discriminate Et].
set(b:=set_var(strlit "t")(Val(memory a slot))a)in*.
destruct(Ykjz _ _ _ _ _ _ _ Tt J2)as(key&fin&j&Ek&Tk& -> &J3& ->).
assert(Rb:Ya b(strlit "r")slot)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact R).
rewrite(YeHL b slot 8 key Rb Ek)in Tk,J3.
exists(set_var(strlit "key")(Val(Yj b slot 8))b),fin,j.
split;[exact J3|split;[change(1+(4+(6+(3+(5+j))))=19+j);lia|]].
split;[unfold i;rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n n);lia);change(w2n n-1+1=w2n n);lia|].
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
split;[exact Rb|split;[unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;unfold Yj;rewrite(proj1 WORD_ADD_0);reflexivity|]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[|exact(conj Tk eq_refl)]]]]]].
rewrite YeHR;eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Step]|apply dec_run;[exact(Yd2S u log i Ju Nu)|reflexivity]]|apply dec_run;[exact LoadTable|reflexivity]]|].
apply dec_run;[rewrite<-(YeHL b slot 8 key Rb Ek);exact Ek|reflexivity].
Qed.
End QdLt.
Module QdLu.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qaz Qjs Qeg.
Import Parameters.
Import Qdk QdJz Qnr Qau Qc6 QcL QbY Qap QaA QJ Qa2 Qes QdK0 QQY QM5 QtH QdLo QWX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem Ykk1 {F}(s t:state 64 F)hp row k rate:YIb s hp row ->12<=rate ->evaluate(YeHK,s)=(None,t) ->source_work YF YeHK s=Some k ->k+rate*room t<=60728+rate*room s.
Proof.
intros Ready0 Rate Run Work;pose proof Ready0 as(M&Ts&Ptr&L&R).
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&rv&z&Args&Look&Exec&_& ->).
rewrite(proj1 M)in Look;lookup_merge_table_body Look(Yh guestFn_htab_set).
assert(Entry:QJ.entry_call s(strlit "htab_set")YeHJ(Yh guestFn_htab_set)ls rt).
{ exists vs;split;[exact Args|rewrite(proj1 M);exact(conj Look(Ykw _ _ _ _ Run))]. }
destruct(Y2p _ _ _ Look)as(tab&key&val& -> &T&K&V).
set(en:=set_locals ls(dec_clock s))in*.
destruct(YaD YF(Yh guestFn_htab_set)en)as(j&J).
assert(Ready:YIb en hp row).
{ split;[exact M|split;[|exact(conj Ptr(conj L(Yzp s en hp row eq_refl R)))]].
unfold YeHJ in Args;cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "t")))with(FLOOKUP(locals s)(strlit "t"))in Args;rewrite Ts in Args.
destruct(eval s(Var Local(strlit "key")))in Args;[|discriminate Args].
destruct(eval s(YeHH 24))in Args;[|discriminate Args].
injection Args as Eq _ _;rewrite Eq;exact T. }
pose proof(YkZX en z hp row(Word val)rv j rate Ready V Rate Exec J)as Cost.
pose proof(YkZY _(proj1(proj2(proj2(proj2(proj2(proj2 Ready)))))))as Flat.
unfold YeHK in Work;rewrite YaW in Work;cbn[work_layer]in Work;unfold Yhk in Work.
rewrite Args,(proj1 M),Look in Work;fold en in Work;rewrite(proj2(N.eqb_neq _ _)(Ykw _ _ _ _ Run)),Exec,J in Work;injection Work as<-.
change(7+(j+0)+rate*room z<=60728+rate*room en);lia.
Qed.
Lemma Ykk2 {F}(s:state 64 F)hp row:YIb s hp row ->Qb5.Ybr s YeHN 60723.
Proof.
intros(M&Ts&Ptr&L&R).
apply(YaXC s(strlit "htab_del")[Var Local(strlit "t");Var Local(strlit "key")]60720).
intros vs b ls rt Args Look.
cbn[extra.OPT_MMAP eval]in Args;rewrite Ts in Args.
destruct(FLOOKUP(locals s)(strlit "key"))in Args;[|discriminate Args];injection Args as<-.
assert(D:FLOOKUP Yi(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_del,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
apply Ykjt with(hp:=hp)(r:=row);split;[exact M|split;[reflexivity|split;[exact Ptr|split;[exact L|eapply Yzp;[|exact R];reflexivity]]]].
Qed.
Lemma Ykk3 {F}(s t:state 64 F)hp row k rate:YIb s hp row ->12<=rate ->evaluate(YeHO,s)=(None,t) ->source_work YF YeHO s=Some k ->k+rate*room t<=8+60728+rate*room s.
Proof.
intros Ready Rate E W;pose proof(proj1 Ready)as M;unfold YeHO in E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite YaW in W;cbn[work_layer]in W.
destruct(eval s YeHI)as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _);rewrite<-YaW in W.
- destruct(YaD YF YeHK s)as(j&J);rewrite J in W;injection W as<-.
pose proof(Ykk1 s t hp row j rate Ready Rate E J).
change(7+j+rate*room t<=8+60728+rate*room s);lia.
- destruct(YaD YF YeHN s)as(j&J);rewrite J in W;injection W as<-.
pose proof(Ykk2 s hp row Ready _ _ _ E ltac:(discriminate)J).
assert(Same:room t=room s).
{ unfold room,Yru;rewrite(YbP(strlit "heap_ptr")_(YbL _ 10)YeHN ltac:(vm_compute;reflexivity)s t _(proj1 M)E);reflexivity. }
rewrite Same;change(7+j+rate*room s<=8+60728+rate*room s);lia.
Qed.
End QdLu.
Module QdLv.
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
Import QfR Qt4 Qat QZ QDz Qy9 QwT Qm4 QQ Qb4h Qab QN Qau Qae QT.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdLt QdLu QcL Qc6 Qes Qnr QaA Qap.
Theorem Ykk4 {F}(w u:state 64 F)bs pl rows n bo arr tx log buf address msg fence first prior wv k:let builder:=BuilderKeyBuffer buf in mapped w ->Yr8 w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->eval w journal_guard=Some(ValWord wv) ->wv<>n2w 0 ->evaluate(journal_body,dec_clock w)=(None,u) ->source_work YF journal_body(dec_clock w)=Some k ->k+12*room u<=60755+12*room w.
Proof.
intros builder Mw LiveW Guard Nz B Work.
pose proof LiveW as(count&Lw&Count&CapW& (hp&outer&members&_&_&_& (_&_&_&_&_&_&Jl&_) &_) &Targets& (h&os&fs&ws&Lay) &_&Ext&Cv).
destruct(YapM w wv Guard Nz)as(snap&m&_&Found&Pos).
rewrite Count in Found;injection Found as<-.
destruct(Ykk0(dec_clock w)u log count k Jl Count ltac:(lia)B Work)as(en&fin&j&J& -> &_&_&T&K&_&_&FrEn&Gl&_&Run&FrU).
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(Targets _ Lt)as(tab&key&old&Tab&Key&Val0&Known).
change(FLOOKUP(locals en)(strlit "t")=Some(Val(Yj w(YhA log(count-n2w 1)%w)0)))in T.
change(FLOOKUP(locals en)(strlit "key")=Some(Val(Yj w(YhA log(count-n2w 1)%w)8)))in K.
rewrite Tab in T;rewrite Key in K.
assert(Men:mapped en)by(change(mapped(Yl en));rewrite FrEn;exact Mw).
pose proof Lay as(H&Al&Lim&_).
assert(Floor:YS2(w2n(n2w 0:word 64)+96)prior).
{ intros p R;destruct(Cv p R)as(q&Iq& <-).
destruct(YDQ w bs pl rows n bo arr tx log builder msg fence first Lw q Ext Iq h os fs ws Lay)as((Low&_) &_).
change(0+96<=w2n(Yq q));unfold sourceBase in Low;lia. }
pose proof(Yf16 w bs pl rows n bo arr tx log buf buf buf msg fence first 0(n2w 0) (n2w 0)address w en count prior tab key LiveW Floor Count Lt Tab Key Known FrEn)as Target.
destruct Target as(h0&row&P&Addr&Row&_).
assert(He:Yn en h)by(unfold Yn;rewrite Gl,FLOOKUP_UPDATE;exact H).
assert(h0=h)by(unfold Yn in He,P;rewrite He in P;now injection P);subst h0.
assert(Ready:YIb en h row)by(exact(conj Men(conj(eq_trans T(f_equal(fun a=>Some(ValWord a))(eq_sym Addr)))(conj P(conj Lim(proj1 Row)))))).
pose proof(Ykk3 en fin h row j 12 Ready(N.le_refl _)Run J)as Paid.
assert(Same:room en=room w)by(unfold room,Yru;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(End:room u=room fin)by(unfold room;rewrite(f_equal(@globals _ _)FrU:globals u=globals fin);reflexivity).
rewrite End,<-Same;lia.
Qed.
End QdLv.
