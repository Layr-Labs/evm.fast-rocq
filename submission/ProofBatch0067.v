From Candidate Require Import ProofBatch0066 ProofBatch0026 ProofBatch0012 ProofBatch0058 ProofBatch0040 ProofBatch0047 ProofBatch0035 ProofBatch0022 ProofBatch0000 ProofBatch0014 ProofBatch0002 ProofBatch0007 ProofBatch0025 ProofBatch0041 ProofBatch0021 ProofBatch0023 ProofBatch0034 ProofBatch0057 ProofBatch0045 ProofBatch0059 ProofBatch0036 ProofBatch0024 ProofBatch0001 ProofBatch0003 ProofBatch0039 ProofBatch0013 ProofBatch0044 ProofBatch0043 ProofBatch0046 ProofBatch0063 ProofBatch0061 ProofBatch0018 ProofBatch0060 ProofBatch0056 ProofBatch0065 ProofBatch0053 ProofBatch0038 ProofBatch0029 ProofBatch0032 ProofBatch0037 ProofBatch0011 ProofBatch0006 ProofBatch0052 ProofBatch0049 ProofBatch0009 ProofBatch0004 ProofBatch0010 ProofBatch0028 ProofBatch0062 ProofBatch0054 ProofBatch0055 ProofBatch0008 ProofBatch0005 ProofBatch0019 ProofBatch0020 ProofBatch0051 ProofBatch0042 ProofBatch0050.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.InitE Require Challenge SourceSemantics NatE SubmissionModel Observations Parameters.
From InitE.Baseline Require Submission.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend Require backend_common.
From Galette.HOL.src.coretypes Require option.
Module Qar9.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qar8 Qrr QaP Qa3 FrameIterationWork Qab QN QJ Qbp QaH Qcs QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QT QBf Qx4 QbK QBE Qow Qrr.
Import lemmas.
Local Definition frame_call:=Y6p(strlit "frame_mem_release")(Yb5v continuation_pair).
Section Writes.
Context {F:Type}(en:state 64 F).
Let P(s:state 64 F):=YbqY(globals s).
Let keeps:=Yez finish_body en P.
Hypothesis C:code en=Yi.
Definition Ydyg:=forall s old v,reached finish_body en YZ2 s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord old) ->eval s(panLang.Load One(increment(strlit "rec")(n2w 8)))=Some v ->exists prev,v=ValWord prev/\w2n old<=w2n prev.
Local Lemma ordered_pop:Ydyg ->keeps YZ2.
Proof.
intros Pop s r t At(old&Cur&fp&sp&Fp&Sp&Range)Run Flow.
rewrite evaluate_eqn in Run;cbn[YZ2 evaluate_body]in Run.
destruct(eval s _)as[v|]eqn:V in Run;[|injection Run as<- <-;contradiction].
destruct(Pop s old v At Cur V)as(prev& -> &Bound).
destruct(is_valid_value _ _ _ _)in Run;[|injection Run as<- <-;contradiction];injection Run as<- <-;exists prev;split.
- cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- exists fp,sp;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat(destruct(decide _)as[Eq|_];[discriminate Eq|]);split;[exact Fp|split;[exact Sp|lia]].
Qed.
End Writes.
Import QgV Qbp QaH.
End Qar9.
Module QuR.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qgr QmN.
Open Scope N_scope.
Import QaN5 Qa3.
Import Qgm Qai QaH QeG Qa2 QG QT QN QJ Qgr Q6O QmN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Opaque YcAb baselineSubmission YYf.
Import Qar8 Qar9 Q0H Qb0.
Definition Ydyh {F}(start:state 64 F)credit:=forall lower,YC QG.entry_call start lower ->YB QG.entry_call start lower ->forall h,lower<=clock h+1 ->reached QG.entry_call start driver h ->exists n,YBo 1 h=Some n/\n<=credit.
Lemma Ydyi {F}(start:state 64 F):YcN9 start ->Ydyh start YYi.
Proof.
intros Roots lower U P h Time Head;pose proof(Roots lower U P h Time Head)as Root.
destruct(YbNJ h Root)as(n&Pot&Max);exists n;split;[|exact Max].
destruct Root as(ev&rec&E&R&K).
assert(Chain:spill_chain h ev rec[(ev,rec)])by(now constructor).
assert(Eq:Yhk h[(ev,rec)]=n).
{ apply(YHY h);[exists ev,rec,[(ev,rec)];auto 8|exact Pot]. }
unfold YBo,YcCQ;rewrite E,R;cbn[ValWord].
rewrite(YcCS _ _ _ _ Chain 1 ltac:(reflexivity));cbn[option_map];now rewrite YcCW,Eq.
Qed.
End QuR.
Module QarA.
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
Import Qa6 Qbd QY QaW QgW QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qan Qdf QcN QaW QvK QgW Qbd QnI.
Local Opaque functions keeps_key Qag.entry_ok YF1 forallb.
Import Qc1 QkH Qjp QmA QcN Qan Qc7.
Local Definition Ydyj(p:prog 64):bool:=match p with|DecCall k _ f _(panLang.Return(Var Local x))=>bool_decide(k=strlit "a" /\f=strlit "ws_get_account_optional" /\x=k) |_=>false end.
Definition Ydyk:=outside_names(map strlit["get_pre_tx_account";"idx_start_account";"incorporate_tx_into_block";"update_builder_from_tx";"account_deployable";"account_exists";"account_exists_and_is_empty";"calculate_delegation_cost";"check_transaction";"clear_account_preserving_balance";"create_ether";"create_finish";"depth0_prepare";"execute_block";"ext_code_of";"finish_child";"frame_prologue";"frame_start";"generic_call";"generic_create";"get_account";"get_account_optional";"get_pre_state_account";"get_pre_state_account_optional";"increment_nonce";"is_account_alive";"move_ether";"op_balance";"op_call";"op_callcode";"op_create";"op_create2";"op_delegatecall";"op_dispatch";"op_extcodecopy";"op_extcodehash";"op_extcodesize";"op_selfbalance";"op_selfdestruct";"op_sstore";"op_staticcall";"prepare_dispatch";"process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";"process_transaction";"process_unchecked_system_transaction";"process_withdrawals";"run_frames";"set_account_balance";"set_code";"set_delegation";"set_storage";"start_child";"validate_authorization_checks"]).
Example witness_after_init_checked:forallb(cut_entry Yeg Ydyj Ydyk)(functions guestAst)=true/\ YfA Yeg Ydyj Ydyk QG.entry_call=true/\ YfA Yeg Ydyj Ydyk after_block_read=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ydyl input ctxt s0 k sys p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read sys ->reached after_block_read sys p u ->exists bs ptr,FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals u)YaF=Some(ValWord ptr) /\w2n ptr+64<=w2n bs/\w2n YG<=w2n bs.
Proof.
intros D start Root Later;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct witness_after_init_checked as(Closed&Safe&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q&st&K&Visit&From).
pose proof(Yc7 Yeg _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(Ycvj input ctxt s0 k st D Visit)as(bs&ptr&B&P&Fit).
destruct(YcU8 input ctxt s0 k st D Visit)as(hp&H&Hi&owner&tab&B' &Slot&Floor&_);rewrite B in B';injection B' as<-.
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(YN _ _ C _ _ Visit)as Cs.
assert(Stable:keeps_key YaF YsS Yev=true)by(vm_compute;reflexivity).
exists bs,ptr;split;[rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full));exact B|split;[rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)_ _ _ _ Cs Stable Full));exact P|exact(conj Fit Floor)]].
Qed.
End QarA.
Module QarB.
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
Import QAw.
Open Scope N_scope.
Import QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaH QG.
Import SourceSemantics.
Import Qag QiB Qdx Qap Ql1 Qav Qbs.
Import asm.
Import panLang.
Import Parameters.
Import SourceSemantics Parameters.
Import QHK QyN QZJ QhA QaMx QhW Qc7 QaQ QbG QhI QaM QCr QaYm Qav.
Section BeforeTarget.
Variable key:mlstring.
Variables(allow:funname->bool)(mark:prog 64->bool).
Hypothesis Closed:forallb(Qag.entry_ok key allow)(functions guestAst)=true.
Fixpoint YCm(p:prog 64):bool:=if mark p then true else match p with|Dec _ _ _ q=>YCm q|Seq a q=>keeps_key key allow a&&YCm q|DecCall _ _ f _ q=>allow f&&YCm q|_=>false end.
Lemma Ydym {F} goal(u:state 64 F)p s:caller_path mark goal u p s ->code s=Yi ->YCm p=true ->FLOOKUP(globals u)key=FLOOKUP(globals s)key.
Proof.
intros Path;induction Path;intros C Safe;[reflexivity| | |].
- cbn[YCm]in Safe;rewrite H in Safe;exact(IHPath C Safe).
- cbn[YCm]in Safe;rewrite H in Safe;apply andb_true_iff in Safe as[A B].
assert(Cm:code mid=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ H0);exact C).
rewrite(IHPath Cm B);exact(Yao key allow Closed(a,s)C A _ _ H0).
- cbn[YCm]in Safe;rewrite H in Safe;apply andb_true_iff in Safe as[A B].
assert(Cm:code mid=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ H1);exact C).
rewrite(IHPath Cm B);change(FLOOKUP(globals mid)key=FLOOKUP(globals s)key).
exact(Yao key allow Closed(pc,set_locals ls(dec_clock s))C(YCw key allow Closed _ _ _ _ _ _ C H0 A)_ _ H1).
Qed.
End BeforeTarget.
Definition Ydyn:=Eval vm_compute in grow_preparation 14[strlit "ws_account_leaf";strlit "alloc"].
Definition Ydyo f:=existsb(fun g=>bool_decide(f=g))Ydyn.
Definition Ydyp:=Yh guestFn_ws_get_account_optional.
Example predecode_key_checks:forallb(Qag.entry_ok(strlit "scratch_ptr")Ydyo)(functions guestAst)=true/\ YCm(strlit "scratch_ptr")Ydyo YcOg Ydyp=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition Ydyq f:=Yr6 f&&negb(bool_decide(f=strlit "ws_get_account_optional")).
Example decoder_spine_checks:forallb(YaD YcOg Ydyq)(functions guestAst)=true/\ checked_spine YcOg Ydyq Ydyp=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Ydyr {F}(s u:state 64 F):code s=Yi ->reached after_block_read s Yw0 u ->FLOOKUP(globals u)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr").
Proof.
intros C At.
destruct(Ycvb YJK YcOe s u Yw0(proj1 decode_sources)eq_refl eq_refl eq_refl C At eq_refl)as(m&Visit&Ed).
destruct(seq_child_cases _ _ _ _ _ Ed)as[[_ ->]|[Bad _]];[|discriminate Bad].
destruct(Ya3 _ _ _ _ Visit)as[(Bad&_)|(q&v&Edge&Tail)];[discriminate Bad|].
change(child_run(DecCall(strlit "a")One(strlit "ws_get_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a"))))s q v)in Edge.
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&_)end.
assert(Fn:FLOOKUP Yi(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(Ydyp,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
exact(Ydym _ _ _(proj1 predecode_key_checks)_ _ _ _(YX0 _ _(proj1 decoder_spine_checks)_(proj2 decoder_spine_checks) (set_locals ls(dec_clock s))m YcOe C Tail eq_refl)C(proj2 predecode_key_checks)).
- destruct(Ya3 _ _ _ _ Tail)as[(Bad&_)|(q&z&Bad&_)];[discriminate Bad|inversion Bad].
Qed.
End QarB.
Module QarC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QDJ Qc7 Qzx Qav QaQ QaV QaY Qfe QgF QQ Qig Qaf Qaq QJ Qmx QN QG QDB Qan QY.
Open Scope N_scope.
Example only_witness_hash:excludes_site YbqD YpK after_block_read=true.
Proof. vm_compute;reflexivity. Qed.
Lemma witness_hash_site {F}(en s:state 64 F)p args:code en=Yi ->reached after_block_read en p s ->YJ p(strlit "keccak256")args ->hash_site p=true.
Proof.
intros C At Here;pose proof(YaR _ _(proj1 only_dispatch_hash)_ _ _ _ C only_witness_hash At)as Good.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];lazymatch type of Good with YbqD ?p=false=>change(negb(hash_site p)=false)in Good end;exact(proj1(Bool.negb_false_iff _)Good).
Qed.
Example hash_avoids_evm_error:evm_safe_callee 6(strlit "keccak256")=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ydys {F}(start en s t:state 64 F)p args b ls rt r:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start after_block_read en ->reached after_block_read en p s ->YJ p(strlit "keccak256")args ->QJ.entry_call s(strlit "keccak256")args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->Yah r ->forall frame,(forall a,cells frame a ->scratchStart<=w2n a) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros M Base Root At Here Enter Run Flow frame High Own.
pose proof(reached_trans _ _ _ _ _ _ Root At)as All.
pose proof(YN _ _(proj1 M)_ _ All)as C.
pose proof(witness_hash_site en s p args(YN _ _(proj1 M)_ _ Root)At Here)as Mark.
pose proof(Ybpp _ _ _ _ _ _(proj1 hash_sources)eq_refl(proj1 M)All Mark)as ->.
destruct Here as(_& <-);destruct Enter as(vs&A&L&Tick);rewrite C in L.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Yn9 6 _ hash_avoids_evm_error _ _ _ _ L(set_locals ls(dec_clock s))t ex C Run). }
destruct(YbqF start s M Base All)as(out&Out&Fit).
destruct(YbqH start s YMO M Base eq_refl All)as(St&Pad&As&Ap&Sroom&Proom).
assert(Top:w2n YG<=scratchStart)by(change(2701132496<=2952790016);lia).
assert(Limit:scratchStart<dimword 64)by(change(2952790016<18446744073709551616);lia).
change(extra.OPT_MMAP(eval s)Ybq9=Some vs)in A;cbn[Ybq9 extra.OPT_MMAP eval]in A;rewrite Out in A;destruct(FLOOKUP(locals s)(strlit "addr"))as[x|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?entry)=_=>refine(Ybnf entry t YcZ YcY out 20 v C St Pad _ _ ltac:(change(20<18446744073709551616);lia)As Ap ltac:(lia)ltac:(lia)ltac:(lia)Run frame _ Own)end.
all:try exact Own;try reflexivity.
all:unfold YzR,YiR,Yok;repeat split;intros a Cell Over;specialize(High _ Cell);lia.
Qed.
End QarC.
Module Q7q.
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
Import QCr Qc7 Qag QaMx Qzx Qaw Qah QaQ QaN4 QAl QQ QZJ Qc1 Qai QarB Qaf QgV Qaq QJ QY QN Qae QaMy QG Qak QhW QaYo QarC Qad Qh9.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.
Theorem Ydyt input ctxt s0 k st last rv nib addr base sp lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read st ->scratchStart<=w2n addr ->Yn st base ->w2n base<=w2n Yy ->FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock last ->FLOOKUP(globals st)YaF=Some(ValWord nib) ->w2n nib+64<=w2n addr ->evaluate(after_block_read,st)=(Some(panSem.Return rv),last) ->memory last addr=memory st addr.
Proof.
intros D start Root Floor Hp Fit Sp Cap U Saved Cut Nib Below Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
pose proof(YN _ _(proj1 M)_ _ Root)as C.
apply(YkW st last addr rv C);[|exact Run];split.
- intros site f xs Sem Here;unfold YcvG in Sem;apply Bool.orb_true_iff in Sem as[H|H];apply bool_decide_spec in H;subst f;intros u b ls rt r t At Prior Enter E Flow;pose proof At as Visit.
+refine(Ydys start st u t site xs b ls rt r M Base Root Visit Here Enter E Flow(Yjx addr(memory st addr))_ Prior);intros a Eq;change(a=addr)in Eq;subst;exact Floor.
+pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All;assert(Lane:=YcPv start u site xs _ ls rt M Base All Here Enter).
assert(Mark:YJK site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(Ybpp _ _ _ _ _ _(proj1 decode_sources)eq_refl(proj1 M)All Mark)as ->.
pose proof(Yxt _ _ _ _ At)as Time;rewrite Run in Time;cbn[snd]in Time.
destruct(Ycvh start st u base lower M Base U Saved Root Hp Fit At ltac:(lia))as(hp&fp&sc&Ptr&Ord&_).
assert(Arenas:YcPI(set_locals ls(dec_clock u))addr).
{ exists hp,fp,sc;split;[exact Ptr|split;[exact Ord|]].
destruct(proj2 Ptr)as(_&S);rewrite(Ydyr st u C At),Sp in S;injection S as<-;exact Cap. }
assert(Fields:YcPH(set_locals ls(dec_clock u))).
{ split;[|exact Lane];intros i e field_state val In Seen Read.
assert(Cs:code u=Yi)by exact(YN _ _(proj1 M)_ _ All).
pose proof Enter as(vs&Args&Look&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _ Cs decoder_code Look)as Eq;subst b.
exact(YcPS start u field_state Yw0 xs _ ls rt i e val(proj1 M) (YXh input ctxt s0 k D)All Here Enter Seen Read). }
unfold YnW in*;rewrite(YcPK start u t Yw0 xs b ls rt r addr M Base All Here Enter Floor Arenas Fields E Flow);exact Prior.
- intros site u f xs b ls rt At Here Fixed Enter;apply bool_decide_spec in Fixed;subst f.
pose proof(proj2(Yaf YaF Yr6(proj1 witness_nibble_key)_ _ _ _ C(proj2 witness_nibble_key)At))as G.
apply(Ycvm st u site xs b ls rt nib addr C At Here Enter);[rewrite G;exact Nib|exact Below].
Qed.
End Q7q.
Module QarD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QmR Qc7 QT QcS Qci Qav QiZ Qlc QnH QQ Qeh Qf7 QdI QJ QN Qqa QRz QG Qmo.
Open Scope N_scope.
Local Definition observe_account_witness(p:prog 64):bool:=match p with DecCall k One f[Var Local addr] (panLang.Return(Var Local x)) =>bool_decide(k=strlit "a")&&bool_decide(f=strlit "ws_get_account_optional")&&bool_decide(addr=strlit "addr")&&bool_decide(x=strlit "a") |_=>false end.
Local Example witness_observer_checked:forallb(YaD observe_account_witness Ynx)(functions guestAst)=true/\ forallb(YaD observe_account_witness Qlc.writer_family)(functions guestAst)=true/\ forallb(YaD observe_account_witness Ykd)(functions guestAst)=true/\ excludes_site observe_account_witness Ykd YgO=true/\ observe_account_witness after_block_read=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example prologue_scratch_checker:excludes_site YFp neutral prologue=true/\ check_live false prologue=true/\YrL prologue.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yi.
Theorem Ydyu {F}(en st:state 64 F)cap:code en=Yi ->YeK cap(globals en) ->reached prologue en after_block_read st ->YeK cap(globals st).
Proof.
intros Code Order Visit.
destruct witness_observer_checked as(Closed&_&_&_&Mark).
destruct prologue_scratch_checker as(Stable&Live&Safe).
exact(YdAA prologue en st cap after_block_read observe_account_witness Closed Code Stable Live Safe Order Visit Mark).
Qed.
Theorem Ydyv {F}(start st:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start after_block_read st ->YgZ st.
Proof.
intros Map Base Visit;destruct witness_observer_checked as(_&Writers&Init&First&Mark).
exact(YdbN start st observe_account_witness after_block_read Map Base Writers Init eq_refl eq_refl First Mark Visit).
Qed.
End QarD.
Module QYi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qc7 QT Qav QiZ Qlc Qf7 QJ Qmo.
Open Scope N_scope.
Local Definition observe_account_witness(p:prog 64):bool:=match p with DecCall k One f[Var Local addr] (panLang.Return(Var Local x)) =>bool_decide(k=strlit "a")&&bool_decide(f=strlit "ws_get_account_optional")&&bool_decide(addr=strlit "addr")&&bool_decide(x=strlit "a") |_=>false end.
Local Example witness_observer_checked:forallb(YaD observe_account_witness Ynx)(functions guestAst)=true/\ forallb(YaD observe_account_witness Qlc.writer_family)(functions guestAst)=true/\ forallb(YaD observe_account_witness Ykd)(functions guestAst)=true/\ excludes_site observe_account_witness Ykd YgO=true/\ observe_account_witness after_block_read=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QarD.
Local Definition deposit:=Yh guestFn_create_finish.
End QYi.
Module Qwd.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qai QJ Qa3 FrameIterationWork Qbp Qcs Qow Qkz Qab QN QT QaX QaH QZ QaG QaP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QaKL Qk8 Qap Qbv QgV.
  Definition Y2n(sp fp:word 64):=(w2n sp<=?scratchEnd)&&aligned 3 sp&&YcDd sp fp.
Definition Y5l {F}(s:state 64 F):=exists ev rec,YF s ev/\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\ YH ev/\scratchStart<=w2n rec/\w2n rec+104<=w2n ev/\ (Yl s rec 16=Word(n2w 0) \/Y2n(load_table(memory s)rec 48)(load_table(memory s)rec 56)=true).
Definition Ydyw {F}(start:state 64 F):=forall lower,YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->forall head pre,reached QG.entry_call start driver head ->Qbp.driver_prefix head pre ->Yam Yap pre=true ->lower+1<=clock pre ->Y5l pre.
Lemma Ydyx sp fp:Y2n sp fp=true ->w2n sp<=scratchEnd/\aligned 3 sp/\Y0K sp fp.
Proof. unfold Y2n;rewrite !andb_true_iff,N.leb_le,YcDe;tauto. Qed.
End Qwd.
Module QDK.
Import QZ.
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
Import QG Qg4 QkR Qai Qag Qcu Qck Qb7 QJ Qaf QT QN Qap QdP QaH QaG Qab Qa3 FrameIterationWork.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qwd Qfy Qb0 QaP Qbp.
Theorem Ydyy input ctxt s0 k lower head ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Yb6P head ->lower<=clock head+1 ->YF head ev ->FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord rec) ->YH ev/\scratchStart<=w2n rec/\w2n rec+104<=w2n ev.
Proof.
intros D start U P At Time Ev Cur.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YcN7 _ _ C At)as(x&y&Cl&_&Xt&Call&End).
assert(Cx:=YN _ _ C _ _ Xt).
assert(Eq:globals head=globals y)by exact(f_equal snd End).
unfold YF in Ev;rewrite Eq in Ev,Cur.
rewrite(Yao _ _(proj1 active_writer_table)(Qck.start_call,x)Cx eq_refl _ _ Call)in Ev.
rewrite(Yao _ _(proj2 active_writer_table)(Qck.start_call,x)Cx eq_refl _ _ Call)in Cur.
destruct(Y0a input ctxt s0 k lower x ev D U P Xt ltac:(lia)Ev)as(r&Fr&Ptr&Low&Gap).
change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))in Cur;rewrite Cur in Ptr;injection Ptr as<-;auto.
Qed.
Lemma Ydyz {F}(s t:state 64 F):memory t=memory s ->globals t=globals s ->Y5l s ->Y5l t.
Proof.
intros M G(ev&rec&E&R&Fr&Lo&Gap&Valid);exists ev,rec;unfold YF,Yl in*;now rewrite M,G.
Qed.
Theorem Ydz0 input ctxt s0 k lower head:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start driver head ->lower<=clock head+1 ->Yoy head ->Y5l(Ydf head).
Proof.
intros D start U P At Time(ev&rec&Ev&Cur&Tag).
destruct(Ydyy input ctxt s0 k lower head ev rec D U P At Time Ev Cur)as(Fr&Lo&Gap).
apply(Ydyz head _ eq_refl eq_refl).
exists ev,rec;exact(conj Ev(conj Cur(conj Fr(conj Lo(conj Gap(or_introl Tag)))))).
Qed.
Definition Ydz1 {F}(start:state 64 F)lower:=forall head x y,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Y5l x ->Y5l y.
Theorem Ydz2 input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YdYT start -> (forall lower,YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Ydz1 start(lower+1)) ->Ydyw start.
Proof.
intros D start Roots Next lower U P head pre At Prefix;induction Prefix as[|x y Past IH On Step];intros Active Time.
- assert(T:lower+1<=clock head+1)by(change(lower+1<=clock head)in Time;lia).
destruct(Roots(lower+1)U P head T At)as(n&Credit).
exact(Ydz0 input ctxt s0 k lower head D U P At ltac:(lia)(YdYU head n Credit)).
- apply(Next lower U P head x y At Past On Step Active Time).
apply IH;[exact On|];pose proof(evaluate_clock _ _ _ _ Step)as T;change(clock y<=clock x-1)in T;lia.
Qed.
End QDK.
Module QarE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qab FrameIterationWork QaF Qa3 QaP QaH Qbp QaX Qd7 QbG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition dispatch_edges:=[declaration_tail;seq_first;conditional_no;conditional_no;declaration_tail;conditional_no;declaration_tail].
Example dispatch_iteration_route:unique_route dispatch_edges(invokes_name(strlit "op_dispatch"))YR Yz.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma first_frame_edge {F} p q(s u:state 64 F):p<>q ->child_run(Seq p q)s p u ->Yj u=Yj s.
Proof. intros Ne Run;destruct(seq_child_cases _ _ _ _ _ Run)as[(_& ->)|[Bad _]];[reflexivity|contradiction]. Qed.
Lemma decl_frame_edge {F}k sh e p(s u:state 64 F):child_run(Dec k sh e p)s p u ->Yj u=Yj s.
Proof. intro H;inversion H;reflexivity. Qed.
Lemma if_frame_edge {F}g p q t(s u:state 64 F):child_run(If g p q)s t u ->Yj u=Yj s.
Proof. intro H;inversion H;reflexivity. Qed.
Lemma dispatch_route_frame {F}(s t:state 64 F):follows_route dispatch_edges YR s Yz t ->Yj t=Yj s.
Proof.
intros R.
repeat lazymatch type of R with|_=>first[lazymatch type of R with follows_route _ _ ?src _ _=>let q:=fresh "q" in let u:=fresh "u" in let Child:=fresh "Child" in let Edge:=fresh "Edge" in let E:=fresh "E" in destruct R as(q&u&Child&Edge&R);injection Child as<-;assert(E:Yj u=Yj src)by(first[eapply first_frame_edge;[|exact Edge];discriminate|eapply decl_frame_edge;exact Edge|eapply if_frame_edge;exact Edge])end|fail 1]end.
destruct R as(_& ->);congruence.
Qed.
End QarE.
Module Qcj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qap Qgk QaH QJ Qa3 FrameIterationWork Qb7 QaP Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap FrameIterationWork.
Import Parameters.
Import Qbp.
Lemma Yck {F}(s x:state 64 F):driver_prefix s x ->reached driver s Yce x.
Proof.
intro P;induction P as[|u v Past Inside On Iter];[apply Yaxn|].
destruct(Yfo u On)as(w&Guard&NZ&Cl);eapply reached_child;[exact Inside|exact(while_next_run _ _ _ w None v Guard NZ Cl Iter(or_introl eq_refl))].
Qed.
End Qcj.
Module QZf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaQ Qap Qaa QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qnw QnV QaV QdT Qaa Qhi QTL Qes QBa QuV QuH QadS.
Lemma Ydz3(parent child rec addr:word 64):YH parent ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->cells(suspended_output parent rec)addr ->w2n parent<=w2n addr \/w2n rec<=w2n addr<w2n rec+104.
Proof.
intros(_&Roof&_)Gap Above[(i& [<-|[<-|[]]] & ->)|(i& [<-|[<-|[<-|[]]]] & ->)];change(w2n parent+280<=2965299200)in Roof;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem Ydz4 {F}(s t:state 64 F)child rec parent r:mapped s ->YH child ->YH parent ->YF s child ->Yhs s child ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->Yv8 s child rec ->holds(suspended_output parent rec)(memory s) -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yah r ->Yv8 t child rec/\holds(suspended_output parent rec)(memory t).
Proof.
intros M Fc Fp Ev(base&sp&cap&fp&top&B&S&C&Size&Limit&Low&Gap&Hi&Lo&Floor&Ordered&Top)Rec Parent(base' &cap' &top' &B' &C' &Hi' &Below&Apart)Packet Width Run Flow.
rewrite B in B';injection B' as<-;rewrite C in C';injection C' as<-;rewrite Hi in Hi';injection Hi' as<-.
assert(Loc:forall addr,cells(suspended_output parent rec)addr ->w2n parent<=w2n addr \/w2n rec<=w2n addr<w2n rec+104)by(intros addr;exact(Ydz3 parent child rec addr Fp Rec Parent)).
assert(SeparatedRanges:forall addr,cells(suspended_output parent rec)addr ->YdBw child addr).
{ intros addr In i I Eq;pose proof(Loc addr In)as Range;apply(f_equal w2n)in Eq;rewrite Yq in Eq.
- destruct I as[<-|[<-|[<-|[]]]];lia.
- pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;destruct I as[<-|[<-|[<-|[]]]];lia. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+destruct(Ydfg s t child base sp cap fp top rv M Fc Ev B S C Room(proj2 Limit)Low Gap Hi Lo Floor Ordered Top Width Run)as(Gl&Bt&Ct).
split;[exists base,cap,top;rewrite Gl;auto 8|apply(holds_local _(memory s)(memory t));[|exact Packet]].
intros addr In;apply(Y2j s t child base cap sp rv M Fc Ev B S C Room(proj2 Limit)ltac:(pose proof(w2n_lt child);lia)Width Run).
*specialize(Loc addr In);unfold Ymy;lia.
*exact(SeparatedRanges addr In 16 ltac:(cbn;auto)).
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*destruct(YdC1 s t child sp cap fp top rv M Fc Ev S C Hi Lo Floor Ordered ltac:(lia)ltac:(lia)Width Run)as(Keep&New).
destruct(New Top)as(ns&Bn&Height&Cn&NewLow&Span&Fpn&Topn&NewOrder).
assert(Sz:w2n(n2w(YBe cap):word 64)=YBe cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold YBe;change(dimword 64)with 18446744073709551616;lia]).
split;[exists ns,(n2w(YBe cap)),ns;split;[exact Bn|split;[exact Cn|split;[exact Topn|rewrite Sz;split;[lia|left;lia]]]]|].
apply(holds_local _(memory s)(memory t));[|exact Packet];intros addr In;apply Keep;[specialize(Loc addr In);lia|exact(SeparatedRanges addr In)].
*destruct(YbVC s t child sp cap _ M Fc Ev S C Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(YSB s t child sp cap ex M Fc Ev S C Size(proj2 Limit)Run)as(_&_&Eq).
split;[apply(Ydfe s t child rec Eq);exists base,cap,top;auto 8|now rewrite(f_equal fst Eq:memory t=memory s)].
Qed.
End QZf.
Module QZk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qcf Qa4 QbI QaQ Qap Qaa QZ QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qfh Qmy QZ QaV Qaa QBa QuV QZf Qob QnO Qa7.
Lemma Ydz5 {F}(s t:state 64 F)child parent rec offsets:YH child ->YH parent ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent -> (forall i,List.In i offsets ->i<280/\i<>8/\i<>232) ->FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr") -> (forall addr,(forall i,List.In i offsets ->addr<>(child+n2w i)%w) ->memory t addr=memory s addr) ->Yv8 s child rec ->holds(suspended_output parent rec)(memory s) ->Yv8 t child rec/\holds(suspended_output parent rec)(memory t).
Proof.
intros Fc Fp Gap Above Fields Keys Keep(base&cap&top&Base&Cap&Top&Order)Packet.
assert(Header:forall j,List.In j[8;232] ->Yl t child j=Yl s child j).
{ intros j J;unfold Yl;apply Keep;intros i I Eq;destruct(Fields i I)as(B&I8&I232).
apply YdI in Eq;destruct J as[<-|[<-|[]]];change(dimword 64)with 18446744073709551616 in*;lia. }
split;[exists base,cap,top;rewrite !Header by(cbn;auto);now rewrite Keys|].
apply(holds_local _(memory s)(memory t));[|exact Packet];intros addr Own;apply Keep;intros i I Eq.
pose proof(Ydz3 parent child rec addr Fp Gap Above Own)as Loc;pose proof(proj1(Fields i I))as Small;pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
apply(f_equal w2n)in Eq;rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Ydz6 {F}(s t:state 64 F)f args p ls rt child rec parent r:Ydz Yd3m f=true ->mapped s ->YF s child ->YH child ->YH parent ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->Yv8 s child rec ->holds(suspended_output parent rec)(memory s) ->Yv8 t child rec/\holds(suspended_output parent rec)(memory t).
Proof.
intros Name M Ev Fc Fp Gap Above Enter Run;apply(Ydz5 s t child parent rec Yd3l Fc Fp Gap Above).
- intros i[<-|[<-|[<-|[<-|[]]]]];lia.
- destruct Enter as(vs&_&L&_);rewrite(proj1 M)in L.
pose proof((proj1(forallb_forall _ _))placed_slot_keys(strlit "scratch_ptr") (or_introl eq_refl))as K.
exact(YbM _ 5 f((proj1(forallb_forall _ _))K f(Ync _ _ Name))vs p ls rt L(set_locals ls(dec_clock s))t r(proj1 M)Run).
- destruct mark_slot_programs as(Calls&Globals);pose proof Enter as(vs&_&L&_);rewrite(proj1 M)in L.
pose proof(Yx9 _ _ Calls f vs p ls rt Name L)as Check.
intros addr Away;set(en:=set_locals ls(dec_clock s))in*.
pose proof(YDT p en child _ _ addr(proj1 M)Ev(YA1 _ _ Globals)(Yx9 _ _ Calls)Check Away)as Foot.
exact(Yh0 p en addr(proj1 M)Foot(_,_) (reached_root _ _) (QbI.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run).
Qed.
Lemma suspended_pop {F}(s t:state 64 F)child rec parent r:mapped s ->YF s child ->YH child ->YH parent ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->evaluate(Yh guestFn_stack_pop,s)=(r,t) ->Yah r ->Yv8 s child rec ->holds(suspended_output parent rec)(memory s) ->Yv8 t child rec/\holds(suspended_output parent rec)(memory t).
Proof.
intros M Ev Fc Fp Gap Above Run Flow Bank Packet;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct(YEV s child 16 M Fc Ev ltac:(lia)eq_refl)as(sp&Read).
destruct(YGT s t child sp rv Ev Read Run)as(G&H&W).
apply(Ydz5 s t child parent rec[16]Fc Fp Gap Above);[intros i[<-|[]];lia|now rewrite G|intros a Away;apply W;apply Away;cbn;auto|exact Bank|exact Packet].
- pose proof(YR8 s t tag ex(proj1 M)Run)as Eq.
split;[exact(Ydfe s t child rec Eq Bank)|now rewrite(f_equal fst Eq:memory t=memory s)].
Qed.
End QZk.
Module QMM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qa4 Qbc QaQ Qap QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qfx Qgu Qak Qac Qfa Qbo Qaj Qm7 Qob QlK.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qct QBa QuV QZf QZk.
Lemma Ydz7 {F}stmt(s t:state 64 F)ev rec parent fuel r:Yeo(effect_function YcN fuel)stmt=true ->mapped s ->YH ev ->YH parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->Ya9 s ev rec ->Yv8 s ev rec ->holds(suspended_output parent rec)(memory s) ->evaluate(stmt,s)=(r,t) ->YaX r ->Ya9 t ev rec/\Yv8 t ev rec/\holds(suspended_output parent rec)(memory t).
Proof.
intros Static M Fr Fp Gap Above Live Bank Packet Run Flow;set(P:=fun x:state 64 F=>Ya9 x ev rec/\Yv8 x ev rec/\holds(suspended_output parent rec)(memory x)).
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y E D B(S&Bankx&Px);split;[exact(YiU x y ev rec E S)|split;[exact(Ydfe x y ev rec E Bankx)|now rewrite(f_equal fst E:memory y=memory x)]]. }
assert(Init:P s)by(exact(conj Live(conj Bank Packet))).
refine(YvW stmt s P Transport _(Yqm stmt s P Transport YcN _ M fuel)M stmt Static s r t(reached_root _ _)Init Run Flow).
intros site f args Check Here x p ls rt o z Visit((Ex&Cur&Empty&St) &Bx&Px)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k(map strlit["ev";"cur_cont";"evm_empty"]) ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))effect_handler_keys k In)as Ks.
exact(YbM k 7 f((proj1(forallb_forall _ _))Ks f(YCc f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
split.
{ split;[unfold YF;rewrite KeysZ by(cbn;auto);exact Ex|split;[rewrite KeysZ by(cbn;auto);exact Cur|split]].
- destruct Empty as(w&W);exists w;rewrite KeysZ by(cbn;auto);exact W.
- unfold YcN in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+exact(Yd9Q x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(Yd9P(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Body Good).
+apply bool_decide_spec in Push;subst f;destruct(YFr x args p ls rt(proj1 Mx)Enter)as(-> &Width);exact(Yd9O(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Body Good). }
unfold YcN in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- exact(Ydz6 x z f args p ls rt ev rec parent o Slot Mx Ex Fr Fp Gap Above Enter Body Bx Px).
- apply bool_decide_spec in Pop;subst f;assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->;exact(suspended_pop(set_locals ls(dec_clock x))z ev rec parent o Mx Ex Fr Fp Gap Above Body Good Bx Px).
- apply bool_decide_spec in Push;subst f;destruct(YFr x args p ls rt(proj1 Mx)Enter)as(-> &Width);exact(Ydz4(set_locals ls(dec_clock x))z ev rec parent o Mx Fr Fp Ex St Gap Above Bx Px Width Body Good).
Qed.
End QMM.
Module QRt.
Import QN Qbv.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qwd QGB QeG Qaa Qap QaG QZ QQ.
Open Scope N_scope.
Lemma Ydz8 {F}(s t:state 64 F):Y5l s ->(forall ev,YF s ev ->YH ev ->Yay5 s t ev) ->Y5l t.
Proof.
intros(ev&rec&E&R&Fr&Lo&Gap&Valid)Eff.
destruct(Eff ev E Fr)as(Ev&Cur&Cells).
assert(K:forall off,off<104 ->Yl t rec off=Yl s rec off).
{ intros off Bound;apply Cells;left;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
exists ev,rec;unfold YF in*;rewrite Ev,Cur.
split;[exact E|split;[exact R|split;[exact Fr|split;[exact Lo|split;[exact Gap|]]]]].
destruct Valid as[Tag|Safe].
- left;now rewrite K by lia.
- right;unfold load_table in*;change(Y2n(theWord(Yl t rec 48))(theWord(Yl t rec 56))=true).
now rewrite !K by lia.
Qed.
Import Classical.
Import panProps.
Import QfP QbQ Qh6 QU FrameIterationWork Qab.
Local Opaque evaluate Yi guestAst.
Lemma Ydz9 {F}(s t:state 64 F)err rv:mapped s ->empty_word s ->Y5l s ->Ya s(strlit "err")err ->evaluate(YnY,s)=(Some(panSem.Return rv),t) ->Y5l t.
Proof.
intros M Empty(ev&rec&E&R&Fr&Lo&Gap&Valid)Err Run.
destruct(Ypr s t ev rec err rv[strlit "ev";strlit "cur_cont"]eq_refl M Empty E R Fr Gap Err Run)as(Keys&Cells).
assert(K:forall off,off<104 ->off<>32 ->Yl t rec off=Yl s rec off).
{ intros off Bound Other;apply Cells;split.
- intros i I Eq;assert(Small:i<280)by(cbn[List.In]in I;intuition lia).
destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi.
apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt ev);lia);lia. }
exists ev,rec;unfold YF in*;rewrite !Keys by(cbn;auto).
split;[exact E|split;[exact R|split;[exact Fr|split;[exact Lo|split;[exact Gap|]]]]].
destruct Valid as[Tag|Safe].
- left;now rewrite K by lia.
- right;unfold load_table in*;change(Y2n(theWord(Yl t rec 48))(theWord(Yl t rec 56))=true).
now rewrite !K by lia.
Qed.
Import Qbp QJ QaP Qa3 QaH.
End QRt.
Module QTf.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qag QjO.
Open Scope N_scope.
Definition YdzA(f:funname):=negb(bool_decide(f=strlit "main") ||bool_decide(f=strlit "evm_init")).
Example empty_key_call_graph:List.forallb(entry_ok(strlit "evm_empty")YdzA)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YdzB {F}(s t:state 64 F)r:code s=Yi ->evaluate(YcH,s)=(r,t) ->FLOOKUP(globals t)(strlit "evm_empty")=FLOOKUP(globals s)(strlit "evm_empty").
Proof. intros Code Run;exact(Yao _ _ empty_key_call_graph(YcH,s)Code eq_refl r t Run). Qed.
End QTf.
Module QEx.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbK Qdx Qaj Qab QJ Qaf QQ QN QT Qaq QcK Qak Qbc Qac.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qar1.
Import QRt QDK Qwd Qcf QbI ProtectedGlobal Qea Qap.
Definition YdzC:list N:=[0;8;16;24;32;40;48;56;64;72;80;88;96;104;112;120;128;136;144;152;160;168;176;184;192;200;208;216;224;232;240;248;256;264;272].
Definition YdzD p:=frame_writes(fun _=>false)YdzC p&&QbI.YqZ p&&globals_check(strlit "cur_cont")(fun _=>false)p.
Fixpoint YcDc fuel f:bool:=if bool_decide(f=strlit "stack_pop")then true else match FLOOKUP Yi f with Some(_,(p,_))=>match fuel with O=>YdzD p|S d=>Yfm YdzD(YcDc d)p end|None=>false end.
Import QJU Qfh Qmy Qbr Qc9 QZ.
Local Opaque dispatcher.
Section Sound.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Let Code:=proj1 Map.
Local Lemma YdzE(x y:state 64 F):Yx y=Yx x ->@Y5l F x ->Y5l y.
Proof. intro Eq;exact(Ydyz x y(f_equal fst Eq)(f_equal snd Eq)). Qed.
Local Lemma YdzF p:YdzD p=true ->Yez root start Y5l p.
Proof.
intros Check s r t At Rec Run Flow;unfold YdzD in Check;rewrite !andb_true_iff in Check;destruct Check as((Wr&Valid) &Cur).
pose proof(YN _ _ Code _ _ At)as C.
assert(NoG:forall key,@global_env key F(fun _=>false))by(intros key f H;discriminate H).
apply(Ydz8 s t Rec);intros ev Active Fr;split.
- exact(globals_check_sound _ _(NoG _)p(YaxW _ _ _ Wr)s t r C Run).
- split;[exact(globals_check_sound _ _(NoG _)p Cur s t r C Run)|].
intros a Out;destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi.
assert(Sep:forall i,List.In i YdzC ->a<>(ev+n2w i)%w).
{ intros i I;apply YWr;[exact Out|change(dimword 64)with 18446744073709551616;lia|].
cbv[YdzC List.In]in I;intuition lia. }
pose proof(YDT p s ev _ _ a C Active(NoG _)ltac:(intros f vs b ls rt H;discriminate H)Wr Sep)as Safe.
exact(Yh0 p s a C Safe(p,s)(reached_root _ _)Valid r t Run).
Qed.
Local Lemma YdzG site args:YcR root start Y5l site(strlit "stack_pop")args.
Proof.
intros s b ls rt r z At Rec Enter Run Flow;pose proof(path_mapped _ _ _ _ Map At)as M.
destruct Enter as(vs&_&L&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)YHu L)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(Re:Y5l en)by(exact(Ydyz s en eq_refl eq_refl Rec)).
destruct r as[[| | | |v|tag exn|evt]|];try contradiction.
- apply(Ydz8 en z Re);intros ev E Fr.
destruct(Yl en ev 16)as[sp]eqn:S.
pose proof(Ycr en ev 16 M Fr ltac:(vm_compute;reflexivity)eq_refl)as D.
destruct(YGT en z ev sp v E(Yfl en ev 16 sp E D S)Run)as(G&_&Mem).
split;[now rewrite G|split;[now rewrite G|]];intros a Out;apply Mem;apply YWr;[exact Out| |lia].
destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia.
- exact(YdzE en z(YR8 en z tag exn(proj1 M)Run)Re).
Qed.
Local Lemma record_call fuel site f args:YcDc fuel f=true ->YJ site f args ->YcR root start Y5l site f args.
Proof.
revert site f args;induction fuel as[|fuel IH];intros site f args Good Here;cbn[YcDc]in Good;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop in Good.
1,3:apply bool_decide_spec in Pop;subst f;apply YdzG.
all:destruct(FLOOKUP Yi f)as[[ps[body sh]]|]eqn:Fn in Good;[|discriminate Good];intros s b ls rt r z At Prior Enter Run Flow;pose proof(YN _ _ Code _ _ At)as C;pose proof(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)as Inside;destruct Enter as(vs&_&L&_);pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn L)as ->.
- exact(YdzF body Good _ r z Inside Prior Run ltac:(destruct r;exact Flow||contradiction)).
- exact(YAr root start Y5l YdzE _ _ YdzF IH body Good _ r z Inside Prior Run ltac:(destruct r;exact Flow||contradiction)).
Qed.
End Sound.
Import QeG FrameIterationWork.
End QEx.
Module QWp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaQ Qap Qaa QZ QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ Qag ProtectedGlobal.
Import QaV Qnw QnV QdT QZ Qaa Qhi QadS QuH Qes Qap Qa7 QaeY Qwd Qbv QaG Qcu.
Local Opaque evaluate Yi guestAst.
Theorem YdzH {F}(s t:state 64 F)ev rec r:mapped s ->YH ev ->YF s ev ->w2n rec+104<=w2n ev ->Yhs s ev ->YdHc s ev rec -> (forall top,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->w2n top<=w2n rec) -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yah r ->forall off,off<64 ->Yl t rec off=Yl s rec off.
Proof.
intros M Fr Ev Gap(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&High&Hptr&Bottom&Floor&Ordered&Top) (b&c&B' &C' &Side)Cursor Width Run Flow off Small.
rewrite B in B';injection B' as<-;rewrite Cap in C';injection C' as<-.
assert(Ceiling:=Cursor top Hptr).
set(a:=(rec+n2w off)%w).
assert(A:w2n a=w2n rec+off)by(apply Yq;pose proof(w2n_lt ev);lia).
destruct Fr as(Lo&Hi&Al);assert(Fr:YH ev)by(exact(conj Lo(conj Hi Al))).
change(w2n ev+280<=2965299200)in Hi.
assert(Free:YdBw ev a).
{ intros i I Eq;assert(Sm:i<280)by(cbn[List.In]in I;intuition lia).
apply(f_equal w2n)in Eq;rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
change(memory t a=memory s a).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+apply(Y2j s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run a).
*unfold Ymy;destruct Side;[right|left];lia.
*apply Free;cbn;auto.
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*exact(proj1(YdC1 s t ev sp cap fp top rv M Fr Ev Sp Cap Hptr Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run)a ltac:(lia)Free).
*destruct(YbVC s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(YSB s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq);now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Theorem YdzI {F}(s t:state 64 F)r:mapped s ->Y5l s -> (forall ev rec,YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yhs s ev/\YdHc s ev rec/\forall top,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->w2n top<=w2n rec) -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yah r ->Y5l t.
Proof.
intros M(ev&rec&E&R&Fr&Lo&Gap&Valid)Sites Width Run Flow.
destruct(Sites ev rec E R)as(Stack&Beside&Cursor).
pose proof(YdzH s t ev rec r M Fr E Gap Stack Beside Cursor Width Run Flow)as K.
destruct active_writer_table as(EvKeys&CurKeys).
exists ev,rec;unfold YF in*.
rewrite(Yao _ _ EvKeys(Yh guestFn_stack_push,s)(proj1 M)eq_refl _ _ Run), (Yao _ _ CurKeys(Yh guestFn_stack_push,s)(proj1 M)eq_refl _ _ Run).
split;[exact E|split;[exact R|split;[exact Fr|split;[exact Lo|split;[exact Gap|]]]]].
destruct Valid as[Tag|Safe];[left;now rewrite K by lia|right].
unfold load_table in*;change(Y2n(theWord(Yl t rec 48))(theWord(Yl t rec 56))=true).
now rewrite !K by lia.
Qed.
End QWp.
Module QWz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaQ Qap QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QnV QaV Qhi QTL Qes QuV QuH QaeY.
Lemma YdzJ {F}(s t:state 64 F)child rec r:mapped s ->YH child ->YF s child ->Yhs s child ->Yv8 s child rec -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yah r ->Yv8 t child rec.
Proof.
intros M Fc Ev(base&sp&cap&fp&top&B&S&C&Size&Limit&Low&Gap&Hi&Lo&Floor&Ordered&Top) (base' &cap' &top' &B' &C' &Hi' &Below&Apart)Width Run Flow.
rewrite B in B';injection B' as<-;rewrite C in C';injection C' as<-;rewrite Hi in Hi';injection Hi' as<-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+destruct(Ydfg s t child base sp cap fp top rv M Fc Ev B S C Room(proj2 Limit)Low Gap Hi Lo Floor Ordered Top Width Run)as(Gl&Bt&Ct).
exists base,cap,top;rewrite Gl;auto 8.
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*destruct(YdC1 s t child sp cap fp top rv M Fc Ev S C Hi Lo Floor Ordered ltac:(lia)ltac:(lia)Width Run)as(_&New).
destruct(New Top)as(ns&Bn&Height&Cn&NewLow&Span&Fpn&Topn&NewOrder).
assert(Sz:w2n(n2w(YBe cap):word 64)=YBe cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold YBe;change(dimword 64)with 18446744073709551616;lia]).
exists ns,(n2w(YBe cap)),ns;split;[exact Bn|split;[exact Cn|split;[exact Topn|rewrite Sz;split;[lia|left;lia]]]].
*destruct(YbVC s t child sp cap _ M Fc Ev S C Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(YSB s t child sp cap ex M Fc Ev S C Size(proj2 Limit)Run)as(_&_&Eq).
apply(Ydfe s t child rec Eq);exists base,cap,top;auto 8.
Qed.
Lemma YdzK {F}(s:state 64 F)ev rec:Yv8 s ev rec ->YdHc s ev rec/\forall top,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->w2n top<=w2n rec.
Proof.
intros(base&cap&top&B&C&T&Cursor&Side);split.
- exists base,cap;split;[exact B|split;[exact C|lia]].
- intros actual A;rewrite T in A;now injection A as<-.
Qed.
End QWz.
Module QZt.
Import Qa7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qcf Qa4 QbI Qbc QaQ Qap QZ QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import QnO Qby QQ ProtectedGlobal.
Import Qfh Qmy QZ QaV Qob.
Local Opaque Yi guestAst evaluate dispatcher.
Import QuV QEx.
Local Lemma YdzL {F}(s t:state 64 F)ev rec offsets: (forall i,List.In i offsets ->i<280/\i<>8/\i<>232) ->FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr") -> (forall a,(forall i,List.In i offsets ->a<>(ev+n2w i)%w) ->memory t a=memory s a) ->Yv8 s ev rec ->Yv8 t ev rec.
Proof.
intros Off Key Cells(base&cap&top&B&C&T&Rest).
assert(H:forall j,List.In j[8;232] ->Yl t ev j=Yl s ev j).
{ intros j J;unfold Yl;apply Cells;intros i I Eq;destruct(Off i I)as(L&I8&I232).
apply YdI in Eq;destruct J as[<-|[<-|[]]];change(dimword 64)with 18446744073709551616 in*;lia. }
exists base,cap,top;rewrite !H by(cbn;auto);now rewrite Key.
Qed.
Lemma YdzM {F}(s t:state 64 F)f args p ls rt ev rec r:Ydz Yd3m f=true ->mapped s ->YF s ev ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->Yv8 s ev rec ->Yv8 t ev rec.
Proof.
intros Name M Ev Enter Run;apply(YdzL s t ev rec Yd3l).
- intros i[<-|[<-|[<-|[<-|[]]]]];lia.
- destruct Enter as(vs&_&L&_);rewrite(proj1 M)in L.
pose proof((proj1(forallb_forall _ _))placed_slot_keys(strlit "scratch_ptr") (or_introl eq_refl))as K.
exact(YbM _ 5 f((proj1(forallb_forall _ _))K f(Ync _ _ Name))vs p ls rt L(set_locals ls(dec_clock s))t r(proj1 M)Run).
- destruct mark_slot_programs as(Calls&Globals);pose proof Enter as(vs&_&L&_);rewrite(proj1 M)in L.
pose proof(Yx9 _ _ Calls f vs p ls rt Name L)as Check.
intros addr Away;set(en:=set_locals ls(dec_clock s))in*.
pose proof(YDT p en ev _ _ addr(proj1 M)Ev(YA1 _ _ Globals)(Yx9 _ _ Calls)Check Away)as Foot.
exact(Yh0 p en addr(proj1 M)Foot(_,_) (reached_root _ _) (QbI.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run).
Qed.
Lemma YdzN {F}(s t:state 64 F)ev rec r:mapped s ->YF s ev ->YH ev ->evaluate(Yh guestFn_stack_pop,s)=(r,t) ->Yah r ->Yv8 s ev rec ->Yv8 t ev rec.
Proof.
intros M E Fr Run Flow B;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct(YEV s ev 16 M Fr E ltac:(lia)eq_refl)as(sp&Read).
destruct(YGT s t ev sp rv E Read Run)as(G&_&Cells).
apply(YdzL s t ev rec[16]);[intros i[<-|[]];lia|now rewrite G|intros a Away;apply Cells;apply Away;cbn;auto|exact B].
- exact(Ydfe s t ev rec(YR8 s t tag ex(proj1 M)Run)B).
Qed.
End QZt.
Module QwK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qcf Qa4 Qbc QaQ Qap QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import QnO Qby QQ ProtectedGlobal.
Import Qfx Qgu Qak QbK Qaq Qac Qfa Qbo Qaj Qm7 Qob QlK.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qct QuV QWz QZt QWp Qwd QEx.
Local Example scalar_helpers_checked:forallb(YcDc 4)Yd3m=true.
Proof. vm_compute;reflexivity. Qed.
Definition Y3b {F}(s:state 64 F)ev rec:=Ya9 s ev rec/\Yv8 s ev rec/\Y5l s.
Lemma YdzO {F} stmt(s:state 64 F)ev rec:mapped s ->YH ev ->forall site f args,YcN f=true ->YJ site f args ->YcR stmt s(fun x=>Y3b x ev rec)site f args.
Proof.
intros M Fr.
intros site f args Check Here x p ls rt o z Visit((Ex&Cur&Empty&St) &Bx&Px)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k(map strlit["ev";"cur_cont";"evm_empty"]) ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))effect_handler_keys k In)as Ks.
exact(YbM k 7 f((proj1(forallb_forall _ _))Ks f(YCc f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
split.
{ split;[unfold YF;rewrite KeysZ by(cbn;auto);exact Ex|split;[rewrite KeysZ by(cbn;auto);exact Cur|split]].
- destruct Empty as(w&W);exists w;rewrite KeysZ by(cbn;auto);exact W.
- unfold YcN in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+exact(Yd9Q x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(Yd9P(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Body Good).
+apply bool_decide_spec in Push;subst f;destruct(YFr x args p ls rt(proj1 Mx)Enter)as(-> &Width);exact(Yd9O(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Body Good). }
unfold YcN in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- split;[exact(YdzM x z f args p ls rt ev rec o Slot Mx Ex Enter Body Bx)|].
exact(QEx.record_call stmt s M 4 site f args((proj1(forallb_forall _ _))scalar_helpers_checked f(Ync _ _ Slot))Here x p ls rt o z Visit Px Enter Body Good).
- apply bool_decide_spec in Pop;subst f;split.
+assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(YdzN(set_locals ls(dec_clock x))z ev rec o Mx Ex Fr Body Good Bx).
+exact(QEx.record_call stmt s M 0 site(strlit "stack_pop")args eq_refl Here x p ls rt o z Visit Px Enter Body Good).
- apply bool_decide_spec in Push;subst f;destruct(YFr x args p ls rt(proj1 Mx)Enter)as(-> &Width).
set(en:=set_locals ls(dec_clock x))in*;split.
+exact(YdzJ en z ev rec o Mx Fr Ex St Bx Width Body Good).
+refine(YdzI en z o Mx(QEx.YdzE x en eq_refl Px)_ Width Body Good). intros child used E' R';change(YF x child)in E';unfold YF in Ex,E';rewrite Ex in E';injection E' as<-.
change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord used))in R';rewrite Cur in R';injection R' as<-.
exact(conj St(YdzK en ev rec Bx)).
Qed.
Theorem Y3a {F}stmt(s t:state 64 F)ev rec fuel r:Yeo(effect_function YcN fuel)stmt=true ->mapped s ->YH ev ->Ya9 s ev rec ->Yv8 s ev rec ->Y5l s ->evaluate(stmt,s)=(r,t) ->YaX r ->Ya9 t ev rec/\Yv8 t ev rec/\Y5l t.
Proof.
intros Static M Fr Live Bank Record Run Flow;set(P:=fun x:state 64 F=>Ya9 x ev rec/\Yv8 x ev rec/\Y5l x).
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y E D B(S&Bankx&Px);split;[exact(YiU x y ev rec E S)|split;[exact(Ydfe x y ev rec E Bankx)|exact(QEx.YdzE x y E Px)]]. }
assert(Init:P s)by(exact(conj Live(conj Bank Record))).
exact(YvW stmt s P Transport _(Yqm stmt s P Transport YcN(YdzO stmt s ev rec M Fr)M fuel)M stmt Static s r t(reached_root _ _)Init Run Flow).
Qed.
End QwK.
Module Qvj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qcf QbI Qbc QaQ Qap Qaa QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import QnO Qby QQ ProtectedGlobal.
Import Qfh Qmy Qaa Qfx Qgu Qak QbK Qaq Qac Qfa Qbo Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qct Qoa QuV QWz QWp QEx QwK Qbu Qa2 Qea.
Definition YdzP(ev rec a:word 64):=(exists off,off<64/\ a=(rec+n2w off)%w) \/w2n ev+280<=w2n a.
Lemma YdzQ ev rec a:w2n rec+104<=w2n ev ->YdzP ev rec a ->Yaxv ev a.
Proof.
intros Gap[(off&L& ->)|Hi];[left;rewrite Yq by(pose proof(w2n_lt ev);lia);lia|now right].
Qed.
Lemma YdzR {F} stmt(s:state 64 F)ev rec a value:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YdzP ev rec a ->forall site f args,YcN f=true ->YJ site f args ->YcR stmt s(fun x=>Y3b x ev rec/\memory x a=value)site f args.
Proof.
intros M Fr Gap Watch site f args Check Here x p ls rt o z At(Words&Old)Enter Body Good.
split;[exact(YdzO stmt s ev rec M Fr site f args Check Here x p ls rt o z At Words Enter Body Good)|].
rewrite<-Old;destruct Words as((Ex&Cur&Empty&St) &Bank&Rx).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
assert(Away:forall i,i<280 ->a<>(ev+n2w i)%w).
{ intros i Small;apply YWr;[exact(YdzQ ev rec a Gap Watch)|change(dimword 64)with 18446744073709551616;lia|exact Small]. }
unfold YcN in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- destruct mark_slot_programs as(Calls&Globals);pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
pose proof(Yx9 _ _ Calls f vs p ls rt Slot L)as Foot.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(YDT p en ev _ _ a(proj1 Mx)Ex(YA1 _ _ Globals) (Yx9 _ _ Calls)Foot ltac:(intros i I;apply Away;destruct I as[<-|[<-|[<-|[<-|[]]]]];lia))as Safe.
exact(Yh0 p en a(proj1 Mx)Safe(p,en)(reached_root _ _)(QbI.checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o z Body).
- apply bool_decide_spec in Pop;subst f;pose proof Enter as(vs&_&L&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)QJU.YHu L)as ->.
set(en:=set_locals ls(dec_clock x))in*;destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+destruct(YEV en ev 16 Mx Fr Ex ltac:(lia)eq_refl)as(sp&Read).
destruct(YGT en z ev sp rv Ex Read Body)as(_&_&K);exact(K a(Away 16 ltac:(lia))).
+exact(f_equal(fun d=>fst d a)(YR8 en z tag ex(proj1 Mx)Body)).
- apply bool_decide_spec in Push;subst f;destruct(YFr x args p ls rt(proj1 Mx)Enter)as(-> &Width).
set(en:=set_locals ls(dec_clock x))in*;destruct Watch as[(off&Small& ->)|High].
+destruct(YdzK en ev rec Bank)as(Beside&Cursor).
exact(YdzH en z ev rec o Mx Fr Ex Gap St Beside Cursor Width Body Good off Small).
+exact(YdE4 en z ev o Mx Fr Ex St Width Body Good a High).
Qed.
Theorem YdzS {F}stmt(s t:state 64 F)ev rec fuel r:Yeo(effect_function YcN fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Y3b s ev rec ->evaluate(stmt,s)=(r,t) ->YaX r ->forall a,YdzP ev rec a ->memory t a=memory s a.
Proof.
intros Check M Fr Gap Live Run Flow a Watch.
set(P:=fun x:state 64 F=>Y3b x ev rec/\memory x a=memory s a).
assert(Transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq D B((Stack&Bank&Record) &Old);split;[split;[exact(YiU x y ev rec Eq Stack)|split;[exact(Ydfe x y ev rec Eq Bank)|exact(QEx.YdzE x y Eq Record)]]|now rewrite(f_equal fst Eq:memory y=memory x)]. }
exact(proj2(YvW stmt s P Transfer _(Yqm stmt s P Transfer YcN(YdzR stmt s ev rec a(memory s a)M Fr Gap Watch)M fuel)M stmt Check s r t(reached_root _ _) (conj Live eq_refl)Run Flow)).
Qed.
End Qvj.
Module Qhh.
Import Qa7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap Qaa QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qaa.
Local Opaque Yi guestAst evaluate dispatcher.
Import QEx QwK Qih QjK Qbu Qo2 Qa2 Qvj QEJ Qkz Qa3.
Definition YPS ev rec a:=YdzP ev rec a/\a<>(rec+n2w 32)%w.
Lemma Y9t ev rec p off:w2n rec+104<=w2n ev ->YcNL ev rec p ->off<64 ->off<>32 ->YPS ev rec(p+n2w off)%w.
Proof.
intros Gap[->|(High&Roof)]Small Diff;split.
- left;exists off;auto.
- intros Eq;apply YdI in Eq;change(dimword 64)with 18446744073709551616 in*;lia.
- right;rewrite Yq by lia;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt ev);lia);lia.
Qed.
Lemma Yra root stack ev rec tail:nested_frames root stack((ev,rec)::tail) -> (forall f,List.In f((ev,rec)::tail) ->Yay1(snd f)Yayh(YPS ev rec)) /\ YbMi root stack(YPS ev rec).
Proof.
intro Nest;destruct(YaK _ _ _ Nest)as((Fr&Gap&Rest) &Root&Older).
split.
- intros f[<-|In]i I.
+apply Y9t;[exact Gap|left;reflexivity| |];cbv[Yayh List.In]in I;intuition lia.
+assert(H:YYy tail(fun a=>w2n ev+280<=w2n a)).
{ inversion Nest;subst;[contradiction|].
match goal with Old:nested_frames _ _((?parent,?prev)::?older) |- _=>destruct(YaK _ _ _ Old)as(G&_);exact(YbUa parent prev older(w2n ev+280)G ltac:(lia))end. }
assert(High:w2n ev+280<=w2n(snd f+n2w i)%w).
{ apply(proj2(H f In));cbv[Yaxz List.In Yayh]in*;tauto. }
split;[now right|];intro Eq;rewrite Eq in High;rewrite Yq in High by(pose proof(w2n_lt ev);lia);lia.
- split;[apply Y9t;try assumption;lia|].
intros p In off I;apply Y9t;[exact Gap|exact(Older p In)| |];cbn[List.In]in I;intuition lia.
Qed.
Theorem YZa {F}(start s t:state 64 F)root stack ev rec tail:nested_frames root stack((ev,rec)::tail) ->spill_chain s ev rec((ev,rec)::tail) ->launch_chain start s root rec stack ->clock t<=clock s ->(forall a,YPS ev rec a ->memory t a=memory s a) ->spill_chain t ev rec((ev,rec)::tail) /\launch_chain start t root rec stack.
Proof.
intros Nest Spill Launch Time Mem;destruct(Yra _ _ _ _ _ Nest)as(Links&Root&Others);split.
- exact(YqU s t ev rec _ _ Spill Links Mem).
- apply(YbMj start s t root rec stack Launch Time);split;[exact(Mem _ Root)|].
intros p In i I;exact(Mem _(Others p In i I)).
Qed.
End Qhh.
Module Qb1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap Qaa QZ QeG QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ Qag ProtectedGlobal.
Import Qh6 QZ Qaa Qfx QaV Qfa QgH QaF Qay Qao Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QFX QdX Qsh Qct Qch Qbr QuV Qa7 QRt QEx QwK Qwd.
Definition YaE {F}(s:state 64 F)child rec:=Ya9 s child rec/\Yv8 s child rec/\Y5l s.
Lemma YeG {F}(s t:state 64 F)child rec:Yx t=Yx s ->YaE s child rec ->YaE t child rec.
Proof.
intros Eq(Stack&Bank&P);split;[exact(YiU s t child rec Eq Stack)|split;[exact(Ydfe s t child rec Eq Bank)|exact(QEx.YdzE s t Eq P)]].
Qed.
Lemma YdzT {F}(s t:state 64 F)child rec err rv:mapped s ->YH child ->w2n rec+104<=w2n child ->YaE s child rec ->Ya s(strlit "err")err ->evaluate(YnY,s)=(Some(panSem.Return rv),t) ->YaE t child rec.
Proof.
intros M Fc Gap((Ev&Cur&Empty&Pl) & (base&cap&top&B&C&T&Geo) &P)Err Run.
assert(Cells:Yer child)by(apply YlU;rewrite<-(proj2 M);apply(Ycr s child _ M Fc);[lia|reflexivity|lia|reflexivity]).
assert(Keep:forall addr,Yfq child rec addr ->memory t addr=memory s addr)by(intros addr Away;exact(proj2(proj2(YczP s t child rec err rv addr(memory s addr)M Empty(conj Ev(conj Cur eq_refl))Gap Cells Away Err Run)))).
split;[exact(YYP s t child rec err rv M Empty Ev Fc Cur Gap Pl Err Run)|split;[|exact(Ydz9 s t err rv M Empty P Err Run)]].
assert(H:forall i,List.In i[8;232] ->Yl t child i=Yl s child i).
{ intros i I;apply Keep;split.
- intros j J Eq;apply YdI in Eq;destruct I as[<-|[<-|[]]],J as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];try discriminate Eq;reflexivity.
- pose proof(proj1 Cells)as Roof;intro Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[]]];rewrite !Yq in Eq by lia;lia. }
assert(Key:FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr")).
{ refine(Yao _(fun f=>bool_decide(f=strlit "refill_frame_state_gas")||bool_decide(f=strlit "frame_halt"))_(YnY,s)(proj1 M)_ _ _ Run);vm_compute;reflexivity. }
exists base,cap,top;rewrite !H by(cbn;auto);now rewrite Key.
Qed.
Theorem YdzU {F}(s t:state 64 F)child rec op fuel:Yyl YcN fuel op=true ->eval s Yar=Some(ValWord op) ->mapped s ->YH child ->w2n rec+104<=w2n child ->YaE s child rec ->evaluate(Yz,s)=(None,t) ->YaE t child rec.
Proof.
intros Check Fetch M Fc Gap(Stack&Bank&P)Call;set(en:=Ya2 s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->YaE z child rec).
{ intros z r Run Flow;unfold Yyl in Check;destruct(Ygr op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(Yl2 _ _ _ R en eq_refl)as(_&Same&_);rewrite Same in Run.
apply(Y3a leaf en z child rec fuel r Check M Fc Stack Bank P Run);destruct r as[[| | | |rv|tag ex|evt]|];exact Flow||contradiction. }
destruct(Yaz YA Yz s)as(k&W).
destruct(YhL s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Live;pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*;apply(YeG u t child rec(f_equal(@Yx _)End)).
exact(YdzT entry u child rec err v Mz Fc Gap Live Arg Body).
Qed.
End Qb1.
Module QOe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbu QaAQ Qbr QjK Qo2 Qap Qbv QaK5 QCG QuB QZ Qa2 QT.
Open Scope N_scope.
Lemma YdzV root stack ev rec tail:nested_frames root stack((ev,rec)::tail) ->YYy tail(fun a=>w2n ev<=w2n a).
Proof.
intros Fm;inversion Fm;subst.
- intros f I;contradiction.
- match goal with H:nested_frames _ _((?parent,?prev)::?older) |- _=>destruct(YaK _ _ _ H)as(Geo&_);refine(Yaz5 _ _ _ _(YbUa parent prev older(w2n prev)Geo(N.le_refl _)))end;intros a High;lia.
Qed.
Theorem YdzW {F}(s:state 64 F)root stack ev rec tail base height cap scratch:nested_frames root stack((ev,rec)::tail) ->Yl s ev 8=panSem.Word base ->Yl s ev 16=panSem.Word height ->Yl s ev 232=panSem.Word cap ->w2n base+32*w2n cap<=w2n ev -> (w2n base+32*w2n cap<=w2n rec \/w2n rec+104<=w2n base) ->w2n height<=w2n cap ->0<w2n cap<=1024 ->w2n scratch<=w2n rec ->YcOF s ev rec tail/\YcCd(memory s)scratch ev rec tail=true/\ (w2n height<w2n cap ->YcOG(memory s)ev rec tail=true).
Proof.
intros Frames B H C High Side Sp Limit Order.
destruct(YaK _ _ _ Frames)as(Geo&_).
pose proof(YbVg ev rec tail base(w2n cap)Geo(YdzV _ _ _ _ _ Frames)High Side)as Region.
assert(Bank:YcOF s ev rec tail)by(exists base,height,cap;auto 8).
split;[exact Bank|split].
- assert(Read:forall i,Yl s ev i=panSem.Word(load_table(memory s)ev i))by(intros;apply loaded_word).
rewrite Read in B,H,C;injection B as B;injection H as H;injection C as C.
unfold YcCd;rewrite B,H,C,!Bool.andb_true_iff,YcCc,!N.leb_le,N.ltb_lt;intuition.
- intro Room;apply YcOH;split;[exact Bank|unfold Yjb,Ybw;rewrite H,C;cbn;lia].
Qed.
End QOe.
Module QarF.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QkO QbX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import QQ QbQ Qab Qym QbJ Qa2 Qa2i QaA8 QaA7 QxR.
Import QRX QeG FrameIterationWork Qa3 QJ.
Import QaFP Qa60 Qao Qcm QMW QWw QKq Qbr QE2.
Import SourceSemantics.
Import QxL Q87 QxN QaFc QaFb QaFa QaFg Qxo QbJ.
Lemma YdzX {F}(s t:state 64 F)n:mapped s ->empty_word s ->Yaz4 s -> (forall e,Ytx(dec_clock s)t e ->YSa e=true ->Ybu2 s) -> (forall e,Ytx(dec_clock s)t e ->YRJ e=true ->Ybu2 s/\Qar.YZ s) -> (forall e,Ytx(dec_clock s)t e ->YRX e ->YSa e=false ->YRJ e=false ->Yfx s n ->exists m,Yfx t m/\m<n) ->evaluate(YR,dec_clock s)=(None,t) ->Yfx s n ->exists m,Yfx t m/\m<n.
Proof.
intros M Em Geo Operands Immediate Other Run Pot.
destruct(Qay.Yaz YA YR(dec_clock s))as(j&W).
assert(Cleanup:YbS(dec_clock s)t j ->exists m,Yfx t m/\m<n).
{ intro Step;apply(Other(frame_cleanup j)Step);[split;exact Logic.I|reflexivity|reflexivity|exact Pot]. }
destruct(YEO(dec_clock s)t j Run W)as[Clean|Live];[exact(Cleanup Clean)|].
destruct(Yayo(dec_clock s)t j(proj1 M)Run W)as[Clean|[(b&z&Ret)|(b&z&h&Failed&Path)]];[exact(Cleanup Clean)| |].
- destruct(Ybth b)eqn:Quoted.
+unfold Ybth in Quoted;destruct(Ybtb b)as[w|]eqn:Q;[apply N.ltb_lt in Quoted|discriminate].
destruct(Ybtd s t b w z n M Geo Q Pot Ret)as(m&P&B);exists m;split;[exact P|lia].
+destruct(Ybu8 b)eqn:Push.
{ pose proof(Operands _ Ret Push)as Layout;unfold Ybu8 in Push;destruct(Ybu3 b)as[w|]eqn:Q;[apply N.ltb_lt in Push|discriminate].
destruct(Ybu5 s t b w z n M Geo Layout Q Pot Ret)as(m&P&B);exists m;split;[exact P|lia]. }
destruct(YbuQ b)eqn:Imm.
{ destruct(Immediate _ Ret Imm)as(Lay&Ar).
destruct(YbuP s t b z n M Geo Lay Ar(YbuR b Imm)Pot Ret)as(m&P&B);exists m;split;[exact P|unfold YbuM in B;destruct(_=?_)in B;lia]. }
destruct(classical_dec(b=n2w 0 \/b=n2w 91))as[Known|No].
*apply(Yayl s t b z n(proj1 M)Known(Yaz2 s Live(fun ev rec tail Ch=>Yaz6 _ _ _(Geo ev rec tail Ch)))Pot Ret).
*apply(Other(opcode_returned b z)Ret);[split;[exact Quoted|split;[exact(YayE(dec_clock s)t b z Ret)|tauto]]|exact Push|exact Imm|exact Pot].
- destruct(Ybth b)eqn:Quoted.
+unfold Ybth in Quoted;destruct(Ybtb b)as[w|]eqn:Q;[apply N.ltb_lt in Quoted|discriminate].
exact(Ybtg s t b w n M Em Geo Live Q Quoted Pot Path).
+destruct(Ybu8 b)eqn:Push.
{ pose proof(Operands _ Failed Push)as Layout;unfold Ybu8 in Push;destruct(Ybu3 b)as[w|]eqn:Q;[apply N.ltb_lt in Push|discriminate].
exact(Ybu7 s t b w n M Em Geo Layout Live Q Push Pot Path). }
destruct(YbuQ b)eqn:Imm.
{ destruct(Immediate _ Failed Imm)as(Lay&Ar).
exact(Ybud s t b n M Em Geo Lay Live Ar(YbuR b Imm)Pot Path). }
destruct(YayC b)eqn:B.
*assert(G:Yaz4(Yj s)).
{ intros ev rec tail Ch;apply(Geo ev rec tail);exact(proj1(YtL(Yj s)s _ _ _ eq_refl Ch)). }
exact(Yayu(dec_clock s)t b n(proj1 M) (Yaz3(Yj s)Live(Yaz7(Yj s)M Em G)) (YMr s(dec_clock s)n eq_refl eq_refl Pot)B Path).
*exact(Other(opcode_failed b z h)Failed(conj Quoted B)Push Imm Pot).
Qed.
End QarF.
Module QPT.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QBl QeG Qgm Qa2 Qa3 FrameIterationWork Qar QJ QN QT Qab Qbp QaP QaH QaK5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb1 QOe Qbu QaG QCG.
Definition YdzY {F}(s:state 64 F):=exists ev rec tail root stack,YaE s ev rec/\spill_chain s ev rec((ev,rec)::tail) /\nested_frames root stack((ev,rec)::tail).
Theorem YdzZ {F}(s:state 64 F)d ev rec tail:YdzY s ->YcCi s d ev rec tail ->YcCZ ev rec tail=true/\forall hp fp scratch,YaH s hp fp scratch ->YcOF s ev rec tail/\YcCd(memory s)scratch ev rec tail=true.
Proof.
intros(child&cur&rest&root&stack& ((E&R&Empty&Placed) &Bank&Record) &Chain&Nest) (Active&Cur&Read).
unfold YF in E;unfold YcCQ in Active,Cur;rewrite E in Active;injection Active as<-;rewrite R in Cur;injection Cur as<-.
pose proof(YmQ s _ _ _ Chain _(YcCR d s _ _ _ Read))as Eq;injection Eq as<-.
split;[apply YcCa;exact(proj1(YaK _ _ _ Nest))|].
intros hp fp scratch(_&_&S).
destruct Bank as(base&cap&top&B&C&T&Order&Side).
destruct Placed as(b&h&c&f&sp&B' &H&C' &Size&Limit&Low&Gap&Rest).
rewrite B in B';injection B' as<-;rewrite C in C';injection C' as<-;rewrite S in T;injection T as<-.
destruct(YdzW s root stack child cur rest base h cap scratch Nest B H C Gap Side Size Limit Order)as(P&Check&_);exact(conj P Check).
Qed.
End QPT.
Module Qgp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap QeG QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qh6 Qfx QaV Qfa QgH QaF Qay Qao Qbo.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qct Qa7 QEx Qhh Qvj Qb1 QwK Qkz Qa2 Qbu QfP Qea QPT.
Definition Yeu {F}(s t:state 64 F)ev rec:=forall a,YPS ev rec a ->memory t a=memory s a.
Lemma Ydza {F}(s t:state 64 F)ev rec err rv:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ya9 s ev rec ->Ya s(strlit "err")err ->evaluate(YnY,s)=(Some(panSem.Return rv),t) ->Yeu s t ev rec.
Proof.
intros M Fr Gap(Ev&R&Empty&_)Err Run a(Watch&Done).
destruct(Ypr s t ev rec err rv[]eq_refl M Empty Ev R Fr Gap Err Run)as(_&Keep).
apply Keep;split;[|exact Done]. intros i I;apply YWr;[exact(YdzQ ev rec a Gap Watch)| |].
- destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia.
- cbn[List.In]in I;intuition lia.
Qed.
Lemma Ydzb {F}(s t:state 64 F)ev rec op fuel:Yyl YcN fuel op=true ->eval s Yar=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->evaluate(Yz,s)=(None,t) ->Yeu s t ev rec.
Proof.
intros Check Fetch M Fr Gap Live Call;set(en:=Ya2 s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->YaE z ev rec/\Yeu s z ev rec).
{ intros z r Run Good;unfold Yyl in Check;destruct(Ygr op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(Yl2 _ _ _ R en eq_refl)as(_&Same&_);rewrite Same in Run.
assert(Flow:YaX r)by(destruct r;exact Good||contradiction).
destruct Live as(Stack&Bank&Record);split.
- exact(Y3a leaf en z ev rec fuel r Check M Fr Stack Bank Record Run Flow).
- intros a(Observe&_);exact(YdzS leaf en z ev rec fuel r Check M Fr Gap(conj Stack(conj Bank Record))Run Flow a Observe). }
destruct(Yaz YA Yz s)as(k&W).
destruct(YhL s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(Action z _ Run Logic.I)).
- destruct(Action z _ Run eq_refl)as(Lz&Before);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*;intros a Watch;rewrite(f_equal(@memory 64 F)End:memory t=memory u).
exact(eq_trans(Ydza entry u ev rec err v Mz Fr Gap(proj1 Lz)Arg Body a Watch)(Before a Watch)).
Qed.
Definition Ydzc {F}(start s:state 64 F):=exists ev rec tail root stack,YaE s ev rec/\nested_frames root stack((ev,rec)::tail) /\ spill_chain s ev rec((ev,rec)::tail) /\launch_chain start s root rec stack.
End Qgp.
Module Qj5.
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
Import QG Qai Qb7 QJ QT QN QbP Qap QaH QaG Qab Qa3 FrameIterationWork.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb0 QaP Qbp QDK Qgp Qes QuV Qbu Qkz Qa2.
Definition Y4h {F}(s:state 64 F):=forall ev rec,YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yhs s ev/\Yv8 s ev rec.
Lemma Ydzd input ctxt s0 k lower head:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start driver head ->lower<=clock head+1 ->Yoy head ->Y4h head ->Ydzc start(Ydf head).
Proof.
intros D start U P At Time Root Place;pose proof(Ydz0 input ctxt s0 k lower head D U P At Time Root)as Record.
destruct Root as(ev&rec&E&C&Tag).
destruct(Ydyy input ctxt s0 k lower head ev rec D U P At Time E C)as(Fr&Floor&Gap).
destruct(Place ev rec E C)as(Stack&Bank).
pose proof(Ye8 input ctxt s0 k QG.entry_call driver head(strlit "evm_empty")D At(or_introl eq_refl))as Empty.
exists ev,rec,[],rec,[];split.
- split;[exact(conj E(conj C(conj Empty Stack)))|exact(conj Bank Record)].
- split;[now constructor|split;constructor;exact Tag].
Qed.
Definition Ydze {F}(start:state 64 F):=forall lower,YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->forall head x,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->lower+1<=clock x ->Ydzc start x.
Lemma Ydzf {F}(start:state 64 F):Ydze start ->forall lower,YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Ydz1 start(lower+1).
Proof.
intros All lower U P head x y At Past On Step Active Time _.
destruct(All lower U P head y At(prefix_next head x y Past On Step)Active Time)as(ev&rec&tail&root&stack& (_&_&Record) &_);exact Record.
Qed.
End Qj5.
Module QarG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap Qaa QZ QeG QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ Qag ProtectedGlobal.
Import Qh6 QZ Qaa Qfx QaV Qfa QgH QaF Qay Qao Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QFX QBa QdX Qsh Qct Qch Qbr QuV QMM Qa7.
Definition YNx {F}(s:state 64 F)child rec parent:=Ya9 s child rec/\Yv8 s child rec/\holds(suspended_output parent rec)(memory s).
Lemma Ydzg {F}(s t:state 64 F)child rec parent:Yx t=Yx s ->YNx s child rec parent ->YNx t child rec parent.
Proof.
intros Eq(Stack&Bank&P);split;[exact(YiU s t child rec Eq Stack)|split;[exact(Ydfe s t child rec Eq Bank)|now rewrite(f_equal fst Eq:memory t=memory s)]].
Qed.
Lemma Ydzh {F}(s t:state 64 F)child rec parent err rv:mapped s ->YH child ->YH parent ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->YNx s child rec parent ->Ya s(strlit "err")err ->evaluate(YnY,s)=(Some(panSem.Return rv),t) ->YNx t child rec parent.
Proof.
intros M Fc Fp Gap Above((Ev&Cur&Empty&Pl) & (base&cap&top&B&C&T&Geo) &P)Err Run.
assert(Cells:Yer child)by(apply YlU;rewrite<-(proj2 M);apply(Ycr s child _ M Fc);[lia|reflexivity|lia|reflexivity]).
assert(Keep:forall addr,Yfq child rec addr ->memory t addr=memory s addr)by(intros addr Away;exact(proj2(proj2(YczP s t child rec err rv addr(memory s addr)M Empty(conj Ev(conj Cur eq_refl))Gap Cells Away Err Run)))).
split;[exact(YYP s t child rec err rv M Empty Ev Fc Cur Gap Pl Err Run)|split;[|exact(Ydfd s t child parent rec Fp Fc Gap Above Keep P)]].
assert(H:forall i,List.In i[8;232] ->Yl t child i=Yl s child i).
{ intros i I;apply Keep;split.
- intros j J Eq;apply YdI in Eq;destruct I as[<-|[<-|[]]],J as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];try discriminate Eq;reflexivity.
- pose proof(proj1 Cells)as Roof;intro Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[]]];rewrite !Yq in Eq by lia;lia. }
assert(Key:FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr")).
{ refine(Yao _(fun f=>bool_decide(f=strlit "refill_frame_state_gas")||bool_decide(f=strlit "frame_halt"))_(YnY,s)(proj1 M)_ _ _ Run);vm_compute;reflexivity. }
exists base,cap,top;rewrite !H by(cbn;auto);now rewrite Key.
Qed.
Theorem Ydzi {F}(s t:state 64 F)child rec parent op fuel:Yyl YcN fuel op=true ->eval s Yar=Some(ValWord op) ->mapped s ->YH child ->YH parent ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->YNx s child rec parent ->evaluate(Yz,s)=(None,t) ->YNx t child rec parent.
Proof.
intros Check Fetch M Fc Fp Gap Above(Stack&Bank&P)Call;set(en:=Ya2 s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->YNx z child rec parent).
{ intros z r Run Flow;unfold Yyl in Check;destruct(Ygr op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(Yl2 _ _ _ R en eq_refl)as(_&Same&_);rewrite Same in Run.
apply(Ydz7 leaf en z child rec parent fuel r Check M Fc Fp Gap Above Stack Bank P Run);destruct r as[[| | | |rv|tag ex|evt]|];exact Flow||contradiction. }
destruct(Yaz YA Yz s)as(k&W).
destruct(YhL s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Live;pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*;apply(Ydzg u t child rec parent(f_equal(@Yx _)End)).
exact(Ydzh entry u child rec parent err v Mz Fc Fp Gap Above Live Arg Body).
Qed.
End QarG.
Module QarH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap Qaa QZ QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal Qad.
Import QZ Qaa QaV QbQ Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QNU QNX QNm Qbe QPk Qa7 QpL QarG QMM.
Lemma Ydzj {F}(s t:state 64 F)ev rec parent:YH ev ->YH parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->globals t=globals s ->(forall addr,w2n rec<=w2n addr ->memory t addr=memory s addr) ->YNx s ev rec parent ->YNx t ev rec parent.
Proof.
intros(Lo&Roof&_) (_&RoofP&_)Gap Above Gl Mem((V&C&B&Stack) &Bank&Packet).
change(w2n ev+280<=2965299200)in Roof;change(w2n parent+280<=2965299200)in RoofP.
assert(Upper:forall i,i<=232 ->Yl t ev i=Yl s ev i).
{ intros i Small;unfold Yl;apply Mem;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|split].
- split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;now rewrite Gl.
- destruct Bank as(base&cap&top&Facts);exists base,cap,top;rewrite(Upper 8 ltac:(lia)),(Upper 232 ltac:(lia)),Gl;exact Facts.
- eapply holds_local;[|exact Packet].
intros addr[(i&I& ->)|(i&I& ->)];apply Mem;destruct I as[<-|[<-|I]];try destruct I as[<-|[]];try contradiction;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem Ydzk {F}(s t:state 64 F)ev rec parent hp nbytes r:mapped s ->YH ev ->YH parent ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->YNx s ev rec parent ->evaluate(YSY,s)=(r,t) ->Yah r ->YNx t ev rec parent.
Proof.
intros M Fr Fp Low Gap Above Hp Hi Arg Size Live Run Good.
assert(Buf:exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w 32))) /\ Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\Ya x(strlit "nbytes")nbytes/\ w2n hp+32<=w2n Yy/\evaluate(Y7O,x)=(r,last) /\Yx t=Yx last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdBD s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdBF s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Nbytes&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\Yeh x u(w2n hp)(w2n nbytes) /\evaluate(YUk,u)=(r,z) /\Yx last=Yx z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdBE x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdBG x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Lu:YNx u ev rec parent).
{ apply(Ydzj s u ev rec parent Fr Fp Gap Above Gl);[|exact Live].
intros addr High;rewrite Outside;[now rewrite Mem|right;change(w2n Yy)with scratchStart in Fit;lia]. }
destruct Lu as(Stack&Bank&Packet);apply(Ydzg z t ev rec parent(eq_trans End Last)).
apply(Ydz7 YUk u z ev rec parent 2 r immediate_tail_checked Mu Fr Fp Gap Above Stack Bank Packet Tail).
destruct r;exact Good||exact Logic.I.
Qed.
End QarH.
Module QeY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap Qaa QZ QaG QeG QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ Qag ProtectedGlobal Qad.
Import QZ Qaa QaV QgH QbQ QaF Qay Qao Qbo Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QNU QNX QNm Qbe QPk Qa7 QpL Qb1 QwK Qwd Qbv.
Lemma Ydzl {F}(s t:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->globals t=globals s ->(forall addr,w2n rec<=w2n addr ->memory t addr=memory s addr) ->YaE s ev rec ->YaE t ev rec.
Proof.
intros(Lo&Roof&_)Gap Gl Mem((V&C&B&Stack) &Bank&Packet).
change(w2n ev+280<=2965299200)in Roof.
assert(Upper:forall i,i<=232 ->Yl t ev i=Yl s ev i).
{ intros i Small;unfold Yl;apply Mem;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|split].
- split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;now rewrite Gl.
- destruct Bank as(base&cap&top&Facts);exists base,cap,top;rewrite(Upper 8 ltac:(lia)),(Upper 232 ltac:(lia)),Gl;exact Facts.
- destruct Packet as(ev' &rec' &E&R&Fr&Bound&G&Valid).
unfold YF in V,E;rewrite V in E;injection E as<-;rewrite C in R;injection R as<-.
exists ev,rec;unfold YF;rewrite Gl;split;[exact V|split;[exact C|split;[exact Fr|split;[exact Bound|split;[exact G|]]]]].
assert(K:forall off,off<64 ->Yl t rec off=Yl s rec off).
{ intros off Small;apply Mem;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
destruct Valid as[Tag|Safe];[left;now rewrite K by lia|right];unfold load_table in*.
change(Y2n(theWord(Yl t rec 48))(theWord(Yl t rec 56))=true);now rewrite !K by lia.
Qed.
Import Qgp Qvj.
Theorem Ydzm {F}(s t:state 64 F)ev rec hp nbytes r:mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->YaE s ev rec ->evaluate(YSY,s)=(r,t) ->Yah r ->YaE t ev rec/\Yeu s t ev rec.
Proof.
intros M Fr Low Gap Hp Hi Arg Size Live Run Good.
assert(Buf:exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w 32))) /\ Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\Ya x(strlit "nbytes")nbytes/\ w2n hp+32<=w2n Yy/\evaluate(Y7O,x)=(r,last) /\Yx t=Yx last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdBD s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdBF s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Nbytes&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\Yeh x u(w2n hp)(w2n nbytes) /\evaluate(YUk,u)=(r,z) /\Yx last=Yx z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdBE x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdBG x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Lu:YaE u ev rec).
{ apply(Ydzl s u ev rec Fr Gap Gl);[|exact Live].
intros addr High;rewrite Outside;[now rewrite Mem|right;change(w2n Yy)with scratchStart in Fit;lia]. }
assert(Flow:YaX r)by(destruct r;exact Good||exact Logic.I).
pose proof(YdzS YUk u z ev rec 2 r immediate_tail_checked Mu Fr Gap Lu Tail Flow)as Cells.
destruct Lu as(Stack&Bank&Packet);split.
- apply(YeG z t ev rec(eq_trans End Last)).
exact(Y3a YUk u z ev rec 2 r immediate_tail_checked Mu Fr Stack Bank Packet Tail Flow).
- intros addr(Watch&_);rewrite(f_equal fst(eq_trans End Last):memory t=memory z), (Cells addr Watch).
rewrite Outside;[now rewrite Mem|right];change(w2n Yy)with scratchStart in Fit.
destruct Watch as[(off&Small& ->)|HiAddr];[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia.
Qed.
Import QaY Q1t Q20 Q28 Qag QL0 QDb.
Lemma Ydzn {F}(s t:state 64 F)ev rec hp nbytes r:mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->YaE s ev rec ->evaluate(Yh guestFn_op_push,s)=(r,t) ->Yah r ->YaE t ev rec/\Yeu s t ev rec.
Proof.
intros M Fr Low Gap Hp Hi Arg Size(Stack&Bank&Packet)Run Good;rewrite(YbVo s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)YSY,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as<- <-;split.
+exact(Y3a(push_charge nbytes)s u ev rec 1 _(push_charge_checked nbytes)M Fr Stack Bank Packet E Good).
+intros addr(W&_);exact(YdzS _ s u ev rec 1 _(push_charge_checked nbytes)M Fr Gap(conj Stack(conj Bank Packet))E Good addr W).
- pose proof(Y3a(push_charge nbytes)s u ev rec 1 _(push_charge_checked nbytes)M Fr Stack Bank Packet E Logic.I)as Lu.
pose proof(YdzS _ s u ev rec 1 _(push_charge_checked nbytes)M Fr Gap(conj Stack(conj Bank Packet))E Logic.I)as Before.
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(Yil s u _ _ E);exact Arg).
assert(Ptr:FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ refine(Yao _(fun f=>bool_decide(f=strlit "charge_gas"))_(push_charge nbytes,s)(proj1 M)_ _ _ E);vm_compute;reflexivity. }
destruct(Ydzm u t ev rec hp nbytes r(YI _ _ _ _ E M)Fr Low Gap(eq_trans Ptr Hp)Hi A Size Lu Run Good)as(Next&After);split;[exact Next|].
intros addr W;exact(eq_trans(After addr W)(Before addr(proj1 W))).
Qed.
Theorem Ydzo {F} b(s t:state 64 F)ev rec hp r:95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->YaE s ev rec ->evaluate(dispatcher,s)=(r,t) ->Yah r ->YaE t ev rec/\Yeu s t ev rec.
Proof.
intros Range O M Fr Low Gap Hp Hi Live Run Good;pose proof(YbuF b Range)as L.
unfold routed_leaf in L;destruct(Ygr _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(Yl2 _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:Ya en(strlit "nbytes")(n2w(b-95)))by(unfold Ya,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(Yh guestFn_op_push,en)=(result,u) /\Yah result/\Yx t=Yx u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YbuI b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(Ybub b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
destruct(Ydzn en u ev rec hp _ result M Fr Low Gap Hp Hi A Size Live Body G)as(Next&Keep).
split;[exact(YeG u t ev rec End Next)|intros addr W;rewrite(f_equal fst End:memory t=memory u);exact(Keep addr W)].
Qed.
Theorem Ydzp {F}(s t:state 64 F)ev rec hp b:YdBU b=true ->eval s Yar=Some(ValWord(n2w b)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->YaE s ev rec ->evaluate(Yz,s)=(None,t) ->YaE t ev rec/\Yeu s t ev rec.
Proof.
intros Test Fetch M Fr Low Gap Hp Hi Live Call;apply Bool.orb_true_iff in Test as[Imm|Static].
2:{ exact(conj(YdzU s t ev rec _ 3 Static Fetch M Fr Gap Live Call)(Ydzb s t ev rec _ 3 Static Fetch M Fr Gap Live Call)). }
apply Bool.andb_true_iff in Imm as(A&B);apply N.leb_le in A,B.
set(en:=Ya2 s(n2w b)).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->YaE z ev rec/\Yeu s z ev rec).
{ intros z r Run Good;exact(Ydzo b en z ev rec hp r(conj A B)eq_refl M Fr Low Gap Hp Hi Live Run Good). }
destruct(Yaz YA Yz s)as(k&W).
destruct(YhL s t(n2w b)k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Transfer z _ Run Logic.I).
- destruct(Transfer z _ Run eq_refl)as(Lz&Before);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*;split.
+apply(YeG u t ev rec(f_equal(@Yx _)End));exact(YdzT entry u ev rec err v Mz Fr Gap Lz Arg Body).
+intros addr Watch;rewrite(f_equal(@memory 64 F)End:memory t=memory u);exact(eq_trans(Ydza entry u ev rec err v Mz Fr Gap(proj1 Lz)Arg Body addr Watch)(Before addr Watch)).
Qed.
Lemma YcS {F}(s:state 64 F)ev rec:YaE s ev rec ->scratchStart<=w2n rec.
Proof.
intros((_&_&_&base&height&cap&fp&top&_&_&_&_&_&_&_&T&_&Low&Gap&_) & (b&c&top' &_&_&T' &Below&_) &_).
rewrite T in T';injection T' as<-;lia.
Qed.
End QeY.
Module Q6S.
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
Import QN QT QU Qax QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qaf Qnj QG.
Import Qha QgV Qkl Qkb Qab.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC Qek Qp4 Qkk QZ4 QZI Q43.
Import Qnl Qde.
Import QpZ Qbj QeO QaB Qq9 Qvg.
Local Abbreviation optional_tail:=(Yoe(Yh guestFn_get_account_optional)).
Local Abbreviation pre:=(Yh guestFn_get_pre_state_account_optional).
Import Qak Qc7 QaM.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Import Qfc Qef.
Local Abbreviation Ydzq:= (Yh guestFn_get_pre_tx_storage).
Definition Ycy:=match Ydzq with DecCall _ _ _ _(Seq _(Seq _ q)) =>q|_=>Skip end.
Lemma Ydzr {F}(s t:state 64 F)v:code s=Yi ->evaluate(Yh guestFn_stor_lookup,s)=(Some(panSem.Return v),t) ->Yj t=Yj s.
Proof.
intros C Run;set(p:=Yh guestFn_stor_lookup)in*.
refine(YNH p s(fun st=>st=Yj s)C(fun _=>false) (fun f=>bool_decide(f=strlit "htab_get"))_ ltac:(intros q H;discriminate H)p eq_refl s t _(reached_root _ _)Run I eq_refl).
intros f vs q ls rt H L entry finish r At E Initial;apply bool_decide_spec in H;subst f.
lookup_merge_table_body L(Yh guestFn_htab_get).
rewrite(Ysl entry finish r(YN _ _ C _ _ At)E);exact Initial.
Qed.
Theorem Ydzs {F} root(start s t:state 64 F)addr val:reached root start Ydzq s ->code s=Yi ->Ya s(strlit "addr")addr ->evaluate(Ydzq,s)=(Some(panSem.Return val),t) ->Yj t=Yj s \/exists en fin before last rv,reached root start(Yh guestFn_record_pre_state_read)en/\Yj en=Yj s/\Ya en(strlit "addr")addr/\ evaluate(Yh guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\ Yj before=Yj fin/\Ya before(strlit "addr")addr/\ reached root start Ycy before/\evaluate(Ycy,before)=(Some(panSem.Return val),last) /\Yj t=Yj last.
Proof.
intros At C Key Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&p&ls&rt&v&mid&last&A&L&Get&Tail& ->).
destruct(Yz3 _ _ _ _ _ _ _ _ _ _ At Run)as(vs1&b1&ls1&rt1&v1&mid1&last1&A1&L1&ReachEntry&Get1&Post&Tail1).
rewrite A in A1;injection A1 as<-;rewrite L in L1;injection L1 as<- <- <-;rewrite Get in Get1;injection Get1 as<- <-.
assert(D:FLOOKUP Yi(strlit "stor_lookup")=Some([(strlit "outer",One);(strlit "addr",One);(strlit "key",One)],(Yh guestFn_stor_lookup,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C D L)as ->.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(Ydzr st mid v C Get)as Frame end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(K:Ya after(strlit "addr")addr)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
change(evaluate(Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "v")))(Const(n2w 0)))(panLang.Return(panLang.Load(Comb[One;One;One;One])(RField 1(Var Local(strlit "v")))))Skip)(Seq record_call Ycy),after)=(Some(panSem.Return val),last))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval after(Cmp NotEqual(RField 0(Var Local(strlit "v")))(Const(n2w 0))))as[[[w]| |]|]eqn:W;try discriminate Tail.
destruct(negb _)eqn:Zero in Tail.
- rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body]in Tail;destruct(eval after _)as[x|]in Tail;try discriminate Tail;destruct(_<=? 32)in Tail;try discriminate Tail;injection Tail as _<-;left;exact Frame.
- change(evaluate(Seq record_call Ycy,after)=(Some(panSem.Return val),last))in Tail.
destruct(YaG record_call _ _ _ _ eq_refl Tail)as(before&Mark&End).
assert(SeqVisit:reached root start(Seq record_call Ycy)after).
{ eapply reached_child;[exact Post|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite W,Zero;reflexivity]. }
assert(Visit:reached root start Ycy before)by(eapply reached_child;[exact SeqVisit|apply seq_right_run;exact Mark]).
destruct(Ydh after before None _ _ Mark)as(pc&l&sh&rv&fin& (vs' &Args&Lookup&Tick) &Body&Exit&Loc).
assert(Enter:QJ.entry_call after(strlit "record_pre_state_read") [Var Local(strlit "addr")]pc l sh)by(exists vs';auto).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(Yh guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
assert(Ca:code after=Yi)by(change(code mid=Yi);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
unfold lookup_code in Lookup;rewrite Ca,Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?en)=_=>right;exists en,fin,before,last,rv end.
split;[eapply reached_child;[eapply reached_child;[exact SeqVisit|apply seq_left_run]|eapply called_run;exact Enter]|].
split;[exact Frame|split;[reflexivity|split;[exact Body|split;[exact Exit|split;[unfold Ya;rewrite Loc;exact K|auto]]]]].
Qed.
End Q6S.
Module QarI.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf.
Open Scope N_scope.
Import asm.
Import QPP QG QQh Qow Quj Q8G QbX Qak Qcs Qav Qkl Ql1 Q6S.
Definition Ydzt:=Eval vm_compute in grow_preparation 18[strlit "ws_get_storage"].
Definition Ydzu f:=negb(bool_decide(f=strlit "htab_set")) &&existsb(fun k=>bool_decide(f=k))Ydzt.
Definition Ydzv:=excludes_site YGh Ydzu.
Definition Ywa:=Yh guestFn_ws_storage_trie.
Definition Ydzw(d:funname*(list(varname*shape)*(prog 64*shape))):=bool_decide(fst d=strlit "ws_storage_trie")||YaD YGh Ydzu d.
Example closed_cache_call_check:forallb Ydzw(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example cache_decl:FLOOKUP Yi(strlit "ws_storage_trie")=Some([(strlit "root",One)],(Ywa,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ydzx fs f ps b sh:FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(b,sh)) ->forallb Ydzw fs=true ->f<>strlit "ws_storage_trie" ->Ydzu f=true ->Ydzv b=true.
Proof.
intros L T N A;rewrite FLOOKUP_FUPDATE_LIST in L;destruct(ALOOKUP _ _)as[v|]eqn:V;[|discriminate L];injection L as ->.
apply ALOOKUP_In in V;apply List.in_rev in V;rewrite forallb_forall in T;specialize(T _ V).
unfold Ydzw,YaD in T;cbn[fst snd]in T;rewrite A in T;destruct(bool_decide _)eqn:B;[apply bool_decide_spec in B;contradiction|exact T].
Qed.
Local Opaque guestAst.
Lemma Ydzy {F}(s:state 64 F)f args b ls rt:code s=Yi ->QJ.entry_call s f args b ls rt ->Ydzu f=true ->Ydzv b=true \/b=Ywa.
Proof.
intros C(vs&_&L&_)A;destruct(decide(f=strlit "ws_storage_trie"))as[->|N];[right;exact(Yal _ _ _ _ _ _ _ _ _ C cache_decl L)|left].
unfold lookup_code in L;rewrite C in L;destruct(FLOOKUP Yi f)as[[ps[q sh]]|]eqn:D;[|discriminate L];destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(Ydzx _ _ _ _ _ D closed_cache_call_check N A).
Qed.
Lemma Ydzz {F} p(s:state 64 F)q u:code s=Yi ->child_run p s q u ->Ydzv p=true ->Ydzv q=true \/q=Ywa.
Proof.
intros C Step;destruct Step;unfold Ydzv;cbn[excludes_site];intros Q;try solve[left;exact Q];apply andb_true_iff in Q as[_ Q];try solve[left;exact Q].
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;destruct(negb _);tauto.
- apply(Ydzy _ _ _ _ _ _ C H);destruct kind as[[dst[[tag[k h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto.
- apply(Ydzy _ _ _ _ _ _ C H);apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
Qed.
Theorem Ye00 {F}(start s:state 64 F):code start=Yi ->reached Ycy start(Yh guestFn_htab_set)s ->exists en,reached Ycy start Ywa en/\reached Ywa en(Yh guestFn_htab_set)s.
Proof.
intros C R;assert(All:forall p u,reached Ycy start p u ->Ydzv p=true \/exists en,reached Ycy start Ywa en/\reached Ywa en p u).
{ intros p u Site;induction Site;[left;reflexivity|].
destruct IHSite as[Safe|(en&At&Within)].
- destruct(Ydzz _ _ _ _(YN _ _ C _ _ Site)H Safe)as[S| ->];[left;exact S|right;eexists;split;[eapply reached_child;eassumption|apply reached_root]].
- right;exists en;split;[exact At|eapply reached_child;eassumption]. }
destruct(All _ _ R)as[Bad|Ok];[discriminate Bad|exact Ok].
Qed.
End QarI.
Module QarJ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qkb Ql1 Qda QT QJ.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Definition merge_helpers:=Eval vm_compute in grow_preparation 18[strlit "htab_union_into";strlit "htab_new";strlit "htab_get";strlit "htab_item";strlit "htab_set"].
Definition Ye01 f:=existsb(fun k=>bool_decide(f=k))merge_helpers.
Definition Ye02:=match declaration_named(strlit "bouter")body with Some(Dec _ _ _ q)=>q|_=>Skip end.
End QarJ.
Module Q2j.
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
Import QN QT QU Qda Qix Qaa QaB QaK Qvb Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Ye03:=Op Sub[loc "n";Const(n2w 1)].
Definition Ye04 i:=Op Add[loc "p";Panop Mul[i;loc "esz"]].
Definition Ye05:=If(Cmp NotEqual(loc "i")Ye03) (copy_call(Ye04(loc "i"))(Ye04 Ye03)(loc "esz"))Skip.
Definition Ye06:=Store(Op Add[loc "l";Const(n2w 8)])Ye03.
Definition Ye07:=Seq Ye05(Seq Ye06(panLang.Return(Const(n2w 0)))).
Lemma Ye08 {F}(s t:state 64 F)data i n width:code s=Yi ->Ya s(strlit "p")data ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "esz")(n2w width) ->i<n ->0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->evaluate(Ye05,s)=(None,t) ->locals t=locals s/\Yeh s t(w2n data)(n*width).
Proof.
intros C P I W Less Pos Small Fit E.
unfold Ye05 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(Cmp NotEqual(loc "i")Ye03))as[[[test]| | ]|]in E;try discriminate E.
destruct(negb _)in E;[|rewrite(evaluate_eqn Skip)in E;injection E as<-;split;[reflexivity|intros a _;reflexivity]].
assert(D:eval s(Ye04(loc "i"))=Some(ValWord(data+n2w(i*width))%w)).
{ unfold Ye04;cbn[eval extra.OPT_MMAP loc];rewrite P,I,W.
change(Some(ValWord(data+((n2w i*n2w width)+n2w 0))%w)=Some(ValWord(data+n2w(i*width))%w));rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
assert(End:(i+1)*width<=n*width)by(apply N.mul_le_mono_r;lia).
assert(Addr:w2n(data+n2w(i*width))%w=w2n data+i*width)by(apply Yq;nia).
destruct(copy_call_range s t(Ye04(loc "i")) (Ye04 Ye03) (loc "esz")_ width C D W Small ltac:(rewrite Addr;nia)E)as(L&Writes).
split;[exact L|intros a[Before|After];apply Writes;rewrite Addr;[left|right];nia].
Qed.
Theorem Ye09 {F}(s t:state 64 F)l data i n width ret:code s=Yi ->Ya s(strlit "l")l ->Ya s(strlit "p")data ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "esz")(n2w width) ->i<n ->0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->evaluate(Ye07,s)=(Some(panSem.Return ret),t) ->forall a,a<>(l+n2w 8)%w ->(w2n a+8<=w2n data \/w2n data+n*width<=w2n a) ->memory t a=memory s a.
Proof.
intros C L P I Nn W Less Pos Small Fit E a NotHeader Outside.
destruct(YaG Ye05 _ s t ret eq_refl E)as(u&Move&Tail).
destruct(Ye08 s u data i n width C P I W Less Pos Small Fit Move)as(Loc&Frame).
destruct(YaG Ye06 _ u t ret eq_refl Tail)as(z&Store&Exit).
pose proof(return_state _ _ _ _ Exit)as ->.
assert(A:eval u(Op Add[loc "l";Const(n2w 8)])=Some(ValWord(l+n2w 8)%w)).
{ cbn[eval extra.OPT_MMAP loc];rewrite Loc,L;reflexivity. }
assert(V:eval u Ye03=Some(ValWord(n2w n-n2w 1)%w)).
{ unfold Ye03;cbn[eval extra.OPT_MMAP loc];rewrite Loc,Nn;reflexivity. }
destruct(YbT u z _ _ _ _ A V Store)as(_&_&Other).
change(memory z a=memory s a);rewrite Other by exact NotHeader;exact(Frame a Outside).
Qed.
End Q2j.
Module Q1d.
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
Import QN QT QU Qda Qa1 Qvb Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q2j QcL Qf0 QaZ.
Definition Ye0A:=Cmp Equal(panLang.Load One(Ye04(loc "i")))(loc "idx").
Definition YLs:=Seq(If Ye0A Ye07 Skip)(Assign Local(strlit "i")(increment(strlit "i")(n2w 1))).
Definition remove_guard:=Cmp Less(loc "i")(loc "n").
Lemma Ye0B {F}(s t:state 64 F)r:evaluate(Ye07,s)=(r,t) ->match r with None|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Proof.
unfold Ye07;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(Ye05,s))as[[z|]u]eqn:A.
- intros[= <- <-];pose proof(YiM Ye05 eq_refl _ _ _ A)as E;destruct z;simpl in*;auto.
- rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(Ye06,u))as[[z|]v]eqn:B.
+intros[= <- <-];pose proof(YiM Ye06 eq_refl _ _ _ B)as E;destruct z;simpl in*;auto.
+rewrite evaluate_eqn;cbn[evaluate_body];intros[= <- <-];exact I.
Qed.
Lemma Ye0C {F}(s t:state 64 F)i r:Ya s(strlit "i")(n2w i) ->evaluate(YLs,s)=(r,t) ->match r with None=>t=set_var(strlit "i")(ValWord(n2w(i+1)))s|Some(panSem.Return rv)=>evaluate(Ye07,s)=(Some(panSem.Return rv),t) |Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Proof.
intros Id E;unfold YLs in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s Ye0A)as[[[w]| | ]|]in E;try solve[injection E as<- <-;exact I].
destruct(negb _)in E.
- destruct(evaluate(Ye07,s))as[[res|]u]eqn:R in E;[|contradiction(Ye0B _ _ _ R)].
injection E as<- <-;pose proof(Ye0B _ _ _ R)as X;destruct res;cbn in*;auto.
- rewrite(evaluate_eqn Skip)in E;cbn in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Ybj _ _ _ _ Id)in E.
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[rewrite word_add_n2w;reflexivity|exact I].
Qed.
Theorem Ye0D {F}(l data:word 64)n width a:0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->a<>(l+n2w 8)%w ->(w2n a+8<=w2n data \/w2n data+n*width<=w2n a) ->forall i(s t:state 64 F)r,i<=n ->code s=Yi ->Ya s(strlit "l")l ->Ya s(strlit "p")data ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "esz")(n2w width) ->evaluate(While remove_guard YLs,s)=(r,t) ->(r=None \/exists rv,r=Some(panSem.Return rv)) ->memory t a=memory s a.
Proof.
intros Pos Small Fit Head Away i s;remember(clock s)as fuel;revert i s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros i s ->t r Le C L P Id Nn W E G.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s remove_guard)as[[[test]| | ]|]eqn:Guard in E;try solve[injection E as<- <-;destruct G as[H|[rv H]];discriminate H].
destruct(negb _)eqn:On in E;[|injection E as<- <-;reflexivity].
assert(Lt:i<n).
{ destruct(N.eq_dec i n)as[->|Ne];[|lia];cbn[remove_guard loc eval]in Guard;rewrite Id,Nn in Guard.
cbn[ValWord word_cmp]in Guard;rewrite word_lt_Zs,Z.ltb_irrefl in Guard;injection Guard as<-;discriminate On. }
destruct(clock s=?0)eqn:Tick in E;[injection E as<- <-;destruct G as[H|[rv H]];discriminate H|apply N.eqb_neq in Tick].
destruct(evaluate(YLs,dec_clock s))as[[res|]u]eqn:Row in E;pose proof(Ye0C(dec_clock s)u i _ Id Row)as Case.
- destruct res;try contradiction;try solve[injection E as<- <-;destruct G as[H|[rv H]];discriminate H].
injection E as<- <-;eapply(Ye09(dec_clock s)u l data i n width);eassumption.
- pose proof(evaluate_clock _ _ _ _ Row)as Less;change(clock u<=clock s-1)in Less.
change(u=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock s))in Case.
specialize(IH(clock u)ltac:(lia) (i+1)u eq_refl t r ltac:(lia));rewrite Case in IH,E;apply(IH C);try exact E;try exact G;unfold Ya in*;cbn[set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;try reflexivity;assumption.
Qed.
Import QZ Qdd QTP Qep.
Lemma YEN {F}(s:state 64 F)l off value v:Ya s(strlit "l")l ->Yl s l off=panSem.Word value ->eval s(YjY(strlit "l")off)=Some v ->v=ValWord value.
Proof.
intros L H E;destruct(YgT _ _ _ E)as(w& ->).
destruct(YMg s _ _ w E)as(p&P&Cell);unfold Ya in P;rewrite L in P;injection P as<-;congruence.
Qed.
Theorem Ye0E {F}(s t:state 64 F)l data n width ret:code s=Yi ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->Yl s l 0=panSem.Word data ->Yl s l 8=panSem.Word(n2w n) ->0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->evaluate(Yh guestFn_bal_list_remove_idx,s)=(Some(panSem.Return ret),t) ->forall a,a<>(l+n2w 8)%w ->(w2n a+8<=w2n data \/w2n data+n*width<=w2n a) ->memory t a=memory s a.
Proof.
intros C L W D Nn Pos Small Fit E a Head Away.
destruct(returned_decl _ _ _ _ _ _ _ E)as(count&u&Read&Tail& ->).
pose proof(YEN s l 8(n2w n)count L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p&v&ReadP&Rest& ->).
assert(L1:Ya(set_var(strlit "n")(ValWord(n2w n))s)(strlit "l")l)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(YEN _ l 0 data p L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i&z&ReadI&Final& ->);injection ReadI as<-.
lazymatch type of Final with evaluate(_,?st)=_=>set(start:=st)in*end.
change(evaluate(Seq(While remove_guard YLs)(panLang.Return(Const(n2w 0))),start)=(Some(panSem.Return ret),z))in Final.
assert(H:forall u r,evaluate(While remove_guard YLs,start)=(r,u) ->(r=None \/exists v,r=Some(panSem.Return v)) ->memory u a=memory s a).
{ intros q r Run Flow;apply(Ye0D l data n width a Pos Small Fit Head Away 0 start q r ltac:(lia)C);try assumption;unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;try reflexivity;assumption. }
rewrite evaluate_eqn in Final;cbn[evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(While remove_guard YLs,start))as[[res|]q]eqn:R in Final.
- injection Final as -> ->;apply(H z _ R);right;eauto.
- pose proof(return_state _ _ _ _ Final)as ->;apply(H q _ R);auto.
Qed.
End Q1d.
Module Q0v.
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
Import QN QT QU QZ QaK QaO Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQE QQ Qae Qad Qix Qbe Qr7 QaC QUs QaZ.
Theorem Ye0F {F}(s t:state 64 F)l hp count width:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->width*count*2<dimword 64 ->Ya s(strlit "esz")(n2w width) ->Ya s(strlit "cap")(n2w count) ->Ya s(strlit "n")(n2w count) ->Ya s(strlit "l")l ->evaluate(YdUe,s)=(None,t) ->Yl t l 0=panSem.Word hp/\Yl t l 16=panSem.Word(n2w(count*2)) /\ (forall key,FLOOKUP(locals t)key=FLOOKUP(locals s)key) /\w2n hp+width*count*2<=w2n Yy/\ forall a,(w2n a+8<=w2n hp \/w2n hp+width*count<=w2n a) ->a<>(l+n2w 0)%w ->a<>(l+n2w 16)%w ->memory t a=memory s a.
Proof.
intros M Hp Limit Size Es Cap N L Run.
cbv[YdUe Yh guestFn_lst_push body]in Run.
lazymatch type of Run with evaluate(DecCall _ _ _[?e] ?tail,_)=_=>assert(A:eval s e=Some(ValWord(n2w(width*count*2))))by(cbn[eval extra.OPT_MMAP];rewrite Es,Cap;change(Some(ValWord((((n2w width:word 64)*n2w count)*n2w 2)%w))=Some(ValWord(n2w(width*count*2))));now rewrite !word_mul_n2w);destruct(YcVf s t _ e tail _ hp M Hp Limit A Run)as(b&fin&Mb&Lb&Mem&H&Room&Hi&Tail&Mt&_&_&End)end.
rewrite w2n_n2w in Room;rewrite N.mod_small in Room by exact Size.
destruct(Ya5 _ _ _ _ Tail)as(u&Copy&Stores);destruct(Ya5 _ _ _ _ Stores)as(v&Put&SetCap).
assert(B:Ya b(strlit "np")hp/\Ya b(strlit "esz")(n2w width) /\Ya b(strlit "n")(n2w count) /\Ya b(strlit "cap")(n2w count) /\Ya b(strlit "l")l)by(unfold Ya;rewrite Lb,!FLOOKUP_UPDATE;auto).
destruct B as(Np&Esb&Nb&Cb&Lb').
lazymatch type of Copy with evaluate(Call _ _[?dst;?src;?len],_)=_=>assert(Len:eval b len=Some(ValWord(n2w(width*count))))by(cbn[eval extra.OPT_MMAP];rewrite Esb,Nb;change(Some(ValWord(((n2w width:word 64)*n2w count)%w))=Some(ValWord(n2w(width*count))));now rewrite word_mul_n2w);destruct(copy_call_range b u dst src len hp(width*count) (proj1 Mb)Np Len ltac:(change(w2n(Yac hp(n2w(width*count*2)))<=2952790016)in Hi;change(dimword 64)with 18446744073709551616;lia)ltac:(pose proof(w2n_lt Yy);lia)Copy)as(Loc&Keep)end.
assert(Lu:Ya u(strlit "l")l)by(unfold Ya;now rewrite Loc).
assert(Npu:Ya u(strlit "np")hp)by(unfold Ya;now rewrite Loc).
destruct(YbT u v _(Var Local(strlit "np"))_ hp(Ybj u _ l(n2w 0)Lu)Npu Put)as(_&Base&Other).
pose proof(proj1(Ybr _ _ _ _ Put))as Lv.
assert(Lv':Ya v(strlit "l")l)by(unfold Ya;now rewrite Lv,Loc).
assert(Cv:Ya v(strlit "cap")(n2w count))by(unfold Ya;now rewrite Lv,Loc).
lazymatch type of SetCap with evaluate(Store _ ?e,_)=_=>assert(Val:eval v e=Some(ValWord(n2w(count*2))))by(cbn[eval extra.OPT_MMAP];rewrite Cv;change(Some(ValWord(((n2w count:word 64)*n2w 2)%w))=Some(ValWord(n2w(count*2))));now rewrite word_mul_n2w);destruct(YbT _ _ _ _ _ _(Ybj v _ l(n2w 16)Lv')Val SetCap)as(_&NewCap&OtherCap)end.
split;[unfold Yl;rewrite Mt,OtherCap;[exact Base|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]|split;[unfold Yl;now rewrite Mt|]].
split.
- intro key;rewrite End;unfold YcX;cbn[locals set_locals];rewrite FLOOKUP_pan_res_var_thm,(proj1(Ybr _ _ _ _ SetCap)),Lv,Loc,Lb,FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- split;[lia|intros a Side NotBase NotCap;rewrite Mt,OtherCap,Other by assumption;rewrite Keep by exact Side;now rewrite Mem].
Qed.
End Q0v.
Module Q0w.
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
Import QN QT QU Qam QZ Qa1 QaK QaO Qny Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qae Qad Qbe Qr7 QaB Q0v.
Theorem Ye0G {F}(s t:state 64 F)l hp count width rv:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->width*count*2<dimword 64 ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->Yl s l 8=panSem.Word(n2w count) ->Yl s l 16=panSem.Word(n2w count) ->evaluate(Yh guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->rv=ValWord(hp+n2w count*n2w width)%w/\Yl t l 0=panSem.Word hp/\Yl t l 8=panSem.Word(n2w(count+1)) /\Yl t l 16=panSem.Word(n2w(count*2)) /\w2n hp+width*count*2<=w2n Yy/\ forall a,(w2n a+8<=w2n hp \/w2n hp+width*count<=w2n a) -> (forall i,List.In i[0;8;16] ->a<>(l+n2w i)%w) ->memory t a=memory s a.
Proof.
intros M H Lim Room List Size N Cap Run.
set(n:=n2w count:word 64)in*;set(esz:=n2w width:word 64)in*.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&z&Read&B& ->).
pose proof(YsQ s _ l 8 _ _ List N Read)as ->.
set(one:=set_var(strlit "n")(ValWord n)s)in*.
assert(L:Ya one(strlit "l")l)by(unfold one,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact List).
destruct(returned_decl _ _ _ _ _ _ _ B)as(v&last&ReadCap&SeqRun& ->).
pose proof(YsQ one _ l 16 _ _ L Cap ReadCap)as ->.
lazymatch type of SeqRun with evaluate(_,?en)=_=>set(entry:=en)in SeqRun end.
assert(Bind:Ya entry(strlit "l")l/\Ya entry(strlit "n")n/\Ya entry(strlit "cap")n/\Ya entry(strlit "esz")esz).
{ unfold entry,one,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Bind as(Le&Ne&Ce&Se).
lazymatch type of SeqRun with evaluate(Seq ?p ?q,_)=_=>destruct(YaG p q _ _ _ eq_refl SeqRun)as(g&Guard&Tail)end.
rewrite evaluate_eqn in Guard;cbn[evaluate_body eval]in Guard;rewrite Ne,Ce in Guard;cbn[ValWord word_cmp]in Guard.
assert(Low:(n<+n)%w=false)by(rewrite word_lo_w2n,N.ltb_irrefl;reflexivity).
rewrite Low in Guard;cbn iota in Guard.
destruct(Ye0F entry g l hp count width M H Lim Room Se Ce Ne Le Guard)as(Data&Cap' &Bindings&Span&Keep).
assert(Lg:Ya g(strlit "l")l/\Ya g(strlit "n")n/\Ya g(strlit "esz")esz)by(unfold Ya;rewrite !Bindings;auto).
destruct Lg as(Lg&Ng&Sg).
destruct(Yc4 _ _ _ _ _ _ Tail)as(u&Put&End).
destruct(YbT _ _ _ _ _ _(Ybj g _ l(n2w 8)Lg) (Ybj g _ n(n2w 1)Ng)Put)as(_&New&Other).
pose proof(proj1(Ybr _ _ _ _ Put))as Loc.
assert(Lu:Ya u(strlit "l")l/\Ya u(strlit "n")n/\Ya u(strlit "esz")esz)by(unfold Ya;rewrite Loc;auto).
destruct Lu as(Lu&Nu&Su).
assert(Du:Yl u l 0=panSem.Word hp).
{ unfold Yl;rewrite Other;[exact Data|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]. }
rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
lazymatch type of End with context[eval u(Op Add[?a;?b])]=>set(addr:=a)in End;set(scale:=b)in End end.
assert(Bs:eval u scale=Some(ValWord(n*esz)%w)).
{ unfold scale;cbn[eval extra.OPT_MMAP];rewrite Nu,Su;reflexivity. }
cbn[eval extra.OPT_MMAP]in End;destruct(eval u addr)as[base|]eqn:R;[|discriminate End].
pose proof(YsQ u _ l 0 _ _ Lu Du R)as ->.
rewrite Bs in End;cbn in End;rewrite(proj1 WORD_ADD_0)in End.
injection End as<- <-;split;[reflexivity|split;[exact Du|split]].
- change(memory u(l+n2w 8)%w=panSem.Word(n2w(count+1)));rewrite New;unfold n;now rewrite word_add_n2w.
- split;[change(memory u(l+n2w 16)%w=panSem.Word(n2w(count*2)));rewrite Other;[exact Cap'|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]|split;[exact Span|]].
intros a Side Apart;change(memory u a=memory entry a);rewrite Other by(apply Apart;cbn;auto);apply Keep;[exact Side|apply Apart;cbn;auto|apply Apart;cbn;auto].
Qed.
End Q0w.
Module QuT.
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
Import QN QT QU Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QvO QQ Qae Qad Qbe Qr7 Qaa Q0w QaQ Qgw.
Definition outside_bytes(a ptr:word 64)(bytes:N):=w2n a+8<=w2n ptr \/w2n ptr+bytes<=w2n a.
Definition YDM {F}(s:state 64 F)l data(hp:word 64)count cap width frame:=YeR s l data count cap/\count<=cap/\0<cap/\0<width/\w2n data+cap*width<=w2n Yy/\ forall a,cells frame a ->w2n a+8<=w2n hp/\outside_bytes a data(cap*width) /\forall off,List.In off[0;8;16] ->a<>(l+n2w off)%w.
Theorem Ye0H {F}(s t:state 64 F)l data hp count cap width frame rv:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->YDM s l data hp count cap width frame ->evaluate(Yh guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->exists ptr,rv=ValWord ptr/\w2n ptr+width<=w2n Yy/\ forall a,cells frame a ->outside_bytes a ptr width/\memory t a=memory s a.
Proof.
intros M H Limit L W((D&Nn&K) &Size&Cap&Width&Span&Apart)Run.
assert(Fit:cap<dimword 64/\width*cap*2<dimword 64).
{ change(w2n Yy)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;nia. }
destruct(N.lt_ge_cases count cap)as[Spare|Full].
- assert(Lt:w2n(n2w count:word 64)<w2n(n2w cap:word 64))by(rewrite !w2n_n2w,!N.mod_small by lia;exact Spare).
destruct(YcNh s t l data(n2w count)(n2w cap)(n2w width)rv L W D Nn K Lt Run)as(-> &New&Keep).
exists(data+n2w count*n2w width)%w;split;[reflexivity|].
assert(R:count*width+width<=cap*width)by nia.
rewrite word_mul_n2w;assert(Index:w2n(data+n2w(count*width))%w=w2n data+count*width)by(apply Yq;pose proof(w2n_lt Yy);lia).
split;[rewrite Index;lia|intros a Own;destruct(Apart a Own)as(Old&Away&Head);split;[unfold outside_bytes in*;rewrite Index;lia|apply Keep,Head;cbn;auto]].
- assert(Eq:count=cap)by lia;subst cap.
destruct(Ye0G s t l hp count width rv M H Limit(proj2 Fit)L W Nn K Run)as(-> &_&_&_&Room&Keep).
exists(hp+n2w count*n2w width)%w;split;[reflexivity|];rewrite word_mul_n2w.
assert(End:count*width+width<=width*count*2)by nia.
assert(Index:w2n(hp+n2w(count*width))%w=w2n hp+count*width)by(apply Yq;pose proof(w2n_lt Yy);nia).
split;[rewrite Index;nia|intros a Own;destruct(Apart a Own)as(Old&Away&Head);split;[left;rewrite Index;lia|apply Keep;[left;exact Old|exact Head]]].
Qed.
End QuT.
Module Q5M.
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
Import QN QT QU Qda Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q2j Qf0 Q1d Qab.
Definition Ye0I:=panLang.Return(Ye04(loc "i")).
Definition Ye0J:=Seq(If Ye0A Ye0I Skip)(Assign Local(strlit "i")(increment(strlit "i")(n2w 1))).
Definition YwP:=While remove_guard Ye0J.
Lemma Ye0K {F}(s t:state 64 F)data i width r:Ya s(strlit "i")(n2w i) ->Ya s(strlit "p")data ->Ya s(strlit "esz")(n2w width) ->evaluate(Ye0J,s)=(r,t) ->match r with None=>t=set_var(strlit "i")(ValWord(n2w(i+1)))s|Some(panSem.Return rv)=>rv=ValWord(data+n2w(i*width))%w|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Proof.
intros Id P W E;unfold Ye0J in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s Ye0A)as[[[test]| | ]|]in E;try solve[injection E as<- <-;exact I].
destruct(negb _)in E.
- unfold Ye0I in E;rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body Ye04 loc eval extra.OPT_MMAP]in E;rewrite P,Id,W in E.
injection E as<- <-;change(ValWord(data+((n2w i*n2w width)+n2w 0))%w=ValWord(data+n2w(i*width))%w);rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity.
- rewrite(evaluate_eqn Skip)in E;cbn in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Ybj _ _ _ _ Id)in E.
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[rewrite word_add_n2w;reflexivity|exact I].
Qed.
Theorem Ye0L {F}data n width i(s t:state 64 F)rv:i<=n ->Ya s(strlit "p")data ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "esz")(n2w width) ->evaluate(YwP,s)=(Some(panSem.Return rv),t) ->exists j,j<n/\rv=ValWord(data+n2w(j*width))%w.
Proof.
remember(clock s)as fuel;revert i s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros i s ->Le P Id Nn W E.
unfold YwP in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s remove_guard)as[[[test]| | ]|]eqn:Guard in E;try discriminate E.
destruct(negb _)eqn:On in E;[|discriminate E].
assert(Lt:i<n).
{ destruct(N.eq_dec i n)as[->|Ne];[|lia];cbn[remove_guard loc eval]in Guard;rewrite Id,Nn in Guard.
cbn[ValWord word_cmp]in Guard;rewrite word_lt_Zs,Z.ltb_irrefl in Guard;injection Guard as<-;discriminate On. }
destruct(clock s=?0)eqn:Tick in E;[discriminate E|apply N.eqb_neq in Tick].
destruct(evaluate(Ye0J,dec_clock s))as[[res|]u]eqn:Row in E;pose proof(Ye0K(dec_clock s)u data i width _ Id P W Row)as Case.
- destruct res;try discriminate E;try contradiction;injection E as<- <-;exists i;auto.
- pose proof(evaluate_clock _ _ _ _ Row)as Less;change(clock u<=clock s-1)in Less.
change(u=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock s))in Case.
specialize(IH(clock u)ltac:(lia) (i+1)u eq_refl ltac:(lia));rewrite Case in IH,E;apply IH;try exact E;unfold Ya in*;cbn[set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;try reflexivity;assumption.
Qed.
End Q5M.
Module QarK.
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
Import QN QT QU Qda QaO QaK Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qf0 Qab QuT Qam QaQ QQ Qad Qae QaK Qax.
Definition Y86:=DecCall(strlit "e")One(strlit "lst_push")[loc "l";loc "esz"] (Seq(Store(loc "e")(loc "idx"))(panLang.Return(loc "e"))).
Lemma Ye0M {F}(s t:state 64 F)l data hp count cap width frame idx rv:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->Ya s(strlit "idx")idx ->YDM s l data hp count cap width frame ->evaluate(Y86,s)=(Some(panSem.Return rv),t) ->exists ptr,rv=ValWord ptr/\w2n ptr+width<=w2n Yy/\forall a,cells frame a ->outside_bytes a ptr width/\memory t a=memory s a.
Proof.
intros M H High L W Id Layout E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&body&ls&rt&slot&z&last&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP loc eval]in Args;rewrite L,W in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(En:YDM entry l data hp count cap width frame)by exact Layout.
destruct(Ye0H entry z l data hp count cap width frame slot M H High eq_refl eq_refl En Call)as(ptr& -> &End&Keep).
destruct(Yc4 _ _ _ _ _ _ Tail)as(u&Put&Back).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in*end.
assert(S:Ya writer(strlit "e")ptr)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ix:Ya writer(strlit "idx")idx)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Id).
destruct(YbT writer u(loc "e")(loc "idx")ptr idx S Ix Put)as(_&_&Cells).
pose proof(proj1(Ybr _ _ _ _ Put))as LU.
rewrite evaluate_eqn in Back;cbn[evaluate_body loc eval]in Back;rewrite LU,S in Back;injection Back as<- <-.
exists ptr;split;[reflexivity|split;[exact End|]].
intros a Owned;destruct(Keep a Owned)as(Away&Before);split;[exact Away|change(memory u a=memory s a);rewrite Cells;[exact Before|]].
intros ->;destruct Layout as(_&_&_&Pos&_);unfold outside_bytes in Away;lia.
Qed.
End QarK.
Module Q2v.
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
Import QN QT QU Qaa Qa1 Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qf0 QaN Qab QsX QuT Q5M QZ Qny QaQ Qgw QQ Qad Qae QarK.
Theorem Ye0N {F}(s t:state 64 F)l data hp count cap width frame idx rv:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->Ya s(strlit "idx")idx ->YDM s l data hp count cap width frame ->evaluate(Yh guestFn_lst_upsert_idx,s)=(Some(panSem.Return rv),t) ->exists ptr,rv=ValWord ptr/\w2n ptr+width<=w2n Yy/\forall a,cells frame a ->outside_bytes a ptr width/\memory t a=memory s a.
Proof.
intros M H High L W Id Layout Run;pose proof Layout as((D&Nn&K) &Count&Cap&Width&Span&Apart).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&u&Read&Tail& ->).
pose proof(YsQ s _ l 8 _ _ L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p&v&ReadP&Rest& ->).
assert(L1:Ya(set_var(strlit "n")(ValWord(n2w count))s)(strlit "l")l)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(YsQ _ _ l 0 _ _ L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i&z&ReadI&Final& ->);injection ReadI as<-.
lazymatch type of Final with evaluate(_,?st)=_=>set(start:=st)in*end.
change(evaluate(Seq YwP Y86,start)=(Some(panSem.Return rv),z))in Final.
assert(At:Ya start(strlit "p")data/\Ya start(strlit "i")(n2w 0) /\Ya start(strlit "n")(n2w count) /\Ya start(strlit "esz")(n2w width) /\Ya start(strlit "l")l/\Ya start(strlit "idx")idx).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct At as(P&J&N&Sz&Ll&Ix).
rewrite evaluate_eqn in Final;cbn[evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(YwP,start))as[[res|]q]eqn:R in Final.
- injection Final as -> ->.
destruct(Ye0L data count width 0 start z rv ltac:(lia)P J N Sz R)as(j&Lt& ->).
pose proof(YFJ YwP eq_refl start z _(proj1 M)R)as Fr.
assert(End:j*width+width<=cap*width)by nia.
assert(Addr:w2n(data+n2w(j*width))%w=w2n data+j*width)by(apply Yq;pose proof(w2n_lt Yy);lia).
exists(data+n2w(j*width))%w;split;[reflexivity|split;[rewrite Addr;lia|]].
intros a A;destruct(Apart a A)as(_&Away&_);split;[unfold outside_bytes in*;rewrite Addr;lia|exact(f_equal(fun x=>memory x a)Fr)].
- pose proof(YFJ YwP eq_refl start q _(proj1 M)R)as Fr.
assert(Mem:memory q=memory s)by exact(f_equal(@memory 64 F)Fr).
assert(G:globals q=globals s)by exact(f_equal(@globals 64 F)Fr).
assert(Lq:Ya q(strlit "l")l)by(unfold Ya;rewrite(Ybg(strlit "l")YwP eq_refl _ _ _ R Logic.I);exact Ll).
assert(Wq:Ya q(strlit "esz")(n2w width))by(unfold Ya;rewrite(Ybg(strlit "esz")YwP eq_refl _ _ _ R Logic.I);exact Sz).
assert(Iq:Ya q(strlit "idx")idx)by(unfold Ya;rewrite(Ybg(strlit "idx")YwP eq_refl _ _ _ R Logic.I);exact Ix).
assert(Hq:Yn q hp)by(unfold Yn;rewrite G;exact H).
assert(Aq:YDM q l data hp count cap width frame)by(unfold YDM,YeR,Yl;rewrite Mem;exact Layout).
destruct(Ye0M q z l data hp count cap width frame idx rv(YI _ _ _ _ R M)Hq High Lq Wq Iq Aq Final)as(ptr&V&End&Keep).
exists ptr;split;[exact V|split;[exact End|]];intros a Own;destruct(Keep a Own)as(SlotAway&E);split;[exact SlotAway|change(memory z a=memory s a);now rewrite E,Mem].
Qed.
End Q2v.
Module Q3o.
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
Import QN QT QU Qda Qix Qaa Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qf0 QaZ Qab QaQ QJ QaHw.
Definition Ye0O:=Yc4T(strlit "st_le64")(loc "kb")(Var Global(strlit "bal_index")).
Definition Ye0P src off len:=copy_call(increment(strlit "kb")(n2w off))(Var Local src)(Const(n2w len)).
Definition YvZ p:=p=Ye0O \/p=Ye0P(strlit "addr")8 20 \/p=Ye0P(strlit "key")28 32.
Lemma YKo {F}(s t:state 64 F)buf p:YvZ p ->code s=Yi ->Ya s(strlit "kb")buf ->w2n buf+64<=dimword 64 ->evaluate(p,s)=(None,t) ->locals t=locals s/\Yeh s t(w2n buf)64.
Proof.
intros Piece C K Fit Run.
assert(Part:forall src off len,0<len ->off+len<=64 ->evaluate(Ye0P src off len,s)=(None,t) ->locals t=locals s/\Yeh s t(w2n buf)64).
{ intros src off len Pos Room E;assert(A:w2n(buf+n2w off)%w=w2n buf+off)by(apply Yq;lia).
destruct(Qix.copy_call_range s t _(Var Local src) (Const(n2w len))_ len C(Ybj s _ _(n2w off)K)eq_refl ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(rewrite A;lia)E)as(L&W).
split;[exact L|intros a Away;apply W;rewrite A;lia]. }
destruct Piece as[->|[->| ->]];[|apply(Part _ 8 20 ltac:(lia)ltac:(lia)Run)|apply(Part _ 28 32 ltac:(lia)ltac:(lia)Run)].
assert(Fn:FLOOKUP Yi(strlit "st_le64")=Some([(strlit "p",One);(strlit "v",One)],(Yh guestFn_st_le64,One)))by(vm_compute;reflexivity).
destruct(Yc4V _ _ _ _ _ Fn ltac:(discriminate)Yc4Y F s t(loc "kb")_ buf C K ltac:(lia)Run)as(L&W).
split;[exact L|intros a Away;apply W;lia].
Qed.
End Q3o.
Module QarL.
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
Import QN QT QU Qda Qix Qaa QaA Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qf0 QaZ Qab QaQ QQ QJ QdV QdS QbI QadA.
Definition Ye0Q off:exp 64:=match off with 0=>loc "rec"|_=>increment(strlit "rec")(n2w off)end.
Lemma Ye0R {F}(s:state 64 F)rec off:Ya s(strlit "rec")rec ->eval s(Ye0Q off)=Some(ValWord(rec+n2w off)%w).
Proof. intros R;destruct off;[rewrite(proj1 WORD_ADD_0);exact R|apply Ybj;exact R]. Qed.
Lemma Ye0S {F}(s t:state 64 F)rec width off value a:mapped s ->Ya s(strlit "rec")rec ->off<width ->w2n rec+width<=dimword 64 ->w2n a+8<=w2n rec ->evaluate(Store(Ye0Q off)value,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M R Off Fit Old Put.
eapply(YtE s t _ _ _(w2n rec)M(Ye0R s rec off R));[rewrite Yq by lia;lia|exact Put|lia].
Qed.
Lemma Ye0T {F}(s t:state 64 F)rec src a:code s=Yi ->Ya s(strlit "rec")rec ->w2n rec+80<=dimword 64 ->w2n a+8<=w2n rec ->evaluate(copy_call(increment(strlit "rec")(n2w 48))src(Const(n2w 32)),s)=(None,t) ->memory t a=memory s a.
Proof.
intros C R Fit Old E;assert(A:w2n(rec+n2w 48)%w=w2n rec+48)by(apply Yq;lia).
destruct(Qix.copy_call_range s t _ src(Const(n2w 32))_ 32 C(Ybj s _ _(n2w 48)R)eq_refl ltac:(vm_compute;reflexivity)ltac:(rewrite A;lia)E)as(_&W).
apply W;left;rewrite A;lia.
Qed.
Definition Ye0U:prog 64:=Call(Some(None,None))(strlit "memzero")[loc "rec";Const(n2w 80)].
Lemma Ye0V {F}(s t:state 64 F)rec a:code s=Yi ->Ya s(strlit "rec")rec ->w2n rec+80<=dimword 64 ->w2n a+8<=w2n rec ->evaluate(Ye0U,s)=(None,t) ->memory t a=memory s a.
Proof.
intros C R Fit Old E.
destruct(YbP _ _ _ _ _ E Logic.I)as(vs&b&ls&rt&val&u&Args&Look&Run&_& ->).
cbn[extra.OPT_MMAP eval loc]in Args;rewrite R in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,Y0m in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YdAh entry rec 80 a eq_refl eq_refl ltac:(vm_compute;reflexivity)Fit(or_introl Old))as Sep.
exact(Yh0(Yh guestFn_memzero)entry a C Sep(_,entry) (reached_root _ _)eq_refl _ _ Run).
Qed.
End QarL.
Module QarM.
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
Import QN QT QU Qix QaB Qvb Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcL Qf0 QaZ Qab QaQ QQ QJ Qaf QaN QarL QRm Qbj Qac.
Section Fill.
Context {F:Type}(root:prog 64)(start:state 64 F)(a buf rec:word 64)(width:N).
Hypothesis M:mapped start.
Hypothesis Key:w2n buf+64<=w2n a.
Hypothesis Old:w2n a+8<=w2n rec.
Hypothesis Fit:w2n rec+width<=dimword 64.
Hypothesis Setter:forall(vs:list(panSem.v 64))body ls rt en u val,lookup_code Yi(strlit "htab_set")vs=Some(body,(ls,rt)) ->reached root start body en ->evaluate(body,en)=(Some(panSem.Return val),u) ->memory u a=memory en a.
Definition Ye0W p:=forall(s t:state 64 F),reached root start p s ->Ya s(strlit "kb")buf ->Ya s(strlit "rec")rec ->evaluate(p,s)=(None,t) ->memory t a=memory s a.
Lemma Ye0X off value:off<width ->Ye0W(Store(Ye0Q off)value).
Proof. intros Off s t At K R E;exact(Ye0S s t rec width off value a(path_mapped _ _ _ _ M At)R Off Fit Old E). Qed.
Lemma Ye0Y src:80<=width ->Ye0W(copy_call(increment(strlit "rec")(n2w 48))src(Const(n2w 32))).
Proof. intros Size s t At K R E;apply(Ye0T s t rec src a(YN _ _(proj1 M)_ _ At)R ltac:(lia)Old E). Qed.
Lemma Ye0Z:80<=width ->Ye0W Ye0U.
Proof. intros Size s t At K R E;exact(Ye0V s t rec a(YN _ _(proj1 M)_ _ At)R ltac:(lia)Old E). Qed.
Lemma Ye0a args:Ye0W(Call(Some(None,None))(strlit "htab_set")args).
Proof.
intros s t At K R E;destruct(Ydh s t None _ _ E)as(b&ls&rt&val&u&Entry&Run&End&Loc).
assert(Enter:reached root start b(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|eapply called_run;exact Entry]).
destruct Entry as(vs&A&Look&Tick);rewrite(YN _ _(proj1 M)_ _ At)in Look.
exact(eq_trans(f_equal(fun x=>memory x a)End)(Setter vs b ls rt _ u val Look Enter Run)).
Qed.
Lemma Ye0b p q:framed(strlit "kb")p=true ->framed(strlit "rec")p=true ->Ye0W p ->Ye0W q ->Ye0W(Seq p q).
Proof.
intros Fk Fr P Q s t At K R E;destruct(Ya5 _ _ _ _ E)as(u&A&B).
pose proof(P _ _(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))K R A)as First.
rewrite<-First;apply(Q _ _(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ A)));[unfold Ya;rewrite(Ybg _ _ Fk _ _ _ A Logic.I)|unfold Ya;rewrite(Ybg _ _ Fr _ _ _ A Logic.I)|];assumption.
Qed.
Lemma Ye0c g p:Ye0W p ->Ye0W(If g p Skip).
Proof.
intros P s t At K R E;destruct(YbN4 _ _ _ _ _ _ _ At E)as[(Sub&A)|(_&SkipE)];[exact(P _ _ Sub K R A)|rewrite evaluate_eqn in SkipE;now injection SkipE as<-].
Qed.
Definition Ye0d p:=forall(s t:state 64 F)rv,reached root start p s ->Ya s(strlit "kb")buf ->Ya s(strlit "rec")rec ->evaluate(p,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Lemma Ye0e p q:falls_through p=true ->framed(strlit "kb")p=true ->framed(strlit "rec")p=true ->Ye0W p ->Ye0d q ->Ye0d(Seq p q).
Proof.
intros Fall Fk Fr P Q s t rv At K R E;destruct(YaG _ _ _ _ _ Fall E)as(u&A&B).
pose proof(P _ _(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))K R A)as First.
rewrite<-First;apply(Q _ _ rv(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ A)));[unfold Ya;rewrite(Ybg _ _ Fk _ _ _ A Logic.I)|unfold Ya;rewrite(Ybg _ _ Fr _ _ _ A Logic.I)|];assumption.
Qed.
Lemma Ye0f e:Ye0d(panLang.Return e).
Proof. intros s t rv At K R E;now rewrite(return_state _ _ _ _ E). Qed.
End Fill.
Definition Ye0g(p:prog 64):=match p with|Dec _ _ _(Seq _(Seq _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _(DecCall _ _ _ _ q))))))=>q|Dec _ _ _(Seq _(Seq _(Seq _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _(DecCall _ _ _ _ q)))))))=>q|_=>Skip end.
Definition Ye0h(storage:bool):=Ye0g(Yh(if storage then guestFn_idx_start_storage else guestFn_idx_start_account)).
Definition Ye0i(storage:bool):N:=if storage then 32 else 80.
End QarM.
Module Qev.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import words.
Import Qfm Qdc QbB QgG QiZ.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import Qag QaYF QaQ.
Local Opaque guestAst Yi Ybk.
Import Qqw Qag Qdc.
Definition Ybm:=strlit "bal_key_buf".
Definition Yht:=fun f=>Yoq f&&negb(bool_decide(f=strlit "bal_init")).
Example builder_key_checks:forallb(Qag.entry_ok Ybm Yht)(functions guestAst)=true/\ keeps_key Ybm Yht(Seq Skip YlK)=true/\ YFd(Seq Skip YlK)=true/\ keeps_key Ybm Yht Ybk=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QgV.
End Qev.
Module QzS.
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
Import QN QT QU Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qf0 Qab QaQ QQ Qad Qae QJ QarM Qef.
Definition index_pre_reader f:=List.In f[strlit "htab_get";strlit "get_pre_tx_account";strlit "get_pre_tx_storage"].
Definition YhT storage:=DecCall(strlit "rec")One(strlit "alloc")[Const(n2w(Ye0i storage))](Ye0h storage).
Section Index.
Context {F:Type}(root:prog 64)(start:state 64 F)(a buf:word 64).
Hypothesis M:mapped start.
Hypothesis Low:w2n buf+64<=w2n a.
Hypothesis Writers:forall f(vs:list(panSem.v 64))body ls rt en u val, (index_pre_reader f \/f=strlit "htab_set") ->lookup_code Yi f vs=Some(body,(ls,rt)) ->reached root start body en ->evaluate(body,en)=(Some(panSem.Return val),u) ->memory u a=memory en a.
Hypothesis Floor:forall storage u,reached root start(YhT storage)u ->exists hp,Yn u hp/\w2n a+8<=w2n hp<=w2n Yy.
Definition Ye0j p:=forall(s t:state 64 F)rv,reached root start p s ->Ya s(strlit "kb")buf ->evaluate(p,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
End Index.
End QzS.
Module Qb5.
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
Import asm.
Import QPP QQh Qow Qaq Quj Q8G QbX Qcs Qav Ql1 QcT Qkl QU.
Import extra.
Import QzS Qef.
Definition Yag(storage:bool):=if storage then strlit "bal_idx_stor" else strlit "bal_idx_accts".
Definition Ye0k:=Eval vm_compute in grow_preparation 18[strlit "alloc";strlit "memzero";strlit "memcpy";strlit "st_le64";strlit "htab_set"].
Definition YQr f:=existsb(fun k=>bool_decide(f=k))Ye0k.
Definition Ye0l storage(args:list(exp 64)):=match args with Var Global k::_=>bool_decide(k=Yag storage)|_=>false end.
Definition Ye0m storage(p:prog 64):=match p with panLang.Call _ f args|DecCall _ _ f args _=>YJi f&&negb(Ye0l storage args)|_=>false end.
Example builder_fill_targets storage:forallb(YaD(Ye0m storage)YQr)(functions guestAst)=true/\ excludes_site(Ye0m storage)YQr(YhT storage)=true.
Proof. destruct storage;vm_compute;split;reflexivity. Qed.
Theorem Ye0n {F}storage(s en:state 64 F):code s=Yi ->reached(YhT storage)s(Yh guestFn_htab_set)en ->exists tab key value,FLOOKUP(globals en)(Yag storage)=Some(ValWord tab) /\ Ya en(strlit "t")tab/\Ya en(strlit "key")key/\Ya en(strlit "value")value.
Proof.
intros C At;destruct setter_incoming_checked as(Decl&Parent).
destruct(Ygm YGh(fun _=>false)YJi Decl Parent(YhT storage)s en(Yh guestFn_htab_set)C ltac:(destruct storage;reflexivity)ltac:(destruct storage;reflexivity)At eq_refl)as(site&caller&Site&_& [Bad|(fn&args&ls&rt&Name&Here& (vals&Args&Look&Tick) & ->)]);[discriminate|].
unfold YJi in Name;apply bool_decide_spec in Name;subst fn.
destruct(builder_fill_targets storage)as(Safe&Root).
pose proof(YaR _ _ Safe _ _ _ _ C Root Site)as Ok.
assert(Arg:Ye0l storage args=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[Ye0m YJi]in Ok;apply Bool.negb_false_iff;exact Ok. }
rewrite(YN _ _ C _ _ Site)in Look.
destruct(Y2u _ _ _ Look)as(tab&key&value& -> &T&K&V).
exists tab,key,value;split;[|auto].
destruct args as[|e es];[discriminate Arg|];destruct e;try discriminate Arg;destruct v;try discriminate Arg.
cbn[Ye0l]in Arg;apply bool_decide_spec in Arg;subst.
cbn[extra.OPT_MMAP]in Args;destruct(eval caller _)eqn:E;[|discriminate Args];destruct(extra.OPT_MMAP _ _)in Args;[injection Args as ->_|discriminate Args];exact E.
Qed.
End Qb5.
Module QtD.
Import QaH Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX.
Import SourceSemantics.
Import QaT Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qaa QhI Qag QbY Qab Qat QfS Qa9.
Import alignment.
Import QbX QfF Qgk.
Import QaH Qbr Qh6 Qap Qsh QdX Qch QbQ Qby Qag QaG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap Qaa QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ Qag ProtectedGlobal.
Import Qdu QbQ Qh6 Qnh Qb5.
Definition Yjt:=Ynv++[strlit "bal_accounts";Yag false].
Definition YTQ:=Yd96++Yjt.
Local Opaque dispatcher evaluate Yi.
Lemma Yvn {F}(s t:state 64 F)ev rec err rv:mapped s ->empty_word s ->YF s ev ->YH ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya s(strlit "err")err ->evaluate(YnY,s)=(Some(panSem.Return rv),t) -> (forall k,List.In k Yjt ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\forall a,w2n a<scratchStart ->memory t a=memory s a.
Proof.
intros M Empty Ev Fr Cur Low Gap Err Run;split.
- intros k Member;set(helpers:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yao k helpers _(YnY,s)(proj1 M)_ _ _ Run);destruct Member as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity.
- intros a Bound;assert(Cells:Yer ev)by(apply YlU;rewrite<-(proj2 M);apply(Ycr s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
assert(Away:Yfq ev rec a).
{ destruct Fr as(Lo&Top&_);split.
- intros i In E;assert(I:i<=192)by(destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(proj1 Cells);lia);lia.
- intro E;apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(w2n_lt ev);lia);lia. }
exact(proj2(proj2(YczP s t ev rec err rv a(memory s a)M Empty(conj Ev(conj Cur eq_refl))Gap Cells Away Err Run))).
Qed.
End QtD.
Module QMy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qcf Qa4 QbI Qbc QaQ Qap QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import QnO Qby QQ ProtectedGlobal.
Import Qfh Qmy Qnw QnV Qka Qfx Qgu Qak QbK Qaq QaV Qac Qfa Qnh Qbo Qaj Qm7 Qob Qes QlK.
Local Opaque Yi guestAst evaluate dispatcher.
Import QtD QEN Qhi Qct QbI Qes ProtectedGlobal.
Example checked_stack_catalog_keys:forallb(fun k=>forallb(preserves_key k 7)Y5d)YTQ=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ye0o {F}(s t:state 64 F)ev r:mapped s ->YH ev ->YF s ev ->Yhs s ev -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yah r ->forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros M Fr Ev Stack Width Run Flow.
destruct Stack as(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&High&Bottom&Floor&Ordered&Top).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- intros addr Small;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+apply(Y2j s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run addr);[left;lia|apply Yrv;try exact Fr;lia].
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*exact(Yd9C s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run addr Small).
*destruct(YbVC s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(YSB s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq);now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma Ye0p {F}(s t:state 64 F)ev r:mapped s ->YH ev ->YF s ev ->evaluate(Yh guestFn_stack_pop,s)=(r,t) ->Yah r ->forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros M Fr Ev Run Flow;destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(YEV s ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp&Sp).
destruct(YGT s t ev sp rv Ev Sp Run)as(_&_&Words).
intros a Low;apply Words;exact(Yrv ev 16 a Fr ltac:(lia)ltac:(lia)).
- pose proof(YR8 s t tag exn(proj1 M)Run)as Eq;intros;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma Ye0q {F}(s t:state 64 F)f args p ls rt ev r:Ydz Yd3m f=true ->mapped s ->YF s ev ->YH ev ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Name M Ev Fr Enter Run;set(en:=set_locals ls(dec_clock s))in*.
destruct mark_slot_programs as(Calls&Globals).
pose proof Enter as(vs&A&L&_);rewrite(proj1 M)in L.
pose proof(Yx9 _ _ Calls f vs p ls rt Name L)as Check.
intros a Low;assert(Away:forall i,List.In i Yd3l ->a<>(ev+n2w i)%w).
{ intros i[<-|[<-|[<-|[<-|[]]]]];apply Yrv;try exact Fr;lia. }
pose proof(YDT p en ev _ _ a(proj1 M)Ev(YA1 _ _ Globals) (Yx9 _ _ Calls)Check Away)as Safe.
exact(Yh0 p en a(proj1 M)Safe(p,en)(reached_root _ _) (QbI.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run).
Qed.
Definition Ye0r {F}(origin:state 64 F)ev rec(s:state 64 F):=Ya9 s ev rec/\(forall k,List.In k YTQ ->FLOOKUP(globals s)k=FLOOKUP(globals origin)k) /\ forall a,w2n a+8<=scratchStart ->memory s a=memory origin a.
Lemma YDF {F} root(start origin:state 64 F)ev rec:mapped start ->YH ev ->forall site f args,YcN f=true ->YJ site f args ->YcR root start(Ye0r origin ev rec)site f args.
Proof.
intros M Fr.
intros site f args Check Here x p ls rt o z Visit((Ex&Cur&Empty&St) &Kx&Wx)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k YTQ ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))checked_stack_catalog_keys k In)as Ks.
exact(YbM k 7 f((proj1(forallb_forall _ _))Ks f(YCc f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
assert(Khandler:forall k,List.In k Yd96 ->FLOOKUP(globals z)k=FLOOKUP(globals x)k)by(intros k I;exact(KeysZ k(in_or_app _ _ _(or_introl I)))).
split.
{ split;[unfold YF;rewrite Khandler by(cbn;auto);exact Ex|split;[rewrite Khandler by(cbn;auto);exact Cur|split]].
- destruct Empty as(w&W);exists w;rewrite Khandler by(cbn;auto);exact W.
- unfold YcN in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+exact(Yd9Q x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(Yd9P(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Body Good).
+apply bool_decide_spec in Push;subst f;destruct(YFr x args p ls rt(proj1 Mx)Enter)as(-> &Width);exact(Yd9O(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Body Good). }
split;[intros k I;exact(eq_trans(KeysZ k I)(Kx k I))|].
intros a Small;rewrite<-(Wx a Small).
unfold YcN in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- exact(Ye0q x z f args p ls rt ev o Slot Mx Ex Fr Enter Body a Small).
- apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(Ye0p(set_locals ls(dec_clock x))z ev o Mx Fr Ex Body Good a Small).
- apply bool_decide_spec in Push;subst f;destruct(YFr x args p ls rt(proj1 Mx)Enter)as(-> &Width).
exact(Ye0o(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Body Good a Small).
Qed.
Theorem Yt0 {F} stmt(s t:state 64 F)ev rec fuel r:Yeo(effect_function YcN fuel)stmt=true ->mapped s ->YH ev ->Ya9 s ev rec ->evaluate(stmt,s)=(r,t) ->YaX r ->Ya9 t ev rec/\(forall k,List.In k YTQ ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Static M Fr Live Run Flow.
set(P:=fun x:state 64 F=>Ya9 x ev rec/\(forall k,List.In k YTQ ->FLOOKUP(globals x)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=scratchStart ->memory x a=memory s a).
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq D B(St&K&W);split;[exact(YiU x y ev rec Eq St)|split].
- intros key I;rewrite(f_equal snd Eq:globals y=globals x);exact(K key I).
- intros a L;rewrite(f_equal fst Eq:memory y=memory x);exact(W a L). }
refine(YvW stmt s P Transport _(Yqm stmt s P Transport YcN _ M fuel)M stmt Static s r t(reached_root _ _) (conj Live(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Run Flow).
exact(YDF stmt s s ev rec M Fr).
Qed.
End QMy.
Module QMT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap Qaa QZ QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qam QdT QZ Qaa.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QdT QmZ QkO QaO Qbe.
Import asm.
Import lemmas.
Import QadD Q95 Qa1 Qbg Qc9 Qbr.
  Theorem Ye0s {F}(s t:state 64 F)ev i j sp base(cap:word 64)rv:mapped s ->YH ev ->YF s ev ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->Yl s ev 16=panSem.Word sp ->Yl s ev 8=panSem.Word base ->w2n base+32*w2n cap<=w2n ev ->w2n sp<=w2n cap ->w2n i<w2n sp ->w2n j<w2n sp ->evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->globals t=globals s/\forall a,Ymy(w2n base)(32*w2n cap)a ->memory t a=memory s a.
Proof.
intros M Fr Ev I J Height Ptr Gap Size Li Lj Run.
assert(Rd:forall k v,List.In k[8;16] ->Yl s ev k=panSem.Word v ->eval s(Ybc(strlit "ev")k)=Some(ValWord v)).
{ intros k v K Cell;apply(Yfl s ev k v Ev);[apply(Ycr s ev k M Fr);destruct K as[<-|[<-|[]]];vm_compute;congruence|exact Cell]. }
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1&u1&A1&B1& ->).
change(eval s(Ybc(strlit "ev")16)=Some v1)in A1;rewrite(Rd 16 sp ltac:(cbn;auto)Height)in A1;injection A1 as<-.
set(s1:=set_var(strlit "sp")(ValWord sp)s)in B1.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2&u2&A2&B2& ->).
change(eval s1(Ybc(strlit "ev")8)=Some v2)in A2.
assert(D:eval s1(Ybc(strlit "ev")8)=Some(ValWord base))by exact(Rd 8 base ltac:(cbn;auto)Ptr).
rewrite D in A2;injection A2 as<-;set(s2:=set_var(strlit "stk")(ValWord base)s1)in B2.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3&u3&A3&B3& ->).
change(eval s2(YdBH(strlit "i"))=Some v3)in A3.
assert(Sa:Ya s2(strlit "stk")base)by(apply YaS).
assert(Sh:Ya s2(strlit "sp")sp)by(apply Yat;[discriminate|apply YaS]).
assert(Si:Ya s2(strlit "i")i)by(unfold s2,s1;repeat apply Yat;try discriminate;exact I).
rewrite(YdBJ s2 _ _ _ _ Sa Sh Si Li)in A3;injection A3 as<-.
set(pa:=YdBI base sp i);set(pb:=YdBI base sp j);set(s3:=set_var(strlit "pa")(ValWord pa)s2)in B3.
destruct(returned_decl _ _ _ _ _ _ _ B3)as(v4&u4&A4&B4& ->).
change(eval s3(YdBH(strlit "j"))=Some v4)in A4.
assert(Sj:Ya s3(strlit "j")j)by(unfold s3,s2,s1;repeat apply Yat;try discriminate;exact J).
assert(Sa3:Ya s3(strlit "stk")base)by(apply Yat;[discriminate|exact Sa]).
assert(Sh3:Ya s3(strlit "sp")sp)by(apply Yat;[discriminate|exact Sh]).
rewrite(YdBJ s3 _ _ _ _ Sa3 Sh3 Sj Lj)in A4;injection A4 as<-.
set(s4:=set_var(strlit "pb")(ValWord pb)s3)in B4.
destruct(returned_decl _ _ _ _ _ _ _ B4)as(va&u5&ReadA&B5& ->).
pose proof(YcSb _ _ _ ReadA)as WidthA.
set(s5:=set_var(strlit "a")va s4)in B5.
destruct(returned_decl _ _ _ _ _ _ _ B5)as(vb&u6&ReadB&B6& ->).
pose proof(YcSb _ _ _ ReadB)as WidthB.
set(s6:=set_var(strlit "b")vb s5)in B6.
destruct(Yc4 _ _ _ _ _ _ B6)as(u&WriteA&After);destruct(Yc4 _ _ _ _ _ _ After)as(z&WriteB&End).
assert(A:eval s6(Var Local(strlit "pa"))=Some(ValWord pa))by(unfold s6,s5,s4,s3;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VB:eval s6(Var Local(strlit "b"))=Some vb)by(unfold s6;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Band:forall k:word 64,w2n k<w2n sp ->w2n base<=w2n(YdBI base sp k) /\w2n(YdBI base sp k)+32<=w2n base+32*w2n cap).
{ intros k K;unfold YdBI;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
destruct(Band i Li)as(LoA&HiA);destruct(Band j Lj)as(LoB&HiB);fold pa in LoA,HiA;fold pb in LoB,HiB.
destruct(YMV _ _ s6 u None pa 32 A ltac:(pose proof(w2n_lt ev);lia)ltac:(intros v H;rewrite VB in H;injection H as<-;lia)WriteA)as(Gu&Ku).
destruct(Ybr _ _ _ _ WriteA)as(Loc&_).
assert(B:eval u(Var Local(strlit "pb"))=Some(ValWord pb))by(cbn[eval];rewrite Loc;unfold s6,s5,s4;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VA:eval u(Var Local(strlit "a"))=Some va)by(cbn[eval];rewrite Loc;unfold s6,s5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YMV _ _ u z None pb 32 B ltac:(pose proof(w2n_lt ev);lia)ltac:(intros v H;rewrite VA in H;injection H as<-;lia)WriteB)as(Gz&Kz).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
split;[exact(eq_trans Gz Gu)|intros a Out;change(memory z a=memory s a)].
rewrite Kz,Ku;[reflexivity|unfold Ymy in*;lia..].
Qed.
End QMT.
Module QST.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap QZ QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qam QZ Qfx Qgu QaV Qfa Qbo Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QmZ QkO Qbe.
Import asm.
Import lemmas.
Import Qmx Qfa QL0 QaY Qc9 Qbr.
Import asm.
Import lemmas.
Import QUv QadE Qct.
Section SwapInvariant.
Context {F:Type} (ev rec:word 64)(P:state 64 F->Prop).
Hypothesis data:forall s t,Yx t=Yx s ->P s ->P t.
Hypothesis stack:forall s,P s ->Ya9 s ev rec.
Hypothesis phrase:forall stmt s t fuel r,Yeo(effect_function YcN fuel)stmt=true ->mapped s ->YH ev ->P s ->evaluate(stmt,s)=(r,t) ->YaX r ->P t.
Hypothesis positions:forall s t i j sp rv,mapped s ->YH ev ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->Yl s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->P s ->evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->P t.
Lemma Ye0t(s t:state 64 F)item sp r:mapped s ->YH ev ->Ya s(strlit "item")item ->Yl s ev 16=panSem.Word sp ->w2n item<w2n sp ->P s ->evaluate(swap_call,s)=(r,t) ->YaX r ->P t.
Proof.
intros M Fr Item Height Fits Live E Flow;unfold swap_call in E;rewrite evaluate_eqn in E;cbn[evaluate_body swap_args extra.OPT_MMAP eval]in E;rewrite Item in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as<- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;injection E as<- <-;[contradiction|].
apply(data u(set_locals(locals s)u)eq_refl);exact(positions en u(n2w 0)item sp _ M Fr eq_refl eq_refl Height ltac:(change(0<w2n sp);lia)Fits(data s en eq_refl Live)Body).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YBJ(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
Theorem Ye0u(s t:state 64 F)item r:mapped s ->YH ev ->Ya s(strlit "item")item ->P s ->evaluate(Yh guestFn_op_swap,s)=(r,t) ->Yah r ->P t.
Proof.
intros M Fr Item Live Run Flow;rewrite swap_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as<- <-;exact(phrase _ s x 1 _(push_charge_checked _)M Fr Live Charge Flow).
- pose proof(phrase _ s x 1 _(push_charge_checked _)M Fr Live Charge Logic.I)as Lx.
pose proof(YI _ _ _ _ Charge M)as Mx.
pose proof(stack x Lx)as(V&_&_& (_base&sp&_cap&_fp&_top&_&Height&_)).
assert(It:Ya x(strlit "item")item)by(unfold Ya;rewrite(Yil _ _ _ _ Charge);exact Item).
assert(H:eval x(Ybc(strlit "ev")16)=Some(ValWord sp))by(apply(Yfl x ev _ _ V);[apply(Ycr x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Guard:eval x swap_guard=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
{ unfold swap_guard;change(match FLOOKUP(locals x)(strlit "item")with Some(Val(panSem.Word a))=>match eval x(Ybc(strlit "ev")16)with Some(Val(panSem.Word b))=>Some(@ValWord 64(if word_cmp NotLower a b then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
rewrite It,H;cbn[ValWord word_cmp];rewrite word_lo_w2n;destruct(w2n item<?w2n sp)eqn:L, (w2n sp<=?w2n item)eqn:R;try reflexivity;apply N.ltb_lt in L||apply N.ltb_ge in L;apply N.leb_le in R||apply N.leb_gt in R;lia. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<=?w2n item)eqn:Test;cbn[ValWord]in Run.
+change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_&&_)%bool in Run|];injection Run as<- <-;first[exact Lx|exact(data x(empty_locals x)eq_refl Lx)].
+change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.leb_gt in Test;destruct(evaluate(swap_call,x))as[[err|]u]eqn:Swap in Run.
*injection Run as<- <-;exact(Ye0t x u item sp _ Mx Fr It Height Test Lx Swap Flow).
*pose proof(Ye0t x u item sp _ Mx Fr It Height Test Lx Swap Logic.I)as Lu.
exact(phrase swap_end u t 1 r eq_refl(YI _ _ _ _ Swap Mx)Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction)).
Qed.
Theorem Ye0v b(s t:state 64 F)r:144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->P s ->evaluate(dispatcher,s)=(r,t) ->Yah r ->P t.
Proof.
intros Range O M Fr Live Run Good;pose proof(YdBO b Range)as L.
unfold QUv.routed_leaf in L;destruct(Ygr _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(Yl2 _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(YdBQ(n2w(b-143)))(dec_clock s)).
assert(A:Ya en(strlit "item")(n2w(b-143)))by(unfold Ya,en,YdBQ;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Exit:exists result u,evaluate(Yh guestFn_op_swap,en)=(result,u) /\Yah result/\Yx t=Yx u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YdBS b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(YdBT b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
pose proof(Ye0u en u _ result M Fr A(data s en eq_refl Live)Body G)as Lu.
exact(data u t End Lu).
Qed.
End SwapInvariant.
End QST.
Module QR7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap Qaa QZ QaG QeG QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal Qad.
Import QdT QZ Qaa QaV QgH QbQ QaF Qay Qao Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qct Qa7 QEx Qwd Qvj Qb1 QwK Qkz Qa2 Qbu QPT Qgp Qj5 QeY Qbp QaP Qa3.
Import SourceSemantics.
Import QMT QST.
Lemma Ye0w {F}(s t:state 64 F)ev rec i j sp rv:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->Yl s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->YaE s ev rec ->evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->YaE t ev rec/\Yeu s t ev rec.
Proof.
intros M Fr Gap I J Height Li Lj((Ev&R&Empty&Placed) &Bank&Record)Run.
destruct Placed as(b&h&c&fp&top&B&H&C&Size&Limit&Floor&Fit&Top&Fp&Lo&Order&End).
rewrite Height in H;injection H as<-.
destruct Bank as(base&cap&top' &B' &C' &T&Le&Side).
rewrite B in B';injection B' as<-;rewrite C in C';injection C' as<-;rewrite Top in T;injection T as<-.
destruct(Ye0s s t ev i j sp b c rv M Fr Ev I J Height B Fit Size Li Lj Run)as(G&Keep).
assert(Flds:forall off,off<=232 ->Yl t ev off=Yl s ev off).
{ intros off Bound;apply Keep;right;rewrite Yq by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Watch:forall a,YdzP ev rec a ->memory t a=memory s a).
{ intros a[(off&Bound& ->)|Hi];apply Keep;unfold Ymy.
- rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
- lia. }
split;[|intros a(W&_);exact(Watch a W)].
split.
- unfold Ya9,YF,empty_word in*;rewrite G;split;[exact Ev|split;[exact R|split;[exact Empty|]]].
exists b,sp,c,fp,top;rewrite !Flds by lia;rewrite G;auto 12.
- split;[exists b,c,top;rewrite !Flds by lia;rewrite G;auto|].
destruct Record as(child&r&A&Cur&_&Low&_&Valid);unfold YF in*;rewrite Ev in A;injection A as<-;rewrite R in Cur;injection Cur as<-.
exists ev,rec;unfold YF;rewrite G;split;[exact Ev|split;[exact R|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
assert(Cell:forall off,off<64 ->Yl t rec off=Yl s rec off)by(intros;apply Watch;left;eauto).
destruct Valid as[Tag|Safe];[left;now rewrite Cell by lia|right].
change(Y2n(theWord(Yl t rec 48))(theWord(Yl t rec 56))=true);now rewrite !Cell by lia.
Qed.
Theorem Ye0x {F} b(s t:state 64 F)ev rec r:144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->evaluate(dispatcher,s)=(r,t) ->Yah r ->YaE t ev rec/\Yeu s t ev rec.
Proof.
intros Range O M Fr Gap Live Run Flow.
set(P:=fun x:state 64 F=>YaE x ev rec/\Yeu s x ev rec).
refine(Ye0v ev rec P _ _ _ _ b s t r Range O M Fr _ Run Flow).
- intros x y D(S&K);split;[exact(YeG x y ev rec D S)|].
intros a A;rewrite(f_equal fst D:memory y=memory x);exact(K a A).
- intros x(S&_);exact(proj1 S).
- intros stmt x y fuel rr Checked Mx Fx(S&Words)E Good.
destruct S as(St&Bk&R);split;[exact(Y3a stmt x y ev rec fuel rr Checked Mx Fx St Bk R E Good)|].
intros a A;rewrite(YdzS stmt x y ev rec fuel rr Checked Mx Fx Gap(conj St(conj Bk R))E Good a(proj1 A));exact(Words a A).
- intros x y i j sp rv Mx Fx I J H Li Lj(S&W)E.
destruct(Ye0w x y ev rec i j sp rv Mx Fx Gap I J H Li Lj S E)as(Sy&K).
exact(conj Sy(fun a A=>eq_trans(K a A)(W a A))).
- exact(conj Live(fun _ _=>eq_refl)).
Qed.
Import Qw4.
Theorem Ye0y {F}(s t:state 64 F)ev rec hp b:YdCE b=true ->eval s Yar=Some(ValWord(n2w b)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->YaE s ev rec ->evaluate(Yz,s)=(None,t) ->YaE t ev rec/\Yeu s t ev rec.
Proof.
intros Check Fetch M Fr Low Gap Hp Hi Live Call;apply Bool.orb_true_iff in Check as[Swap|Other].
2:{ exact(Ydzp s t ev rec hp b Other Fetch M Fr Low Gap Hp Hi Live Call). }
apply Bool.andb_true_iff in Swap as(Lo&Up);apply N.leb_le in Lo,Up.
set(en:=Ya2 s(n2w b)).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->YaE z ev rec/\Yeu s z ev rec).
{ intros z r Run Good;exact(Ye0x b en z ev rec r(conj Lo Up)eq_refl M Fr Gap Live Run Good). }
destruct(Yaz YA Yz s)as(k&W).
destruct(YhL s t(n2w b)k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz&Keep);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*;split.
+exact(YeG u t ev rec(f_equal(@Yx _)End)(YdzT entry u ev rec err v Mz Fr Gap Lz Arg Body)).
+intros a Watch;rewrite(f_equal(@memory 64 F)End:memory t=memory u).
exact(eq_trans(Ydza entry u ev rec err v Mz Fr Gap(proj1 Lz)Arg Body a Watch)(Keep a Watch)).
Qed.
End QR7.
Module QarN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QZ QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QZ Qbo.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QmZ QkO Qbe.
Import asm.
Import lemmas.
Import Qmx.
Import asm.
Import lemmas.
Import QrX Qakz.
Lemma Ye0z {F}(s t:state 64 F)ev rec left_arg right_arg i j sp r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->Yl s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaX r ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as<- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;injection E as<- <-;[contradiction|].
apply(YkO u(set_locals(locals s)u)ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl);exact(Ydew en u ev rec i j sp _ bs pl rows n bo arr tx log builder msg fence first M Fr eq_refl eq_refl Height FitsI FitsJ(YkO s en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)Body).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YBJ(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
End QarN.
Module QarO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qam QaV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QmZ QkO Qbe.
Import asm.
Import lemmas.
Import Qc9 Qbr.
Import asm.
Import lemmas.
Import QarN QrX.
Definition Ye10(key:mlstring):exp 64:=Op Add[Var Local key;panLang.Const(n2w 1)].
Definition Ye11 key:=Cmp Lower(Ybc(strlit "ev")16)(Ye10 key).
Definition Ye12(a b:exp 64):prog 64:=panLang.Call(Some(None,None))(strlit "stack_swap_positions")[a;b].
Definition Ye13:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "pc_add")[panLang.Const(n2w 2)])(panLang.Return(panLang.Const(n2w 0))).
Definition Ye14 key a b:prog 64:=Seq(If(Ye11 key)(Raise(strlit "EvmErr")(panLang.Const(n2w 2)))panLang.Skip)(Seq(Ye12 a b)Ye13).
Theorem Ye15 {F}(x t:state 64 F)ev rec key a b i j mx r bs pl rows n bo arr tx log builder msg fence first:mapped x ->YH ev ->Ya x key mx ->w2n mx+1<dimword 64 ->w2n i<=w2n mx ->w2n j<=w2n mx ->eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->YeN x ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ye14 key a b,x)=(r,t) ->Yah r ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Mx Fr Max Fit I J A B Lx Run Flow.
pose proof Lx as((V&_&_& (_base&sp&_cap&_fp&_top&_&Height&_)) &_).
assert(H:eval x(Ybc(strlit "ev")16)=Some(ValWord sp))by(apply(Yfl x ev _ _ V);[apply(Ycr x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Lim:eval x(Ye10 key)=Some(ValWord(n2w(w2n mx+1)))).
{ cbn[Ye10 eval extra.OPT_MMAP];rewrite Max;change(Some(ValWord(mx+(n2w 1+n2w 0))%w)=Some(ValWord(n2w(w2n mx+1))));rewrite(proj1 WORD_ADD_0);rewrite<-(n2w_w2n mx)at 1;now rewrite word_add_n2w. }
assert(Guard:eval x(Ye11 key)=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
{ unfold Ye11;change(match eval x(Ybc(strlit "ev")16)with Some(Val(panSem.Word h))=>match eval x(Ye10 key)with Some(Val(panSem.Word l))=>Some(@ValWord 64(if word_cmp Lower h l then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
rewrite H,Lim;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Fit;reflexivity. }
unfold Ye14 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<?w2n mx+1)eqn:Test;cbn[ValWord]in Run.
+change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_&&_)%bool in Run|];injection Run as<- <-;first[exact Lx|exact(YkO x(empty_locals x)ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lx)].
+change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.ltb_ge in Test;destruct(evaluate(Ye12 a b,x))as[[err|]u]eqn:Swap in Run.
*injection Run as<- <-;exact(Ye0z x u ev rec a b i j sp _ bs pl rows n bo arr tx log builder msg fence first Mx Fr A B Height ltac:(lia)ltac:(lia)Lx Swap Flow).
*pose proof(Ye0z x u ev rec a b i j sp _ bs pl rows n bo arr tx log builder msg fence first Mx Fr A B Height ltac:(lia)ltac:(lia)Lx Swap Logic.I)as Lu.
exact(Ysa Ye13 u t ev rec 1 r bs pl rows n bo arr tx log builder msg fence first eq_refl(YI _ _ _ _ Swap Mx)Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction)).
Qed.
End QarO.
Module QarP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QmZ QkO Qbe.
Import asm.
Import lemmas.
Import asm.
Import lemmas.
Definition Ye16:exp 64:=Op And[Op Add[Var Local(strlit "x");panLang.Const(n2w 145)];panLang.Const(n2w 255)].
Lemma Ye17 {F}(s:state 64 F)w:Ya s(strlit "x")w ->exists n,eval s Ye16=Some(ValWord n) /\ w2n n<256.
Proof.
intro X;cbn[Ye16 eval extra.OPT_MMAP];rewrite X.
exists(word_and(w+(n2w 145+n2w 0))%w(n2w 255));split;[reflexivity|].
unfold word_and;rewrite w2n_n2w;change(w2n(n2w 255:word 64))with(N.ones 8);rewrite N.land_ones.
assert(B:w2n(w+(n2w 145+n2w 0))%w mod 2^8<256)by(apply N.mod_lt;discriminate).
rewrite N.mod_small;[exact B|change(dimword 64)with 18446744073709551616;lia].
Qed.
Lemma Ye18 {F}(s t:state 64 F)w v:Ya s(strlit "x")w ->evaluate(Yh guestFn_decode_single,s)=(Some(panSem.Return v),t) ->exists n,v=ValWord n/\w2n n<256.
Proof.
intros X Run;destruct(Ye17 s w X)as(n&Decoded&Bound).
cbn[Yh guestFn_decode_single body]in Run;fold Ye16 in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
lazymatch type of Run with context[eval s ?guard]=>destruct(eval s guard)as[[[p]| | ]|]in Run end;try discriminate.
destruct(negb _)in Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Decoded in Run;injection Run as<- <-;exists n;auto.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Raise _ _))in Run;cbn[evaluate_body eval]in Run.
destruct(FLOOKUP _ _)in Run;[destruct(_&&_)%bool in Run|];discriminate.
Qed.
End QarP.
Module QarQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QaV Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QNU Qa7 QmZ QkO Qbe.
Import asm.
Import lemmas.
Import asm.
Import lemmas.
Import QrX QarO QarP Qbf.
Definition Ye19:=Ye14(strlit "n")(panLang.Const(n2w 0))(Var Local(strlit "n")).
Definition Ye1A:=DecCall(strlit "n")One(strlit "decode_single")[Var Local(strlit "imm")]Ye19.
Theorem Ye1B {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Ya s(strlit "imm")imm ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ye1A,s)=(r,t) ->Yah r ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Imm Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "decode_single")=Some([(strlit "x",One)],(Yh guestFn_decode_single,One)))by(vm_compute;reflexivity).
unfold Ye1A in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite Imm in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_decode_single,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_decode_single,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YI _ _ _ _ Body M)).
assert(Eq:Yx u=Yx en).
{ apply(YdJ(arithmetic_reader 1)(Yb3 1)(Yh guestFn_decode_single)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:YeN u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ apply(Ydem s u ev rec bs pl rows n bo arr tx log builder msg fence first Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(Ye18 en u imm v eq_refl Body)as(idx& -> &Small).
lazymatch type of E with context[evaluate(Ye19,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye19,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "n")idx)by(reflexivity).
match goal with|- YeN ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(YkO last dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl)end.
exact(Ye15 x last ev rec(strlit "n")(panLang.Const(n2w 0))(Var Local(strlit "n")) (n2w 0)idx idx res bs pl rows n bo arr tx log builder msg fence first Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia) (N.le_0_l _) (N.le_refl _)eq_refl Nval(YkO u x ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- YeN ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(YkO u dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu)end.
Qed.
End QarQ.
Module QarR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QaV Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QNU Qa7 QmZ QkO Qbe.
Import asm.
Import lemmas.
Import QL0.
Import asm.
Import lemmas.
Import QrX Qbf QarQ QbX.
Definition Ye1C:=DecCall(strlit "imm")One(strlit "code_imm")[]Ye1A.
Theorem Ye1D {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ye1C,s)=(r,t) ->Yah r ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "code_imm")=Some([],(Yh guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold Ye1C in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YI _ _ _ _ Body M)).
assert(Eq:Yx u=Yx en).
{ apply(YdJ(arithmetic_reader 1)(Yb3 1)(Yh guestFn_code_imm)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:YeN u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ apply(Ydem s u ev rec bs pl rows n bo arr tx log builder msg fence first Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool eqn:Shapes in E;[|injection E as<- <-;contradiction].
apply andb_true_iff in Shapes as(S&T);apply bool_decide_spec in S,T.
destruct(YfI v ltac:(congruence))as[imm ->].
lazymatch type of E with context[evaluate(Ye1A,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye1A,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "imm")imm)by(reflexivity).
match goal with|- YeN ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(YkO last dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl)end.
exact(Ye1B x last ev rec imm res bs pl rows n bo arr tx log builder msg fence first Mu Fr Nval(YkO u x ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- YeN ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(YkO u dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu)end.
Qed.
Theorem Ye1E {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh guestFn_op_swapn,s)=(r,t) ->Yah r ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))Ye1C,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as<- <-;exact(Ysa _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first(push_charge_checked _)M Fr Live Charge Flow).
- exact(Ye1D x t ev rec r bs pl rows n bo arr tx log builder msg fence first(YI _ _ _ _ Charge M)Fr(Ysa _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first(push_charge_checked _)M Fr Live Charge Logic.I)Run Flow).
Qed.
End QarR.
Module QarS.
Import Base Classical.
Import words.
Import panLang.
Import panSem.
Import Ast.
Import QT Qiv QaEn.
Open Scope N_scope.
Definition Ye1F(e:exp 64) :=match e with panLang.LoadByte _=>true|panLang.Const w=>w2n w<? 256|_=>false end.
Lemma Ye1G {F}(s t:state 64 F)v:evaluate(Yh guestFn_code_imm,s)=(Some(panSem.Return v),t) ->exists w,v=ValWord w/\ w2n w<256.
Proof.
apply(@YPp F Ye1F(fun v=>exists w,v=ValWord w/\w2n w<256));[|reflexivity].
intros e Test st val Read;destruct e;cbn[Ye1F]in Test;try discriminate Test.
- cbn[eval]in Read;injection Read as<-;eexists;split;[reflexivity|now apply N.ltb_lt].
- eapply YbpC;exact Read.
Qed.
Definition Ye1H(imm:word 64):word 64*word 64:=let k:=word_xor imm(n2w 143)in let q:=word_lsr k 4 in let r:=word_and k(n2w 15)in if w2n q<? w2n r then((q+n2w 1)%w,(r+n2w 1)%w)else((r+n2w 1)%w,(n2w 29-q)%w).
Definition Ye1I i:=let '(a,b):=Ye1H(n2w(N.of_nat i))in(w2n a<=?16) && (w2n b<=?29).
Example exchange_positions_checked:forallb Ye1I(seq 0 256)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ye1J(imm:word 64):w2n imm<256 ->let '(a,b):=Ye1H imm in w2n a<=16/\w2n b<=29.
Proof.
intro Byte;pose proof exchange_positions_checked as All.
apply forallb_forall with(x:=N.to_nat(w2n imm))in All.
- unfold Ye1I in All;rewrite N2Nat.id,n2w_w2n in All.
destruct(Ye1H imm);apply andb_true_iff in All as(A&B);split;now apply N.leb_le.
- apply in_seq;lia.
Qed.
End QarS.
Module QarT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QaV Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QNU Qa7 QmZ QkO Qbe.
Import asm.
Import lemmas.
Import asm.
Import lemmas.
Import QrX QarO Qbf Qa3C.
Definition Ye1K:=Ye14(strlit "mx")(Var Local(strlit "n"))(Var Local(strlit "m")).
Definition Ye1L:=DecCall(strlit "mx")One(strlit "max")[Var Local(strlit "n");Var Local(strlit "m")]Ye1K.
Theorem Ye1M {F}(s t:state 64 F)ev rec i j r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Ya s(strlit "n")i ->Ya s(strlit "m")j ->w2n i<=16 ->w2n j<=29 ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ye1L,s)=(r,t) ->Yah r ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr I J Bi Bj Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "max")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_max,One)))by(vm_compute;reflexivity).
unfold Ye1L in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite I,J in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_max,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_max,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YI _ _ _ _ Body M)).
assert(Eq:Yx u=Yx en).
{ apply(YdJ(arithmetic_reader 1)(Yb3 1)(Yh guestFn_max)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:YeN u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ apply(Ydem s u ev rec bs pl rows n bo arr tx log builder msg fence first Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
pose proof(YadY false en i j eq_refl eq_refl _ _ Body)as ->.
lazymatch type of E with context[evaluate(Ye1K,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye1K,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "mx")(YSh false i j))by(reflexivity).
assert(L:Ya x(strlit "n")i)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
assert(R:Ya x(strlit "m")j)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact J).
pose proof(Yadc false i j)as Bound;cbn iota in Bound.
match goal with|- YeN ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(YkO last dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl)end.
exact(Ye15 x last ev rec(strlit "mx")(Var Local(strlit "n"))(Var Local(strlit "m"))i j(YSh false i j)res bs pl rows n bo arr tx log builder msg fence first Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)ltac:(lia)L R(YkO u x ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- YeN ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(YkO u dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu)end.
Qed.
End QarT.
Module QarU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QmZ QkO Qbe.
Import asm.
Import lemmas.
Import asm.
Import lemmas.
Import Qa3C.
Definition exlocal(k:mlstring):exp 64:=Var Local k.
Definition exinc(k:mlstring):exp 64:=Op Add[exlocal k;panLang.Const(n2w 1)].
Definition exsub:exp 64:=Op Sub[panLang.Const(n2w 29);exlocal(strlit "q")].
Definition Ye1N(a b:exp 64):prog 64:=Seq(Assign Local(strlit "n")a)(Assign Local(strlit "m")b).
Definition Ye1O:prog 64:=If(Cmp Lower(exlocal(strlit "q"))(exlocal(strlit "r"))) (Ye1N(exinc(strlit "q"))(exinc(strlit "r"))) (Ye1N(exinc(strlit "r"))exsub).
Lemma Ye1P {F}(s t:state 64 F)a b i j:eval s a=Some(ValWord i) ->(forall u:state 64 F,locals u=locals s|+ (strlit "n",ValWord i) ->eval u b=Some(ValWord j)) ->evaluate(Ye1N a b,s)=(None,t) ->Yj t=Yj s/\Ya t(strlit "n")i/\Ya t(strlit "m")j.
Proof.
intros A B Run;unfold Ye1N in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Run;cbn[evaluate_body]in Run;rewrite A in Run.
destruct(is_valid_value _ _ _ _)in Run;[|discriminate];rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite B in Run by reflexivity.
destruct(is_valid_value _ _ _ _)in Run;[|discriminate];injection Run as<-;repeat split;reflexivity.
Qed.
Lemma Ye1Q {F}(s:state 64 F)k v:Ya s k v ->eval s(exinc k)=Some(ValWord(v+n2w 1)%w).
Proof. intro V;cbn[exinc exlocal eval extra.OPT_MMAP];rewrite V;change(Some(ValWord(v+(n2w 1+n2w 0))%w)=Some(ValWord(v+n2w 1)%w));rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma Ye1R {F}(s t:state 64 F)q r:Ya s(strlit "q")q ->Ya s(strlit "r")r ->evaluate(Ye1O,s)=(None,t) ->let '(i,j):=if w2n q<?w2n r then((q+n2w 1)%w,(r+n2w 1)%w)else((r+n2w 1)%w,(n2w 29-q)%w)in Yj t=Yj s/\Ya t(strlit "n")i/\Ya t(strlit "m")j.
Proof.
intros Q R E;unfold Ye1O in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval exlocal]in E;rewrite Q,R in E;cbn[ValWord word_cmp]in E;rewrite word_lo_w2n in E.
destruct(w2n q<?w2n r).
- change(evaluate(Ye1N(exinc(strlit "q"))(exinc(strlit "r")),s)=(None,t))in E.
refine(Ye1P s t _ _ _ _(Ye1Q s _ _ Q)_ E).
intros u Loc;apply Ye1Q;unfold Ya;rewrite Loc,FLOOKUP_UPDATE;exact R.
- change(evaluate(Ye1N(exinc(strlit "r"))exsub,s)=(None,t))in E.
refine(Ye1P s t _ _ _ _(Ye1Q s _ _ R)_ E).
intros u Loc;cbn[exsub exlocal eval extra.OPT_MMAP];rewrite Loc,FLOOKUP_UPDATE;change(FLOOKUP(locals s)(strlit "q")=Some(ValWord q))in Q;rewrite Q;reflexivity.
Qed.
End QarU.
Module QarV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QaV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QmZ QkO Qbe.
Import asm.
Import lemmas.
Import asm.
Import lemmas.
Import QrX Qa3C QarS QarT QarU.
Definition Ye1S:=Seq Ye1O Ye1L.
Theorem Ye1T {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->w2n imm<256 ->let k:=word_xor imm(n2w 143)in Ya s(strlit "q")(word_lsr k 4) ->Ya s(strlit "r")(word_and k(n2w 15)) ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ye1S,s)=(r,t) ->Yah r ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Small k Q R Live Run Flow;unfold Ye1S in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Ye1O,s))as[[err|]x]eqn:Branch in Run.
- injection Run as<- <-;exact(Ysa Ye1O s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first eq_refl M Fr Live Branch Flow).
- pose proof(Ye1R s x _ _ Q R Branch)as Facts.
pose proof(Ye1J imm Small)as Fit;unfold Ye1H in Fit;fold k in Fit.
destruct(w2n(word_lsr k 4)<?w2n(word_and k(n2w 15)))eqn:Choose;cbn iota in Facts,Fit;destruct Facts as(E&I&J);destruct Fit as(Bi&Bj);exact(Ye1M x t ev rec _ _ r bs pl rows n bo arr tx log builder msg fence first(YI _ _ _ _ Branch M)Fr I J Bi Bj(YkO s x ev rec bs pl rows n bo arr tx log builder msg fence first E Live)Run Flow).
Qed.
End QarV.
Module QarW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QaV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QmZ QkO Qbe.
Import asm.
Import lemmas.
Import asm.
Import lemmas.
Import QrX Qa3C QarU QarV.
Definition exk:exp 64:=Op Xor[exlocal(strlit "imm");panLang.Const(n2w 143)].
Definition exq:exp 64:=panLang.Shift ast.Lsr(exlocal(strlit "k"))(panLang.Const(n2w 4)).
Definition exr:exp 64:=Op And[exlocal(strlit "k");panLang.Const(n2w 15)].
Definition Ye1U:prog 64:=Dec(strlit "k")One exk(Dec(strlit "q")One exq(Dec(strlit "r")One exr(Dec(strlit "n")One(panLang.Const(n2w 0))(Dec(strlit "m")One(panLang.Const(n2w 0))Ye1S)))).
Lemma Ye1V {F}(s t:state 64 F)key e p w r:eval s e=Some(ValWord w) ->evaluate(Dec key One e p,s)=(r,t) ->exists u,evaluate(p,set_var key(ValWord w)s)=(r,u) /\Yj t=Yj u.
Proof.
intros W E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite W in E.
assert(Shape:bool_decide(One=shape_of(ValWord w))=true)by(apply bool_decide_spec;reflexivity);rewrite Shape in E;cbn iota in E.
destruct(evaluate(p,set_var key(ValWord w)s))as[o u]eqn:H.
change(evaluate(p,set_locals(locals s|+ (key,ValWord w))s)=(o,u))in H;rewrite H in E;injection E as<- <-;exists u;auto.
Qed.
Theorem Ye1W {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Ya s(strlit "imm")imm ->w2n imm<256 ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ye1U,s)=(r,t) ->Yah r ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Imm Small Live Run Flow.
set(k:=word_xor imm(n2w 143)).
assert(K:eval s exk=Some(ValWord k))by(cbn[exk exlocal eval extra.OPT_MMAP];rewrite Imm;reflexivity).
unfold Ye1U in Run;destruct(Ye1V _ _ _ _ _ _ _ K Run)as(t1&E1&F1).
lazymatch type of E1 with evaluate(_,?st)=_=>set(s1:=st)in E1 end.
assert(Q:eval s1 exq=Some(ValWord(word_lsr k 4)))by reflexivity.
destruct(Ye1V _ _ _ _ _ _ _ Q E1)as(t2&E2&F2).
lazymatch type of E2 with evaluate(_,?st)=_=>set(s2:=st)in E2 end.
assert(R:eval s2 exr=Some(ValWord(word_and k(n2w 15))))by reflexivity.
destruct(Ye1V _ _ _ _ _ _ _ R E2)as(t3&E3&F3).
destruct(Ye1V _ _ _(panLang.Const(n2w 0))_(n2w 0)_ eq_refl E3)as(t4&E4&F4).
destruct(Ye1V _ _ _(panLang.Const(n2w 0))_(n2w 0)_ eq_refl E4)as(t5&E5&F5).
lazymatch type of E5 with evaluate(_,?st)=_=>set(s5:=st)in E5 end.
apply(YkO t5 t ev rec bs pl rows n bo arr tx log builder msg fence first ltac:(congruence)).
exact(Ye1T s5 t5 ev rec imm r bs pl rows n bo arr tx log builder msg fence first M Fr Small eq_refl eq_refl(YkO s s5 ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)E5 Flow).
Qed.
End QarW.
Module QarX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QaV Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QNU Qa7 QmZ QkO Qbe.
Import asm.
Import lemmas.
Import QL0.
Import asm.
Import lemmas.
Import QrX Qbf QbX QarS QarW.
Definition Ye1X:prog 64:=match Yh guestFn_op_exchange with Seq _(DecCall _ _ _ _(Seq g _))=>g|_=>panLang.Skip end.
Definition Ye1Y:=Seq Ye1X Ye1U.
Lemma Ye1Z {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Ya s(strlit "imm")imm ->w2n imm<256 ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ye1Y,s)=(r,t) ->Yah r ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Imm Small Live E Good;unfold Ye1Y in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Ye1X,s))as[[err|]x]eqn:G in E.
- injection E as<- <-;exact(Ysa Ye1X s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first eq_refl M Fr Live G Good).
- assert(x=s)as ->.
{ rewrite evaluate_eqn in G;cbn[Ye1X Yh guestFn_op_exchange body evaluate_body]in G.
lazymatch type of G with context[eval s ?e]=>destruct(eval s e)as[[[w]| | ]|]in G end;try discriminate.
destruct(negb _)in G;rewrite evaluate_eqn in G;cbn[evaluate_body eval]in G.
- destruct(FLOOKUP _ _)in G;[destruct(_&&_)%bool in G|];discriminate.
- now injection G. }
exact(Ye1W s t ev rec imm r bs pl rows n bo arr tx log builder msg fence first M Fr Imm Small Live E Good).
Qed.
Definition Ye1a:=DecCall(strlit "imm")One(strlit "code_imm")[]Ye1Y.
Theorem Ye1b {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ye1a,s)=(r,t) ->Yah r ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "code_imm")=Some([],(Yh guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold Ye1a in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YI _ _ _ _ Body M)).
assert(Eq:Yx u=Yx en).
{ apply(YdJ(arithmetic_reader 1)(Yb3 1)(Yh guestFn_code_imm)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:YeN u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ apply(Ydem s u ev rec bs pl rows n bo arr tx log builder msg fence first Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool eqn:Shapes in E;[|injection E as<- <-;contradiction].
apply andb_true_iff in Shapes as(S&T);apply bool_decide_spec in S,T.
destruct(Ye1G en u v Body)as(imm& -> &Small).
lazymatch type of E with context[evaluate(Ye1Y,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye1Y,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "imm")imm)by(reflexivity).
match goal with|- YeN ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(YkO last dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl)end.
exact(Ye1Z x last ev rec imm res bs pl rows n bo arr tx log builder msg fence first Mu Fr Nval Small(YkO u x ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- YeN ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(YkO u dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu)end.
Qed.
Theorem Ye1c {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh guestFn_op_exchange,s)=(r,t) ->Yah r ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))Ye1a,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as<- <-;exact(Ysa _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first(push_charge_checked _)M Fr Live Charge Flow).
- exact(Ye1b x t ev rec r bs pl rows n bo arr tx log builder msg fence first(YI _ _ _ _ Charge M)Fr(Ysa _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first(push_charge_checked _)M Fr Live Charge Logic.I)Run Flow).
Qed.
End QarX.
Module QarY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap Qaa QZ QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal Qae Qad.
Import QZ Qaa QaV QbQ Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QNU QNX QNm Qbe QPk Qa7 QpL QMy QtD Qct.
Theorem Ye1d {F}(s t:state 64 F)ev rec nbytes hp r:mapped s ->YH ev ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->Ya9 s ev rec ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(YSY,s)=(r,t) ->Yah r ->Ya9 t ev rec/\(forall k,List.In k YTQ ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M Fr Arg Size(V&C&B&Stack)Hp Hi Run Good.
assert(Buf:exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w 32))) /\ Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\Ya x(strlit "nbytes")nbytes/\ w2n hp+32<=w2n Yy/\evaluate(Y7O,x)=(r,last) /\Yx t=Yx last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdBD s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdBF s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Nbytes&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\Yeh x u(w2n hp)(w2n nbytes) /\evaluate(YUk,u)=(r,z) /\Yx last=Yx z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdBE x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdBG x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Upper:forall i,i<=232 ->Yl u ev i=Yl s ev i).
{ intros i I;unfold Yl;rewrite Outside;[rewrite Mem;reflexivity|right].
destruct Fr as(Low&Top&_);change(w2n ev+280<=2965299200)in Top;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);change(w2n Yy)with scratchStart in Fit;lia. }
assert(Lu:Ya9 u ev rec).
{ split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gl;exact Facts.
}
destruct(Yt0 YUk u z ev rec 2 r immediate_tail_checked Mu Fr Lu Tail ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction))as(St&Keys&Low).
pose proof(eq_trans End Last)as Exit;split;[exact(YiU z t ev rec Exit St)|split].
- intros k InK;rewrite(f_equal snd Exit:globals t=globals z),(Keys k InK),Gl;reflexivity.
- intros a Small;rewrite(f_equal fst Exit:memory t=memory z),(Low a ltac:(change(w2n Yy)with scratchStart in Hi;lia)).
rewrite Outside by(left;exact Small);now rewrite Mem.
Qed.
End QarY.
Module QarZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal Qae Qad.
Import Qfx Qgu QaV Qfa Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QNm Qbe Qa7 QarY QMy QtD Qct QaY Q1t Q20 Q28.
Definition push_charge n:=panLang.Call(Some(None,None)) (strlit "charge_gas") [Const(YbVn n)].
Lemma push_charge_checked n:Yeo(effect_function YcN 1)(push_charge n)=true.
Proof. reflexivity. Qed.
Lemma Ye1e {F}(s t:state 64 F)ev rec nbytes hp r:mapped s ->YH ev ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->Ya9 s ev rec ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_op_push,s)=(r,t) ->Yah r ->Ya9 t ev rec/\(forall k,List.In k YTQ ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M Fr Arg Size Live Hp Hi Run Good;rewrite(YbVo s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)YSY,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as<- <-;destruct(Yt0 _ s u ev rec 1 _(push_charge_checked nbytes)M Fr Live E Good)as(S&K&W).
split;[exact S|split;[exact K|intros a Small;apply W;change(w2n Yy)with scratchStart in Hi;lia]].
- destruct(Yt0 _ s u ev rec 1 _(push_charge_checked nbytes)M Fr Live E Logic.I)as(S&K&W).
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(Yil s u _ _ E);exact Arg).
assert(H:Yn u hp)by(unfold Yn;rewrite K by(apply in_or_app;right;now left);exact Hp).
destruct(Ye1d u t ev rec nbytes hp r(YI _ _ _ _ E M)Fr A Size S H Hi Run Good)as(T&J&Y).
split;[exact T|split;[intros k I;exact(eq_trans(J k I)(K k I))|intros a Fit;rewrite(Y a Fit);apply W;change(w2n Yy)with scratchStart in Hi;lia]].
Qed.
Theorem Ye1f {F} b(s t:state 64 F)ev rec hp r:95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->Ya9 s ev rec ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(dispatcher,s)=(r,t) ->Yah r ->Ya9 t ev rec/\(forall k,List.In k YTQ ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Range O M Fr Live Hp Hi Run Good;pose proof(YbuF b Range)as L.
unfold routed_leaf in L;destruct(Ygr _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(Yl2 _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:Ya en(strlit "nbytes")(n2w(b-95)))by(unfold Ya,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(Yh guestFn_op_push,en)=(result,u) /\Yah result/\Yx t=Yx u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YbuI b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(Ybub b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
destruct(Ye1e en u ev rec _ hp result M Fr A Size Live Hp Hi Body G)as(S&K&W).
split;[exact(YiU u t ev rec End S)|split].
- intros k I;rewrite(f_equal(fun x=>FLOOKUP(snd x)k)End:FLOOKUP(globals t)k=FLOOKUP(globals u)k);exact(K k I).
- intros a Fit;rewrite(f_equal(fun x=>fst x a)End:memory t a=memory u a);exact(W a Fit).
Qed.
End QarZ.
Module Qvr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import asm.
Import Qct Qab Qaj QQ Qbf QT QN Qap QZ Qbo QaV Qfx Qgu Qfa QU QJ QarO QarR QarQ QarX QarT QarW QarV QarU QarS QarP Qa3C QL0 Qam Qc9 QbX QarZ Qbr.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section ExtendedSwaps.
Context {F:Type}(ev rec:word 64)(P:state 64 F->Prop).
Hypothesis Stack:forall s,P s ->Ya9 s ev rec.
Hypothesis Data:forall s t,Yx t=Yx s ->P s ->P t.
Hypothesis Checked:forall stmt s t r,In stmt[Ye13;Ye1O;Ye1X] ->mapped s ->YH ev ->P s ->evaluate(stmt,s)=(r,t) ->YaX r ->P t.
Hypothesis Positions:forall x u a b i j sp r,mapped x ->YH ev ->eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->Yl x ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->P x ->evaluate(Ye12 a b,x)=(r,u) ->YaX r ->P u.
Local Lemma Same(s t:state 64 F):Yj t=Yj s ->P s ->P t.
Proof. intros E;exact(Data s t(f_equal(@Yx F)E)). Qed.
Theorem Ye1g(x t:state 64 F)key a b i j mx r:mapped x ->YH ev ->Ya x key mx ->w2n mx+1<dimword 64 ->w2n i<=w2n mx ->w2n j<=w2n mx ->eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->P x ->evaluate(Ye14 key a b,x)=(r,t) ->Yah r ->P t.
Proof.
intros Mx Fr Max Fit I J A B Lx Run Flow.
pose proof(Stack x Lx)as(V&_&_& (_base&sp&_cap&_fp&_top&_&Height&_)).
assert(H:eval x(Ybc(strlit "ev")16)=Some(ValWord sp))by(apply(Yfl x ev _ _ V);[apply(Ycr x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Lim:eval x(Ye10 key)=Some(ValWord(n2w(w2n mx+1)))).
{ cbn[Ye10 eval extra.OPT_MMAP];rewrite Max;change(Some(ValWord(mx+(n2w 1+n2w 0))%w)=Some(ValWord(n2w(w2n mx+1))));rewrite(proj1 WORD_ADD_0);rewrite<-(n2w_w2n mx)at 1;now rewrite word_add_n2w. }
assert(Guard:eval x(Ye11 key)=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
{ unfold Ye11;change(match eval x(Ybc(strlit "ev")16)with Some(Val(panSem.Word h))=>match eval x(Ye10 key)with Some(Val(panSem.Word l))=>Some(@ValWord 64(if word_cmp Lower h l then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
rewrite H,Lim;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Fit;reflexivity. }
unfold Ye14 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<?w2n mx+1)eqn:Test;cbn[ValWord]in Run.
+change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_&&_)%bool in Run|];injection Run as<- <-;first[exact Lx|exact(Same x(empty_locals x)eq_refl Lx)].
+change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.ltb_ge in Test;destruct(evaluate(Ye12 a b,x))as[[err|]u]eqn:Swap in Run.
*injection Run as<- <-;exact(Positions x u a b i j sp _ Mx Fr A B Height ltac:(lia)ltac:(lia)Lx Swap Flow).
*pose proof(Positions x u a b i j sp _ Mx Fr A B Height ltac:(lia)ltac:(lia)Lx Swap Logic.I)as Lu.
exact(Checked Ye13 u t r(or_introl eq_refl) (YI _ _ _ _ Swap Mx)Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction)).
Qed.
Theorem Ye1h(s t:state 64 F)imm r:mapped s ->YH ev ->Ya s(strlit "imm")imm ->P s ->evaluate(Ye1A,s)=(r,t) ->Yah r ->P t.
Proof.
intros M Fr Imm Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "decode_single")=Some([(strlit "x",One)],(Yh guestFn_decode_single,One)))by(vm_compute;reflexivity).
unfold Ye1A in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite Imm in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_decode_single,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_decode_single,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YI _ _ _ _ Body M)).
assert(Eq:Yx u=Yx en).
{ apply(YdJ(arithmetic_reader 1)(Yb3 1)(Yh guestFn_decode_single)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:P u).
{ exact(Data s u Eq Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(Ye18 en u imm v eq_refl Body)as(idx& -> &Small).
lazymatch type of E with context[evaluate(Ye19,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye19,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "n")idx)by(reflexivity).
match goal with|- P ?dst=>apply(Same last dst eq_refl)end.
exact(Ye1g x last(strlit "n")(panLang.Const(n2w 0))(Var Local(strlit "n")) (n2w 0)idx idx res Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia) (N.le_0_l _) (N.le_refl _)eq_refl Nval(Same u x eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- P ?dst=>exact(Same u dst eq_refl Lu)end.
Qed.
Theorem Ye1i(s t:state 64 F)r:mapped s ->YH ev ->P s ->evaluate(Ye1C,s)=(r,t) ->Yah r ->P t.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "code_imm")=Some([],(Yh guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold Ye1C in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YI _ _ _ _ Body M)).
assert(Eq:Yx u=Yx en).
{ apply(YdJ(arithmetic_reader 1)(Yb3 1)(Yh guestFn_code_imm)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:P u).
{ exact(Data s u Eq Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool eqn:Shapes in E;[|injection E as<- <-;contradiction].
apply andb_true_iff in Shapes as(S&T);apply bool_decide_spec in S,T.
destruct(YfI v ltac:(congruence))as[imm ->].
lazymatch type of E with context[evaluate(Ye1A,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye1A,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "imm")imm)by(reflexivity).
match goal with|- P ?dst=>apply(Same last dst eq_refl)end.
exact(Ye1h x last imm res Mu Fr Nval(Same u x eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- P ?dst=>exact(Same u dst eq_refl Lu)end.
Qed.
Theorem Ye1j(s t:state 64 F)i j r:mapped s ->YH ev ->Ya s(strlit "n")i ->Ya s(strlit "m")j ->w2n i<=16 ->w2n j<=29 ->P s ->evaluate(Ye1L,s)=(r,t) ->Yah r ->P t.
Proof.
intros M Fr I J Bi Bj Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "max")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_max,One)))by(vm_compute;reflexivity).
unfold Ye1L in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite I,J in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_max,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_max,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YI _ _ _ _ Body M)).
assert(Eq:Yx u=Yx en).
{ apply(YdJ(arithmetic_reader 1)(Yb3 1)(Yh guestFn_max)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:P u).
{ exact(Data s u Eq Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
pose proof(YadY false en i j eq_refl eq_refl _ _ Body)as ->.
lazymatch type of E with context[evaluate(Ye1K,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye1K,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "mx")(YSh false i j))by(reflexivity).
assert(L:Ya x(strlit "n")i)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
assert(R:Ya x(strlit "m")j)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact J).
pose proof(Yadc false i j)as Bound;cbn iota in Bound.
match goal with|- P ?dst=>apply(Same last dst eq_refl)end.
exact(Ye1g x last(strlit "mx")(Var Local(strlit "n"))(Var Local(strlit "m"))i j(YSh false i j)res Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)ltac:(lia)L R(Same u x eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- P ?dst=>exact(Same u dst eq_refl Lu)end.
Qed.
Theorem Ye1k(s t:state 64 F)imm r:mapped s ->YH ev ->w2n imm<256 ->let k:=word_xor imm(n2w 143)in Ya s(strlit "q")(word_lsr k 4) ->Ya s(strlit "r")(word_and k(n2w 15)) ->P s ->evaluate(Ye1S,s)=(r,t) ->Yah r ->P t.
Proof.
intros M Fr Small k Q R Live Run Flow;unfold Ye1S in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Ye1O,s))as[[err|]x]eqn:Branch in Run.
- injection Run as<- <-;exact(Checked Ye1O s x _(or_intror(or_introl eq_refl))M Fr Live Branch Flow).
- pose proof(Ye1R s x _ _ Q R Branch)as Facts.
pose proof(Ye1J imm Small)as Fit;unfold Ye1H in Fit;fold k in Fit.
destruct(w2n(word_lsr k 4)<?w2n(word_and k(n2w 15)))eqn:Choose;cbn iota in Facts,Fit;destruct Facts as(E&I&J);destruct Fit as(Bi&Bj);exact(Ye1j x t _ _ r(YI _ _ _ _ Branch M)Fr I J Bi Bj(Same s x E Live)Run Flow).
Qed.
Theorem Ye1l(s t:state 64 F)imm r:mapped s ->YH ev ->Ya s(strlit "imm")imm ->w2n imm<256 ->P s ->evaluate(Ye1U,s)=(r,t) ->Yah r ->P t.
Proof.
intros M Fr Imm Small Live Run Flow.
set(k:=word_xor imm(n2w 143)).
assert(K:eval s exk=Some(ValWord k))by(cbn[exk exlocal eval extra.OPT_MMAP];rewrite Imm;reflexivity).
unfold Ye1U in Run;destruct(Ye1V _ _ _ _ _ _ _ K Run)as(t1&E1&F1).
lazymatch type of E1 with evaluate(_,?st)=_=>set(s1:=st)in E1 end.
assert(Q:eval s1 exq=Some(ValWord(word_lsr k 4)))by reflexivity.
destruct(Ye1V _ _ _ _ _ _ _ Q E1)as(t2&E2&F2).
lazymatch type of E2 with evaluate(_,?st)=_=>set(s2:=st)in E2 end.
assert(R:eval s2 exr=Some(ValWord(word_and k(n2w 15))))by reflexivity.
destruct(Ye1V _ _ _ _ _ _ _ R E2)as(t3&E3&F3).
destruct(Ye1V _ _ _(panLang.Const(n2w 0))_(n2w 0)_ eq_refl E3)as(t4&E4&F4).
destruct(Ye1V _ _ _(panLang.Const(n2w 0))_(n2w 0)_ eq_refl E4)as(t5&E5&F5).
lazymatch type of E5 with evaluate(_,?st)=_=>set(s5:=st)in E5 end.
apply(Same t5 t ltac:(congruence)).
exact(Ye1k s5 t5 imm r M Fr Small eq_refl eq_refl(Same s s5 eq_refl Live)E5 Flow).
Qed.
Lemma Ye1m(s t:state 64 F)imm r:mapped s ->YH ev ->Ya s(strlit "imm")imm ->w2n imm<256 ->P s ->evaluate(Ye1Y,s)=(r,t) ->Yah r ->P t.
Proof.
intros M Fr Imm Small Live E Good;unfold Ye1Y in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Ye1X,s))as[[err|]x]eqn:G in E.
- injection E as<- <-;exact(Checked Ye1X s x _(or_intror(or_intror(or_introl eq_refl)))M Fr Live G Good).
- assert(x=s)as ->.
{ rewrite evaluate_eqn in G;cbn[Ye1X Yh guestFn_op_exchange body evaluate_body]in G.
lazymatch type of G with context[eval s ?e]=>destruct(eval s e)as[[[w]| | ]|]in G end;try discriminate.
destruct(negb _)in G;rewrite evaluate_eqn in G;cbn[evaluate_body eval]in G.
- destruct(FLOOKUP _ _)in G;[destruct(_&&_)%bool in G|];discriminate.
- now injection G. }
exact(Ye1l s t imm r M Fr Imm Small Live E Good).
Qed.
Theorem Ye1n(s t:state 64 F)r:mapped s ->YH ev ->P s ->evaluate(Ye1a,s)=(r,t) ->Yah r ->P t.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "code_imm")=Some([],(Yh guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold Ye1a in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YI _ _ _ _ Body M)).
assert(Eq:Yx u=Yx en).
{ apply(YdJ(arithmetic_reader 1)(Yb3 1)(Yh guestFn_code_imm)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:P u).
{ exact(Data s u Eq Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool eqn:Shapes in E;[|injection E as<- <-;contradiction].
apply andb_true_iff in Shapes as(S&T);apply bool_decide_spec in S,T.
destruct(Ye1G en u v Body)as(imm& -> &Small).
lazymatch type of E with context[evaluate(Ye1Y,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye1Y,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "imm")imm)by(reflexivity).
match goal with|- P ?dst=>apply(Same last dst eq_refl)end.
exact(Ye1m x last imm res Mu Fr Nval Small(Same u x eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- P ?dst=>exact(Same u dst eq_refl Lu)end.
Qed.
End ExtendedSwaps.
Section ChargedExtendedSwaps.
Context {F:Type}(ev rec:word 64)(P:state 64 F->Prop).
Hypothesis Stack:forall s,P s ->Ya9 s ev rec.
Hypothesis Data:forall s t,Yx t=Yx s ->P s ->P t.
Hypothesis Checked:forall stmt s t fuel r,Yeo(effect_function YcN fuel)stmt=true ->mapped s ->YH ev ->P s ->evaluate(stmt,s)=(r,t) ->YaX r ->P t.
Hypothesis Positions:forall x u a b i j sp r,mapped x ->YH ev ->eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->Yl x ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->P x ->evaluate(Ye12 a b,x)=(r,u) ->YaX r ->P u.
Local Lemma Ye1o stmt s t r:In stmt[Ye13;Ye1O;Ye1X] ->mapped s ->YH ev ->P s ->evaluate(stmt,s)=(r,t) ->YaX r ->P t.
Proof. intros[<-|[<-|[<-|[]]]];apply(Checked _ s t 1 r);reflexivity. Qed.
Theorem Ye1p(s t:state 64 F)r:mapped s ->YH ev ->P s ->evaluate(Yh guestFn_op_swapn,s)=(r,t) ->Yah r ->P t.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))Ye1C,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as<- <-;exact(Checked _ s x 1 _(push_charge_checked _)M Fr Live Charge Flow).
- exact(Ye1i ev rec P Stack Data Ye1o Positions x t r(YI _ _ _ _ Charge M)Fr(Checked _ s x 1 _(push_charge_checked _)M Fr Live Charge Logic.I)Run Flow).
Qed.
Theorem Ye1q(s t:state 64 F)r:mapped s ->YH ev ->P s ->evaluate(Yh guestFn_op_exchange,s)=(r,t) ->Yah r ->P t.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))Ye1a,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as<- <-;exact(Checked _ s x 1 _(push_charge_checked _)M Fr Live Charge Flow).
- exact(Ye1n ev rec P Stack Data Ye1o Positions x t r(YI _ _ _ _ Charge M)Fr(Checked _ s x 1 _(push_charge_checked _)M Fr Live Charge Logic.I)Run Flow).
Qed.
End ChargedExtendedSwaps.
End Qvr.
Module QZL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap Qaa QZ QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QZ Qaa QbQ Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QmZ QkO Qbe.
Import asm.
Import lemmas.
Import Qct QtD.
Definition YTD {F}(origin s:state 64 F)ev rec:=Ya9 s ev rec/\ (forall k,List.In k YTQ ->FLOOKUP(globals s)k=FLOOKUP(globals origin)k) /\ forall a,w2n a+8<=scratchStart ->memory s a=memory origin a.
Lemma Ye1r {F}(origin s t:state 64 F)ev rec:Yx t=Yx s ->YTD origin s ev rec ->YTD origin t ev rec.
Proof.
intros E(S&K&W);split;[exact(YiU s t ev rec E S)|split].
- intros k In;rewrite(f_equal snd E:globals t=globals s);exact(K k In).
- intros a B;rewrite(f_equal fst E:memory t=memory s);exact(W a B).
Qed.
Import QMT.
Lemma Ye1s {F}(origin s t:state 64 F)ev rec i j sp rv:mapped s ->YH ev ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->Yl s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->YTD origin s ev rec ->evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->YTD origin t ev rec.
Proof.
intros M Fr I J Height Li Lj((Ev&R&Empty&St) &Keys&Words)Run.
destruct St as(base&h&cap&fp&top&Ptr&Ht&Cap&Size&Limit&Floor&Gap&Rest).
rewrite Height in Ht;injection Ht as<-.
destruct(Ye0s s t ev i j sp base cap rv M Fr Ev I J Height Ptr Gap Size Li Lj Run)as(G&Keep).
assert(Fields:forall off,off<=232 ->Yl t ev off=Yl s ev off).
{ intros off Bound;apply Keep;right;rewrite Yq by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- split;[unfold YF in*;now rewrite G|split;[now rewrite G|split;[unfold empty_word in*;now rewrite G|]]].
exists base,sp,cap,fp,top;rewrite !Fields by lia;rewrite G;auto 9.
- split;[intros k In;rewrite G;exact(Keys k In)|].
intros a A;rewrite Keep;[exact(Words a A)|left;lia].
Qed.
End QZL.
Module Qara.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qfx Qgu QaV Qfa Qbo.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QmZ QkO Qbe.
Import asm.
Import lemmas.
Import Qfa.
Import asm.
Import lemmas.
Import QMy QZL.
Lemma Ye1t {F}(origin:state 64 F)stmt(s t:state 64 F)ev rec fuel r:Yeo(effect_function YcN fuel)stmt=true ->mapped s ->YH ev ->YTD origin s ev rec ->evaluate(stmt,s)=(r,t) ->YaX r ->YTD origin t ev rec.
Proof.
intros Static M Fr(St&K&W)Run Flow.
destruct(Yt0 stmt s t ev rec fuel r Static M Fr St Run Flow)as(St' &K' &W').
exact(conj St'(conj(fun k H=>eq_trans(K' k H)(K k H))(fun a H=>eq_trans(W' a H)(W a H)))).
Qed.
Import QST.
Theorem Ye1u {F} b(origin s t:state 64 F)ev rec r:144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->YTD origin s ev rec ->evaluate(dispatcher,s)=(r,t) ->Yah r ->YTD origin t ev rec.
Proof. exact(Ye0v ev rec(fun x=>YTD origin x ev rec) (fun x y=>Ye1r origin x y ev rec)(fun _ H=>proj1 H) (fun stmt x y=>Ye1t origin stmt x y ev rec) (fun x y=>Ye1s origin x y ev rec)b s t r). Qed.
End Qara.
Module QQ7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QaV QgH QaF Qay Qao Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QFX Qct QtD QZL Qara.
Definition Ye1v {F}(origin s:state 64 F)ev rec lo:=Ya9 s ev rec/\(forall k,List.In k YTQ ->FLOOKUP(globals s)k=FLOOKUP(globals origin)k) /\ forall a,lo<=w2n a ->w2n a+8<=scratchStart ->memory s a=memory origin a.
Lemma Ye1w {F}(origin s t:state 64 F)ev rec lo:Yx t=Yx s ->Ye1v origin s ev rec lo ->Ye1v origin t ev rec lo.
Proof.
intros D(St&K&W);split;[exact(YiU s t ev rec D St)|split].
- intros k In;rewrite(f_equal snd D:globals t=globals s);exact(K k In).
- intros a Above Below;rewrite(f_equal fst D:memory t=memory s);exact(W a Above Below).
Qed.
Theorem Ye1x {F}(s t:state 64 F)ev rec op lo:eval s Yar=Some(ValWord op) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya9 s ev rec -> (forall z r,evaluate(dispatcher,Ya2 s op)=(r,z) ->Yah r ->Ye1v s z ev rec lo) ->evaluate(Yz,s)=(None,t) ->Ya9 t ev rec/\(forall k,List.In k Yjt ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ forall a,lo<=w2n a ->w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St Transfer Call;set(en:=Ya2 s op)in*.
destruct(Yaz YA Yz s)as(k&W).
destruct(YhL s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Transfer z _ Run Logic.I)as(S&K&Words);split;[exact(YiU z _ ev rec eq_refl S)|split;[intros key I;exact(K key(in_or_app _ _ _(or_intror I)))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez&Cz&Bz&Sz) &Keys&Words).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof(YYP entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(Yvn entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku&Wu).
split;[apply(YiU u t ev rec(f_equal(@Yx F)End));exact Su|split].
+intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key I)(Keys key(in_or_app _ _ _(or_intror I)))).
+intros a Above Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
exact(eq_trans(Wu a ltac:(lia))(Words a Above Small)).
Qed.
Theorem Ye1y {F}(s t:state 64 F)ev rec op:eval s Yar=Some(ValWord op) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya9 s ev rec -> (forall z r,evaluate(dispatcher,Ya2 s op)=(r,z) ->Yah r ->YTD s z ev rec) ->evaluate(Yz,s)=(None,t) ->Ya9 t ev rec/\(forall k,List.In k Yjt ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St Pass Run.
destruct(Ye1x s t ev rec op 0 Fetch M Fr Low Gap St(fun z r E G=>let h:=Pass z r E G in conj(proj1 h)(conj(proj1(proj2 h))(fun a _=>proj2(proj2 h)a)))Run)as(Seen&Keys&W).
exact(conj Seen(conj Keys(fun a=>W a(N.le_0_l _)))).
Qed.
Theorem Ye1z {F}(s t:state 64 F)ev rec b:144<=b<=159 ->eval s Yar=Some(ValWord(n2w b)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya9 s ev rec ->evaluate(Yz,s)=(None,t) ->Ya9 t ev rec/\(forall k,List.In k Yjt ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Range Fetch M Fr Low Gap St.
apply(Ye1y s t ev rec(n2w b)Fetch M Fr Low Gap St).
intros z r Run Good;exact(Ye1u b s(Ya2 s(n2w b))z ev rec r Range eq_refl M Fr(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Run Good).
Qed.
End QQ7.
Module Qarb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap Qaa QZ QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qam QdT QZ Qaa Qfx Qgu QbK Qac Qfa QbQ Qbo Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QdT QmZ QkO Qbe.
Import asm.
Import lemmas.
Import Qada Qadc Qdx Qadd QZL Qara QMy.
Lemma Ye20 {F}(origin s t:state 64 F)ev rec a e r:YH ev ->eval s a=Some(ValWord(ev+n2w 0)%w) ->(forall v,eval s e=Some v ->exists w,v=ValWord w) ->YTD origin s ev rec ->evaluate(panLang.Store a e,s)=(r,t) ->YTD origin t ev rec.
Proof.
intros Fr A Width((V&C&B&Stack) &Keys&Words)E;pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
destruct(YMV a e s t r(ev+n2w 0)%w 8 A ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia)ltac:(intros v Read;destruct(Width v Read)as(w& ->);cbn;lia)E)as(Gl&Keep).
split.
{ split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Fields);exists base,h,cap,fp,top;unfold Yl in*;rewrite Gl,!Keep;try exact Fields.
all:right;rewrite !Off by lia;lia. }
split;[intros k In;rewrite Gl;exact(Keys k In)|].
intros a0 Below;rewrite Keep;[exact(Words a0 Below)|left;rewrite Off by lia;lia].
Qed.
Import Q4o Qbf.
Section Regions.
Context {F:Type}(root:prog 64)(start origin:state 64 F)(ev rec:word 64).
Local Abbreviation P:=(fun x=>YTD origin x ev rec).
Lemma Ye21(leaf:prog 64->bool)fuel:mapped start ->YH ev -> (forall p,leaf p=true ->Yez root start P p) ->forall p,Yfm(fun q=>leaf q||Yeo(effect_function YcN fuel)q) (YFY(effect_function YcN fuel))p=true ->Yez root start P p.
Proof.
intros M Fr Special p Check.
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y E _ _;exact(Ye1r origin x y ev rec E)).
refine(YdCJ root start P T _ _ _ _ M p Check).
- intros q H;apply orb_true_iff in H as[Chosen|Old];[exact(Special q Chosen)|].
intros x r t At L Run Flow;exact(Ye1t origin q x t ev rec fuel r Old(path_mapped _ _ _ _ M At)Fr L Run Flow).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+intros x body ls rt r z At L Enter E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs&A&Look&_);rewrite(proj1 Mx)in Look;pose proof(Yb3 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z r(proj1 Mx)E)as Eq.
exact(T x z Eq(proj1(evaluate_invariants _ _ _ _ E))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))L).
+exact(Yqm root start P T YcN(YDF root start origin ev rec M Fr)M fuel site f args Write Here).
Qed.
End Regions.
Theorem Ye22 {F} conditional(origin s t:state 64 F)ev rec r:mapped s ->YH ev ->YTD origin s ev rec ->evaluate(jump_body conditional,s)=(r,t) ->YaX r ->YTD origin t ev rec.
Proof.
intros M Fr L Run Flow.
refine(Ye21 _ s origin ev rec jump_dest_write 2 M Fr _ _(jump_checked_dest conditional)s r t(reached_root _ _)L Run Flow).
intros q Ch x res y At Live E Good;pose proof(jump_mark_shape q Ch)as ->.
pose proof(proj1(proj1 Live))as Ev.
refine(Ye20 origin x y ev rec _ _ res Fr(YdQ x _ ev 0 Ev)_ Live E).
exact(YdCH jump_dest_write jump_dest_helpers jump_helpers_exclude_dest(jump_body conditional)FEMPTY(jump_scoped_dest conditional)s x _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Ch).
Qed.
End Qarb.
Module Qx8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap QeG QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import extra.
Import QQ QaV Qaj Qarb Qadd QZL QQ7 Qct QtD QfQ.
Lemma YAT {F}(s t:state 64 F)op f p(P:state 64 F->Prop)r: (exists cost,Ygr op dispatcher=Some(cost,Some(Ykv f))) ->lookup_code Yi f(@nil(panSem.v 64))=Some(p,(FEMPTY,One)) ->Ya s(strlit "op")op ->mapped s -> (forall x y,Yx y=Yx x ->P x ->P y) -> (forall z out,evaluate(p,set_locals FEMPTY(dec_clock s))=(out,z) ->Yah out ->P z) ->evaluate(dispatcher,s)=(r,t) ->Yah r ->P t.
Proof.
intros(cost&Route)Look Op M Move Body Run Flow.
destruct(Yl2 _ _ _ Route s Op)as(_&Eq&_);rewrite Eq in Run.
unfold Ykv in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(proj1 M),Look in Run;destruct(clock s=?0);[injection Run as<- <-;contradiction|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,set_locals FEMPTY(dec_clock s)))as[[o|]u]eqn:Inner.
2:{ injection Run as<- <-;contradiction. }
destruct o;try solve[injection Run as<- <-;contradiction].
- destruct(negb _)in Run;[injection Run as<- <-;contradiction|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as<- <-;[|contradiction].
eapply(Move u);[reflexivity|exact(Body u _ eq_refl Logic.I)].
- injection Run as<- <-;eapply(Move u);[reflexivity|exact(Body u _ eq_refl Flow)].
Qed.
Local Transparent dispatcher Yi.
Definition YHN(conditional:bool):N:=if conditional then 87 else 86.
Definition Ye23(conditional:bool):=if conditional then strlit "op_jumpi" else strlit "op_jump".
Lemma Ye24 conditional: (exists cost,Ygr(n2w(YHN conditional))dispatcher=Some(cost,Some(Ykv(Ye23 conditional)))) /\ lookup_code Yi(Ye23 conditional) (@nil(panSem.v 64))=Some(jump_body conditional,(FEMPTY,One)).
Proof.
destruct conditional;split;try solve[vm_compute;eexists;reflexivity];unfold lookup_code;match goal with|-context[FLOOKUP Yi ?f]=>match goal with|-_=Some(?p,_) =>assert(H:FLOOKUP Yi f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end;match goal with|-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Theorem Ye25 {F} conditional(s t:state 64 F)ev rec:eval s Yar=Some(ValWord(n2w(YHN conditional))) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya9 s ev rec ->evaluate(Yz,s)=(None,t) ->Ya9 t ev rec/\(forall k,List.In k Yjt ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St.
apply(Ye1y s t ev rec _ Fetch M Fr Low Gap St).
intros z r Run Good;set(en:=Ya2 s(n2w(YHN conditional)))in*.
destruct(Ye24 conditional)as(Route&Look).
apply(YAT en z _ _ _(fun x=>YTD s x ev rec)r Route Look eq_refl M(fun x y=>Ye1r s x y ev rec));[|exact Run|exact Good].
intros t' out Body Flow;apply(Ye22 conditional s(set_locals FEMPTY(dec_clock en))t' ev rec out M Fr(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Body).
destruct out as[[| | | |v|tag ex|evt]|];exact Flow||contradiction.
Qed.
End Qx8.
Module Qarc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QaV.
Local Opaque Yi guestAst evaluate dispatcher.
Import QfQ QrX.
Lemma Ye26 {F}(s t:state 64 F)op f p ev rec r bs pl rows n bo arr tx log builder msg fence first: (exists cost,Ygr op dispatcher=Some(cost,Some(Ykv f))) ->lookup_code Yi f(@nil(panSem.v 64))=Some(p,(FEMPTY,One)) ->Ya s(strlit "op")op ->mapped s ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first -> (forall z out,evaluate(p,set_locals FEMPTY(dec_clock s))=(out,z) ->Yah out ->YeN z ev rec bs pl rows n bo arr tx log builder msg fence first) ->evaluate(dispatcher,s)=(r,t) ->Yah r ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(cost&Route)Look Op M Live Body Run Flow.
destruct(Yl2 _ _ _ Route s Op)as(_&Eq&_);rewrite Eq in Run.
unfold Ykv in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(proj1 M),Look in Run;destruct(clock s=?0);[injection Run as<- <-;contradiction|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,set_locals FEMPTY(dec_clock s)))as[[o|]u]eqn:Inner.
2:{ injection Run as<- <-;contradiction. }
destruct o;try solve[injection Run as<- <-;contradiction].
- destruct(negb _)in Run;[injection Run as<- <-;contradiction|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as<- <-;[|contradiction].
eapply(YkO u);[reflexivity|exact(Body u _ eq_refl Logic.I)].
- injection Run as<- <-;eapply(YkO u);[reflexivity|exact(Body u _ eq_refl Flow)].
Qed.
End Qarc.
Module QOf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QaV.
Local Opaque Yi guestAst evaluate dispatcher.
Import QfQ.
Lemma Ye27 {F}(s t:state 64 F)op f p r(P:state 64 F->Prop): (forall x y,Yj y=Yj x ->P x ->P y) -> (exists cost,Ygr op dispatcher=Some(cost,Some(Ykv f))) ->lookup_code Yi f(@nil(panSem.v 64))=Some(p,(FEMPTY,One)) ->Ya s(strlit "op")op ->mapped s -> (forall z out,clock s<>0 ->evaluate(p,set_locals FEMPTY(dec_clock s))=(out,z) ->Yah out ->P z) ->evaluate(dispatcher,s)=(r,t) ->Yah r ->P t.
Proof.
intros Frame(cost&Route)Look Op M Body Run Flow.
destruct(Yl2 _ _ _ Route s Op)as(_&Eq&_);rewrite Eq in Run.
unfold Ykv in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(proj1 M),Look in Run;destruct(clock s=?0)eqn:Tick;[injection Run as<- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,set_locals FEMPTY(dec_clock s)))as[[o|]u]eqn:Inner.
2:{ injection Run as<- <-;contradiction. }
destruct o;try solve[injection Run as<- <-;contradiction].
- destruct(negb _)in Run;[injection Run as<- <-;contradiction|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as<- <-;[|contradiction].
eapply(Frame u);[reflexivity|exact(Body u _ Tick eq_refl Logic.I)].
- injection Run as<- <-;eapply(Frame u);[reflexivity|exact(Body u _ Tick eq_refl Flow)].
Qed.
End QOf.
Module QFI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import asm.
Import Parameters.
Import Qvr QQ7 Qara QZL Qx8 QtD Qbc QaF Qab Qbo Qct QQ QZ QT QN Qap Qmx FrameIterationWork.
Import QfQ.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher.
Lemma Ye28 {F}(origin s t:state 64 F)ev rec left_arg right_arg i j sp r:mapped s ->YH ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->Yl s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->YTD origin s ev rec ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaX r ->YTD origin t ev rec.
Proof.
intros M Fr Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as<- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;injection E as<- <-;[contradiction|].
apply(Ye1r origin u(set_locals(locals s)u)ev rec eq_refl);exact(Ye1s origin en u ev rec i j sp _ M Fr eq_refl eq_refl Height FitsI FitsJ(Ye1r origin s en ev rec eq_refl Live)Body).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YBJ(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
Local Transparent dispatcher Yi.
Definition YNP(exchange:bool):N:=if exchange then 232 else 231.
Definition Ye29(exchange:bool):=if exchange then strlit "op_exchange" else strlit "op_swapn".
Definition Ye2A(exchange:bool):=if exchange then Yh guestFn_op_exchange else Yh guestFn_op_swapn.
Lemma Ye2B exchange: (exists cost,Ygr(n2w(YNP exchange))dispatcher=Some(cost,Some(Ykv(Ye29 exchange)))) /\ lookup_code Yi(Ye29 exchange) (@nil(panSem.v 64))=Some(Ye2A exchange,(FEMPTY,One)).
Proof.
destruct exchange;split;try solve[vm_compute;eexists;reflexivity];unfold lookup_code;match goal with|-context[FLOOKUP Yi ?f]=>match goal with|-_=Some(?p,_) =>assert(H:FLOOKUP Yi f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end;match goal with|-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Theorem Ye2C {F} exchange(s t:state 64 F)ev rec:eval s Yar=Some(ValWord(n2w(YNP exchange))) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya9 s ev rec ->evaluate(Yz,s)=(None,t) ->Ya9 t ev rec/\(forall k,List.In k Yjt ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St.
apply(Ye1y s t ev rec _ Fetch M Fr Low Gap St).
intros z r Run Good;set(en:=Ya2 s(n2w(YNP exchange)))in*.
destruct(Ye2B exchange)as(Route&Look).
apply(YAT en z _ _ _(fun x=>YTD s x ev rec)r Route Look eq_refl M(fun x y=>Ye1r s x y ev rec));[|exact Run|exact Good].
intros u out Body Flow.
set(entry:=set_locals FEMPTY(dec_clock en))in*.
assert(Live:YTD s entry ev rec)by(exact(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))).
destruct exchange; [refine(Ye1q ev rec(fun x=>YTD s x ev rec)_ _ _ _ entry u out M Fr Live Body Flow)|refine(Ye1p ev rec(fun x=>YTD s x ev rec)_ _ _ _ entry u out M Fr Live Body Flow)];first[exact(fun x(h:YTD s x ev rec)=>proj1 h) |exact(fun x y=>Ye1r s x y ev rec) |exact(fun stmt x y=>Ye1t s stmt x y ev rec) |exact(fun x y=>Ye28 s x y ev rec)].
Qed.
End QFI.
Module QmM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QZ QeG QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal Qad.
Import QZ QaV QgH QaF Qay Qao Qbo Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QEx Qvj Qb1 QwK Qkz Qa2 Qbu QPT Qgp Qj5 Qbp QaP Qa3.
Import SourceSemantics.
Import QR7 QFI Qvr Qx8 Qmx Qw4.
Definition YdX {F}(origin x:state 64 F)ev rec:=YaE x ev rec/\Yeu origin x ev rec.
Lemma YsT {F}(origin x y:state 64 F)ev rec:Yx y=Yx x ->YdX origin x ev rec ->YdX origin y ev rec.
Proof.
intros D(S&K);split;[exact(YeG x y ev rec D S)|].
intros a A;rewrite(f_equal fst D:memory y=memory x);exact(K a A).
Qed.
Lemma Ye2D {F}(origin s t:state 64 F)ev rec left_arg right_arg i j sp r:w2n rec+104<=w2n ev ->mapped s ->YH ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->Yl s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->YdX origin s ev rec ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaX r ->YdX origin t ev rec.
Proof.
intros Gap M Fr Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as<- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;injection E as<- <-;[contradiction|].
apply(YsT origin u(set_locals(locals s)u)ev rec eq_refl).
destruct Live as(L&W).
destruct(Ye0w en u ev rec i j sp v M Fr Gap eq_refl eq_refl Height FitsI FitsJ L Body)as(N&K).
exact(conj N(fun a A=>eq_trans(K a A)(W a A))).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YBJ(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
Theorem Ye2E {F} exchange(s t:state 64 F)ev rec:eval s Yar=Some(ValWord(n2w(YNP exchange))) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->evaluate(Yz,s)=(None,t) ->YaE t ev rec/\Yeu s t ev rec.
Proof.
intros Fetch M Fr Gap Live Call.
set(en:=Ya2 s(n2w(YNP exchange))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->YdX s z ev rec).
{ intros z r Run Good;destruct(Ye2B exchange)as(Route&Look).
apply(YAT en z _ _ _(fun x=>YdX s x ev rec)r Route Look eq_refl M(fun x y=>YsT s x y ev rec));[|exact Run|exact Good].
intros u out Body Flow;set(entry:=set_locals FEMPTY(dec_clock en))in*.
assert(S:YdX s entry ev rec)by(exact(conj Live(fun _ _=>eq_refl))).
destruct exchange; [refine(Ye1q ev rec(fun x=>YdX s x ev rec)_ _ _ _ entry u out M Fr S Body Flow)|refine(Ye1p ev rec(fun x=>YdX s x ev rec)_ _ _ _ entry u out M Fr S Body Flow)];first[exact(fun x(w:YdX s x ev rec)=>proj1(proj1 w)) |exact(fun x y=>YsT s x y ev rec) |exact(fun x y a b i j sp r=>Ye2D s x y ev rec a b i j sp r Gap)|idtac].
all:intros stmt x y fuel rr Checked Mx Fx((St&Bk&R) &W)E Fw;split; [exact(Y3a stmt x y ev rec fuel rr Checked Mx Fx St Bk R E Fw)|].
all:intros a A;rewrite(YdzS stmt x y ev rec fuel rr Checked Mx Fx Gap(conj St(conj Bk R))E Fw a(proj1 A));exact(W a A). }
destruct(Yaz YA Yz s)as(k&W).
destruct(YhL s t(n2w(YNP exchange))k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz&Keep);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*;split.
+exact(YeG u t ev rec(f_equal(@Yx _)End)(YdzT entry u ev rec err v Mz Fr Gap Lz Arg Body)).
+intros a Watch;rewrite(f_equal(@memory 64 F)End:memory t=memory u).
exact(eq_trans(Ydza entry u ev rec err v Mz Fr Gap(proj1 Lz)Arg Body a Watch)(Keep a Watch)).
Qed.
Definition YrB b:=(b=?231)||(b=?232)||YdCE b.
Theorem Ye2F {F}(s t:state 64 F)ev rec hp b:YrB b=true ->eval s Yar=Some(ValWord(n2w b)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->YaE s ev rec ->evaluate(Yz,s)=(None,t) ->YaE t ev rec/\Yeu s t ev rec.
Proof.
intros Check Fetch M Fr Low Gap Hp Hi Live Run;apply orb_true_iff in Check as[Ext|Old].
- apply orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;subst b.
+exact(Ye2E false s t ev rec Fetch M Fr Gap Live Run).
+exact(Ye2E true s t ev rec Fetch M Fr Gap Live Run).
- exact(Ye0y s t ev rec hp b Old Fetch M Fr Low Gap Hp Hi Live Run).
Qed.
End QmM.
Module Qard.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import QT Qaa QZ Qap QbD Qbv Qge Qct QbQ Qa7 QaG.
Open Scope N_scope.
Import QmM Qgp Qvj Qwd QdU Qbe Qa2.
Theorem Ye2G {F}(origin s t:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->globals t=globals s -> (forall a,w2n rec<=w2n a ->memory t a=memory s a) ->YdX origin s ev rec ->YdX origin t ev rec.
Proof.
intros Fr Gap G Keep(((V&Cur&Empty&Stack) &Bank&Rc) &Old).
destruct Rc as(ev' &rec' &E0&C0&_&Low&_&Tag);unfold YF in*;rewrite V in E0;injection E0 as<-;rewrite Cur in C0;injection C0 as<-.
assert(Fields:forall i,i<=232 ->Yl t ev i=Yl s ev i).
{ intros i Small;apply Keep;rewrite Yq;[lia|].
destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia. }
assert(R:forall i,i<64 ->Yl t rec i=Yl s rec i)by(intros;apply Keep;rewrite Yq by(pose proof(w2n_lt ev);lia);lia).
split;[split;[|split]|].
- unfold Ya9,YF,empty_word in*;rewrite G;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Fields by lia;now rewrite G.
- destruct Bank as(base&cap&top&Facts);exists base,cap,top;rewrite !Fields by lia;now rewrite G.
- exists ev,rec;unfold YF;rewrite G;split;[exact V|split;[exact Cur|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
destruct Tag as[Root|Safe];[left;now rewrite R by lia|right].
change(Y2n(theWord(Yl t rec 48))(theWord(Yl t rec 56))=true);now rewrite !R by lia.
- intros a W;rewrite Keep;[exact(Old a W)|];destruct W as[[(i&I& ->)|Hi]_];[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia.
Qed.
Lemma Ye2H {F}(origin s t:state 64 F)ev rec(dst:word 64)addr rhs:YH ev ->w2n rec+104<=w2n ev ->YdX origin s ev rec ->Yad s ev ->eval s addr=Some(ValWord dst) ->w2n dst<w2n rec ->evaluate(StoreByte addr rhs,s)=(None,t) ->YdX origin t ev rec/\Yad t ev/\ spendable t ev=spendable s ev.
Proof.
intros Fr Gap Live Buf At Below Run.
destruct(YG3 addr rhs s t dst(w2n dst)1 At ltac:(lia)Run)as(_&G&W).
assert(High:forall a,w2n rec<=w2n a ->memory t a=memory s a)by(intros;apply W;right;lia).
assert(Field:forall i,i<=232 ->Yl t ev i=Yl s ev i).
{ intros;apply High;rewrite Yq;[lia|];destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia. }
split;[exact(Ye2G origin s t ev rec Fr Gap G High Live)|split].
- apply(YjP s t ev);[now rewrite G|intros i I;apply Field;unfold Yn8 in I;lia|exact Buf].
- unfold spendable,Qa2.Ybw;rewrite !Field by lia;reflexivity.
Qed.
Lemma Ye2I {F}(origin s:state 64 F)ev rec off:YdX origin s ev rec ->Yad s ev ->dimword 64<=w2n(load_table(memory s)ev 24)+w2n off ->w2n(load_table(memory s)ev 24+off)%w<w2n rec.
Proof.
intros Live(fp&Fp&Floor&Length&Fit)High.
destruct Live as(((_&_&_&base&height&capacity&other&top&_&_&_&_&_&_&_&Sp&Fp' &_&Ord&_) & (unused&cap&top' &_&_&Sp' &Side&_) &_) &_).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in Sp';injection Sp' as<-.
set(mem:=load_table(memory s)ev 24)in*;pose proof(w2n_lt mem);pose proof(w2n_lt off).
unfold word_add;rewrite w2n_n2w.
replace(w2n mem+w2n off)with((w2n mem+w2n off-dimword 64)+1*dimword 64)at 1 by lia.
rewrite N.mod_add by discriminate;rewrite N.mod_small by lia;lia.
Qed.
Lemma Ye2J {F}(origin s t:state 64 F)ev rec offset addr rhs:YH ev ->w2n rec+104<=w2n ev ->YdX origin s ev rec ->Yad s ev ->eval s addr=Some(ValWord(load_table(memory s)ev 24+offset)%w) ->w2n offset<w2n(load_table(memory s)ev 32) ->evaluate(StoreByte addr rhs,s)=(None,t) ->YdX origin t ev rec/\Yad t ev/\ spendable t ev=spendable s ev.
Proof.
intros Fr Gap Live Buf At Off Run.
pose proof Buf as(fp&Fp&Floor&Length&Fit).
pose proof Live as(((_&_&_&base&height&capacity&other&top&_&_&_&_&_&_&_&Sp&Fp' &_&Ord&_) & (unused&cap&top' &_&_&Sp' &Side&_) &_) &_).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in Sp';injection Sp' as<-.
set(mem:=load_table(memory s)ev 24)in*;set(len:=load_table(memory s)ev 32)in*.
assert(Sum:w2n(mem+offset)%w=w2n mem+w2n offset)by(rewrite<-(n2w_w2n offset)at 1;apply Yq;pose proof(w2n_lt top);lia).
eapply(Ye2H origin s t ev rec(mem+offset)%w addr rhs Fr Gap Live Buf At);[rewrite Sum;lia|exact Run].
Qed.
End Qard.
Module Qare.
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
Import QT.
Open Scope N_scope.
Import QZ Qap Qa2 Qpy Qa7 QaZ QJ QaM.
Import alignment.
Import Qar Qaa QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qat Qa9.
Import Qab QMs QaM QKr QCO Q1c Qa7 QaG Qby QaeI QdE QdJ.
Theorem Ye2K {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:YH ev ->YZ t -> (forall k,List.In k expansion_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->expansion_memory s t ev ->Ygl s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->Ygl t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Fr(h&fp&top& (Hp&Fp&Top) &_&_&Start&Order&Roof&_)Keys D Byte(Heap&High) ((Ev&Cur&Empty&Stack) &G).
assert(Field:forall off,List.In off[8;16;168;176;232] ->Yl t ev off=Yl s ev off).
{ intros off I;unfold Yl;apply High;[destruct Fr as(_&Fit&_);change(w2n ev+280<=2965299200)in Fit;rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia| |];intro E;apply Qa7.YdI in E;change(dimword 64)with 18446744073709551616 in*;cbn in I;intuition lia. }
split.
- split;[unfold YF;rewrite Keys by(cbn;auto 9);exact Ev|split;[rewrite Keys by(cbn;auto 9);exact Cur|split;[destruct Empty as(v&Ve);exists v;rewrite Keys by(cbn;auto 9);exact Ve|]]].
destruct Stack as(base&height&cap&old&sp&B&S&C&Le&Cap&Place&Bound&OldTop&_&_&_&Upper).
rewrite Keys in Top by(cbn;auto 9);rewrite OldTop in Top;injection Top as<-.
exists base,height,cap,fp,sp;rewrite !Field by(cbn;auto 6);split;[exact B|split;[exact S|split;[exact C|]]].
repeat first[assumption|split|rewrite Keys by(cbn;auto 9)].
- apply(YAQ s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G);try assumption.
+intros k In;apply Keys;cbn in In|-*;tauto.
+intros off I;apply Field;cbn;intuition congruence.
Qed.
End Qare.
Module Qarf.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QaeI Qre QQ QaK Qam Qap QaB.
Import string.
Import mlstring.
Open Scope N_scope.
Import Ast.
Import asm.
Import QaeJ QU QT Qa1 Qbg QZ Qbr Qc9 Qjf QmU QaBF Qi9.
Local Opaque evaluate.
Import Q4R QaeI QaG Qaa.
Lemma Ye2L {F}(s t:state 64 F)dst len base size newlen rv ev:mapped s ->YH ev ->YF s ev ->eval s dst=Some(ValWord base) ->eval s len=Some(ValWord(n2w size)) ->scratchStart<=w2n base ->w2n base+size<=w2n ev ->Ya s(strlit "nlen")newlen ->evaluate(YdFq dst len,s)=(Some(panSem.Return rv),t) ->expansion_memory s t ev.
Proof.
intros M Fr Ev D N Low High New Run.
destruct(YaG(YHF dst len)_ _ _ _ eq_refl Run)as(u&Clear&Rest).
destruct(YaG(panLang.Store(YfP(strlit "ev")32) (Var Local(strlit "nlen")))_ _ _ _ eq_refl Rest)as(v&Store&End).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(YRw s u dst len base size(proj1 M)D N ltac:(change(size+32<18446744073709551616);lia)ltac:(pose proof(w2n_lt ev);lia)Clear)as(Loc&G&W).
assert(V:eval u(Var Local(strlit "nlen"))=Some(ValWord newlen))by(change(Ya u(strlit "nlen")newlen);unfold Ya in*;now rewrite Loc).
assert(Eu:YF u ev)by(unfold YF;now rewrite G).
destruct(YbT u v _ _ _ _(YdQ u _ ev 32 Eu)V Store)as(_&_&Keep).
assert(Final:memory t=memory v)by(rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity).
split.
- intros x X;rewrite Final,Keep;[apply W;left;lia|intro Eq;subst x;rewrite Yq in X by(change(dimword 64)with 18446744073709551616;lia);pose proof(proj1 Fr);lia].
- intros x X N32 N40;rewrite Final,Keep by exact N32;apply W;right;lia.
Qed.
Theorem Ye2M {F}(s t:state 64 F)ev(base len cap size:N)rv:mapped s ->YH ev ->YF s ev ->Yl s ev 24=Word(n2w base) ->Yl s ev 32=Word(n2w len) ->Yl s ev 40=Word(n2w cap) ->Ya s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->scratchStart<=base ->len+size<=cap ->base+cap<=w2n ev ->evaluate(Ydm,s)=(Some(panSem.Return rv),t) ->expansion_memory s t ev.
Proof.
intros M Fr Ev Base Len Cap Size NZ Floor Enough Limit Run.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64)then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,YbZd in Run by(rewrite YYX by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1&u1&R1&B1& ->).
rewrite(Yfl s ev 32 _ Ev(Ycr s ev 32 M Fr ltac:(lia)eq_refl)Len)in R1;injection R1 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2&u2&R2&B2& ->).
change(eval s(Yhb 40)=Some v2)in R2.
rewrite(Yfl s ev 40 _ Ev(Ycr s ev 40 M Fr ltac:(lia)eq_refl)Cap)in R2;injection R2 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3&u3&R3&B3& ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:Ya cstate(strlit "len")(n2w len))by(apply Yat;[discriminate|apply YaS]).
assert(CS:Ya cstate(strlit "expand_by")(n2w size))by(apply Yat;[discriminate|apply Yat;[discriminate|exact Size]]).
change(eval cstate(Y9n "len" "expand_by")=Some v3)in R3.
rewrite(Y4R _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as<-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:Ya entry(strlit "len")(n2w len))by(apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]]).
assert(C:Ya entry(strlit "cap")(n2w cap))by(apply Yat;[discriminate|apply YaS]).
assert(New:Ya entry(strlit "nlen")(n2w(len+size)))by apply YaS.
assert(Sz:Ya entry(strlit "expand_by")(n2w size))by(repeat(apply Yat;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 0))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if((n2w cap:word 64) <+n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));rewrite(@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_<? _)eqn:H;[apply N.ltb_lt in H;lia|reflexivity]. }
unfold capacity_body in B3;rewrite YbZd in B3 by(rewrite YYX by exact Test;rewrite evaluate_eqn;reflexivity).
assert(A:eval entry clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(Yfl entry ev 24 _ Ev(Ycr s ev 24 M Fr ltac:(lia)eq_refl)Base)as Slot.
remember(Yhb 24)as expr in Slot|-;unfold clear_address;fold expr||idtac;rewrite<-Heqexpr;cbn[eval extra.OPT_MMAP];rewrite Slot,L.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
pose proof(Ye2L entry u3 clear_address expand_quantity(n2w(base+len))size(n2w(len+size))rv ev M Fr Ev A Sz ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)New B3)as Pu.
exact Pu.
Qed.
End Qarf.
Module Qarg.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QaeI Qre QQ QaO QaK Qam Qap Qar Qaj QaB.
Import string.
Import mlstring.
Open Scope N_scope.
Import Ast.
Import asm.
Import QU QT Qa1 Qbg QZ Qbr Qc9 Qjf QmU QaBF Qi9.
Local Opaque evaluate.
Import QakI Q4R QaZ Qre Qka QakK QakN Qarf QaG Qaa.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QaeI Qre QQ QaO QaK Qam Qap Qar Qaj QaB.
Import string.
Import mlstring.
Import Ast.
Import asm.
Import QU QT Qa1 Qbg QZ Qbr Qc9 Qjf QmU QaBF Qi9 QakI Q4R QaZ Qre Qka Qaa QakK QaC.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QaeI Qre QQ QaO QaK Qam Qap Qar Qaj QaB.
Import string.
Import mlstring.
Import Ast.
Import asm.
Import QU QT Qa1 Qbg QZ Qbr Qc9 Qjf QmU QaBF Qi9 Q4R QakN QaG.
Lemma Ye2N {F}(s t:state 64 F)ev(fp sp base cap nc:word 64):mapped s ->YH ev ->YF s ev ->YZ s ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->w2n cap<=w2n nc ->Yl s ev 24=Word base ->Ya s(strlit "cap")cap ->Ya s(strlit "ncap")nc ->evaluate(reserve_and_clear,s)=(None,t) ->expansion_memory s t ev/\YF t ev/\locals t=locals s/\Yl t ev 24=Word base/\w2n base+w2n nc<=w2n ev.
Proof.
intros M Fr Active Arena Fp Sp Ord Below Floor Covered Grow Base Cap New Run.
destruct(Ya5 _ _ _ _ Run)as(u&Alloc&Rest);destruct(Ya5 _ _ _ _ Rest)as(v&Clear&Store).
destruct(Yddc s u _ fp sp(nc-cap)%w(proj1 M)Arena Fp Sp Ord(eval_capacity_delta s cap nc Cap New)Alloc)as(Room&Au&Lu&Mu&ptr&Gu).
pose proof(w2n_lt ev)as Fit;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite word_sub_w2n in Room by(apply WORD_LS;exact Grow).
assert(Keys:forall k,List.In k expansion_global_keys ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k I;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst k;cbn in I;intuition discriminate|reflexivity]. }
assert(Ev:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;auto 9);exact Active).
assert(Cu:Ya u(strlit "cap")cap)by(unfold Ya;now rewrite Lu).
assert(Nu:Ya u(strlit "ncap")nc)by(unfold Ya;now rewrite Lu).
pose proof(YI _ _ _ _ Alloc M)as Mapped.
assert(D:eval u slack_start=Some(ValWord(base+cap)%w)).
{ assert(Slot:eval u(Yhb 24)=Some(ValWord base)).
{ apply(Yfl u ev);[exact Ev|apply(Ycr u ev 24 Mapped Fr ltac:(lia)eq_refl)|unfold Yl;rewrite Mu;exact Base]. }
unfold slack_start;remember(Yhb 24)as expr in Slot|- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Cu.
change(Some(ValWord(base+(cap+n2w 0))%w)=Some(ValWord(base+cap)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
set(amount:=w2n(nc-cap)%w).
assert(Count:eval u capacity_delta=Some(ValWord(n2w amount)))by(unfold amount;rewrite n2w_w2n;exact(eval_capacity_delta u cap nc Cu Nu)).
assert(Bytes:amount=w2n nc-w2n cap)by(unfold amount;rewrite word_sub_w2n by(apply WORD_LS;exact Grow);reflexivity).
assert(Start:w2n(base+cap)%w=w2n base+w2n cap)by(unfold word_add;rewrite w2n_n2w,N.mod_small by lia;reflexivity).
destruct(YRw u v slack_start capacity_delta(base+cap)%w amount(proj1 Mapped)D Count ltac:(change(amount+32<18446744073709551616);lia)ltac:(lia)Clear)as(Lv&Gv&W).
pose proof(proj1(Ybr _ _ _ _ Store))as Lt;pose proof(proj2(Ybr _ _ _ _ Store))as Gt.
assert(Addr:eval v(YfP(strlit "ev")40)=Some(ValWord(ev+n2w 40)%w))by(apply YdQ;now rewrite Gv).
assert(Nv:eval v(Var Local(strlit "ncap"))=Some(ValWord nc))by(change(Ya v(strlit "ncap")nc);unfold Ya;now rewrite Lv).
pose proof(proj2(proj2(YbT _ _ _ _ _ _ Addr Nv Store)))as Wt.
assert(At:YZ t).
{ destruct Au as(h&f&top&Ptr&Good);exists h,f,top;split;[unfold YaH;rewrite Gt,Gv;exact Ptr|exact Good]. }
assert(High:forall a,w2n ev<=w2n a ->a<>(ev+n2w 40)%w ->memory t a=memory s a).
{ intros a H Diff;rewrite Wt by exact Diff;rewrite W by(right;lia);now rewrite Mu. }
split;[split|split;[unfold YF;now rewrite Gt,Gv|split;[congruence|split;[|lia]]]].
- intros a H;rewrite Wt by(apply Yrv;try exact Fr;lia);rewrite W by(left;lia);now rewrite Mu.
- intros a H _ Dif;exact(High a H Dif).
- unfold Yl;rewrite High;[exact Base|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|intro E;apply(proj1(Qa7.YdI ev 24 40 eq_refl eq_refl))in E;discriminate E].
Qed.
Theorem Ye2O {F}(s t:state 64 F)ev(fp sp base cap newlen:word 64):mapped s ->YH ev ->YF s ev ->YZ s ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->w2n cap<=w2n newlen ->w2n newlen+1024<dimword 64 ->Yl s ev 24=Word base ->Ya s(strlit "cap")cap ->Ya s(strlit "nlen")newlen ->evaluate(growth_arm,s)=(None,t) ->expansion_memory s t ev/\YF t ev/\Yl t ev 24=Word base/\w2n base+w2n newlen<=w2n ev/\ (forall k w,k<>cap_name ->Ya s k w ->Ya t k w).
Proof.
intros M Fr Active Arena Fp Sp Ord Below Floor Covered Increase Safe Base Cap New Run.
change(evaluate(Dec cap_name One initial_capacity(Seq growth_choice reserve_and_clear),s)=(None,t))in Run.
destruct(Yd3 _ _ _ _ _ _ Run)as(v&u&Calc&Body& ->).
rewrite(doubled_capacity s cap Cap)in Calc;injection Calc as<-.
set(d:=(cap*n2w 2)%w);set(en:=set_var cap_name(ValWord d)s).
change(evaluate(Seq growth_choice reserve_and_clear,en)=(None,u))in Body.
destruct(Ya5 _ _ _ _ Body)as(mid&Choose&Rest).
assert(L:Ya en(strlit "nlen")newlen)by(apply Yat;[discriminate|exact New]).
pose proof(capacity_choice_run en mid d newlen(YaS _ _ _)L Choose)as Eq;subst mid.
set(after:=choice_state en d newlen)in*;set(nc:=proposed_capacity d newlen).
assert(Cover:w2n newlen<=w2n nc)by apply(proposed_room _ _ Safe).
assert(Keep:forall k w,k<>cap_name ->Ya s k w ->Ya after k w).
{ intros k w Dif H;unfold after,choice_state;destruct(_<? _);repeat(apply Yat;[congruence|]);exact H. }
assert(Nc:Ya after cap_name nc)by(unfold after,choice_state,nc,proposed_capacity;destruct(_<? _);apply YaS).
assert(Ca:Ya after(strlit "cap")cap)by(apply Keep;[discriminate|exact Cap]).
assert(Same:Yx after=Yx s)by(unfold after,choice_state;destruct(_<? _);reflexivity).
assert(Dom:memaddrs after=memaddrs s)by(unfold after,choice_state;destruct(_<? _);reflexivity).
assert(Endian:be after=be s)by(unfold after,choice_state;destruct(_<? _);reflexivity).
assert(Ma:mapped after)by(unfold after,choice_state;destruct(_<? _);exact M).
assert(Aa:YZ after)by(unfold after,choice_state;destruct(_<? _);exact Arena).
assert(Gl:globals after=globals s)by exact(f_equal snd Same).
assert(Ba:Yl after ev 24=Word base)by(unfold Yl;rewrite(f_equal fst Same:memory after=memory s);exact Base).
destruct(Ye2N after u ev fp sp base cap nc Ma Fr ltac:(unfold YF;rewrite Gl;exact Active)Aa ltac:(now rewrite Gl)ltac:(now rewrite Gl)Ord Below Floor Covered ltac:(lia)Ba Ca Nc Rest)as(Pu&ActiveU&Lu&Bu&Room).
split;[|split;[exact ActiveU|]].
{ change(expansion_memory s u ev);unfold expansion_memory in*;rewrite<-(f_equal fst Same:memory after=memory s);exact Pu. }
split;[exact Bu|split;[lia|]].
intros k w Dif H;apply YcJ;[congruence|unfold Ya;rewrite Lu;apply Keep;assumption].
Qed.
Theorem Ye2P {F}(s t:state 64 F)ev(base len cap size:N)(fp sp:word 64)rv:mapped s ->YH ev ->YF s ev ->YZ s ->Yl s ev 24=Word(n2w base) ->Yl s ev 32=Word(n2w len) ->Yl s ev 40=Word(n2w cap) ->Ya s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=base ->base+cap<=w2n fp ->cap<len+size ->len+size+1024<dimword 64 ->evaluate(Ydm,s)=(Some(panSem.Return rv),t) ->expansion_memory s t ev.
Proof.
intros M Fr Ev Arena Base Len Cap Size NZ Fp Sp Ord Below Floor Limit Growing Safe Run.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64)then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,YbZd in Run by(rewrite YYX by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1&u1&R1&B1& ->).
rewrite(Yfl s ev 32 _ Ev(Ycr s ev 32 M Fr ltac:(lia)eq_refl)Len)in R1;injection R1 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2&u2&R2&B2& ->).
change(eval s(Yhb 40)=Some v2)in R2.
rewrite(Yfl s ev 40 _ Ev(Ycr s ev 40 M Fr ltac:(lia)eq_refl)Cap)in R2;injection R2 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3&u3&R3&B3& ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:Ya cstate(strlit "len")(n2w len))by(apply Yat;[discriminate|apply YaS]).
assert(CS:Ya cstate(strlit "expand_by")(n2w size))by(apply Yat;[discriminate|apply Yat;[discriminate|exact Size]]).
change(eval cstate(Y9n "len" "expand_by")=Some v3)in R3.
rewrite(Y4R _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as<-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:Ya entry(strlit "len")(n2w len))by(apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]]).
assert(C:Ya entry(strlit "cap")(n2w cap))by(apply Yat;[discriminate|apply YaS]).
assert(New:Ya entry(strlit "nlen")(n2w(len+size)))by apply YaS.
assert(Sz:Ya entry(strlit "expand_by")(n2w size))by(repeat(apply Yat;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 1))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if((n2w cap:word 64) <+n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 1:word 64)));rewrite(@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_<? _)eqn:H;[reflexivity|apply N.ltb_ge in H;lia]. }
unfold capacity_body in B3.
destruct(YaG(If expansion_cond growth_arm panLang.Skip)_ _ _ _ eq_refl B3)as(mid&Branch&Tail).
rewrite(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite Test in Branch.
change(bool_decide(n2w 1=n2w 0:>word 64))with false in Branch;cbn iota in Branch.
destruct(Ye2O entry mid ev fp sp(n2w base)(n2w cap)(n2w(len+size))M Fr Ev Arena Fp Sp Ord Below ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)Base C New Branch)as(Pm&ActiveM&Bm&Room&Keep).
rewrite !w2n_n2w,!N.mod_small in Room by lia.
assert(Mm:mapped mid)by exact(YI _ _ _ _ Branch(M:mapped entry)).
assert(Lm:Ya mid(strlit "len")(n2w len))by(apply Keep;[discriminate|exact L]).
assert(A:eval mid clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(Yfl mid ev 24 _ ActiveM(Ycr mid ev 24 Mm Fr ltac:(lia)eq_refl)Bm)as Slot.
unfold clear_address;remember(Yhb 24)as expr in Slot|- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Lm.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
pose proof(Ye2L mid u3 clear_address expand_quantity(n2w(base+len))size(n2w(len+size))rv ev Mm Fr ActiveM A(Keep(strlit "expand_by")(n2w size)ltac:(discriminate)Sz)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) (Keep(strlit "nlen")(n2w(len+size))ltac:(discriminate)New)Tail)as Pu.
change(expansion_memory entry u3 ev);destruct Pm as(Lo&Hi),Pu as(Lo' &Hi');split.
- intros x X;rewrite Lo' by exact X;exact(Lo x X).
- intros x X N32 N40;rewrite Hi' by assumption;exact(Hi x X N32 N40).
Qed.
End Qarg.
Module Qarh.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QaeI Qre QQ QaO QaK Qam Qap Qar Qaj QaB.
Import string.
Import mlstring.
Import Ast.
Import asm.
Import QU QT Qa1 Qbg Qbr Qc9 Qjf QmU QaBF Qi9 QN QakI QaZ Qre QakJ Qad QakK QaC.
Import Qbv QZ Q4R QakN QakM QbD QakL QakP QaG Qarg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Ye2Q {F}(s t:state 64 F)ev(fp sp base cap nc:word 64):mapped s ->YH ev ->YF s ev ->YZ s ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->w2n cap<=w2n nc ->Yl s ev 24=Word base ->Ya s(strlit "cap")cap ->Ya s(strlit "ncap")nc ->evaluate(reserve_and_clear,s)=(None,t) ->Yddf t ev base nc.
Proof.
intros M Fr Ev0 Arena Fp Sp Ord Below Floor Covered Grow Base Cap New Run.
pose proof(Ye2N s t ev fp sp base cap nc M Fr Ev0 Arena Fp Sp Ord Below Floor Covered Grow Base Cap New Run)as(_&_&_&Bt&_).
destruct(Ya5 _ _ _ _ Run)as(u&Alloc&Rest);destruct(Ya5 _ _ _ _ Rest)as(v&Clear&Store).
destruct(Yddc s u _ fp sp(nc-cap)%w(proj1 M)Arena Fp Sp Ord(eval_capacity_delta s cap nc Cap New)Alloc)as(Room&Au&Lu&Mu&ptr&Gu).
pose proof(w2n_lt ev)as Fit;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite word_sub_w2n in Room by(apply WORD_LS;exact Grow).
assert(Keys:forall k,List.In k expansion_global_keys ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k I;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst k;cbn in I;intuition discriminate|reflexivity]. }
assert(Ev:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;auto 9);exact Ev0).
assert(Cu:Ya u(strlit "cap")cap)by(unfold Ya;now rewrite Lu).
assert(Nu:Ya u(strlit "ncap")nc)by(unfold Ya;now rewrite Lu).
pose proof(YI _ _ _ _ Alloc M)as Mapped.
assert(D:eval u slack_start=Some(ValWord(base+cap)%w)).
{ assert(Slot:eval u(Yhb 24)=Some(ValWord base)).
{ apply(Yfl u ev);[exact Ev|apply(Ycr u ev 24 Mapped Fr ltac:(lia)eq_refl)|unfold Yl;rewrite Mu;exact Base]. }
unfold slack_start;remember(Yhb 24)as expr in Slot|- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Cu.
change(Some(ValWord(base+(cap+n2w 0))%w)=Some(ValWord(base+cap)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
set(amount:=w2n(nc-cap)%w).
assert(Count:eval u capacity_delta=Some(ValWord(n2w amount)))by(unfold amount;rewrite n2w_w2n;exact(eval_capacity_delta u cap nc Cu Nu)).
assert(Bytes:amount=w2n nc-w2n cap)by(unfold amount;rewrite word_sub_w2n by(apply WORD_LS;exact Grow);reflexivity).
assert(Start:w2n(base+cap)%w=w2n base+w2n cap)by(unfold word_add;rewrite w2n_n2w,N.mod_small by lia;reflexivity).
destruct(YRw u v slack_start capacity_delta(base+cap)%w amount(proj1 Mapped)D Count ltac:(change(amount+32<18446744073709551616);lia)ltac:(lia)Clear)as(Lv&Gv&W).
pose proof(proj1(Ybr _ _ _ _ Store))as Lt;pose proof(proj2(Ybr _ _ _ _ Store))as Gt.
assert(Addr:eval v(YfP(strlit "ev")40)=Some(ValWord(ev+n2w 40)%w))by(apply YdQ;now rewrite Gv).
assert(Nv:eval v(Var Local(strlit "ncap"))=Some(ValWord nc))by(change(Ya v(strlit "ncap")nc);unfold Ya;now rewrite Lv).
assert(SP:w2n sp<=scratchEnd)by(change scratchEnd with 2965299200;lia).
destruct(Yddd s u _ fp sp(nc-cap)%w(proj1 M)SP Fp Sp Ord(eval_capacity_delta s cap nc Cap New)Alloc)as(Gp&FitQ).
exists nc,(Yac fp(nc-cap)%w);split;[exact Bt|split;[exact(proj1(proj2(YbT _ _ _ _ _ _ Addr Nv Store)))|]].
split;[rewrite Gt,Gv,Gp,FLOOKUP_UPDATE;reflexivity|];rewrite word_sub_w2n in FitQ by(apply WORD_LS;exact Grow);repeat split;lia.
Qed.
Theorem Ye2R {F}(s t:state 64 F)ev(fp sp base cap newlen:word 64):mapped s ->YH ev ->YF s ev ->YZ s ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->w2n cap<=w2n newlen ->w2n newlen+1024<dimword 64 ->Yl s ev 24=Word base ->Ya s(strlit "cap")cap ->Ya s(strlit "nlen")newlen ->evaluate(growth_arm,s)=(None,t) ->Yddf t ev base newlen.
Proof.
intros M Fr Ev0 Arena Fp Sp Ord Below Floor Covered Increase Safe Base Cap New Run.
change(evaluate(Dec cap_name One initial_capacity(Seq growth_choice reserve_and_clear),s)=(None,t))in Run.
destruct(Yd3 _ _ _ _ _ _ Run)as(v&u&Calc&Body& ->).
rewrite(doubled_capacity s cap Cap)in Calc;injection Calc as<-.
set(d:=(cap*n2w 2)%w);set(en:=set_var cap_name(ValWord d)s).
change(evaluate(Seq growth_choice reserve_and_clear,en)=(None,u))in Body.
destruct(Ya5 _ _ _ _ Body)as(mid&Choose&Rest).
assert(L:Ya en(strlit "nlen")newlen)by(apply Yat;[discriminate|exact New]).
pose proof(capacity_choice_run en mid d newlen(YaS _ _ _)L Choose)as Eq;subst mid.
set(after:=choice_state en d newlen)in*;set(nc:=proposed_capacity d newlen).
assert(Cover:w2n newlen<=w2n nc)by apply(proposed_room _ _ Safe).
assert(Keep:forall k w,k<>cap_name ->Ya s k w ->Ya after k w).
{ intros k w Dif H;unfold after,choice_state;destruct(_<? _);repeat(apply Yat;[congruence|]);exact H. }
assert(Nc:Ya after cap_name nc)by(unfold after,choice_state,nc,proposed_capacity;destruct(_<? _);apply YaS).
assert(Ca:Ya after(strlit "cap")cap)by(apply Keep;[discriminate|exact Cap]).
assert(Same:Yx after=Yx s)by(unfold after,choice_state;destruct(_<? _);reflexivity).
assert(Dom:memaddrs after=memaddrs s)by(unfold after,choice_state;destruct(_<? _);reflexivity).
assert(Endian:be after=be s)by(unfold after,choice_state;destruct(_<? _);reflexivity).
assert(Ma:mapped after)by(unfold after,choice_state;destruct(_<? _);exact M).
assert(Aa:YZ after)by(unfold after,choice_state;destruct(_<? _);exact Arena).
assert(Gl:globals after=globals s)by exact(f_equal snd Same).
assert(Ba:Yl after ev 24=Word base)by(unfold Yl;rewrite(f_equal fst Same:memory after=memory s);exact Base).
destruct(Ye2Q after u ev fp sp base cap nc Ma Fr ltac:(unfold YF;rewrite Gl;exact Ev0)Aa ltac:(now rewrite Gl)ltac:(now rewrite Gl)Ord Below Floor Covered ltac:(lia)Ba Ca Nc Rest)as(c&f&Bc&Cc&PtrFinal&Low&Le&Fits).
exists c,f;repeat split;try assumption;lia.
Qed.
Theorem Ye2S {F}(s t:state 64 F)ev(base len cap size:N)rv:mapped s ->YH ev ->YF s ev ->YZ s ->Yl s ev 24=Word(n2w base) ->Yl s ev 32=Word(n2w len) ->Yl s ev 40=Word(n2w cap) ->Ya s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->scratchStart<=base ->len+size<=cap ->base+cap<=w2n ev ->evaluate(Ydm,s)=(Some(panSem.Return rv),t) ->Yad s ev ->Yad t ev.
Proof.
intros M Fr Ev0 Arena Base Len Cap Size NZ Floor Enough Limit Run Buf.
pose proof Ev0 as Ev.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64)then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,YbZd in Run by(rewrite YYX by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1&u1&R1&B1& ->).
rewrite(Yfl s ev 32 _ Ev(Ycr s ev 32 M Fr ltac:(lia)eq_refl)Len)in R1;injection R1 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2&u2&R2&B2& ->).
change(eval s(Yhb 40)=Some v2)in R2.
rewrite(Yfl s ev 40 _ Ev(Ycr s ev 40 M Fr ltac:(lia)eq_refl)Cap)in R2;injection R2 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3&u3&R3&B3& ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:Ya cstate(strlit "len")(n2w len))by(apply Yat;[discriminate|apply YaS]).
assert(CS:Ya cstate(strlit "expand_by")(n2w size))by(apply Yat;[discriminate|apply Yat;[discriminate|exact Size]]).
change(eval cstate(Y9n "len" "expand_by")=Some v3)in R3.
rewrite(Y4R _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as<-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:Ya entry(strlit "len")(n2w len))by(apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]]).
assert(C:Ya entry(strlit "cap")(n2w cap))by(apply Yat;[discriminate|apply YaS]).
assert(New:Ya entry(strlit "nlen")(n2w(len+size)))by apply YaS.
assert(Sz:Ya entry(strlit "expand_by")(n2w size))by(repeat(apply Yat;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 0))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if((n2w cap:word 64) <+n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));rewrite(@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_<? _)eqn:H;[apply N.ltb_lt in H;lia|reflexivity]. }
unfold capacity_body in B3;rewrite YbZd in B3 by(rewrite YYX by exact Test;rewrite evaluate_eqn;reflexivity).
assert(A:eval entry clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(Yfl entry ev 24 _ Ev(Ycr s ev 24 M Fr ltac:(lia)eq_refl)Base)as Slot.
remember(Yhb 24)as expr in Slot|-;unfold clear_address;fold expr||idtac;rewrite<-Heqexpr;cbn[eval extra.OPT_MMAP];rewrite Slot,L.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
assert(R:Yddf entry ev(n2w base) (n2w(len+size))).
{ destruct Buf as(f&Fp&_&_&EndCap);exists(n2w cap),f;split;[exact Base|split;[exact Cap|split;[exact Fp|]]].
unfold load_table in EndCap;unfold Yl in Base,Cap;rewrite Base,Cap in EndCap;cbn[theWord]in EndCap;rewrite !w2n_n2w,!N.mod_small in EndCap|- *by lia;repeat split;try assumption;repeat rewrite w2n_n2w,N.mod_small by lia;lia. }
change(Yad u3 ev);exact(Yddh entry u3 clear_address expand_quantity(n2w(base+len))size(n2w base)(n2w(len+size))rv ev M Fr Ev A Sz ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)New R B3).
Qed.
Theorem Ye2T {F}(s t:state 64 F)ev(base len cap size:N)(fp sp:word 64)rv:mapped s ->YH ev ->YF s ev ->YZ s ->Yl s ev 24=Word(n2w base) ->Yl s ev 32=Word(n2w len) ->Yl s ev 40=Word(n2w cap) ->Ya s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=base ->base+cap<=w2n fp ->cap<len+size ->len+size+1024<dimword 64 ->evaluate(Ydm,s)=(Some(panSem.Return rv),t) ->Yad s ev ->Yad t ev.
Proof.
intros M Fr Ev0 Arena Base Len Cap Size NZ Fp Sp Ord Below Floor Limit Growing Safe Run Buf.
pose proof Ev0 as Ev.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64)then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,YbZd in Run by(rewrite YYX by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1&u1&R1&B1& ->).
rewrite(Yfl s ev 32 _ Ev(Ycr s ev 32 M Fr ltac:(lia)eq_refl)Len)in R1;injection R1 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2&u2&R2&B2& ->).
change(eval s(Yhb 40)=Some v2)in R2.
rewrite(Yfl s ev 40 _ Ev(Ycr s ev 40 M Fr ltac:(lia)eq_refl)Cap)in R2;injection R2 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3&u3&R3&B3& ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:Ya cstate(strlit "len")(n2w len))by(apply Yat;[discriminate|apply YaS]).
assert(CS:Ya cstate(strlit "expand_by")(n2w size))by(apply Yat;[discriminate|apply Yat;[discriminate|exact Size]]).
change(eval cstate(Y9n "len" "expand_by")=Some v3)in R3.
rewrite(Y4R _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as<-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:Ya entry(strlit "len")(n2w len))by(apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]]).
assert(C:Ya entry(strlit "cap")(n2w cap))by(apply Yat;[discriminate|apply YaS]).
assert(New:Ya entry(strlit "nlen")(n2w(len+size)))by apply YaS.
assert(Sz:Ya entry(strlit "expand_by")(n2w size))by(repeat(apply Yat;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 1))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if((n2w cap:word 64) <+n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 1:word 64)));rewrite(@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_<? _)eqn:H;[reflexivity|apply N.ltb_ge in H;lia]. }
unfold capacity_body in B3.
destruct(YaG(If expansion_cond growth_arm panLang.Skip)_ _ _ _ eq_refl B3)as(mid&Branch&Tail).
rewrite(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite Test in Branch.
change(bool_decide(n2w 1=n2w 0:>word 64))with false in Branch;cbn iota in Branch.
destruct(Ye2O entry mid ev fp sp(n2w base)(n2w cap)(n2w(len+size))M Fr Ev0 Arena Fp Sp Ord Below ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)Base C New Branch)as(_&ActiveM&Bm&Room&Keep).
rewrite !w2n_n2w,!N.mod_small in Room by lia.
assert(Mm:mapped mid)by exact(YI _ _ _ _ Branch(M:mapped entry)).
assert(Lm:Ya mid(strlit "len")(n2w len))by(apply Keep;[discriminate|exact L]).
assert(A:eval mid clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(Yfl mid ev 24 _ ActiveM(Ycr mid ev 24 Mm Fr ltac:(lia)eq_refl)Bm)as Slot.
unfold clear_address;remember(Yhb 24)as expr in Slot|- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Lm.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
pose proof(Ye2R entry mid ev fp sp(n2w base)(n2w cap)(n2w(len+size))M Fr Ev0 Arena Fp Sp Ord Below ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)Base C New Branch)as Reservation.
change(Yad u3 ev).
exact(Yddh mid u3 clear_address expand_quantity(n2w(base+len))size(n2w base) (n2w(len+size))rv ev Mm Fr ActiveM A(Keep(strlit "expand_by")(n2w size)ltac:(discriminate)Sz)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) (Keep(strlit "nlen")(n2w(len+size))ltac:(discriminate)New)Reservation Tail).
Qed.
End Qarh.
Module Qari.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import QQ Qap QaG Qar QbD QN QT QU QdU Qarh Qi9 QZ Qco Qbv Qaj Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Ye2U {F}(s t:state 64 F)r:Ya s(strlit "expand_by")(n2w 0) ->evaluate(Yh guestFn_extend_memory,s)=(r,t) ->Yj t=Yj s.
Proof.
intros Zero Run;rewrite evaluate_eqn in Run;cbn[Yh guestFn_extend_memory body evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body eval]in Run.
unfold Ya in Zero;rewrite Zero in Run;change(word_cmp Equal(n2w 0)(n2w 0:word 64))with true in Run;cbn[ValWord]in Run.
change(bool_decide(n2w 1=n2w 0:>word 64))with false in Run;cbn iota in Run.
rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as<- <-;reflexivity.
Qed.
Theorem Ye2V {F}(v out:state 64 F)ev amount rv fp sp:mapped v ->YH ev ->YF v ev ->YZ v ->FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->Yad v ev ->Ya v(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Ydm,v)=(Some(panSem.Return rv),out) ->Yad out ev.
Proof.
intros Mv Ev Active Arena Fp Sp Ord Below Buf Sz Small Expand.
destruct(classic(amount=n2w 0))as[->|Nonzero].
- apply(Yem v out ev);[|exact Buf].
pose proof(Ye2U v out _ Sz Expand)as E;change(Yx(Yj out)=Yx(Yj v));now rewrite E.
- pose proof Buf as(f&Fp' &Floor&Length&Cap);rewrite Fp in Fp';injection Fp' as<-.
pose proof(proj1(proj2 Ev))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Safe:w2n(load_table(memory v)ev 32)+w2n amount+1024<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
set(base:=load_table(memory v)ev 24)in*;set(len:=load_table(memory v)ev 32)in*;set(cap:=load_table(memory v)ev 40)in*.
assert(B:Yl v ev 24=Word(n2w(w2n base)))by(rewrite n2w_w2n;apply Ybx).
assert(L:Yl v ev 32=Word(n2w(w2n len)))by(rewrite n2w_w2n;apply Ybx).
assert(C:Yl v ev 40=Word(n2w(w2n cap)))by(rewrite n2w_w2n;apply Ybx).
assert(Sz':Ya v(strlit "expand_by")(n2w(w2n amount)))by(now rewrite n2w_w2n).
assert(NZ:n2w(w2n amount)<>(n2w 0:word 64))by(now rewrite n2w_w2n).
destruct(N.le_gt_cases(w2n len+w2n amount)(w2n cap))as[Within|Grow].
+exact(Ye2S v out ev(w2n base)(w2n len)(w2n cap)(w2n amount)rv Mv Ev Active Arena B L C Sz' NZ Floor Within ltac:(lia)Expand Buf).
+exact(Ye2T v out ev(w2n base)(w2n len)(w2n cap)(w2n amount)fp sp rv Mv Ev Active Arena B L C Sz' NZ Fp Sp Ord ltac:(lia)Floor Cap Grow Safe Expand Buf).
Qed.
End Qari.
Module Qarj.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qre QQ QaK Qam Qap QaB.
Import string.
Import mlstring.
Import Ast.
Import asm.
Import QU QT Qa1 Qbg Qbr Qc9 Qjf QmU QaBF Qi9 QN Qre.
Import QZ Q4R QakP QaG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qari QJ Qab Qa4 QaN.
Lemma expansion_result_length {F}(s t:state 64 F)ev(len size:N)rv:mapped s ->YH ev ->YF s ev ->Yl s ev 32=Word(n2w len) ->Ya s(strlit "expand_by")(n2w size) ->evaluate(Ydm,s)=(Some(panSem.Return rv),t) ->Yl t ev 32=Word(n2w(len+size)).
Proof.
intros M Fr Ev Len Size Run.
destruct(classic(n2w size=(n2w 0:word 64)))as[Zero|NZ].
{ rewrite Zero in Size;pose proof(Ye2U s t _ Size Run)as Eq.
change(Yl(Yj t)ev 32=Word(n2w(len+size)));rewrite Eq,<-word_add_n2w,Zero,(proj1 WORD_ADD_0);exact Len. }
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64)then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,YbZd in Run by(rewrite YYX by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1&u1&R1&B1& ->).
rewrite(Yfl s ev 32 _ Ev(Ycr s ev 32 M Fr ltac:(lia)eq_refl)Len)in R1;injection R1 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2&u2&R2&B2& ->).
change(eval s(Yhb 40)=Some v2)in R2.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3&u3&R3&B3& ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:Ya cstate(strlit "len")(n2w len))by(apply Yat;[discriminate|apply YaS]).
assert(CS:Ya cstate(strlit "expand_by")(n2w size))by(apply Yat;[discriminate|apply Yat;[discriminate|exact Size]]).
change(eval cstate(Y9n "len" "expand_by")=Some v3)in R3.
rewrite(Y4R _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as<-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:Ya entry(strlit "len")(n2w len))by(apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]]).
assert(New:Ya entry(strlit "nlen")(n2w(len+size)))by apply YaS.
unfold capacity_body in B3.
destruct(YaG(If expansion_cond growth_arm panLang.Skip)_ _ _ _ eq_refl B3)as(mid&Grow&Tail).
destruct(YaG(YHF clear_address expand_quantity)_ _ _ _ eq_refl Tail)as(u&Clear&Rest).
destruct(YaG(panLang.Store(YfP(strlit "ev")32)(Var Local(strlit "nlen")))_ _ _ _ eq_refl Rest)as(v&Store&End).
assert(Em:YF mid ev).
{ assert(K:FLOOKUP(globals mid)(strlit "ev")=FLOOKUP(globals entry)(strlit "ev")).
{ refine(YbU(strlit "ev")_(YbM _ 5) (If expansion_cond growth_arm panLang.Skip)_ entry mid None(proj1 M)Grow);vm_compute;reflexivity. }
unfold YF;rewrite K;exact Ev. }
assert(Mm:mapped mid)by exact(YI _ entry _ _ Grow M).
assert(Eu:YF u ev).
{ assert(K:FLOOKUP(globals u)(strlit "ev")=FLOOKUP(globals mid)(strlit "ev")).
{ refine(YbU(strlit "ev")_(YbM _ 5) (YHF clear_address expand_quantity)_ mid u None(proj1 Mm)Clear);vm_compute;reflexivity. }
unfold YF;rewrite K;exact Em. }
assert(Lm:Ya mid(strlit "nlen")(n2w(len+size))).
{ unfold Ya;rewrite(Ybg(strlit "nlen") (If expansion_cond growth_arm panLang.Skip)eq_refl entry mid None Grow Logic.I);exact New. }
assert(Lu:Ya u(strlit "nlen")(n2w(len+size))).
{ unfold Ya;rewrite(Ybg(strlit "nlen") (YHF clear_address expand_quantity)eq_refl mid u None Clear Logic.I);exact Lm. }
destruct(QaK.YbT u v _(Var Local(strlit "nlen"))_ _(YdQ u _ ev 32 Eu)Lu Store)as(_&Val&_).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-.
all:exact Val.
Qed.
End Qarj.
Module Qark.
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
Import QdH Qa1 Qa1S.
Import backend_common.
Import QeM Qax Qwf Qpy QvR.
Local Opaque Yi evaluate.
Import Qwx.
  Lemma Ye2W {F}(s t:state 64 F)x z:code s=Yi ->Ya s(strlit "v")x ->evaluate(Yh guestFn_ceil32,s)=(Some(panSem.Return(ValWord z)),t) ->z<>Ykj ->w2n x<=w2n z/\w2n z mod 32=0/\(w2n x mod 32=0 ->z=x).
Proof.
intros C X Run Fin;destruct(returned_decl _ _ _ _ _ _ _ Run)as(rem&u&Read&Tail&_).
cbn[eval extra.OPT_MMAP]in Read;rewrite X in Read.
change(Some(ValWord(n2w(N.land(w2n x)(N.ones 5))))=Some rem)in Read;rewrite N.land_ones in Read;change(2^5)with 32 in Read;injection Read as<-.
lazymatch type of Tail with evaluate(_,?en)=_=>set(st:=en)in Tail end.
set(r:=w2n x mod 32);assert(R:r<32)by(apply N.mod_lt;discriminate).
assert(V:Ya st(strlit "v")x)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(Rem:Ya st(strlit "r")(n2w r))by reflexivity.
lazymatch type of Tail with evaluate(Seq(If ?g _ _)_,_)=_=>assert(G:eval st g=Some(ValWord(if bool_decide(n2w r=n2w 0:>word 64)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Rem;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Path;destruct(bool_decide _)eqn:Z.
- change(FLOOKUP(locals st)(strlit "v")=Some(ValWord z))in Path;rewrite V in Path;injection Path as<-.
apply bool_decide_spec in Z;apply(f_equal w2n)in Z;rewrite w2n_n2w,N.mod_small in Z by(change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[exact Z|reflexivity]].
- destruct(Ybd _ _ _ _ _ _ _ _ Path)as(vs&pc&ls&sh&val&mid&last&Args&L&Body&End&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite V,Rem in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code st)with(code s)in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
apply Yvs in End;cbn[eval set_var set_locals locals]in End;rewrite FLOOKUP_UPDATE in End;injection End as ->.
lazymatch type of Body with evaluate(_,?en)=_=>destruct(YdGo en mid x((n2w 32)-(n2w r))%w(ValWord z)eq_refl eq_refl Body ltac:(intro Eq;injection Eq as Eq;contradiction))as(w&Eq&Exact)end.
injection Eq as<-;assert(Rw:w2n(n2w r:word 64)=r)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
rewrite word_sub_w2n in Exact by(apply WORD_LS;rewrite Rw;change(r<=32);lia).
rewrite Rw in Exact;change(w2n(n2w 32:word 64))with 32 in Exact.
pose proof(N.div_mod(w2n x)32 ltac:(discriminate))as Parts;fold r in Parts.
assert(Rnz:r<>0).
{ intro R0;assert(T:bool_decide((n2w r:word 64)=n2w 0)=true)by(apply bool_decide_spec;rewrite R0;reflexivity);congruence. }
split;[lia|split;[replace(w2n z)with((w2n x/32+1)*32)by lia;apply N.mod_mul;discriminate|intro Al;unfold r in Rnz;contradiction]].
Qed.
End Qark.
Module Qarl.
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
Import QdH Qa1 Qa1S.
Import backend_common.
Import QeM Qax Qpy QvR Qa5y.
Local Opaque Yi evaluate.
Lemma Ye2X {F}(s t:state 64 F)x z:code s=Yi ->Ya s(strlit "v")x ->evaluate(Yh guestFn_ceil32,s)=(Some(panSem.Return(ValWord z)),t) ->w2n x<=68719476736 ->w2n z<=w2n x+32.
Proof.
intros C X Run Small;destruct(returned_decl _ _ _ _ _ _ _ Run)as(rem&u&Read&Tail&_).
cbn[eval extra.OPT_MMAP]in Read;rewrite X in Read.
change(Some(ValWord(n2w(N.land(w2n x)(N.ones 5))))=Some rem)in Read;rewrite N.land_ones in Read;change(2^5)with 32 in Read;injection Read as<-.
lazymatch type of Tail with evaluate(_,?en)=_=>set(st:=en)in Tail end.
set(r:=w2n x mod 32);assert(R:r<32)by(apply N.mod_lt;discriminate).
assert(V:Ya st(strlit "v")x)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(Rem:Ya st(strlit "r")(n2w r))by reflexivity.
lazymatch type of Tail with evaluate(Seq(If ?g _ _)_,_)=_=>assert(G:eval st g=Some(ValWord(if bool_decide(n2w r=n2w 0:>word 64)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Rem;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Path;destruct(bool_decide _)eqn:Z.
- change(FLOOKUP(locals st)(strlit "v")=Some(ValWord z))in Path;rewrite V in Path;injection Path as<-.
lia.
- destruct(Ybd _ _ _ _ _ _ _ _ Path)as(vs&pc&ls&sh&val&mid&last&Args&L&Body&End&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite V,Rem in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code st)with(code s)in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
apply Yvs in End;cbn[eval set_var set_locals locals]in End;rewrite FLOOKUP_UPDATE in End;injection End as ->.
assert(Rw:w2n(n2w r:word 64)=r)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
assert(Sub:w2n((n2w 32)-(n2w r):word 64)%w=32-r).
{ rewrite word_sub_w2n by(apply WORD_LS;rewrite Rw;change(r<=32);lia);now rewrite Rw. }
assert(Fit:w2n x+w2n((n2w 32)-(n2w r):word 64)%w<dimword 64)by(rewrite Sub;change(dimword 64)with 18446744073709551616;lia).
lazymatch type of Body with evaluate(_,?en)=_=>pose proof(YayU en mid x((n2w 32)-(n2w r))%w(ValWord z)eq_refl eq_refl Fit Body)as Eq end.
injection Eq as ->;unfold word_add;rewrite w2n_n2w,N.mod_small by exact Fit;rewrite Sub;lia.
Qed.
End Qarl.
Module Qarm.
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
Import QdH Qa1S.
Import backend_common.
Import QeM Qwf Qpy QvR.
Local Opaque Yi evaluate.
Import QaeO Qaeb Qaec Qaed.
Lemma Ye2Y {F}(s t:state 64 F)x v:code s=Yi ->Ya s(strlit "size")x ->w2n x mod 32=0 ->w2n x/32<4294967296 ->evaluate(Yh guestFn_memory_gas_cost,s)=(Some(panSem.Return v),t) ->v<>ValWord Ykj.
Proof.
intros C X Al Small Run ->.
destruct(YdHr s t x Ykj C X Run(or_intror(conj Al Small)))as(n&_&Price&N);rewrite(N Al)in Price.
assert(B:w2n x/32<=4294967295)by lia;pose proof(YdHw _ _ B)as Cap.
change(YXp 4294967295)with 36028809887088637 in Cap.
change(w2n Ykj)with 18446744073709551615 in Price;lia.
Qed.
Lemma Ye2Z {F}(s t:state 64 F)before after fee delta:code s=Yi ->Ya s(strlit "before")before ->Ya s(strlit "after")after ->w2n after mod 32=0 ->w2n after/32<4294967296 ->evaluate(YdGm,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->w2n after<=w2n before+w2n delta.
Proof.
intros C B A Al Small Run;destruct(N.lt_ge_cases(w2n before)(w2n after))as[Grow|Bound];[|lia].
unfold YdGm,Yh in Run;cbn[guestFn_extend_memory_cost1 body]in Run.
assert(G:eval s(Cmp NotLower(Var Local(strlit "before"))(Var Local(strlit "after")))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite B,A;cbn[ValWord word_cmp];rewrite word_lo_w2n;assert(T:(w2n before<? w2n after)=true)by(now apply N.ltb_lt);rewrite T;reflexivity. }
pose proof(guard_return _ _ _ _ _ _ _ G Run)as Tail.
destruct(YdHu _ _ _ _ _ _ _ C A Tail)as(post&sz&cv&u&zz&Cpost&Apost&After&Cu&Lu&More).
assert(Bu:Ya u(strlit "before")before)by(unfold Ya;rewrite Lu,FLOOKUP_UPDATE;exact B).
destruct(YdHu _ _ _ _ _ _ _ Cu Bu More)as(pre&pz&bv&v&endp&Cpre&Bpre&Before&Cv&Lv&Guard).
pose proof(Ye2Y post sz after cv Cpost Apost Al Small After)as Fin.
destruct(Y95 _ _ _(panLang.Return _)_ _ eq_refl Guard)as(w&Test&Branch).
cbn[eval]in Test;rewrite Lv,FLOOKUP_UPDATE in Test;cbn in Test;rewrite Lu,FLOOKUP_UPDATE in Test.
destruct cv as[[ca]| |];try discriminate Test.
assert(NotMax:bool_decide(ca=Ykj)=false)by(destruct(bool_decide(ca=Ykj))eqn:H;[apply bool_decide_spec in H;exfalso;apply Fin;rewrite H;reflexivity|reflexivity]).
change(Some(ValWord(if bool_decide(ca=Ykj)then n2w 1 else n2w 0))=Some(ValWord w))in Test.
rewrite NotMax in Test;injection Test as<-.
cbn iota in Branch.
apply Yvs in Branch;cbn[eval extra.OPT_MMAP]in Branch;rewrite Lv,!FLOOKUP_UPDATE in Branch;cbn in Branch;rewrite Lu,!FLOOKUP_UPDATE in Branch.
unfold Ya in A,B;rewrite A,B in Branch.
destruct bv as[[cb]| |];try discriminate Branch;injection Branch as _<-.
rewrite word_sub_w2n by(apply WORD_LS;lia);lia.
Qed.
End Qarm.
Module Qarn.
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
Import QdH Qa1S.
Import backend_common.
Import QeM Qax Qwf Qpy QvR.
Local Opaque Yi evaluate.
Import QaeZ Qarl Qarm Qark.
Lemma Ye2a {F}(s t:state 64 F)key x name q rv:w2n x<=68719476736 ->code s=Yi ->Ya s name x ->evaluate(DecCall key One(strlit "ceil32")[Var Local name]q,s)=(Some(panSem.Return rv),t) ->exists z(u last:state 64 F),code u=Yi/\locals u=locals s|+ (key,ValWord z) /\w2n x<=w2n z/\ (w2n z mod 32=0/\ w2n z<=w2n x+32) /\evaluate(q,u)=(Some(panSem.Return rv),last).
Proof.
intros Small C X Run;destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&out&mid&last&Args&L&Body&Tail&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "ceil32")=Some([(strlit "v",One)],(Yh guestFn_ceil32,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>destruct(YaKx en mid x out C eq_refl Body)as(z& -> &Le);pose proof(Ye2X en mid x z C eq_refl Body Small)as Upper;assert(Fin:z<>Ykj)by(intro H;rewrite H in Upper;change(w2n Ykj)with 18446744073709551615 in Upper;lia);destruct(Ye2W en mid x z C eq_refl Body Fin)as(_&Al&_)end.
lazymatch type of Tail with evaluate(_,?st)=_=>exists z,st,last end;split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)|auto 8].
Qed.
Theorem Ye2b {F}(s t:state 64 F)cur endpoint fee delta:code s=Yi ->Ya s(strlit "cur")cur ->Ya s(strlit "endp")endpoint ->w2n cur mod 32=0 ->evaluate(YdHf,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->w2n endpoint<=68719476736 ->w2n endpoint<=w2n cur+w2n delta.
Proof.
intros C Cur Ep Al Run Small.
destruct(YdHe _ _ _ _ _ _ _ C Cur Run)as(before&u&last&Cu&Lu&_&Same&Tail);specialize(Same Al);subst before.
assert(E:Ya u(strlit "endp")endpoint)by(unfold Ya;rewrite Lu,FLOOKUP_UPDATE;exact Ep).
destruct(Ye2a _ _ _ _ _ _ _ Small Cu E Tail)as(after&v&z&Cv&Lv&Le& (Aligned&Upper) &Decision).
assert(B:Ya v(strlit "before")cur)by(unfold Ya;rewrite Lv,FLOOKUP_UPDATE;cbn;rewrite Lu,FLOOKUP_UPDATE;reflexivity).
assert(A:Ya v(strlit "after")after)by(unfold Ya;rewrite Lv,FLOOKUP_UPDATE;reflexivity).
assert(W:w2n after/32<4294967296)by lia.
pose proof(Ye2Z v z cur after fee delta Cv B A Aligned W Decision);lia.
Qed.
End Qarn.
Module Qaro.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QQ.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT QeQ.
Import Ast.
Import QdH QaZ Qa1 Qa1S.
Import backend_common.
Import QeM Qax Qwf Qpy QvR Qa5y.
Local Opaque Yi evaluate.
Import Qaj QZ QaG Qap Qc9 Qbr Qjf Qaea Qarn.
Theorem Ye2c {F}(s t:state 64 F)ev cur off size fee delta:mapped s ->YH ev ->YF s ev ->Yl s ev 32=panSem.Word cur ->w2n cur mod 32=0 ->Ya s(strlit "s")off ->Ya s(strlit "n")size ->evaluate(YVD,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->w2n off+w2n size<=68719476736 ->w2n off+w2n size<=w2n cur+w2n delta.
Proof.
intros M Fr Ev Len Al Off Size Run Small.
unfold YVD,Yh in Run;cbn[guestFn_extend_memory_cost1 body]in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&out&mid&last&Args&L&Body&Tail&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Off,Size in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in Body end.
assert(Fit:w2n off+w2n size<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
pose proof(YayU entry mid off size out eq_refl eq_refl Fit Body)as ->.
set(endpoint:=(off+size)%w)in*.
assert(Exact:w2n endpoint=w2n off+w2n size)by(unfold endpoint,word_add;rewrite w2n_n2w,N.mod_small by exact Fit;reflexivity).
pose proof(@YgH F(fun _=>false)ltac:(intros f Bad;discriminate Bad)(Yh guestFn_add_sat)eq_refl entry mid _(proj1 M)Body)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in Tail end.
assert(Ep:Ya u(strlit "endp")endpoint)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(G:eval u(Cmp Equal(Var Local(strlit "endp"))(panLang.Const Ykj))=Some(ValWord(if bool_decide(endpoint=Ykj)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Ep;reflexivity).
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Branch;destruct(bool_decide(endpoint=Ykj))eqn:Z.
{ apply bool_decide_spec in Z;rewrite Z in Exact;change(w2n Ykj)with 18446744073709551615 in Exact;lia. }
destruct(returned_decl _ _ _ _ _ _ _ Branch)as(value&z&Read&More&_).
assert(Mu:mapped u)by(exact(YI _ entry mid _ Body M)).
assert(Eu:YF u ev)by(unfold YF;rewrite(f_equal snd Data:globals u=globals s);exact Ev).
assert(Cu:Yl u ev 32=panSem.Word cur)by(unfold Yl;rewrite(f_equal fst Data:memory u=memory s);exact Len).
change(eval u(Yhb 32)=Some value)in Read;rewrite(Yfl u ev 32 cur Eu(Ycr u ev 32 Mu Fr ltac:(lia)eq_refl)Cu)in Read;injection Read as<-.
lazymatch type of More with evaluate(_,?st)=_=>set(v:=st)in More end.
assert(Cv:Ya v(strlit "cur")cur)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ev':Ya v(strlit "endp")endpoint)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ep).
pose proof(Ye2b v z cur endpoint fee delta(proj1 Mu)Cv Ev' Al More ltac:(lia));lia.
Qed.
Import QwZ Qtc Qss QEh.
Local Opaque YVD.
Theorem Ye2d {F}(s t:state 64 F)ev cur a b c d h i j k fee delta:mapped s ->YH ev ->YF s ev ->Yl s ev 32=panSem.Word cur ->w2n cur mod 32=0 ->FLOOKUP(locals s)(strlit "start")=Some(YjS a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(YjS h i j k) ->evaluate(Yh guestFn_extend_memory_cost1,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->w2n(YhX a b c d)+w2n(YhX h i j k)<=68719476736 ->YhX h i j k=n2w 0 \/w2n(YhX a b c d)+w2n(YhX h i j k)<=w2n cur+w2n delta.
Proof.
intros M Fr Ev Len Al Start Size E Fin.
destruct(decide(YjS h i j k=YLQ))as[Z|NZ].
{ injection Z as -> -> -> ->;left;reflexivity. }
right;unfold Yh in E;cbn[guestFn_extend_memory_cost1 body]in E.
lazymatch type of E with evaluate(DecCall _ _ _ _ ?q,_)=_=>destruct(YdHj s t(strlit "z")(strlit "size")(strlit "u256_is_zero")(strlit "a")(Yh guestFn_u256_is_zero)q(YjS h i j k)(n2w 0)_ M Size ltac:(vm_compute;reflexivity)eq_refl ltac:(intros en mid out A;exact(YaSa en mid h i j k out A NZ))E)as(u&z&Mu&Du&Lu&Guard)end.
assert(Z:Ya u(strlit "z")(n2w 0))by(unfold Ya;rewrite Lu,FLOOKUP_UPDATE;reflexivity).
lazymatch type of Guard with evaluate(Seq(If ?g _ _)_,_)=_=>assert(G:eval u g=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Z;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G Guard)as Calls.
assert(St:FLOOKUP(locals u)(strlit "start")=Some(YjS a b c d))by(rewrite Lu,FLOOKUP_UPDATE;exact Start).
destruct(YdHk _ _ _ _ _ _ _ _ _ _ Mu St Calls)as(v&last&Mv&Dv&Lv&Next).
assert(Sz:FLOOKUP(locals v)(strlit "size")=Some(YjS h i j k))by(rewrite Lv,FLOOKUP_UPDATE;cbn;rewrite Lu,FLOOKUP_UPDATE;exact Size).
destruct(YdHk _ _ _ _ _ _ _ _ _ _ Mv Sz Next)as(w&final&Mw&Dw&Lw&Run).
pose proof(eq_trans Dw(eq_trans Dv Du))as Data.
apply(Ye2c w final ev cur _ _ fee delta Mw Fr);try assumption.
+unfold YF;rewrite(f_equal snd Data:globals w=globals s);exact Ev.
+unfold Yl;rewrite(f_equal fst Data:memory w=memory s);exact Len.
+unfold Ya;rewrite Lw,FLOOKUP_UPDATE;cbn;rewrite Lv,FLOOKUP_UPDATE;reflexivity.
+unfold Ya;rewrite Lw,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qaro.
Module Qarp.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QQ.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT QeQ.
Import Ast.
Import QdH Qa1S.
Import backend_common.
Import Qax Qwf Qpy QvR.
Local Opaque Yi evaluate.
Import Qaj QZ QaG Qap Qaea Qtc Qss QfR.
Local Opaque YVD.
Import QwZ QaeQ Qbf Qxj Qaro Qaef.
Lemma Ye2e {F}(s t:state 64 F)q rv a b c d h i j k:mapped s ->FLOOKUP(locals s)(strlit "start")=Some(YjS a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(YjS h i j k) ->evaluate(DecCall(strlit "x")(Comb[One;One])(strlit "extend_memory_cost1")[Var Local(strlit "start");Var Local(strlit "size")]q,s)=(Some(panSem.Return rv),t) ->exists f dl(mid last:state 64 F),mapped mid/\Yx mid=Yx s/\ locals mid=locals s|+ (strlit "x",panSem.RStruct[ValWord f;ValWord dl]) /\evaluate(q,mid)=(Some(panSem.Return rv),last) /\memory t=memory last/\globals t=globals last/\ w2n dl<137438953472/\w2n dl mod 32=0/\ forall ev cur,YH ev ->YF s ev ->Yl s ev 32=panSem.Word cur ->w2n cur mod 32=0 -> (f<>Ykj \/w2n(YhX a b c d)+w2n(YhX h i j k)<=68719476736) ->YhX h i j k=n2w 0 \/w2n(YhX a b c d)+w2n(YhX h i j k)<=w2n cur+w2n dl.
Proof.
intros M Sa Sz Run;destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&u&Args&Look&Body&Tail&Et).
cbn[extra.OPT_MMAP eval]in Args;rewrite Sa,Sz in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost1")=Some([(strlit "start",YhN);(strlit "size",YhN)],(Yh guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool eqn:Well in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in Body end.
destruct(YdFz entry z val(proj1 M)Body)as(f&dl& -> &Bound).
destruct(YdGr entry z _(proj1 M)Body)as(f' &d' &Eq&Al);injection Eq as<- <-.
pose proof(YdJ _(Yb3 5)_ single_quote_read_only entry z _(proj1 M)Body)as Data.
lazymatch type of Tail with evaluate(_,?mid)=_=>exists f,dl,mid,u end.
split;[exact(YI _ entry z _ Body M)|split;[exact Data|split;[reflexivity|split;[exact Tail|split;[rewrite Et;reflexivity|split;[rewrite Et;reflexivity|split;[exact Bound|split;[exact Al|]]]]]]]].
intros ev cur Fr Ev Cell A[Fin|Small].
- eapply(YdHl entry z ev cur);[exact M|exact Fr|exact Ev|exact Cell|exact A|reflexivity|reflexivity|exact Body|exact Fin].
- eapply(Ye2d entry z ev cur);[exact M|exact Fr|exact Ev|exact Cell|exact A|reflexivity|reflexivity|exact Body|exact Small].
Qed.
End Qarp.
Module Qarq.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QQ.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT QeQ.
Import Ast.
Import QdH Qa1S.
Import backend_common.
Import Qax Qwf Qpy QvR.
Local Opaque Yi evaluate.
Import Qwx QZ QaG Qap Qc9 Qbr Qaea Qtc Qss.
Local Opaque YVD.
Import QaeQ Qbf Qxj Qarj Qjy Qwy Qkr Qam Qwx QdS QpM Qc9 Qbr Qi9 Qaa.
Local Opaque Yi evaluate.
Import Qarp.
Theorem Ye2f {F}(s t:state 64 F)rv ev(cur gas base:word 64)a b c d h i j k:mapped s ->YH ev ->YF s ev ->FLOOKUP(locals s)(strlit "base")=Some(ValWord base) ->FLOOKUP(locals s)(strlit "start")=Some(YjS a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(YjS h i j k) ->Yl s ev 32=panSem.Word cur ->Yl s ev 64=panSem.Word gas -> (w2n gas<18446744073709551615 \/w2n(YhX a b c d)+w2n(YhX h i j k)<=w2n cur \/w2n(YhX a b c d)+w2n(YhX h i j k)<=68719476736) ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(Yh guestFn_charge_with_memory,s)=(Some(panSem.Return rv),t) ->YhX h i j k=n2w 0 \/exists len,Yl t ev 32=panSem.Word len/\w2n(YhX a b c d)+w2n(YhX h i j k)<=w2n len/\w2n len mod 32=0.
Proof.
intros M Fr Ev Bs Sa Sz M32 M64 Gb Al Limit Run.
destruct(Yuu ev Fr)as(Hi&_);change scratchEnd with 2965299200 in Hi.
unfold Yh in Run;cbn[guestFn_charge_with_memory body]in Run.
destruct(Ye2e s t _ rv a b c d h i j k M Sa Sz Run)as(f&dl&mid&last&Mm&MG&Lmid&Tail&Mtl&Gtl&Bd&Ald&Cov).
specialize(Cov ev cur Fr Ev M32 Al).
pose proof(f_equal fst MG:memory mid=memory s)as Mmid;pose proof(f_equal snd MG:globals mid=globals s)as Gmid.
  destruct(Ybd _ _ _ _ _ _ _ _ Tail)as(vs&pc&ls&rt&val&z&u&Args&Look&Add&Tail2&Elast).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lmid in Args;rewrite !FLOOKUP_UPDATE in Args;cbn in Args;rewrite Bs in Args;cbn in Args;injection Args as<-.
assert(FnA:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),FnA in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Add with evaluate(_,?en)=_=>set(aen:=en)in Add end.
assert(Ha:Ya aen(strlit "a")base)by(unfold aen,Ya;cbn;reflexivity).
assert(Hb:Ya aen(strlit "b")f)by(unfold aen,Ya;cbn;reflexivity).
pose proof(evaluate_code_invariant _ _ _ _ Add)as Cz.
  lazymatch type of Tail2 with evaluate(_,?st)=_=>set(w:=st)in Tail2 end.
destruct(YrT _ _ _ _ _ _ Tail2)as(vs2&pc2&ls2&sh2&v2&z2&Ar2&Lr2&Cr2&Tail3).
cbn[extra.OPT_MMAP eval]in Ar2;unfold w in Ar2;cbn[set_var set_locals locals]in Ar2;rewrite FLOOKUP_UPDATE in Ar2;cbn in Ar2.
assert(Vw:exists tot,val=ValWord tot).
{ destruct(decide(val=ValWord Ykj))as[->|NE];[eexists;reflexivity|].
destruct(YdGo aen z base f val Ha Hb Add NE)as(sum& -> &_);eexists;reflexivity. }
destruct Vw as(tot& ->);injection Ar2 as<-.
assert(FnG:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
assert(Cw:code w=Yi)by(unfold w;cbn[set_var set_locals code];rewrite Cz;exact(proj1 Mm)).
unfold lookup_code in Lr2;rewrite Cw,FnG in Lr2;destruct(_&&_)%bool in Lr2;[injection Lr2 as<- <- <-|discriminate Lr2].
lazymatch type of Cr2 with evaluate(_,?en)=_=>set(gen:=en)in Cr2 end.
pose proof(YdJ _(Yb3 5)_ add_read_only aen z _ ltac:(exact(proj1 Mm))Add)as DataA.
pose proof(f_equal fst DataA:memory z=memory aen)as Mz;pose proof(f_equal snd DataA:globals z=globals aen)as Gz.
assert(Mgen:memory gen=memory s)by(unfold gen,w;cbn[memory set_var set_locals dec_clock set_clock];rewrite Mz;exact Mmid).
assert(Ggen:globals gen=globals s)by(unfold gen,w;cbn[globals set_var set_locals dec_clock set_clock];rewrite Gz;exact Gmid).
assert(EvG:FLOOKUP(globals gen)(strlit "ev")=Some(ValWord ev))by(rewrite Ggen;exact Ev).
assert(Amt:Ya gen(strlit "amount")tot)by(unfold gen,Ya;cbn;reflexivity).
assert(Ld:eval gen(Ybc(strlit "ev")64)=Some(ValWord gas)).
{ assert(Mz':mapped z)by exact(YI _ aen z _ Add Mm).
assert(Mgn:mapped gen)by exact Mz'.
apply(Yfl gen ev 64 gas EvG);[exact(Ycr gen ev 64 Mgn Fr ltac:(lia)eq_refl)|unfold Yl;transitivity(memory s(ev+n2w 64)%w);[rewrite<-Mgen;reflexivity|exact M64]]. }
destruct(YWQ gen z2 ev gas tot v2 EvG Amt Ld Cr2)as(after&_&Debit).
assert(Span:YhX h i j k=n2w 0 \/w2n(YhX a b c d)+w2n(YhX h i j k)<=w2n cur+w2n dl).
{ destruct Gb as[Gb|[Within|Small]];[apply Cov;left|right;lia|apply Cov;now right].
intro Ff;subst f;destruct(decide(ValWord tot=ValWord Ykj))as[Eq|NE].
- injection Eq as ->;change(w2n Ykj)with 18446744073709551615 in Debit;lia.
- destruct(YdGo aen z base Ykj(ValWord tot)Ha Hb Add NE)as(sum&Es&Ex);injection Es as<-.
change(w2n Ykj)with 18446744073709551615 in Ex;pose proof(w2n_lt tot);change(dimword 64)with 18446744073709551616 in*;lia. }
destruct Span as[Zero|Cover];[left;exact Zero|right].
destruct(YKq gen z2 ev v2 EvG Cr2)as(Gz2&Mz2).
  destruct(YrT _ _ _ _ _ _ Tail3)as(vs3&pc3&ls3&sh3&v3&z3&Ar3&Lr3&Cr3&Tail4).
cbn[extra.OPT_MMAP eval set_locals locals]in Ar3;unfold w in Ar3;cbn[set_var set_locals locals]in Ar3;rewrite FLOOKUP_UPDATE in Ar3;cbn in Ar3.
rewrite Lmid,FLOOKUP_UPDATE in Ar3;cbn in Ar3;injection Ar3 as<-.
assert(FnE:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yh guestFn_extend_memory,One)))by(vm_compute;reflexivity).
assert(Cz2:code z2=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Cr2);exact Cw).
unfold lookup_code in Lr3;cbn[code set_locals]in Lr3;rewrite Cz2,FnE in Lr3;destruct(_&&_)%bool in Lr3;[injection Lr3 as<- <- <-|discriminate Lr3].
lazymatch type of Cr3 with evaluate(_,?en)=_=>set(een:=en)in Cr3 end.
change(evaluate(Ydm,een)=(Some(panSem.Return v3),z3))in Cr3.
assert(Ne:forall o,o=24 \/o=32 \/o=40 ->memory een(ev+n2w o)%w=memory s(ev+n2w o)%w).
{ intros o Ko;change(memory z2(ev+n2w o)%w=memory s(ev+n2w o)%w);rewrite Mz2;[rewrite<-Mgen;reflexivity| |];intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Ge:globals een=globals s)by(change(globals z2=globals s);rewrite Gz2;exact Ggen).
assert(Me:mapped een)by exact(YI _ gen z2 _ Cr2(YI _ aen z _ Add Mm)).
assert(Active:YF een ev)by(unfold YF;now rewrite Ge).
assert(L:Yl een ev 32=Word(n2w(w2n cur)))by(unfold Yl;rewrite Ne by auto;now rewrite n2w_w2n).
assert(SzE:Ya een(strlit "expand_by")(n2w(w2n dl)))by(rewrite n2w_w2n;unfold een,Ya;cbn;reflexivity).
pose proof(expansion_result_length een z3 ev(w2n cur) (w2n dl)v3 Me Fr Active L SzE Cr3)as L32.
rewrite<-word_add_n2w,!n2w_w2n in L32.
change(w2n cur<=2965299200)in Limit.
destruct(YdI5 _ _ _ _ Tail4)as(Mt&_).
exists(cur+dl)%w;split;[unfold Yl;rewrite Mtl,Elast;transitivity(memory u(ev+n2w 32)%w);[reflexivity|rewrite Mt;exact L32]|].
rewrite wadd by(change(dimword 64)with 18446744073709551616;lia).
split;[lia|rewrite N.Div0.add_mod,Al,Ald;reflexivity].
Qed.
  Definition Ye2g {F}(s:state 64 F)(cur:word 64)(width:N):Prop:=forall z a b c d,evaluate(Yh guestFn_stack_pop,set_locals FEMPTY(dec_clock s))= (Some(panSem.Return(YjS a b c d)),z) ->w2n(YhX a b c d)+width<=w2n cur.
End Qarq.
Module Qarr.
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
Import QT QN.
Open Scope N_scope.
Import QU QQ QZ Qc9 Qap Qa2 Qpy Qa7 QaZ QJ QaM Qbr.
Import alignment.
Import Qaa QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qat Qa9.
Import Qab QMs QaM QKr QCO.
Import Qpy Qbs Q1c QvR.
Import alist.
Import Qvw Qs9 QpM QJ Qaa QEM QBf QIQ Qtc Qfh Qbs Qss Qbf Qjy Qc9 Qbr QaG Qbg Qir QfR Qaeg Qarq QagQ.
Local Opaque evaluate Yi guestAst.
Theorem Ye2h {F}(P:word 64->Prop)(e u:state 64 F)tg(ev cur gas:word 64):mapped e ->YH ev ->YF e ev ->Yl e ev 32=panSem.Word cur ->Yl e ev 64=panSem.Word gas ->(w2n gas<18446744073709551615 \/(forall z a b c d,evaluate(Yh guestFn_stack_pop,set_locals FEMPTY(dec_clock e))=(Some(panSem.Return(YjS a b c d)),z) ->w2n(YhX a b c d)+1<=w2n cur \/w2n(YhX a b c d)+1<=68719476736 \/P(YhX a b c d))) ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->reached YdIA e tg u ->YdIC tg=true ->tg=YdIB/\exists len offset,Yl u ev 32=panSem.Word len/\Ya u(strlit "s")offset/\(w2n offset<w2n len \/P offset).
Proof.
intros M Fr Ev M32 M64 Gb Al Limit R Mq;destruct(Yl e ev 16)as[sp0]eqn:S16.
pose proof(proj1 M)as C;destruct(Yuu ev Fr)as(Hi&_);change scratchEnd with 2965299200 in Hi.
destruct ms_shape as(B0&B1&B2&Bc&B3&B4&Bs&B5).
destruct mr_callees as(Mp&Mc&Msw&Mpc&_).
assert(Off:forall o o',o<280 ->o'<280 ->o<>o' ->(ev+n2w o)%w<>(ev+n2w o')%w).
{ intros o o' H1 H2 Ne Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(FSP:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,YhN)))by(vm_compute;reflexivity).
  rewrite B0 in R.
destruct(YdIG e _ _ _ _ _ _ u C Mp Mq R)as(v1&z1&b1&ls1&rt1&E1&Run1&Sh1&R1).
rewrite(entry_body e _ _ _ _ _ _ _ _ C E1 FSP)in Run1.
assert(M1:mapped(set_locals ls1(dec_clock e)))by exact M.
destruct(YGT(set_locals ls1(dec_clock e))z1 ev sp0 v1 Ev(Yfl _ ev 16 sp0 Ev(Ycr _ ev 16 M1 Fr ltac:(lia)eq_refl)S16)Run1)as(G1&C16&Mem1).
set(e1:=set_var(strlit "start")v1(set_locals(locals e)z1))in R1.
assert(Me1:mapped e1)by exact(YI _ _ _ _ Run1 M1).
assert(Ge1:globals e1=globals e)by exact G1.
assert(Ke1:forall o,o<280 ->o<>16 ->memory e1(ev+n2w o)%w=memory e(ev+n2w o)%w).
{ intros o Ho N;exact(Mem1 _(Off o 16 Ho ltac:(lia)N)). }
  rewrite B1 in R1.
assert(C1:code e1=Yi)by exact(proj1 Me1).
destruct(YdIG e1 _ _ _ _ _ _ u C1 Mp Mq R1)as(v2&z2&b2&ls2&rt2&E2&Run2&Sh2&R2).
rewrite(entry_body e1 _ _ _ _ _ _ _ _ C1 E2 FSP)in Run2.
assert(Ev1:FLOOKUP(globals e1)(strlit "ev")=Some(ValWord ev))by(rewrite Ge1;exact Ev).
assert(M2:mapped(set_locals ls2(dec_clock e1)))by exact Me1.
destruct(YGT(set_locals ls2(dec_clock e1))z2 ev(sp0-n2w 1)%w v2 Ev1(Yfl _ ev 16 _ Ev1(Ycr _ ev 16 M2 Fr ltac:(lia)eq_refl)C16)Run2)as(G2&_&Mem2).
set(e2:=set_var(strlit "value")v2(set_locals(locals e1)z2))in R2.
assert(Me2:mapped e2)by exact(YI _ _ _ _ Run2 M2).
assert(Ge2:globals e2=globals e)by(transitivity(globals e1);[exact G2|exact Ge1]).
assert(Ke2:forall o,o<280 ->o<>16 ->memory e2(ev+n2w o)%w=memory e(ev+n2w o)%w).
{ intros o Ho N;transitivity(memory e1(ev+n2w o)%w);[exact(Mem2 _(Off o 16 Ho ltac:(lia)N))|exact(Ke1 o Ho N)]. }
assert(Ls2:FLOOKUP(locals e2)(strlit "start")=Some v1).
{ unfold e2,e1;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
  rewrite B2,Bc in R2.
assert(C2:code e2=Yi)by exact(proj1 Me2).
destruct(YdIH e2 _ _ _ _ u C2 Mc Mq R2)as(e3&Call3&R3).
destruct(call_none _ _ _ _ Call3)as(b&ls&rt&vr&z&Entry&Run& ->).
assert(FCW:FLOOKUP Yi(strlit "charge_with_memory")=Some([(strlit "base",One);(strlit "start",YhN);(strlit "size",YhN)],(Yh guestFn_charge_with_memory,One)))by(vm_compute;reflexivity).
rewrite(entry_body e2 _ _ _ _ _ _ _ _ C2 Entry FCW)in Run.
destruct(YGR v1 Sh1)as(a1&b1' &c1&d1& ->).
assert(Locs:FLOOKUP ls(strlit "base")=Some(ValWord(n2w 3)) /\FLOOKUP ls(strlit "start")=Some(YjS a1 b1' c1 d1) /\ FLOOKUP ls(strlit "size")=Some(YjS(n2w 1)(n2w 0)(n2w 0)(n2w 0))).
{ destruct Entry as(vs&Args&Look&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ls2 in Args;cbn in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C2,FCW in Look;destruct(_&&_)%bool in Look;[injection Look as _<- _|discriminate Look].
cbn;repeat split;reflexivity. }
destruct Locs as(Lb&Lst&Lsz).
set(en:=set_locals ls(dec_clock e2))in Run.
assert(Men:mapped en)by exact Me2.
assert(Evn:YF en ev)by(unfold YF;change(FLOOKUP(globals e2)(strlit "ev")=Some(ValWord ev));rewrite Ge2;exact Ev).
assert(Kn:forall o,o<280 ->o<>16 ->Yl en ev o=Yl e ev o).
{ intros o Ho N;unfold Yl;exact(Ke2 o Ho N). }
assert(Safe:w2n gas<18446744073709551615 \/ (w2n(YhX a1 b1' c1 d1)+1<=w2n cur \/w2n(YhX a1 b1' c1 d1)+1<=68719476736 \/P(YhX a1 b1' c1 d1))).
{ destruct Gb as[Low|Fits];[now left|right].
destruct E1 as(vs& [= <-] &Look&_).
pose proof(proj1(proj2(YdSa e(strlit "stack_pop") [] [] (Yh guestFn_stack_pop)YhN b1 ls1 rt1 C FSP Look)))as Empty.
change(ls1=FEMPTY)in Empty;rewrite Empty in Run1.
exact(Fits z1 a1 b1' c1 d1 Run1). }
set(off:=YhX a1 b1' c1 d1)in*.
assert(Class:exists len,Yl z ev 32=panSem.Word len/\(w2n off<w2n len \/P off)).
{ destruct(classic(P off))as[Hp|Hn].
- destruct(Yl z ev 32)as[len];exists len;auto.
- assert(Bound:w2n gas<18446744073709551615 \/w2n off+1<=w2n cur \/w2n off+1<=68719476736)by tauto.
destruct(Ye2f en z vr ev cur gas(n2w 3)a1 b1' c1 d1(n2w 1)(n2w 0)(n2w 0)(n2w 0)Men Fr Evn Lb Lst Lsz ltac:(rewrite Kn by lia;exact M32)ltac:(rewrite Kn by lia;exact M64)Bound Al Limit Run)as[Zero|(len&Z32&Cov&_)].
{ vm_compute in Zero;discriminate Zero. }
change(w2n(YhX(n2w 1)(n2w 0)(n2w 0)(n2w 0)))with 1 in Cov.
exists len;split;[exact Z32|left;unfold off;lia]. }
destruct Class as(len&Z32&Cov);unfold off in Cov.
set(e3:=set_locals(locals e2)z)in R3.
assert(Me3:mapped e3)by exact(YI _ _ _ _ Run Men).
assert(C3:code e3=Yi)by exact(proj1 Me3).
  rewrite B3 in R3.
destruct(YdIG e3 _ _ _ _ _ _ u C3 Msw Mq R3)as(v4&z4&b4&ls4&rt4&E4&Run4&Sh4&R4).
assert(FSW:FLOOKUP Yi(strlit "sat_word")=Some([(strlit "v",YhN)],(Yh guestFn_sat_word,One)))by(vm_compute;reflexivity).
rewrite(entry_body e3 _ _ _ _ _ _ _ _ C3 E4 FSW)in Run4.
assert(Lv:FLOOKUP ls4(strlit "v")=Some(YjS a1 b1' c1 d1)).
{ destruct E4 as(vs&Args&Look&_).
cbn[extra.OPT_MMAP eval]in Args;unfold e3 in Args;cbn[set_locals locals]in Args;rewrite Ls2 in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C3,FSW in Look;destruct(_&&_)%bool in Look;[injection Look as _<- _|discriminate Look].
cbn;reflexivity. }
pose proof(YdHi(set_locals ls4(dec_clock e3))z4 a1 b1' c1 d1 v4 Lv Run4)as ->.
pose proof(YdJ _(Yb3 5)_ sat_read_only(set_locals ls4(dec_clock e3))z4 _ C3 Run4)as Data4.
pose proof(f_equal fst Data4:memory z4=memory e3)as Mz4;pose proof(f_equal snd Data4:globals z4=globals e3)as Gz4.
set(e4:=set_var(strlit "s")(ValWord(YhX a1 b1' c1 d1))(set_locals(locals e3)z4))in R4.
  assert(C4:code e4=Yi)by(unfold e4;cbn[set_var set_locals code];rewrite(evaluate_code_invariant _ _ _ _ Run4);exact C3).
rewrite B4 in R4.
assert(Ue:tg=YdIB/\u=e4).
{ destruct(Ya3 _ _ _ _ R4)as[(Eq&_)|(p&st&Step&More)];[rewrite<-Eq in Mq;discriminate Mq|].
inversion Step;subst.
- destruct(Ya3 _ _ _ _ More)as[(<- & <-)|(p' &st' &Step' &_)];[split;reflexivity|rewrite Bs in Step';inversion Step'].
- exfalso;rewrite B5 in More.
assert(Cst:code st=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ H4);exact C4).
destruct(YdIH st _ _ _ _ u Cst Mpc Mq More)as(t' &_&Rr).
destruct(Ya3 _ _ _ _ Rr)as[(Eq&_)|(p' &st' &Step' &_)];[rewrite<-Eq in Mq;discriminate Mq|inversion Step']. }
destruct Ue as(-> & ->).
split;[reflexivity|exists len,(YhX a1 b1' c1 d1);split].
- unfold Yl;change(memory z4(ev+n2w 32)%w=panSem.Word len);rewrite Mz4;exact Z32.
- split;[apply YaS|exact Cov].
Qed.
Theorem Ye2i {F}(P:word 64->Prop)(e u:state 64 F)tg(ev cur gas:word 64):mapped e ->YH ev ->YF e ev ->Yl e ev 32=panSem.Word cur ->Yl e ev 64=panSem.Word gas ->(w2n gas<18446744073709551615 \/(forall z a b c d,evaluate(Yh guestFn_stack_pop,set_locals FEMPTY(dec_clock e))=(Some(panSem.Return(YjS a b c d)),z) ->w2n(YhX a b c d)+1<=w2n cur \/P(YhX a b c d))) ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->reached YdIA e tg u ->YdIC tg=true ->tg=YdIB/\exists len offset,Yl u ev 32=panSem.Word len/\Ya u(strlit "s")offset/\(w2n offset<w2n len \/P offset).
Proof.
intros M Fr Ev L G[Low|Fits]Al Roof At Mark.
- exact(Ye2h P e u tg ev cur gas M Fr Ev L G(or_introl Low)Al Roof At Mark).
- apply(Ye2h P e u tg ev cur gas M Fr Ev L G);try assumption.
right;intros z a b c d R;destruct(Fits z a b c d R);tauto.
Qed.
Lemma Ye2j {F}(e u:state 64 F)tg(ev cur gas:word 64):mapped e ->YH ev ->YF e ev ->Yl e ev 32=panSem.Word cur ->Yl e ev 64=panSem.Word gas ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->reached YdIA e tg u ->YdIC tg=true ->tg=YdIB/\exists len offset,Yl u ev 32=panSem.Word len/\Ya u(strlit "s")offset/\(w2n offset<w2n len \/heapEnd<=w2n offset).
Proof.
intros M Fr Ev L G Al Roof At Mark;apply(Ye2h(fun off=>heapEnd<=w2n off)e u tg ev cur gas M Fr Ev L G);try assumption.
right;intros z a b c d Run;change heapEnd with 33806089704;lia.
Qed.
Theorem Ye2k {F}(e u:state 64 F)tg(ev cur gas:word 64):mapped e ->YH ev ->YF e ev ->Yl e ev 32=panSem.Word cur ->Yl e ev 64=panSem.Word gas ->(w2n gas<18446744073709551615 \/Ye2g e cur 1) ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->reached YdIA e tg u ->YdIC tg=true ->tg=YdIB/\exists len offset,Yl u ev 32=panSem.Word len/\Ya u(strlit "s")offset/\w2n offset<w2n len.
Proof.
intros M Fr Ev Len Gas Funds Al Limit At Mark.
assert(Class:w2n gas<18446744073709551615 \/(forall z a b c d,evaluate(Yh guestFn_stack_pop,set_locals FEMPTY(dec_clock e))=(Some(panSem.Return(YjS a b c d)),z) ->w2n(YhX a b c d)+1<=w2n cur \/False)).
{ destruct Funds as[Low|Fits];[auto|right;intros;left;eapply Fits;eassumption]. }
destruct(Ye2i(fun _=>False)e u tg ev cur gas M Fr Ev Len Gas Class Al Limit At Mark)as(-> &len&off&L&O& [Fit|Bad]);[split;[reflexivity|exists len,off;auto]|contradiction].
Qed.
Theorem Ye2l {F}(e u:state 64 F)tg(ev cur gas:word 64):mapped e ->YH ev ->YF e ev ->Yl e ev 32=panSem.Word cur ->Yl e ev 64=panSem.Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->reached YdIA e tg u ->YdIC tg=true ->tg=YdIB/\exists len offset,Yl u ev 32=panSem.Word len/\Ya u(strlit "s")offset/\w2n offset<w2n len.
Proof. intros;eapply(Ye2k e u tg ev cur gas);eauto. Qed.
End Qarr.
Module Qars.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qa2 Qa3 Qbp FrameIterationWork QN QJ Qab QaH QaG QaP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Ye2m {F}(s:state 64 F)ev n:YF s ev ->Yfx s n ->Ybw s ev 64<n.
Proof.
intros Active(child&rec&chain&E&C&Spill& ->);unfold YF in Active;rewrite Active in E;injection E as<-.
assert(Shape:exists tail,chain=(ev,rec)::tail)by(inversion Spill;subst;eauto).
destruct Shape as(tail& ->);change(Ybw s ev 64<Ybw s ev 64+Ybw s ev 192+1+YgL s ev rec+Yhk s tail);lia.
Qed.
End Qars.
Module Qku.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import QT QZ Qap QbD Qco Qbv Qct Qa7 QaG.
Open Scope N_scope.
Import Qgp Qvj Qbe Qa2.
Import asm.
Import extra.
Import Qarr QJ Qco QRh Qgm Qars Qa2 Qct Qee.
Import Parameters.
Definition YMF(mem:YFK) (ev:word 64):bool:= (w2n(load_table mem ev 32)mod 32=? 0) && (w2n(load_table mem ev 64) <? 18446744073709551615).
Lemma Ye2n {F}(s:state 64 F)ev:YdU s ev ->w2n(load_table(memory s)ev 64)<=200000000 ->YMF(memory s)ev=true.
Proof.
intros(cur&L&A)Gas;unfold YMF;apply andb_true_iff;split;[apply N.eqb_eq|apply N.ltb_lt;lia].
unfold Yl in L;unfold load_table;rewrite L;exact A.
Qed.
Lemma Ye2o {F}(s:state 64 F)ev d n:YF s ev ->YdU s ev ->YBo d s=Some n ->n<=200000001 ->YMF(memory s)ev=true.
Proof.
intros Ev Len Check Limit;apply(Ye2n s ev Len).
assert(P:Yfx s n)by(apply Y2b;exists d;exact Check).
pose proof(Ye2m s ev n Ev P)as Below;rewrite YcCV;lia.
Qed.
Lemma Ye2p {F}(s:state 64 F)ev rec:YH ev ->Ya9 s ev rec ->Yad s ev ->YMF(memory s)ev=true ->exists cur gas,Yl s ev 32=Word cur/\Yl s ev 64=Word gas/\w2n gas<18446744073709551615/\ w2n cur mod 32=0/\w2n cur<=scratchEnd.
Proof.
intros Fr(_&_&_&b&h&c&f&top&_&_&_&_&_&_&_&_&Fp&_&Ord&Below) (fp&Fp' &Floor&Count&Fit)Test;rewrite Fp in Fp';injection Fp' as<-.
apply andb_true_iff in Test as(Al&Cap);apply N.eqb_eq in Al;apply N.ltb_lt in Cap.
exists(load_table(memory s)ev 32),(load_table(memory s)ev 64).
split;[apply Ybx|split;[apply Ybx|split;[exact Cap|split;[exact Al|]]]].
pose proof(proj1(proj2 Fr))as Bound;change(w2n ev+280<=scratchEnd)in Bound;lia.
Qed.
End Qku.
Module QCL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QE2 Qa2 Qiu Qa3 Qbp Qb7 FrameIterationWork QN QJ Qab QY QG QQ Qac QaH QgB QaP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcj Qgm QuR QqR Qee Qai.
Definition Ye2q {F} root(start:state 64 F)credit:=forall s t n,reached root start Yce s ->mapped s ->Ym1 s ->clock s<>0 ->Yfx s n ->n<=credit ->evaluate(YR,dec_clock s)=(None,t) ->Ym1 t ->exists m,Yfx t m/\m<n.
Lemma Ye2r {F} root(start head pre:state 64 F)credit:mapped start ->reached root start driver head ->(exists n,Yfx head n/\n<=credit) ->Ye2q root start credit ->Qbp.driver_prefix head pre ->Ym1 pre ->exists n,Yfx pre n/\n<=credit.
Proof.
intros M H(n&Seed&Initial)Next Prefix;induction Prefix as[|x y Past IH On Step].
- intros _;exists n;split;[exact(YMr head(Ydf head)n eq_refl eq_refl Seed)|exact Initial].
- intro Active;destruct(Yfo x On)as(w&G&Pos&Tick).
destruct(IH(ex_intro _ w(conj G Pos)))as(m&P&Bound).
pose proof(reached_trans _ _ _ _ _ _ H(Yck head x Past))as At.
destruct(Next x y m At(path_mapped _ _ _ _ M At)(ex_intro _ w(conj G Pos))Tick P Bound Step Active)as(last&End&Less);exists last;split;[exact End|lia].
Qed.
Theorem Ye2s {F}(start:state 64 F)credit:mapped start ->Ydyh start credit ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->Ye2q QG.entry_call start credit -> (forall s,reached QG.entry_call start Yce s ->Ym1 s ->exists n,Yfx s n/\n<=credit) /\Y0Q QG.entry_call start.
Proof.
intros M Roots U P Next.
assert(Heads:forall s,reached QG.entry_call start Yce s ->Ym1 s ->exists n,Yfx s n/\n<=credit).
{ intros s At Active;destruct(YPY start s(proj1 M)At)as(head&Driver&Path).
destruct(Roots 0 U P head(N.le_0_l _)Driver)as(n&Read&Limit).
refine(Ye2r _ start head s credit M Driver _ Next Path Active).
exists n;split;[apply Y2b;exists 1%nat;exact Read|exact Limit]. }
split;[exact Heads|].
intros s t n At Ms Active Tick Pot Run End;destruct(Heads s At Active)as(m&Init&Bound).
rewrite(YHY s m n Init Pot)in Bound;exact(Next s t n At Ms Active Tick Pot Bound Run End).
Qed.
End QCL.
Module Qart.
Import Base Classical.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QG Qgr Q3G QmN.
Open Scope N_scope.
Import QJ QaN5 QT QN QaN7 QQ Q6O Qid Qh8 Qah Qaw Qcy Qb6 Qcc Qar Qa3 QaKw QKS QLm QaKm QEl QpE.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ SiteTracker QT QN Qab QQ Qaw Qah Qcy Qb6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QafS Qafk.
Import Base.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import Q6O QT Qgr Qaw Qah Qb6 QQ QJ Qid QN QEl Q3G QG QmN Qh8.
Open Scope N_scope.
Import QafR Qafl Qafp QahP QahE.
Import Qahw Qafk.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qgr Q3G QmN.
Open Scope N_scope.
Import QaN5 QaN7 Qaw Qcy Qcc Qar Qa3 QaKw QKS QLm QaKm.
Import QaH QeG Qa2 QQ QG QT QN QJ Qah Qgr Qb6 Q3G QafS QEl Q6O QmN Qid Qh8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Opaque YcAb baselineSubmission YYf.
Import QahP QahE.
  Definition Ye2t {F}(start:state 64 F):=Yhl start ->YdW6 start.
Theorem Ye2u input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->YcIm start ->Ye2t start ->YdWZ start ->YdQQ start ->Yd6H start ->let root:=QG.entry_call in YbZ root start(Yh guestFn_mpt_set)YcDV/\ YbZ root start(Yh guestFn_mpt_root)YcAy/\ YbZ root start(Yh guestFn_htab_truncate)(8+Yaa3(2^64)) /\ (forall u,reached root start(Yh guestFn_decode_witness_to_mpt)u ->mapped u ->YZ u).
Proof.
intros Initial start Sites Witness Arrays Withdrawals Pools Repair root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Initial)(YQ guestAst _ s0 Initial)).
pose proof(Yaa _ _ _ Initial)as B;change(base_addr start=n2w sourceBase)in B.
destruct(Yfa start M B(Yfb _(proj1 M)Sites))as(P&S).
assert(Entries:Y7y start).
{ apply(YdWa input ctxt s0 k Initial Sites(Arrays Sites)).
exact Withdrawals. }
pose proof(YdYS input ctxt s0 k Initial Sites Entries Witness)as Trees.
pose proof(YcII start M B Sites Trees)as Rows.
pose proof(YcE9 start M(YcHB start M B Sites(YcHm start M B Rows)))as U.
pose proof(YdQP start M B Sites(YdRA input ctxt s0 k Initial Sites(initialized_execution_index_rows input ctxt s0 k Initial)Entries Pools))as R.
pose proof(YcQB start(proj1 M)(Yd6I start M Repair))as Truncate.
refine(conj U(conj R(conj Truncate _))).
intros u At _;exact(Yme start u(Yh guestFn_decode_witness_to_mpt)0 M B P S eq_refl At(N.le_0_l _)).
Qed.
End Qart.
Module Qaru.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import alist.
Import extra.
Import QT QN QJ.
Lemma Ye2v {F}(s:state 64 F)args b ls rt:code s=Yi ->entry_call s(strlit "set_retdata")args b ls rt ->exists p n,extra.OPT_MMAP(eval s)args=Some[ValWord p;ValWord n] /\b=Yh guestFn_set_retdata/\ FLOOKUP ls(strlit "n")=Some(ValWord n).
Proof.
intros C En.
assert(Ds:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
pose proof En as(vs&Av&L&_).
unfold lookup_code in L;rewrite C,Ds in L;destruct(_&&_)%bool eqn:Good in L;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in Good as(_&Shapes);apply bool_decide_spec in Shapes.
repeat match goal with Hs:list.LIST_REL _(_::_)_|- _=>inversion Hs;clear Hs;subst end.
match goal with Hs:list.LIST_REL _[]_|- _=>inversion Hs;clear Hs;subst end.
repeat match goal with Hs:snd _=shape_of ?v|- _=>cbn[snd]in Hs;destruct v as[[?w]|?fs|?nm ?fs];try discriminate Hs;clear Hs end.
do 2 eexists;split;[exact Av|split;[reflexivity|cbn[ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity]].
Qed.
End Qaru.
Module QLK.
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
Import QT Qbg QaQ QaE QEi Qx2 QaM QJ Qab QN Qa1.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Ye2w:list(N*exp 64):=[(0,Var Local(strlit "t"));(8,Var Local(strlit "kc"));(16,Const(n2w 1));(24,RField 1(Var Local(strlit "old")))].
Definition YOb:prog 64:=Seq(Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)])) (Seq(Call(Some(None,None))(strlit "htab_del")[Var Local(strlit "t");Var Local(strlit "key")])(panLang.Return(Const(n2w 0)))).
Definition Ye2x:=Dec(strlit "r")One Yd33(Yd2y Ye2w YOb).
Theorem Ye2y {F} root(start s t:state 64 F)log n table copy x y ret:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<YbQ ->w2n log+YP<=dimword 64 ->FLOOKUP(locals s)(strlit "t")=Some(Val table) ->FLOOKUP(locals s)(strlit "kc")=Some(Val copy) ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->reached root start Ye2x s ->evaluate(Ye2x,s)=(Some(panSem.Return ret),t) ->exists z fin,reached root start YOb z/\evaluate(YOb,z)=(Some(panSem.Return ret),fin) /\ Yj t=Yj fin/\clock t=clock fin/\globals z=globals s/\memaddrs z=memaddrs s/\be z=be s/\ locals z=locals s|+(strlit "r",ValWord(YhU log n)) /\ Ywz(fun a=>w2n log<=w2n a<w2n log+YP)(memory s)(memory z).
Proof.
intros J N Room Fit T K O At Run;pose proof(Yd35 s log n J N)as Addr.
destruct(YDA _ _ _ _ _ _ _ _ _ At Run)as(slot&last&Read&Shape&In&Ev);rewrite Addr in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&fin&E&Body& ->);rewrite Addr in E;injection E as<-;rewrite Ev in Body;injection Body as<-.
set(en:=set_var(strlit "r")(ValWord(YhU log n))s)in*.
destruct(YzS log n Room Fit)as(Pos&End).
assert(Sizes:forall off e,List.In(off,e)Ye2w ->off+8<=32)by(intros off e[Q|[Q|[Q|[Q|[]]]]];injection Q as<- <-;lia).
assert(Types:forall(u:state 64 F)off e,locals u=locals en ->List.In(off,e)Ye2w ->exists v,eval u e=Some(Val v)).
{ intros u off e L[Q|[Q|[Q|[Q|[]]]]];injection Q as<- <-;cbn[eval];try rewrite L;unfold en;cbn[set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;first[exists table;exact T|exists copy;exact K|exists(Word(n2w 1));reflexivity|rewrite O;exists y;reflexivity]. }
destruct(Yd32 root start en last Ye2w YOb(YhU log n)ret Sizes ltac:(lia)ltac:(apply YaS)Types In Ev)as(z&Next&Final&L&G&D&B&W).
exists z,last;split;[exact Next|split;[exact Final|split;[reflexivity|split;[reflexivity|split;[exact G|split;[exact D|split;[exact B|split;[exact L|]]]]]]]].
intros a Away;apply(W a);unfold Yd30;intro Inside;apply Away;lia.
Qed.
End QLK.
Module Qarv.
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
Import Qa1 Qaa QT QN Qbg QU QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qab QaZp QaM QaB Qa1 QaX Qvz QaE QaQ Qaa QaO QEi QLK Qx2.
Definition Ye2z {F}(s:state 64 F)slot table copy flag old:=Yl s slot 0=table/\Yl s slot 8=copy/\Yl s slot 16=flag/\Yl s slot 24=old.
Definition Ye30(deleting:bool):=if deleting then Ye2w else Yd2z.
Definition Ye31(deleting:bool)(oldFlag:word_lab 64):=if deleting then Word(n2w 1)else oldFlag.
Lemma Ye32 {F} root(start s t:state 64 F)(deleting:bool)tail slot table copy flag old ret:w2n slot+32<=dimword 64 ->Ya s(strlit "r")slot ->FLOOKUP(locals s)(strlit "t")=Some(Val table) ->FLOOKUP(locals s)(strlit "kc")=Some(Val copy) ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]) ->reached root start(Yd2y(Ye30 deleting)tail)s ->evaluate(Yd2y(Ye30 deleting)tail,s)=(Some(panSem.Return ret),t) ->exists z,reached root start tail z/\evaluate(tail,z)=(Some(panSem.Return ret),t) /\globals z=globals s/\Ye2z z slot table copy(Ye31 deleting flag)old/\ Ywz(Yd30 slot)(memory s)(memory z).
Proof.
intros Room R T K O At Run.
set(fe:=if deleting then Const(n2w 1):exp 64 else RField 0(Var Local(strlit "old"))).
assert(Fields:Ye30 deleting=[(0,Var Local(strlit "t"));(8,Var Local(strlit "kc"));(16,fe);(24,RField 1(Var Local(strlit "old")))])by(destruct deleting;reflexivity).
assert(Fe:forall st:state 64 F,locals st=locals s ->eval st fe=Some(Val(Ye31 deleting flag))).
{ intros st L;unfold fe;destruct deleting;cbn[Ye31 eval];[reflexivity|rewrite L,O;reflexivity]. }
rewrite Fields in At,Run;cbn[Yd2y fold_right]in Run,At.
let step:=ltac:(fun st off exp val Run At=>let u:=fresh "next" in let Write:=fresh "Write" in let Tail:=fresh "Tail" in destruct(YaG(Store(Yd2x off)exp)_ st t ret eq_refl Run)as(u&Write&Tail);let Next:=fresh "Visit" in pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Write))as Next;let A:=fresh "Address" in assert(A:eval st(Yd2x off)=Some(ValWord(slot+n2w off)%w))by(apply Yd31;unfold Ya in*;repeat match goal with Eq:locals ?q=locals ?p|- context[locals ?q]=>rewrite Eq end;exact R);let V:=fresh "Value" in assert(V:eval st exp=Some(Val val))by(cbn[eval];repeat match goal with Eq:locals ?q=locals ?p|- context[locals ?q]=>rewrite Eq end;first[exact T|exact K|rewrite O;reflexivity|apply Fe;repeat match goal with Eq:locals ?q=locals ?p|- context[locals ?q]=>rewrite Eq end;reflexivity]);let Hit:=fresh "Hit" in let Miss:=fresh "Miss" in destruct(Ybmi _ _ _ _ _ _ A V Write)as(_&Hit&Miss);let Global:=fresh "G" in pose proof(proj2(Ybr _ _ _ _ Write))as Global;let Eq:=fresh "Loc" in pose proof(proj1(Ybr _ _ _ _ Write))as Eq;clear Run At Write A V)in repeat lazymatch goal with Run:evaluate(Seq(Store(Yd2x ?off)?e)?q,?st)=_,At:reached ?root ?start(Seq(Store(Yd2x ?off)?e)?q)?st|- _=>lazymatch off with 0=>step st off e table Run At|8=>step st off e copy Run At|16=>step st off e(Ye31 deleting flag)Run At|24=>step st off e old Run At end end.
lazymatch goal with At:reached root start tail ?z,Ev:evaluate(tail,?z)=_|- _=>exists z;refine(conj At(conj Ev(conj _(conj _ _))))end.
all:try solve[congruence].
all:try solve[unfold Ye2z,Yl;repeat split;repeat first[assumption|match goal with H:forall a,a<>?written ->memory ?v a=memory ?u a|- memory ?v ?addr=_=>rewrite H by(intro E;apply(f_equal(@w2n 64))in E;rewrite !Yq in E by lia;lia)end]].
all:intros a Outside;unfold Yd30 in Outside;repeat first[reflexivity|match goal with H:forall a,a<>?written ->memory ?v a=memory ?u a|- memory ?v ?addr=_=>rewrite H by(intros ->;apply Outside;rewrite Yq by lia;lia)end].
Qed.
Definition Ye33 deleting tail:=Dec(strlit "r")One Yd33(Yd2y(Ye30 deleting)tail).
Theorem Ye34 {F} root(start s t:state 64 F)deleting tail log n table copy flag old ret:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<YbQ ->w2n log+YP<=dimword 64 ->FLOOKUP(locals s)(strlit "t")=Some(Val table) ->FLOOKUP(locals s)(strlit "kc")=Some(Val copy) ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]) ->reached root start(Ye33 deleting tail)s ->evaluate(Ye33 deleting tail,s)=(Some(panSem.Return ret),t) ->exists z fin,reached root start tail z/\evaluate(tail,z)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin/\ globals z=globals s/\Ye2z z(YhU log n)table copy(Ye31 deleting flag)old/\ forall i off,w2n i<w2n n ->off+8<=32 ->Yl z(YhU log i)off=Yl s(YhU log i)off.
Proof.
intros J N Room Fit T K O At Run;pose proof(Yd35 s log n J N)as Addr.
unfold Ye33 in At,Run.
destruct(YDA _ _ _ _ _ _ _ _ _ At Run)as(slot&last&Read&Sh&In&Ev);rewrite Addr in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&fin&E&Body& ->);rewrite Addr in E;injection E as<-;rewrite Ev in Body;injection Body as<-.
set(en:=set_var(strlit "r")(ValWord(YhU log n))s)in*.
destruct(YzS log n Room Fit)as(Pos&End).
destruct(Ye32 root start en last deleting tail(YhU log n)table copy flag old ret ltac:(lia)ltac:(apply YaS)ltac:(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T)ltac:(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K)ltac:(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O)In Ev)as(z&Next&Final&Names&Payload&Away).
exists z,last;refine(conj Next(conj Final(conj eq_refl(conj Names(conj Payload _))))).
intros i off Earlier Size;destruct(YzS log i ltac:(lia)Fit)as(I&Ei).
unfold Yl;apply Away;unfold Yd30;rewrite Yq by lia;lia.
Qed.
End Qarv.
Module QW6.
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
Import QN QT QU Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qae Qad Qbe Qr7 Qaa QaQ QuT QCA.
Theorem Ye35 {F}(s t:state 64 F)l width cap frame rv:code s=Yi ->Yn s l ->w2n l<=w2n Yy ->Ya s(strlit "esz")(n2w width) ->Ya s(strlit "cap")(n2w cap) ->0<width ->0<cap ->width*cap<dimword 64 -> (forall a,cells frame a ->w2n a+8<=w2n l) ->evaluate(Yh guestFn_lst_new,s)=(Some(panSem.Return rv),t) ->exists data hp,rv=ValWord l/\w2n l+24<=w2n data/\Yn t hp/\w2n data+cap*width<=w2n hp<=w2n Yy/\ YDM t l data hp 0 cap width frame.
Proof.
intros C Hp Limit Width Cap Wpos Cpos Fit Older Run.
destruct(YdJo s t l rv C Hp Limit Run)as(w&k&A&B&Stop&Room& -> &Header&Words).
unfold Ya in Width,Cap,A,B;rewrite Width in A;rewrite Cap in B;injection A as<-;injection B as<-.
set(data:=Yac l(n2w 24))in*;set(hp:=Yac data((n2w width*n2w cap)%w))in*.
rewrite word_mul_n2w,w2n_n2w,N.mod_small in Room by exact Fit.
exists data,hp;split;[reflexivity|split;[exact(proj1 Header)|split;[exact Stop|split;[rewrite N.mul_comm;exact Room|]]]].
split;[exact Words|split;[lia|split;[exact Cpos|split;[exact Wpos|split;[nia|]]]]].
intros a A;specialize(Older a A);split;[lia|split;[left;lia|]].
intros off In Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq;destruct In as[<-|[<-|[<-|[]]]];pose proof(w2n_lt data);lia.
Qed.
End QW6.
Module QHH.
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
Import QN QT QU Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qae Qad Qbe Qr7 QaQ Qgw QCA Qxp.
Definition YLA {F}(s:state 64 F)out l data used slots width:=YeR s l data used slots/\used<=slots/\0<slots/\0<width/\w2n l+24<=w2n data/\ YdUm out l 24/\YdUm out data(slots*width).
Theorem Ye36 {F}(s t:state 64 F)l width cap rv:code s=Yi ->Yn s l ->w2n l<=w2n Yy ->Ya s(strlit "esz")(n2w width) ->Ya s(strlit "cap")(n2w cap) ->0<width ->0<cap ->width*cap<dimword 64 ->evaluate(Yh guestFn_lst_new,s)=(Some(panSem.Return rv),t) ->exists data stop,rv=ValWord l/\Yn t stop/\w2n l+24<=w2n data/\w2n data+cap*width<=w2n stop<=w2n Yy/\ forall out,w2n stop<=w2n out \/w2n out+96<=w2n l ->YLA t out l data 0 cap width.
Proof.
intros C Hp Limit Width Cap Wpos Cpos Fit Run.
destruct(YdJo s t l rv C Hp Limit Run)as(w&k&A&B&Stop&Room& -> &Header&Words).
unfold Ya in Width,Cap,A,B;rewrite Width in A;rewrite Cap in B;injection A as<-;injection B as<-.
set(data:=Yac l(n2w 24))in*;set(stop:=Yac data((n2w width*n2w cap)%w))in*.
rewrite word_mul_n2w,w2n_n2w,N.mod_small in Room by exact Fit.
exists data,stop;split;[reflexivity|split;[exact Stop|split;[exact(proj1 Header)|split;[rewrite N.mul_comm;exact Room|]]]].
intros out Order;split;[exact Words|split;[lia|split;[exact Cpos|split;[exact Wpos|split;[exact(proj1 Header)|]]]]].
unfold YdUm;rewrite N.mul_comm;intuition lia.
Qed.
End QHH.
Module QWJ.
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
Import QN QT QU QZ QaK Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qbe Qr7 Qaa QaQ Qgw QHH QaK QZ.
Definition Ye37(l data:word 64)(count cap:N):heap_assertion.
Proof.
refine {|cells:=fun a=>exists off,List.In off[0;8;16] /\a=(l+n2w off)%w;holds:=fun m=>m(l+n2w 0)%w=panSem.Word data/\m(l+n2w 8)%w=panSem.Word(n2w count) /\m(l+n2w 16)%w=panSem.Word(n2w cap)|}.
intros m m' Same(D&Nn&K);split;[rewrite Same;[exact D|exists 0;cbn;auto]|split;rewrite Same;[exact Nn|exists 8;cbn;auto|exact K|exists 16;cbn;auto]].
Defined.
Definition Ye38(ad:word 64)off l data count cap:=YbCM(Yjx(ad+n2w off)%w(panSem.Word l))(Ye37 l data count cap).
Theorem Ye39 {F}(s t:state 64 F)out ad off l data count cap width:Ya s(strlit "ad")ad ->Ya s(strlit "l")l ->off+8<=40 ->w2n ad+40<=w2n l ->YLA s out l data count cap width ->evaluate(Store(increment(strlit "ad")(n2w off))(Var Local(strlit "l")),s)=(None,t) ->holds(Ye38 ad off l data count cap)(memory t) /\YLA t out l data count cap width.
Proof.
intros A L Small Before Layout Put;pose proof Layout as(Words&Rest).
destruct(YbT s t _(Var Local(strlit "l"))_ l(Ybj s _ _(n2w off)A)L Put)as(_&Field&Other).
assert(Away:forall i,List.In i[0;8;16] ->(l+n2w i)%w<>(ad+n2w off)%w).
{ intros i Member Eq;apply(f_equal w2n)in Eq;destruct Layout as(_&_&_&_&Below&_);destruct Member as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by(pose proof(w2n_lt data);lia);lia. }
assert(Post:YeR t l data count cap).
{ destruct Words as(D&Nn&K);unfold YeR,Yl;rewrite !Other;auto;apply Away;cbn;auto. }
split;[|exact(conj Post Rest)].
split;[|exact(conj Field Post)].
intros x -> (i&Member&Eq);exact(Away i Member(eq_sym Eq)).
Qed.
Theorem Ye3A {F}(s t:state 64 F)out ad off l data count cap width:holds(Ye38 ad off l data count cap)(memory s) ->YLA s out l data count cap width -> (forall a,cells(Ye38 ad off l data count cap)a ->memory t a=memory s a) ->Yl t ad off=panSem.Word l/\YLA t out l data count cap width.
Proof.
intros Owned(_&Rest)Frame;destruct(holds_local _ _ _ Frame Owned)as(_&Field&Words);exact(conj Field(conj Words Rest)).
Qed.
End QWJ.
Module QZ5.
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
Import QN QT QU QZ QaK QaO Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qae Qad Qbe Qr7 Qaa QaQ QaK QZ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT Qcq Qaa.
Definition Ye3B off:=Store(increment(strlit "ad")(n2w off))(Var Local(strlit "t")).
Lemma Ye3C {F}(s t:state 64 F)ad tab stop off:Ya s(strlit "ad")ad ->Ya s(strlit "t")tab ->off+8<=40 ->w2n ad+40<=w2n tab ->Yzs s tab stop 32 32 ->evaluate(Ye3B off,s)=(None,t) ->YCS t ad tab stop(Build_record_table off 32 32 4) /\globals t=globals s/\locals t=locals s/\ forall a,a<>(ad+n2w off)%w ->memory t a=memory s a.
Proof.
intros A T Small Below(Hp&Al&Bounds&Layout)Run.
destruct(YbT s t _(Var Local(strlit "t"))_ tab(Ybj s _ _(n2w off)A)T Run)as(D&Field&Other).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom;pose proof(Ybr _ _ _ _ Run)as Bind.
split;[split;[split;[rewrite Dom;exact D|exact Field]|split;[exact(proj1 Bounds)|]]|tauto].
apply(YQC s t stop stop tab 32 32 YBT Layout(N.le_refl _)Dom).
intros i I;unfold Yl;apply Other;intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt stop);lia);lia.
Qed.
Definition Ye3D:list(exp 64):=YI6 32 4.
Lemma Ye3E {F}(s t:state 64 F)tab b ls sh rv:mapped s ->Yn s tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yy ->aligned 3 tab ->QJ.entry_call s(strlit "htab_new")Ye3D b ls sh ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return rv),t) ->rv=ValWord tab/\exists stop,Yzs t tab stop 32 32/\forall a,w2n a+8<=w2n tab ->memory t a=memory s a.
Proof.
intros M H Low High Al(vs&A&Look&Tick)Run.
cbn[Ye3D YI6 extra.OPT_MMAP eval]in A;injection A as<-.
assert(Decl:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(Y6v entry t tab 32 32 4 rv M H Low High Al ltac:(vm_compute;reflexivity)eq_refl eq_refl Run)as(-> &stop&New).
split;[reflexivity|exists stop;split;[exact New|intros a Bound;exact(YbkA entry t tab _ a M H High Bound Run)]].
Qed.
End QZ5.
Module QZA.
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
Import QN QT QU Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qae Qad Qbe Qr7 QaB QaQ QJ Qbj Qab.
Import alignment.
Import Parameters.
Import Qha QaT Qcq QZ5 QdR Qfv.
Definition Ye3F {F}(s t:state 64 F)off ad tab stop:=mapped t/\Yn t stop/\aligned 3 stop/\Ya t(strlit "ad")ad/\w2n tab+88<=w2n stop<=w2n Yy/\ YCS t ad tab stop(Build_record_table off 32 32 4) /\forall a,w2n a+8<=w2n tab ->a<>(ad+n2w off)%w ->memory t a=memory s a.
Lemma Ye3G {F}(s writer t:state 64 F)off ad tab stop:mapped writer ->Ya writer(strlit "ad")ad ->Ya writer(strlit "t")tab ->off+8<=40 ->w2n ad+40<=w2n tab ->Yzs writer tab stop 32 32 ->(forall a,w2n a+8<=w2n tab ->memory writer a=memory s a) ->evaluate(Ye3B off,writer)=(None,t) ->Ye3F s t off ad tab stop.
Proof.
intros M A T Small Old New Prior Put;pose proof New as(H&Al&Size&_).
destruct(Ye3C writer t ad tab stop off A T Small Old New Put)as(Owned&G&L&Keep).
split;[exact(YI _ writer _ _ Put M)|split;[unfold Yn;rewrite G;exact H|split;[exact Al|split;[unfold Ya;rewrite L;exact A|split;[exact Size|split;[exact Owned|]]]]]].
intros a Low Away;rewrite Keep by exact Away;exact(Prior a Low).
Qed.
Definition Ye3H off p:prog 64:=DecCall(strlit "t")One(strlit "htab_new")Ye3D(Seq(Ye3B off)p).
Definition Ye3I off p:prog 64:=Seq(YboE 32 4)(Seq(Ye3B off)p).
Lemma Ye3J {F}(s t:state 64 F)off p ad tab ret:mapped s ->Yn s tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yy ->aligned 3 tab ->Ya s(strlit "ad")ad ->off+8<=40 ->w2n ad+40<=w2n tab ->evaluate(Ye3H off p,s)=(Some(panSem.Return ret),t) ->exists u fin stop,reached(Ye3H off p)s p u/\Ye3F s u off ad tab stop/\evaluate(p,u)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin.
Proof.
intros M H Low High Al A Small Old Run;pose proof(Y2h _ _ _ _ _ s t ret Run)as Tick.
destruct(Yfw _ _ _ _ _ _ _ _ _ _(reached_root(Ye3H off p)s)Run)as(vs&b&ls&rt&val&z&fin&Args&Look&Enter&Get&At&Body&EndMem&_).
assert(Entry:QJ.entry_call s(strlit "htab_new")Ye3D b ls rt)by(exists vs;repeat split;try assumption;lia).
destruct(Ye3E s z tab b ls rt val M H Low High Al Entry Get)as(-> &stop&New&Prior).
destruct(YaG(Ye3B off)p _ _ _ eq_refl Body)as(u&Put&Tail).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in*end.
assert(Aw:Ya writer(strlit "ad")ad)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A).
assert(T:Ya writer(strlit "t")tab)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
exists u,fin,stop;split;[exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Put))|split;[exact(Ye3G s writer u off ad tab stop(YI _ _ _ _ Get M)Aw T Small Old New Prior Put)|split;[exact Tail|exact EndMem]]].
Qed.
Lemma Ye3K {F}(s t:state 64 F)off p ad tab ret:mapped s ->Yn s tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yy ->aligned 3 tab ->Ya s(strlit "ad")ad ->off+8<=40 ->w2n ad+40<=w2n tab ->evaluate(Ye3I off p,s)=(Some(panSem.Return ret),t) ->exists u stop,reached(Ye3I off p)s p u/\Ye3F s u off ad tab stop/\evaluate(p,u)=(Some(panSem.Return ret),t).
Proof.
intros M H Low High Al A Small Old Run.
destruct(YaG(YboE 32 4)_ _ _ _ eq_refl Run)as(mid&Call&Rest).
destruct(YaG(Ye3B off)p _ _ _ eq_refl Rest)as(u&Put&Tail).
destruct(YboF s mid tab 32 32 4 M H Low High Al ltac:(vm_compute;reflexivity)Call)as(T& (stop&New) &Prior).
destruct(Ydh s mid(Some(strlit "t"))_ _ Call)as(b&ls&sh&v&fin&Entry&E&Frame&Loc).
assert(Am:Ya mid(strlit "ad")ad)by(unfold Ya;rewrite Loc;cbn[YFM];rewrite FLOOKUP_UPDATE;exact A).
exists u,stop;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Call)]|exact(seq_right_run _ _ _ _ Put)]|split;[exact(Ye3G s mid u off ad tab stop(YI _ _ _ _ Call M)Am T Small Old New Prior Put)|exact Tail]].
Qed.
End QZA.
Module Qarw.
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
Import QN QT QU QaK QaO Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qae Qad Qbe Qr7 QaQ QHH QaK QzK QWJ QJ Qbj Qab.
Definition Ye3L width cap:list(exp 64):=[Const(n2w width);Const(n2w cap)].
Lemma Ye3M {F}(s t:state 64 F)width cap b ls sh l rv:mapped s ->Yn s l ->w2n l<=w2n Yy ->0<width ->0<cap ->width*cap<dimword 64 ->QJ.entry_call s(strlit "lst_new")(Ye3L width cap)b ls sh ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return rv),t) ->exists data stop,rv=ValWord l/\Yn t stop/\w2n l+24<=w2n data/\w2n data+cap*width<=w2n stop<=w2n Yy/\ (forall a,w2n a+8<=w2n l ->memory t a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l ->YLA t out l data 0 cap width.
Proof.
intros M Hp Limit W K Fit(vs&A&Look&Tick)Run;pose proof(proj1 M)as C.
cbn[Ye3L extra.OPT_MMAP eval]in A;injection A as<-.
assert(Decl:FLOOKUP Yi(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(Ye36 entry t l width cap rv C Hp Limit eq_refl eq_refl W K Fit Run)as(data&stop& -> &End&Below&Span&New).
exists data,stop;split;[reflexivity|split;[exact End|split;[exact Below|split;[exact Span|split;[|exact New]]]]].
intros a Low;exact(YdJn entry t l _ a M Hp Limit Low Run).
Qed.
Definition Ye3N off:=Store(increment(strlit "ad")(n2w off))(Var Local(strlit "l")).
Theorem Ye3O {F}(s u t:state 64 F)width cap off l ad:mapped s ->Yn s l ->w2n l<=w2n Yy ->Ya s(strlit "ad")ad ->w2n ad+40<=w2n l ->off+8<=40 ->0<width ->0<cap ->width*cap<dimword 64 ->evaluate(Call(Some(Some(Local,strlit "l"),None))(strlit "lst_new")(Ye3L width cap),s)=(None,u) ->evaluate(Ye3N off,u)=(None,t) ->exists data stop,Yn t stop/\Ya t(strlit "ad")ad/\w2n l+24<=w2n data/\w2n data+cap*width<=w2n stop<=w2n Yy/\ (forall a,w2n a+8<=w2n l ->a<>(ad+n2w off)%w ->memory t a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l ->holds(Ye38 ad off l data 0 cap)(memory t) /\YLA t out l data 0 cap width.
Proof.
intros C Hp Limit Ad Before Small W K Fit Make Put.
destruct(Ydh s u(Some(strlit "l"))_ _ Make)as(b&ls&sh&rv&z&Entry&Run&Same&Loc).
destruct(Ye3M s z width cap b ls sh l rv C Hp Limit W K Fit Entry Run)as(data&stop& -> &End&Below&Span&Old&New).
assert(L:Ya u(strlit "l")l)by(unfold Ya;rewrite Loc;cbn[YFM];rewrite FLOOKUP_UPDATE;reflexivity).
assert(A:Ya u(strlit "ad")ad)by(unfold Ya;rewrite Loc;cbn[YFM];rewrite FLOOKUP_UPDATE;exact Ad).
destruct(Ybr _ _ _ _ Put)as(LocT&GT).
assert(Ht:Yn t stop).
{ unfold Yn;rewrite GT;change(Yn(Yj u)stop);rewrite Same;exact End. }
assert(At:Ya t(strlit "ad")ad)by(unfold Ya;rewrite LocT;exact A).
exists data,stop;split;[exact Ht|split;[exact At|split;[exact Below|split;[exact Span|split]]]].
- intros a Low Away;destruct(YbT u t _(Var Local(strlit "l"))_ l(Ybj u _ _(n2w off)A)L Put)as(_&_&Cells).
rewrite Cells by exact Away;rewrite(f_equal(fun x=>memory x a)Same:memory u a=memory z a);exact(Old a Low).
- intros out Order.
refine(Ye39 u t out ad off l data 0 cap width A L Small Before _ Put).
change(YLA(Yj u)out l data 0 cap width);rewrite Same;exact(New out Order).
Qed.
End Qarw.
Module Qarx.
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
Import QN QT QU QaK QaO Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qae Qad Qbe Qr7 QaB QaQ QHH QaK QWJ QJ Qab Qarw QdR Qfv.
Definition Ye3P {F}(s t:state 64 F)width cap off l ad data stop:=mapped t/\Yn t stop/\Ya t(strlit "ad")ad/\w2n l+24<=w2n data/\w2n data+cap*width<=w2n stop<=w2n Yy/\ (forall a,w2n a+8<=w2n l ->a<>(ad+n2w off)%w ->memory t a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l ->holds(Ye38 ad off l data 0 cap)(memory t) /\YLA t out l data 0 cap width.
Definition Ye3Q width cap off p:prog 64:=Seq(Call(Some(Some(Local,strlit "l"),None))(strlit "lst_new")(Ye3L width cap))(Seq(Ye3N off)p).
Definition Ye3R width cap off p:prog 64:=DecCall(strlit "l")One(strlit "lst_new")(Ye3L width cap)(Seq(Ye3N off)p).
Lemma Ye3S {F}(s t:state 64 F)width cap off p l ad ret:mapped s ->Yn s l ->w2n l<=w2n Yy ->Ya s(strlit "ad")ad ->w2n ad+40<=w2n l ->off+8<=40 ->0<width ->0<cap ->width*cap<dimword 64 ->evaluate(Ye3Q width cap off p,s)=(Some(panSem.Return ret),t) ->exists u data stop,reached(Ye3Q width cap off p)s p u/\Ye3P s u width cap off l ad data stop/\evaluate(p,u)=(Some(panSem.Return ret),t).
Proof.
intros M H High A Old Small W K Fit Run.
destruct(YaG(Call(Some(Some(Local,strlit "l"),None))(strlit "lst_new")(Ye3L width cap))_ _ _ _ eq_refl Run)as(mid&Call&Rest).
destruct(YaG(Ye3N off)p _ _ _ eq_refl Rest)as(u&Put&Tail).
destruct(Ye3O s mid u width cap off l ad M H High A Old Small W K Fit Call Put)as(data&stop&Post).
exists u,data,stop;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Call)]|exact(seq_right_run _ _ _ _ Put)]|split;[split;[exact(YI _ mid _ _ Put(YI _ s _ _ Call M))|exact Post]|exact Tail]].
Qed.
Lemma Ye3T {F}(s t:state 64 F)width cap off p l ad ret:mapped s ->Yn s l ->w2n l<=w2n Yy ->Ya s(strlit "ad")ad ->w2n ad+40<=w2n l ->off+8<=40 ->0<width ->0<cap ->width*cap<dimword 64 ->evaluate(Ye3R width cap off p,s)=(Some(panSem.Return ret),t) ->exists u fin data stop,reached(Ye3R width cap off p)s p u/\Ye3P s u width cap off l ad data stop/\evaluate(p,u)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin.
Proof.
intros M H High A Old Small W K Fit Run.
pose proof(Y2h _ _ _ _ _ s t ret Run)as Tick.
destruct(Yfw _ _ _ _ _ _ _ _ _ _(reached_root(Ye3R width cap off p)s)Run)as(vs&b&ls&rt&val&z&fin&Args&Look&Enter&Get&At&Body&EndMem&_).
assert(Entry:QJ.entry_call s(strlit "lst_new")(Ye3L width cap)b ls rt)by(exists vs;repeat split;try assumption;lia).
destruct(Ye3M s z width cap b ls rt l val M H High W K Fit Entry Get)as(data&stop& -> &End&Below&Span&Older&New).
destruct(YaG(Ye3N off)p _ _ _ eq_refl Body)as(u&Put&Tail).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in*end.
assert(Aw:Ya writer(strlit "ad")ad)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A).
assert(L:Ya writer(strlit "l")l)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ybr _ _ _ _ Put)as(Loc&G).
assert(Hp:Yn u stop)by(unfold Yn;rewrite G;exact End).
assert(Au:Ya u(strlit "ad")ad)by(unfold Ya;rewrite Loc;exact Aw).
exists u,fin,data,stop;split;[exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Put))|split;[|split;[exact Tail|exact EndMem]]].
split;[exact(YI _ writer _ _ Put(YI _ _ _ _ Get M))|].
split;[exact Hp|split;[exact Au|split;[exact Below|split;[exact Span|split]]]].
- intros a Low Away;destruct(YbT writer u _(Var Local(strlit "l"))_ l(Ybj writer _ _(n2w off)Aw)L Put)as(_&_&Cells).
rewrite Cells by exact Away;exact(Older a Low).
- intros out Order;exact(Ye39 writer u out ad off l data 0 cap width Aw L Small Old(New out Order)Put).
Qed.
End Qarx.
Module QWV.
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
Import QN QT QU Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qae Qad Qbe Qr7 Qaa QaQ QHH QWJ QJ Qab QY Qarx.
Definition YZ0:prog 64:=Seq(Call(Some(None,None))(strlit "htab_set")[Var Global(strlit "bal_accounts");Var Local(strlit "addr");Var Local(strlit "ad")])(panLang.Return(Var Local(strlit "ad"))).
Definition Ye3U:=Ye3R 40 4 16(Ye3Q 16 4 24(Ye3Q 24 2 32 YZ0)).
Definition Ye3V {F}(s:state 64 F)out ad off l data cap width:=holds(Ye38 ad off l data 0 cap)(memory s) /\YLA s out l data 0 cap width.
Lemma Ye3W {F}(s t:state 64 F)w k off l ad data stop oldoff oldlist olddata cap width out:Ye3P s t w k off l ad data stop ->off+8<=40 ->oldoff+8<=40 ->oldoff<>off ->w2n ad+40<=w2n oldlist ->w2n oldlist+24<=w2n l ->Ye3V s out ad oldoff oldlist olddata cap width ->Ye3V t out ad oldoff oldlist olddata cap width.
Proof.
intros(_&_&_&Below&Span&Older&_)NewOff OldOff Diff Order Low(Owned&Layout).
assert(Frame:forall a,cells(Ye38 ad oldoff oldlist olddata 0 cap)a ->memory t a=memory s a).
{ intros a[->|(j&In& ->)];apply Older.
- rewrite Yq by(pose proof(w2n_lt l);lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt l);lia);lia.
- destruct In as[<-|[<-|[<-|[]]]];rewrite Yq by(pose proof(w2n_lt l);lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;destruct In as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by(pose proof(w2n_lt l);lia);lia. }
split;[exact(holds_local _ _ _ Frame Owned)|exact(proj2(Ye3A s t out ad oldoff oldlist olddata 0 cap width Owned Layout Frame))].
Qed.
Theorem Ye3X {F}(s t:state 64 F)ad l ret:mapped s ->Yn s l ->w2n l<=w2n Yy ->Ya s(strlit "ad")ad ->w2n ad+40<=w2n l ->evaluate(Ye3U,s)=(Some(panSem.Return ret),t) ->exists(caller fin:state 64 F)nonce code balance_data nonce_data code_data stop,reached Ye3U s YZ0 caller/\evaluate(YZ0,caller)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin/\mapped caller/\Ya caller(strlit "ad")ad/\Yn caller stop/\ w2n l+24<=w2n balance_data/\w2n balance_data+160<=w2n nonce/\ w2n nonce+24<=w2n nonce_data/\w2n nonce_data+64<=w2n code/\ w2n code+24<=w2n code_data/\w2n code_data+48<=w2n stop<=w2n Yy/\ (forall a,w2n a+8<=w2n l ->(forall off,List.In off[16;24;32] ->a<>(ad+n2w off)%w) ->memory caller a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l ->Ye3V caller out ad 16 l balance_data 4 40/\ Ye3V caller out ad 24 nonce nonce_data 4 16/\Ye3V caller out ad 32 code code_data 2 24.
Proof.
intros M H High A Old Run.
destruct(Ye3T s t 40 4 16 _ l ad ret M H High A Old ltac:(lia)ltac:(lia)ltac:(lia)ltac:(change(dimword 64)with 18446744073709551616;lia)Run)as(u&fin&bd&nonce&P1&First&Rest&Mem).
pose proof First as(Mu&Hu&Au&Hd1&Span1&_);change(w2n bd+160<=w2n nonce<=w2n Yy)in Span1.
destruct(Ye3S u fin 16 4 24 _ nonce ad ret Mu Hu(proj2 Span1)Au ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(change(dimword 64)with 18446744073709551616;lia)Rest)as(v&nd&code&P2&Second&More).
pose proof Second as(Mv&Hv&Av&Hd2&Span2&_);change(w2n nd+64<=w2n code<=w2n Yy)in Span2.
destruct(Ye3S v fin 24 2 32 YZ0 code ad ret Mv Hv(proj2 Span2)Av ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(change(dimword 64)with 18446744073709551616;lia)More)as(caller&cd&stop&P3&Third&Last).
pose proof Third as(Mc&Hc&Ac&Hd3&Span3&_);change(w2n cd+48<=w2n stop<=w2n Yy)in Span3.
exists caller,fin,nonce,code,bd,nd,cd,stop;split;[exact(reached_trans _ _ _ _ _ _ P1(reached_trans _ _ _ _ _ _ P2 P3))|].
split;[exact Last|split;[exact Mem|split;[exact Mc|split;[exact Ac|split;[exact Hc|]]]]].
split;[exact Hd1|split;[exact(proj1 Span1)|split;[exact Hd2|split;[exact(proj1 Span2)|split;[exact Hd3|split;[exact Span3|]]]]]].
split.
{ intros a Low Away;destruct First as(_&_&_&_&_&F1&_);destruct Second as(_&_&_&_&_&F2&_);destruct Third as(_&_&_&_&_&F3&_).
rewrite F3,F2,F1;try reflexivity;first[lia|apply Away;cbn;auto]. }
intros out Order;pose proof First as(_&_&_&_&_&_&B);pose proof Second as(_&_&_&_&_&_&Nn);pose proof Third as(_&_&_&_&_&_&C).
pose proof(B out ltac:(intuition lia))as LB;pose proof(Nn out ltac:(intuition lia))as LN;pose proof(C out ltac:(intuition lia))as LC.
assert(Bv:Ye3V v out ad 16 l bd 4 40)by(eapply Ye3W;[exact Second|lia|lia|discriminate|exact Old|lia|exact LB]).
split;[eapply Ye3W;[exact Third|lia|lia|discriminate|exact Old|lia|exact Bv]|split;[|exact LC]].
eapply Ye3W;[exact Third|lia|lia|discriminate|lia|lia|exact LN].
Qed.
End QWV.
Module QWq.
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
Import QN QT Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qf0 Qab QaQ QJ.
Definition Ye3Y f:=f=strlit "htab_new" \/f=strlit "lst_new".
Definition Ye3Z f:=Ye3Y f \/f=strlit "htab_set".
Definition Ye3a(p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition YDp:=match Ye3a(Yh guestFn_bal_ensure_account)with Seq _ p=>p|_=>Skip end.
Definition Y9X:=Ye3a YDp.
Section Fields.
Context {F:Type} (root:prog 64)(start:state 64 F)(ad a:word 64).
Hypothesis Code:code start=Yi.
Hypothesis Low:w2n a+8<=w2n ad.
Hypothesis Cap:w2n ad+40<=dimword 64.
Hypothesis Writers:forall f(vs:list(panSem.v 64))b ls rt en u val,Ye3Z f ->lookup_code Yi f vs=Some(b,(ls,rt)) ->reached root start b en ->evaluate(b,en)=(Some(panSem.Return val),u) ->memory u a=memory en a.
End Fields.
End QWq.
Module Qary.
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
Import QN QT Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qbe Qr7 QaQ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT Qcq.
Import Qde QhU.
Definition Ye3b {F}(s:state 64 F)tab bound size stride:=YBI s bound tab size stride YBT \/YJk s bound tab size stride(fun _ _ _ _=>True).
End Qary.
Module Q2y.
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
Import QN QT QU QZ Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qae Qad Qbe Qr7 Qaa QaQ QZ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT Qcq Qaa QY QZA QWV QWq.
Lemma Ye3c {F}(s t:state 64 F)ad tab stop next off(writes:list N):mapped s ->mapped t ->YCS s ad tab stop(Build_record_table off 32 32 4) ->off+8<=40 ->w2n ad+40<=w2n tab ->w2n stop<=w2n next ->~List.In off writes -> (forall j,List.In j writes ->j+8<=40) -> (forall a,w2n a+8<=w2n stop ->(forall j,List.In j writes ->a<>(ad+n2w j)%w) ->memory t a=memory s a) ->YCS t ad tab next(Build_record_table off 32 32 4).
Proof.
intros Ms Mt((Domain&Field) &Bounds&Table)Small Above Grow Diff Which Stable.
assert(Dom:memaddrs t=memaddrs s)by(rewrite(proj2 Ms);exact(proj2 Mt)).
split;[split;[rewrite Dom;exact Domain|]|split;[lia|]].
- unfold Yl;cbn[record_offset];rewrite Stable;[exact Field|rewrite Yq by(pose proof(w2n_lt tab);lia);lia|].
intros j J Eq;pose proof(Which j J)as Size;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt tab);lia).
assert(j=off)by lia;subst;contradiction.
- apply(YQC s t stop next tab 32 32 YBT Table Grow Dom).
intros i I;unfold Yl;rewrite Stable;[reflexivity|rewrite Yq by(pose proof(w2n_lt stop);lia);lia|].
intros j J Eq;pose proof(Which j J)as Size;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt stop);lia);lia.
Qed.
Example ensure_fields_schedule:Y9X=Ye3H 0(Ye3I 8 Ye3U).
Proof. reflexivity. Qed.
Definition Ye3d {F}(s:state 64 F)out ad tab1 tab2 l1 l2 l3 d1 d2 d3 stop:=YCS s ad tab1 stop(Build_record_table 0 32 32 4) /\YCS s ad tab2 stop(Build_record_table 8 32 32 4) /\ Ye3V s out ad 16 l1 d1 4 40/\Ye3V s out ad 24 l2 d2 4 16/\Ye3V s out ad 32 l3 d3 2 24.
Theorem Ye3e {F}(s t:state 64 F)ad tab1 ret:mapped s ->Yn s tab1 ->sourceBase<=w2n tab1 ->w2n tab1<=w2n Yy ->aligned 3 tab1 ->Ya s(strlit "ad")ad ->w2n ad+40<=w2n tab1 ->evaluate(Y9X,s)=(Some(panSem.Return ret),t) ->exists(caller fin:state 64 F)tab2 l1 l2 l3 d1 d2 d3 stop,reached Y9X s YZ0 caller/\evaluate(YZ0,caller)=(Some(panSem.Return ret),fin) /\ Yj t=Yj fin/\mapped caller/\Ya caller(strlit "ad")ad/\Yn caller stop/\w2n tab1+88<=w2n tab2/\w2n tab2+88<=w2n l1/\ w2n l1+24<=w2n d1/\w2n d1+160<=w2n l2/\w2n l2+24<=w2n d2/\w2n d2+64<=w2n l3/\w2n l3+24<=w2n d3/\w2n d3+48<=w2n stop<=w2n Yy/\ (forall a,w2n a+8<=w2n ad ->memory caller a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l1 ->Ye3d caller out ad tab1 tab2 l1 l2 l3 d1 d2 d3 stop.
Proof.
intros M H Low High Al A Old Run;rewrite ensure_fields_schedule in Run.
destruct(Ye3J s t 0 _ ad tab1 ret M H Low High Al A ltac:(lia)Old Run)as(u&fin1&tab2&P1& (Mu&Hu&Au&AdU&Space1&T1&Keep1) &Tail1&Mem).
destruct(Ye3K u fin1 8 _ ad tab2 ret Mu Hu ltac:(lia) (proj2 Space1)Au AdU ltac:(lia)ltac:(lia)Tail1)as(v&l1&P2& (Mv&Hv&Av&AdV&Space2&T2&Keep2) &Tail2).
destruct(Ye3X v fin1 ad l1 ret Mv Hv(proj2 Space2)AdV ltac:(lia)Tail2)as(caller&fin&l2&l3&d1&d2&d3&stop&P3&Publish&Exit&Mc&AdC&Hc&L1&S1&L2&S2&L3&S3&Keep3&Lists).
assert(T1v:YCS v ad tab1 l1(Build_record_table 0 32 32 4)).
{ apply(Ye3c u v ad tab1 tab2 l1 0[8]Mu Mv T1);try lia;try solve[cbn;intuition lia].
intros a Bound Off;apply Keep2;[exact Bound|apply Off;cbn;auto]. }
assert(Carry:forall off tab,(off=0 \/off=8) ->w2n ad+40<=w2n tab ->YCS v ad tab l1(Build_record_table off 32 32 4) ->YCS caller ad tab stop(Build_record_table off 32 32 4)).
{ intros off tab Id Below T;apply(Ye3c v caller ad tab l1 stop off[16;24;32]Mv Mc T);try lia;try solve[cbn;intuition lia];exact Keep3. }
exists caller,fin,tab2,l1,l2,l3,d1,d2,d3,stop;split;[rewrite ensure_fields_schedule;exact(reached_trans _ _ _ _ _ _ P1(reached_trans _ _ _ _ _ _ P2 P3))|].
split;[exact Publish|split;[exact(eq_trans Mem Exit)|split;[exact Mc|split;[exact AdC|split;[exact Hc|]]]]].
split;[lia|split;[lia|split;[exact L1|split;[exact S1|split;[exact L2|split;[exact S2|split;[exact L3|split;[exact S3|]]]]]]]].
split.
{ intros a LowA;assert(Away:forall i,i<=32 ->a<>(ad+n2w i)%w).
{ intros i Bound Eq;rewrite Eq in LowA;rewrite Yq in LowA by(pose proof(w2n_lt tab1);lia);lia. }
rewrite Keep3,Keep2,Keep1;try reflexivity;try lia;try(apply Away;lia).
intros i[<-|[<-|[<-|[]]]];apply Away;lia. }
intros out Order;split;[apply Carry;[now left|exact Old|exact T1v]|split;[apply Carry;[now right|lia|exact T2]|exact(Lists out Order)]].
Qed.
End Q2y.
Module Quw.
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
Import QN QT Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qbe Qr7 QaQ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT Qcq.
Import Qde QhU.
Definition Ye3f {F}(s:state 64 F)tab bound:=YBI s bound tab 20 24 YBT \/YJk s bound tab 20 24(fun _ _ _ _=>True).
Lemma reached_byte_order {F} root(s:state 64 F)p t:reached root s p t ->be t=be s.
Proof.
intros R;induction R as[|q u b v Visit IH Edge];[reflexivity|rewrite<-IH].
destruct Edge;try reflexivity;match goal with Run:evaluate(_,_)=_|- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))end.
Qed.
End Quw.
Module Q45.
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
Import QN QT Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qbe Qr7 Qaa QaQ QWJ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT Qaa QWV.
Lemma Ye3g {F}(s t:state 64 F)out ad off l data cap width(stop:word 64):Ye3V s out ad off l data cap width ->off+8<=40 ->w2n ad+40<=w2n l ->w2n l+24<=w2n stop -> (forall a,w2n ad<=w2n a ->w2n a+8<=w2n stop ->memory t a=memory s a) ->Ye3V t out ad off l data cap width.
Proof.
intros(Owned&Layout)Small Before End Frame.
assert(Keep:forall a,cells(Ye38 ad off l data 0 cap)a ->memory t a=memory s a).
{ intros a[->|(j&In& ->)];[apply Frame;rewrite Yq by(pose proof(w2n_lt l);lia);lia|].
destruct In as[<-|[<-|[<-|[]]]];apply Frame;rewrite Yq by(pose proof(w2n_lt stop);lia);lia. }
split;[exact(holds_local _ _ _ Keep Owned)|exact(proj2(Ye3A s t out ad off l data 0 cap width Owned Layout Keep))].
Qed.
End Q45.
Module QES.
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
Import QN QT QU Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qbe Qr7 QaB QaQ QJ Qbj Qab.
Import alignment.
Import Parameters.
Import Qha QaT.
Import QWV QWq Qev Qag.
Import list.
Lemma Ye3h {F}(s t:state 64 F)rv:code s=Yi ->evaluate(YZ0,s)=(Some(panSem.Return rv),t) ->exists tab key,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\Ya s(strlit "addr")key.
Proof.
intros C Run;destruct(YaG(Call(Some(None,None))_ _)_ _ _ _ eq_refl Run)as(mid&Call&Back).
destruct(Ydh s mid None _ _ Call)as(b&ls&sh&v&z& (vs&Args&Look&Tick) &E&Frame&Loc).
change(extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr");Var Local(strlit "ad")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(globals s)(strlit "bal_accounts"))as[tab|]eqn:T in Args;[|discriminate Args].
destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Args;[|discriminate Args];destruct(FLOOKUP(locals s)(strlit "ad"))as[ad|]in Args;[injection Args as<-|discriminate Args].
assert(Decl:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_&&_)%bool eqn:Shape in Look;[|discriminate Look].
apply Bool.andb_true_iff in Shape as(_&Sh);apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Ty Rest];subst;inversion Rest as[|? ? ? ? Ky Rest2];subst.
destruct tab as[[w]| |];try discriminate Ty;destruct key as[[q]| |];try discriminate Ky;exists w,q;auto.
Qed.
Example accounts_key_preserved:forallb(Qag.entry_ok(strlit "bal_accounts")Yht)(functions guestAst)=true/\keeps_key(strlit "bal_accounts")Yht Y9X=true.
Proof. vm_compute;split;reflexivity. Qed.
End QES.
Module Qarz.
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
Import QN QT QZ Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qbe Qr7 QaQ QHH QZ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT.
Import list.
Local Opaque guestAst.
Import Qef.
Definition Ye3i {F}(s:state 64 F)out ad off width:=exists l data count cap,Yl s ad off=Word l/\YLA s out l data count cap width.
Definition account_lists {F}(s:state 64 F)out ad:=Ye3i s out ad 16 40/\ Ye3i s out ad 24 16/\Ye3i s out ad 32 24.
End Qarz.
Module QCz.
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
Import QN QT QU QQ QaQ Qad QiF Qef Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qeg Qae Qkl Qkb Qab.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC QgU Qau QhU QcH Qde Qvg Qth QZI Qpa QrA.
Definition Ye3j {F}(s t:state 64 F)(segments:word 64->N->Prop):=forall b len a,segments b len ->YD b len a ->memory t a=memory s a.
Definition Ye3k {F}(s:state 64 F)segments(owns:state 64 F->word 64->Prop)value:=forall t,Ye3j s t segments ->owns t value.
Definition Yo6 {F}(s:state 64 F)heap tab size stride segments owns:=YBI s heap tab size stride segments \/ (YJk s heap tab size stride(Yxb segments tab stride) /\ Yhr s tab(n2w size*n2w 8)%w(Ye3k s segments owns)).
Theorem Ye3l {F}(s t:state 64 F)tab heap key value ret size stride lanes segments owns:Yo6 s heap tab size stride segments owns ->Ye3k s segments owns value -> (forall b len,segments b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n heap) -> (forall a,YcI key size a ->exists b len,segments b len/\YD b len a) ->w2n key+size<=dimword 64 ->Yn s heap ->aligned 3 heap ->w2n heap<=w2n Yy ->sourceBase<=w2n tab ->YlI size ->stride=8*lanes ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop,Yn t stop/\aligned 3 stop/\w2n heap<=w2n stop<=w2n Yy/\ Yo6 t stop tab size stride segments owns/\YmE t tab(owns t).
Proof.
intros In New Bounds Query Fit Hp A Limit Base Width Str M T K V Run.
assert(Write:exists stop,Yn t stop/\aligned 3 stop/\w2n heap<=w2n stop<=w2n Yy/\ YJk t stop tab size stride(Yxb segments tab stride) /\ forall b len a,segments b len ->YD b len a ->memory t a=memory s a).
{ destruct In as[Empty|(Live&_)].
- destruct(Ybmh s t tab heap size stride segments key value ret Empty Bounds Hp Limit M T K V Run)as(H&Live&Frame).
exists heap;split;[exact H|split;[exact A|split;[lia|auto]]].
- destruct(Ybmc s t tab heap key value ret size stride lanes segments Live Bounds Query Fit Hp A Limit Base Width Str M T K V Run)as((stop&Ptr&Al&End&Post) &Frame);exists stop;auto 7. }
destruct Write as(stop&Ptr&Al&End&Post&Frame).
assert(Move:forall v,Ye3k s segments owns v ->Ye3k t segments owns v).
{ intros v Old u Next;apply Old;intros b len a Segment Within;rewrite(Next b len a Segment Within);exact(Frame b len a Segment Within). }
assert(Rows:Yhr t tab(n2w size*n2w 8)%w(Ye3k t segments owns)).
{ apply(YbnV s t tab heap size stride segments key value ret _);try assumption;[|apply Move;exact New].
destruct In as[Empty|(Table&Old)];[now left|right;split;[exact Table|exact(YbnW s tab _ _ _ Move Old)]]. }
exists stop;split;[exact Ptr|split;[exact Al|split;[exact End|split;[right;auto|]]]].
apply(YbnU t tab stop size stride _ _ Post).
exact(YbnW t tab _ _ _(fun v Known=>Known t(fun _ _ _ _ _=>eq_refl))Rows).
Qed.
End QCz.
Module QEf.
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
Import QN QT QaQ Qaa QiF Qef Qbg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qeg QdQ Qkl Qkb Qab Qho.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC QgU Qau Qek Qp4 Qfg QZ Qkk Qde QrA Qth.
Lemma table_segments_fit {F}(s:state 64 F)tab ks ns ord pos size stride cap(heap:word 64):YdN s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n heap ->forall b len,Yr5 tab ks ns ord cap stride b len ->w2n b+len<=w2n heap.
Proof.
intros((Nfloor&Nodes&_) &KeyFloor&Keys&_)End b len Cases;destruct Cases as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Import Qnl QCz QaT.
Definition YqW(segments:word 64->N->Prop) (base stop b:word 64)len:=segments b len \/(b=base/\len=w2n stop-w2n base).
Theorem Ye3m {F}(s t:state 64 F)heap stop tab size stride lanes segments owns floor:Yo6 s heap tab size stride segments owns ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->stride=8*lanes ->YlI size ->floor<=w2n tab ->(forall b len,segments b len ->floor<=w2n b/\w2n b+len<=w2n heap) -> (forall a,floor<=w2n a ->w2n a+8<=w2n heap ->memory t a=memory s a) ->Yo6 t stop tab size stride(YqW segments heap stop)owns.
Proof.
intros In Grows Dom Endian Step Width TabFloor Bounds Same.
set(more:=YqW segments heap stop).
assert(Widen:forall ks ns ord pos cap,YdN s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n heap ->Yxb segments tab stride ks ns ord cap ->Yxb more tab stride ks ns ord cap).
{ intros ks ns ord pos cap Layout End Sep b len[Old|(-> & ->)];[exact(Sep b len Old)|].
destruct Layout as((LowN&NR&OR) &LowK&KR&_);unfold YoY;repeat split;right;lia. }
assert(Move:forall v,Ye3k s segments owns v ->Ye3k t more owns v).
{ intros v Owned future Next;apply Owned;intros b len a Old InCell.
rewrite(Next b len a(or_introl Old)InCell);apply Same;destruct InCell;specialize(Bounds b len Old);lia. }
destruct In as[Empty|(Pop&Rows)].
- left;apply(YQC s t heap stop tab size stride more);[|exact Grows|exact Dom|].
destruct Empty as(ks&ns&ord&half&Layout&Head&Root&Min&Ak&An&Ao&End&Sep).
exists ks,ns,ord,half;split;[exact Layout|split;[exact Head|split;[exact Root|split;[exact Min|]]]].
split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|exact(Widen _ _ _ _ _ Layout End Sep)]]]].
intros off O;unfold Yl;apply Same;destruct Empty as(ks&ns&ord&half& ((Nf&Nr&_) &Kf&Kr&_) &_&_&_&_&_&_&End&_);rewrite Yq by(pose proof(w2n_lt ns);lia);lia.
- right.
destruct Pop as(ks&ns&ord&half&pos&next&Sep&Ready&Nx&Twice&Min&Ak&An&Ao&End).
pose proof Ready as((Layout&H) &_).
pose proof Layout as((Floor&NR&OR) &_&_&_&_&_&_&_&Nodes&_).
assert(Ready2:Yxu t tab ks ns ord size stride(2*half)pos next).
{ apply(Ybmg s t tab ks ns ord size stride lanes(2*half)pos next Ready ltac:(lia)Ak Step Width Dom Endian).
intros b len a Seg[In1 In2];pose proof(table_segments_fit s _ _ _ _ _ _ _ _ heap Layout End b len Seg)as Bound.
pose proof Layout as((Tn&No&_) &Tk&Kn&_);destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];apply Same;lia. }
split.
+exists ks,ns,ord,half,pos,next;split;[exact(Widen _ _ _ _ _ Layout End Sep)|split;[exact Ready2|]];repeat split;try assumption;lia.
+pose proof Ready2 as(((_&_&_&_&_&_&_&_&N2&_) &H2) &_).
exists ns,next;split;[exact N2|split;[apply H2;right;left;reflexivity|]].
pose proof(YbnT s tab ns next _ _ Nodes(H 64 next(or_intror(or_introl eq_refl)))Rows)as Records.
intros i v I Tag Val;apply Move.
assert(C:forall k,k<32 ->memory t(Yb6 ns i(n2w k))=memory s(Yb6 ns i(n2w k))).
{ intros k B;assert(O:w2n(n2w k:word 64)=k)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(k<18446744073709551616);lia]).
apply Same;rewrite(YsI ns i(n2w k) (2*half)ltac:(pose proof(w2n_lt ord);lia)ltac:(lia)ltac:(lia)),O;lia. }
apply(Records i v I);unfold YfZ in Tag,Val|- *;[rewrite<-(C 24 ltac:(lia));exact Tag|rewrite<-(C 8 ltac:(lia));exact Val].
Qed.
Theorem Ye3n {F}(s t:state 64 F)heap stop tab size stride lanes segments owns:Yo6 s heap tab size stride segments owns ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->stride=8*lanes ->YlI size -> (forall b len,segments b len ->w2n b+len<=w2n heap) -> (forall a,w2n a+8<=w2n heap ->memory t a=memory s a) ->Yo6 t stop tab size stride(YqW segments heap stop)owns.
Proof.
intros In Grow Dom Byte Step Width Bounds Same.
apply(Ye3m s t heap stop tab size stride lanes segments owns 0 In Grow Dom Byte Step Width(N.le_0_l _)).
- intros b len Seg;exact(conj(N.le_0_l _)(Bounds b len Seg)).
- intros a _;apply Same.
Qed.
End QEf.
Module Qas0.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import QN QT QJ QaQ Qaf Qef Qki Qgj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Q1d QU QZ QlW QaZn Q1b QsX Qab.
Definition Ye3o:=Ysy(map strlit["htab_get";"bal_list_remove_idx";"htab_del"]).
Definition Ye3p p:=p=Yh guestFn_bal_remove_change \/p=Yh guestFn_remove_storage_write.
Lemma Ye3q p:Ye3p p ->cell_body(fun _ _=>false)Ye3o p=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Definition Ye3r {F}(s:state 64 F)(frame:heap_assertion):=exists l data n width,Ya s(strlit "l")l/\Ya s(strlit "esz")(n2w width) /\Yl s l 0=panSem.Word data/\Yl s l 8=panSem.Word(n2w n) /\ 0<width/\width+32<dimword 64/\w2n data+n*width<=dimword 64/\ forall a,cells frame a ->a<>(l+n2w 8)%w/\(w2n a+8<=w2n data \/w2n data+n*width<=w2n a).
Definition Ye3s {F}(en:state 64 F)(frame:heap_assertion):=exists tab nodes order root bytes current cap live tag,Ya en(strlit "t")tab/\YE5 en tab nodes order root bytes current cap live tag/\0<w2n current/\ YiR(cells frame)(Ycyx tab nodes order cap).
Theorem Ye3t {F} root(s t:state 64 F)frame ret:Ye3p root ->code s=Yi -> (forall u,reached root s(Yh guestFn_bal_list_remove_idx)u ->Ye3r u frame) -> (forall u v,reached root s(Yh guestFn_htab_del)u ->evaluate(Yh guestFn_htab_del,u)=(Some(panSem.Return(ValWord(n2w 1))),v) ->Ye3s u frame) ->evaluate(root,s)=(Some(panSem.Return ret),t) ->forall a,cells frame a ->memory t a=memory s a.
Proof.
intros Helper C Rows Deletes Run a Owned.
refine(Ybl7 root s a C(fun _=>false)(fun _ _=>false)Ye3o _ ltac:(intros;discriminate)ltac:(intros;discriminate)_(Ye3q root Helper)_ _ _(reached_root _ _)Run I).
intros f vs body ls rt Allowed Lookup u v rv At E.
apply existsb_exists in Allowed as(g&Member&Eq);apply bool_decide_spec in Eq;subst f.
change(List.In g[strlit "htab_get";strlit "bal_list_remove_idx";strlit "htab_del"])in Member.
pose proof(YN _ _ C _ _ At)as Cu.
destruct Member as[<-|[<-|[<-|[]]]].
- lookup_merge_table_body Lookup(Yh guestFn_htab_get).
exact(YbgE(Yh guestFn_htab_get)u v _ a Cu ltac:(vm_compute;reflexivity) (f_equal snd table_reader_effects)E).
- lookup_merge_table_body Lookup(Yh guestFn_bal_list_remove_idx).
destruct(Rows u At)as(l&data&n&width&L&W&D&Nn&Pos&Small&Fit&Apart).
destruct(Apart a Owned)as(H&A);exact(Ye0E u v l data n width rv Cu L W D Nn Pos Small Fit E a H A).
- lookup_merge_table_body Lookup(Yh guestFn_htab_del).
destruct(classical_dec(rv=ValWord(n2w 1)))as[->|Miss].
+destruct(Deletes u v At E)as(tab&ns&ord&root' &bytes&current&cap&live&tag&T&Index&Pos&Sep).
change(holds(Yjx a(memory u a))(memory v)).
apply(Ycz7 u v tab ns ord root' bytes current cap live tag _ Index Pos Cu T E);[|reflexivity].
intros x ->Hit;exact(Sep a Owned Hit).
+pose proof(YaXm u v rv Cu E Miss)as Same;rewrite(f_equal(@memory 64 F)Same:memory v=memory u);reflexivity.
Qed.
End Qas0.
Module Qas1.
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
Import QN QT QU Qda Qaa QaO QaB QaK Qvb Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qf0 Qab QuT Qam QaQ Qad QaK Qbg Qfv Qak QJ Qaf.
Definition Ye3u:prog 64:=Seq(Store(increment(strlit "e")(n2w 8))(loc "code")) (Seq(Store(increment(strlit "e")(n2w 16))(loc "code_len"))(panLang.Return(Const(n2w 0)))).
Lemma Ye3v {F}(s t:state 64 F)ptr codeval len ret:Ya s(strlit "e")ptr ->Ya s(strlit "code")codeval ->Ya s(strlit "code_len")len ->w2n ptr+24<=w2n Yy ->evaluate(Ye3u,s)=(Some(panSem.Return ret),t) ->forall a,outside_bytes a ptr 24 ->memory t a=memory s a.
Proof.
intros P C L Fit E a Away.
destruct(YaG(Store(increment(strlit "e")(n2w 8))(loc "code"))_ _ _ _ eq_refl E)as(u&Put&Tail).
destruct(Yc4 _ _ _ _ _ _ Tail)as(v&SetLen&End).
pose proof(return_state _ _ _ _ End)as ->.
destruct(YbT s u _(loc "code")_ _(Ybj s _ _(n2w 8)P)C Put)as(_&_&W).
pose proof(proj1(Ybr _ _ _ _ Put))as Loc.
assert(Pu:Ya u(strlit "e")ptr)by(unfold Ya;rewrite Loc;exact P).
assert(Lu:Ya u(strlit "code_len")len)by(unfold Ya;rewrite Loc;exact L).
destruct(YbT u v _(loc "code_len")_ _(Ybj u _ _(n2w 16)Pu)Lu SetLen)as(_&_&V).
change(memory v a=memory s a);rewrite V,W;try reflexivity;intros Eq;subst a;unfold outside_bytes in Away;rewrite Yq in Away by(pose proof(w2n_lt Yy);lia);lia.
Qed.
Definition Ye3w {F}(s t:state 64 F)width(frame:heap_assertion)rv:=exists ptr,rv=ValWord ptr/\w2n ptr+width<=w2n Yy/\forall a,cells frame a ->outside_bytes a ptr width/\memory t a=memory s a.
Definition Ye3x width listarg tail:=DecCall(strlit "ad")One(strlit "bal_ensure_account")[loc "addr"] (DecCall(strlit "e")One(strlit "lst_upsert_idx")[listarg;Const(n2w width);loc "idx"]tail).
Theorem Ye3y {F} root(start s t:state 64 F)frame width listarg tail ret:code start=Yi ->reached root start(Ye3x width listarg tail)s -> (forall u v rv,reached root start(Yh guestFn_bal_ensure_account)u ->evaluate(Yh guestFn_bal_ensure_account,u)=(Some(panSem.Return rv),v) ->forall a,cells frame a ->memory v a=memory u a) -> (forall u v rv l idx,reached root start(Yh guestFn_lst_upsert_idx)u ->Ya u(strlit "l")l ->Ya u(strlit "idx")idx ->Ya u(strlit "esz")(n2w width) ->evaluate(Yh guestFn_lst_upsert_idx,u)=(Some(panSem.Return rv),v) ->Ye3w u v width frame rv) -> (forall(writer fin:state 64 F)ptr,Ya writer(strlit "e")ptr -> (forall k,k<>strlit "e" ->k<>strlit "ad" ->FLOOKUP(locals writer)k=FLOOKUP(locals s)k) ->w2n ptr+width<=w2n Yy ->evaluate(tail,writer)=(Some(panSem.Return ret),fin) ->forall a,outside_bytes a ptr width ->memory fin a=memory writer a) ->evaluate(Ye3x width listarg tail,s)=(Some(panSem.Return ret),t) ->forall a,cells frame a ->memory t a=memory s a.
Proof.
intros C At Ensure Upsert WriteRow Run a Own.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&ad&mid&last&A&Look&Enter&Get&Post&Tail&Exit&_).
assert(Fn:FLOOKUP Yi(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(Yh guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(YN _ _ C _ _ At)Fn Look)as ->.
pose proof(Ensure _ _ ad Enter Get a Own)as Before.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Post Tail)as(vs2&body2&ls2&rt2&slot&z&fin&Args&Look2&Enter2&Push&Post2&Write&End&_).
assert(Decl:FLOOKUP Yi(strlit "lst_upsert_idx")=Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(Yh guestFn_lst_upsert_idx,One)))by(vm_compute;reflexivity).
lazymatch type of Args with extra.OPT_MMAP(eval ?st)[?e;?w;?k]=_=>set(caller:=st)in*;change(extra.OPT_MMAP(eval caller)[listarg;Const(n2w width);loc "idx"]=Some vs2)in Args end.
cbn[extra.OPT_MMAP]in Args;destruct(eval caller listarg)as[listval|]in Args;[|discriminate Args];destruct(eval caller(loc "idx"))as[idx|]in Args;[|discriminate Args];injection Args as<-.
unfold lookup_code in Look2;rewrite(YN _ _ C _ _ Post),Decl in Look2;destruct(_&&_)%bool eqn:Shape in Look2;[injection Look2 as<- <- <-|discriminate Look2].
apply Bool.andb_true_iff in Shape as(_&Sh);apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Tl R1];subst;inversion R1 as[|? ? ? ? Tw R2];subst;inversion R2 as[|? ? ? ? Ti R3];subst.
destruct listval as[[l]| |];try discriminate Tl;destruct idx as[[iw]| |];try discriminate Ti.
destruct(Upsert _ _ _ l iw Enter2 eq_refl eq_refl eq_refl Push)as(ptr& -> &Fit&Keeps).
lazymatch type of Write with evaluate(_,?st)=_=>set(writer:=st)in*end.
assert(Same:forall k,k<>strlit "e" ->k<>strlit "ad" ->FLOOKUP(locals writer)k=FLOOKUP(locals s)k).
{ intros k Ekey Akey;unfold writer,caller;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
destruct(Keeps a Own)as(Away&Prior).
pose proof(WriteRow writer fin ptr(YaS _ _ _)Same Fit Write a Away)as Last.
exact(eq_trans(f_equal(fun x=>memory x a)Exit)(eq_trans(f_equal(fun x=>memory x a)End)(eq_trans Last(eq_trans Prior Before)))).
Qed.
Theorem Ye3z {F} root(start s t:state 64 F)frame codeval len ret:code start=Yi ->reached root start(Yh guestFn_add_code_change)s ->Ya s(strlit "code")codeval ->Ya s(strlit "code_len")len -> (forall u v rv,reached root start(Yh guestFn_bal_ensure_account)u ->evaluate(Yh guestFn_bal_ensure_account,u)=(Some(panSem.Return rv),v) ->forall a,cells frame a ->memory v a=memory u a) -> (forall u v rv l idx,reached root start(Yh guestFn_lst_upsert_idx)u ->Ya u(strlit "l")l ->Ya u(strlit "idx")idx ->Ya u(strlit "esz")(n2w 24) ->evaluate(Yh guestFn_lst_upsert_idx,u)=(Some(panSem.Return rv),v) ->Ye3w u v 24 frame rv) ->evaluate(Yh guestFn_add_code_change,s)=(Some(panSem.Return ret),t) ->forall a,cells frame a ->memory t a=memory s a.
Proof.
intros C At Value Len Ensure Upsert Run.
refine(Ye3y root start s t frame 24 _ Ye3u ret C At Ensure Upsert _ Run).
intros writer fin ptr Slot Bind Fit Write;apply(Ye3v writer fin ptr codeval len ret Slot);try assumption;unfold Ya;rewrite Bind by discriminate;assumption.
Qed.
End Qas1.
Module Qas2.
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
Import QN QT QU Qda Qaa Qvb Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qf0 Qab QuT Qam QaQ Qad QJ.
Import list.
Import Qas1 QdT.
Definition Ye40:prog 64:=Seq(Store(increment(strlit "e")(n2w 8))(loc "post_balance"))(panLang.Return(Const(n2w 0))).
Lemma Ye41 {F}(s t:state 64 F)ptr key payload ret:Ya s(strlit "e")ptr ->FLOOKUP(locals s)key=Some payload ->shape_of payload=Comb[One;One;One;One] ->w2n ptr+40<=w2n Yy ->evaluate(Seq(Store(increment(strlit "e")(n2w 8))(Var Local key))(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t) ->forall a,outside_bytes a ptr 40 ->memory t a=memory s a.
Proof.
intros P Value Shape Fit Run a Away.
destruct(Yc4 _ _ _ _ _ _ Run)as(u&Put&Exit);pose proof(return_state _ _ _ _ Exit)as ->.
assert(Width:forall v,eval s(Var Local key)=Some v ->8*N.of_nat(List.length(flatten v))<=32).
{ intros v E;change(FLOOKUP(locals s)key=Some v)in E;rewrite Value in E;injection E as<-.
pose proof(length_flatten_eq_size_of_shape payload ltac:(rewrite Shape;reflexivity))as Size.
assert(Len:forall(xs:list(word_lab 64)),N.of_nat(List.length xs)=list.LENGTH xs)by(induction xs;[reflexivity|cbn[List.length list.LENGTH];rewrite Nat2N.inj_succ,IHxs;reflexivity]).
rewrite Len,Size,Shape;reflexivity. }
assert(Off:w2n(ptr+n2w 8)%w=w2n ptr+8)by(apply Yq;pose proof(w2n_lt Yy);lia).
destruct(YMV _(Var Local key)s u None _ 32(Ybj s _ _(n2w 8)P)ltac:(rewrite Off;pose proof(w2n_lt Yy);lia)Width Put)as(_&Writes).
apply Writes;unfold Ymy,outside_bytes in*;rewrite Off;lia.
Qed.
Theorem Ye42 {F} root(start s t:state 64 F)frame payload ret:code start=Yi ->reached root start(Yh guestFn_add_balance_change)s ->FLOOKUP(locals s)(strlit "post_balance")=Some payload ->shape_of payload=Comb[One;One;One;One] -> (forall u v rv,reached root start(Yh guestFn_bal_ensure_account)u ->evaluate(Yh guestFn_bal_ensure_account,u)=(Some(panSem.Return rv),v) ->forall a,cells frame a ->memory v a=memory u a) -> (forall u v rv l idx,reached root start(Yh guestFn_lst_upsert_idx)u ->Ya u(strlit "l")l ->Ya u(strlit "idx")idx ->Ya u(strlit "esz")(n2w 40) ->evaluate(Yh guestFn_lst_upsert_idx,u)=(Some(panSem.Return rv),v) ->Ye3w u v 40 frame rv) ->evaluate(Yh guestFn_add_balance_change,s)=(Some(panSem.Return ret),t) ->forall a,cells frame a ->memory t a=memory s a.
Proof.
intros C At Value Shape Ensure Upsert Run.
refine(Ye3y root start s t frame 40 _ Ye40 ret C At Ensure Upsert _ Run).
intros writer fin ptr Slot Bind Fit Write;apply(Ye41 writer fin ptr(strlit "post_balance")payload ret Slot);try assumption.
rewrite Bind by discriminate;exact Value.
Qed.
End Qas2.
Module Qas3.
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
Import QN QT QU Qda Qaa QaB QaK Qvb Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcL Qf0 Q1d QuT.
Definition Ye43:=Panop Mul[loc "i";Const(n2w 16)].
Definition Ye44:=Op Add[loc "p";Ye43;Const(n2w 8)].
Definition Ye45:=Cmp Lower(panLang.Load One Ye44)(loc "new_nonce").
Definition Ye46:=If Ye45(Store Ye44(loc "new_nonce"))Skip.
Definition Ye47:=Seq Ye46(panLang.Return(Const(n2w 0))).
Definition Ye48:=Cmp Equal(panLang.Load One(Op Add[loc "p";Ye43]))(loc "idx").
Definition nonce_step:=Seq(If Ye48 Ye47 Skip)(Assign Local(strlit "i")(increment(strlit "i")(n2w 1))).
Lemma Ye49 {F}(s t:state 64 F)r:evaluate(Ye47,s)=(r,t) ->match r with None|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Proof.
unfold Ye47;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(Ye46,s))as[[z|]u]eqn:A.
- intros[= <- <-];pose proof(YiM Ye46 eq_refl _ _ _ A)as E;destruct z;simpl in*;auto.
- rewrite evaluate_eqn;cbn[evaluate_body];intros[= <- <-];exact I.
Qed.
Lemma Ye4A {F}(s t:state 64 F)data i n val ret:Ya s(strlit "p")data ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "new_nonce")val ->i<n ->w2n data+n*16<=dimword 64 ->evaluate(Ye47,s)=(Some(panSem.Return ret),t) ->forall a,outside_bytes a data(n*16) ->memory t a=memory s a.
Proof.
intros P Id V Lt Fit Run a Away.
destruct(YaG Ye46 _ s t ret eq_refl Run)as(u&Put&Exit).
pose proof(return_state _ _ _ _ Exit)as ->.
unfold Ye46 in Put;rewrite evaluate_eqn in Put;cbn[evaluate_body]in Put.
destruct(eval s Ye45)as[[[test]| | ]|]in Put;try discriminate Put.
destruct(negb _)in Put;[|rewrite(evaluate_eqn Skip)in Put;now injection Put as<-].
assert(Addr:eval s Ye44=Some(ValWord(data+n2w(i*16+8))%w)).
{ unfold Ye44,Ye43;cbn[eval extra.OPT_MMAP loc];rewrite P,Id.
change(Some(ValWord(data+((n2w i*n2w 16)+(n2w 8+n2w 0)))%w)=Some(ValWord(data+n2w(i*16+8))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. }
destruct(YbT s u _(loc "new_nonce")_ _ Addr V Put)as(_&_&Cells).
apply Cells;intro Eq;subst a;unfold outside_bytes in Away;rewrite Yq in Away by nia;lia.
Qed.
Lemma Ye4B {F}(s t:state 64 F)i r:Ya s(strlit "i")(n2w i) ->evaluate(nonce_step,s)=(r,t) ->match r with None=>t=set_var(strlit "i")(ValWord(n2w(i+1)))s|Some(panSem.Return rv)=>evaluate(Ye47,s)=(Some(panSem.Return rv),t) |Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Proof.
intros Id E;unfold nonce_step in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s Ye48)as[[[w]| | ]|]in E;try solve[injection E as<- <-;exact I].
destruct(negb _)in E.
- destruct(evaluate(Ye47,s))as[[res|]u]eqn:R in E;[|contradiction(Ye49 _ _ _ R)].
injection E as<- <-;pose proof(Ye49 _ _ _ R)as X;destruct res;cbn in*;auto.
- rewrite(evaluate_eqn Skip)in E;cbn in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Ybj _ _ _ _ Id)in E.
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[rewrite word_add_n2w;reflexivity|exact I].
Qed.
Theorem Ye4C {F}(data:word 64)n val a:w2n data+n*16<=dimword 64 ->outside_bytes a data(n*16) ->forall i(s t:state 64 F)r,i<=n ->Ya s(strlit "p")data ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "new_nonce")val ->evaluate(While remove_guard nonce_step,s)=(r,t) ->(r=None \/exists rv,r=Some(panSem.Return rv)) ->memory t a=memory s a.
Proof.
intros Fit Away i s;remember(clock s)as fuel;revert i s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros i s ->t r Le P Id Nn V E G.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s remove_guard)as[[[test]| | ]|]eqn:Guard in E;try solve[injection E as<- <-;destruct G as[H|[rv H]];discriminate H].
destruct(negb _)eqn:On in E;[|injection E as<- <-;reflexivity].
assert(Lt:i<n).
{ destruct(N.eq_dec i n)as[->|Ne];[|lia];cbn[remove_guard loc eval]in Guard;rewrite Id,Nn in Guard.
cbn[ValWord word_cmp]in Guard;rewrite word_lt_Zs,Z.ltb_irrefl in Guard;injection Guard as<-;discriminate On. }
destruct(clock s=?0)eqn:Tick in E;[injection E as<- <-;destruct G as[H|[rv H]];discriminate H|apply N.eqb_neq in Tick].
destruct(evaluate(nonce_step,dec_clock s))as[[res|]u]eqn:Row in E;pose proof(Ye4B(dec_clock s)u i _ Id Row)as Case.
- destruct res;try contradiction;try solve[injection E as<- <-;destruct G as[H|[rv H]];discriminate H].
injection E as<- <-;eapply(Ye4A(dec_clock s)u data i n val);eassumption.
- pose proof(evaluate_clock _ _ _ _ Row)as Less;change(clock u<=clock s-1)in Less.
change(u=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock s))in Case.
specialize(IH(clock u)ltac:(lia) (i+1)u eq_refl t r ltac:(lia));rewrite Case in IH,E;apply IH;try exact E;try exact G;unfold Ya in*;cbn[set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;try reflexivity;assumption.
Qed.
Import Qab.
Lemma Ye4D {F} i(s t:state 64 F):Ya s(strlit "i")(n2w i) ->evaluate(While remove_guard nonce_step,s)=(None,t) ->Yj t=Yj s.
Proof.
remember(clock s)as fuel;revert i s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros i s ->Id E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s remove_guard)as[[[test]| | ]|]in E;try discriminate E.
destruct(negb _)in E;[|now injection E as<-].
destruct(clock s=?0)eqn:Tick in E;[discriminate E|apply N.eqb_neq in Tick].
destruct(evaluate(nonce_step,dec_clock s))as[[res|]u]eqn:Row in E;pose proof(Ye4B(dec_clock s)u i _ Id Row)as Case.
- destruct res;try contradiction;discriminate E.
- pose proof(evaluate_clock _ _ _ _ Row)as Less;change(clock u<=clock s-1)in Less.
change(u=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock s))in Case.
specialize(IH(clock u)ltac:(lia) (i+1)u eq_refl);rewrite Case in IH,E;apply IH;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact E].
Qed.
End Qas3.
Module Qas4.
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
Import QN QT QU Qda Qaa QaO QaB QaK Qvb Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qf0 Qab QuT Qam QaQ QQ Qad Qae QaK Qfv QJ.
Import list.
Import Qbg.
Definition Ye4E:=DecCall(strlit "e")One(strlit "lst_push")[loc "l";Const(n2w 16)] (Seq(Store(loc "e")(loc "idx"))(Seq(Store(increment(strlit "e")(n2w 8))(loc "new_nonce"))(panLang.Return(Const(n2w 0))))).
Lemma Ye4F {F}(s t:state 64 F)l data hp count cap frame idx val ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "l")l ->YDM s l data hp count cap 16 frame ->Ya s(strlit "idx")idx ->Ya s(strlit "new_nonce")val ->evaluate(Ye4E,s)=(Some(panSem.Return ret),t) ->forall a,cells frame a ->memory t a=memory s a.
Proof.
intros M H High L Layout Id Value Run a O.
destruct(Yfw _ _ _ _ _ _ _ _ _ _(reached_root Ye4E s)Run)as(vs&b&ls&rt&slot&z&last&Args&Look&Enter&Get&Post&Tail&End&_).
assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP loc eval]in Args;rewrite L in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(Ye0H entry z l data hp count cap 16 frame slot M H High eq_refl eq_refl Layout Get)as(ptr& -> &Fit&Keeps).
destruct(YaG(Store(loc "e")(loc "idx"))_ _ _ _ eq_refl Tail)as(u&Put&Next).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in*end.
assert(S:Ya writer(strlit "e")ptr)by(apply YaS).
assert(Ix:Ya writer(strlit "idx")idx)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Id).
assert(Nv:Ya writer(strlit "new_nonce")val)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Value).
destruct(YbT writer u(loc "e")(loc "idx")ptr idx S Ix Put)as(_&_&Cells).
pose proof(proj1(Ybr _ _ _ _ Put))as LU.
assert(Su:Ya u(strlit "e")ptr)by(unfold Ya;rewrite LU;exact S).
assert(Vu:Ya u(strlit "new_nonce")val)by(unfold Ya;rewrite LU;exact Nv).
destruct(Yc4 _ _ _ _ _ _ Next)as(v&PutN&Exit);pose proof(return_state _ _ _ _ Exit)as ->.
destruct(YbT u v _(loc "new_nonce")_ _(Ybj u _ _(n2w 8)Su)Vu PutN)as(_&_&CellsN).
destruct(Keeps a O)as(Away&Before).
rewrite(f_equal(fun x=>memory x a)End:memory t a=memory v a),CellsN,Cells;[exact Before| |];intro Eq;subst a;unfold outside_bytes in Away;try rewrite Yq in Away by(pose proof(w2n_lt Yy);lia);lia.
Qed.
End Qas4.
Module Qas5.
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
Import QN QT QU Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qf0 Q1d QaN Qab QuT QaQ QQ Qad Qae Qfv Qak QJ Qaf.
Import list.
Import Qbg Qas3 Qas4 Qac Q9S QTP Qdd QaN Qab.
Definition Ye4G:=Dec(strlit "n")One(YjY(strlit "l")8) (Dec(strlit "p")One(YjY(strlit "l")0) (Dec(strlit "i")One(Const(n2w 0))(Seq(While remove_guard nonce_step)Ye4E))).
Definition Ye4H {F}(s:state 64 F)l hp frame:=exists data n cap,YDM s l data hp n cap 16 frame.
Ltac Ye4I:=unfold Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;try reflexivity;assumption.
Theorem Ye4J {F} root(start s t:state 64 F)frame idx val ret:mapped start ->reached root start(Yh guestFn_add_nonce_change)s ->Ya s(strlit "idx")idx ->Ya s(strlit "new_nonce")val -> (forall u v rv,reached root start(Yh guestFn_bal_ensure_account)u ->evaluate(Yh guestFn_bal_ensure_account,u)=(Some(panSem.Return rv),v) ->forall a,cells frame a ->memory v a=memory u a) -> (forall u l,reached root start Ye4G u ->Ya u(strlit "l")l ->exists hp,Yn u hp/\w2n hp<=w2n Yy/\Ye4H u l hp frame) ->evaluate(Yh guestFn_add_nonce_change,s)=(Some(panSem.Return ret),t) ->forall a,cells frame a ->memory t a=memory s a.
Proof.
intros M At Id Value Ensure Layout Run a O;pose proof(proj1 M)as C.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&ad&mid&last&Args&Look&Enter&Get&Post&Tail&End&_).
assert(Fn:FLOOKUP Yi(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(Yh guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(YN _ _ C _ _ At)Fn Look)as ->.
pose proof(Ensure _ _ _ Enter Get a O)as Account.
destruct(YbO9 _ _ _ _ _ _ _ _ _ Post Tail)as(x&u&Read&Here&After&Mem).
destruct(YgT _ _ _ Read)as(l& ->).
destruct(Layout _ l Here(YaS _ _ _))as(hp&H&High&data&n&cap&Lay).
pose proof Lay as((D&Nn&K) &Size&Pos&Width&Span&Apart).
assert(Fit:w2n data+n*16<=dimword 64)by(pose proof(w2n_lt Yy);lia).
destruct(YbO9 _ _ _ _ _ _ _ _ _ Here After)as(count&u2&ReadN&Here2&Tail2&Mem2).
pose proof(YEN _ l 8(n2w n)count(YaS _ _ _)Nn ReadN)as ->.
destruct(YbO9 _ _ _ _ _ _ _ _ _ Here2 Tail2)as(base&u3&ReadP&Here3&Tail3&Mem3).
lazymatch type of ReadP with eval ?st _=_=>set(count_st:=st)in*end.
pose proof(YEN count_st l 0 data base ltac:(unfold count_st,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)D ReadP)as ->.
destruct(YbO9 _ _ _ _ _ _ _ _ _ Here3 Tail3)as(i&fin&ReadI&Here4&Final&Mem4);injection ReadI as<-.
lazymatch type of Final with evaluate(_,?st)=_=>set(scan:=st)in*end.
change(evaluate(Seq(While remove_guard nonce_step)Ye4E,scan)=(Some(panSem.Return ret),fin))in Final.
assert(Ps:Ya scan(strlit "p")data)by(unfold scan,count_st;Ye4I).
assert(Is:Ya scan(strlit "i")(n2w 0))by(apply YaS).
assert(Ns:Ya scan(strlit "n")(n2w n))by(unfold scan,count_st;Ye4I).
assert(Vs:Ya scan(strlit "new_nonce")val)by(unfold scan,count_st;Ye4I).
assert(Xs:Ya scan(strlit "idx")idx)by(unfold scan,count_st;Ye4I).
rewrite(f_equal(fun x=>memory x a)End:memory t a=memory last a),Mem,Mem2,Mem3,Mem4.
transitivity(memory scan a);[|exact Account].
rewrite evaluate_eqn in Final;cbn[evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(While remove_guard nonce_step,scan))as[[res|]q]eqn:R in Final.
- injection Final as -> ->;exact(Ye4C data n val a Fit ltac:(destruct(Apart a O)as(_&Away&_);unfold outside_bytes in*;lia)0 scan fin _ ltac:(lia)Ps Is Ns Vs R(or_intror(ex_intro _ ret eq_refl))).
- pose proof(Ye4D 0 scan q Is R)as Same.
assert(Lq:Ya q(strlit "l")l).
{ unfold Ya;rewrite(Ybg(strlit "l") (While remove_guard nonce_step)eq_refl _ _ _ R Logic.I);unfold scan,count_st;Ye4I. }
assert(Mq:mapped q)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Here4(seq_right_run _ _ _ _ R))).
assert(Hq:Yn q hp)by(change(Yn(Yj q)hp);rewrite Same;exact H).
assert(Layq:YDM q l data hp n cap 16 frame)by(change(YDM(Yj q)l data hp n cap 16 frame);rewrite Same;exact Lay).
rewrite<-(f_equal(fun st=>memory st a)Same:memory q a=memory scan a).
refine(Ye4F q fin l data hp n cap frame idx val ret Mq Hq High Lq Layq _ _ Final a O).
all:unfold Ya;lazymatch goal with|- FLOOKUP _ ?key=_=>rewrite(Ybg key(While remove_guard nonce_step)eq_refl _ _ _ R Logic.I);assumption end.
Qed.
End Qas5.
Module QrT.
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
Import QN QT QZ Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qad Qbe Qr7 Qaa QaQ Qgw QuT QZ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT Qaa QWV.
Import Q2y.
Local Opaque guestAst.
Import QCz QWV Qau QEf Q45 QrA Qas5.
Definition Yyy(regions:word 64->N->Prop)(b:word 64)(len:N):=exists base size,regions base size/\w2n base<=w2n b/\w2n b+len<=w2n base+size.
Definition YNq {F}(s:state 64 F)regions ad off width:=exists l data n cap,Yl s ad off=Word l/\YeR s l data n cap/\n<=cap/\0<cap/\0<width/\ w2n ad+40<=w2n l/\w2n l+24<=w2n data/\w2n data+cap*width<=w2n Yy/\Yyy regions l 24/\Yyy regions data(cap*width).
Definition YH5 {F}(s:state 64 F)regions ad:=YNq s regions ad 16 40/\YNq s regions ad 24 16/\YNq s regions ad 32 24.
Lemma Ye4K {F}(s:state 64 F)regions ad off width l hp frame:YNq s regions ad off width ->Yl s ad off=Word l ->owned_below frame hp -> (forall x,cells frame x ->forall base size,regions base size ->QuT.outside_bytes x base size) ->exists data n cap,w2n l+24<=w2n data/\YDM s l data hp n cap width frame.
Proof.
intros(l' &data&n&cap&Slot&Words&Used&Cap&Width&Order&Before&Span& (h&k&Head&Hl&Hh) & (b&len&Buf&Bl&Bh))Local Bound Away.
rewrite Local in Slot;injection Slot as<-.
exists data,n,cap;split;[exact Before|split;[exact Words|split;[exact Used|split;[exact Cap|split;[exact Width|split;[exact Span|]]]]]].
intros x Own;split;[exact(Bound x Own)|split].
- destruct(Away x Own b len Buf);unfold QuT.outside_bytes;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];rewrite Yq in Eq by(pose proof(w2n_lt data);lia);destruct(Away x Own h k Head);lia.
Qed.
Lemma Ye4L {F}(s:state 64 F)out regions ad off l data cap width:w2n ad+40<=w2n l ->Ye3V s out ad off l data cap width ->Yyy regions l 24 ->Yyy regions data(cap*width) ->YNq s regions ad off width.
Proof.
intros Order((_&Field&Header) &Words&Used&Cap&Width&Before&SepH&SepD)H D.
exists l,data,0,cap;exact(conj Field(conj Words(conj Used(conj Cap(conj Width(conj Order(conj Before(conj(proj2 SepD)(conj H D))))))))).
Qed.
Theorem Ye4M {F}(s:state 64 F)out ad t1 t2 l1 l2 l3 d1 d2 d3 stop segments residents:Ye3d s out ad t1 t2 l1 l2 l3 d1 d2 d3 stop ->w2n ad+40<=w2n l1 ->w2n l1+24<=w2n d1 ->w2n d1+160<=w2n l2 ->w2n l2+24<=w2n d2 ->w2n d2+64<=w2n l3 ->w2n l3+24<=w2n d3 ->w2n d3+48<=w2n stop ->Ye3k s(YqW segments ad stop)(fun u=>YH5 u(YqW residents ad stop))ad.
Proof.
intros(_&_&Bal&Nonce&Code)Before L1 D1 L2 D2 L3 D3 u Same.
assert(Frame:forall a,w2n ad<=w2n a ->w2n a+8<=w2n stop ->memory u a=memory s a).
{ intros a Low High;apply(Same ad(w2n stop-w2n ad)a(or_intror(conj eq_refl eq_refl)));unfold YD;lia. }
assert(Cover:forall b len,w2n ad<=w2n b ->w2n b+len<=w2n stop ->Yyy(YqW residents ad stop)b len).
{ intros;exists ad,(w2n stop-w2n ad);split;[right;auto|lia]. }
split;[|split].
- apply(Ye4L u out _ ad 16 l1 d1 4 40);[lia|exact(Ye3g s u out ad 16 l1 d1 4 40 stop Bal ltac:(lia)Before ltac:(lia)Frame)|apply Cover;lia|apply Cover;lia].
- apply(Ye4L u out _ ad 24 l2 d2 4 16);[lia|exact(Ye3g s u out ad 24 l2 d2 4 16 stop Nonce ltac:(lia)ltac:(lia)ltac:(lia)Frame)|apply Cover;lia|apply Cover;lia].
- apply(Ye4L u out _ ad 32 l3 d3 2 24);[lia|exact(Ye3g s u out ad 32 l3 d3 2 24 stop Code ltac:(lia)ltac:(lia)ltac:(lia)Frame)|apply Cover;lia|apply Cover;lia].
Qed.
Lemma Ye4N {F}(s:state 64 F)regions ad lo hi:YH5 s regions ad ->YH5 s(YqW regions lo hi)ad.
Proof.
intros(B&N&C);assert(Extend:forall off width,YNq s regions ad off width ->YNq s(YqW regions lo hi)ad off width).
{ intros off width(l&d&n&cap&Slot&W&Used&Cap&Width&Order&Before&Span& (b&k&Head&L&R) & (b' &k' &Buf&L' &R')).
exists l,d,n,cap;split;[exact Slot|split;[exact W|split;[exact Used|split;[exact Cap|split;[exact Width|split;[exact Order|split;[exact Before|split;[exact Span|split]]]]]]]].
- exists b,k;split;[left;exact Head|auto].
- exists b',k';split;[left;exact Buf|auto]. }
split;[apply Extend;exact B|split;apply Extend;assumption].
Qed.
Lemma Ye4O {F}(s:state 64 F)hp tab segments regions lo hi:Yo6 s hp tab 20 24 segments(fun u=>YH5 u regions) ->Yo6 s hp tab 20 24 segments(fun u=>YH5 u(YqW regions lo hi)).
Proof.
intros[Empty|(Layout&Values)];[left;exact Empty|right;split;[exact Layout|]].
refine(YbnW s tab _ _ _ _ Values).
intros ptr Known u Same;apply Ye4N;exact(Known u Same).
Qed.
End QrT.
Module QCf.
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
Import QN QT Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qbe Qr7 QaQ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT QWV.
Import Q2y.
Local Opaque guestAst.
Import QWV Qau Qas5 QrT.
Inductive account_list_kind:=BalanceList|NonceList|CodeList.
Definition Yvu kind:N:=match kind with BalanceList=>16|NonceList=>24|CodeList=>32 end.
Definition YtM kind:N:=match kind with BalanceList=>40|NonceList=>16|CodeList=>24 end.
Definition Ye4P(l data:word 64)bytes(b:word 64)len:= (b=l/\len=24) \/(b=data/\len=bytes).
Definition Ye4Q(l1 l2 l3 d1 d2 d3:word 64)kind:=match kind with|BalanceList=>Ye4P l1 d1 160|NonceList=>Ye4P l2 d2 64|CodeList=>Ye4P l3 d3 48 end.
Theorem Ye4R {F}(s:state 64 F)out ad off l data cap width:w2n ad+40<=w2n l ->Ye3V s out ad off l data cap width ->YNq s(Ye4P l data(cap*width))ad off width.
Proof.
intros O L;apply(Ye4L s out _ ad off l data cap width O L).
- exists l,24;split;[left;auto|lia].
- exists data,(cap*width);split;[right;auto|lia].
Qed.
Theorem Ye4S {F}(s:state 64 F)out ad t1 t2 l1 l2 l3 d1 d2 d3 stop:Ye3d s out ad t1 t2 l1 l2 l3 d1 d2 d3 stop ->w2n ad+40<=w2n l1 ->w2n l1+24<=w2n d1 ->w2n d1+160<=w2n l2 ->w2n l2+24<=w2n d2 ->w2n d2+64<=w2n l3 ->w2n l3+24<=w2n d3 ->w2n d3+48<=w2n stop ->let regions:=Ye4Q l1 l2 l3 d1 d2 d3 in(forall k,YNq s(regions k)ad(Yvu k)(YtM k)) /\ (forall k b len,regions k b len ->w2n ad+40<=w2n b/\w2n b+len<=w2n stop) /\ forall k j,k<>j ->forall b len q size,regions k b len ->regions j q size ->YU b len q size.
Proof.
intros(_&_&Bal&Nonce&Code)Before L1 D1 L2 D2 L3 End regions;split.
- intros[];[apply(Ye4R s out ad 16 l1 d1 4 40)|apply(Ye4R s out ad 24 l2 d2 4 16)|apply(Ye4R s out ad 32 l3 d3 2 24)];try lia;assumption.
- split.
+intros[]b len[(-> & ->)|(-> & ->)];lia.
+intros[] []Distinct b len q size[(-> & ->)|(-> & ->)] [(-> & ->)|(-> & ->)];try contradiction;unfold YU;lia.
Qed.
End QCf.
Module Qas6.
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
Import QN QT Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qbe Qr7 Qaa QaQ QWJ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT Qaa.
Local Opaque guestAst.
Import QWJ Qau Qas5 QrT QCf.
Definition Ye4T(ad:word 64)k(zones:word 64->N->Prop) (a:word 64):=a=(ad+n2w(Yvu k))%w \/exists b len,zones b len/\YD b len a.
Lemma Ye4U {F}(s t:state 64 F)zones ad k:YNq s zones ad(Yvu k)(YtM k) -> (forall a,Ye4T ad k zones a ->memory t a=memory s a) ->YNq t zones ad(Yvu k)(YtM k).
Proof.
intros(l&data&n&cap&Field&Words&Used&Cap&Width&Order&Before&Span&Head&Buf)Same.
assert(Pub:holds(Ye38 ad(Yvu k)l data n cap)(memory s)).
{ split;[|exact(conj Field Words)].
intros x Own(i&Off&Eq);change(x=(ad+n2w(Yvu k))%w)in Own;subst x;apply(f_equal w2n)in Eq.
assert(Small:Yvu k<=32)by(destruct k;cbn;lia).
assert(B:i<=16)by(destruct Off as[<-|[<-|[<-|[]]]];lia).
rewrite(Yq ad(Yvu k)),(Yq l i)in Eq by(pose proof(w2n_lt data);lia);lia. }
assert(Post:holds(Ye38 ad(Yvu k)l data n cap)(memory t)).
{ apply(holds_local _(memory s)(memory t));[|exact Pub].
intros x[F0|(i&Off& ->)];apply Same;[left;exact F0|right].
destruct Head as(b&len&R&Low&High);exists b,len;split;[exact R|unfold YD].
assert(B:i<=16)by(destruct Off as[<-|[<-|[<-|[]]]];lia).
rewrite Yq by(pose proof(w2n_lt data);lia);lia. }
destruct Post as(_&Fld&Hdr);exists l,data,n,cap;exact(conj Fld(conj Hdr(conj Used(conj Cap(conj Width(conj Order(conj Before(conj Span(conj Head Buf))))))))).
Qed.
End Qas6.
Module Qqm.
Import Qaa.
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
Import QaT Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaa QhI QbY Qab Qat QfS Qas QbO Qa9.
Import alignment.
Import QfS Qau.
Definition YDn bs pl rows n log bo arr(buf:word 64):=YbE bs pl rows n log bo arr buf(buf+n2w 64)%w.
Lemma Ye4V bs pl rows n log bo arr builder hp buf:w2n(builder:word 64)<=w2n buf ->w2n buf+64<=w2n hp ->forall b len,YDn bs pl rows n log bo arr buf b len -> (exists base size,YbE bs pl rows n log bo arr builder hp base size/\ w2n base<=w2n b/\ w2n b+len<=w2n base+size/\ 24<=len) \/YbE bs pl rows n log bo arr builder hp b len.
Proof.
intros Low End b len[B|[P|[R|[J|[(-> & ->)|Cell]]]]];try solve[right;unfold YbE;tauto].
left;exists builder,(w2n hp-w2n builder);split;[unfold YbE;cbn[builder_base YqB];tauto|].
cbn[builder_base YqB];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma Ye4W {F}(s:state 64 F)bs pl rows n log bo arr builder hp buf members:w2n builder<=w2n buf ->w2n buf+64<=w2n hp ->Yeq s hp(YbE bs pl rows n log bo arr builder hp)members ->Yeq s hp(YDn bs pl rows n log bo arr buf)members.
Proof.
intros Low End(Live&Peers);split;[|exact Peers].
intros r In;destruct(Live r In)as(Ready&Frame);split;[exact Ready|].
intros b len c k Own Seg;destruct(Ye4V bs pl rows n log bo arr builder hp buf Low End b len Own)as[(base&size&Cover&L&R&_)|Same];[|exact(Frame b len c k Same Seg)].
pose proof(Frame base size c k Cover Seg)as Away;unfold YU in*;lia.
Qed.
End Qqm.
Module Qas7.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import Qat Qa9 Q43 Qek QbV Qau Qaa.
Open Scope N_scope.
Lemma Ye4X {F}(s:state 64 F)hp r:YaB s hp r ->Ybmd(Yo r)(Yaw r)(YV r)s.
Proof.
intros R.
assert(Head:YV r(Yo r)88)by(left;auto).
pose proof(proj2(Ydw s hp r _ _ R Head))as Room.
destruct R as(Base&Width&Wide&Min&Al&An&Ao&End& [E|P]).
- destruct E as(Layout&Header&Empty).
destruct Layout as(_&_&_&_&_&_&_&_&_&Count&_).
apply(YcQR s(Yo r)(Yaw r)(YV r));[pose proof(w2n_lt hp);lia|exact Count|].
exists(Yo r),88;split;[exact Head|unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- destruct P as(pos&next&Live&Range&Twice).
eapply(YcQS s(Yo r)_ _ _(Yaw r) (table_stride r) (table_lanes r)_ pos next _ Live(proj2 Range)Al eq_refl).
intros b len a Seg In;exists b,len;exact(conj Seg In).
Qed.
End Qas7.
