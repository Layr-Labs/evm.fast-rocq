From Candidate Require Import ProofBatch0021 ProofBatch0130 ProofBatch0079 ProofBatch0029 ProofBatch0013 ProofBatch0078 ProofBatch0076 ProofBatch0051 ProofBatch0012 ProofBatch0047 ProofBatch0040 ProofBatch0006 ProofBatch0020 ProofBatch0018 ProofBatch0054 ProofBatch0039 ProofBatch0007 ProofBatch0002 ProofBatch0059 ProofBatch0000 ProofBatch0024 ProofBatch0003 ProofBatch0074 ProofBatch0060 ProofBatch0134 ProofBatch0139 ProofBatch0067 ProofBatch0137 ProofBatch0138 ProofBatch0115 ProofBatch0114 ProofBatch0128 ProofBatch0125 ProofBatch0085 ProofBatch0135 ProofBatch0068 ProofBatch0070 ProofBatch0065 ProofBatch0062 ProofBatch0069 ProofBatch0034 ProofBatch0001 ProofBatch0140 ProofBatch0052 ProofBatch0061 ProofBatch0037 ProofBatch0073 ProofBatch0046 ProofBatch0035 ProofBatch0053 ProofBatch0023 ProofBatch0080 ProofBatch0036 ProofBatch0118 ProofBatch0141 ProofBatch0142 ProofBatch0087 ProofBatch0119 ProofBatch0146 ProofBatch0129 ProofBatch0147 ProofBatch0075 ProofBatch0126 ProofBatch0148 ProofBatch0149 ProofBatch0145 ProofBatch0151 ProofBatch0152 ProofBatch0082 ProofBatch0154 ProofBatch0090 ProofBatch0113 ProofBatch0111 ProofBatch0091 ProofBatch0106 ProofBatch0055 ProofBatch0077 ProofBatch0056 ProofBatch0011 ProofBatch0044 ProofBatch0022 ProofBatch0026 ProofBatch0049 ProofBatch0072 ProofBatch0042 ProofBatch0117 ProofBatch0014 ProofBatch0095 ProofBatch0088 ProofBatch0041 ProofBatch0071 ProofBatch0025 ProofBatch0057 ProofBatch0038 ProofBatch0032 ProofBatch0028 ProofBatch0050 ProofBatch0043 ProofBatch0045 ProofBatch0010 ProofBatch0004 ProofBatch0158 ProofBatch0019 ProofBatch0155 ProofBatch0156 ProofBatch0120 ProofBatch0008 ProofBatch0015 ProofBatch0017 ProofBatch0063 ProofBatch0005 ProofBatch0153 ProofBatch0132 ProofBatch0105 ProofBatch0133 ProofBatch0103 ProofBatch0104 ProofBatch0112 ProofBatch0093 ProofBatch0089 ProofBatch0058 ProofBatch0081 ProofBatch0096 ProofBatch0102 ProofBatch0098 ProofBatch0092 ProofBatch0123 ProofBatch0097 ProofBatch0116 ProofBatch0131 ProofBatch0009 ProofBatch0099 ProofBatch0084 ProofBatch0064 ProofBatch0083 ProofBatch0066 ProofBatch0100 ProofBatch0101 ProofBatch0086 ProofBatch0122 ProofBatch0124 ProofBatch0121 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0127 ProofBatch0144 ProofBatch0094 ProofBatch0143 ProofBatch0136.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast HostMemory GasLimit Basic.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.HOL.src.list.src.list Require extra.
From InitE.InitE Require SourceSemantics SubmissionModel NatE Challenge Observations SourceAllocation Parameters.
From Stdlib Require Lia Relations ZArith List NArith Bool.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list rich_list.
From InitE.Baseline Require Submission.
From Galette.HOL.src.coretypes Require option.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.compiler.backend Require wordLang backend_common.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Stdlib.Sorting Require Permutation.
From Galette.cakeml.semantics Require ast.
From InitE Require Parameters.
Module QdPb.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import Qat Qa9 QaQ QaM QY QJ Qab QQ Qak QvP Qh5.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qhv Qsj QA2 QlT Qyj QC6 QGg QFF QaW QfA Qyp QqO QPI QuY QSB QvG QY QkV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN QQ QaM QqO QcJ Qak QJ Qab QX8 QuY QPI Qhv Qsj QfA Q8z Q52 QJ3 QDo QvG QkV Qd3y Qd3x Qd3p QTi QTO QdCO QeW.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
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
Import Q6K Q1J QKn Qc3y QkV QUh Q5d QcvR QTi.
Import Qby QGI QaQ QdO QQ QG QN QJ QY Qa0 QaT Qat Qas Qab ProtectedGlobal QT Q8Z Q8d QaM Qak QFu Q9J QET Qh5 QqO Qb3J Q6A SiteTracker QbX QXX Qr5 QvP Qyp Qmv Qb3E QbY QRa QAi QS7 QJc QuY QkY QTV Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc QgW QhI QfS QWx QiZ QcGX Qs9 QaP.
Import QaX QaW QWA QPM Qb1J Qhv Qcl QTO QdOp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QaW QY Qj2 QdOq QdOu QdOv QdOt QdOy QdPN QFv Q8S Qcg Qff QdOx QdPO QjS Qfl QdLF QdPP Qak QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Definition Ykss:N:=4194303.
Definition Ykst:N:=1886115732560690051739771376.
Definition YcTh:prog 64:=Yh guestFn_update_builder_from_tx.
Definition builder_paid:Prop:=covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yae sys ->Ybt heap_rate Yae sys YcTh Ykst).
Definition Yksu:Prop:=covered_starts(fun _ _ s0 k=>YkqE(set_clock k s0)Ykss).
Definition loop_row l p:N:=match YJX l(Yjj Ysn)p with Some n=>n|None=>0 end.
Definition inner_mark:prog 64->bool:=Ykph(strlit "j") (is_local(strlit "ns")).
Definition log_mark(p:prog 64):bool:=match p with While(Cmp Less(Var Local i) (Var Local n)) (DecCall x _ _ _ _)=>bool_decide(i=strlit "i" /\n=strlit "nl" /\x=strlit "slot")|_=>false end.
Definition Yksv:=[(inner_mark,Ykpa)].
Definition copy_row:N:=Eval vm_compute in loop_row Yksv Y1E.
Definition warm_row:N:=Eval vm_compute in loop_row[]warm_body.
Definition Yksw:N:=Eval vm_compute in loop_row[]Ykpr.
Definition fixed_row:N:=Eval vm_compute in loop_row[]Ykq5.
Definition del_row:N:=Eval vm_compute in loop_row[]deletion_row.
Definition copy_price:N:=Eval vm_compute in scan_cost(below(strlit "i")Ykpp)Y1E copy_row address_limit.
Definition warm_price:N:=Eval vm_compute in scan_cost(below(strlit "i")Ykpo)warm_body warm_row(address_limit+1).
Definition slots_price:N:=Eval vm_compute in scan_cost(below(strlit "i")Ykpq)Ykpr Yksw slot_limit.
Definition Yksx:N:=Eval vm_compute in scan_cost(below(strlit "i")eighteen)Ykq5 fixed_row 18.
Definition Yksy:N:=Eval vm_compute in scan_cost(below(strlit "i")YQz)deletion_row del_row Ykss.
Definition tx_loops:=[(copy_mark,copy_price);(inner_mark,Ykpa);(Ykq4,Yksx);(warm_mark,warm_price);(Ykpn,slots_price);(log_mark,log_loop_price);(Ykq6,Yksy)].
Definition Yksz:list(mlstring*N):=((strlit "encode_receipt",receipt_price)::(strlit "merge_tx_into_block",Y5O)::Ysn).
Definition tx_seed:list(mlstring*N):=((strlit "update_builder_from_tx",Ykst)::message_rows).
Definition tx_rows:list(mlstring*N):=Eval vm_compute in match row_table[] (Yjj Yksz)tx_seed[strlit "incorporate_tx_into_block"]with Some l=>l|None=>[]end.
Definition Ykt0:N:=Eval vm_compute in match row_price tx_loops(Yjj Yksz)tx_rows Yae with Some n=>n|None=>0 end.
Definition Ykt1:list(mlstring*N):=[(strlit "process_transaction",Ykt0)].
Definition Ykt2:N:=Eval vm_compute in match row_price[] (Yjj Ysn)Ykt1 YdC with Some n=>n|None=>0 end.
Definition Ykt3:N:=Eval vm_compute in YkVP heap_rate Ykt2.
Definition YZ6(o:option N)n:bool:=match o with Some k=>k=?n|None=>false end.
Lemma some_value(o:option N)n:YZ6 o n=true ->o=Some n.
Proof. destruct o as[k|];[|discriminate];intro H;apply N.eqb_eq in H;subst k;reflexivity. Qed.
Lemma Ykt4:YZ6(YJX Yksv(Yjj Ysn)Y1E)copy_row=true/\ YZ6(YJX[] (Yjj Ysn)warm_body)warm_row=true/\YZ6(YJX[] (Yjj Ysn)Ykpr)Yksw=true/\ YZ6(YJX[] (Yjj Ysn)Ykq5)fixed_row=true/\YZ6(YJX[] (Yjj Ysn)deletion_row)del_row=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ykt5:Ye1 inner_mark QG.entry_call=[YkpX] /\Ye1 log_mark QG.entry_call=[log_loop] /\ Ye1 copy_mark QG.entry_call=[copy_loop] /\Ye1 warm_mark QG.entry_call=[warm_loop] /\Ye1 Ykpn QG.entry_call=[Ykps] /\ Ye1 Ykq4 QG.entry_call=[fixed_loop] /\Ye1 Ykq6 QG.entry_call=[YMZ].
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ykt6:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "encode_receipt"))=Some(Yh guestFn_encode_receipt).
Proof. vm_compute;reflexivity. Qed.
Lemma Ykt7:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "merge_tx_into_block"))=Some merge_program.
Proof. vm_compute;reflexivity. Qed.
Lemma Ykt8:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "update_builder_from_tx"))=Some YcTh.
Proof. vm_compute;reflexivity. Qed.
Lemma Ykt9:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "process_transaction"))=Some Yae.
Proof. vm_compute;reflexivity. Qed.
  Section Local.
Context {F:Type} (root:prog 64) (start:state 64 F) (q:prog 64) (z:state 64 F) (At:reached root start q z).
Lemma YktA p n:YbZ root start p n ->YbZ q z p n.
Proof. intros B s r t k R;exact(B s r t k(reached_trans _ _ _ _ _ _ At R)). Qed.
Lemma YktB a:YaW root start a ->YaW q z a.
Proof. intros G ps p sh D;exact(YktA p(snd a) (G ps p sh D)). Qed.
Lemma YktC C p b:Ybt C root start p b ->Ybt C q z p b.
Proof. intros B s R;exact(B s(reached_trans _ _ _ _ _ _ At R)). Qed.
Lemma YktD C rate:YcM C root start rate ->YcM C q z rate.
Proof. intros E f ps body rt n D Q;exact(YktC C body n(E f ps body rt n D Q)). Qed.
Lemma YktE l:Ykre root start l ->Ykre q z l.
Proof. intro L;refine(List.Forall_impl _ _ L);intros a P p Mk;exact(YktA p(snd a) (P p Mk)). Qed.
End Local.
Lemma YktF {F} (start:state 64 F)m loop n:panSem.code start=Yi ->Ye1 m QG.entry_call=[loop] ->YbZ QG.entry_call start loop n ->forall p,m p=true ->YbZ QG.entry_call start p n.
Proof.
intros C Only B p Mk s r t k R;pose proof(Yc7 _ _ _ _ _ C R Mk)as In;rewrite Only in In;destruct In as[<-|[]];exact(B s r t k R).
Qed.
Lemma put_given {F} root(start:state 64 F)f p n:option_map(fun d=>fst(snd d)) (FLOOKUP Yi f)=Some p ->YbZ root start p n ->YaW root start(f,n).
Proof. intros D B ps q sh E;cbn[fst snd]in*;rewrite E in D;injection D as ->;exact B. Qed.
Lemma YktG {F} C root(start:state 64 F)l f p n:option_map(fun d=>fst(snd d)) (FLOOKUP Yi f)=Some p ->Ybt C root start p n ->YcM C root start(Ybh l) ->YcM C root start(Ybh((f,n)::l)).
Proof. intros D B E;refine(Ywp C root start l f n E _);intros ps q rt H;rewrite H in D;injection D as ->;exact B. Qed.
Lemma YktH {F} C root(start:state 64 F):YcM C root start(Ybh[]).
Proof. intros f ps body rt n _ Q;discriminate Q. Qed.
Section Transaction.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start).
Local Opaque Yjj Ysn message_rows row_table row_price YJX Ye1 tx_loops copy_price warm_price slots_price Yksx Yksy.
Theorem tx_loops_ok:row_counts start ->YkqE start Ykss ->List.Forall(YaW QG.entry_call start)Ysn ->Ykre QG.entry_call start tx_loops.
Proof.
intros Counts Dels G;pose proof(YBK QG.entry_call start Ysn G)as E.
destruct Ykt4 as(R1&R2&R3&R4&R5);destruct Ykt5 as(S1&S2&S3&S4&S5&S6&S7).
assert(Inner:Ykre QG.entry_call start Yksv).
{ apply List.Forall_cons;[|apply List.Forall_nil];exact(YktF start _ _ _(proj1 M)S1(Ydr _ _ _ _(Ykpd _))). }
assert(Empty:Ykre QG.entry_call start[])by apply List.Forall_nil.
pose proof(YUx QG.entry_call start Yksv _ E Inner _ _(some_value _ _ R1))as B1.
pose proof(YUx QG.entry_call start[]_ E Empty _ _(some_value _ _ R2))as B2.
pose proof(YUx QG.entry_call start[]_ E Empty _ _(some_value _ _ R3))as B3.
pose proof(YUx QG.entry_call start[]_ E Empty _ _(some_value _ _ R4))as B4.
pose proof(YUx QG.entry_call start[]_ E Empty _ _(some_value _ _ R5))as B5.
Local Transparent tx_loops.
unfold tx_loops.
apply List.Forall_cons;[exact(YktF start _ _ _(proj1 M)S3(copy_loop_work start M Counts _ B1))|].
apply List.Forall_cons;[exact(YktF start _ _ _(proj1 M)S1(Ydr _ _ _ _(Ykpd _)))|].
apply List.Forall_cons;[exact(YktF start _ _ _(proj1 M)S6(YkqD start M _ B4))|].
apply List.Forall_cons;[exact(YktF start _ _ _(proj1 M)S4(warm_loop_work start M Counts _ B2))|].
apply List.Forall_cons;[exact(YktF start _ _ _(proj1 M)S5(slots_loop_work start M Counts _ B3))|].
apply List.Forall_cons;[exact(YktF start _ _ _(proj1 M)S2(Ydr _ _ _ _(log_loop_work _)))|].
apply List.Forall_cons;[|apply List.Forall_nil].
refine(YktF start _ _ _(proj1 M)S7(YkqF start M Ykss _ _ Dels B5));vm_compute;reflexivity.
Qed.
Local Opaque tx_loops.
End Transaction.
End QdPb.
Module QdPc.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import Qat Qa9 QaQ QaM QJ Qab QQ QvP Qh5.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qsj QlT Qyj Qaw QGg QFF QSB QvG.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QaM QcJ QJ Qab Qaw Qsj Q8z QJ3 QDo QvG QeW.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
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
Import Qby QaQ QdO QQ QG QN QJ QaT Qat Qas Qab ProtectedGlobal Qaw QT QaM Qar QFu QET Qh5 SiteTracker QbX Qr5 QvP Qmv QbY QRa QAi QS7 QkY QTV Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc QgW QhI QfS QWx Qcc QiZ QcGX Qs9 QaP.
Import QaX QWA QPM Qb1J Qcl Qcn QcR Qcy Qb6 Qai.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdOu QdOv QdOt QdOy QFv Qcg Qff QdOx QdPO Qjq QjS Qfl QdLF QdPP QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdPb Qcc Qar Qcy.
  Definition Yww:prog 64:=Yh guestFn_process_unchecked_system_transaction.
  Definition YktI:N:=6*10^28.
Definition YktJ:Prop:=covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yww sys ->Ybt heap_rate Yww sys YcTh YktI).
Definition YktK:Prop:=covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yww sys ->YbZ Yww sys merge_program Y5O).
Definition system_list:list(mlstring*N):=((strlit "merge_tx_into_block",Y5O)::Ysn).
Definition system_seed:list(mlstring*N):=((strlit "update_builder_from_tx",YktI)::message_rows).
Definition system_rows:list(mlstring*N):=Eval vm_compute in match row_table[] (Yjj system_list)system_seed[strlit "incorporate_tx_into_block"]with Some l=>l|None=>[]end.
Definition system_flat:N:=Eval vm_compute in match row_price[] (Yjj system_list)system_rows Yww with Some n=>n|None=>0 end.
Definition system_price:N:=Eval vm_compute in system_flat+heap_rate*2952790018.
Lemma system_rows_are:row_table[] (Yjj system_list)system_seed[strlit "incorporate_tx_into_block"]=Some system_rows.
Proof. vm_cast_no_check(eq_refl(Some system_rows)). Qed.
Lemma system_computed:YZ6(row_price[] (Yjj system_list)system_rows Yww)system_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma system_price_is:system_flat+heap_rate*2952790018=system_price.
Proof. vm_compute;reflexivity. Qed.
Section System.
Context(start:state 64 HostMemory.HostMemory).
Local Opaque Yjj Ysn message_rows row_table row_price system_rows.
Theorem system_paid_at:List.Forall(YaW QG.entry_call start)Ysn ->YcM heap_rate QG.entry_call start(Ybh message_rows) -> (forall sys,reached QG.entry_call start Yww sys ->YbZ Yww sys merge_program Y5O) -> (forall sys,reached QG.entry_call start Yww sys ->Ybt heap_rate Yww sys YcTh YktI) ->Ybt heap_rate QG.entry_call start Yww system_flat.
Proof.
intros G Rows Merge Builder x Rx Mx Hx.
assert(Gl:List.Forall(YaW Yww x)system_list).
{ apply List.Forall_cons;[exact(put_given _ _ _ _ _ Ykt7(Merge x Rx))|].
refine(List.Forall_impl _ _ G);intros a;exact(YktB _ _ _ _ Rx a). }
pose proof(YBK Yww x system_list Gl)as E.
assert(Seed:YcM heap_rate Yww x(Ybh system_seed))by exact(YktG _ _ _ _ _ _ _ Ykt8(Builder x Rx) (YktD _ _ _ _ Rx _ _ Rows)).
pose proof(Ykrg heap_rate Yww x[] (Yjj system_list)_ E(List.Forall_nil _)system_seed system_rows Seed system_rows_are)as Paid.
exact(Ykrf heap_rate Yww x[] (Yjj system_list)system_rows Yww system_flat E(List.Forall_nil _)Paid(some_value _ _ system_computed)x(reached_root _ _)Mx Hx).
Qed.
End System.
Theorem system_paid:YjL YFC YE1 ->YK2 ->YktK ->YktJ ->Yyx heap_rate Yww system_flat.
Proof.
intros G Bl M B;refine(Ya8 _ _ _(Yab _ _(Ykry G Bl)(Yab _ _ M B))).
intros input ctxt s0 k((L&Rows) &Mg&Bd);exact(system_paid_at _ L Rows Mg Bd).
Qed.
  Definition system_mark(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)q=>bool_decide(f=strlit "state_fresh_tx")&&match q with DecCall v _ _ _(DecCall w _ _ _ _)=>bool_decide(v=strlit "code")&&bool_decide(w=strlit "te")|_=>false end|_=>false end.
Theorem YktL {F}(start u:state 64 F):mapped start ->base_addr start=n2w 2701131776 ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start Yww u ->has_heap u.
Proof.
intros M B U P Site.
assert(A:YZ u).
{ refine(Yld system_mark start u Yww 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct A as(h&fp&sp& (Ph&_) & (Low&High&_)).
exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]].
Qed.
Theorem system_phase:YjL YFC YE1 ->YK2 ->YktK ->YktJ ->phase_ok SystemCall system_price.
Proof.
intros G Bl Mg Bd;refine(Ya8 _ _ _(Yab _ _(Yab _ _ Ye5 Ycn)(system_paid G Bl Mg Bd))).
intros input ctxt s0 k((D&Facts) &Sys).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
intros u r z j At Mu E Nt W.
pose proof(YkUs _ _ _ _ _ Sys u r z j At Mu(YktL _ u M B U P At)E Nt W)as Le.
rewrite<-system_price_is;pose proof(N.mul_le_mono_l _ _ heap_rate(room_cap u));lia.
Qed.
End QdPc.
Module QdPd.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import Qat Qa9 QaQ QaM QJ Qab QvP Qh5.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qsj QlT Qyj QFF QSB QvG.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QN QaM QcJ QJ Qab Qsj Q8z QJ3 QDo QvG QeW.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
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
Import Qby QaQ QdO QN QJ QaT Qat Qas Qab ProtectedGlobal QT QaM QFu QET Qh5 SiteTracker QbX Qr5 QvP Qmv QbY QRa QAi QS7 QkY QTV Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc QhI QfS QWx QiZ Qs9 QaP.
Import QaX QWA QPM Qb1J.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdOu QdOv QdOt QdOy QFv Qcg QdPO Qjq Qfl QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdPb QdPc QdJs QdJu.
  Definition YktM(o:option N):N:=match o with Some n=>n|None=>0 end.
Definition requests_checked:N:=Eval vm_compute in YktM(YkYq system_flat).
Definition requests_tail:N:=Eval vm_compute in YktM(YkYp requests_checked).
Definition requests_price:N:=Eval vm_compute in 200+receipt_extra+requests_tail+heap_rate*2952790018.
Lemma YktN:YZ6(YkYq system_flat)requests_checked=true/\YZ6(YkYp requests_checked)requests_tail=true.
Proof. split;vm_cast_no_check(eq_refl true). Qed.
Lemma requests_price_is:200+receipt_extra+requests_tail+heap_rate*2952790018=requests_price.
Proof. vm_compute;reflexivity. Qed.
Theorem requests_phase:YjL YFC YE1 ->YK2 ->YktK ->YktJ ->phase_ok Requests requests_price.
Proof.
intros G Bl M B;rewrite<-requests_price_is.
exact(YkYs heap_rate system_flat requests_checked requests_tail(system_paid G Bl M B) (some_value _ _(proj1 YktN)) (some_value _ _(proj2 YktN))).
Qed.
End QdPd.
Module QdPe.
Import QcR Qfl QhS.
Import NArith.
Open Scope N_scope.
  Theorem YktO:YMp today.
Proof. exact(YkL2 Ycn). Qed.
End QdPe.
Module QdPf.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QeQ QU QT QN QbA QQ QaN QaA QdH QaZ QdKY Qd0 QdKa QJ Qac QaM QaI3 Qa05.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst.
  Definition at_dec key(p:prog 64):bool:=match p with Dec k _ _ _=>bool_decide(k=key) |_=>false end.
Definition YktP:=site[nested;nested;nested;left_seq]merkle.
Definition YktQ:=site[nested;nested;nested;right_seq]merkle.
Definition YktR:=site[nested;nested]YktQ.
Definition YktS:=site[nested;nested;nested;right_seq;nested;nested;nested;right_seq;right_seq;nested]merkle.
Definition var_ key:exp 64:=Var Local(strlit key).
Definition YktT:exp 64:=panLang.Shift ast.Lsl(panLang.Const(n2w 1)) (var_ "dn").
Example merkle_shape:merkle=DecCall(strlit "dl")One(strlit "ceil_log2") [var_ "limit"] (DecCall(strlit "dn")One(strlit "ceil_log2") [var_ "n"] (DecCall(strlit "target")One(strlit "max") [var_ "dl";var_ "dn"] (Seq YktP YktQ))) /\ YktQ=DecCall(strlit "mark")One(strlit "heap_mark") [] (Dec(strlit "size")One YktT YktR) /\ prefix_target(at_dec cur) [strlit "size"]YktR=Some(Dec cur One(var_ "size")YktS) /\ YktS=Seq Ya3S(match YktS with Seq _ q=>q|_=>panLang.Skip end).
Proof. repeat split;reflexivity. Qed.
Local Transparent Yi guestAst.
Lemma log_decl:FLOOKUP Yi(strlit "ceil_log2")=Some([(strlit "n",One)],(Yh guestFn_ceil_log2,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition full:N:=2^30.
Lemma YktU d:full<=2^d ->(d=0 \/2^(d-1)<full) ->d=30.
Proof.
unfold full;intros A[->|B];[change(2^0)with 1 in A;change(2^30)with 1073741824 in A;lia|].
apply N.pow_le_mono_r_iff in A;[|lia]. apply N.pow_lt_mono_r_iff in B;lia.
Qed.
Theorem YktV {F} (s:state 64 F):mapped s ->Ya s(strlit "n") (n2w full) ->Ya3i s merkle.
Proof.
destruct merkle_shape as(Sh&Sh1&Pre&Rows);intros M N v t E;rewrite Sh in E.
destruct(Yz3 _ _ _ _ _ _ s s t v(reached_root _ _)E)as(vs&b&ls&rt&val&z&last&_&_&_&R1&_&E1);clear E.
pose proof(YI _ _ _ _ R1 M)as M1.
pose proof(YkcJ(strlit "n") (strlit "dl")val z s _ ltac:(vm_compute;reflexivity)N)as N1.
set(s1:=set_var _ val _)in*;assert(Ms1:mapped s1)by exact M1;clearbody s1;clear M1 R1 M N s.
destruct(Yz3 _ _ _ _ _ _ s1 s1 last v(reached_root _ _)E1)as(vs2&b2&ls2&rt2&val2&z2&last2&A2&L2&_&R2&_&E2);clear E1.
cbn[extra.OPT_MMAP var_ eval]in A2;rewrite N1 in A2;injection A2 as<-;rewrite(proj1 Ms1)in L2.
destruct(YkcM _ _ _ _ _ _ _ _ 0%nat(strlit "n")One(n2w full)log_decl L2 eq_refl eq_refl)as(-> &Ln).
destruct(Yc5M(set_locals ls2(dec_clock s1))z2 full val2 ltac:(vm_compute;discriminate)Ln R2)as(d& -> &_&Up&Low).
pose proof(YktU d Up Low);subst d.
pose proof(YI _ _ _ _ R2 Ms1)as M2.
pose proof(YkcJ(strlit "n") (strlit "dn") (ValWord(n2w 30))z2 s1 _ ltac:(vm_compute;reflexivity)N1)as N2.
set(s2:=set_var _ _(set_locals _ z2))in*;assert(D2:Ya s2(strlit "dn") (n2w 30))by(unfold s2,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ms2:mapped s2)by exact M2;clearbody s2;clear M2 R2 L2 Ln Ms1 N1 Up Low.
destruct(Yz3 _ _ _ _ _ _ s2 s2 last2 v(reached_root _ _)E2)as(vs3&b3&ls3&rt3&val3&z3&last3&_&_&_&R3&_&E3);clear E2.
pose proof(YI _ _ _ _ R3 Ms2)as M3.
pose proof(YkcJ(strlit "n") (strlit "target")val3 z3 s2 _ ltac:(vm_compute;reflexivity)N2)as N3.
pose proof(YkcJ(strlit "dn") (strlit "target")val3 z3 s2 _ ltac:(vm_compute;reflexivity)D2)as D3.
set(s3:=set_var _ val3 _)in*;assert(Ms3:mapped s3)by exact M3;clearbody s3;clear M3 R3 Ms2 N2 D2.
assert(Zero:evaluate(YktP,s3)=(None,s3)).
{ match eval hnf in YktP with If ?g ?l ?r=>change YktP with(If g l r)end.
rewrite evaluate_eqn;cbn[evaluate_body];cbn[eval];rewrite N3.
change(word_cmp Equal(n2w full:word 64) (n2w 0))with false;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false;cbv iota.
rewrite evaluate_eqn;reflexivity. }
rewrite evaluate_eqn in E3;cbn[evaluate_body]in E3;rewrite fix_clock_evaluate,Zero,Sh1 in E3.
destruct(Yz3 _ _ _ _ _ _ s3 s3 last3 v(reached_root _ _)E3)as(vs4&b4&ls4&rt4&val4&z4&last4&_&_&_&R4&_&E4);clear E3.
pose proof(YI _ _ _ _ R4 Ms3)as M4.
pose proof(YkcJ(strlit "dn") (strlit "mark")val4 z4 s3 _ ltac:(vm_compute;reflexivity)D3)as D4.
set(s4:=set_var _ val4 _)in*;assert(Ms4:mapped s4)by exact M4;clearbody s4;clear M4 R4 Ms3 N3 D3 Zero.
destruct(YDA _ _ _ _ _ s4 s4 last4 v(reached_root _ _)E4)as(sz&last5&V&_&_&E5);clear E4.
assert(Sz:exists w,sz=ValWord w/\w2n w=full).
{ unfold YktT,var_ in V;cbn[eval]in V;rewrite D4 in V;eexists;split;[symmetry;injection V as H;exact H|vm_compute;reflexivity]. }
destruct Sz as(w& -> &Wide).
assert(S5:Ya(set_var(strlit "size") (ValWord w)s4) (strlit "size")w)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(s5:=set_var _ _ s4)in*;assert(Ms5:mapped s5)by exact Ms4;clearbody s5.
destruct(checked_prefix _ _ _ _ Pre YktR s5 s5 last5 v(reached_root _ _)E5)as(u&last6&Path&Slots&E6).
pose proof(path_mapped _ _ _ _ Ms5 Path)as Mu.
destruct(YDA _ _ _ _ _ u u last6 v(reached_root _ _)E6)as(c&last7&Vc&_&_&E7).
unfold var_ in Vc;cbn[eval]in Vc;rewrite(Slots _(or_introl eq_refl)),S5 in Vc;injection Vc as<-.
rewrite Rows in E7;destruct(YdO Ya3S _ _ _ _(fun a b w' X=>YfU Ya3S ltac:(vm_compute;reflexivity)a b _ X)E7)as(e&Loop&_).
refine(Ykcs(set_var cur(ValWord w)u)_ w Mu _ _ _ Loop);[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|rewrite Wide;vm_compute;reflexivity|rewrite Wide;vm_compute;reflexivity].
Qed.
  Definition offset m:=(4^m-1)/3.
Definition tree_state {F} m(s:state 64 F):Prop:=Ya s szname(n2w(4^m)) /\Ya s off(n2w(offset m)) /\Ya s kname(n2w m).
Definition nkey:=strlit "n".
Lemma sixteen m:m<=15 ->List.In m[0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15].
Proof. intro H;cbn[List.In];lia. Qed.
Lemma YktW m:m<=15 ->4^m<=full/\(m<15 ->4^m<full) /\offset m+4^m=offset(m+1) /\offset(m+1)<2^63/\4^m*4=4^(m+1) /\4^15=full.
Proof. intro H;apply sixteen in H;cbn[List.In]in H;repeat(destruct H as[<-|H];[repeat split;vm_compute;reflexivity||discriminate|]);contradiction H. Qed.
Lemma YktX {F} (s t:state 64 F)k key v w:locals t=locals s|+ (k,v) ->k<>key ->Ya s key w ->Ya t key w.
Proof. intros E D W;unfold Ya;rewrite E,FLOOKUP_UPDATE;destruct(decide _);[congruence|exact W]. Qed.
Lemma YktY {F} (s t:state 64 F)k w:locals t=locals s|+ (k,ValWord w) ->Ya t k w.
Proof. intros E;unfold Ya;rewrite E,FLOOKUP_UPDATE;destruct(decide _);[reflexivity|contradiction]. Qed.
Lemma YktZ {F} m(s t:state 64 F):m<=15 ->tree_state m s ->evaluate(bump,s)=(None,t) ->tree_state(m+1)t.
Proof.
intros Le(Z&O&K)E;destruct(YktW m Le)as(_&_&Off&_&Four&_).
change bump with(Seq(Assign Local off(Op Add[Var Local off;Var Local szname])) (Seq(Assign Local szname(panLang.Shift ast.Lsl(Var Local szname) (Const(n2w 2)))) (Assign Local kname(increment kname(n2w 1)))))in E.
destruct(Ya5 _ _ _ _ E)as(u&A&E2);destruct(Ya5 _ _ _ _ E2)as(v&B&C);clear E E2.
destruct(Ya3u _ _ _ _ A)as(a&A1&A2);destruct(Ya3u _ _ _ _ B)as(b&B1&B2);destruct(Ya3u _ _ _ _ C)as(c&C1&C2);clear A B C.
assert(a=ValWord(n2w(offset(m+1))))as ->.
{ cbn[eval extra.OPT_MMAP]in A1;rewrite O,Z in A1;change(Some(ValWord(n2w(offset m)+(n2w(4^m)+n2w 0))%w)=Some a)in A1;rewrite(proj1 WORD_ADD_0),word_add_n2w,Off in A1;congruence. }
assert(Zu:Ya u szname(n2w(4^m)))by exact(YktX s u off szname _ _ A2 ltac:(discriminate)Z).
assert(b=ValWord(n2w(4^(m+1))))as ->.
{ cbn[eval]in B1;rewrite Zu in B1;change(Some(ValWord(word_lsl(n2w(4^m))2))=Some b)in B1;unfold word_lsl in B1.
rewrite w2n_n2w,N.mod_small in B1 by(destruct(YktW m Le)as(Top&_);change(dimword 64)with 18446744073709551616;unfold full in Top;change(2^30)with 1073741824 in Top;lia).
change(2^2)with 4 in B1;rewrite Four in B1;change(dimindex 64-1<?2)with false in B1;cbv iota in B1;congruence. }
assert(Kv:Ya v kname(n2w m))by exact(YktX u v szname kname _ _ B2 ltac:(discriminate) (YktX s u off kname _ _ A2 ltac:(discriminate)K)).
rewrite(Ybj _ _ _ _ Kv),word_add_n2w in C1;injection C1 as<-.
split;[|split].
- exact(YktX v t kname szname _ _ C2 ltac:(discriminate) (YktY u v _ _ B2)).
- exact(YktX v t kname off _ _ C2 ltac:(discriminate) (YktX u v szname off _ _ B2 ltac:(discriminate) (YktY s u _ _ A2))).
- exact(YktY v t _ _ C2).
Qed.
Lemma Ykta {F} (s t:state 64 F)z c:Ya s szname z ->Ya s cnt c ->evaluate(count_guard,s)=(None,t) -> (forall key,key<>cnt ->FLOOKUP(locals t)key=FLOOKUP(locals s)key) /\Ya t cnt(if w2n z<?w2n c then z else c).
Proof.
intros Z C E;split;[destruct(Ya3w _ _ E)as(x&_&K&_);exact K|].
change count_guard with(@If 64(Cmp Lower(Var Local szname) (Var Local cnt)) (Assign Local cnt(Var Local szname))panLang.Skip)in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Z,C in E;cbn[ValWord word_cmp]in E;rewrite word_lo_w2n in E.
destruct(N.ltb_spec(w2n z) (w2n c)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E;destruct(Ya3u _ _ _ _ E)as(v&V&L);cbn[eval]in V;rewrite Z in V;injection V as<-;exact(YktY _ _ _ _ L).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in E;cbv iota in E;rewrite evaluate_eqn in E;injection E as<-;exact C.
Qed.
Lemma Yktb {F} (s t:state 64 F):mapped s ->Ya s cnt(n2w full) ->evaluate(subtree,s)<>(None,t).
Proof.
intros M C E;destruct(YbP _ _ _ _ _ E Logic.I)as(vs&p&ls&rt&v&u&A&L&R&_);rewrite(proj1 M)in L.
destruct(YkcM _ _ _ _ _ _ _ _ 1%nat nkey One(n2w full)merkle_decl L eq_refl(YkcE s _ _ 1%nat(Var Local cnt)_ A eq_refl C))as(-> &N).
exact(YktV(set_locals ls(dec_clock s))M N v u R).
Qed.
Lemma tree_step {F} m w(s t:state 64 F):mapped s ->m<=15 ->tree_state m s ->Ya s nkey w ->offset m<w2n w ->evaluate(YVl,s)=(None,t) ->tree_state(m+1)t/\Ya t nkey w/\(m=15 ->w2n w<=offset 16).
Proof.
intros M Le(Z&O&K)N Guard E;destruct(YktW m Le)as(Top&_&Off&Fit&_&Last).
split;[|split;[unfold Ya;rewrite(Ybg nkey YVl ltac:(vm_compute;reflexivity)_ _ _ E Logic.I);exact N|]].
all:rewrite Ya3t,evaluate_eqn in E;cbn[evaluate_body]in E.
all:assert(Cv:eval s count_expr=Some(ValWord(w-n2w(offset m))%w))by(change count_expr with(Op asm.Sub[Var Local nkey;Var Local off]:exp 64);cbn[eval extra.OPT_MMAP];rewrite N,O;reflexivity).
all:rewrite Cv in E;destruct(bool_decide _)in E;[|discriminate E];set(entry:=set_locals(locals s|+_)s)in E.
all:destruct(evaluate(Seq count_guard(Seq subtree bump),entry))as[[r|]final]eqn:P;[discriminate E|injection E as<-].
all:destruct(Ya5 _ _ _ _ P)as(u&G&Q);destruct(Ya5 _ _ _ _ Q)as(v&A&B).
all:assert(Ze:Ya entry szname(n2w(4^m)))by exact(YktX s entry cnt szname _ _ eq_refl ltac:(discriminate)Z).
all:destruct(Ykta _ _ _ _ Ze(YktY s entry _ _ eq_refl)G)as(Keep&Cu);destruct(Yy4 _ _ _ _ A)as(Lv&_).
- assert(Sv:tree_state m v).
{ unfold tree_state,Ya;rewrite Lv,!Keep by discriminate;unfold entry;cbn[locals set_locals];rewrite !FLOOKUP_UPDATE;repeat(destruct(decide _);[discriminate|]);split;[exact Z|split;[exact O|exact K]]. }
destruct(YktZ m v final Le Sv B)as(Z' &O' &K').
unfold tree_state,Ya;cbn[locals set_locals];unfold res_var;destruct(FLOOKUP(locals s)cnt);rewrite ?FLOOKUP_UPDATE,?DOMSUB_FLOOKUP_THM;repeat(destruct(decide _);[discriminate|]);split;[exact Z'|split;[exact O'|exact K']|exact Z'|split;[exact O'|exact K']].
- intros ->;rewrite Last in*.
assert(Lo:w2n(n2w(offset 15):word 64)=offset 15)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;change(2^63)with 9223372036854775808 in Fit;lia).
assert(Wf:w2n(n2w full:word 64)=full)by(vm_compute;reflexivity).
assert(Df:w2n(w-n2w(offset 15))%w=w2n w-offset 15)by(rewrite word_sub_w2n,Lo;[reflexivity|apply WORD_LS;rewrite Lo;lia]).
rewrite Wf,Df in Cu;destruct(N.ltb_spec full(w2n w-offset 15))as[Big|Small].
+exfalso;exact(Yktb u v(YI _ _ _ _ G M)Cu A).
+change(15+1)with 16 in Off;lia.
Qed.
Definition Yktc:=Ya3Q|+ (strlit "merkleize",Ykd2).
Lemma Yktd {F}:@Ya3H F Yktc.
Proof. apply Ya3N;[exact Ya3R|exact Ykd3]. Qed.
Definition Ykte:=1+Ykd2.
Example chunk_price_checked:summarize Yktc YVl=Some Ykte.
Proof. vm_compute;reflexivity. Qed.
Lemma guard_word {F} m w(s:state 64 F):m<=16 ->tree_state m s ->Ya s nkey w ->eval s outer_guard=Some(ValWord(if offset m<?w2n w then n2w 1 else n2w 0)).
Proof.
intros Le(_&O&_)N;unfold outer_guard;cbn[eval];rewrite O;change(FLOOKUP(locals s)(strlit "n"))with(FLOOKUP(locals s)nkey);rewrite N;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w.
assert(Fit:offset m<2^63).
{ destruct(N.eq_dec m 16)as[->|D];[vm_compute;reflexivity|destruct(YktW m ltac:(lia))as(_&_&Off&Top&_);lia]. }
change(2^63)with 9223372036854775808 in Fit;rewrite N.mod_small by(change(dimword 64)with 18446744073709551616;lia);reflexivity.
Qed.
Lemma Yktf {F} w i:forall m(s:state 64 F),m+N.of_nat i=16 ->mapped s ->tree_state m s ->Ya s nkey w ->(m=16 ->w2n w<=offset 16) ->clock s<=N.of_nat i*(1+Ykte)+clock(snd(evaluate(YOz,s))) /\ forall t,evaluate(YOz,s)=(None,t) ->exists k,k<=16/\Ya t kname(n2w k).
Proof.
change YOz with(While outer_guard YVl);induction i as[|i IH];intros m s Sum M St N End.
2:rewrite Nat2N.inj_succ,N.mul_succ_l.
all:assert(Le:m<=16)by lia;pose proof(guard_word m w s Le St N)as G;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,G;cbn[ValWord].
all:destruct(N.ltb_spec(offset m) (w2n w))as[More|Done].
- assert(Eq:m=16)by lia;specialize(End Eq);subst m;lia.
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false;cbn[snd];split;[apply N.le_add_l|intros t[= <-];exists m;split;[exact Le|exact(proj2(proj2 St))]].
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true;cbv iota;destruct(clock s=?0)eqn:Z;[apply N.eqb_eq in Z;split;[cbn[snd];rewrite Z;apply N.le_0_l|intros t H;discriminate H]|apply N.eqb_neq in Z].
pose proof(Ya3J Yktc Yktd _ _ chunk_price_checked(dec_clock s)M)as B.
destruct(evaluate(YVl,dec_clock s))as[[o|]u]eqn:E;cbn[snd clock dec_clock set_clock]in B.
+pose proof(YfU YVl ltac:(vm_compute;reflexivity)_ _ _ E)as Flow.
destruct o;try contradiction Flow;(split;[cbn[snd];lia|intros t H;discriminate H]).
+destruct(tree_step m w(dec_clock s)u M ltac:(lia)St N More E)as(St' &N' &Last).
destruct(IH(m+1)u ltac:(lia) (YI _ _ _ _ E M)St' N' ltac:(intro H;apply Last;lia))as(Cost&Fin);split;[lia|exact Fin].
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false;cbn[snd];split;[apply N.le_add_l|intros t[= <-];exists m;split;[exact Le|exact(proj2(proj2 St))]].
Qed.
End QdPf.
Module QdPg.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QeQ QU QT QN QaY QbA QQ QaN QdH QaZ QdKY QJ QaM Qa06 QdPf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst.
  Definition clear_call:prog 64:=match Ya4D with Seq c _=>c|_=>panLang.Skip end.
Definition finish_rest:prog 64:=match Ya4D with Seq _(Seq _ r)=>r|_=>panLang.Skip end.
Definition Yktg:=site[nested;nested;nested]progressive.
Example progressive_shape:Ya4D=Seq clear_call(Seq Ya4F finish_rest) /\ Yktg=Dec kname One(Const(n2w 0)) (Dec off One(Const(n2w 0)) (Dec szname One(Const(n2w 1)) (Seq YOz Ya4D))).
Proof. split;reflexivity. Qed.
Definition clear_price:=match summarize Yktc clear_call with Some n=>n|None=>0 end.
Definition rest_price:=match summarize Yktc finish_rest with Some n=>n|None=>0 end.
Example Ykc8:summarize Yktc clear_call=Some clear_price/\summarize Yktc finish_rest=Some rest_price.
Proof. split;vm_compute;reflexivity. Qed.
Lemma finish_known {F} (s:state 64 F)k:mapped s ->Ya s kname(n2w k) ->k<=16 ->clock s<=clear_price+(32+rest_price)+clock(snd(evaluate(Ya4D,s))).
Proof.
intros M K Le;rewrite(proj1 progressive_shape);apply YTz.
- exact(Ya3J Yktc Yktd _ _(proj1 Ykc8)s M).
- intros t E;pose proof(YI _ _ _ _ E M)as Mt;apply YTz.
+assert(Kt:Ya t kname(n2w k))by(unfold Ya;rewrite(Ybg kname clear_call ltac:(vm_compute;reflexivity)_ _ _ E Logic.I);exact K).
pose proof(Ya4J t _(proj1 Mt)Kt)as B;rewrite w2n_n2w,N.mod_small in B by(change(dimword 64)with 18446744073709551616;lia);lia.
+intros u G;exact(Ya3J Yktc Yktd _ _(proj2 Ykc8)u(YI _ _ _ _ G Mt)).
Qed.
Definition tree_price:=16*(1+Ykte)+(clear_price+(32+rest_price)).
Theorem Ykth {F}:@YFc F Yktg tree_price.
Proof.
intros s M;rewrite(proj2 progressive_shape).
apply Ya1A with(w:=n2w 0);[reflexivity|];apply Ya1A with(w:=n2w 0);[reflexivity|];apply Ya1A with(w:=n2w 1);[reflexivity|].
cbv zeta;set(u:=set_locals _(set_locals _(set_locals _ s)));assert(Mu:mapped u)by exact M.
assert(St:tree_state 0 u)by(unfold tree_state,Ya,u;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split).
clearbody u;destruct(FLOOKUP(locals u)nkey)as[[[w]|?|? ?]|]eqn:N.
{ destruct(Yktf w 16%nat 0 u eq_refl Mu St N ltac:(discriminate))as(Cost&Fin);apply YTz;[exact Cost|].
intros t E;destruct(Fin t E)as(k&Le&K);exact(finish_known t k(YI _ _ _ _ E Mu)K Le). }
all:change YOz with(While outer_guard YVl);assert(G:eval u outer_guard=None)by(unfold outer_guard;cbn[eval];change(FLOOKUP(locals u)(strlit "n"))with(FLOOKUP(locals u)nkey);rewrite N;destruct(FLOOKUP(locals u)off)as[[[?]|?|? ?]|];reflexivity).
all:rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(While _ _));cbn[evaluate_body];rewrite G;cbn[snd];apply N.le_add_l.
Qed.
Definition Ykti:=match surround_price Yktc[nested;nested;nested]progressive tree_price with Some n=>n|None=>0 end.
Example progressive_capped_checked:surround_price Yktc[nested;nested;nested]progressive tree_price=Some Ykti.
Proof. vm_compute;reflexivity. Qed.
Theorem Yktj {F}:@Ya37 F(strlit "merkleize_progressive")Ykti.
Proof.
eapply Ya38;[exact progressive_decl|].
exact(Ya3b Yktc[nested;nested;nested]progressive _ _ Yktd Ykth progressive_capped_checked).
Qed.
Definition Yktk:=Yktc|+ (strlit "merkleize_progressive",Ykti).
Lemma Yktl {F}:@Ya3H F Yktk.
Proof. apply Ya3N;[exact Yktd|exact Yktj]. Qed.
End QdPg.
Module QdPh.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QeQ QU QT QN QaY QbA QQ Qfj QaN QdH QdKY QdKZ QdKa QJ QaM QdPg.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst.
  Definition Yktm:=Ya21(Ya21(Ya21 Yktk guestAst)guestAst)guestAst.
Lemma Yktn {F}:@Ya3H F Yktm.
Proof. apply Ya3L,Ya3L,Ya3L,Yktl. Qed.
Definition price_in(m:YoP) (f:mlstring):N:=match FLOOKUP m f with Some n=>n|None=>0 end.
Definition list_price f:=Yko 32*(1+(1+price_in Yktm f)).
Local Transparent Yi guestAst.
Definition Ykto:=List.map strlit["htr_pbytes";"htr_withdrawal";"htr_deposit";"htr_wdreq";"htr_cons";"htr_bdep";"htr_bexit"].
Definition Yktp(m:YoP):=List.forallb(fun f=>match FLOOKUP m f with Some _=>true|None=>false end)Ykto.
Example list_functions_priced:Yktp Yktm=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yktq:List.In(strlit "htr_pbytes",2%nat)YVQ. Proof. apply Ykci;vm_compute;reflexivity. Qed.
Lemma Yktr:List.In(strlit "htr_withdrawal",1%nat)YVQ. Proof. apply Ykci;vm_compute;reflexivity. Qed.
Lemma Ykts:List.In(strlit "htr_deposit",1%nat)YVQ. Proof. apply Ykci;vm_compute;reflexivity. Qed.
Lemma Yktt:List.In(strlit "htr_wdreq",1%nat)YVQ. Proof. apply Ykci;vm_compute;reflexivity. Qed.
Lemma Yktu:List.In(strlit "htr_cons",1%nat)YVQ. Proof. apply Ykci;vm_compute;reflexivity. Qed.
Lemma Yktv:List.In(strlit "htr_bdep",1%nat)YVQ. Proof. apply Ykci;vm_compute;reflexivity. Qed.
Lemma Yktw:List.In(strlit "htr_bexit",1%nat)YVQ. Proof. apply Ykci;vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Local Opaque Yktm.
Lemma Yktx {F} f:List.In f Ykto ->@Ya37 F f(price_in Yktm f).
Proof.
intro In;pose proof(proj1(List.forallb_forall _ _)list_functions_priced f In)as P;cbv beta in P.
apply Yktn;unfold price_in;destruct(FLOOKUP Yktm f);[reflexivity|discriminate P].
Qed.
Lemma Ykty {F} f args i:List.In f Ykto ->@YFc F(counted_call f args i) (1+price_in Yktm f).
Proof.
intro In;rewrite<-(N.add_0_r(1+_));apply Ya3A;[exact(Ya3C f args _(Yktx f In))|].
intros s _;exact(YGj(Assign Local i(increment i(n2w 1)))0 eq_refl s).
Qed.
Definition Yktz:=strlit "roots".
Definition i_key:=strlit "i".
Lemma list_loop {F} g f args j:List.In f Ykto ->List.In(f,j)YVQ ->List.nth_error args j=Some(slot(Var Local Yktz)i_key 32) -> @YFc F(While g(counted_call f args i_key)) (list_price f).
Proof.
intros Is In Arg;unfold list_price;apply(Ykcc YVQ g f args i_key Yktz 32 j _ YkcT In Arg); [vm_compute;reflexivity|lia|exact(Ykty f args i_key Is)].
Qed.
Lemma Yku0(P:list edge ->N ->Prop)a x b y:P a x ->P b y ->forall q k,List.In(q,k) [(a,x);(b,y)] ->P q k.
Proof. intros A B q k[E|[E|[]]];injection E as<- <-;assumption. Qed.
Lemma listed f:List.existsb(fun g=>bool_decide(g=f))Ykto=true ->List.In f Ykto.
Proof. intro H;apply List.existsb_exists in H as(x&In&E);apply bool_decide_spec in E;subst;exact In. Qed.
Definition payload:=Yh guestFn_htr_payload.
Definition rights n:=List.repeat right_seq n.
Definition nests n:=List.repeat nested n.
Definition Yku1:=(nests 3++rights 13++nests 5++[left_seq])%list.
Definition Yku2:=(nests 3++rights 13++nests 5++rights 3++nests 2++rights 2++[left_seq])%list.
Definition Yku3(p:prog 64):exp 64:=match p with While g _=>g|_=>Const(n2w 0)end.
Definition Yku4(p:prog 64):list(exp 64):=match p with While _(Seq(Call _ _ a)_)=>a|_=>[]end.
Lemma Yku5:site Yku1 payload=While(Yku3(site Yku1 payload)) (counted_call(strlit "htr_pbytes") (Yku4(site Yku1 payload))i_key) /\ List.nth_error(Yku4(site Yku1 payload))2=Some(slot(Var Local Yktz)i_key 32) /\ site Yku2 payload=While(Yku3(site Yku2 payload)) (counted_call(strlit "htr_withdrawal") (Yku4(site Yku2 payload))i_key) /\ List.nth_error(Yku4(site Yku2 payload))1=Some(slot(Var Local Yktz)i_key 32).
Proof. repeat split;reflexivity. Qed.
Definition Yku6:=[(Yku1,list_price(strlit "htr_pbytes"));(Yku2,list_price(strlit "htr_withdrawal"))].
Definition payload_price:=match YiL Yktm Yku6 payload with Some n=>n|None=>0 end.
Example payload_price_checked:YiL Yktm Yku6 payload=Some payload_price.
Proof. vm_compute;reflexivity. Qed.
Theorem Yku7 {F}:@YFc F payload payload_price.
Proof.
destruct Yku5 as(L1&A1&L2&A2).
refine(Ykcf Yktm Yktn payload Yku6 _ _ payload_price_checked).
apply Yku0.
- rewrite L1;exact(list_loop _ _ _ 2(listed(strlit "htr_pbytes")eq_refl)Yktq A1).
- rewrite L2;exact(list_loop _ _ _ 1(listed(strlit "htr_withdrawal")eq_refl)Yktr A2).
Qed.
  Definition YGD:=strlit "kind".
Definition step_i:prog 64:=Assign Local i_key(increment i_key(n2w 1)).
Fixpoint dispatch args(fs:list(N*mlstring)):prog 64:=match fs with[]=>step_i|(c,f)::r=>Seq(If(Cmp Equal(Var Local YGD) (Const(n2w c))) (Call(Some(None,None))f args)panLang.Skip) (dispatch args r)end.
Definition differs(w:word 64) (x:N*mlstring):bool:=negb(bool_decide(w=n2w(fst x))).
Fixpoint pick(w:word 64) (fs:list(N*mlstring)):option mlstring:=match fs with[]=>None|(c,f)::r=>if bool_decide(w=n2w c)then if List.forallb(differs w)r then Some f else None else pick w r end.
Lemma kind_guard {F} (s:state 64 F)w c:Ya s YGD w ->eval s(Cmp Equal(Var Local YGD) (Const(n2w c)))=Some(ValWord(if bool_decide(w=n2w c)then n2w 1 else n2w 0)).
Proof. intro K;cbn[eval];rewrite K;reflexivity. Qed.
Lemma Yku8 {F} (s:state 64 F)w c f args p:Ya s YGD w ->bool_decide(w=n2w c)=false ->evaluate(Seq(If(Cmp Equal(Var Local YGD) (Const(n2w c))) (Call(Some(None,None))f args)panLang.Skip)p,s)=evaluate(p,s).
Proof.
intros K D;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body].
rewrite(kind_guard s w c K),D;cbn[ValWord];change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false;cbv iota;rewrite(evaluate_eqn panLang.Skip);reflexivity.
Qed.
Lemma Yku9 {F} args w fs:forall s:state 64 F,Ya s YGD w ->List.forallb(differs w)fs=true ->evaluate(dispatch args fs,s)=evaluate(step_i,s).
Proof.
induction fs as[|[c f]r IH];intros s K D;[reflexivity|];cbn[List.forallb]in D;apply andb_true_iff in D as(A&B);cbn[dispatch].
rewrite(Yku8 s w c f args _ K);[exact(IH s K B)|apply negb_true_iff;exact A].
Qed.
Lemma YkuA {F} args w f fs:forall s:state 64 F,Ya s YGD w ->pick w fs=Some f ->evaluate(dispatch args fs,s)=evaluate(counted_call f args i_key,s).
Proof.
induction fs as[|[c g]r IH];intros s K P;[discriminate P|];cbn[pick]in P;destruct(bool_decide(w=n2w c))eqn:D.
2:cbn[dispatch];rewrite(Yku8 s w c g args _ K D);exact(IH s K P).
destruct(List.forallb(differs w)r)eqn:R;[|discriminate P];injection P as ->;unfold counted_call;cbn[dispatch].
rewrite !(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite !fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body].
rewrite(kind_guard s w c K),D;cbn[ValWord];change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true;cbv iota.
destruct(evaluate(Call _ f args,s))as[[o|]t]eqn:E;[reflexivity|].
refine(Yku9 args w r t _ R);unfold Ya;rewrite(Ybg YGD(Call(Some(None,None))f args)eq_refl _ _ _ E Logic.I);exact K.
Qed.
Definition YZk:=[(0,strlit "htr_deposit");(1,strlit "htr_wdreq");(2,strlit "htr_cons");(3,strlit "htr_bdep");(4,strlit "htr_bexit")].
Definition YkuB:=Yh guestFn_htr_request_list.
Definition request_loop:=site[nested;nested;nested;left_seq]YkuB.
Definition YWf:list(exp 64):=match request_loop with While _(Seq(If _(Call _ _ a)_)_)=>a|_=>[]end.
Lemma request_shape:request_loop=While(Yku3 request_loop) (dispatch YWf YZk) /\ List.nth_error YWf 1=Some(slot(Var Local Yktz)i_key 32).
Proof. split;reflexivity. Qed.
Lemma YkuC {F} w f:pick w YZk=Some f ->List.In f Ykto ->List.In(f,1%nat)YVQ ->forall s:state 64 F,mapped s ->Ya s YGD w ->clock s<=list_price f+clock(snd(evaluate(request_loop,s))).
Proof.
intros P Is In s M K;destruct request_shape as(Sh&Arg);rewrite Sh;unfold list_price.
apply(YkcY(Yku3 request_loop)_(slot(Var Local Yktz)i_key 32)32(1+price_in Yktm f) (fun u=>Ya u YGD w)ltac:(lia));try auto.
- intros a Ma Ka;rewrite(YkuA YWf w f _ a Ka P);exact(Ykty f YWf i_key Is a Ma).
- intros a t Ma Ka E;rewrite(YkuA YWf w f _ a Ka P)in E.
refine(Ykca YVQ f YWf i_key(Var Local Yktz)32 1(fun u=>Ya u YGD w)YkcT In Arg eq_refl _ a t Ma Ka E).
intros b u _ Kb G;split;[unfold Ya;rewrite(Ybg YGD(counted_call f YWf i_key)ltac:(vm_compute;reflexivity)_ _ _ G Logic.I);exact Kb|].
refine(Ykcb _ _ _ _ _ _ _ G);vm_compute;reflexivity.
Qed.
  Fixpoint kept_path key(path:list edge) (p:prog 64):bool:=match path,p with|[],_=>true|nested::q,Dec k _ _ r=>negb(bool_decide(key=k))&&kept_path key q r|nested::q,DecCall k _ _ _ r=>negb(bool_decide(key=k))&&kept_path key q r|left_seq::q,Seq l _=>kept_path key q l|right_seq::q,Seq l r=>framed key l&&kept_path key q r|_,_=>false end%bool.
Lemma YkuD(a b:mlstring):bool_decide(a=b)=false ->a=b ->False.
Proof. intros D E;apply(proj2(bool_decide_spec _))in E;congruence. Qed.
Lemma some_value(a b:N):Some a=Some b ->a=b.
Proof. intro E;injection E as E;exact E. Qed.
Theorem YkuE {F} m key w n:@Ya3H F m ->forall path p b, (forall s:state 64 F,mapped s ->Ya s key w ->clock s<=n+clock(snd(evaluate(site path p,s)))) ->surround_price m path p n=Some b ->kept_path key path p=true ->forall s:state 64 F,mapped s ->Ya s key w ->clock s<=b+clock(snd(evaluate(p,s))).
Proof.
intros S path;induction path as[|e path IH];intros p b Core P Kp s M K;[injection P as<-;exact(Core s M K)|].
destruct e,p;try discriminate P;cbn[surround_price]in P;cbn[kept_path]in Kp;cbn[site]in Core.
- apply andb_true_iff in Kp as(D&Kp);apply negb_true_iff in D;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s _)as[v|];[|cbn[snd];lia];destruct(bool_decide(_=shape_of v));[|cbn[snd];lia].
match goal with|-context[evaluate(p,?u)]=>pose proof(IH p b Core P Kp u M)as B;assert(Ku:Ya u key w)by(unfold Ya;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[exfalso;exact(YkuD _ _ D(eq_sym Eq))|exact K])end.
specialize(B Ku);match goal with|-context[evaluate ?x]=>destruct(evaluate x)end;exact B.
- apply andb_true_iff in Kp as(D&Kp);apply negb_true_iff in D.
destruct(FLOOKUP m _)as[c|]eqn:L;[|discriminate P];destruct(surround_price m path p n)as[k|]eqn:Q;[|discriminate P];apply some_value in P;rewrite<-P;clear P.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|]; [|cbn[snd];lia]. rewrite(proj1 M).
destruct(lookup_code _ _ _)as[[q[ls sh]]|]eqn:Lk; [|cbn[snd];lia].
destruct(clock s=? 0)eqn:Z; [apply N.eqb_eq in Z;lia|]. apply N.eqb_neq in Z.
rewrite fix_clock_evaluate. pose proof(S _ _ L _ _ _ _ Lk(set_locals ls(dec_clock s))M)as Cal.
destruct(evaluate(q,_))as[[r|]t]eqn:E;cbn[snd clock set_locals dec_clock set_clock]in Cal.
2:cbn[snd];lia.
destruct r;try(cbn[clock snd set_locals empty_locals];lia).
destruct(_&&_)%bool; [|cbn[snd];lia].
match goal with|- context[evaluate(p,?u)] =>pose proof(IH p k Core Q Kp u(YI _ _ _ _ E M))as B;assert(Ku:Ya u key w)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[exfalso;exact(YkuD _ _ D(eq_sym Eq))|exact K]);specialize(B Ku);destruct(evaluate(p,u))end.
cbn[snd clock set_var set_locals]in*;lia.
- destruct(surround_price m path p1 n)as[k|]eqn:Q;[|discriminate P];destruct(summarize m p2)as[c|]eqn:A;[|discriminate P];apply some_value in P;rewrite<-P;clear P.
apply YTz;[exact(IH p1 k Core Q Kp s M K)|intros t E;exact(Ya3J m S _ _ A t(YI _ _ _ _ E M))].
- apply andb_true_iff in Kp as(D&Kp).
destruct(summarize m p1)as[c|]eqn:A;[|discriminate P];destruct(surround_price m path p2 n)as[k|]eqn:Q;[|discriminate P];apply some_value in P;rewrite<-P;clear P.
apply YTz;[exact(Ya3J m S _ _ A s M)|intros t E;apply(IH p2 k Core Q Kp t(YI _ _ _ _ E M))].
unfold Ya;rewrite(Ybg key p1 D _ _ _ E Logic.I);exact K.
Qed.
End QdPh.
Module QdPi.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QeQ QU QT QN QbA QQ QdH QdKY QdKa QJ QaM QdPh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst Yktm.
  Definition YkuF f:=match surround_price Yktm[nested;nested;nested;left_seq]YkuB(list_price f)with Some n=>n|None=>0 end.
Definition known(o:option N):bool:=match o with Some _=>true|None=>false end.
Definition YkuG(f:mlstring):bool:=known(surround_price Yktm[nested;nested;nested;left_seq]YkuB(list_price f)).
Example kind_prices:List.forallb(fun x=>YkuG(snd x))YZk=true.
Proof. vm_compute;reflexivity. Qed.
Local Transparent Yi guestAst.
Lemma YkuH:FLOOKUP Yi(strlit "htr_request_list")=Some([(YGD,One);(strlit "p",One);(strlit "n",One);(strlit "sz",One);(strlit "out",One)],(YkuB,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Lemma YkuI c f:List.In(c,f)YZk ->surround_price Yktm[nested;nested;nested;left_seq]YkuB(list_price f)=Some(YkuF f).
Proof.
intro In;pose proof(proj1(List.forallb_forall _ _)kind_prices(c,f)In)as P;cbn beta in P;change(snd(c,f))with f in P;unfold YkuG in P;unfold YkuF;revert P.
generalize(surround_price Yktm[nested;nested;nested;left_seq]YkuB(list_price f));intros[n|]P;[reflexivity|discriminate P].
Qed.
Lemma YkuJ {F} c f:List.In(c,f)YZk ->pick(n2w c)YZk=Some f ->List.In f Ykto ->List.In(f,1%nat)YVQ ->forall s:state 64 F,mapped s ->Ya s YGD(n2w c) ->clock s<=YkuF f+clock(snd(evaluate(YkuB,s))).
Proof.
intros In P Is Touch;apply(YkuE Yktm YGD(n2w c) (list_price f)Yktn[nested;nested;nested;left_seq]YkuB(YkuF f)); [exact(YkuC(n2w c)f P Is Touch)|exact(YkuI c f In)|vm_compute;reflexivity].
Qed.
Lemma YkuK {F} c args n:(forall s:state 64 F,mapped s ->Ya s YGD(n2w c) ->clock s<=n+clock(snd(evaluate(YkuB,s)))) -> @YFc F(Call(Some(None,None)) (strlit "htr_request_list") (Const(n2w c)::args)) (1+n).
Proof.
intros B s M;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP(eval s) (Const(n2w c)::args))as[vs|]eqn:A;[|cbn[snd];lia]. rewrite(proj1 M).
destruct(lookup_code Yi _ vs)as[[p[ls sh]]|]eqn:L;[|cbn[snd];lia].
destruct(YkcM _ _ _ _ _ _ _ _ 0%nat YGD One(n2w c)YkuH L eq_refl(YkcE s _ _ 0%nat(Const(n2w c))_ A eq_refl eq_refl))as(-> &K).
destruct(clock s=?0)eqn:Z;[apply N.eqb_eq in Z;cbn[snd];lia|apply N.eqb_neq in Z].
rewrite fix_clock_evaluate;specialize(B(set_locals ls(dec_clock s))M K).
destruct(evaluate(YkuB,set_locals ls(dec_clock s)))as[[r|]t]eqn:E;cbn[snd clock set_locals dec_clock set_clock]in B;[|cbn[snd];lia].
destruct r;try(cbn[clock snd set_locals empty_locals];lia). destruct(negb _);cbn[clock snd set_locals];lia.
Qed.
Definition requests:=Yh guestFn_htr_requests.
Definition request_site n:=(nests 2++rights n++[left_seq])%list.
Definition YkuL(p:prog 64):list(exp 64):=match p with Call _ _(_::a)=>a|_=>[]end.
Definition YkuM c n:prog 64:=Call(Some(None,None)) (strlit "htr_request_list") (Const(n2w c)::YkuL(site(request_site n)requests)).
Lemma YkuN:site(request_site 0)requests=YkuM 0 0/\site(request_site 1)requests=YkuM 1 1/\site(request_site 2)requests=YkuM 2 2/\ site(request_site 3)requests=YkuM 3 3/\site(request_site 4)requests=YkuM 4 4.
Proof. repeat split;reflexivity. Qed.
Definition YkuO:=[(request_site 0,1+YkuF(strlit "htr_deposit"));(request_site 1,1+YkuF(strlit "htr_wdreq")); (request_site 2,1+YkuF(strlit "htr_cons"));(request_site 3,1+YkuF(strlit "htr_bdep"));(request_site 4,1+YkuF(strlit "htr_bexit"))].
Definition requests_price:=match YiL Yktm YkuO requests with Some n=>n|None=>0 end.
Example requests_price_checked:YiL Yktm YkuO requests=Some requests_price.
Proof. vm_compute;reflexivity. Qed.
Lemma YkuP(P:list edge ->N ->Prop)a b c d e v w x y z:P a v ->P b w ->P c x ->P d y ->P e z ->forall q k,List.In(q,k) [(a,v);(b,w);(c,x);(d,y);(e,z)] ->P q k.
Proof. intros A B C D E q k[H|[H|[H|[H|[H|[]]]]]];injection H as<- <-;assumption. Qed.
Theorem requests_cost {F}:@YFc F requests requests_price.
Proof.
destruct YkuN as(C0&C1&C2&C3&C4).
refine(Ykcf Yktm Yktn requests YkuO _ _ requests_price_checked);apply YkuP.
- rewrite C0;apply YkuK,(YkuJ 0(strlit "htr_deposit"));[cbn[YZk List.In];auto|vm_compute;reflexivity|exact(listed(strlit "htr_deposit")eq_refl)|exact Ykts].
- rewrite C1;apply YkuK,(YkuJ 1(strlit "htr_wdreq"));[cbn[YZk List.In];auto|vm_compute;reflexivity|exact(listed(strlit "htr_wdreq")eq_refl)|exact Yktt].
- rewrite C2;apply YkuK,(YkuJ 2(strlit "htr_cons"));[cbn[YZk List.In];auto|vm_compute;reflexivity|exact(listed(strlit "htr_cons")eq_refl)|exact Yktu].
- rewrite C3;apply YkuK,(YkuJ 3(strlit "htr_bdep"));[cbn[YZk List.In];auto|vm_compute;reflexivity|exact(listed(strlit "htr_bdep")eq_refl)|exact Yktv].
- rewrite C4;apply YkuK,(YkuJ 4(strlit "htr_bexit"));[cbn[YZk List.In];auto 6|vm_compute;reflexivity|exact(listed(strlit "htr_bexit")eq_refl)|exact Yktw].
Qed.
Definition request_map:=Yktm|+ (strlit "htr_payload",payload_price) |+ (strlit "htr_requests",requests_price).
Local Transparent Yi guestAst.
Lemma YkuQ:exists ps rt,FLOOKUP Yi(strlit "htr_payload")=Some(ps,(payload,rt)).
Proof. eexists _,_;vm_compute;reflexivity. Qed.
Lemma requests_decl:exists ps rt,FLOOKUP Yi(strlit "htr_requests")=Some(ps,(requests,rt)).
Proof. eexists _,_;vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Lemma request_map_sound {F}:@Ya3H F request_map.
Proof.
destruct YkuQ as(ps&rt&D);destruct requests_decl as(ps' &rt' &D').
apply Ya3N;[apply Ya3N;[exact Yktn|]|];eapply Ya38;[exact D|exact Yku7|exact D'|exact requests_cost].
Qed.
Definition YkuR:=match summarize request_map(Yh guestFn_htr_new_payload_request)with Some n=>n|None=>0 end.
Example request_ticks_checked:summarize request_map(Yh guestFn_htr_new_payload_request)=Some YkuR.
Proof. vm_compute;reflexivity. Qed.
Example request_ticks_value:YkuR=4287738552893143003829.
Proof. vm_compute;reflexivity. Qed.
Theorem YkuS {F}:@YFc F(Yh guestFn_htr_new_payload_request)YkuR.
Proof. exact(Ya3J request_map request_map_sound _ _ request_ticks_checked). Qed.
End QdPi.
Module QdPj.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QeQ QT QN QQ QdH QdKY QJ QaM.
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
Import QT Qao QQ QN Qbn QbM.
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
Import Qgr Qao QN QT QQ QJ QcV QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl Qew QdPi.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Definition YkuT:=YnH(Yh guestFn_htr_new_payload_request)4287738552893143003829.
Lemma YkuU {F}:@Yb1 F YA(Yh guestFn_htr_new_payload_request)YkuT.
Proof.
eapply(YajY(strlit "htr_new_payload_request") [(strlit "si",One);(strlit "out",One)]_ One);[vm_compute;reflexivity|reflexivity|].
intros vs p ls sh L;apply Ya4T;refine(Ya38 _ _ _ _ _ _ _ _ _ _ _ L);[vm_compute;reflexivity|].
rewrite<-request_ticks_value;exact YkuS.
Qed.
Theorem YkuV:phase_ok Merkle YkuT.
Proof. intros input Gas out events E O ctxt s0 k res fin C D Run Outcome;exact(Ydr _ _ _ _ YkuU). Qed.
End QdPj.
Module QdPk.
Import Base.
Import Qfl QhS QcR QdPe Qub Qv6 QDR Qj2 Qyl Qys QdPj QdKH Qh8 Qh3 Qh2 QwD QT.
Import Ast.
Open Scope N_scope.
  Definition YkuW:=Eval vm_compute in YcAU YkaP YcAy.
Definition YkuX:=Eval vm_compute in Yanf+2*YkuW.
Definition YkuY:=Eval vm_compute in match root_calc table_limit YkaP YcAy Yasl with Some n=>n|None=>0 end.
Lemma YkuZ:YcAU YkaP YcAy=YkuW.
Proof. vm_compute;reflexivity. Qed.
Lemma Ykua:Yanf+2*YkuW=YkuX.
Proof. vm_compute;reflexivity. Qed.
Lemma Ykub:root_calc table_limit YkaP YcAy Yasl=Some YkuY/\dead_cost(Yh guestFn_compute_state_root)<=YkuY.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Local Opaque root_calc YcAU YkaP YcAy Yasl YkuY YkuW YkuX Yanf.
Theorem Ykuc:phase_ok PayloadTrie YkuW.
Proof. rewrite<-YkuZ;exact(YkKh _ _ YkaR(YkKs Ycn)). Qed.
Theorem Ykud:phase_ok Header YkuX.
Proof. rewrite<-Ykua;exact(YkKi _ Ykuc). Qed.
Theorem Ykue:phase_ok StateRoot YkuY.
Proof. exact(YkMD _ _ _ _ YkaR(YkKs Ycn)(YkKv Ycn)(proj1 Ykub)(proj2 Ykub)). Qed.
Definition second_prices:prices:=replaced(replaced(replaced(replaced(YkMg today YkOR YkMa YkOS)PayloadTrie YkuW)Header YkuX)StateRoot YkuY)Merkle YkuT.
Theorem Ykuf:YMp second_prices.
Proof.
apply YEK;[|exact YkuV].
apply YEK;[|exact Ykue].
apply YEK;[|exact Ykud].
apply YEK;[|exact Ykuc].
exact(YkOW _ YktO).
Qed.
End QdPk.
Module QdPl.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QJ Qj0 QjL Qem QeN Qfl.
Import Qa2 FrameIterationWork QaH.
Import QcR Qej QDR QWd QdJ7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Definition Ykug:=Eval vm_compute in match Ybsn YkOR YF4 with Some t=>t|None=>0 end.
Lemma Ykuh:Ybsn YkOR YF4=Some Ykug.
Proof. vm_compute;reflexivity. Qed.
Theorem Ykui p:YMp p ->YMp(replaced p Transactions(window_rows Ykug)).
Proof. exact(YkPU Ycn Yei p _ _ Ykuh YkOV). Qed.
End QdPl.
Module QdPm.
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
Import Qgr QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qcn Qfl QcJi QjE.
Open Scope N_scope.
  Definition Ykuj:N:=14358219240370299625074847586509298999326564573776726169073821395474143808716690.
Lemma Ykuk:YauZ Yhxi=Some Ykuj.
Proof. vm_compute;reflexivity. Qed.
Theorem Ykul:phase_ok AccessList Ykuj.
Proof.
refine(Ya8 _ _ _ Ye5);intros input ctxt s0 k _.
exact(Yaud _ _ Yhxi Ykuj(Ydr _ _(Yh guestFn_sort_elems)Yhxi(@Yhxj HostMemory))Ykuk).
Qed.
End QdPm.
Module QdPn.
Import Base.
Import Qfl QdPk QdPl QdPm QjL.
Open Scope N_scope.
  Local Opaque second_prices Ykug Ykuj.
Definition Ykum:prices:=replaced(replaced second_prices Transactions(window_rows Ykug))AccessList Ykuj.
Theorem Ykun:YMp Ykum.
Proof. apply YEK;[exact(Ykui _ Ykuf)|exact Ykul]. Qed.
Local Transparent second_prices Ykug Ykuj.
End QdPn.
Module QdPo.
Import Base.
Import Ast.
Import Qfl QhS QcR Qj2 Qyl Qys QdKH Qh8 QwD QT QdPn QdJG QsE QpK QdJM QjL.
Import ListNotations.
Open Scope N_scope.
  Definition Ykuo:=Eval vm_compute in match root_calc table_limit YkaP YcAy YYw with Some n=>n|None=>0 end.
Lemma Ykup:root_calc table_limit YkaP YcAy YYw=Some Ykuo/\dead_cost(Yh guestFn_compute_state_root)<=Ykuo.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Local Opaque root_calc YkaP YcAy YYw Ykuo Ykum YkPn YkPq YkPr YkPs YkRZ capped_state_init window_rows.
Theorem Ykuq:phase_ok StateRoot Ykuo.
Proof. exact(YkMD _ _ _ _ YkaR(YkKs Ycn)YkOE(proj1 Ykup)(proj2 Ykup)). Qed.
Definition Ykur:prices:=replaced(replaced(replaced(replaced(replaced(replaced(replaced Ykum StateRoot Ykuo)Block YkRZ)Init capped_state_init)Withdrawals YkPn)SystemCall YkPq)Requests YkPr)Transactions(window_rows YkPs).
Theorem Ykus:YMp Ykur.
Proof.
apply YkPu.
apply YEK;[|exact init_capped].
apply YEK;[|exact YkRg].
apply YEK;[exact Ykun|exact Ykuq].
Qed.
Local Transparent root_calc YkaP YcAy YYw Ykuo Ykum YkPn YkPq YkPr YkPs YkRZ capped_state_init window_rows.
End QdPo.
Module QdPp.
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
Import QaP QeQ Qay QbM Qao QT QN Qbn Qds Qg3 QrN QA0 QBr QCE QDr QdJK Q7t QJ Qhj Qqj Qrl QnR QcJq QdKK.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Definition finish_steps(vs:list(panSem.v 64)):N:=match vs with[panSem.Val(Word d);panSem.Val(Word p)]=>800+Yi0(w2n(p-(d+n2w 9))%w)|_=>800 end.
Theorem finish_list_spec F:@spec_ok F(strlit "rlp_finish_list") (priced finish_steps(fun _ _=>True)).
Proof.
eapply(body_ok F[(strlit "rlp_list_header_len",_);(strlit "memcpy",_);(strlit "rlp_encode_list_header",_)]20);[tables;[exact(Yhwz F)|exact(Y78 F)|exact(Yhx5 F)]|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr];destruct vs as[|[[d]|?|? ?] [|[[p]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
cbn[finish_steps]in Hx,Hr;unfold guestFn_rlp_finish_list;walk.
all:repeat match goal with H:_<=Yi0 ?a|-_=>progress change a with(w2n(p-(d+n2w 9))%w)in H end.
all:try solve[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|exact I]].
Qed.
Lemma Ykut(d a b c e:word 64):w2n a<=9 ->w2n b<=9 ->w2n c<=29 ->w2n e<=9 ->finish_steps[panSem.Val(Word d);panSem.Val(Word(d+n2w 9+a+b+c+e)%w)]<=2300.
Proof.
intros A B C E;cbn[finish_steps].
replace(d+n2w 9+a+b+c+e-(d+n2w 9))%w with(a+b+c+e)%w by stack_removeProof.wring.
assert(L:w2n(a+b+c+e)%w<=56).
{ rewrite<-(n2w_w2n a),<-(n2w_w2n b),<-(n2w_w2n c),<-(n2w_w2n e),!word_add_n2w,w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite N.mod_small;lia. }
unfold Yi0;lia.
Qed.
Definition withdrawal_cost:N:=8000.
Lemma Ykuu F:@Yb1 F YA(Yh guestFn_encode_withdrawal_rlp)withdrawal_cost.
Proof.
refine(Yhy1[(strlit "alloc",_);(strlit "rlp_encode_word",_);(strlit "rlp_encode_bytes",_);(strlit "rlp_finish_list",_)]40 _[strlit "wd"]_ _ _); [tables;[exact(YKj F)|exact(Yhx4 F)|exact(Yhx8 F)|exact(finish_list_spec F)]|].
intros[|wd[|? ?]]w kx L Hx;try discriminate L;clear L;unfold withdrawal_cost in Hx.
unfold guestFn_encode_withdrawal_rlp;walk.
Ltac pieces:=match goal with|-match wordLang.word_op ?a ?b with _=>_ end=>destruct(wordLang.word_op a b)| |-match ?x with _=>_ end=>destruct x end.
Ltac twenty:=match goal with H:_<=Ys2(w2n ?a) |-_=>let E:=fresh in assert(E:Ys2(w2n a)=1200)by(vm_compute;reflexivity);rewrite E in H;clear E end.
all:repeat(progress(try pieces;walk;try twenty;try solve[apply Hx;unfold after,Ys2,YgD in*;lia])).
all:match goal with H:_<=finish_steps[_;panSem.Val(Word(?d+_+?a+?b+?c+?e)%w)],A:written _ _ _(panSem.Val(Word ?a)),B:written _ _ _(panSem.Val(Word ?b)),C:YOm[_;_;panSem.Val(Word ?n)] (panSem.Val(Word ?c)),D:written _ _ _(panSem.Val(Word ?e)) |-_=>assert(Fs:finish_steps[panSem.Val(Word d);panSem.Val(Word(d+n2w 9+a+b+c+e)%w)]<=2300)by(refine(Ykut d a b c e(proj2(proj2 A)) (proj2(proj2 B))_(proj2(proj2 D)));exact(proj1(proj2(proj2(proj2 C)))));pose proof(N.le_trans _ _ _ H Fs)end.
all:apply Hx;unfold after in*;lia.
Qed.
Lemma Ykuv:FLOOKUP Yi(strlit "encode_withdrawal_rlp")=Some([(strlit "wd",One)],(Yh guestFn_encode_withdrawal_rlp,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
End QdPp.
Module QdPq.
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
Import QaP QeQ Qay QbM QT QN Qds QrN QA0 QBr QdJJ Qjc QoT Q7t Qa8 QbY Qq4 QJ QrR Qhj Qcn Qfl QhS QdJM Qwb Qwh QdPp QdKK QwD Qe4.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Definition trie_price:N:=Eval vm_compute in YcAU set_price root_price.
Lemma trie_price_checked:YcAU set_price root_price=trie_price.
Proof. vm_compute;reflexivity. Qed.
Definition trie_params:=match FLOOKUP Yi(strlit "build_mpt_indexed")with Some(ps,_)=>ps|None=>[]end.
Definition with_trie:list(mlstring*N):=(strlit "build_mpt_indexed",trie_price)::trie_tops++trie_layers.
Theorem sharp_trie_phase:phase_ok PayloadTrie trie_price.
Proof. rewrite<-trie_price_checked;exact(YkKh _ _ sharp_set sharp_root). Qed.
Definition requests_cost:N:=19129549129210.
Lemma requests_checked:cell_body walk_table(Yh guestFn_encode_execution_requests)=Some requests_cost.
Proof. vm_compute;reflexivity. Qed.
Lemma requests_known:FLOOKUP Yi(strlit "encode_execution_requests")=Some([(strlit "rq",One)],(Yh guestFn_encode_execution_requests,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition header_layers:=(strlit "encode_execution_requests",requests_cost)::(strlit "encode_withdrawal_rlp",withdrawal_cost)::with_trie.
Definition payload_price:N:=23135240787201409085250164882226.
Lemma payload_checked:Ym4(over header_layers)2(Yh guestFn_payload_header)=Some payload_price.
Proof. vm_compute;reflexivity. Qed.
Lemma trie_decl:FLOOKUP Yi(strlit "build_mpt_indexed")=Some(trie_params,(Yh guestFn_build_mpt_indexed,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque over trie_price payload_price requests_cost withdrawal_cost.
Theorem sharp_header_phase:phase_ok Header payload_price.
Proof.
refine(Ykai _ _ _ _ payload_checked).
refine(YL3 _ _ _ _ _ _ _ requests_known(Ya8 _ _ _ Ye5)).
2:{ intros input ctxt s0 k _;apply Ydr;exact(Ykaf _ _ _ _(Ykal _)requests_checked). }
refine(YL3 _ _ _ _ _ _ _ Ykuv(Ya8 _ _ _ Ye5)).
2:{ intros input ctxt s0 k _;apply Ydr;exact(Ykuu _). }
exact(YL3 _ _ _ _ _ _ trie_env_covered trie_decl sharp_trie_phase).
Qed.
  Definition block_known f:=least(YkZy f)(YkRW f).
Lemma block_known_sound F:@Ydq F block_known.
Proof. exact(YkRV F _ _(sharp_sound F)(YkRY F)). Qed.
Definition known_symbol f:=if existsb(fun k=>bool_decide(f=k))Yanm then Some(0,[f])else option_map Y4y(block_known f).
Definition known_env(cost:mlstring->N)f:=if existsb(fun k=>bool_decide(f=k))Yanm then Some(cost f)else block_known f.
Local Opaque block_known.
End QdPq.
Module QdPr.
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
Import Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qcn Qfl Qj2 Qyl QaP QbM QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qys QzH Qwh QsE QpK QJ QY.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
  Definition witness_params:=match FLOOKUP Yi(strlit "mpt_from_witness")with Some(ps,_)=>ps|None=>[]end.
Lemma witness_decl:FLOOKUP Yi(strlit "mpt_from_witness")=Some(witness_params,(Yh guestFn_mpt_from_witness,One)).
Proof. vm_compute;reflexivity. Qed.
Definition root_layers:list(mlstring*N):=(strlit "mpt_from_witness",YYw)::trie_tops++trie_layers.
Lemma root_layers_covered:YYE root_layers.
Proof. exact(YL3 _ _ _ _ _ _ trie_env_covered witness_decl(YkOE)). Qed.
Definition paid_root_price:N:=17696353637293078558396552009632.
Lemma paid_root_checked:heap_root_calc table_limit set_price(over root_layers)YYw=Some paid_root_price/\dead_cost replay<=paid_root_price.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Local Opaque heap_root_calc set_price over YYw paid_root_price root_layers.
Theorem paid_root_phase:phase_ok StateRoot paid_root_price.
Proof.
refine(Ya8 _ _ _(Yab _ _ YkMB(Yab _ _ root_layers_covered(YkOE)))).
intros input ctxt s0 k(Counts&Env&Bw)en r t j At M E Good Work.
destruct(N.eq_dec(clock en)0)as[Z|Live].
- rewrite YaO in Work;exact(N.le_trans _ _ _(YkM9 _ _ en j Z Work)(proj2 paid_root_checked)).
- refine(heap_root_paid replay en table_limit set_price YYw(over root_layers)_(Counts en At _)_ _ _(proj1 paid_root_checked)en r t j(reached_root _ _)M E Good Work).
+reflexivity.
+lia.
+intros f ps p sh n D Q s1 r1 t1 i As;exact(Env f ps p sh n D Q s1 r1 t1 i(reached_trans _ _ _ _ _ _ At As)).
+intros s1 r1 t1 i As;exact(Bw s1 r1 t1 i(reached_trans _ _ _ _ _ _ At As)).
Qed.
End QdPr.
Module QdPs.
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
Import QbT QaP QeQ QT QN QQ Qds Qcn Qfl QcR Qej Qyl Qys QdId Qay QJ QbM QaT Qbi Qat QaE QcJI QcJM QdF0 QcJw QdIe Qcb QcJJ QdER QcC QNJ Qae Qaw Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls source_work.
Local Definition sourceBase:N:=2701131776.
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Local Abbreviation Ybq:=(QbT.Ybq).
  Lemma Ykuw {F}(s:state 64 F)n:(forall bs,FLOOKUP(globals s)(strlit "bs")<>Some(ValWord bs)) ->10<=n ->Ybq s listbody n.
Proof.
intros No Big r t k E Nt W.
refine(N.le_trans _((1+_)+0)_(YQx _ _ _ _ s 0 _ r t k E Nt W)_).
- intros v V;exfalso;cbn[eval extra.OPT_MMAP]in V;destruct(FLOOKUP(globals s)(strlit "bs"))as[[[b]|?|? ?]|]eqn:B;try discriminate V;exact(No b eq_refl).
- cbn;lia.
Qed.
Theorem Ykux(start caller:St)ls bs bo arr pl rows n cell low:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start listbody(set_locals ls(dec_clock caller)) ->mapped caller ->YbR caller bo arr pl rows n bs cell ->Yk7O caller bs low arr ->Ybq(set_locals ls(dec_clock caller))listbody YkML.
Proof.
intros Ms Bs At Mc Cat Ready;set(en:=set_locals ls(dec_clock caller))in*.
destruct(YkMG caller bo arr pl rows n bs cell Mc Cat)as(Counts&_).
pose proof Cat as((Gb&Lp&Pb&_) &_& (hq&lg&buf&items&rq&Hq&_&_&_&_&_&All& (Fresh&_) &_) &_).
destruct Ready as(hr&acc&grows&R&out&Q&parts&records&zones&X&Y&Hr&Rd&Wc&Xb&Xl&Seg).
assert(E:hr=hq)by(unfold Yn in Hr,Hq;rewrite Hq in Hr;injection Hr as Eh;exact(eq_sym Eh));subst hr.
assert(Item:forall row,List.In row(block_rows++[YaL]) ->exists r,YaU caller bs row r/\YaB caller hq r/\forall b m,YV r b m ->X b m/\Y b m).
{ intros row In;destruct(Yk4b caller bs items row All In)as(r&Ir&Rr);pose proof(proj1(Fresh r Ir))as Fr.
exists r;split;[exact Rr|split;[exact Fr|exact(Seg r row In Rr(YaQ caller hq r Fr))]]. }
assert(In8:List.In(Build_record_table 8 20 24 128)(block_rows++[YaL]))by(left;reflexivity).
assert(In24:List.In(Build_record_table 24 52 56 128)(block_rows++[YaL]))by(right;right;left;reflexivity).
destruct(Item _ In8)as(r8& (S8&B8&_) &I8&X8);destruct(Item _ In24)as(r24& (S24&B24&_) &I24&X24).
destruct(Counts _ In8)as(t8&T8&c8&K8&L8);destruct(Counts _ In24)as(t24&T24&c24&K24&L24).
assert(E8:t8=Qat.Yo r8)by(pose proof(eq_trans(eq_sym(proj2 T8))(proj2 S8))as Eq;injection Eq as Eq;exact Eq).
assert(E24:t24=Qat.Yo r24)by(pose proof(eq_trans(eq_sym(proj2 T24))(proj2 S24))as Eq;injection Eq as Eq;exact Eq).
subst t8 t24.
refine(list_work X Y start en hq acc grows R out Q parts records zones bs r8 r24 c8 c24 Ms Bs At _ _ Gb ltac:(lia)Xb(proj2 S8)(proj2 S24)I8 I24 B8 B24 X8 X24(proj2 K8)_(proj2 K24)_).
- exact(YLV X caller en hq acc grows R out Q eq_refl Rd).
- exact(Yht1 X Y caller en hq acc grows R Q parts records zones eq_refl Wc).
- refine(N.le_trans _ _ _ L8 _);vm_compute;discriminate.
- refine(N.le_trans _ _ _ L24 _);vm_compute;discriminate.
Qed.
Definition Ykuy:N:=32000000002359294800000000000048.
Lemma Ykuz:YkML=Ykuy/\dead_cost listbody<=Ykuy.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Theorem access_list_scanned:phase_ok AccessList Ykuy.
Proof.
destruct Ykuz as(Val&Dead).
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn(Yab _ _ YkMA Yei)))).
intros input ctxt s0 k(D& (_&Sites&_) &Arch&Meter&Runs&_)en r t j At Me E Good Work.
set(start:=set_clock k s0)in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
destruct(N.eq_dec(clock en)0)as[Z|Live].
{ rewrite YaO in Work;exact(N.le_trans _ _ _(YkM9 _ _ en j Z Work)Dead). }
rewrite<-Val.
destruct(classic(exists bs,FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs)))as[(bs&Gb)|No].
2:{ refine(Ykuw en _(fun bs B=>No(ex_intro _ bs B))_ r t j E Good Work);rewrite Val;vm_compute;discriminate. }
destruct(YkMH start en(proj1 M)At)as(caller&args&ls&rt&Enter&En);subst en.
change(clock caller-1<>0)in Live.
pose proof(QdGC.YkBt input ctxt s0 k D Sites Meter Runs)as Lists.
destruct(Arch caller args ls rt bs At Enter ltac:(lia)Gb)as(bo&arr&pl&rows&n&cell&Cat&_).
pose proof Cat as(_& (i&hj&key&lg&owner&tab&_&_&Jy&_&_&_&LogBo&BoArr& (Bo&_&_&Fd) &_) &_).
set(low:=n2w(w2n lg+YP):word 64).
assert(Lw:w2n low=w2n lg+YP)by(unfold low;rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt bo);lia).
pose proof(Lists caller args ls rt bs bo arr lg low At Enter ltac:(lia)Gb Bo(proj2(proj2(Fd 56 arr(or_introl eq_refl))))Jy Lw)as Ready.
exact(Ykux start caller ls bs bo arr pl rows n cell low M(Yaa _ _ _ D)At Me Cat Ready r t j E Good Work).
Qed.
End QdPs.
Module QdPt.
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
Import QU QT Qao QQ QN Qbx QcQ QbM Qay.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qdo Qgc.
Import QJ QeQ Qao QaN Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qbx Qsy Qaso QaM QaL QeN QPr Qcg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Section Paid.
Context {F:Type}(C:N).
Lemma at_dec(s:state 64 F)key sh e q n:mapped s -> (forall v,eval s e=Some v ->sh=shape_of v ->YdR C(set_var key v s)q n) ->YdR C s(Dec key sh e q)(YA(Dec key sh e q)+n).
Proof.
intros M Q r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?YaO in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(Yaz YA q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
destruct(Q v eq_refl Shp o z j B Nt J)as(P&G).
change(room(set_var key v s))with(room s)in P.
split;[change(YA(Dec key sh e q)+j+owed C o z<=YA(Dec key sh e q)+n+C*room s);lia|exact G].
Qed.
Lemma at_seq(s:state 64 F)p q a b:YdR C s p a ->(forall u,evaluate(p,s)=(None,u) ->has_heap u ->YdR C u q b) ->YdR C s(Seq p q)(1+(a+b)).
Proof.
intros Ps Q r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaO in W;destruct(Yaz YA p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(Ps _ _ _ L Nt J)as(X&Y);injection W as<-;split;[change(1+j+owed C(Some z)u<=1+(a+b)+C*room s);lia|exact Y].
- destruct(Yaz YA q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate)J)as(X&Y);cbn[owed resumes]in X.
destruct(Q u eq_refl(Y eq_refl)_ _ _ E Nt Hw)as(X2&Y2).
injection W as<-;split;[change(1+(j+h)+owed C r t<=1+(a+b)+C*room s);lia|exact Y2].
Qed.
Lemma YWJ(s:state 64 F)p a b:YdR C s p a ->a<=b ->YdR C s p b.
Proof. intros P L r t k E Nt W;destruct(P r t k E Nt W)as(X&Y);split;[lia|exact Y]. Qed.
Definition leaf(p:prog 64):bool:=match p with Assign Local _ _|panLang.Return _|panLang.Skip=>true|_=>false end.
Lemma leaf_paid root(start:state 64 F)p:leaf p=true ->Ybt C root start p(YA p).
Proof.
intro L;apply Yri;[destruct p;try discriminate L;[reflexivity|destruct v;[reflexivity|discriminate L]|reflexivity]|].
intros s r t k _ _ _ _ W;rewrite YaO in W;destruct p;try discriminate L;cbn[work_layer]in W;injection W as<-;lia.
Qed.
Lemma Ykv0(s:state 64 F)p:leaf p=true ->mapped s ->has_heap s ->YdR C s p(YA p).
Proof. intros L M H;exact(leaf_paid p s p L s(reached_root p s)M H). Qed.
  Lemma count_rounds root(start s:state 64 F)i upper body price bound:nested_stride i body=Some 1 ->nested_stride upper body=Some 0 ->Ybt C root start body price ->reached root start(While(Y6J i upper)body)s ->mapped s ->has_heap s ->Ya s i(n2w 0) ->Ya s upper bound ->YdR C s(While(Y6J i upper)body)(YA(While(Y6J i upper)body)+(YA(While(Y6J i upper)body)+price)*w2n bound).
Proof.
intros Adv Pres Pay Re M H Zero Up.
set(inv:=fun(st:state 64 F)(n:N)=>exists v,Ya st i v/\Ya st upper bound/\n=YeS bound-YeS v).
eapply YWJ;[|apply N.add_le_mono_l,N.mul_le_mono_l,(Ye63 bound)].
refine(paid_rounds C root start(Y6J i upper)body inv price Pay _ _ s Re M H(ex_intro _(n2w 0)(conj Zero(conj Up eq_refl)))).
intros st n v r u Here Map(idx&Idx&Held0& ->)Test NZ Fuel Run OK.
pose proof(Ye62 _ _ _ _ _ _ Idx Held0 Test NZ)as Lt.
pose proof(YhI _ _ _ Adv(dec_clock st)idx Idx)as Next.
pose proof(YhI _ _ _ Pres(dec_clock st)bound Held0)as Held.
rewrite Run in Next,Held;rewrite(proj1 WORD_ADD_0)in Held.
assert(Step:YeS(idx+n2w 1)%w=YeS idx+1).
{ apply(YO9 _ 1(YeS bound));[exact Lt|].
assert(YeS bound<dimword 64)by(apply N.mod_lt;discriminate);lia. }
destruct r as[r|];[destruct r|];try solve[lia|contradiction].
all:exists(YeS bound-YeS(idx+n2w 1)%w);split;[rewrite Step;lia|exists(idx+n2w 1)%w;exact(conj Next(conj Held eq_refl))].
Qed.
  Definition Ykv1 e c:N:=YA YgN+(YA(Dec(strlit "j")One(panLang.Const(n2w 0))YJy)+ (YA YJy+(YA YJy+e)*c)).
Lemma Ykv2 root(start s:state 64 F)e tab c:Ybt C root start Yg6 e ->reached root start YgN s ->mapped s ->has_heap s ->Ya s(strlit "inner")tab ->Yan s tab 24 c ->YdR C s YgN(Ykv1 e(w2n c)).
Proof.
intros Pay Re M H Tab Cell;unfold Ykv1;rewrite storage_scan_shape in Re|-*.
apply at_dec;[exact M|];intros v V Sv;pose proof(YLq _ _ _ _ _ Tab Cell V)as ->.
pose proof(reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Sv))as R1.
apply at_dec;[exact M|];intros z Z Sz.
pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ Z Sz))as R2.
cbn[eval]in Z;injection Z as<-.
refine(count_rounds root start _(strlit "j")(strlit "icap")Yg6 e c(f_equal(fun x=>fst(fst x))storage_scan_checks)(f_equal(fun x=>snd(fst x))storage_scan_checks)Pay R2 M H _ _).
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
Qed.
  Definition item_price:N:=Eval vm_compute in match YaI YauM(strlit "htab_item")with Some n=>n|None=>0 end.
Lemma item_checked:YaI YauM(strlit "htab_item")=Some item_price.
Proof. vm_compute;reflexivity. Qed.
Definition Ykv3(d:option(list(varname*shape)*(prog 64*shape))):bool:=match d with Some(_,(b,_))=>floor_ok b|None=>false end.
Lemma Ykv4:Ykv3(FLOOKUP Yi(strlit "htab_item"))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma item_paid root(start:state 64 F):forall ps body rt,FLOOKUP Yi(strlit "htab_item")=Some(ps,(body,rt)) ->Ybt C root start body item_price.
Proof.
intros ps body rt D;pose proof Ykv4 as Ok;rewrite D in Ok;cbn in Ok.
apply Yri;[exact Ok|apply Ydr;exact(YauP _ _ _ _ _ D item_checked)].
Qed.
End Paid.
End QdPt.
Module QdPu.
Import Qcml Qcb QaI Qcn3 Q8k Qcmm Qcn2 QZv Qla Qcn4 QmO QlT Qbk Qak Qac QA2 QR3 Qtx QH0 QfA QSq Q7a Qe5 Qaj QQ QGg QGs QFx Qti Qcnd Qcne QFF Qq5 QVQ QJ9 QtP Qaa Qau.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import QUQ QWk Qcr.
Import QdO QEc.
Import Qb9 Qc1 QpH QQj QCc QWc QPv QKQ QmH QBj QcD QlO QVm QUK QBs QqH Qlq QAW Qb5 QOH QV2 Qa9.
Import QKs QTs.
Import QaD Qev Qas QeN Qb3 Qan Qht QzC Qba Qai QaR QG Qaz Qtz Qr3 QuN QdZ Qat QaT Qae QWD QN QT QJ QaQ Qcv QbU Qap QY Qab Qef QeF Qcml Qcb QaI Qcn3 Q8k Qcmm Qcn2 QZv Qla Qcn4 QmO QlT Qbk Qak Qac QA2 QR3 Qtx QH0 Qaa QfA QSq Q7a Qe5 Qaj QQ QGg QGs QFx Qti Qcnd Qcne QFF Qq5 QtP QVQ QJ9 Qau.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import QaD QcD Qb9 Qb5 Qev Qas QeN QT Qb3 Qan Qht QzC Qba Qc1 Qai QJ Qab QpH QqH QPv QBj QQj QKQ QBs QCc Qlq QN Qat QG Qaz QAW Qtz Qr3 QuN Qcv QbU Qae QdZ QG2 QHj QaX.
Import extra.
Import QWc QmH QlO QVm QUK QOH QV2 Qa9 QKs QdO Qcr.
Import QEc QUQ QTs QWk QaT QVg Qsj Qe5 QqH QtW QY Qab Qae Qat Qb5 Qlq QeF QH1 QEL Qcox Q7Z QWD QKQ QCD QaR QUM.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
  Import Qtz Qr3 QuN Qgc QeN QdIv.
  Theorem Ykv5 packet input ctxt s0 fuel(sys en b first_head z:S)bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yae sys ->reached Yae sys YaY en ->reached YaY en Ybb b ->Yj b=Yj en ->reached Ybb b(While outer_guard YbX)first_head ->Yj first_head=Yj b ->evaluate(While outer_guard YbX,first_head)=(None,z) ->lower<=clock z ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr -> (exists cell,YbR sys bo arr pl rows n bs cell) -> (forall out,reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->YjXT packet sys out en b bs pl rows n bo arr) ->YdM start en bs arr ->reached Ybb b Ybf z ->exists tx msg fence first h0 outer sources,Yhu z tx h0 outer sources/\ (exists owns,Y7 z bs tx msg fence first owns/\forall p k,Yc9 sources p k ->owns p k) /\ forall inner,reached Ybf z YgN inner ->lower<=clock inner -> (exists X,Yhf inner h0 sources X) /\YjN z inner tx.
Proof.
intros D start M Base U P TxPath ToEn Build Frame Visit Entry1 Loop Time NibOrder Sponge PL Key BO Bound BA Prior Sites Cached Site.
pose proof(w2n_lt arr);pose proof Sponge as Sp;change(w2n YG)with 2701132496 in Sp.
pose proof(reached_trans _ _ _ _ _ _ TxPath ToEn)as R.
destruct(YAq start en(proj1 M)R)as(out&Root&Sys).
pose proof Cached as(_&ws&_&_&Work& (W&_) &_).
assert(Span:w2n arr+128<=dimword 64).
{ pose proof Prior as(cell&_&_&_&top&dir&parts&records&zones&buf&floor&_&_&_&Span&_).
pose proof(w2n_lt top);lia. }
destruct(Y27 start en ws bs arr ltac:(lia)ltac:(lia)ltac:(lia)Cached W)as(hp&item&PtE&WC0&Seed0).
assert(Ptr:Yn b hp)by(change(Yn(Yj b)hp);rewrite Frame;exact PtE).
assert(WC:YbY b hp ws item)by(change(YbY(Yj b)hp ws item);rewrite Frame;exact WC0).
destruct(Sites out Root Sys)as(tx&log&buf&cell&dir&floor&stop&msg&fence&first&tailfin&prev&v&initialX&heap0&savedRows&savedRegions&Private&Inner&ArrFloor&Warm&Entry&Positions&Buffer&PrevReads&DirKeep&SourcePub&Size&Iterator&Archive&PrivateKeep&Move&Header&Limit&Name&Index&Workspace&RawInput&PLName&FitPacket&Watch&Snap&Keep&CellName&LogName).
destruct Archive as(Ksys&StRow&Saved&OldCache&Registry&Installed&Pair0&Archived&IndexGap).
pose proof(reached_trans _ _ _ _ _ _ ToEn Build)as ToB.
pose proof(reached_byte_order _ _ _ _ ToB)as Byte.
pose proof(path_mapped _ _ _ _ M TxPath)as Ms.
pose proof(eq_trans(proj2(path_mapped _ _ _ _ Ms ToB))(eq_sym(proj2 Ms)))as Dom.
assert(Tsys:lower<=clock sys).
{ pose proof(Yas _ _ _ _ ToEn);pose proof(Yas _ _ _ _ Build);pose proof(Yas _ _ _ _ Visit);pose proof(evaluate_clock _ _ _ _ Loop);lia. }
destruct(Y4H start sys lower M Base U P TxPath Tsys)as(setup&baseFloor&_&Route&Code).
assert(Names:forall key,List.In key Y2v ->FLOOKUP(globals en)key=FLOOKUP(globals sys)key).
{ intros key J;rewrite(YDD _ _ _ Code Route key J).
exact(YDD _ _ _ Code(reached_trans _ _ _ _ _ _ Route ToEn)key J). }
assert(DirName:FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir)).
{ pose proof RawInput as(_&h1&p1&r1&z1&o1&f1&i1&_& (_&Tab&_) &_).
rewrite<-(Names _(or_introl eq_refl)).
change(FLOOKUP(globals(Yj en))(strlit "bal_accounts")=Some(ValWord dir)).
rewrite<-Frame;exact Tab. }
pose proof Prior as(catalogCell0&Cat0).
destruct(Y32 sys en bo arr pl rows n bs catalogCell0 dir Cat0 DirName(Names _(or_introl eq_refl)) (Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))DirKeep)as(KeyDir&DirFrame).
destruct(Y6K start sys lower _ b dir buf M Base U P TxPath Tsys ToB DirName Ksys)as(DirBuf&IXLow&Keys).
assert(KB:FLOOKUP(globals b)Ybm=Some(ValWord buf)).
{ rewrite(Keys _(or_intror(or_introl eq_refl)));exact Ksys. }
destruct Prior as(catalogCell&_&_& (hcat&jcat&kcat&members&acct&Hcat&_&Kcat&Align&ArrBuf&EndBuf&_) &_).
change(FLOOKUP(globals sys)Ybm=Some(ValWord kcat))in Kcat.
rewrite Ksys in Kcat;injection Kcat as<-.
assert(Hi:w2n buf+64<=w2n tx)by exact(N.le_trans _ _ _ EndBuf(Limit hcat Hcat)).
pose proof(Y6z sys b hcat Hcat(StRow hcat Hcat) (Keys _(or_intror(or_intror(or_introl eq_refl))))Header)as Origin.
assert(IndexLow:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->w2n dir<=w2n(Yo ix)).
{ intros h ix _ K _;pose proof(IXLow _ K);lia. }
set(Q:=fun(_:word 64)(_:N)=>False).
assert(GapPrivate:forall c l,Q c l ->forall p k,Private p k ->YU c l p k)by(intros c l[]).
pose proof(Y8E sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first v prev heap0 savedRows savedRegions Private initialX Q Saved OldCache Limit GapPrivate DirName Dom Byte PrivateKeep FitPacket Size RawInput)as Input.
assert(Before:w2n bs+80<=w2n buf)by lia.
assert(Ord:Yaj bs tx)by(unfold Yaj;split;lia).
assert(Msg:sourceBase<=w2n msg).
{ pose proof Input as((h0&os&fs&ws0&_&_&_&_&EndTx&StartMsg&_) &_).
unfold sourceBase;lia. }
assert(Published:Ym6 tailfin en tx packet).
{ destruct SourcePub as(RunTabs&SameD&SameB&Words0&Keys0).
pose proof(w2n_lt stop).
exact(YUK tailfin en bs tx msg fence first _ packet(w2n stop-w2n packet)RunTabs(or_intror(conj eq_refl eq_refl))Size FitPacket ltac:(lia)SameD SameB Words0 Keys0). }
assert(Bands:forall w q,Yay en w q ->Ylg bs arr tx packet q/\YhB bs buf q).
{ intros w q Live;split;[exact(Positions w q Live)|].
intros p k Seg.
assert(Gap:YU bs(w2n buf+64-w2n bs)p k).
{ refine(Move v prev w q OldCache Live bs(w2n buf+64-w2n bs)ltac:(lia)ltac:(lia)ltac:(lia)_ p k Seg).
intros a l J;destruct(Buffer a l J);unfold YU;lia. }
unfold YU in Gap;lia. }
pose proof(YdV b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
pose proof(Y6A sys b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first _ Tabs Name Archived Origin Limit Snap)as Cb.
pose proof Tabs as(_&top&ps&rs&zs&old&fresh&accIndex&Htop&_&_&_&_&_&_&IName&_&_&IReady&_).
assert(TopTx:w2n tx<=w2n top).
{ pose proof Input as((h1&os&fs&ws1&Pt&_&_&_&TxEnd&StartMsg&MsgEnd&EndTop&_) &_).
pose proof Htop as TopHeap;unfold Yn in Pt,TopHeap;rewrite TopHeap in Pt;injection Pt as<-;lia. }
assert(HeadPtr:Yn en top).
{ change(Yn(Yj en)top);rewrite<-Frame;exact Htop. }
destruct(YZr sys en dir tx top DirFrame Ms HeadPtr Limit TopTx(eq_trans(proj2(path_mapped _ _ _ _ Ms ToEn))(eq_sym(proj2 Ms)))(reached_byte_order _ _ _ _ ToEn))as(AcOrigin&Transfer).
pose proof(YTP sys b(Yyw sys en b AcOrigin(YAG en b Frame))Origin Pair0)as Pair.
destruct(Y2o sys en b dir tx top accIndex v prev Frame Htop IName IReady(Transfer _ PrevReads)OldCache(fun w q=>Move v prev w q OldCache))as(Cache&Limits).
assert(ReadsB:forall c l,Q c l ->Ydp b dir(Yij c l))by(intros c l[]).
assert(Limit0:Ydp b dir(Ymo Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(Ys9 b hp1 dir parts records zones Q Cat ReadsB). }
assert(End0:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->forall c k,YV ix c k ->(forall p0 k0,Q p0 k0 ->YU p0 k0 c k)).
{ intros h ix Hix Nm Rd c k Piece p0 k0[]. }
pose(Old:=fun h ix Hix Nm Rd=>conj(IndexLow h ix Hix Nm Rd)(IndexGap h ix Hix Nm Rd)).
assert(Stable:YbA b msg).
{ pose proof(Yti en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (HeadP&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hIndex index PtrI Nm Ri a len Seg.
unfold Yn in PtrI,HeadP;rewrite HeadP in PtrI;injection PtrI as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In Rsite Piece;left.
pose proof(Yxf b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(Ymk b _ r p k Rsite Piece);lia. }
pose proof Work as(_&_&_&nib&N&_).
assert(Nib:FLOOKUP(globals b)YaF=Some(ValWord nib)).
{ rewrite(YiY input ctxt s0 fuel out b _ D Root(reached_trans _ _ _ _ _ _ Sys Build));exact N. }
pose proof(NibOrder nib N)as N0.
set(lo:=N.max(w2n nib+64)(w2n YG)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
assert(LiveEntry:Yay en ws item).
{ pose proof Entry as(w0&i0&_&_&Live&_).
pose proof(Ypm en b w0 i0 Live(f_equal(@Yx _)Frame) (f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame))as LiveB.
pose proof LiveB as(h&HeapB&Al&Cap&Low&Name0&_).
unfold Yn in HeapB,Ptr;rewrite Ptr in HeapB;injection HeapB as<-.
pose proof(proj1 WC)as Name1;rewrite Name0 in Name1;injection Name1 as<-.
assert(Same:Yay b w0 item)by(exists hp;exact(conj Ptr(conj Al(conj Cap(conj Low WC))))).
destruct(live_cache_unique b w0 i0 w0 item LiveB Same)as(_& ->);exact Live. }
assert(TxPacket:w2n tx<=w2n packet).
{ pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&T&FM&_);lia. }
destruct(YIs item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
assert(Span0:forall p k,Q p k ->88<=w2n p/\24<=k/\w2n p+k<=w2n tx)by(intros p k[]).
pose proof(YLB sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q Span0 Limit0 End0 Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Name Index Workspace Input)as Init.
set(region:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
assert(Words:forall a,Yf6 pl bo a ->Yew region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(YvX bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p&len&Rsite&Wsite).
assert(Cover:exists p len,region p len/\YD p len a)by(exists p,len;split;[left;left;left;exact Rsite|exact Wsite]).
unfold lo;change(w2n YG)with 2701132496 in*.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold Yew;rewrite Yq by lia;repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
pose proof(YQV sys b bs tx arr _ Inner Registry ltac:(lia)Snap)as Rb.
destruct(site_storage_finished input ctxt s0 fuel out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed Q D Base Root Sys Build KeyDir DirBuf Ord ltac:(lia)PL BO ltac:(lia)Msg Init KB Nib L ltac:(lia)ltac:(lia)Before Hi Align Stable U P Time Cb Rb BA ArrBuf ArrFloor ltac:(lia)Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Seed PLName FitPacket Visit Entry1 Loop Site NibOrder Sponge ltac:(lia)Words(fun _ _ J=>match J with end) (fun _ _ _ _ J _=>match J with end) (fun _ _ _ _ _ J=>match J with end) (fun _ _ J=>match J with end))as(h0&outer&sources&Dir0&Rt&All).
exists tx,msg,fence,first,h0,outer,sources;split;[exact Dir0|split;[eexists;split;[exact Rt|intros p k J;right;exact J]|exact All]].
Qed.
End QdPu.
Module QdPv.
  Import NArith List Lia Bool.
Import ListNotations.
Open Scope N_scope.
Definition total(l:list(N*N)):N:=fold_right(fun x a=>snd x+a)0 l.
Definition beside(x y:N*N):Prop:=fst x+snd x<=fst y \/fst y+snd y<=fst x.
Lemma Ykv6 f l:total l=total(List.filter f l)+total(List.filter(fun x=>negb(f x))l).
Proof. induction l as[|x l IH];[reflexivity|]. cbn[List.filter];destruct(f x);cbn[negb total fold_right]in*;unfold total in*;lia. Qed.
Lemma Ykv7(R:N*N->N*N->Prop)f l:List.ForallOrdPairs R l ->List.ForallOrdPairs R(List.filter f l).
Proof.
induction 1 as[|x l H P IH];[constructor|cbn[List.filter];destruct(f x);[constructor;[|exact IH]|exact IH]].
rewrite List.Forall_forall in H|-*;intros y I;apply List.filter_In in I as(I&_);exact(H y I).
Qed.
Theorem Ykv8:forall k l lo hi,(length l<=k)%nat ->lo<=hi ->List.ForallOrdPairs beside l -> (forall x,List.In x l ->0<snd x/\lo<=fst x/\fst x+snd x<=hi) ->total l<=hi-lo.
Proof.
induction k as[|k IH];intros[|(b&n)l]lo hi Len Order Pairs Inside;try(cbn;lia);[cbn in Len;lia|].
inversion Pairs as[|? ? Head Rest];subst.
destruct(Inside(b,n)(or_introl eq_refl))as(P0&P1&P2);cbn[fst snd]in P0,P1,P2.
rewrite List.Forall_forall in Head.
set(f:=fun x:N*N=>fst x+snd x<=?b).
assert(A:total(List.filter f l)<=b-lo).
{ apply IH;[pose proof(List.filter_length_le f l);cbn in Len;lia|lia|exact(Ykv7 _ _ _ Rest)|].
intros x I;apply List.filter_In in I as(I&F);unfold f in F;apply N.leb_le in F.
destruct(Inside x(or_intror I))as(Q0&Q1&Q2);auto. }
assert(B:total(List.filter(fun x=>negb(f x))l)<=hi-(b+n)).
{ apply IH;[pose proof(List.filter_length_le(fun x=>negb(f x))l);cbn in Len;lia|lia|exact(Ykv7 _ _ _ Rest)|].
intros x I;apply List.filter_In in I as(I&F);unfold f in F;apply negb_true_iff,N.leb_gt in F.
destruct(Inside x(or_intror I))as(Q0&Q1&Q2);destruct(Head x I)as[Q|Q];cbn[fst snd]in Q;[auto|lia]. }
change(n+total l<=hi-lo);rewrite(Ykv6 f l);lia.
Qed.
End QdPv.
Module QXS.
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
Import QT QN QJ QbY QQ Qdc QG.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QG QJ QN QT QU QQ QbY QZ Qad Qab Qh5 Qas QET QaM.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QG QT QN QJ QQ QU Qow QOD QZ QaQ Qha Qef.
Import finite_map.
Import panLang.
Import QhA Qkb Qad.
Import SourceSemantics.
Import QzZ QaH Qab Qap QfF.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QZ QT QU Qqh QQ QJ QN Qat QG.
Import HostMemory.
Import QaL Qat Qa9 QZ QaQ QaM QJ Qab QQ Qad QvP Qh5 QyK.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QZ QaM QQ QbF QJ QN QG QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QSQ QqH QGs QH1 QEL QEQ Q7Z QUM QCD Qgc QeN QaR Qa0 QaT Qat QaJ Q3Y Qso Q3l QdIm QBf QRC QuN Qr3 Qtz QdIw QdPu Q7s QMv.
Open Scope N_scope.
Import QJG Qkk Qa9 QaL QwX QdPv QrC QPV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
    Definition blocks(r:table_instance):list(N*N):=let a:=table_arrays_at r in[(w2n(Yo r),88);(w2n(array_keys a),(Yde a+1)*table_stride r);(w2n(array_nodes a),(Yde a+1)*32);(w2n(array_order a),(Yde a+1)*8)].
Lemma Ykv9 r x:List.In x(blocks r) ->exists b n,YV r b n/\x=(w2n b,n).
Proof.
unfold blocks,YV,YIi,Yr5;cbv zeta;intros[<-|[<-|[<-|[<-|[]]]]];do 2 eexists;(split;[|reflexivity]);tauto.
Qed.
Lemma YkvA {F}(s:state 64 F)hp r:Ybl s hp r ->List.ForallOrdPairs beside(blocks r) /\(forall x,List.In x(blocks r) ->0<snd x/\2701131776<=fst x/\fst x+snd x<=2952790016) /\ exists c,Yl s(Yo r)24=panSem.Word c/\memaddrs s(Yo r+n2w 24)%w/\2*w2n c<=Yde(table_arrays_at r) /\Yaw r<=table_stride r/\20<=Yaw r.
Proof.
intros(Base&Key&Wide&Half1&_&_&_&End&pos&next&live&slots&Layout&_&_&Balance& (_&Next) &_).
destruct Layout as((A1&A2&A3) &K1&K2&_&Width&_&_&_&_& (D&Cell) &_).
change(2701131776<=w2n(Yo r))in Base;change(w2n Yy)with 2952790016 in A3.
unfold blocks;set(a:=table_arrays_at r)in*;cbv zeta in*;set(cap:=Yde a)in*.
assert(Pos:0<(cap+1)*table_stride r)by(apply N.mul_pos_pos;lia).
split;[|split].
- repeat constructor;unfold beside;cbn[fst snd];lia.
- intros x[<-|[<-|[<-|[<-|[]]]]];cbn[fst snd];lia.
- exists pos;split;[exact Cell|split;[exact D|split;[|split;[exact Width|]]]].
+unfold YuK in Balance;destruct(w2n pos=?0)eqn:Z;[apply N.eqb_eq in Z;rewrite Z;clear;lia|clear -Balance Next;lia].
+clear -Key;destruct Key as[[->|[->|[-> | ->]]]| ->];lia.
Qed.
Lemma YkvB(R:N*N->N*N->Prop)l m:List.ForallOrdPairs R l ->List.ForallOrdPairs R m ->(forall x y,List.In x l ->List.In y m ->R x y) ->List.ForallOrdPairs R(l++m).
Proof.
intros P Q J;induction P as[|x l Hx P IH];[exact Q|].
constructor;[apply List.Forall_app;split;[exact Hx|apply List.Forall_forall;intros y I;exact(J x y(or_introl eq_refl)I)]|].
apply IH;intros u y I;exact(J u y(or_intror I)).
Qed.
  Theorem joint_entries {F}(s u:state 64 F)hp h0 r q:Ybl s hp r ->Ybl u h0 q ->Yaw q=32 ->Yau(YV q)r ->exists c d,Yl s(Yo r)24=panSem.Word c/\memaddrs s(Yo r+n2w 24)%w/\Yl u(Yo q)24=panSem.Word d/\memaddrs u(Yo q+n2w 24)%w/\ 120*w2n c+144*w2n d<=251658240.
Proof.
intros R Q W Apart.
destruct(YkvA s hp r R)as(Pr&Ir&c&Cc&Dc&Hc&Wc&Kc).
destruct(YkvA u h0 q Q)as(Pq&Iq&d&Cn&Dd&Hd&Wd&Kd).
exists c,d;split;[exact Cc|split;[exact Dc|split;[exact Cn|split;[exact Dd|]]]].
assert(Pairs:List.ForallOrdPairs beside(blocks r++blocks q)).
{ apply YkvB;[exact Pr|exact Pq|].
intros x y I J;destruct(Ykv9 r x I)as(b&n&Sb& ->);destruct(Ykv9 q y J)as(e&m&Se& ->).
destruct(Apart e m b n Se Sb)as[L|L];[right|left];exact L. }
pose proof(Ykv8 _ _ 2701131776 2952790016(le_n _)ltac:(clear;lia)Pairs(fun x I=>match List.in_app_or _ _ _ I with or_introl A=>Ir x A|or_intror B=>Iq x B end))as Sum.
unfold blocks in Sum;cbv zeta in Sum;cbn[app total fold_right snd]in Sum.
set(cr:=Yde(table_arrays_at r))in*;set(cq:=Yde(table_arrays_at q))in*;rewrite W in Wd.
assert(Mr:(cr+1)*20<=(cr+1)*table_stride r)by(apply N.mul_le_mono_l;clear -Wc Kc;lia).
assert(Mq:(cq+1)*32<=(cq+1)*table_stride q)by(apply N.mul_le_mono_l;exact Wd).
clear -Sum Mr Mq Hc Hd;lia.
Qed.
Lemma single_entries {F}(s:state 64 F)hp r:Ybl s hp r ->exists c,Yl s(Yo r)24=panSem.Word c/\memaddrs s(Yo r+n2w 24)%w/\w2n c<=2097152.
Proof.
intro R;destruct(YkvA s hp r R)as(Pr&Ir&c&Cc&Dc&Hc&Wc&Kc).
exists c;split;[exact Cc|split;[exact Dc|]].
pose proof(Ykv8 _ _ 2701131776 2952790016(le_n _)ltac:(clear;lia)Pr Ir)as Sum.
unfold blocks in Sum;cbv zeta in Sum;cbn[total fold_right snd]in Sum.
set(cr:=Yde(table_arrays_at r))in*.
assert(Mr:(cr+1)*20<=(cr+1)*table_stride r)by(apply N.mul_le_mono_l;clear -Wc Kc;lia).
clear -Sum Mr Hc;lia.
Qed.
  Definition joint_at {F}(low:N)(z:state 64 F):=exists tx out c,FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) /\Yan z tx 32 out/\Yan z out 24 c/\ w2n c<=2097152/\ forall st,reached Ybf z YgN st ->low<=clock st ->exists ptr d,Ya st(strlit "inner")ptr/\Yan st ptr 24 d/\120*w2n c+144*w2n d<=251658240.
Definition joint_counts {F}(z:state 64 F):=joint_at 0 z.
Lemma joint_more {F}(c:N)(z:state 64 F):joint_at c(Ycw c z) ->joint_counts z.
Proof.
intros(tx&out&m&Ts&Slot&Cell&Le&All);exists tx,out,m;split;[exact Ts|split;[exact Slot|split;[exact Cell|split;[exact Le|]]]].
intros st At _;exact(All(Ycw c st)(Yg3 c _ _ _ _ At)(N.le_add_l c(clock st))).
Qed.
Lemma joint_from_directory(initial z:S)bs tx msg fence first owns h0 outer sources low:mapped initial ->reached QG.entry_call initial Ybf z ->Y7 z bs tx msg fence first owns ->(forall p k,Yc9 sources p k ->owns p k) ->Yhu z tx h0 outer sources -> (forall st,reached Ybf z YgN st ->low<=clock st ->(exists X,Yhf st h0 sources X) /\YjN z st tx) ->joint_at low z.
Proof.
intros M Root Tabs Cover Dir All.
pose proof Dir as(Ts&Slot&_).
pose proof Tabs as(hp&old&fresh&warm&Hp&_&_&_&_&_&_&_&_&_&_&Fresh&_& (Rdy&_) &_).
destruct(YA2 _ _ _ Fresh(Build_record_table 32 20 24 8)ltac:(unfold tx_rows;cbn[List.In];tauto))as(r&Ir&Sr&_).
change(Yan z tx 32(Yo r))in Sr.
destruct(Rdy r(List.in_or_app _ _ _(or_introl(List.in_or_app _ _ _(or_intror Ir)))))as(Rr&Away).
destruct(single_entries z hp r Rr)as(c&Cc&Dc&Le).
exists tx,(Yo r),c;split;[exact Ts|split;[exact Sr|split;[split;[exact Dc|exact Cc]|split;[exact Le|]]]].
intros st At Late;destruct(All st At Late)as((X&Rows) &Snap).
destruct(YeNE Ybf initial z st storage_outer_scan_scope(proj1 M)Root At)as(y&en&done_&a&ptr0&_&_&Item&_&Ptr&_).
destruct(YkNm en done_ _ _ ptr0 Item)as(ptr& ->).
destruct(YkN9 initial z st bs tx msg fence first owns h0 outer sources ptr(proj1 M)Root At Tabs Dir Snap Ptr)as(q&I&Ad&Wd).
pose proof(proj1(Rows q I Wd))as Rq.
assert(Apart:Yau(YV q)r)by(intros b n e k J Seg;exact(Away b n e k(Cover b n(ex_intro _ q(conj I(conj Wd J))))Seg)).
destruct(joint_entries z st hp h0 r q Rr Rq Wd Apart)as(c1&d&C1&_&Cn&Dd&Sum).
rewrite Cc in C1;injection C1 as<-;exists ptr,d;rewrite<-Ad in*.
split;[exact Ptr|split;[split;[exact Dd|exact Cn]|exact Sum]].
Qed.
End QXS.
Module Q8E.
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
Import QU QT Qao QQ QN QbM.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QZ Qgc.
Import Qj2 QJ QeQ Qao Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QaL QeN QyL QNZ QRC Qcg Qac QdPt QXS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma assigned {F}(s u:state 64 F)k e o:evaluate(Assign Local k e,s)=(o,u) ->o=None ->exists v,eval s e=Some v/\u=set_var k v s.
Proof.
intros E ->;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|];[|discriminate E].
destruct(is_valid_value _ _ _ _);[|discriminate E];injection E as<-;exists v;split;reflexivity.
Qed.
Definition row_cost e c:N:=YA YEf+(item_price+(1+(YA YeN3+N.max(YA YeN4+Ykv1 e c)(YA(@panLang.Skip 64))+YA YeN5))).
Definition outer_loop:prog 64:=While(Y6J(strlit "i")(strlit "cap"))YEf.
Definition tail_cost e m c:N:=YA Ybf+(1+(YA Ye6L+(1+(YA Ye6M+(1+((YA outer_loop+(YA outer_loop+row_cost e c)*m)+YA Ye6J)))))).
Section Tail.
Context {F:Type}(C:N).
Lemma YkvC e c d:c<=d ->Ykv1 e c<=Ykv1 e d.
Proof. intro L;unfold Ykv1;repeat apply N.add_le_mono_l;apply N.mul_le_mono_l;exact L. Qed.
Lemma row_paid root(z:state 64 F)e c:Ybt C root z Yg6 e -> (forall st,reached root z YgN st ->exists ptr d,Ya st(strlit "inner")ptr/\Yan st ptr 24 d/\w2n d<=c) ->Ybt C root z YEf(row_cost e c).
Proof.
intros Pay Counts;unfold row_cost.
assert(Scan:Ybt C root z YgN(Ykv1 e c)).
{ intros st At M H;destruct(Counts st At)as(ptr&d&P&Slot&Le).
exact(YWJ C st _ _ _(Ykv2 C root z st e ptr d Pay At M H P Slot)(YkvC e _ _ Le)). }
rewrite YeNA;apply YkUt;[intros ps body rt D;exact(item_paid C root z ps body rt D)|].
rewrite YeNB;apply paid_seq;[|apply leaf_paid;vm_compute;reflexivity].
rewrite YeNC;apply paid_if;[|apply leaf_paid;reflexivity].
rewrite YeND;apply paid_dec;exact Scan.
Qed.
Theorem YkvD(z:state 64 F)e tx out m c:mapped z ->has_heap z ->Ybt C Ybf z Yg6 e ->FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) ->Yan z tx 32 out ->Yan z out 24 m -> (forall st,reached Ybf z YgN st ->exists ptr d,Ya st(strlit "inner")ptr/\Yan st ptr 24 d/\w2n d<=c) ->YdR C z Ybf(tail_cost e(w2n m)c).
Proof.
intros M H Pay Ts Slot Cell Counts;pose proof(row_paid Ybf z e c Pay Counts)as Row.
assert(R0:reached Ybf z(Dec(strlit "outer")One Ye6Q YtJ)z)by(rewrite<-storage_tail_shape;apply reached_root).
unfold tail_cost;rewrite storage_tail_shape.
apply at_dec;[exact M|];intros v V Sv.
pose proof(reached_child _ _ _ _ _ _ R0(dec_run _ _ _ _ _ _ V Sv))as R1.
assert(Ev:v=ValWord out).
{ unfold Ye6Q in V;cbn[eval extra.OPT_MMAP]in V;rewrite Ts in V.
destruct Slot as(Ds&Gs);cbn in V;destruct(classical_dec _)in V;[|discriminate V];unfold Yl in Gs.
change(n2w 32+n2w 0)%w with(n2w 32:word 64)in V;rewrite Gs in V;injection V as<-;reflexivity. }
subst v;set(y:=set_var(strlit "outer")(ValWord out)z)in*.
assert(Oy:Ya y(strlit "outer")out)by(unfold Ya;cbn[y set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(My:mapped y)by exact M.
assert(Hy:has_heap y)by exact H.
assert(Cy:Yan y out 24(m))by exact Cell.
rewrite prep_shape in R1|-*.
apply at_seq;[apply Ykv0;[reflexivity|exact My|exact Hy]|];intros u Eu Hu.
pose proof(reached_child _ _ _ _ _ _ R1(seq_right_run _ _ _ _ Eu))as R2.
destruct(assigned y u _ _ _ Eu eq_refl)as(w&Ew& ->).
pose proof(YLq y _ out m w Oy Cy Ew)as ->.
apply at_seq;[apply Ykv0;[reflexivity|exact My|exact Hu]|];intros q Eq Hq.
pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Eq))as R3.
destruct(assigned _ q _ _ _ Eq eq_refl)as(x&Ex& ->).
cbn[eval]in Ex;injection Ex as<-.
unfold Ye6N in R3|-*;change(While outer_guard YEf)with outer_loop in*.
apply at_seq;[|intros p Ep Hp;apply Ykv0;[reflexivity| |exact Hp]].
- refine(count_rounds C Ybf z _(strlit "i")(strlit "cap")YEf _ m(f_equal(fun a=>fst(fst(snd a)))builder_outer_controls)(f_equal(fun a=>snd(fst(snd a)))builder_outer_controls)Row(reached_child _ _ _ _ _ _ R3(seq_left_run _ _ _))My Hq _ _).
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
- refine(path_mapped _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root(Seq outer_loop Ye6J)_)(seq_right_run _ _ _ _ Ep)));exact My.
Qed.
End Tail.
Definition joint_product:N:=916259689813.
Lemma joint_bound m c:120*m+144*c<=251658240 ->m*c<=joint_product.
Proof.
intro J;unfold joint_product.
assert(Sq:forall a b,4*(a*b)<=(a+b)*(a+b)).
{ intros a b;destruct(N.le_ge_cases a b)as[L|L];[replace b with(a+(b-a))by lia;generalize(b-a)|replace a with(b+(a-b))by lia;generalize(a-b)];intro d;ring_simplify;nia. }
pose proof(Sq(120*m)(144*c))as A;pose proof(N.mul_le_mono _ _ _ _ J J)as B.
replace(4*(120*m*(144*c)))with(69120*(m*c))in A by ring.
pose proof(N.le_trans _ _ _ A B)as D;clear -D;change(251658240*251658240)with 63331869759897600 in D;lia.
Qed.
  Definition row_fixed:N:=YA YEf+(item_price+(1+(YA YeN3+(YA YeN4+Ykv1 0 0+YA(@panLang.Skip 64))+YA YeN5))).
Definition tail_joint e:N:=tail_cost 0 0 0+(YA outer_loop+row_fixed)*2097152+(YA YJy+e)*joint_product.
Lemma tail_joint_cost e m c:m<=2097152 ->120*m+144*c<=251658240 ->tail_cost e m c<=tail_joint e.
Proof.
intros L J;pose proof(joint_bound m c J)as Pr.
assert(Row:row_cost e c<=row_fixed+(YA YJy+e)*c).
{ unfold row_cost,row_fixed,Ykv1;match goal with|- context[N.max ?a ?b]=>assert(N.max a b<=a+b)by lia;set(x:=N.max a b)in*end;generalize dependent x;intros x Hx;rewrite N.mul_0_r,N.add_0_r;lia. }
assert(A:tail_cost e m c=tail_cost 0 0 0+(YA outer_loop+row_cost e c)*m).
{ unfold tail_cost;generalize(YA outer_loop+row_cost e c)(YA outer_loop+row_cost 0 0);intros;lia. }
rewrite A;unfold tail_joint.
clear A;revert Row;generalize(tail_cost 0 0 0)(row_cost e c)row_fixed(YA YJy+e);intros base row fixed w Row.
generalize(YA outer_loop);intro o.
transitivity(base+(o+(fixed+w*c))*m).
- apply N.add_le_mono_l,N.mul_le_mono_r;lia.
- assert(X:(o+fixed)*m<=(o+fixed)*2097152)by(apply N.mul_le_mono_l;exact L).
assert(Y:w*(m*c)<=w*joint_product)by(apply N.mul_le_mono_l;exact Pr).
clear -X Y;replace((o+(fixed+w*c))*m)with((o+fixed)*m+w*(m*c))by ring;lia.
Qed.
Theorem YkvE {F}(C:N)(z:state 64 F)e:mapped z ->has_heap z ->joint_counts z ->Ybt C Ybf z Yg6 e ->YdR C z Ybf(tail_joint e).
Proof.
intros M H(tx&out&m&Ts&Slot&Cell&Le&All)Pay.
set(c:=(251658240-120*w2n m)/144).
assert(J:120*w2n m+144*c<=251658240)by(pose proof(N.Div0.mul_div_le(251658240-120*w2n m)144);unfold c;lia).
refine(YWJ C z _ _ _(YkvD C z e tx out m c M H Pay Ts Slot Cell _)(tail_joint_cost e(w2n m)c Le J)).
intros st At;destruct(All st At(N.le_0_l _))as(ptr&d&P&Sd&Sum);exists ptr,d;split;[exact P|split;[exact Sd|]].
unfold c;apply N.div_le_lower_bound;lia.
Qed.
End Q8E.
Module QdPw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QJ Qaf Qav Qbd Qak QbU Qcv Qfk Qki QeN QNZ QaW Qab Q3l.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition tail_mark(p:prog 64):bool:=match p with Dec key _ _ q=>bool_decide(key=strlit "outer") &&prep_mark q|_=>false end.
Example tail_scope:forallb(YaD tail_mark YqY)(functions guestAst)=true/\ excludes_site tail_mark YqY YbX=true/\ True.
Proof. split;[|split;[|exact Logic.I]];vm_compute;reflexivity. Qed.
Example tail_merge_cut:forallb(cut_entry merge_mark tail_mark YqY)(functions guestAst)=true/\ YfA merge_mark tail_mark YqY Yae=true/\ YfA merge_mark tail_mark YqY Ybf=false/\ Ye1 merge_mark Yae=[YaY;YaY;YaY;YaY].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example tail_incorporation_split:exists q,Yh guestFn_incorporate_tx_into_block=Seq Ybb q/\excludes_site tail_mark YqY q=true.
Proof. eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Example tail_marked:tail_mark Ybf=true.
Proof. reflexivity. Qed.
Example tail_loop_split:exists g1 g2 g3,Yh guestFn_update_builder_from_tx=Dec(strlit "idx")One g1(Dec(strlit "aw")One g2(Dec(strlit "cap")One g3(Dec(strlit "i")One(panLang.Const(n2w 0)) (Seq(While outer_guard YbX) (Dec(strlit "outer")One Ye6Q YtJ))))).
Proof.
do 3 eexists;change(Yh guestFn_update_builder_from_tx)with YhQ;rewrite builder_entry_shape;unfold YKn;rewrite account_scan_shape;unfold Y08;rewrite storage_tail_shape;reflexivity.
Qed.
Example tail_site_marks:merge_mark YaY=true/\tail_mark YaY=false/\tail_mark Ybb=false.
Proof. repeat split;reflexivity. Qed.
Example tail_loop_scope:excludes_site tail_mark YqY(While outer_guard YbX)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YkvF {F}(p:prog 64)(s t:state 64 F):code s=Yi ->evaluate(p,s)=(None,t) ->code t=Yi.
Proof. intros C E;exact(YN _ _ C _ _(reached_child _ _ _ _ _ _(reached_root(Seq p Skip)s) (seq_right_run _ _ _ _ E))). Qed.
Local Opaque Ybf YtJ YbX excludes_site.
Lemma YkvG {F}(s u:state 64 F)p:code s=Yi ->excludes_site tail_mark YqY p=true ->reached p s Ybf u ->False.
Proof. intros C E R;pose proof(YaR _ _(proj1 tail_scope)p s _ u C E R)as Bad;rewrite tail_marked in Bad;discriminate Bad. Qed.
Example prep_unmarked:excludes_site tail_mark YqY YtJ=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YkvH {F}(z st:state 64 F):code z=Yi ->reached Ybf z Ybf st ->st=z.
Proof.
intros C R;pose proof R as R0;rewrite storage_tail_shape in R0 at 1;destruct(Y7n _ _ _ _ _ _ _ R0)as[(_&E)|(v&V&_&R1)];[exact E|].
exfalso;exact(YkvG(set_var(strlit "outer")v z)st YtJ C prep_unmarked R1).
Qed.
Local Ltac Yir H Way:=let E:=fresh in let v:=fresh "v" in let V:=fresh "V" in let G:=fresh "G" in destruct(Y7n _ _ _ _ _ _ _ H)as[(E&_)|(v&V&G&R1)];[clear -E;pose proof tail_marked as Bad1;rewrite E in Bad1;discriminate Bad1|];pose proof(reached_child _ _ _ _ _ _ Way G)as Way1;clear H Way;rename R1 into H;rename Way1 into Way.
Theorem YkvI {F}(sys st:state 64 F):code sys=Yi ->reached Yae sys Ybf st ->exists inc b first z,reached Yae sys YaY inc/\reached YaY inc Ybb b/\ Yj b=Yj inc/\reached Ybb b(While outer_guard YbX)first/\Yj first=Yj b/\ evaluate(While outer_guard YbX,first)=(None,z) /\reached Ybb b Ybf z/\st=z.
Proof.
intros C R;destruct tail_merge_cut as(Closed&Root&Bad&Only);destruct tail_site_marks as(_&N1&N2).
destruct(Yfu _ _ _ Closed _ _ _ _ C Root Bad R)as(p&inc&Mark&Seen&Path).
pose proof(Yc7 _ _ _ _ _ C Seen Mark)as In1;rewrite Only in In1;assert(p=YaY)as ->by(destruct In1 as[<-|[<-|[<-|[<-|[]]]]];reflexivity).
pose proof(YN _ _ C _ _ Seen)as Ci.
destruct(YIo _ _ _ _ _ Path)as[(E&_)|(body&ls&rt& (vs&A&L&Tick) &In2)].
{ change(Ybf=YaY)in E;rewrite<-E in N1;rewrite tail_marked in N1;discriminate N1. }
assert(E1:body=Yh guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in*.
assert(Cb:code b=Yi)by exact Ci.
destruct tail_incorporation_split as(q&Sq&Xq).
assert(Enter:reached YaY inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
assert(Build:reached YaY inc Ybb b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E&_)|[In3|(t&Et&Later)]].
{ pose proof tail_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(YkvG t st q(YkvF _ _ _ Cb Et)Xq Later). }
destruct(YIo _ _ _ _ _ In3)as[(E&_)|(body2&ls2&rt2& (vs2&A2&L2&Tick2) &In4)].
{ change(Ybf=Ybb)in E;rewrite<-E in N2;rewrite tail_marked in N2;discriminate N2. }
assert(E2:body2=Yh guestFn_update_builder_from_tx).
{ unfold lookup_code in L2;rewrite Cb,builder_decl in L2;destruct(_&&_)%bool in L2;[injection L2 as<- _ _;reflexivity|discriminate L2]. }
set(c:=set_locals ls2(dec_clock b))in*.
assert(Enter2:reached Ybb b body2 c)by(eapply reached_child;[apply reached_root|econstructor;exists vs2;split;[exact A2|split;[exact L2|exact Tick2]]]).
destruct tail_loop_split as(g1&g2&g3&Sb);rewrite E2,Sb in In4,Enter2.
Yir In4 Enter2. Yir In4 Enter2. Yir In4 Enter2. Yir In4 Enter2.
match type of In4 with reached _ ?x _ _=>set(first:=x)in*end.
assert(Fc:Yj first=Yj b)by reflexivity.
assert(Cf:code first=Yi)by exact Cb.
pose proof(reached_child _ _ _ _ _ _ Enter2(seq_left_run _ _ _))as AtLoop.
destruct(seq_head _ _ _ _ _ In4)as[(E&_)|[In5|(z&Ez&In5)]].
{ pose proof tail_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
{ exfalso;exact(YkvG _ _ _ Cf tail_loop_scope In5). }
exists inc,b,first,z;split;[exact Seen|split;[exact Build|split;[reflexivity|split;[exact AtLoop|split;[exact Fc|split;[exact Ez|split]]]]]].
- refine(reached_child _ _ _ _ _ _ _(seq_right_run _ _ _ _ Ez));exact Enter2.
- exact(YkvH z st(YkvF _ _ _ Cf Ez)In5).
Qed.
End QdPw.
Module QCZ.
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
Import QU QT Qao QQ QN QbM Qay.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QZ Qgc.
Import Qj2 QJ QeQ Qao QaN Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QaL QeN QyL QNZ Qcg Qac QdPt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdKs QdPw.
Import HostMemory.
Import Qfl IRBackCapBuilderShift.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Definition accounts_at {F}(b:state 64 F):=has_heap b/\exists tx acc c,FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx) /\Yan b tx 16 acc/\Yan b acc 24 c/\w2n c<=2097152.
Section Pointwise.
Context {F:Type}.
Variable C:N.
Lemma YGH(D:N)(s:state 64 F)p b:C<=D ->floor_ok p=true ->mapped s ->has_heap s ->YdR C s p b ->YdR D s p b.
Proof.
intros Le Ok M H P r t k E Nt W;destruct(P r t k E Nt W)as(X&Y);split;[|exact Y].
unfold owed in*;destruct(resumes r)eqn:R;[pose proof(proj1(YdS p s t r Ok M H E R));replace D with(C+(D-C))by lia;nia|nia].
Qed.
End Pointwise.
Definition account_loop:prog 64:=While(Y6J(strlit "i")(strlit "cap"))YbX.
Definition YRn tail:N:=YA YhQ+(YA YKn+(YA YLS+(YA Y08+ (1+((YA account_loop+(YA account_loop+account_row_price)*2097152)+tail))))).
Lemma YkvJ:floor_ok YbX=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YkvK:Y08=Dec(strlit "i")One(panLang.Const(n2w 0))(Seq account_loop Ybf).
Proof. reflexivity. Qed.
Local Opaque YbX Ybf source_work.
Lemma YkvL {F}(z:state 64 F)tx acc v:FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) ->Yan z tx 16 acc ->eval z Ye6S=Some v ->v=ValWord acc.
Proof.
intros Ts(Ds&Gs)V;unfold Ye6S in V;cbn[eval extra.OPT_MMAP]in V;rewrite Ts in V.
cbn in V;destruct(classical_dec _)in V;[|discriminate V];unfold Yl in Gs.
change(n2w 16+n2w 0)%w with(n2w 16:word 64)in V;rewrite Gs in V;injection V as<-;reflexivity.
Qed.
  Theorem builder_paid {F}(C:N)(s:state 64 F)tail:mapped s ->accounts_at s -> (forall z,reached YhQ s Ybf z ->mapped z ->has_heap z ->YdR C z Ybf tail) ->YdR C s YhQ(YRn tail).
Proof.
intros M(H&tx&acc&m&Ts&Slot&Cell&Le)Tail;unfold YRn.
pose proof(reached_root YhQ s)as R0;rewrite builder_entry_shape in R0 at 2;rewrite builder_entry_shape at 1.
replace(YA YhQ)with(YA(Dec(strlit "idx")One(Var Global(strlit "bal_index"))YKn))by(rewrite<-builder_entry_shape;reflexivity).
apply at_dec;[exact M|];intros v V Sv;pose proof(reached_child _ _ _ _ _ _ R0(dec_run _ _ _ _ _ _ V Sv))as R1;clear R0.
set(y:=set_var(strlit "idx")v s)in*;unfold YKn in*.
apply at_dec;[exact M|];intros w W Sw;pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ W Sw))as R2;clear R1.
pose proof(YkvL y tx acc w Ts Slot W)as ->.
set(z:=set_var(strlit "aw")(ValWord acc)y)in*.
assert(Az:Ya z(strlit "aw")acc)by(unfold Ya;cbn[z set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Cz:Yan z acc 24 m)by exact Cell.
replace(YA YLS)with(YA(Dec(strlit "cap")One(Ye6K(strlit "aw"))Y08))by(rewrite<-account_scan_shape;reflexivity).
rewrite account_scan_shape in R2|-*at 1.
apply at_dec;[exact M|];intros c Vc Sc;pose proof(reached_child _ _ _ _ _ _ R2(dec_run _ _ _ _ _ _ Vc Sc))as R3;clear R2.
pose proof(YLq z _ acc m c Az Cz Vc)as ->.
rewrite YkvK in R3|-*.
apply at_dec;[exact M|];intros x Vx Sx;pose proof(reached_child _ _ _ _ _ _ R3(dec_run _ _ _ _ _ _ Vx Sx))as R4;clear R3.
cbn[eval]in Vx;injection Vx as<-.
match type of R4 with reached _ _ _ ?q=>set(u:=q)in*end.
assert(Mu:mapped u)by exact M.
assert(Hu:has_heap u)by exact H.
apply at_seq.
- refine(YWJ C u _ _ _(count_rounds C YhQ s u(strlit "i")(strlit "cap")YbX account_row_price m(f_equal(fun a=>fst(fst(fst a)))builder_outer_controls)(f_equal(fun a=>snd(fst(fst a)))builder_outer_controls) (Yri C _ _ _ _ YkvJ(Ydr _ _ _ _(account_row_work F)))(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))Mu Hu _ _)_).
+unfold Ya;cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+unfold Ya;cbn[u set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
+apply N.add_le_mono_l,N.mul_le_mono_l;exact Le.
- intros q Eq Hq.
refine(Tail q(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Eq))_ Hq).
exact(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _(reached_root(Seq account_loop Ybf)u)(seq_right_run _ _ _ _ Eq))).
Qed.
End QCZ.
Module QdPx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QJ Qaf Qav Qbd Qak Qfk QeN QNZ QaW Qab Q3l Q7s QbU Qcv QdJD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Definition YkvM(p:prog 64):bool:=match p with Dec k _(Var Global g)_=>bool_decide(k=strlit "idx") &&bool_decide(g=strlit "bal_index")|_=>false end.
Example top_scope:forallb(YaD YkvM YqY)(functions guestAst)=true/\ match YhQ with Dec _ _ _ q=>excludes_site YkvM YqY q|_=>false end=true.
Proof. split;vm_compute;reflexivity. Qed.
Example top_merge_cut:forallb(cut_entry merge_mark YkvM YqY)(functions guestAst)=true/\ YfA merge_mark YkvM YqY Yae=true/\ YfA merge_mark YkvM YqY YhQ=false/\ Ye1 merge_mark Yae=[YaY;YaY;YaY;YaY].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example top_sys_cut:forallb(cut_entry Y4B YkvM YqY)(functions guestAst)=true/\ YfA Y4B YkvM YqY sys_body=true/\ YfA Y4B YkvM YqY YhQ=false/\ Ye1 Y4B sys_body=[Yec;Yec].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example top_sys_tail:exists q,Yec=Seq YaY q/\excludes_site YkvM YqY q=true.
Proof. eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Example top_incorporation_split:exists q,Yh guestFn_incorporate_tx_into_block=Seq Ybb q/\excludes_site YkvM YqY q=true.
Proof. eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Example top_marked:YkvM YhQ=true.
Proof. vm_compute;reflexivity. Qed.
Example top_site_marks:YkvM YaY=false/\YkvM Ybb=false/\YkvM Yec=false.
Proof. repeat split;reflexivity. Qed.
Example Yfl5:FLOOKUP Yi(strlit "update_builder_from_tx")=Some([],(YhQ,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque YhQ excludes_site Yec.
Lemma YkvN {F}(p:prog 64)(s t:state 64 F):code s=Yi ->evaluate(p,s)=(None,t) ->code t=Yi.
Proof. intros C E;exact(YN _ _ C _ _(reached_child _ _ _ _ _ _(reached_root(Seq p Skip)s) (seq_right_run _ _ _ _ E))). Qed.
Lemma no_top {F}(s u:state 64 F)p:code s=Yi ->excludes_site YkvM YqY p=true ->reached p s YhQ u ->False.
Proof. intros C E R;pose proof(YaR _ _(proj1 top_scope)p s _ u C E R)as Bad;rewrite top_marked in Bad;discriminate Bad. Qed.
Example top_unfold:exists sh e q,YhQ=Dec(strlit "idx")sh e q/\excludes_site YkvM YqY q=true.
Proof. do 3 eexists;split;[vm_compute;reflexivity|vm_compute;reflexivity]. Qed.
Lemma YkvO {F}(z st:state 64 F):code z=Yi ->reached YhQ z YhQ st ->st=z.
Proof.
intros C R;destruct top_unfold as(sh&e&q&E&X);rewrite E in R at 1;destruct(Y7n _ _ _ _ _ _ _ R)as[(_&S)|(v&V&_&R1)];[exact S|].
exfalso;exact(no_top(set_var(strlit "idx")v z)st q C X R1).
Qed.
  Lemma top_from_call {F}(inc st:state 64 F):code inc=Yi ->reached YaY inc YhQ st ->exists b,reached YaY inc Ybb b/\Yj b=Yj inc/\Yj st=Yj b.
Proof.
intros Ci Path;destruct top_site_marks as(N1&N2&_).
destruct(YIo _ _ _ _ _ Path)as[(E&_)|(body&ls&rt& (vs&A&L&Tick) &In2)].
{ change(YhQ=YaY)in E;rewrite<-E in N1;rewrite top_marked in N1;discriminate N1. }
assert(E1:body=Yh guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in*.
assert(Cb:code b=Yi)by exact Ci.
destruct top_incorporation_split as(q&Sq&Xq).
assert(Enter:reached YaY inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
pose proof(reached_child _ _ _ _ _ _ Enter(seq_left_run _ _ _))as Build.
destruct(seq_head _ _ _ _ _ In2)as[(E&_)|[In3|(t&Et&Later)]].
{ pose proof top_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(no_top t st q(YkvN _ _ _ Cb Et)Xq Later). }
destruct(YIo _ _ _ _ _ In3)as[(E&_)|(body2&ls2&rt2& (vs2&A2&L2&Tick2) &In4)].
{ change(YhQ=Ybb)in E;rewrite<-E in N2;rewrite top_marked in N2;discriminate N2. }
assert(E2:body2=YhQ).
{ unfold lookup_code in L2;rewrite Cb,Yfl5 in L2;destruct(_&&_)%bool in L2;[injection L2 as<- _ _;reflexivity|discriminate L2]. }
subst body2;exists b;split;[exact Build|split;[reflexivity|]].
rewrite(YkvO(set_locals ls2(dec_clock b))st Cb In4);reflexivity.
Qed.
Theorem builder_origin {F}(sys st:state 64 F):code sys=Yi ->reached Yae sys YhQ st ->exists inc b,reached Yae sys YaY inc/\reached YaY inc Ybb b/\Yj b=Yj inc/\Yj st=Yj b.
Proof.
intros C R;destruct top_merge_cut as(Closed&Root&Bad&Only).
destruct(Yfu _ _ _ Closed _ _ _ _ C Root Bad R)as(p&inc&Mark&Seen&Path).
pose proof(Yc7 _ _ _ _ _ C Seen Mark)as In1;rewrite Only in In1;assert(p=YaY)as ->by(destruct In1 as[<-|[<-|[<-|[<-|[]]]]];reflexivity).
destruct(top_from_call inc st(YN _ _ C _ _ Seen)Path)as(b&A);exists inc,b;exact(conj Seen A).
Qed.
Theorem system_builder_origin {F}(sys st:state 64 F):code sys=Yi ->reached sys_body sys YhQ st ->exists inc b,reached sys_body sys Yec inc/\reached YaY inc Ybb b/\Yj b=Yj inc/\Yj st=Yj b.
Proof.
intros C R;destruct top_sys_cut as(Closed&Root&Bad&Only).
destruct(Yfu _ _ _ Closed _ _ _ _ C Root Bad R)as(p&inc&Mark&Seen&Path).
pose proof(Yc7 _ _ _ _ _ C Seen Mark)as In1;rewrite Only in In1;assert(p=Yec)as ->by(destruct In1 as[<-|[<-|[]]];reflexivity).
pose proof(YN _ _ C _ _ Seen)as Ci.
destruct top_sys_tail as(q&Eq&Xq);pose proof(proj2(proj2 top_site_marks))as N3.
rewrite Eq in Path at 1;destruct(seq_head _ _ _ _ _ Path)as[(E&_)|[In1b|(t&Et&Later)]].
{ exfalso;pose proof top_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(no_top t st q(YkvN _ _ _ Ci Et)Xq Later). }
destruct(top_from_call inc st Ci In1b)as(b&A);exists inc,b;exact(conj Seen A).
Qed.
End QdPx.
Module QdPy.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qah Qaw Qcy Qb6 Qai Qak Qem QaI QbL QeN Qcl Qcn Qfl QrC Qso Qwq QsZ Quc QPV.
Open Scope N_scope.
Import Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qcy Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qai QeF Qa9 QaQ Qab QvP Qh5 QyK Qaf QaM QQ QbF QJ QN QG Qak QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qah Qti QmH QY QRP QGg QFF QaI QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU QdPu QdPw QXS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem YkvP input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YkMx start lower ->forall sys(z:S),reached QG.entry_call start Yae sys ->reached Yae sys Ybf z ->lower+1<=clock z ->joint_at(lower+1)z.
Proof.
intros D start U P Scans sys z Root At Tz.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as Base.
destruct(YkvI sys z(YN _ _(proj1 M)_ _ Root)At)as(inc&b&fh&z1&Route&Build&Frame&Visit&Entry&Loop&Tail& ->).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(Yas _ _ _ _ Visit)as T2;pose proof(Yas _ _ _ _ Build)as T3;pose proof(Yas _ _ _ _ Route)as T4.
destruct(Scans sys inc Root Route ltac:(lia))as(out&bo&arr&pl&rows&n&bs&cell&Origins&State&Selected&Work).
pose proof(proj1 Origins)as Places.
destruct(YvL input ctxt s0 k(lower+1)sys bo arr pl rows n bs cell D U P Places Root ltac:(lia)State)as(((_&Nib&_) &_) &BO&_).
assert(Before:YdM start inc bs arr).
{ pose proof State as(((Cat&Cache&_) &_) &_).
destruct(YAq start inc(proj1 M) (reached_trans _ _ _ _ _ _ Root Route))as(o&Init&To).
refine(Y1p start sys o inc inc bs pl rows n bo arr M Root Route(ex_intro _ cell Cat)Cache _).
destruct(YJ4 out start sys o inc inc bo arr pl rows n bs cell M(Yaa _ _ _ D)Root State Places Init Route Selected Work)as(tx0&log0&buf0&cell0&dir0&floor0&stop0&msg0&fence0&first0&tailfin0&prev0&v0&initialX0&hp0&registry0&oldRegions0&private0&Inner0&All).
exists tx0,log0,buf0,cell0,dir0,floor0,out,stop0,msg0,fence0,first0,tailfin0,prev0,v0,initialX0,hp0,registry0,oldRegions0,private0,Inner0.
exact All. }
pose proof Places as(b0&_&_&_&_&_&_&Sponge&Key&Bound).
pose proof State as(((Cat&_) &_) &_).
pose proof Cat as((_&Low&PL&_) & (idx&h&key&log&bs0&tab&_&_&_&_&_&_&_&BA&_) &_).
destruct(Ykv5 out input ctxt s0 k sys inc b fh z1 bs pl rows n bo arr(lower+1)D M Base U P Root Route Build Frame Visit Entry Loop Tz Nib Sponge PL Key BO Bound BA(ex_intro _ cell Cat))as(tx&msg&fence&first&h0&outer&sources&Dir& (owns&Tabs&Cover) &All);[|exact Before|exact Tail|].
{ intros o Init To;exact(YJ4 out start sys o inc b bo arr pl rows n bs cell M(Yaa _ _ _ D)Root State Places Init Route Selected(YjXY out sys inc b bs pl rows n bo arr Frame Work)). }
exact(joint_from_directory start z1 bs tx msg fence first owns h0 outer sources(lower+1)M(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Route(reached_trans _ _ _ _ _ _ Build Tail)))Tabs Cover Dir All).
Qed.
Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
Theorem YkvQ:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)Yae sys ->reached Yae sys Ybf z ->joint_counts z).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 1 _ Ycn)(Yi9 1 _ Yei)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys z Root At.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock(k+1)s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
pose proof(YkMz input ctxt s0(k+1)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
exact(joint_more 1 z(YkvP input ctxt s0(k+1)0 D U1 P1 Scans(Ycw 1 sys) (Ycw 1 z) (Yg3 1 _ _ _ _ Root) (Yg3 1 _ _ _ _ At) (N.le_add_l _ _))).
Qed.
End Facts.
End QdPy.
Module QdPz.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qah Qaw Qcy Qb6 Qak Qem QbL QeN Qcl Qcn Qfl QrC Qso Qwq QsZ Quc QPV.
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
Import QT QN QJ QbY QQ Qdc Qak QY QG.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QG QJ QN QT QQ QY Qaw Qah QbY Qab Qh5 Qas QbU QET QaM Qak.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QG QT QN QJ QQ QbU Qow QOD QaQ Qcy Qha Qef Qcv.
Import finite_map.
Import panLang.
Import QhA Qkb QY.
Import SourceSemantics.
Import QzZ QaH Qab Qah Qaw Qap QfF.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT Qqh QQ QJ QN Qat QG.
Import HostMemory.
Import QaL Qat Qa9 QaQ QaM Qcv QY QJ Qab QbU QQ Qak QvP Qh5 QyK.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaM QQ QbF QJ QN QG Qak QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qah Qti QmH QY QRP QGg QFF QSQ QqH QGs QH1 QEL QEQ Q7Z QUM QCD QeN QaR Qa0 QaT Qat Q3Y Qso Q3l QdIm QBf QdIw QdPu Q7s QJG.
Import finite_map.
Import panSem panProps.
Import QCZ QaL QdPy Qcg.
Open Scope N_scope.
Import Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qcy Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh QaL Qa9 QaQ Qcv Qab QbU QvP Qh5 QyK QaM QQ QbF QJ QN QG Qak QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qah Qti QmH QY QRP QGg QFF QSQ QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaR Qa0 QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU QdPu QdPw QXS.
Import finite_map.
Import panSem panProps.
Import QCZ QaL QdPy Qcg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma owned_accounts(b:S)bs tx msg fence first owns:Y7 b bs tx msg fence first owns ->accounts_at b.
Proof.
intros(hp&old&fresh&warm&Hp&_&Top&_&_&_&_&_&_&Ts&_&Fresh&_& (Rdy&_) &_).
split;[exists 0,hp;split;[exact Hp|split;[apply N.le_0_l|exact Top]]|].
destruct(YA2 _ _ _ Fresh(Build_record_table 16 20 24 32)ltac:(unfold tx_rows;cbn[List.In];tauto))as(r&Ir&Sr&_).
change(Yan b tx 16(Yo r))in Sr.
destruct(Rdy r(List.in_or_app _ _ _(or_introl(List.in_or_app _ _ _(or_intror Ir)))))as(Rr&_).
destruct(single_entries b hp r Rr)as(c&Cc&Dc&Le).
exists tx,(Yo r),c;split;[exact Ts|split;[exact Sr|split;[split;[exact Dc|exact Cc]|exact Le]]].
Qed.
Theorem YkvR input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YkMx start lower ->forall sys inc(b:S),reached QG.entry_call start Yae sys ->reached Yae sys YaY inc ->reached YaY inc Ybb b ->Yj b=Yj inc ->lower+1<=clock inc ->accounts_at b.
Proof.
intros D start Scans sys inc b Root Route Build Frame Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Scans sys inc Root Route Time)as(out&bo&arr&pl&rows&n&bs&cell&Origins&State&Selected&Work).
pose proof(proj1 Origins)as Places.
destruct(YAq start inc(proj1 M) (reached_trans _ _ _ _ _ _ Root Route))as(o&Init&To).
destruct(YJ4 out start sys o inc b bo arr pl rows n bs cell M(Yaa _ _ _ D)Root State Places Init Route Selected(YjXY out sys inc b bs pl rows n bo arr Frame Work))as(tx&log&buf&cell0&dir&floor&stop&msg&fence&first&tailfin&prev&v&initialX&hp0&registry&oldRegions&private&Inner&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Input).
exact(owned_accounts b _ _ _ _ _ _(proj1(proj1 Input))).
Qed.
Lemma accounts_clock {F}(c:N)(b:state 64 F):accounts_at(Ycw c b) ->accounts_at b.
Proof. exact(fun H=>H). Qed.
Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
Theorem YkvS:covered_starts(fun _ _ s0 k=>forall sys inc(b:S),reached QG.entry_call(set_clock k s0)Yae sys ->reached Yae sys YaY inc ->reached YaY inc Ybb b ->Yj b=Yj inc ->accounts_at b).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 1 _ Ycn)(Yi9 1 _ Yei)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys inc b Root Route Build Frame.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock(k+1)s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
pose proof(YkMz input ctxt s0(k+1)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
exact(accounts_clock 1 b(YkvR input ctxt s0(k+1)0 D Scans(Ycw 1 sys)(Ycw 1 inc)(Ycw 1 b) (Yg3 1 _ _ _ _ Root) (Yg3 1 _ _ _ _ Route) (Yg3 1 _ _ _ _ Build)Frame(N.le_add_l _ _))).
Qed.
End Facts.
End QdPz.
Module QdQ0.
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
Import QT QN QbM.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem.
Import QJ QY QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN QNZ Qcg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q8E QdPw.
Import HostMemory.
Import Qcl Qcn Qfl IRBackCapBuilderShift QcR Qej QhT.
Import Qab Qcl Qcn QcR Quc Qak Qaf QCZ QdPx QdPy QdPz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Lemma accounts_frame {F}(b s:state 64 F):Yj s=Yj b ->accounts_at b ->accounts_at s.
Proof. intros E H;change(accounts_at(Yj s));rewrite E;exact H. Qed.
Definition YkvT:N:=200000000000000000000.
Definition YkvU:N:=Eval vm_compute in YRn(tail_joint YkgU).
Lemma YkvV:YRn(tail_joint YkgU)=YkvU.
Proof. vm_cast_no_check(eq_refl YkvU). Qed.
Example builder_floor:floor_ok YhQ=true.
Proof. vm_compute;reflexivity. Qed.
Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
Theorem YkvW:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yae sys ->Ybt YkvT Yae sys(Yh guestFn_update_builder_from_tx)YkvU).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ycn(Yab _ _(YkvS Ycn Yei) (Yab _ _(YkvQ Ycn Yei)YkgV)))).
intros input ctxt s0 k(Facts&Accounts&Joint&Rate)sys Root s At Ms Hs.
change(reached Yae sys YhQ s)in At;change(YdR YkvT s YhQ YkvU).
unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct(builder_origin sys s(YN _ _(proj1 M)_ _ Root)At)as(inc&b&Seen&Build&Fb&Fs).
apply(YGH storage_rate);[vm_compute;discriminate|exact builder_floor|exact Ms|exact Hs|].
rewrite<-YkvV;apply builder_paid;[exact Ms|exact(accounts_frame b s Fs(Accounts sys inc b Root Seen Build Fb))|].
intros z Rz Mz Hz;apply YkvE;[exact Mz|exact Hz|exact(Joint sys z Root(reached_trans _ _ _ _ _ _ At Rz))|].
exact(YlS _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Root At)Rz)Rate).
Qed.
End Facts.
End QdQ0.
Module QdQ1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QJ QY Qaf Qav Qbd QbU Qcv QeN QaW Qab Qu5 Q3l Q7s QdLF QdJD QdPQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Example sys_seed_cut:forallb(cut_entry Y4B YksA YksB)(functions guestAst)=true/\ YfA Y4B YksA YksB sys_body=true/\ YfA Y4B YksA YksB merge_program=false/\ Ye1 Y4B sys_body=[Yec;Yec].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example sys_seed_tail:exists q,Yec=Seq YaY q/\excludes_site YksA YksB q=true.
Proof. eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Example then_mark_unseeded:YksA Yec=false.
Proof. reflexivity. Qed.
Local Opaque merge_program excludes_site Yec.
Lemma YkvX {F}(inc s:state 64 F):code inc=Yi ->reached YaY inc merge_program s ->exists b final,reached YaY inc Ybb b/\ Yj b=Yj inc/\evaluate(Ybb,b)=(None,final) /\ reached YaY inc merge_program s/\Yj s=Yj final/\clock s<=clock final.
Proof.
intros Ci Path;destruct seed_site_marks as(_&N1&N2).
destruct(YIo _ _ _ _ _ Path)as[(E&_)|(body&ls&rt& (vs&A&L&Tick) &In2)].
{ change(merge_program=YaY)in E;rewrite<-E in N1;rewrite merge_marked in N1;discriminate N1. }
assert(E1:body=Yh guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in*.
assert(Cb:code b=Yi)by exact Ci.
assert(Enter:reached YaY inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,incorporation_body_exact in In2,Enter.
assert(Build:reached YaY inc Ybb b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E&_)|[In3|(t&Et&Later)]].
{ exfalso;pose proof merge_marked as Bad1;rewrite E in Bad1;vm_compute in Bad1;discriminate Bad1. }
{ exfalso;pose proof(YaR _ _(proj1 builder_unmarked)_ b _ s Cb(proj2 builder_unmarked)In3)as Bad1;rewrite merge_marked in Bad1;discriminate Bad1. }
assert(Ct:code t=Yi)by exact(none_code _ _ _ Cb Et).
pose proof(reached_child _ _ _ _ _ _ Enter(seq_right_run _ _ _ _ Et))as Go.
destruct(seq_head _ _ _ _ _ Later)as[(E&_)|[In4|(y&Ey&Last)]].
{ exfalso;pose proof merge_marked as Bad1;rewrite E in Bad1;vm_compute in Bad1;discriminate Bad1. }
2:{ exfalso;pose proof(YaR _ _(proj1 seed_scope)_ y _ s(none_code _ _ _ Ct Ey) (proj2 seed_scope)Last)as Bad1;rewrite merge_marked in Bad1;discriminate Bad1. }
pose proof(reached_child _ _ _ _ _ _ Go(seq_left_run _ _ _))as AtMerge.
pose proof(reached_trans _ _ _ _ _ _ AtMerge In4)as Whole.
destruct(YIo _ _ _ _ _ In4)as[(E&_)|(body2&ls2&rt2& (vs2&A2&L2&Tick2) &In5)].
{ exfalso;change(merge_program=YbgB)in E;rewrite<-E in N2;rewrite merge_marked in N2;discriminate N2. }
assert(E2:body2=merge_program).
{ unfold lookup_code in L2;rewrite Ct,merge_root_decl in L2;destruct(_&&_)%bool in L2;[injection L2 as<- _ _;reflexivity|discriminate L2]. }
subst body2.
assert(s=set_locals ls2(dec_clock t))as Es.
{ exact(YksC(set_locals ls2(dec_clock t))s Ct In5). }
exists b,t;split;[exact Build|split;[reflexivity|split;[exact Et|split;[exact Whole|]]]].
rewrite Es;split;[reflexivity|change(clock t-1<=clock t);lia].
Qed.
Theorem YkvY {F}(sys s:state 64 F):code sys=Yi ->reached sys_body sys merge_program s ->exists inc b final,reached sys_body sys Yec inc/\reached YaY inc Ybb b/\ Yj b=Yj inc/\evaluate(Ybb,b)=(None,final) /\ reached YaY inc merge_program s/\Yj s=Yj final/\clock s<=clock final.
Proof.
intros C R;destruct sys_seed_cut as(Closed&Root&Bad&Only).
destruct(Yfu _ _ _ Closed _ _ _ _ C Root Bad R)as(p&inc&Mark&Seen&Path).
pose proof(Yc7 _ _ _ _ _ C Seen Mark)as In1;rewrite Only in In1;assert(p=Yec)as ->by(destruct In1 as[<-|[<-|[]]];reflexivity).
pose proof(YN _ _ C _ _ Seen)as Ci.
destruct sys_seed_tail as(q&Eq&Xq).
rewrite Eq in Path at 1;destruct(seq_head _ _ _ _ _ Path)as[(E&_)|[In1b|(t&Et&Later)]].
{ exfalso;pose proof merge_marked as Bad1;rewrite E,<-Eq,then_mark_unseeded in Bad1;discriminate Bad1. }
2:{ exfalso;assert(Ct:code t=Yi)by exact(YN _ _ Ci _ _(reached_child _ _ _ _ _ _(reached_root(Seq YaY Skip)inc)(seq_right_run _ _ _ _ Et))).
pose proof(YaR _ _(proj1 seed_scope)_ t _ s Ct Xq Later)as Bad1;rewrite merge_marked in Bad1;discriminate Bad1. }
destruct(YkvX inc s Ci In1b)as(b&final&A);exists inc,b,final;exact(conj Seen A).
Qed.
End QdQ1.
Module QdQ2.
Import Classical.
Import Ast HostMemory.
Import QvG QvP Q3p Q38 QY6 QIB Q0x Q2Y Q4k QCB QDX Q37 QJs QkM Q26 QTg Qnu Q5J ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q4y Q3F QkY QZ9 Q47 QZ2 Q48 Q5e QVz Q6d QBb Qxs QBc Q5W Q51 QFu Q5V Q2F Q5s QXz QJ3.
Import Q6r Q6G Q5R Q4z QGI QAi QRa QTV QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH.
Import SourceSemantics.
Import finite_map.
Import QZ7 Q6R Q8B QYL QaBh QaYI Qasc Q53 Qa0Z QZH Qa0x QasV QpE Qaa1 QaYF QaoR.
Import words alignment.
Import QciB Qcj4 Q8k Qcj5 QcjD Q9P Qcnt Qcnu.
Import Base.
Import Qb8U QVC Qc40 Qchz Qcqg QaiF Q9v Qazy Qazz Q5r QgI QtU QQf Qb1F QcYc QcYd QZg Qcoi QNI Qceo Qcep Qq1 QqG Q6T Qcfd Qcfc Qcfb QcfT QcY3 Qcfg Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd Q8h Qcfk Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl QcWv Q60 QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QcYI QcYv Q7R QcZT QYX QcYH Qwz QbES QbBM QbBJ QbBL Q8R QbR5 QQi QZE Q8x QbBr QbBs QbBu QbBz QVF QbR0 QbR1 QbR2 QbR3 QbR4 QPT QAa Q4J Qot Q17 Q0u QHK QyN Q8y QdH QoT Qpy QMs QKr QCO Qsx Qhj Qem QSF Qf0 QmZ MessageFields QG2 QHj QR7 QV0 QBh QXc Qar1 QIY Q4G QAw Qww QP5 QEx QwK Q8G QA1 QbOs Qbgz Qbse Qbst QE1 QbRq Q5Q QUa QXY Qwa QOD QzZ QfF QUk Qr7 QcZW Qbsv Qbsg Qbh0 Q9a QbjE QbS4 QPW Q9o QoL Qbsu Qbsh QcX0 Qbh1 QcQv Q9b Q7X QhV QpI QyS Qb5y Q9X Q9y Qb5z Qb60 Qgk Qjc Q2V.
Import QRp QUo Qlc RunInvCont QLM QhA QH5 QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ QBf LowCells QKU QLq QMj QLA QFD QEC QMa QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QtT QOF QNV QOp QOL QxR QeQ QBR QFE QKJ QLB QEr RmdEffect ShaEffect QPe QJ7 QOR QDq QJf Qke Qkm Qwr QD2 QME QC5 QwW Qmz FirstDirectRows QnC Qhl QEH QTA QjJ QRY QSu QcK Qdx Qby QbM Qum QF4 SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qq3 CoreSites3 Qs9 Qk2 Qf9 QJ0 LinDom LinRel QFt QP2 SiteTracker QbRO QRk QhD Q7l QbRy QPP QQh Qow Quj QbX QCu QtL Qkz QVW QF7 Qadj QeG Qqb QaMp QAJ QCJ QzL QbLt QcZX Qup Qap Qvj Qgp Q2X QAv Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng Qpd Qiq Qkh QfW Qfp Ql5 QfY QoP Qjv BBPc BBJump BBSwap Qee Qj5 Qgr Qsm Qgs QoX QmN QS7 QtW QcoA QcoB QrQ QcoD QcoE Qdv FrameIterationWork Qa3 QaP Qqt QhK Qn6 QqK Qi4 QpX Qo7 Qoz Qpn QgQ Qbu Qa2 QAZ Qrs Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs QrG Qoo Qlp Qol BBCopy QoF QqC Qn8 QgZ Qbp QnK Qoi QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 Qyp Q2M Q3L QfI Qjx QcG Q4Z Q7Y.
Import ffi.
Import GasLimit.
Import Submission.
Import Relations.
Import alist.
Import option.
Import ZArith.
Import SourceAllocation Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qc3z QSB QJc QqO QuY QcII QXX QcIL QcIP Q6K Qc3y QkV Qh5 QbL Q5d QUh Qcpk Qcpl QYj QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal Qbw QgW QaX QhI Qb8 QgT QfS Qbe QCf QiF Qnj Qha QgV Qkb QiP Qek Qcd QKL QXL QX6 QYm QM4 QYB QYO QbY QaI Qlf QaQ Qcb QED QiN QqB Qt5 QNq QWZ QYJ QUL QPq QWm Q0D Q0M Qyj Qqh QQb Qchn QJK QaH Qyo QKn Qcpr QXq QPz QcqK Qsj Q7r QcvS Qctd QcI4 QcJ QC6 Q5P QcvM Q1J.
Import panProps.
Import QBZ QWk QmO QEc QWc QmH QlO QVm QUK QV2 QcC QJ9 QVt QWD Q7m QTJ Q2B Q2O QdO QciA Qcj6 Qcng Qac Qcnr Q3k QcjB Qcj9 QR3 Qcns QVQ Q2N QlT Q4x Qti Qq5 Q9B QcP Qaa Q0C Qa9 QaR QaD QcD Qb9 Qb5 Qev Qas QeN QT QU Qb3 Qan QH9 QzC Qba Qc1 Qai QJ Qab QpH QqH QBj QGa QQj QBs QN Qau Qat QG Qaz QAW QfA QbU Qae Q69 Qaf QY Qah QQ QlC QaT QDm QeF QM1 QtP Qla QPv QUQ QKs QTs Qcnv.
Import Qcnw QY9 Qco0 Qcnc Qc6C Qgo Qcnd Qcnf Qaw Qd0o Qd0p Qd0s QUM QTO QcvZ Qhv Qcqh Qq2 QcvU.
Import QI9.OpusSystemCutRun.
Import QI9.OpusSystemCutLate.
Import QI9.OpusSystemCutExtTarget.
Import QI9.OpusSystemCutEntry.
Import Qqc Qp7 Qp6 Qp5 QhO Q2B Q2O QciB QciD Q6T QaT QciE QaP Q5S QaR QgQ Qek Qbp QlC QciI QciJ Qcfd Qcfc QcfT Qac QcP QBs QeN Qti Q2N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import QcC QQf Q3L QciK Q2M QaD QcD Qb5 Qev Qas QT QU Qdv Qcb Qaw Qb3 Qan Qaa Qa3 Qah QaI QzC Qyo Qcd QQ QbF QaH Qba Qc1 QSq Qai Qaf QJ Qab QeF Qcid Qcim QM1 QC6 QGa QDm QcJ Qi4 Qjx QcG QbL QfF QY QN Qau Qat QG Qa2 Qaz Qt5 QfA QcI4 QbU Qcnv QY9 Q7r QcjD QTJ Q3k QpH QcjL QcjR QcjS Qc9j QcjW QcjM QcjP QcjJ QtP Q9P Qla QlT QBj Qae Qcjd Qcjc QR3 Qyp Qgo QmO QKs Qq5 Q7a Qcnt Qcnu Qcpt Qcpu Qcpv QctW Qcta Qctb QaX Qb9 Qb8 Qbw Qb6T Qcja Qctc Qctd QcvT QcvS Qco3 Qcpr QKn Qd0s QcvU.
Import QI9.OpusSystemCutRun.
Import QI9.OpusSystemCutLate.
Import QI9.OpusSystemCutBind.
Import Qd1b.OpusSystemCutAreaPublication.
Import Qd1c.OpusSystemCutLaterReady.
Import Qd1d.OpusSystemCutHistoryDriverTables.
Import Qd1d.OpusSystemCutHistoryLaunchHeap.
Import QaX.
Import panLang.
Import Qc41 QfS.
Import Qd1d.OpusSystemCutFirstScan.
Import Qd1d.OpusSystemCutFirstSeed.
Import Qd1d.OpusSystemCutFirstMark.
Import QI9.OpusSystemCutLater.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdJ8.
Local Definition scratchStart:N:=2952790016.
Theorem YkvZ input ctxt s0 k beacon sys fin high bs pl rows n bo arr cell ret lo0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in reached QG.entry_call start YaM beacon ->Ya beacon(strlit "pl")pl ->reached YaM beacon(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start high ->YB QG.entry_call start high ->lower<=clock fin ->Ykk(Yh guestFn_process_unchecked_system_transaction)sys ret fin ->YbR sys bo arr pl rows n bs cell ->YdM start sys bs arr ->w2n bs+80<=w2n(YE bs) ->w2n cell+8<=w2n bs ->Yzl sys ->YbI start high ->YcB sys bs ->Yin sys(Yc0(YhD sys)) -> (forall w q,Yay sys w q ->forall c l,YV q c l ->w2n c+l<=w2n bs) ->YsL sys bs ->sourceBase<=w2n lo0 -> (forall key,FLOOKUP(globals sys)Ybm=Some(ValWord key) ->initialized_builder_tables sys lo0 key builder_rows) ->exists en,reached body sys Yec en/\Qc40.YvI en bs.
Proof.
intros D start lower Beacon Pl Hist U0 P0 Cut Run Prior Cache KeyLo Cell Miss Seeds SysLinks AreaEntry LowCache InitBlock LoLow Slab0.
assert(BufOrder:forall key,FLOOKUP(globals sys)Ybm=Some(ValWord key) ->forall w q,Yay sys w q ->YhB bs key q).
{ intros key _ w q Live c l Seg;left;exact(LowCache w q Live c l Seg). }
assert(SysTime:high+1<=clock sys)by exact(N.le_trans _ _ _ Cut ltac:(let H:=fresh in first[pose proof(evaluate_clock _ _ _ _ Run)as H|pose proof(Yv1 _ _ _ _ Run)as H];exact H)).
assert(Map0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
assert(BeaconTime:high<=clock beacon)by(pose proof(Yas _ _ _ _ Hist);lia).
pose proof(YxD input ctxt s0 k beacon high pl D U0 P0 Beacon BeaconTime Pl)as Digit.
assert(ToOut:exists out,reached QG.entry_call start Yaq out/\Ya out(strlit "pl")pl/\ reached Yaq out(Yh guestFn_process_unchecked_system_transaction)sys).
{ destruct beacon_payload_route as(Route&Slot).
destruct(YeX _ _ _ _ start beacon Route(proj1 Map0)Beacon)as(o&Visit&Path).
exists o;split;[exact Visit|split].
- pose proof(YJo _ _ _ _ _ _ _ Route Slot(proj1(path_mapped _ _ _ _ Map0 Visit))Path)as Keep.
unfold Ya in*;rewrite<-Keep;exact Pl.
- exact(reached_trans _ _ _ _ _ _(YdD _ _ _ _ _ Path)Hist). }
destruct ToOut as(out&Out&PLName&To).
destruct(Ymg input ctxt s0 k beacon high D U0 P0 BeaconTime Beacon)as(pl0&_&_&_&_&Nib&Sponge&Pl0&_).
unfold Ya in Pl,Pl0;rewrite Pl in Pl0;injection Pl0 as<-.
pose proof(reached_trans _ _ _ _ _ _ Out To)as Root.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
destruct(YCe start sys bs arr Map(Qaw.Yaa _ _ _ D)Root Cache)as(v&prev&OldCache).
destruct(Ycd _ _ _ U0 P0)as(U&P).
assert(SpongeBs:w2n YG<=w2n bs).
{ pose proof Prior as((_&_&PlBound&_) &_);lia. }
destruct(Yjcy input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret D Out To U P Cut Run Prior Cell Cache KeyLo SpongeBs Miss)as(after&launch&launched&child&head&before&mark&reservation&tx&log&buf&dir&floor&msg&fence&first&stop&Log&Tail&Msg&At&Call&Active&Quiet&Group&Head&Seen&Output&Inc&Geometry&Room&Size&Tables&Catalog& (WarmHead&Reg) &Stack&Empty&Link&Recipient&Links& (ready&AtReady&HeadRows&HeadKeep&Advance)).
set(bytes:=w2n stop-w2n reservation).
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop)in*.
pose proof Group as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
pose proof(Yjcz input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch tx D Out To U P Cut Run Prior Cell Tail At Ts)as HP.
assert(Limit:forall h,Yn sys h ->w2n h<=w2n tx).
{ intros h H;unfold Yn in HP,H;rewrite HP in H;injection H as<-;lia. }
destruct(Yjcl input ctxt s0 k beacon out sys fin lower bs pl rows n bo arr cell ret after ready D Beacon Pl SysLinks Out To U P Cut Run Prior Cell Tail AtReady)as(ReadyLinks&PreparedRows).
destruct(PreparedRows tx HP)as(Seed&PreTargets).
pose proof(Ych sys ready head bs tx Seed HeadRows)as SeedRows.
assert(BsFloor:88<=w2n bs)by(pose proof(proj1 Prior)as(_&L1&L2&_);lia).
assert(HeadTargets:forall q,target_clear sys bs tx arr q ->Ycf(YV q)sys head).
{ intros q Clear b len x Seg Inside.
destruct(proj1 Clear b len Seg)as(L&Size0&End0).
exact(eq_trans(HeadKeep b len x ltac:(lia)Size0 End0 Inside)(PreTargets q Clear b len x Seg Inside)). }
pose proof(Advance ReadyLinks)as Caller.
assert(Area:owns(n2w 88:word 64)(w2n bs+80-88)).
{ left;left;left;do 5 right;split;reflexivity. }
assert(Fit:w2n msg+40<=scratchStart).
{ pose proof Group as(hp&os&fs&ws&_&_&Cap&_&_&_&Sz&Top&_).
change(w2n hp<=scratchStart)in Cap;lia. }
destruct(YVR head bs msg owns Link Recipient Fit Area)as(Query&Initial&Target).
clear Fit.
pose proof(conj(conj Reg Caller)Stack)as Init.
assert(Own:owns reservation bytes)by exact(or_intror(conj eq_refl eq_refl)).
assert(Sub:forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)by(intros x len H;now left).
assert(KeyDir:w2n(YE bs)+52<=w2n dir).
{ pose proof Catalog as(_&_&_&_&_&_&_& (Low&_) &_).
destruct Geometry;lia. }
assert(ArrDir:w2n arr+128<=w2n dir).
{ pose proof Catalog as(_&_&_&_&_&_&_& (Low&_) &_).
destruct Geometry;lia. }
pose proof Geometry as Geo.
destruct Geometry as[BufKey[Lo BoundTx]KeyBound BufStart Align BufEnd CatalogFloor].
pose proof Prior as((Bs&_&PL&_) & (idx&h&key&j&block&tab&_&Sk&J&Cap&_&KeyEnd&LogEnd&BoArr&_) &_).
destruct(Ym5 input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Addr).
rewrite Bs in Bs0;injection Bs0 as<-;rewrite Addr in Sk;injection Sk as<-.
rewrite Log in J;injection J as<-.
assert(Journal:forall x,reached driver head Yce x ->YbC x log).
{ intros x Visit.
pose proof(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Head Visit))))as Path.
destruct(YM3 start out x sys _ _(proj1 Map)Out Path To)as(Name&Capacity).
unfold YbC;rewrite Name,Capacity;exact(conj Log Cap). }
pose proof Catalog as(_&_&_&_& (_&Name&_) &_).
destruct(YXj input ctxt s0 k beacon sys high driver head dir buf D Beacon Hist Root ltac:(lia)U0 P0(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At Head))Name BufKey)as(DirBuf&IndexBound).
assert(OldIndex:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->w2n dir<=w2n(Yo ix) /\Yau(YV ix)prev).
{ intros hp ix Ptr Ix I;pose proof(IndexBound _ Ix)as(Bd&_);split;[lia|].
intros b len c count Seg CacheSeg.
pose proof(YtX sys hp ix b len(YaQ sys hp ix I)Seg)as Above.
destruct(BufOrder buf BufKey v prev OldCache c count CacheSeg)as[LowPiece|HighPiece].
- right;lia.
- pose proof(LowCache v prev OldCache c count CacheSeg);lia. }
assert(Before:w2n bs+80<=w2n log)by lia.
assert(Arr:w2n arr+128<=w2n tx)by lia.
assert(Low:w2n pl<=w2n bs)by lia.
assert(BO:w2n(YE bs)+52<=w2n bo)by lia.
assert(KB:FLOOKUP(globals before)Ybm=Some(ValWord buf)).
{ rewrite(YNy sys before _(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ Root)Seen);exact BufKey. }
pose proof Cache as(_&_&_&_& (_&_&_&nib&K&_) &_).
assert(Nibble:FLOOKUP(globals before)YaF=Some(ValWord nib)).
{ rewrite(YiY input ctxt s0 k out before _ D Out(reached_trans _ _ _ _ _ _ To Seen));exact K. }
pose proof(Nib nib K)as N0.
set(lo:=N.max(w2n nib+64)(w2n YG)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
set(region:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop).
assert(Words:forall a,Yf6 pl bo a ->Yew region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(YvX bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p&len&R&W).
assert(Cover:exists p len,region p len/\YD p len a)by(exists p,len;split;[left;left;left;exact R|exact W]).
unfold lo;change(w2n YG)with 2701132496 in*.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold Yew;rewrite Yq by lia;repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
set(protected:=Yyo sys bs tx arr owns).
pose proof(YSe sys head bs tx arr msg fence first owns ltac:(lia)SeedRows Caller WarmHead Tables)as FullGroup.
pose proof(conj(conj(conj(Yzj head bs tx msg fence first protected FullGroup) (proj2 Reg))Caller)Stack)as FullInit.
assert(Extend:forall q,Ycg 20 owns q ->Ycg 20 protected q).
{ intros q(FitQ&R);split;[exact FitQ|intros a X].
destruct(R a X)as(b&len&O&InCell);exists b,len;exact(conj(or_introl O)InCell). }
assert(FullTarget:Yny protected head).
{ intros ev Act;destruct(Target ev Act)as(pm&tgt&Size0&L1&L2&Q).
exists pm,tgt;exact(conj Size0(conj L1(conj L2(Extend tgt Q)))). }
assert(Driver:reached QG.entry_call start driver head).
{ exact(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At Head))). }
pose proof(path_mapped _ _ _ _ Map Driver)as MappedHead.
assert(JBounds:YbW bs tx log bo arr floor)by exact(conj Before(conj LogEnd(conj BoArr(conj Arr CatalogFloor)))).
destruct(Yjcc input ctxt s0 k out sys fin high bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first protected cell dir reservation stop before floor D Out To U0 P0 Cut Run Prior Cache BufStart BufEnd BufKey Lo Tail Msg Log At Call Active Quiet Group Head Cell Before Arr CatalogFloor Seeds Digit Nib Sponge Low(fun b len R=>or_introl(Sub b len R))Journal(fun q Eq=>Extend q(Query q Eq))Initial Links Empty FullInit(or_introl Own)Room FullTarget AreaEntry BufOrder(fun q Clear c len Seg=>or_intror(ex_intro _ q(conj Clear Seg))) (fun wide IncWide LiveWide ReadWide=>YDX bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide start head high MappedHead(YDZ bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide input ctxt s0 k head high stop D Map Driver eq_refl(fun b len R=>IncWide b len(or_introl R))Room JBounds Journal(YDY bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide input ctxt s0 k head high D Map Driver U0 P0(YDW bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide input ctxt s0 k head high stop D(ex_intro _ out(conj Out(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At Head)))))U0 P0 Nib Sponge Low JBounds eq_refl Room(fun b len R=>IncWide b len(or_introl R)) (YW5 head msg owns wide Query(fun b len R=>IncWide b len(or_introl R)))))))KeyEnd Seen Output Size)as(tailfin&x&TailRun&PrefixX&OnX&TimeX&PastX&_&_& (PassX&RootRows& (OldSegment&TxFields) &LiveX&PriorLoop) &Entry&Bands&Move&Fit&Source&Published&Iterator&FinishWarm&PacketBefore&Layout&Limits&AtArea&BuilderBound).
pose proof Group as(_&_&_&_&_&_&_&_&Tx&Fence&_).
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yaa _ _ _ D).
assert(Min:sourceBase<=w2n YG)by(vm_compute;discriminate).
assert(Ord:Yaj bs tx)by(unfold Yaj;lia).
pose proof(Ych sys head tailfin bs tx SeedRows RootRows)as DriverRows.
pose proof(YirZ tailfin before bs pl rows n bo arr tx log buf msg fence first reservation stop Source Room Size)as Pub.
assert(ThroughWords:YvY sys sys before bs tx arr).
{ intros q Clear c len Seg LowC a Inside.
destruct(proj1 Clear c len Seg)as(Early&SizeC&EndC).
refine(eq_trans _(eq_trans(OldSegment c len a ltac:(lia)SizeC EndC Inside) (eq_trans(PriorLoop q Clear c len Seg LowC a Inside)(HeadTargets q Clear c len a Seg Inside)))).
destruct Source as(_&_&_&Write&_).
apply Write;intros i Off Alias;subst a;unfold YD in Inside.
rewrite Yq in Inside by(pose proof(w2n_lt stop);lia);lia. }
pose proof FinishWarm as WarmBefore.
assert(BaseBs:sourceBase<=w2n bs)by lia.
pose proof(YN _ _(proj1 Map)_ _ Root)as CodeSys.
pose proof(Ych sys tailfin before bs tx DriverRows Pub)as Whole.
destruct(Yjd4 sys bs BaseBs InitBlock)as(old0&Rows0&Ready0).
destruct(YhSH sys bs arr BaseBs InitBlock)as(Based0&tab0& (Slot0&Zero0&_)).
assert(OuterEmpty:Qc40.YvI before bs).
{ refine(Yjd5 sys before bs tx _ old0 Rows0 Ready0 Whole _).
intros bw Cw;rewrite Slot0 in Cw;injection Cw as<-;exact Zero0. }
exists before;exact(conj Seen OuterEmpty).
Qed.
End QdQ2.
Module QdQ3.
Import Classical.
Import Ast HostMemory.
Import QvG QvP Q3p Q38 QY6 QIB Q0x Q2Y Q4k QCB QDX Q37 QJs QkM Q26 QTg Qnu Q5J ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q4y Q3F QkY Q5e QVz Q6d QBb Qxs QBc Q5W Q51 QFu Q5V Q2F Q5s QXz QJ3.
Import Q6r Q6G Q5R Q4z QGI QAi QRa QTV QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH.
Import SourceSemantics.
Import finite_map.
Import QZ7 Q6R Q8B QYL QaBh QaYI Qasc Q53 Qa0Z QZH Qa0x QasV QpE Qaa1 QaYF QaoR.
Import words alignment.
Import QciB Qcj4 Q8k Qcj5 QcjD Qcnt Qcnu.
Import Base.
Import Qb8U QVC Qc40 Qchz Qcqg QaiF Q9v Qazy Qazz Q5r QgI QtU QQf Qb1F QcYc QcYd QZg Qcoi QNI QLd QO9 Qb1E Qceo Qcep Qq1 QqG Q6T Qcfd Qcfc Qcfb QcfT QcY3 Qcfg Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd Q8h Qcfk Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl QcWv Q60 QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QcYI QcYv Q7R QcZT QYX QcYH Qwz QbES QbBM QbBJ QbBL Q8R QbR5 QQi QZE Q8x QbBr QbBs QbBu QbBz QVF QbR0 QbR1 QbR2 QbR3 QbR4 QPT QAa Q4J Q17 Q0u QHK QyN Q8y QdH QoT Qpy QMs QKr QCO Qsx Qhj Qem QSF Qf0 QmZ MessageFields QG2 QHj QR7 QV0 QBh QXc Qar1 QIY Q4G QAw Qww QP5 QEx QwK Q8G QA1 QbOs Qbgz Qbse Qbst QE1 QbRq Q5Q QUa QXY Qwa QOD QzZ QfF QUk Qr7 QcZW Qbsv Qbsg Qbh0 Q9a QbjE QbS4 QPW Q9o QoL Qbsu Qbsh QcX0 Qbh1 QcQv Q9b Q7X QhV QpI QyS Qb5y Q9X Q9y Qb5z Qb60 Qgk Qjc Q2V.
Import QRp QUo Qlc RunInvCont QLM QhA QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ QBf LowCells QKU QLq QMj QLA QvW QFD QEC QMa QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QnI QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QtV QtT QOF QNV QOp QOL QxR QeQ QBR QFE QKJ QLB QEr RmdEffect ShaEffect QPe QJ7 QOR QDq QJf Qke Qkm Qwr QD2 QME QC5 QwW Qmz FirstDirectRows QnC Qhl QEH QTA QjJ QRY QSu QcK Qdx Qby QbM Qum QF4 SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qq3 CoreSites3 Qs9 Qk2 QJ0 LinDom LinRel QFt QP2 SiteTracker QbRO QRk QhD Q7l QbRy QPP QQh Qow Quj QbX QCu QtL Qkz QVW QF7 Qadj QeG Qqb QaMp QAJ QCJ QzL QbLt QcZX Qup Qap Qvj Qgp Q2X QAv Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng Qpd Qiq Qkh QfW Qfp Ql5 QfY QoP Qjv BBPc BBJump BBSwap Qee Qj5 Qgr Qsm Qgs QoX QmN QS7 QcoA QcoB QrQ QcoD QcoE FrameIterationWork Qa3 QaP Qqt QhK Qn6 QqK Qi4 QpX Qo7 Qoz Qpn QgQ Qbu Qa2 QAZ Qrs Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs QrG Qoo Qlp Qol BBCopy QoF QqC Qn8 QgZ Qbp QnK Qoi QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 Qyp QfI QcG QLe Q4Z Q7Y.
Import ffi.
Import GasLimit.
Import Submission.
Import Relations.
Import alist.
Import option.
Import ZArith.
Import SourceAllocation Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qc3z QSB QJc QqO QuY QcII QXX QcIL QcIP Q6K Qc3y QkV Qh5 Q5d QUh QTY Q5m Qcpk Qcpl QYj QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QgW Qhy QaX Qdf QhI QgP Qb8 QgT Qgg QfS Qbe QCf QiF Qnj Qha QgV Qkb QiP QKL QXL QX6 QYm QM4 QYB QYO QbY QaI QaQ Qcb QED QiN Qt5 QNq QWZ QYJ QUL QPq QWm Q0D Q0M Qyj Qqh QQb Qchn QJK QaH QKn Qcpr QXq QPz QcqK Qsj Q7r QcvS Qctd QcI4 QcJ QC6 Q5P QcvM Q1J.
Import panProps.
Import QBZ QWk QmO QEc QWc QmH QlO QVm QUK QV2 QcC QJ9 QVt QcF QWD Q7m QTJ Q2B Q2O QdO QciA Qcj6 Qcng Qac Qcnr Q3k QcjB Qcj9 QR3 Qcns QVQ Q2N QlT Q4x Qti Qq5 Q9B Q0C Qa9 QcD Qb9 Qev Qas QeN QT QU QH9 Qai QJ Qab QpH QqH QBj QGa QQj QBs QN Qat QG Qaz QAW QfA QbU Q69 Qag Qah QQ QZ QaT QDm QeF QM1 QtP QPv QUQ QKs QTs Qcnv.
Import Qcnw QY9 Qco0 Qcnc Qc6C Qcnd Qcnf Qaw Qd0o Qd0p Qd0s QUM Q4c Q5j QTO QcvZ Qhv Qcqh Qq2 QkP QcvU.
Import QI9.OpusSystemCutRun.
Import QI9.OpusSystemCutLate.
Import QI9.OpusSystemCutExtTarget.
Import QI9.OpusSystemCutEntry.
Import Qqc Qp7 Qp6 Qp5 QhO Q2B Q2O QciB QciD Q6T QaT QciE QaP Q5S QgQ Qbp QciI Qcfd Qcfc QcfT Qac QBs QZ QeN Qti Q2N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import QcC QQf QciK QcD Qev Qas QT QU Qcb Qaw Qa3 Qah QaI QQ QbF QaH Qai QJ Qab QeF Qcid Qcim QM1 QC6 QGa QDm QcJ Qi4 QcG QfF QN Qat QG Qa2 Qaz Q5j Qt5 QfA QcI4 QbU QkP Qcnv QY9 Q7r Q4c QcjD QTJ Q3k QpH QcjL QcjR QcjS Qc9j QcjW QcjM QcjP QcjJ QtP QlT QBj Qcjd Qcjc QR3 Qyp QmO QKs Qq5 Q7a Qcnt Qcnu Qcpt Qcpu Qcpv QctW Qcta Qctb QaX Qb9 Qb8 Qcja Qctc Qctd QcvT QcvS Qco3 Qcpr QKn Qd0s QcvU.
Import QI9.OpusSystemCutRun.
Import QI9.OpusSystemCutLate.
Import QI9.OpusSystemCutBind.
Import Qd1b.OpusSystemCutAreaPublication.
Import Qd1c.OpusSystemCutLaterReady.
Import Qd1d.OpusSystemCutHistoryDriverTables.
Import Qd1d.OpusSystemCutHistoryLaunchHeap.
Import QaX.
Import panLang.
Import QfS Qb8X.
Import Qd1d.OpusSystemCutFirstScan.
Import Qd1d.OpusSystemCutFirstSeed.
Import Qd1d.OpusSystemCutFirstMark.
Import QI9.OpusSystemCutLater.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qd0s QdJ8 QdJ9 QdJA QdQ2.
  Lemma Ykva input ctxt s0 k lower inc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbI start(lower+1) ->Yfe start(lower+1+1) ->lower+1+1<=clock inc ->YjaR start inc ->exists sys out packet bs pl rows n bo arr,reached QG.entry_call start Yaq out/\reached Yaq out body sys/\ reached body sys Yec inc/\Qd0s.YjXf start sys out inc inc packet bs pl rows n bo arr.
Proof.
intros D start U P Seeds Txs Time(b&first&sys&Rb&First&After&Rs&Seen).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
pose proof(Yas _ _ _ _ Seen)as Down.
destruct(cut_raised start(lower+1)U P)as(U2&P2).
assert(Late:Ykk body sys(ValWord(n2w 0))inc)by(right;split;[vm_compute;reflexivity|exact Seen]).
assert(Target:exists target,Ya sys(strlit "target")target)by exact(YjaP sys inc _(proj1 Ms)Late).
destruct(YjaO input ctxt s0 k(lower+1)D U2 P2(Yvd input ctxt s0 k(lower+1)D U P Seeds)Txs sys b first Rs ltac:(lia)Rb First After Target)as(bo&arr&pl&rows&n&bs&cell&Places&State).
destruct Places as(b1&Rb1&Pl&_&_&_&Low&_&KeyLo&_).
pose proof(YeT start b b1(proj1 M)Rb Rb1)as<-.
pose proof State as((Cat&Cache&Link&Seed&Order) &Arch&Addr).
assert(Hist:reached YaM b body sys).
{ destruct Target as(target&Target);destruct(YU1 input ctxt s0 k sys(lower+1)target D Rs Target ltac:(lia)U P)as(b2&B2&Path&_).
pose proof(YeT start b b2(proj1 M)Rb B2)as<-;exact Path. }
destruct(YCe start sys bs arr M(Yaa _ _ _ D)Rs Cache)as(v&prev&hp&H&Al&_).
pose proof(Arch hp H Al)as Archive.
assert(Miss:Yzl sys)by exact(YjAT input ctxt s0 k b sys(lower+1)pl bs D Rb Pl Rs(proj1(proj1 Cat))ltac:(lia)U P Addr).
destruct(Qd1d.OpusSystemCutFacts.Yjd0 input ctxt s0 k b sys inc(lower+1)bs pl rows n bo arr cell _ D Rb Pl Hist U P ltac:(lia)Late Cat Cache KeyLo Low Miss Seeds Link Seed Order Archive)as(o&inc2&packet&Root&To&Seen2&Name2&Scan).
pose proof(YCf sys inc inc2(proj1 Ms)Seen Seen2)as<-.
exists sys,o,packet,bs,pl,rows,n,bo,arr;exact(conj Root(conj To(conj Seen Scan))).
Qed.
Lemma Ykvb input ctxt s0 k lower inc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbI start(lower+1) ->lower+1+1<=clock inc ->YjaS start inc ->exists sys out packet bs pl rows n bo arr,reached QG.entry_call start Yaq out/\reached Yaq out body sys/\ reached body sys Yec inc/\Y8b start sys out inc packet bs pl rows n bo arr/\Qc40.YvI inc bs.
Proof.
intros D start U P Seeds Time(b&sys&Rb&Entry&Hist&Rs&Seen).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(Yas _ _ _ _ Seen)as Down.
assert(Tsys:lower+1<=clock sys)by lia.
assert(Fr:Yj sys=Yj b)by(destruct Entry as(vs&bd&ls&rt&_&_& ->);reflexivity).
assert(Late:Ykk body sys(ValWord(n2w 0))inc)by(right;split;[vm_compute;reflexivity|exact Seen]).
destruct(Yhnq input ctxt s0 k b sys(lower+1)D Rb Hist Tsys U P)as(bo&arr&pl&rows&n&bs&cell&_&PlB&_&CellFit&CatB).
pose proof(proj1(proj1 CatB))as Bs.
pose proof(Qcb.Yx6 b sys bo arr pl rows n bs cell Mb Fr CatB)as Cat.
assert(Cache:YdM start sys bs arr).
{ change(YdM start(Yj sys)bs arr);rewrite Fr.
exact(YiqZ input ctxt s0 k b sys(lower+1)bs arr D U P Rb Hist Tsys Bs). }
assert(KeyLo:w2n bs+80<=w2n(YE bs)).
{ destruct(YedW input ctxt s0 k sys(lower+1)D Rs Tsys U P)as(b2&f2&bo2&B2&R2&_& (bs2&_&_&_&_&_&Bs2&_&_&Lo&_) &_).
pose proof(YeT start b b2(proj1 M)Rb B2)as<-.
pose proof(Yaf _ _(proj1 Qdf.block_pointer_after_init)YaM b _ f2(proj1 Mb)ltac:(vm_compute;reflexivity)R2)as(_&Kb).
rewrite Kb,Bs in Bs2;injection Bs2 as<-;exact Lo. }
assert(Ready:system_entry_ready start sys).
{ exists bo,arr,pl,rows,n,bs,cell;split;[exact Cat|split;[exact Cache|split;[exact KeyLo|split;[exact CellFit|]]]].
intros b2 pl0 B2 Pl0;pose proof(YeT start b b2(proj1 M)Rb B2)as<-.
unfold Ya in PlB,Pl0;rewrite PlB in Pl0;injection Pl0 as E0;exact(eq_sym E0). }
destruct(Yj6p input ctxt s0 k b sys(lower+1)D U P Rb Hist Fr Tsys Ready)as(_&Seed&Linked).
assert(BsSys:FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals(Yj sys))(strlit "bs")=Some(ValWord bs));rewrite Fr;exact Bs. }
assert(Miss:Yzl sys).
{ apply(Yhqb input ctxt s0 k sys(lower+1)D Rs U P Tsys).
intros b1 f1 target B1 _ F1 _ _;pose proof(YeT start b b1(proj1 M)Rb B1)as<-.
exact(f_equal(fun u=>memory u target)(eq_trans Fr(eq_sym F1))). }
assert(LowCache:forall w q,Yay sys w q ->forall c l,YV q c l ->w2n c+l<=w2n bs).
{ destruct(placed_cache_at_beacon input ctxt s0 k sys(lower+1)D Rs Tsys U P)as(b0&hp&ws&bs0&bo0&item&At0&_&H&Hi&Bs0&Early&Work&CacheB&_).
pose proof(YeT start b b0(proj1 M)Rb At0)as<-.
rewrite Bs in Bs0;injection Bs0 as<-.
intros w q Live c l Seg;change(Yay(Yj sys)w q)in Live;rewrite Fr in Live.
destruct Live as(h&P1&_&_&_&W& (_&Ptr) &_&_&R).
change(YaB b h q)in R.
destruct CacheB as(W0& (_&Ptr0) &_&_&R0).
change(FLOOKUP(globals b)(strlit "ws")=Some(ValWord w))in W;rewrite W0 in W;injection W as<-.
assert(Eq:q=item).
{ refine(Yba b h hp q item(YaQ _ _ _ R)(YaQ _ _ _ R0)_).
change(Yl b ws 32=Word(Yo q))in Ptr;rewrite Ptr0 in Ptr;now injection Ptr. }
subst q;exact(Early c l Seg). }
assert(Block:YsL sys bs).
{ destruct(Ycxw input ctxt s0 k sys(lower+1)D Rs Tsys U P)as(b1&f1&hdr&bo1&arr1&pl1&rows1&n1&bs1&B1&_&F1&_&_& (_&Bs1&_) &_&_&Init&_).
pose proof(YeT start b b1(proj1 M)Rb B1)as<-.
rewrite Bs in Bs1;injection Bs1 as<-.
change(YsL(Yj sys)bs);rewrite Fr,<-F1;exact Init. }
destruct(Yezn input ctxt s0 k sys(lower+1)D Rs Tsys U P)as(b1&f1&bs1&pl1&rows1&n1&bo1&arr1&lo&buf&hp&B1&_&F1&_&_&_&_&_&_&Slab&Buf&_&LoLow&_).
pose proof(YeT start b b1(proj1 M)Rb B1)as<-.
assert(SlabSys:forall key,FLOOKUP(globals sys)Ybm=Some(ValWord key) ->initialized_builder_tables sys lo key builder_rows).
{ intros key K;change(FLOOKUP(globals(Yj sys))(strlit "bal_key_buf")=Some(ValWord key))in K.
rewrite Fr,<-F1 in K;change(FLOOKUP(globals f1)(strlit "bal_key_buf")=Some(ValWord key))in K.
rewrite Buf in K;injection K as<-.
change(initialized_builder_tables(Yj sys)lo buf builder_rows);rewrite Fr,<-F1;exact Slab. }
destruct(YkPX input ctxt s0 k b sys inc(lower+1)bs pl rows n bo arr cell _ lo D Rb PlB Hist U P ltac:(lia)Late Cat Cache KeyLo CellFit Miss Seeds(Linked bs BsSys)Seed LowCache Block LoLow SlabSys)as(o&inc2&packet&Ro&To&Seen2&_&Scan).
pose proof(YCf sys inc inc2(proj1 Ms)Seen Seen2)as<-.
destruct(YkvZ input ctxt s0 k b sys inc(lower+1)bs pl rows n bo arr cell _ lo D Rb PlB Hist U P ltac:(lia)Late Cat Cache KeyLo CellFit Miss Seeds(Linked bs BsSys)Seed LowCache Block LoLow SlabSys)as(inc3&Seen3&Outer).
pose proof(YCf sys inc inc3(proj1 Ms)Seen Seen3)as<-.
exists sys,o,packet,bs,pl,rows,n,bo,arr;exact(conj Ro(conj To(conj Seen(conj Scan Outer)))).
Qed.
End QdQ3.
Module QdQ4.
Import QtP QlC QcP Qau.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.
Import QBZ.
Import QEc.
Import QlO.
Import QVt.
Import Q9B.
Import QcP.
Import Qa9.
Import Qtx QH0 QaR QaD QcD Qb9 Qb5 Qev Qas QeN QT QU Qb3 Qan QH9 QzC Qba Qc1 Qai QJ QbR Qab QpH Qd3 QqH QBj QGa Qu9 QBs QCc Qn9 Qlq QN Qau QG Qaz QAW QfA QuJ Qcv QbU Qae QdB QdZ Qag Qaf QY Qah QQ QaT QDm QeF Qti QdO QXk QciA QtP QM1 Qcj6 QlC Qwm Qat Qac Qo3 Qcno QTs QR3 Qht QKs Qla QlT.
Import Q9B.
Import QcP Qa9.
Import Qtx QH0 QaR QaD QcD Qb9 Qb5 Qev Qas QeN QT QU Qb3 Qan QH9 Qht QzC Qba Qc1 Qai QJ QbR Qab QpH Qd3 QqH QBj QGa Qu9 QBs QCc Qn9 Qlq QN Qau Qat QG Qaz QAW QfA QuJ Qcv QbU Qae QdB QdZ QXk Qag Qaf QY Qah QQ Qwm QlC QaT QDm QeF QM1 Qti Qbb QUd QtP.
Import QtP QlC QcP Qau.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.
Import QBZ.
Import QEc.
Import QlO.
Import QVt.
Import Q9B.
Import QcP.
Import Qa9.
Import Qtx QH0 QaR QaD QcD Qb9 Qb5 Qev Qas QeN QT QU Qb3 Qan QH9 QzC Qba Qc1 Qai QJ QbR Qab QpH Qd3 QqH QBj QGa Qu9 QBs QCc Qn9 Qlq QN Qau QG Qaz QAW QfA QuJ Qcv QbU Qae QdB QdZ Qag Qaf QY Qah QQ QaT QDm QeF Qti QdO QXk QciA QtP QM1 Qcj6 QlC Qwm Qat Qac Qo3 Qcno QTs QR3 Qht QKs Qla QlT.
Import Q9B.
Import QcP Qa9.
Import Qtx QH0 QaR QaD QcD Qb9 Qb5 Qev Qas QeN QT QU Qb3 Qan QH9 Qht QzC Qba Qc1 Qai QJ QbR Qab QpH Qd3 QqH QBj QGa Qu9 QBs QCc Qn9 Qlq QN Qau Qat QG Qaz QAW QfA QuJ Qcv QbU Qae QdB QdZ QXk Qag Qaf QY Qah QQ Qwm QlC QaT QDm QeF QM1 Qti Qbb QUd QtP.
Import Q9B.
Import QcP Qa9.
Import Qtx QH0 QaR QaD QcD Qb9 Qb5 Qev Qas QeN QT QU Qb3 Qan QH9 Qht QzC Qba Qc1 Qai QJ QbR Qab QpH Qd3 QqH QBj QGa Qu9 QBs QCc Qn9 Qlq QN Qau Qat QG Qaz QAW QfA QuJ Qcv QbU Qae QdB QdZ QXk Qag Qaf QY Qah QQ Qwm QlC QaT QDm QeF QM1 QtP Qla QKs QTs Qcnv.
Import QY9 Qc6C Qwm Qcnd Qcnf Qd0p Qcnz QdPR QdPS.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Theorem system_entry_seeded input ctxt s0 fuel sys out en b final s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib tailfin prev v z0 h0 previous prior oldOwn oldTx:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out body sys ->reached body sys Yec en ->reached YaY en Ybb b ->Yj b=Yj en ->evaluate(Ybb,b)=(None,final) ->lower<=clock final ->reached YaY en(Yh guestFn_merge_tx_into_block)s ->Yj s=Yj final ->YdM start sys bs arr ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->Yj1 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall w q,Yay en w q ->Ylg bs arr tx packet q/\YhB bs buf q) ->YkY en dir ->Ylu tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->YnV en dir tx ->Ym6 tailfin en tx packet ->YpN(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->Yay sys v prev -> (forall w0 i w q,Yay sys w0 i ->Yay en w q ->Yo7 tx i q) -> (forall h,Yn sys h ->w2n h<=w2n tx) -> (forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->w2n dir<=w2n(Yo ix) /\Yau(YV ix)prev) ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->FLOOKUP(globals sys)Ybm=Some(ValWord buf) ->Ybe start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir -> (forall a,Yf6 pl bo a ->Yew owns lo bs arr buf a) ->let Q:=Yn1 z0 h0 bs prior in Yh7 z0 h0 oldOwn bs oldTx arr previous prior ->oldOwn(n2w 88:word 64)(w2n bs+80-88) -> (forall b k,YxA bs prev b k ->oldOwn b k) ->w2n h0<=w2n tx ->YtT z0 h0 bs tx previous prior ->memaddrs sys=memaddrs z0 ->be sys=be z0 ->account_snapshot z0 sys bs tx ->account_snapshot sys en bs tx ->Ycf Q z0 en -> (forall c l,Q c l ->w2n buf+64<=w2n c/\Ydp en dir(Yij c l) /\ forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->forall p k,YV ix p k ->YU c l p k) -> (forall b final,reached YaY en Ybb b ->Yj b=Yj en ->evaluate(Ybb,b)=(None,final) ->Ye3 b bs arr/\Yb7 b tx/\ YRH sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prev Q) -> (forall b q c len,Yj b=Yj en ->target_clear sys bs tx arr q ->YV q c len ->Y7 b bs tx msg fence first(fun p k=>owns p k \/(p=c/\k=len))) ->exists extra H Old,YXU s bs tx arr extra H Old.
Proof.
intros owns D start Base Root To Seen Build Frame Run Late Site Fe Cache0 KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib lo L F I Before Hi Align U P BoArr88 ArrBuf ArrFloor Order Packet Size Entry Bands Cache SourcePub Limits Published Iterator OldCache Move Limit Old PLName FitPacket Key InputOrder Sponge DirFloor Words Q Top Low88 More H0 Inners Dom0 Byte0 ZSys SysEn KeptZ QSeg Builder Owned0.
pose proof(reached_trans _ _ _ _ _ _ Root To)as RootSys.
assert(ToEn:reached body sys YaY en).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _ To ToEn)as Sys.
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS&world&q0&_&WorkS& (NameS&_) &_).
pose proof Entry as(ws&item&_&Place&LiveEntry&_).
assert(Work:Ya1 start ws).
{ pose proof LiveEntry as(_&_&_&_&_&KeyW&_).
rewrite(proj2(Yaf _ _(proj1 decoder_keeps_ws)body sys _ _ Code ltac:(vm_compute;reflexivity)Seen)),NameS in KeyW.
injection KeyW as<-;exact WorkS. }
destruct(Builder b final Build Frame Run)as(Rb&Fields&initialX&Cb&Warm&Pair&Origin&Index&Workspace&Input).
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
  assert(Stable:YbA b msg).
{ pose proof(Yti en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (H&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hp index Ptr Nm Ri a len Seg.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(Yxf b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(Ymk b _ r p k R Piece);lia. }
pose proof(YdV b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
assert(QClear:forall c l,Q c l ->w2n buf+64<=w2n c/\exists q,target_clear sys bs tx arr q/\YV q c l).
{ intros c l J;split;[exact(proj1(QSeg c l J))|];destruct J as(q&Iq&_&Rq&_&Seg).
exists q;split;[|exact Seg].
exact(YNr z0 sys h0 oldOwn bs oldTx arr previous prior tx v prev q Top Low88 OldCache More H0 ZSys Iq Rq). }
assert(ReadsB:forall c l,Q c l ->Ydp b dir(Yij c l)).
{ intros c l J;exact(YWH en b dir(Yij c l)Frame(proj1(proj2(QSeg c l J)))). }
assert(ReadsAll:Ydp b dir(Ymo Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(Ys9 b hp1 dir parts records zones Q Cat ReadsB). }
destruct(YizF input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX Q D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align Stable U P ltac:(lia)Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits ltac:(lia)Published Iterator OldCache Move Pair Origin Limit Old Fields Index Workspace Input PLName FitPacket Run InputOrder Sponge DirFloor Words QClear ReadsAll(fun h ix Ptr Nm Rd c k Piece p0 k0 J=>proj2(proj2(QSeg p0 k0 J))h ix Ptr Nm Rd c k Piece) (fun c l J=>match QClear c l J with conj _(ex_intro _ q(conj Cl Seg))=>YUJ b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c l Tabs(Owned0 b q c l Frame Cl Seg)(ReadsB c l J)end))as(Finished0&_).
pose proof(YizK b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo item Q Q(fun _ _ J=>J)Finished0)as Finished.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Build))as Rb0.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Site))as Rs.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
assert(Ms:mapped s)by exact(path_mapped _ _ _ _ M0 Rs).
pose proof(reached_trans _ _ _ _ _ _ ToEn Site)as SysS.
assert(WsLow:sourceBase<=w2n ws).
{ pose proof(proj1 Work)as W0;assert(Mn:sourceBase<=w2n YG)by(vm_compute;discriminate);lia. }
assert(Fs:account_snapshot z0 b bs tx).
{ exact(Yej z0 en b bs tx Frame(Ych z0 sys en bs tx ZSys SysEn)). }
assert(Ks:Ycf Q z0 b).
{ intros c l a J Cw;exact(eq_trans(f_equal(fun u=>memory u a)Frame)(KeptZ c l a J Cw)). }
pose proof(proj1 Ord)as BsKey.
exact(YksF start b final s z0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws(N.max(w2n nib+64)(w2n YG))h0 previous prior oldTx oldOwn M0 Rb0 ltac:(lia)ArrFloor Small ltac:(lia)BOend ltac:(lia)ltac:(lia)ArrBuf ltac:(lia)Hi Packet ltac:(lia)ltac:(change(w2n YG)with 2701132496 in*;lia)Order WsLow Fields FitPacket Size Finished Fe Rs Top Low88 H0 Inners(eq_trans(YbH _ _ _ _ SysS)Dom0)(eq_trans(QUd.reached_byte_order _ _ _ _ SysS)Byte0)Fs Ks(fun c l J=>proj1(QSeg c l J))).
Qed.
End QdQ4.
Module QdQ5.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.
Import QBZ.
Import QEc.
Import QlO.
Import QVt.
Import Q9B.
Import Qa9.
Import Qb9 Qas QeN QT QH9 Qai QJ Qab QGa QN QG QAW QfA Qcv QbU QaT QDm QdO QciA QM1 Qcj6 Qat QlT.
Import Q9B.
Import Qa9.
Import Qb9 Qas QeN QT QH9 Qai QJ Qab QGa QN Qat QG QAW QfA Qcv QbU QaT QDm QM1.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.
Import QBZ.
Import QEc.
Import QlO.
Import QVt.
Import Q9B.
Import Qa9.
Import Qb9 Qas QeN QT QH9 Qai QJ Qab QGa QN QG QAW QfA Qcv QbU QaT QDm QdO QciA QM1 Qcj6 Qat QlT.
Import Q9B.
Import Qa9.
Import Qb9 Qas QeN QT QH9 Qai QJ Qab QGa QN Qat QG QAW QfA Qcv QbU QaT QDm QM1.
Import Q9B.
Import Qa9.
Import Qb9 Qas QeN QT QH9 Qai QJ Qab QGa QN Qat QG QAW QfA Qcv QbU QaT QDm QM1 Qcnv.
Import QY9 Qc6C Qaw Qd0p Qd0s Qcnz QdQ4.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Theorem scan_facts_seeded input ctxt s0 k lower sys o inc packet bs pl rows n bo arr b final s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq o ->reached Yaq o body sys ->reached body sys Yec inc ->YjXf start sys o inc inc packet bs pl rows n bo arr ->reached YaY inc Ybb b ->Yj b=Yj inc ->evaluate(Ybb,b)=(None,final) ->lower<=clock final ->reached YaY inc(Yh guestFn_merge_tx_into_block)s ->Yj s=Yj final ->exists tx extra H Old,YXU s bs tx arr extra H Old.
Proof.
intros D start U P Root To Seen Facts Build Frame Run Late Site Fe.
destruct Facts as(tx&log&buf&cell&dir&floor&stop&msg&fence&first&nib&tailfin&prev&v&z0&h0&previous&prior&oldOwn&oldTx&Facts).
cbv zeta in Facts.
destruct Facts as(F0&F1&F2&F3&F4&F5&F6&F7&F8&F9&F10&F11&F12&F13&F14&F15&F16&F17&F18&F19&F20&F21&F22&F23&F24&F25&F26&F27&F28&F29&F30&F31&F32&F33&F34&F35&F36&F37&F38&F39&F40&F41&F42&F43&F44&F45&F46&F47&F48&F49&F50&F51&F52&F53).
exists tx;refine(system_entry_seeded input ctxt s0 k sys o inc b final s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib tailfin prev v z0 h0 previous prior oldOwn oldTx D(Yaa _ _ _ D)Root To Seen Build Frame Run Late Site Fe F0 F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11 F12 F13 F14 F15 F16 U P F17 F18 F19 F20 F21 F22 F23 F24 F25 F26 F27 F28 F29 F30 F31 F32 F33 F34 F35 F36 F37 F38 F39 F40 F41 F42 F43 F44 F45 F46 F47 F48 F49 F50 F51 F52 F53).
Qed.
End QdQ5.
Module QdQ6.
Import Qcnd.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import asm.
Import Parameters.
Import QaD Qbm Qas QQf Qb3 Qbi QBY Qaz QvS QuJ QJG QaT Qau QZ Qat Qwm Qr3 QGa Qc9i QQ QG QJ Qtz QdB Qab Qa9 QN QT.
Import HostMemory.
Import Qya QuN Qc4w QH9 Q69 QM1 QGa QG QFF QVQ Qq5 Q7a Qti QBY Qab QeN Qcnf Qco1 Qc6C Qwm Qaz Qcv QuJ QfA Qco3 QY9 Qcnw QpH QJ9 QtP QcP QZ Qaa Qau.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.
Import QBZ.
Import QUQ QWk.
Import QmO QEc.
Import QWc.
Import QmH QlO QVm QUK QV2 QJ9.
Import QVt QWD Q7m.
Import Q9B.
Import QJG QcP Qaa.
Import QcTe Qa9.
Import QaD Qas QeN QT Qb3 QH9 Qya QJ Qab QpH QqH QPv QBj QGa QQj QBs QBY QN Qau QG Qaz QvS QAW Qtz Qr3 QuN QfA QuJ Qcv QdB Q69 QQ Qbi QZ QaT Qbm QDm QTJ Q2B Q2O Qti QdO Q0C QciA QtP QM1 Qcj6 Qwm Qat QbV Qcng Qcnr QTs Qq5 Q3k QcjB Qcj9 QR3 Qcns QVQ Q2N QKs QlT Q4x.
Import Q9B.
Import QbV QJG QcP Qaa Q0C QcTe Qa9.
Import QaD Qas QeN QT Qb3 QH9 Qya QJ Qab QpH QqH QPv QBj QGa QQj QBs QBY QN Qau Qat QG Qaz QvS QAW Qtz Qr3 QuN QfA QuJ Qcv QdB Q69 QQ Qbi QZ Qwm QaT Qbm QDm QM1 Qti QtP Qq5.
Import Q9B.
Import QbV QJG QcP Qaa Q0C QcTe Qa9.
Import QaD Qas QeN QT Qb3 QH9 Qya QJ Qab QpH QqH QBj QGa QQj QBs QBY QN Qau Qat QG Qaz QvS QAW Qtz Qr3 QuN QfA QuJ Qcv QdB Q69 QQ Qbi QZ Qwm QaT Qbm QDm QM1 QtP QPv QUQ QKs QTs Qcnv Qcnw.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import asm.
Import Parameters.
Import QaD Qbm Qas QZ QT QQf Qb3 QJG Qwm Qbi QBY QN Qat Qaz QvS Qr3 QuJ QdB Qcnp Qcnq Qc9i Qc40 Qdr Qcng.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QY9 Qcnw Qco2 QpH QJ9 QtP QcP QZ Qaa Qau.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.
Import QBZ.
Import QUQ QWk.
Import QmO QEc.
Import QWc.
Import QmH QlO QVm QUK QV2 QJ9.
Import QVt QWD Q7m.
Import Q9B.
Import QJG QcP Qaa.
Import QcTe Qa9.
Import QaD Qas QeN QT Qb3 QH9 Qya QJ Qab QpH QqH QPv QBj QGa QQj QBs QBY QN Qau QG Qaz QvS QAW Qtz Qr3 QuN QfA QuJ Qcv QdB Q69 QQ Qbi QZ QaT Qbm QDm QTJ Q2B Q2O Qti QdO Q0C QciA QtP QM1 Qcj6 Qwm Qat QbV Qcng Qcnr QTs Qq5 Q3k QcjB Qcj9 QR3 QVQ Q2N QKs QlT Q4x.
Import Q4l Qcns QpH Q7R QmH QJK Qcnz Qc64 Q7a.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem Ykvc(initial b final s:S)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo h0 old:mapped initial ->reached QG.entry_call initial Ybb b ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n arr+128 ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->Yb7 b tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->YiyU b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo(fun _ _=>False) ->Yj s=Yj final ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->List.Forall2(YaU b bs)(block_rows++[YaL])old -> (forall r,List.In r old ->YaB b h0 r) ->Qc40.YvI b bs ->exists extra H Old,YXU s bs tx arr extra H Old.
Proof.
intros M Rb Order Front Small Before Fit K L ArrBuf BufTx Fields MsgP PacketStop(mid&last&rv&hp0&outer&sources&Rm&Ws&Dir&Floor&Pair&Late&Tail&Exit&_&KeptQ&Seen&WarmMid&Kept)En At Rows Ready Empty.
pose proof(eq_trans En Exit)as Fs.
destruct(YizO b mid last bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 sources lo _ Kept WarmMid MsgP PacketStop)as(X&ws1&item&hp&origin&registry&regions&parts&records&zones&st&ix&Loop&Work&R&Peers&Heads&WX&Name1&Data&Hp&Cat&Group&Accounts&Private&NameS&WidthS&CatS&NameI&ReadyI&RtE&AwayW&ByPacket&LowReads&WReads&Layout&Protected&Based&TxWords&Stable&KeptW&Snap&HighBuf).
set(E:=YizN last hp dir registry regions X packet st ix(Ydx arr)item parts zones)in*.
assert(SouE:forall r,List.In r sources ->Yaw r=32 ->Yau E r).
{ intros r I Wd c l p k J Seg;apply(AwayW c l J p k);right;exists r;exact(conj I(conj Wd Seg)). }
pose proof Kept as(((X1&_&_&_&_& (St&Marks) &_) &_) &_).
assert(Whole:account_snapshot b s bs tx).
{ refine(Yej b last s bs tx Fs(Ych b mid last bs tx Seen _)).
exact(conj(YiRG mid last bs tx sources ltac:(pose proof(w2n_lt arr);lia)St)Marks). }
set(spec:=Build_record_table 32 20 24 32).
assert(J:List.In spec block_rows)by(unfold spec;cbn;tauto).
destruct(YA2 _ _ _ Rows spec(in_or_app _ _ _(or_introl J)))as(br&Ib& (_&Field) &_).
destruct(proj1 Whole spec J b h0 br(Ready br Ib)Field(fun _ _ _ _ _=>eq_refl))as(Final&KeepBr).
assert(EmptyS:Qc40.YvI s bs).
{ intros bw Cw;change(record_offset spec)with 32 in Final,Field;rewrite Final in Cw;injection Cw as<-.
pose proof(Empty _ Field)as Zero;unfold Qdr.YeB,Yl in*.
rewrite(KeepBr(Yo br)88(Yo br+n2w 56)%w);[exact Zero|left;split;reflexivity|].
pose proof(Ydw b h0 br _ _(Ready br Ib)(or_introl(conj eq_refl eq_refl)))as(_&Top).
pose proof(w2n_lt h0);unfold YD;rewrite Yq by lia;lia. }
destruct(Yhby mid last s bs tx sources Fs Stable)as(h1&os&fs&Bl&Tr&Rd&Ap&_).
pose proof(YYZ last s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Fs Loop)as Post.
pose proof(proj1(proj1 Post))as(hp2&os2&fs2&warm&_&_&_&_&TF&_&_&_&_&Ts&_).
assert(FieldsE:Yb7 s tx).
{ apply(Yic b s tx Fields).
intros sp I;pose proof(YDh sp I).
transitivity(Yl last tx(record_offset sp));[exact(f_equal(fun x=>Yl x tx(record_offset sp))Fs)|].
unfold Yl;apply TxWords;unfold YD;rewrite Yq by(pose proof(w2n_lt fence);lia);lia. }
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
assert(OB:owns bs 80)by(left;left;left;left;split;reflexivity).
assert(OT:owns tx 72)by(left;left;right;split;reflexivity).
set(none:=fun(_:word 64)(_:N)=>False).
assert(ClearN:Yj07 s bs tx none).
{ split;[intros h b0 k _[] |intros h o f _ _ _ _ r _ b0 k c l[]]. }
destruct(Yj08 mid s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 sources X none none(proj1 Post)(Yvh last s bs tx buf arr msg owns X Fs Work) (Yhby mid last s bs tx sources Fs Stable)(YWN last s bs bo buf _ Fs Peers)Order Front Small Before Fit OB OT K L ltac:(lia) (YqR last s bs _ Fs Based)FieldsE(YTC last s hp0 sources X Fs R)Floor Pair ClearN(fun r _ _ c l p k J _=>match J with end) (fun c l J=>match J with end))as(hpT&oldT&others&Top&Members).
{ intros h o O D r I b0 k c l[]. }
assert(Same:(fun c l=>merge_protected bs tx none c l \/none c l)=merge_protected bs tx none).
{ apply functional_extensionality;intro c;apply functional_extensionality;intro l;apply propositional_extensionality;unfold none;tauto. }
rewrite Same in Top.
pose proof Top as(_&_&_&_&_&RowsT&_&ReadyT&_).
destruct(YA2 _ _ _ RowsT spec(in_or_app _ _ _(or_introl J)))as(bt&It& (_&FieldT) &_).
change(Yl s bs 32=panSem.Word(Yo bt))in FieldT.
pose proof(EmptyS _ FieldT)as ZeroT.
exists none,0,none.
refine(Yj09 initial s hpT bs tx arr oldT others hp0 outer sources none 0 none M At Top(YME mid s tx hp0 outer sources Dir(YER mid last s tx Fs Snap)Ts)Members _(fun _ _=>N.le_0_l _)_ Floor FieldsE).
- intros bw Cw;rewrite FieldT in Cw;injection Cw as<-;split.
+exact(proj1(YhV2 s hpT bt _ _(ReadyT bt It)ZeroT)).
+intros r Ir Er;refine(proj2(YhV2 s hpT r(n2w 0)(fun _=>True)(ReadyT r Ir)_));rewrite Er;exact ZeroT.
- intros bw Cw;rewrite FieldT in Cw;injection Cw as<-.
exact(proj1(YhV2 s hpT bt _ _(ReadyT bt It)ZeroT)).
Qed.
End QdQ6.
Module QdQ7.
  Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.
Import QBZ.
Import QWk.
Import QmO QEc.
Import QWc.
Import QmH QlO QVm QUK QV2 QJ9 QVt QWD Q7m.
Import QTJ Q2B Q2O QdO QciA Qcj6 Qcng Qac Qo3 Qcnr Q3k QcjB Qcj9 QR3 Qcns QVQ Q2N QlT Q4x Qti Qq5 Q9B.
Import Q0C Qa9.
Import Qtx QH0 QaD QcD Qb9 Qb5 Qev Qas QeN QT QU Qb3 Qan QH9 Qht QzC Qba Qc1 Qai QJ QbR Qab QpH Qd3 QqH QBj QGa QQj Qu9 QBs QCc Qn9 Qlq QN Qat QG Qaz QAW QfA QuJ Qcv QbU Qae QdB QdZ Q69 Qag Qaf QY Qah QQ Qbi QaT Qbm QDm QeF QM1 QtP Qla QPv QUQ QKs QTs Qcnv Qcnw.
Import Qcnw QY9 Qco0 Qcnc Qc6C Qcnd Qcnf Qd0o QUM Qd0p Qcnz QdQ6 QdJ8 Qaw.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Theorem first_entry_seeded input ctxt s0 fuel sys out en b final s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib tailfin prev v:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out body sys ->reached body sys Yec en ->reached YaY en Ybb b ->Yj b=Yj en ->evaluate(Ybb,b)=(None,final) ->lower<=clock final ->reached YaY en(Yh guestFn_merge_tx_into_block)s ->Yj s=Yj final ->YdM start sys bs arr ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->Yj1 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall w q,Yay en w q ->Ylg bs arr tx packet q/\YhB bs buf q) ->YkY en dir ->Ylu tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->YnV en dir tx ->Ym6 tailfin en tx packet ->YpN(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->Yay sys v prev -> (forall w0 i w q,Yay sys w0 i ->Yay en w q ->Yo7 tx i q) -> (forall h,Yn sys h ->w2n h<=w2n tx) -> (forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->w2n dir<=w2n(Yo ix) /\Yau(YV ix)prev) ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->FLOOKUP(globals sys)Ybm=Some(ValWord buf) ->Ybe start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir -> (forall a,Yf6 pl bo a ->Yew owns lo bs arr buf a) ->let Q:=fun(_:word 64)(_:N)=>False in Qc40.YvI en bs -> (forall b final,reached YaY en Ybb b ->Yj b=Yj en ->evaluate(Ybb,b)=(None,final) ->Ye3 b bs arr/\Yb7 b tx/\ YRH sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prev Q) ->exists extra H Old,YXU s bs tx arr extra H Old.
Proof.
intros owns D start Base Root To Seen Build Frame Run Late Site Fe Cache0 KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib lo L F I Before Hi Align U P BoArr88 ArrBuf ArrFloor Order Packet Size Entry Bands Cache SourcePub Limits Published Iterator OldCache Move Limit Old PLName FitPacket Key InputOrder Sponge DirFloor Words Q OuterEmpty Builder.
pose proof(reached_trans _ _ _ _ _ _ Root To)as RootSys.
assert(ToEn:reached body sys YaY en).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _ To ToEn)as Sys.
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS&world&q0&_&WorkS& (NameS&_) &_).
pose proof Entry as(ws&item&_&Place&LiveEntry&_).
assert(Work:Ya1 start ws).
{ pose proof LiveEntry as(_&_&_&_&_&KeyW&_).
rewrite(proj2(Yaf _ _(proj1 decoder_keeps_ws)body sys _ _ Code ltac:(vm_compute;reflexivity)Seen)),NameS in KeyW.
injection KeyW as<-;exact WorkS. }
destruct(Builder b final Build Frame Run)as(Rb&Fields&initialX&Cb&Warm&Pair&Origin&Index&Workspace&Input).
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
  assert(Stable:YbA b msg).
{ pose proof(Yti en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (H&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hp index Ptr Nm Ri a len Seg.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(Yxf b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(Ymk b _ r p k R Piece);lia. }
pose proof(YdV b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
assert(ReadsAll:Ydp b dir(Ymo Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(Ys9 b hp1 dir parts records zones Q Cat(fun c l(J:Q c l)=>match J with end)). }
destruct(YizF input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX Q D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align Stable U P ltac:(lia)Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits ltac:(lia)Published Iterator OldCache Move Pair Origin Limit Old Fields Index Workspace Input PLName FitPacket Run InputOrder Sponge DirFloor Words(fun c l(J:Q c l)=>match J with end)ReadsAll(fun _ _ _ _ _ _ _ _ p0 k0(J:Q p0 k0)=>match J with end) (fun c l(J:Q c l)=>match J with end))as(Finished0&_).
pose proof(YizK b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo item Q Q(fun _ _ J=>J)Finished0)as Finished.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Build))as Rb0.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Site))as Rs.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
assert(Ms:mapped s)by exact(path_mapped _ _ _ _ M0 Rs).
pose proof(proj1 Ord)as BsKey.
assert(EmptyB:Qc40.YvI b bs)by exact(Qc40.YhSE en b bs Frame OuterEmpty).
assert(OldRows:exists h0 old,List.Forall2(YaU b bs)(block_rows++[YaL])old/\forall r,List.In r old ->YaB b h0 r).
{ pose proof Input as(_&h0&_&_&_&old&fresh&_&_&_&BlO&_&_&StrongO&_).
exists h0,old;split;[exact BlO|intros r Ir;exact(StrongO r(List.in_or_app _ _ _(or_introl Ir))(or_introl Ir))]. }
destruct OldRows as(h0&old&RowsO&ReadyO).
exact(Ykvc start b final s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws(N.max(w2n nib+64)(w2n YG))h0 old M0 Rb0 ltac:(lia)ArrFloor Small ltac:(lia)BOend ltac:(lia)ltac:(lia)ArrBuf Hi Fields FitPacket Size Finished Fe Rs RowsO ReadyO EmptyB).
Qed.
Theorem open_facts_seeded input ctxt s0 k lower sys o inc packet bs pl rows n bo arr b final s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq o ->reached Yaq o body sys ->reached body sys Yec inc ->Y8b start sys o inc packet bs pl rows n bo arr ->Qc40.YvI inc bs ->reached YaY inc Ybb b ->Yj b=Yj inc ->evaluate(Ybb,b)=(None,final) ->lower<=clock final ->reached YaY inc(Yh guestFn_merge_tx_into_block)s ->Yj s=Yj final ->exists tx extra H Old,YXU s bs tx arr extra H Old.
Proof.
intros D start U P Root To Seen Facts Outer Build Frame Run Late Site Fe.
destruct Facts as(tx&log&buf&cell&dir&floor&stop&msg&fence&first&nib&tailfin&prev&v&Facts).
cbv zeta in Facts.
destruct Facts as(F0&F1&F2&F3&F4&F5&F6&F7&F8&F9&F10&F11&F12&F13&F14&F15&F16&F17&F18&F19&F20&F21&F22&F23&F24&F25&F26&F27&F28&F29&F30&F31&F32&F33&F34&F35&F36&F37&F38&F39&F40&F41).
exists tx;refine(first_entry_seeded input ctxt s0 k sys o inc b final s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib tailfin prev v D(Yaa _ _ _ D)Root To Seen Build Frame Run Late Site Fe F0 F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11 F12 F13 F14 F15 F16 U P F17 F18 F19 F20 F21 F22 F23 F24 F25 F26 F27 F28 F29 F30 F31 F32 F33 F34 F35 F36 F37 F38 F39 F40 Outer(fun b1 _ S1 E1 _=>F41 b1 S1 E1)).
Qed.
End QdQ7.
Module QdQ8.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qah Qaw Qcy Qb6 Qai Qem QaI QbL QeN Qcl Qcn Qfl QrC Qso Qwq QsZ Quc QPV.
Open Scope N_scope.
Import Qay Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qcy Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qai Qa9 QaQ Qab QvP Qh5 QyK Qaf QaM QQ QbF QJ QN QG QUY Qhv Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qah Qti QmH QY QRP QGg QFF QaI QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM Qcnz QdLF QdPP QdPU.
Import QcJ Qhv Qai QbL Qaf.
Import QI9.OpusSystemCutLater.
Import QdPV QdQ1 QdJC QdQ3 QdQ5 QdQ7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls merge_program Y5O.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Theorem system_seeded_from input ctxt s0 k lower sys(s:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbI start(lower+1) ->Yfe start(lower+1+1) ->reached QG.entry_call start sys_body sys ->reached sys_body sys merge_program s ->lower+1+1<=clock s ->exists bs tx arr extra H Old,YXU s bs tx arr extra H Old.
Proof.
intros D start U P Seeds Txs Root At Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YkvY sys s(YN _ _(proj1 M)_ _ Root)At)as(inc&b&final&Seen&Build&Frame&Run&Site&Fe&Tick).
pose proof(evaluate_clock _ _ _ _ Run)as T1;pose proof(Yas _ _ _ _ Build)as T3.
assert(Late:lower+1+1<=clock inc)by lia.
destruct(YjaV input ctxt s0 k(lower+1)inc D U P(reached_trans _ _ _ _ _ _ Root Seen)ltac:(lia))as[First|Later].
- destruct(Ykvb input ctxt s0 k lower inc D U P Seeds Late First)as(sys1&out&packet&bs&pl&rows&n&bo&arr&Ro&To&Se&Facts&Outer).
destruct(open_facts_seeded input ctxt s0 k(lower+1)sys1 out inc packet bs pl rows n bo arr b final s D U P Ro To Se Facts Outer Build Frame Run ltac:(lia)Site Fe)as(tx&extra&H&Old&Seed).
exists bs,tx,arr,extra,H,Old;exact Seed.
- destruct(Ykva input ctxt s0 k lower inc D U P Seeds Txs Late Later)as(sys1&out&packet&bs&pl&rows&n&bo&arr&Ro&To&Se&Facts).
destruct(scan_facts_seeded input ctxt s0 k(lower+1)sys1 out inc packet bs pl rows n bo arr b final s D U P Ro To Se Facts Build Frame Run ltac:(lia)Site Fe)as(tx&extra&H&Old&Seed).
exists bs,tx,arr,extra,H,Old;exact Seed.
Qed.
Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
Theorem system_merge_seeded:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys merge_program s ->exists bs tx arr extra H Old,YXU s bs tx arr extra H Old).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 2 _ Ycn)(Yi9 2 _ Yei)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys s Root At.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock(k+2)s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
assert(Seeds:YbI(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
destruct(system_seeded_from input ctxt s0(k+2)0(Ycw 2 sys) (Ycw 2 s)D U1 P1 Seeds Txs(Yg3 2 _ _ _ _ Root) (Yg3 2 _ _ _ _ At) (N.le_add_l _ _))as(bs&tx&arr&extra&H&Old&Seed).
exists bs,tx,arr,extra,H,Old;exact(YksM 2 s _ _ _ _ _ _ Seed).
Qed.
Theorem Ykvd:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys merge_program s ->QbT.Ybq s merge_program Y5O).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ycn system_merge_seeded)).
intros input ctxt s0 k(Facts&Seeds)sys s Root At.
unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct(Seeds sys s Root At)as(bs&tx&arr&extra&H&Old&hp&old&others&Src&bw&ow&T&F&_).
exact(Yks9(set_clock k s0)s hp _ bs tx arr old others Src bw ow M(reached_trans _ _ _ _ _ _ Root At)T F).
Qed.
End Facts.
End QdQ8.
Module QdQ9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QJ Qaf Qav Qbd QbU Qcv Qki QeN QaW Qab Q7s Q3l QdPw QdJD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Example sys_tail_cut:forallb(cut_entry Y4B tail_mark YqY)(functions guestAst)=true/\ YfA Y4B tail_mark YqY sys_body=true/\ YfA Y4B tail_mark YqY Ybf=false/\ Ye1 Y4B sys_body=[Yec;Yec].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example sys_tail_rest:exists q,Yec=Seq YaY q/\excludes_site tail_mark YqY q=true.
Proof. eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Local Opaque Ybf YtJ YbX excludes_site Yec.
Local Ltac Yir H Way:=let E:=fresh in let v:=fresh "v" in let V:=fresh "V" in let G:=fresh "G" in destruct(Y7n _ _ _ _ _ _ _ H)as[(E&_)|(v&V&G&R1)];[clear -E;pose proof tail_marked as Bad1;rewrite E in Bad1;discriminate Bad1|];pose proof(reached_child _ _ _ _ _ _ Way G)as Way1;clear H Way;rename R1 into H;rename Way1 into Way.
Theorem Ykve {F}(sys st:state 64 F):code sys=Yi ->reached sys_body sys Ybf st ->exists inc b first z,reached sys_body sys Yec inc/\reached YaY inc Ybb b/\ Yj b=Yj inc/\reached Ybb b(While outer_guard YbX)first/\Yj first=Yj b/\ evaluate(While outer_guard YbX,first)=(None,z) /\reached Ybb b Ybf z/\st=z.
Proof.
intros C R;destruct sys_tail_cut as(Closed&Root&Bad&Only);destruct tail_site_marks as(_&N1&N2).
destruct(Yfu _ _ _ Closed _ _ _ _ C Root Bad R)as(p&inc&Mark&Seen&Path).
pose proof(Yc7 _ _ _ _ _ C Seen Mark)as In1;rewrite Only in In1;assert(p=Yec)as ->by(destruct In1 as[<-|[<-|[]]];reflexivity).
pose proof(YN _ _ C _ _ Seen)as Ci.
destruct sys_tail_rest as(q0&Shape0&X0).
rewrite Shape0 in Path;destruct(seq_head _ _ _ _ _ Path)as[(E&_)|[Path1|(t0&Et0&Later0)]].
{ pose proof tail_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(YkvG t0 st q0(YkvF _ _ _ Ci Et0)X0 Later0). }
clear Path;rename Path1 into Path.
destruct(YIo _ _ _ _ _ Path)as[(E&_)|(body&ls&rt& (vs&A&L&Tick) &In2)].
{ change(Ybf=YaY)in E;rewrite<-E in N1;rewrite tail_marked in N1;discriminate N1. }
assert(E1:body=Yh guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in*.
assert(Cb:code b=Yi)by exact Ci.
destruct tail_incorporation_split as(q&Sq&Xq).
assert(Enter:reached YaY inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
assert(Build:reached YaY inc Ybb b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E&_)|[In3|(t&Et&Later)]].
{ pose proof tail_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(YkvG t st q(YkvF _ _ _ Cb Et)Xq Later). }
destruct(YIo _ _ _ _ _ In3)as[(E&_)|(body2&ls2&rt2& (vs2&A2&L2&Tick2) &In4)].
{ change(Ybf=Ybb)in E;rewrite<-E in N2;rewrite tail_marked in N2;discriminate N2. }
assert(E2:body2=Yh guestFn_update_builder_from_tx).
{ unfold lookup_code in L2;rewrite Cb,builder_decl in L2;destruct(_&&_)%bool in L2;[injection L2 as<- _ _;reflexivity|discriminate L2]. }
set(c:=set_locals ls2(dec_clock b))in*.
assert(Enter2:reached Ybb b body2 c)by(eapply reached_child;[apply reached_root|econstructor;exists vs2;split;[exact A2|split;[exact L2|exact Tick2]]]).
destruct tail_loop_split as(g1&g2&g3&Sb);rewrite E2,Sb in In4,Enter2.
Yir In4 Enter2. Yir In4 Enter2. Yir In4 Enter2. Yir In4 Enter2.
match type of In4 with reached _ ?x _ _=>set(first:=x)in*end.
assert(Fc:Yj first=Yj b)by reflexivity.
assert(Cf:code first=Yi)by exact Cb.
pose proof(reached_child _ _ _ _ _ _ Enter2(seq_left_run _ _ _))as AtLoop.
destruct(seq_head _ _ _ _ _ In4)as[(E&_)|[In5|(z&Ez&In5)]].
{ pose proof tail_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
{ exfalso;exact(YkvG _ _ _ Cf tail_loop_scope In5). }
exists inc,b,first,z;split;[exact Seen|split;[exact Build|split;[reflexivity|split;[exact AtLoop|split;[exact Fc|split;[exact Ez|split]]]]]].
- refine(reached_child _ _ _ _ _ _ _(seq_right_run _ _ _ _ Ez));exact Enter2.
- exact(YkvH z st(YkvF _ _ _ Cf Ez)In5).
Qed.
End QdQ9.
Module QdQA.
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
Import QT QN QJ QbY Qao QQ Qai Qdc QY QG.
Import alignment.
Import QPM QaP QaI QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QaI QbY Qh5 Qas QET QaM QG QT QN QJ QQ QbU Qaf Qai Qow QOD QaQ Qcy Qha Qef Qcv QhA Qkb QY QzZ QaH Qab Qah Qaw Qap QfF.
Import finite_map alist.
Import QT Qqh QQ Qai Qaf QJ QN Qat QG.
Import HostMemory.
Import QaL Qa9 QaQ Qab QvP Qh5 QyK Qaf QaM QQ QbF QJ QN QG QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 QC6 Qaw Qah Qti QmH QY QRP QGg QFF QaI QSQ QqH QGs QH1 QEL QEQ Q7Z QUM QCD Qgc QeN QNZ QaR Qa0 QaT Qat Q3Y QJG Qso Q3l QdIm QBf QdIw Q7s QMv QcJ Qhv Qai QbL Qcv QbU QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QN QT QG QQ QJ QY Qah Qaw Qcy Qb6 Qai Qem QaI QbL Qgc QeN Qcl Qcn Qfl QrC Qso Qwq QsZ QMv QPV QdJE.
Import panSem.
Import panProps.
Import QT Qao QQ QN QbM.
Import list.
Import Qsx QoT Qhj Qem Qgc Qj2 QJ QY QeQ Qao Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QaL QeN QNZ Qcg QXS Q8E Qcv QbU QdPw.
Import Qcl Qcn Qfl IRBackCapBuilderShift QcR Qej QhT.
Import Qab Qaf QdPy QdQ9 QCZ QdPx QdPz QdQ0 Q8E QhT QdJF QdJE QdJC QdJB QdJ8 QdJD QrC QsZ Qcn Qcl Qej QcR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Definition outer_ready {F}(z:state 64 F):Prop:=exists tx out c,FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) /\Yan z tx 32 out/\Yan z out 24 c/\w2n c<=2097152.
Lemma Ykvf(z:S)bs tx msg fence first owns:Y7 z bs tx msg fence first owns ->outer_ready z.
Proof.
intros(hp&old&fresh&warm&Hp&_&_&_&_&_&_&_&_&Ts&_&Fresh&_& (Rdy&_) &_).
destruct(YA2 _ _ _ Fresh(Build_record_table 32 20 24 8)ltac:(unfold tx_rows;cbn[List.In];tauto))as(r&Ir&Sr&_).
change(Yan z tx 32(Yo r))in Sr.
destruct(Rdy r(List.in_or_app _ _ _(or_introl(List.in_or_app _ _ _(or_intror Ir)))))as(Rr&_).
destruct(single_entries z hp r Rr)as(c&Cc&Dc&Le).
exists tx,(Yo r),c;split;[exact Ts|split;[exact Sr|split;[split;[exact Dc|exact Cc]|exact Le]]].
Qed.
Lemma Ykvg {F}(c:N)(z:state 64 F):outer_ready(Ycw c z) ->outer_ready z.
Proof. exact(fun H=>H). Qed.
Section At.
Variables(input:InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:YC QG.entry_call start(lower+1).
Hypothesis P:YB QG.entry_call start(lower+1).
Hypothesis Seeds:YbI start(lower+1).
Hypothesis Txs:Yfe start(lower+1+1).
Let M:mapped start:=conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D).
Theorem system_accounts sys0 inc(b:S):reached QG.entry_call start sys_body sys0 ->reached sys_body sys0 Yec inc ->reached YaY inc Ybb b ->Yj b=Yj inc ->lower+1+1<=clock inc ->accounts_at b.
Proof.
intros Root Route Build Frame Time.
destruct(YkPY input ctxt s0 k lower inc D U P Seeds Txs(reached_trans _ _ _ _ _ _ Root Route)Time)as(sys&out&packet&bs&pl&rows&n&bo&arr&_&_&_& (tx&log&buf&cell&dir&floor&stop&msg&fence&first&nib&tailfin&prev&v&Facts)).
cbv zeta in Facts.
do 41(let H:=fresh in destruct Facts as[H Facts];clear H).
destruct(Facts b Build Frame)as(_&_&initialX&_&_&_&_&_&_&Input).
exact(owned_accounts b _ _ _ _ _ _(proj1 Input)).
Qed.
Theorem Ykvh sys0(z:S):reached QG.entry_call start sys_body sys0 ->reached sys_body sys0 Ybf z ->lower+1+1<=clock z ->outer_ready z.
Proof.
intros Root0 At Time.
pose proof(Yaa _ _ _ D)as Base.
destruct(Ykve sys0 z(YN _ _(proj1 M)_ _ Root0)At)as(inc&b&fh&z1&Route&Build&Frame&Visit&Entry&Loop&Tail& ->).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(Yas _ _ _ _ Visit)as T2;pose proof(Yas _ _ _ _ Build)as T3.
destruct(YkPY input ctxt s0 k lower inc D U P Seeds Txs(reached_trans _ _ _ _ _ _ Root0 Route)ltac:(lia))as(sys&out&packet&bs&pl&rows&n&bo&arr&Root&To&Seen&Facts).
assert(ToEn:reached sys_body sys YaY inc).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
destruct(system_directory input ctxt s0 k sys out inc b fh z1 packet bs pl rows n bo arr(lower+1)D Base U P Root To ToEn Build Frame Visit Entry Loop ltac:(lia)Tail Facts)as(tx&msg&fence&first&h0&outer&sources&_& (owns&Tabs) &_).
exact(Ykvf z1 bs tx msg fence first owns Tabs).
Qed.
End At.
Theorem Ykvi:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys -> (forall inc(b:S),reached sys_body sys Yec inc ->reached YaY inc Ybb b ->Yj b=Yj inc ->accounts_at b) /\ (forall z,reached sys_body sys Ybf z ->outer_ready z) /\ (forall st,reached sys_body sys YgN st ->Ye68 st(strlit "inner")inner_limit)).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 2 _ Ycn)(Yi9 2 _ Yei)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys Root.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock(k+2)s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
assert(Seeds:YbI(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
split;[|split].
- intros inc b Route Build Frame.
exact(accounts_clock 2 b(system_accounts input ctxt s0(k+2)0 D U1 P1 Seeds Txs(Ycw 2 sys)(Ycw 2 inc)(Ycw 2 b) (Yg3 2 _ _ _ _ Root)(Yg3 2 _ _ _ _ Route)(Yg3 2 _ _ _ _ Build)Frame(N.le_add_l _ _))).
- intros z At.
exact(Ykvg 2 z(Ykvh input ctxt s0(k+2)0 D U1 P1 Seeds Txs(Ycw 2 sys)(Ycw 2 z) (Yg3 2 _ _ _ _ Root)(Yg3 2 _ _ _ _ At)(N.le_add_l _ _))).
- intros st At.
exact(YkPa input ctxt s0(k+2)0 D U1 P1 Seeds Txs(Ycw 2 sys)(Ycw 2 st) (Yg3 2 _ _ _ _ Root)(Yg3 2 _ _ _ _ At)(N.le_add_l _ _)).
Qed.
Definition system_tail:N:=tail_cost YkgU 2097152 inner_limit.
Lemma Ykvj m:m<=2097152 ->tail_cost YkgU m inner_limit<=system_tail.
Proof. intro L;unfold system_tail,tail_cost;pose proof(N.mul_le_mono_l m 2097152(YA outer_loop+row_cost YkgU inner_limit)L);lia. Qed.
Definition system_builder_literal:N:=Eval vm_compute in YRn system_tail.
Lemma system_builder_literal_eq:YRn system_tail=system_builder_literal.
Proof. vm_cast_no_check(eq_refl system_builder_literal). Qed.
Lemma paid_more {F}(C:N)(s:state 64 F)p b c:b<=c ->YdR C s p b ->YdR C s p c.
Proof. intros L H r t w Run N W;destruct(H r t w Run N W)as(A&B);split;[lia|exact B]. Qed.
Theorem system_builder_rate:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys ->Ybt storage_rate sys_body sys(Yh guestFn_update_builder_from_tx)system_builder_literal).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ycn(Yab _ _ Ykvi YkgV))).
intros input ctxt s0 k(Facts&Tables&Rate)sys Root s At Ms Hs.
change(reached sys_body sys YhQ s)in At;change(YdR storage_rate s YhQ system_builder_literal).
unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
destruct(Tables sys Root)as(Accounts&Outer&Inner).
destruct(system_builder_origin sys s(YN _ _(proj1 M)_ _ Root)At)as(inc&b&Seen&Build&Fb&Fs).
rewrite<-system_builder_literal_eq;apply builder_paid;[exact Ms|exact(accounts_frame b s Fs(Accounts inc b Seen Build Fb))|].
intros z Rz Mz Hz.
pose proof(reached_trans _ _ _ _ _ _ At Rz)as Az.
destruct(Outer z Az)as(tx&out&c&Ts&Slot&Cell&Le).
refine(paid_more storage_rate z _ _ _(Ykvj(w2n c)Le)_).
refine(YkvD storage_rate z YkgU tx out c inner_limit Mz Hz _ Ts Slot Cell _).
- exact(YlS _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Root Az)Rate).
- intros st Rs;exact(Inner st(reached_trans _ _ _ _ _ _ Az Rs)).
Qed.
End QdQA.
Module QdQB.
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
Import QT QN QJ QbY Qdc.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas QET QaM QT QN QJ Qow QOD QaQ Qha Qef QhA Qkb QzZ QaH Qab Qap QfF.
Import finite_map alist.
Import QT Qqh QJ QN Qat.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QaM QbF QJ QN QUY Qsj QlT Qyj QGg QFF QeN QaT Qat Q3l QBf Q7s QcJ QdJD.
Import Basic Ast HostMemory.
Import QN QT QJ Qem QeN Qcn Qfl.
Import panSem.
Import panProps.
Import QT QN QbM.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QdPw.
Import Qcn Qfl IRBackCapBuilderShift QhT.
Import Qab QdQ9 QCZ QdQ0 QhT QdJD Qcn QdQA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Example system_builder_fits:system_builder_literal<=QdPc.YktI.
Proof. vm_compute;discriminate. Qed.
Theorem Ykvk:QdPc.YktJ.
Proof.
refine(Ya8 _ _ _ system_builder_rate);intros input ctxt s0 k H sys Root s At Ms Hs.
refine(YGH storage_rate QFv.heap_rate s _ _ _ _ Ms Hs(paid_more storage_rate s _ _ _ system_builder_fits(H sys Root s At Ms Hs))).
- vm_compute;discriminate.
- exact builder_floor.
Qed.
End QdQB.
Module QdQC.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import Qat Qa9 QaQ QaM QJ Qab QvP Qh5.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qsj QlT Qyj QGg QFF QSB QvG.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QN QaM QcJ QJ Qab Qsj Q8z QJ3 QDo QvG QeW.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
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
Import Qby QaQ QdO QN QJ QaT Qat Qas Qab ProtectedGlobal QT QaM QFu QET Qh5 SiteTracker QbX Qr5 QvP Qmv QbY QRa QAi QS7 QkY QTV Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc QgW QhI QfS QWx QiZ Qs9 QaP.
Import QaX QWA QPM Qb1J Qcn QcR Qej.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdOu QdOv QdOt QdOy Qcg QdPO Qfl QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdPb QdPc QdPd QdPo QdPq QdPr QdPs QdKM.
Import FrameIterationWork Qcn QcR Qej QdQ0 QdQ8.
  Theorem Ykvl:builder_paid.
Proof. exact(YkvW Ycn Yei). Qed.
Theorem Ykvm:YktK.
Proof.
refine(Ya8 _ _ _(Ykvd Ycn Yei)).
intros input ctxt s0 k H sys Rs s r t j R _ E Good W;exact(H sys s Rs R r t j E Good W).
Qed.
Definition Ykvn:N:=101152278653741003748579600718163.
Definition Ykvo:N:=801063258182661370876543165029.
Definition Ykvp(block:N):prices:=replaced(replaced(replaced(replaced(replaced(replaced(replaced(replaced(replaced(replaced(replaced Ykur PayloadTrie trie_price)Header payload_price)Block block)Attempt Ykvn)AccessList Ykuy)Withdrawals Ykvo)AccessCheck Ykaq)StateRoot paid_root_price)SystemCall system_price)Requests requests_price)Transactions Ykt3.
  Definition value_at(ph:phase):N:=Ykvp 0 ph.
  End QdQC.
Module QdQD.
Import NArith Lia.
Local Open Scope N_scope.
  Definition YZX(a d base q r:N) :=r<d/\ a/base=d*q+r.
Lemma Ykvq a d base hi:hi<d ->a/base=hi ->YZX a d base 0 hi.
Proof. unfold YZX. intros;rewrite N.mul_0_r;auto. Qed.
Lemma Ykvr a d b radix q r digit k rem:b<>0 ->radix<>0 ->YZX a d(b*radix)q r ->digit= (a/b)mod radix ->radix*r+digit=d*k+rem ->rem<d ->YZX a d b(radix*q+k)rem.
Proof.
intros B R[_ H] ->V L. split;[exact L|].
rewrite<- N.Div0.div_div in H.
pose proof(N.div_mod(a/b)radix R)as D. rewrite H in D. nia.
Qed.
Lemma division_bit a d b q r bit:b<>0 ->YZX a d(b*2)q r ->bit=(a/b)mod 2 ->let t:=2*r+bit in if d<=?t then YZX a d b(2*q+1) (t-d)else YZX a d b(2*q)t.
Proof.
intros B P E t.
assert(T:t<2*d).
{ unfold t. destruct P. rewrite E. pose proof(N.mod_lt(a/b)2 ltac:(lia)). lia. }
destruct(d<=?t)eqn:C.
- apply N.leb_le in C. apply(Ykvr a d b 2 q r bit _ _ B ltac:(lia)P E);unfold t in*;lia.
- apply N.leb_gt in C. rewrite<- (N.add_0_r(2*q)).
apply(Ykvr a d b 2 q r bit _ _ B ltac:(lia)P E);unfold t in*;lia.
Qed.
Lemma Ykvs a d q r:YZX a d 1 q r ->a/d=q/\ a mod d=r.
Proof.
intros[R H]. rewrite N.div_1_r in H.
split;symmetry;[eapply N.div_unique|eapply N.mod_unique];eauto.
Qed.
  Definition estimate(base hi lo top next q r:N) :=hi=q*top+r/\ hi*base+lo< (q+1)*(top*base+next).
Lemma Ykvt base hi lo top next q r:lo<base ->hi=q*top+r ->r<top ->estimate base hi lo top next q r.
Proof.
intros L H R. split;[exact H|].
assert(T:hi+1<= (q+1)*top)by nia.
pose proof(N.mul_le_mono_r _ _ base T). nia.
Qed.
Lemma Ykvu base hi lo top next r:hi=(base-1)*top+r ->hi*base+lo<base*(top*base+next) ->estimate base hi lo top next(base-1)r.
Proof. unfold estimate. intros. split;[assumption|]. replace(base-1+1)with base by nia. assumption. Qed.
Lemma Ykvv base hi lo top next q r:estimate base hi lo top next q r ->r*base+lo<q*next ->estimate base hi lo top next(q-1) (r+top).
Proof.
intros[E H]G. assert(0<q)by nia.
split;[nia|]. rewrite N.sub_add by lia. rewrite E. nia.
Qed.
Lemma Ykvw base hi lo top next q r:next<base ->q<base ->estimate base hi lo top next q r -> (base<=r \/q*next<=r*base+lo) -> (hi*base+lo)/(top*base+next) =q.
Proof.
intros Nxt Q[E H]F.
assert(A:q*next<=r*base+lo)by(destruct F;nia).
assert(B:q*(top*base+next)<=hi*base+lo)by(rewrite E;nia).
symmetry. apply N.div_unique with(r:=hi*base+lo-q*(top*base+next));nia.
Qed.
End QdQD.
Module QdQE.
Import NArith Lia.
Import QdQD.
Local Open Scope N_scope.
  Definition trial(b hi lo t v q r:N) :=estimate b hi lo t v q r/\ q<b/\ r<2*b.
Lemma Ykvx b hi lo t v:0<b ->t<b ->v<b ->hi<b*t+v ->lo<b ->b*t<=hi ->trial b hi lo t v(b-1) (hi-(b-1)*t).
Proof.
intros. split;[apply Ykvu|split];nia.
Qed.
Lemma Ykvy b hi lo t v q r:t<b ->lo<b ->hi<b*t ->YZX hi t 1 q r ->trial b hi lo t v q r.
Proof.
intros T L H[R E]. rewrite N.div_1_r in E.
split;[apply Ykvt;nia|split;nia].
Qed.
Lemma Ykvz b hi lo t v q r:t<b ->r<b ->r*b+lo<q*v ->trial b hi lo t v q r ->q<>0/\ trial b hi lo t v(q-1) (r+t).
Proof.
intros T R H[E[Q B]]. split;[nia|]. split;[apply Ykvv;assumption|split;lia].
Qed.
Lemma Ykw0 b hi lo t v q r:v<b ->trial b hi lo t v q r -> (b<=r \/q*v<=r*b+lo) ->let x:=hi*b+lo in let d:=t*b+v in YZX x d 1 q(x-q*d).
Proof.
intros V[E[Q R]]End x d.
assert(D:0<d)by(unfold d;destruct E;nia).
assert(K:x/d=q)by exact(Ykvw _ _ _ _ _ _ _ V Q E End).
pose proof(N.div_mod x d ltac:(lia))as A. rewrite K in A.
pose proof(N.mod_lt x d ltac:(lia)).
unfold YZX. rewrite N.div_1_r, (N.mul_comm q d). replace(x-d*q)with(x mod d);[auto|]. rewrite A at 2. rewrite N.add_comm,N.add_sub. reflexivity.
Qed.
  Definition borrow(b u p k out next:N) :=out<b/\ u+next*b=out+p+k.
Lemma Ykw1 b x y z u v q a c k h:0<b ->z<b ->u<b ->v<b ->borrow b x(q*u)0 a k ->borrow b y(q*v)k c h ->YZX((z*b+y)*b+x) (v*b+u)1 q( (z*b+y)*b+x-q*(v*b+u) ) ->z=h/\ YZX((z*b+y)*b+x) (v*b+u)1 q(c*b+a).
Proof.
intros B Z U V[A K] [C H] [R E]. rewrite N.div_1_r in E.
assert(F:(z*b+y)*b+x+h*b*b=q*(v*b+u)+c*b+a+z*b*b).
{ pose proof(f_equal(fun n=>n*b)H)as M. cbv beta in M. nia. }
assert(P:c*b+a<b*b)by nia.
assert(L:h<=z).
{ destruct(N.le_gt_cases h z);[assumption|].
assert((z+1)*(b*b)<=h*(b*b))by(apply N.mul_le_mono_r;lia). nia. }
assert(Bound:v*b+u<b*b)by nia.
assert(G:z<=h).
{ destruct(N.le_gt_cases z h);[assumption|].
assert((h+1)*(b*b)<=z*(b*b))by(apply N.mul_le_mono_r;lia). nia. }
assert(z=h)by lia. subst z. split;[reflexivity|]. unfold YZX. rewrite N.div_1_r. split;nia.
Qed.
End QdQE.
Module QdQF.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import Qa0g QdQE.
Open Scope N_scope.
Local Abbreviation B:= (4294967296%N).
Local Abbreviation W:= (18446744073709551616%N).
Lemma word_hi(w:word 64):w2n w/B<B.
Proof. apply N.Div0.div_lt_upper_bound. exact(w2n_lt w). Qed.
Lemma shr_hi(w:word 64):w2n(word_lsr w 32)=w2n w/B.
Proof.
rewrite word_lsr_n2w_div,w2n_n2w. apply N.mod_small.
change(w2n w/B<W). pose proof(word_hi w). lia.
Qed.
Lemma Ykw2(w:word 64):w2n(word_asr w 32)=if 9223372036854775808<=?w2n w then(W-B)+w2n w/B else w2n w/B.
Proof.
unfold word_asr. rewrite word_msb_w2n. change(INT_MIN 64)with 9223372036854775808.
destruct(9223372036854775808<=?w2n w);[|apply shr_hi].
unfold word_or. rewrite shr_hi.
change(w2n(n2w(N.lor((B-1)*2^32) (w2n w/B)):word 64)=(W-B)+w2n w/B).
rewrite N.lor_comm,pack_lanes by apply word_hi.
rewrite w2n_n2w. change(dimword 64)with W. change((B-1)*2^32)with(W-B).
rewrite N.mod_small;[lia|pose proof(word_hi w);lia].
Qed.
Lemma Ykw3(x y:word 64):w2n(x-y)%w+w2n y=w2n x \/w2n(x-y)%w+w2n y=w2n x+W.
Proof.
assert(A:w2n(x-y)%w<W)by exact(w2n_lt(x-y)%w).
assert(C:w2n y<W)by exact(w2n_lt y).
pose proof(f_equal w2n(WORD_SUB_ADD x y))as E.
unfold word_add in E. rewrite w2n_n2w in E. change(dimword 64)with W in E.
destruct(N.lt_ge_cases(w2n(x-y)%w+w2n y)W)as[L|L].
- left. rewrite N.mod_small in E by exact L. exact E.
- right. rewrite N.Div0.mod_eq in E.
assert((w2n(x-y)%w+w2n y)/W=1).
{ symmetry. apply N.div_unique with(r:=w2n(x-y)%w+w2n y-W);lia. }
rewrite H in E. lia.
Qed.
Lemma Ykw4(x k p y:word 64)q:w2n x<B ->w2n k<=q ->q<B ->w2n p<=q*(B-1) ->w2n y=w2n p mod B ->let t:=(x-k-y)%w in let next:=(word_lsr p 32-word_asr t 32)%w in borrow B(w2n x) (w2n p) (w2n k) (w2n t mod B) (w2n next) /\ w2n next<=q.
Proof.
intros X K Q P Y t next.
assert(T:w2n t<W)by exact(w2n_lt t).
assert(A:w2n(x-k)%w<W)by exact(w2n_lt(x-k)%w).
assert(Nw:w2n next<W)by exact(w2n_lt next).
assert(L:w2n y<B)by(rewrite Y;apply N.mod_lt;lia).
assert(S:w2n t+w2n k+w2n y=w2n x \/w2n t+w2n k+w2n y=w2n x+W).
{ pose proof(Ykw3 x k). pose proof(Ykw3(x-k)%w y). unfold t in*. lia. }
pose proof(Ykw3(word_lsr p 32) (word_asr t 32))as E.
fold next in E. rewrite shr_hi,Ykw2 in E.
pose proof(N.div_mod(w2n p)B ltac:(lia))as DP.
pose proof(N.div_mod(w2n t)B ltac:(lia))as DT.
pose proof(N.mod_lt(w2n t)B ltac:(lia))as MT.
pose proof(word_hi p)as HP.
assert(F:w2n x+w2n next*B=w2n t mod B+w2n p+w2n k).
{ destruct(N.leb_spec 9223372036854775808(w2n t));destruct S;lia. }
unfold borrow. split;[auto|lia].
Qed.
End QdQF.
Module QdQG.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import backend_common.
Import panLang.
Import panSem.
Import Ast.
Import QbDw Qa26 QdQF.
Open Scope N_scope.
Local Abbreviation B:= (4294967296%N).
Local Abbreviation W:= (18446744073709551616%N).
Definition lo32(x:word 64):=(x&&n2w 4294967295)%w.
Lemma Ykw5 x:w2n x=B*w2n(word_lsr x 32)+w2n(lo32 x) /\ w2n(lo32 x)<B/\ w2n(word_lsr x 32)<B.
Proof.
rewrite shr_hi. unfold lo32,word_and. change(w2n(n2w 4294967295:word 64))with(N.ones 32).
rewrite N.land_ones,w2n_n2w. change(dimword 64)with W. change(2^32)with B.
pose proof(N.mod_lt(w2n x)B ltac:(discriminate))as L.
rewrite(N.mod_small _ W)by lia. split;[apply N.div_mod;discriminate|split;[exact L|apply word_hi]].
Qed.
Lemma Ykw6(x y:word 64):w2n x<B ->w2n y<B ->w2n(x*y)%w=w2n x*w2n y.
Proof.
intros. unfold word_mul. rewrite w2n_n2w. apply N.mod_small. change(dimword 64)with W. nia.
Qed.
Lemma Ykw7(x:word 64):w2n(word_lsl x 32)+W*w2n(word_lsr x 32)=B*w2n x.
Proof.
rewrite shr_hi. change(w2n(n2w(w2n x*B):word 64)+W*(w2n x/B)=B*w2n x).
rewrite w2n_n2w. change(dimword 64)with W.
pose proof(N.div_mod(w2n x)B ltac:(discriminate)).
pose proof(N.mod_lt(w2n x)B ltac:(discriminate)).
replace(w2n x*B)with(B*(w2n x mod B)+(w2n x/B)*W)by lia.
rewrite N.Div0.mod_add,N.mod_small by lia. lia.
Qed.
Lemma Ykw8(a b r k:word 64):word_add_carry a b(n2w 0)=(r,k) ->w2n k<=1/\ w2n r+W*w2n k=w2n a+w2n b.
Proof.
intros E. pose proof(YaQD a b(n2w 0)r k ltac:(vm_compute;discriminate)E)as H.
change(w2n(n2w 0:word 64))with 0 in H. rewrite N.add_0_r in H. exact H.
Qed.
Lemma Ykw9(x y:word 64):w2n x+w2n y<W ->w2n(x+y)%w=w2n x+w2n y.
Proof. intros. unfold word_add. rewrite w2n_n2w. apply N.mod_small. assumption. Qed.
Theorem YkwA a b:w2n(fst(Y6c a b))+W*w2n(snd(Y6c a b))=w2n a*w2n b.
Proof.
destruct(Ykw5 a)as(A&AL&AH). destruct(Ykw5 b)as(C&BL&BH).
unfold Y6c. cbv zeta. fold(lo32 a) (lo32 b).
destruct(word_add_carry(lo32 a*word_lsr b 32)%w(word_lsr a 32*lo32 b)%w(n2w 0))as[m k]eqn:M. cbv beta iota delta[fst snd].
destruct(word_add_carry(lo32 a*lo32 b)%w(word_lsl m 32) (n2w 0))as[l e]eqn:L. cbv beta iota delta[fst snd].
destruct(Ykw8 _ _ _ _ M)as[K Mid].
destruct(Ykw8 _ _ _ _ L)as[E Low].
rewrite(Ykw6 _ _ AL BH),(Ykw6 _ _ AH BL)in Mid. rewrite(Ykw6 _ _ AL BL)in Low.
pose proof(Ykw7 m)as P.
assert(Sk:w2n(word_lsl k 32)=w2n k*B).
{ change(w2n(n2w(w2n k*B):word 64)=w2n k*B).
rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with W;lia]. }
assert(Val:w2n l+W*(w2n(word_lsr a 32)*w2n(word_lsr b 32)+ (w2n(word_lsr m 32)+(w2n k*B+w2n e)))=w2n a*w2n b).
{ rewrite A,C. nia. }
assert(X:w2n a<W)by exact(w2n_lt a).
assert(Y:w2n b<W)by exact(w2n_lt b).
rewrite(proj1 WORD_ADD_0).
assert(S1:w2n(word_lsl k 32+e)%w=w2n k*B+w2n e).
{ rewrite Ykw9,Sk by(rewrite Sk;lia). reflexivity. }
assert(S2:w2n(word_lsr m 32+(word_lsl k 32+e))%w=w2n(word_lsr m 32)+(w2n k*B+w2n e)).
{ rewrite Ykw9,S1 by(rewrite S1,shr_hi;pose proof(word_hi m);lia). reflexivity. }
rewrite Ykw9;rewrite S2,(Ykw6 _ _ AH BH);[exact Val|].
assert(w2n a*w2n b<W*W)by nia. lia.
Qed.
End QdQG.
Module QdQH.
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
Import QaC.
Import string.
Import mlstring.
Import QN QT QeQ.
Import Ast.
Import QdH QaC Q3M Qa1S QbDw QdQG.
Definition prod2(a b:word 64):=panSem.RStruct[ValWord(fst(Y6c a b));ValWord(snd(Y6c a b))].
Definition prod4(a b:word 64):=panSem.RStruct[ValWord(fst(Y6c a b));ValWord(snd(Y6c a b));zw;zw].
Lemma YkwB {F} (s t:state 64 F)pc ls sh a w v:lookup_code Yi(strlit "mul64x64") [ValWord a;ValWord w]=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) ->v=prod2 a w.
Proof.
unfold lookup_code;rewrite YaJJ;destruct(_&&_)%bool;[intros[= <- <- <-]|discriminate].
apply(YfPr _ _ a w);unfold Ya;change(locals(set_locals _ _))with(FEMPTY|+ (strlit "a",ValWord a) |+ (strlit "b",ValWord w));repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YkwC {F} (s t:state 64 F)a w v:code s=Yi ->FLOOKUP(locals s) (strlit "a")=Some(word256 a) ->FLOOKUP(locals s) (strlit "b")=Some(word256 w) ->evaluate(Yh guestFn_u256_mul,s)=(Some(panSem.Return v),t) ->v=prod4 a w.
Proof.
intros C A B E;unfold Yh in E;cbn[guestFn_u256_mul body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
match type of E with context[evaluate(If ?g ?p _,_)] =>assert(G:eval s g=Some(ValWord(n2w 1)))by(cbn[eval extra.OPT_MMAP];rewrite A,B;reflexivity);rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;rewrite G in E;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E;destruct(evaluate(p,s))as[[res|]u]eqn:U end.
- injection E as ->_;destruct(YaJC _ _ _ _ _ _ _ _ U)as(vs&pc&ls&sh&value&z&q&args&L&calc&R).
cbn[extra.OPT_MMAP eval]in args;rewrite A,B in args;injection args as<-.
rewrite C in L;pose proof(YkwB(dec_clock s)z _ _ _ a w value L calc)as ->.
apply YaJ7 in R;cbn[eval extra.OPT_MMAP set_var set_locals locals]in R;rewrite FLOOKUP_UPDATE in R;injection R as<-;reflexivity.
- destruct(Yhn _ _ _ _ _ _ _ U)as(vs&pc&ls&sh&value&z&q&args&L&calc&R&_).
rewrite evaluate_eqn in R;cbn[evaluate_body]in R;match type of R with context[eval ?st ?expr]=>destruct(eval st expr)end;[match type of R with context[if ?c then _ else _]=>destruct c end|];discriminate.
Qed.
Theorem YkwD {F} (s t:state 64 F)a b v:code s=Yi ->FLOOKUP(locals s) (strlit "a")=Some(word256 a) ->FLOOKUP(locals s) (strlit "b")=Some(word256 b) ->evaluate(Yh guestFn_u256_mul,s)=(Some(panSem.Return v),t) ->w2n a*w2n b<18446744073709551616 ->v=word256(n2w(w2n a*w2n b)).
Proof.
intros C A B E L. rewrite(YkwC _ _ _ _ _ C A B E).
pose proof(YkwA a b)as P.
assert(Z:snd(Y6c a b)=n2w 0).
{ apply word_eq_w2n. change(w2n(n2w 0:word 64))with 0. lia. }
assert(X:fst(Y6c a b)=n2w(w2n a*w2n b)).
{ apply word_eq_w2n. rewrite Z in P. change(w2n(n2w 0:word 64))with 0 in P.
rewrite w2n_n2w,N.mod_small by exact L. lia. }
unfold prod4. rewrite X,Z. reflexivity.
Qed.
End QdQH.
Module QdQI.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT QeQ.
Import Ast.
Import QdH Q3M Qa1 Qa1S Qa1T QbDw QdQG QdQH.
Import backend_common.
Local Opaque Yi evaluate.
Local Abbreviation W:= (18446744073709551616%N).
Definition YxG(a b c d:word 64):=w2n a+W*(w2n b+W*(w2n c+W*w2n d)).
Definition Y8w(a b c d:word 64):=panSem.RStruct[ValWord a;ValWord b;ValWord c;ValWord d].
Lemma YkwE {F} dst sh a b p(s t:state 64 F)out x y:evaluate(DecCall dst sh(strlit "mul64x64") [a;b]p,s)=(Some(panSem.Return out),t) ->code s=Yi ->eval s a=Some(ValWord x) ->eval s b=Some(ValWord y) ->exists z u:state 64 F,code z=Yi/\ evaluate(p,set_var dst(prod2 x y) (set_locals(locals s)z))=(Some(panSem.Return out),u).
Proof.
intros E C A B;destruct(YaJC _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&value&z&u&args&L&calc&R).
cbn[extra.OPT_MMAP]in args;rewrite A,B in args;injection args as<-.
rewrite C in L;pose proof(YkwB(dec_clock s)z _ _ _ x y _ L calc)as ->.
exists z,u;split;[rewrite(evaluate_code_invariant _ _ _ _ calc);exact C|exact R].
Qed.
Definition YkwF(v:panSem.v 64)n:=exists a b c d e f g h,v=panSem.RStruct[ValWord a;ValWord b;ValWord c;ValWord d;ValWord e;ValWord f;ValWord g;ValWord h] /\ YxG a b c d+W*W*W*W*YxG e f g h=n.
Lemma YkwG a:prod2 a(n2w 0)=zero128.
Proof.
pose proof(YkwA a(n2w 0))as H. change(w2n(n2w 0:word 64))with 0 in H.
assert(L:fst(Y6c a(n2w 0))=n2w 0)by(apply word_eq_w2n;change(w2n(n2w 0:word 64))with 0;lia).
assert(R:snd(Y6c a(n2w 0))=n2w 0)by(apply word_eq_w2n;change(w2n(n2w 0:word 64))with 0;lia).
unfold prod2. rewrite L,R. reflexivity.
Qed.
Local Opaque Y6c word_add_carry.
Lemma YkwH(a b:word 64)v:pan_primop AddCarry[ValWord a;ValWord b;ValWord(n2w 0)]=Some v ->exists r k,v=panSem.RStruct[ValWord r;ValWord k] /\ w2n k<=1/\ w2n r+W*w2n k=w2n a+w2n b.
Proof.
intro Q. change((let '(r,k):=word_add_carry a b(n2w 0)in Some(panSem.RStruct[ValWord r;ValWord k]))=Some v)in Q.
destruct(word_add_carry a b(n2w 0))as[r k]eqn:K. injection Q as<-.
exists r,k. split;[reflexivity|exact(Ykw8 _ _ _ _ K)].
Qed.
Lemma YkwI(a:word 64)v:pan_primop AddCarry[ValWord a;ValWord(n2w 0);ValWord(n2w 0)]=Some v ->v=panSem.RStruct[ValWord a;ValWord(n2w 0)].
Proof.
intros P. destruct(YkwH _ _ _ P)as(r&k&->&K&L).
change(w2n(n2w 0:word 64))with 0 in L.
assert(w2n a<W)by exact(w2n_lt a).
assert(r=a)by(apply word_eq_w2n;lia).
assert(k=n2w 0)by(apply word_eq_w2n;change(w2n(n2w 0:word 64))with 0;lia).
subst;reflexivity.
Qed.
Lemma full_return {F} (s t:state 64 F)a b c d w v:code s=Yi ->FLOOKUP(locals s) (strlit "a")=Some(Y8w a b c d) ->FLOOKUP(locals s) (strlit "b")=Some(word256 w) ->evaluate(Yh guestFn_u256_mul_full,s)=(Some(panSem.Return v),t) ->YkwF v(YxG a b c d*w2n w).
Proof.
intros C A B E;unfold Yh in E;cbn[guestFn_u256_mul_full body]in E.
Ltac read_operand A B:=cbn[eval set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;repeat match goal with|- context[if decide ?p then ?x else ?y] =>let q:=constr:(if decide p then x else y)in first[change q with x|change q with y]end;first[rewrite A|rewrite B];reflexivity.
Ltac launch_mul A B E:=let z:=fresh "z" in let u:=fresh "u" in let Cz:=fresh "Cz" in let D:=fresh "D" in edestruct(YkwE _ _ _ _ _ _ _ _ _ _ E ltac:(cbn[set_var set_locals code];assumption)ltac:(read_operand A B)ltac:(read_operand A B))as(z&u&Cz&D);clear E;rename D into E.
do 16 launch_mul A B E.
rewrite !YkwG in E.
Ltac fullstep E:=let D:=fresh "Rhs" in let E':=fresh "E'" in let P:=fresh "P" in lazymatch type of E with|evaluate(Dec _ _ _ _,_)=_=>destruct(returned_decl _ _ _ _ _ _ _ E)as(? & ? &D&E' &_);clear E;rename E' into E;injection D as<- |evaluate(Seq(Assign _ _ _)_,_)=_=>destruct(YaJN _ _ _ _ _ _ E)as(? &D&E');clear E;rename E' into E;injection D as<- |evaluate(Seq(Primitive _ _ _)_,_)=_=>destruct(YaJF _ _ _ _ _ _ _ E)as(? & ? &D&P&E');clear E;rename E' into E;injection D as<-;first[apply YkwI in P;subst|let K:=fresh "Carry" in let S:=fresh "Sum" in destruct(YkwH _ _ _ P)as(?&?&->&K&S);clear P]end.
repeat fullstep E.
apply YaJ7 in E;injection E as<-.
repeat rewrite(proj1 WORD_ADD_0)in*.
repeat rewrite(proj2 WORD_ADD_0)in*.
do 8 eexists. split;[reflexivity|].
repeat match goal with H:context[w2n(?p+?q)%w] |- _=>rewrite(Ykw9 p q)in H by lia end.
pose proof(YkwA a w)as A0. pose proof(YkwA b w)as A1.
pose proof(YkwA c w)as A2. pose proof(YkwA d w)as A3.
unfold YxG. change(w2n(n2w 0:word 64))with 0.
rewrite !N.mul_add_distr_r. repeat rewrite<-N.mul_assoc. lia.
Qed.
End QdQI.
Module QdQJ.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN QA0 QBr.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QCE QdQD Qa0g.
Lemma YkwJ h lo i:i<32 -> (h*2^32+lo)/2^i mod 2=lo/2^i mod 2.
Proof.
intros I. replace(h*2^32+lo)with(lo+(h*2^(31-i)*2)*2^i).
2:{ replace(h*2^(31-i)*2*2^i)with(h*2^(31-i+1+i))by(rewrite !N.pow_add_r;change(2^1)with 2;ring).
replace(31-i+1+i)with 32 by lia. lia. }
rewrite N.div_add by(apply N.pow_nonzero;lia).
rewrite N.Div0.mod_add. reflexivity.
Qed.
Lemma joined_value(lo r u v:word 64)i:i<32 ->w2n r<2^32 ->wordLang.word_sh ast.Lsl r(w2n(n2w 1:word 64))=Some u ->wordLang.word_sh ast.Lsr lo(w2n(n2w i:word 64))=Some v ->w2n(word_or u(word_or(word_and v(word_and(n2w 1) (word_1comp(n2w 0)))) (n2w 0))) =2*w2n r+(w2n lo/2^i mod 2).
Proof.
intros I R S T. change(Some(word_lsl r 1)=Some u)in S. injection S as<-.
rewrite small_word in T by(unfold wrap;lia). unfold wordLang.word_sh in T.
replace(dimindex 64<=?i)with false in T by(symmetry;apply N.leb_gt;change(i<64);lia).
rewrite Bool.andb_false_r in T. change(Some(word_lsr lo i)=Some v)in T. injection T as<-.
replace(word_and(n2w 1) (word_1comp(n2w 0:word 64)))with(n2w 1:word 64)by(vm_compute;reflexivity).
assert(A:w2n lo/2^i<wrap).
{ eapply N.le_lt_trans;[apply N.Div0.div_le_upper_bound|exact(Yi8 lo)].
assert(2^i<>0)by(apply N.pow_nonzero;lia). nia. }
pose proof(N.mod_lt(w2n lo/2^i)2 ltac:(lia))as B.
rewrite<- (n2w_w2n r)at 1. rewrite word_lsl_n2w,word_lsr_n2w_div.
unfold word_or,word_and. change(w2n(n2w 0:word 64))with 0.
change(w2n(n2w 1:word 64))with(N.ones 1).
change(dimindex 64-1<?1)with false. cbv iota.
rewrite N.lor_0_r,(small_word _ A),N.land_ones.
change(2^1)with 2. repeat(rewrite(small_word(w2n lo/2^i mod 2))by(unfold wrap in*;lia)). rewrite(small_word(w2n r*2))by(unfold wrap in*;lia).
rewrite N.lor_comm, (pack_lanes _ _ 1 B). rewrite small_word by(unfold wrap in*;lia). lia.
Qed.
Lemma q_push i q t:0<i ->i<=32 ->q*2^i<2^32 ->wordLang.word_sh ast.Lsl(n2w 1:word 64) (w2n(n2w(i-1):word 64))=Some t ->word_or(n2w(q*2^i)) (word_or t(n2w 0))=n2w((2*q+1)*2^(i-1)).
Proof.
intros I J L S. rewrite small_word in S by(unfold wrap;lia).
apply YkQy in S;[subst t|lia]. rewrite word_lsl_n2w.
change(dimindex 64-1)with 63. destruct(N.ltb_spec 63(i-1));[lia|].
assert(A:2^(i-1)<2^i)by(apply N.pow_lt_mono_r;lia).
assert(B:2^i<=2^32)by(apply N.pow_le_mono_r;lia).
rewrite N.mul_1_l. unfold word_or. change(w2n(n2w 0:word 64))with 0.
rewrite N.lor_0_r,!small_word by(unfold wrap in*;lia).
rewrite n2w_w2n,small_word by(unfold wrap in*;lia). rewrite N.lor_comm. rewrite(pack_lanes _ q _ A).
replace(q*2^i)with(q*(2*2^(i-1)))by(rewrite<-N.pow_succ_r';replace(N.succ(i-1))with i by lia;reflexivity).
f_equal;ring.
Qed.
Definition YkwK(vs:list(panSem.v 64)) (_:world) :=exists h l d,vs=[ValWord h;ValWord l;ValWord d] /\ w2n h<w2n d/\ w2n l<2^32/\ w2n d<2^32.
Definition YkwL(vs:list(panSem.v 64)) (w:world) (v:panSem.v 64) (w':world) :=exists h l d q r,vs=[ValWord h;ValWord l;ValWord d] /\ v=panSem.RStruct[ValWord q;ValWord r] /\ w'=w/\ YZX(w2n h*2^32+w2n l) (w2n d)1(w2n q) (w2n r).
Definition YkwM(lo d h:word 64) (w:world) (l:env) (u:world) (a:N):Prop:=exists i q r,i<=32/\ YZX(w2n h*2^32+w2n lo) (w2n d) (2^i)q(w2n r) /\ q*2^i<2^32/\ l=[(strlit "i",ValWord(n2w i));(strlit "r",ValWord r);(strlit "q",ValWord(n2w(q*2^i)));(strlit "hi",ValWord h);(strlit "lo",ValWord lo);(strlit "d",ValWord d)] /\u=w/\ a+100*i<=3300.
Theorem YkwN F:@spec_ok F(strlit "div64by32") (tracked YkwK 4000 YkwL).
Proof.
apply(body_ok F[]30 _ _ _ _ _ specs_nil YkQr eq_refl).
intros vs w kx kr Sh((h&lo&d&->&H&L&D)&Hx&Hr). clear Sh.
unfold guestFn_div64by32;open_step;walk;try(apply Hx;unfold after in*;lia).
apply(Ye2(YkwM lo d h w)).
{ exists 32,0,h;split;[lia|]. split.
- apply Ykvq;[exact H|]. symmetry. apply N.div_unique with(r:=w2n lo);nia.
- split;[lia|]. split;[reflexivity|]. split;[reflexivity|unfold after;lia]. }
intros l u a(i&q&r&Le&P&Low&->&->&Pay);reduce;split;[apply Hx;unfold after in*;lia|split;intro G].
- assert(0<i)by(destruct(N.eq_dec i 0)as[->|];[exfalso;apply G;reflexivity|lia]).
rewrite YkQx by(unfold wrap;lia).
walk;try(apply Hx;unfold after in*;lia).
all:assert(I:i-1<32)by lia;pose proof(joined_value lo r w0 w1(i-1)I ltac:(pose proof(proj1 P);lia)Sh Sh0)as J;remember(word_or w0(word_or(word_and w1(word_and(n2w 1) (word_1comp(n2w 0)))) (n2w 0)))as t;assert(Pow:2^i=2^(i-1)*2)by(rewrite N.mul_comm,<-N.pow_succ_r';replace(N.succ(i-1))with i by lia;reflexivity);pose proof P as P';rewrite Pow in P';pose proof(division_bit _ _ _ _ _ _(N.pow_nonzero 2(i-1)ltac:(lia))P' (eq_sym(YkwJ(w2n h) (w2n lo)_ I)))as V;cbv zeta in V;rewrite<- J in V.
+apply Ytt in H1. cbn[word_cmp]in H1. rewrite YpD in H1.
apply Bool.negb_true_iff,N.ltb_ge in H1.
rewrite(proj2(N.leb_le _ _)H1)in V.
rewrite(q_push i q w2 H0 Le Low Sh1).
exists(i-1),(2*q+1),(t-d)%w. split;[lia|]. split;[rewrite sub_value by assumption;exact V|].
split.
*assert(U:q<2^(32-i)).
{ apply N.mul_lt_mono_pos_r with(p:=2^i);[pose proof(N.pow_nonzero 2 i ltac:(lia));lia|].
rewrite<-N.pow_add_r. replace(32-i+i)with 32 by lia. exact Low. }
assert(W:2^32=2^(32-i)*2^i)by(rewrite<-N.pow_add_r;f_equal;lia).
pose proof(N.mul_le_mono_r _ _(2^i) (ltac:(lia):q+1<=2^(32-i))). nia.
*split;[reflexivity|]. split;[reflexivity|unfold after in*;lia].
+apply YyW in H1. cbn[word_cmp]in H1. rewrite YpD in H1.
apply Bool.negb_false_iff,N.ltb_lt in H1.
rewrite(proj2(N.leb_gt _ _)H1)in V.
exists(i-1),(2*q),t. split;[lia|]. split;[exact V|].
replace(2*q*2^(i-1))with(q*2^i)by(rewrite Pow;ring).
split;[exact Low|]. split;[reflexivity|]. split;[reflexivity|unfold after in*;lia].
- apply YyW in G. rewrite QdKa.small_less in G by lia.
apply N.ltb_ge in G. assert(i=0)by lia. subst i.
split;[apply Hx;unfold after in*;lia|]. apply Hr;[unfold after in*;lia|].
exists h,lo,d,(n2w(q*2^0)),r. split;[reflexivity|]. split;[reflexivity|].
split;[reflexivity|]. rewrite small_word by(unfold wrap in*;lia).
rewrite N.pow_0_r,N.mul_1_r. exact P.
Qed.
End QdQJ.
Module QdQK.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN QA0 QBr.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QCE QDr QdQD QdQJ.
Definition radix32:N:=2^32.
Definition limb(a i:N) :=a/radix32^i mod radix32.
Lemma YkwO a i:limb a i<radix32.
Proof. unfold limb. apply N.mod_lt;discriminate. Qed.
Lemma YkwP a d i q r c s:YZX a d(radix32^(i+1))q r ->YZX(r*radix32+limb a i)d 1 c s ->YZX a d(radix32^i) (radix32*q+c)s/\ limb(a/d)i=c.
Proof.
intros P S. assert(C:c<radix32).
{ destruct P as[R _]. destruct S as[_ H]. rewrite N.div_1_r in H.
pose proof(YkwO a i). nia. }
rewrite N.pow_add_r,N.pow_1_r in P.
assert(Next:YZX a d(radix32^i) (radix32*q+c)s).
{ apply(Ykvr a d(radix32^i)radix32 q r(limb a i));try exact P;try reflexivity.
- apply N.pow_nonzero;discriminate.
- discriminate.
- destruct S as[_ E]. rewrite N.div_1_r in E. rewrite N.mul_comm. exact E.
- exact(proj1 S). }
split;[exact Next|]. destruct Next as[L E].
assert(Q:a/radix32^i/d=radix32*q+c)by(symmetry;apply N.div_unique with(r:=s);assumption).
unfold limb. rewrite N.Div0.div_div,(N.mul_comm d),<-N.Div0.div_div,Q.
rewrite N.add_comm,(N.mul_comm radix32),N.Div0.mod_add,N.mod_small by exact C. reflexivity.
Qed.
Definition cell(p:word 64) (i:N) := (p+n2w i*n2w 8)%w.
Definition YPD(w:world)p a low high:=forall i,low<=i ->i<high ->w2n(Ykb w p i)=limb a i.
Definition YkwQ(p q:word 64) :=forall i j,i<8 ->j<8 ->cell p i<>cell q j.
Definition YkwR a d(vs:list(panSem.v 64)) (w:world) :=exists q r u m v,vs=[ValWord q;ValWord r;ValWord u;ValWord(n2w m);ValWord v;ValWord(n2w 1)] /\ m<=8/\ a<radix32^m/\ 0<d/\ d<radix32/\ w2n(YgM w v)=d/\ YPD w u a 0 m/\ YPD w q 0 m 8/\ YkwQ q u/\ (forall i,i<8 ->r<>cell q i).
Definition YkwS a d(vs:list(panSem.v 64)) (w0:world) (_:panSem.v 64) (w:world) :=wg w=wg w0/\ exists q tail,vs=ValWord q::tail/\ YPD w q(a/d)0 8.
Definition YkwT(w0:world)E a d q u m(l:env) (w:world) (cost:N) :=wg w=wg w0/\ exists j c k,j<=m/\ YZX a d(radix32^j)c(w2n k) /\ YPD w q(a/d)j 8/\ YPD w u a 0 j/\ l=upd(strlit "j") (ValWord(n2w j)) (upd(strlit "k") (ValWord k)E) /\ cost+4100*j<=80000.
Definition short_table:specs:=[(strlit "div64by32",tracked YkwK 4000 YkwL)].
Lemma short_ok F:@specs_ok F short_table.
Proof. apply specs_cons;[apply YkwN|apply specs_nil]. Qed.
Theorem single_spec F a d:@spec_ok F(strlit "divmnu") (tracked(YkwR a d)YXo(YkwS a d)).
Proof.
apply(body_ok F short_table 40 _ _ _ _ _(short_ok F)YkRA eq_refl).
intros vs w kx kr Sh((q&r&u&m&v&->&M&A&D&B&V&U&Q&Sep&Out)&Hx&Hr). clear Sh.
unfold guestFn_divmnu,short_table;cbn[Yh body].
one_step;do 2(one_step;[fin Hx|]);one_step;one_step;[fin Hx|];split;intro First.
2:{ discriminate First. }
lwalk;fin Hx.
match goal with|- goes _ _(While _ _) ?l _ ?x _ _ _ _=>apply(Ye2(YkwT w l a d q u m))end.
{ split;[reflexivity|]. exists m,0,(n2w 0). split;[lia|]. split.
- apply Ykvq;[exact D|apply N.div_small;exact A].
- split.
+intros i I J. rewrite Q by lia. unfold limb.
assert(L:a/d<radix32^i).
{ apply N.Div0.div_lt_upper_bound.
assert(radix32^m<=radix32^i)by(apply N.pow_le_mono_r;[discriminate|lia]). nia. }
rewrite N.div_small by(pose proof(N.pow_nonzero radix32 i ltac:(discriminate));lia).
rewrite N.div_small by exact L. reflexivity.
+split;[exact U|]. split;[reflexivity|unfold after;lia]. }
intros l w1 cost(Glob&j&c&k&Le&P&T&Read&->&Pay);enter Hx.
- apply more_left in G;[|unfold wrap;lia].
lwalk;fin Hx.
+do 3 eexists. split;[reflexivity|]. rewrite V. split;[exact(proj1 P)|].
split;[change(w2n(Ykb w1 u(j-1))<radix32);rewrite Read by lia;apply YkwO|exact B].
+match goal with X:YkwL _ _ _ _|- _=>destruct X as(h1&l1&d1&q1&r1&Eq&Ret&W&QR);injection Eq as E1 E2 E3;subst h1 l1 d1;injection Ret as E4;subst l;subst w' end.
rewrite V in QR. change(YZX(w2n k*radix32+w2n(Ykb w1 u(j-1)))d 1(w2n q1) (w2n r1))in QR.
rewrite Read in QR by lia.
assert(J:j-1+1=j)by lia.
destruct(YkwP a d(j-1)c(w2n k)_ _ ltac:(rewrite J;exact P)QR)as[Next Val].
lwalk;fin Hx.
split;[exact Glob|]. exists(j-1),(radix32*c+w2n q1),r1. split;[lia|]. split;[exact Next|]. split.
*intros i I Y. rewrite YkR2 by lia. destruct(N.eqb_spec(j-1)i);[subst i;symmetry;exact Val|apply T;lia].
*split.
-- intros i I Y. rewrite<- Read by lia. unfold Ykb,YgM,stored;cbn[wm].
destruct(decide _)as[X|X];[exfalso;exact(Sep(j-1)i ltac:(lia)ltac:(lia)X)|reflexivity].
-- split;[reflexivity|unfold after in*;lia].
- apply YyW in G. cbn[word_cmp]in G. rewrite YpD in G.
rewrite small_word in G by(unfold wrap;lia). rewrite small_word in G by(unfold wrap;lia).
apply N.ltb_ge in G. assert(j=0)by lia. subst j.
lwalk;fin Hx. apply Hr;[unfold after,YXo,round_price in*;lia|].
split;[exact Glob|]. exists q. eexists. split;[reflexivity|]. intros i I Y. rewrite<-T by lia.
unfold Ykb,YgM,stored;cbn[wm]. destruct(decide _)as[X|X];[exfalso;exact(Out i Y X)|reflexivity].
Qed.
End QdQK.
Module QdQL.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN QA0 QBr.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QCE QdQK QdQI.
Lemma YkwU(a:word 64)b: (w2n a+wrap*b)/wrap=b.
Proof. rewrite N.mul_comm,N.div_add by(unfold wrap;discriminate).
rewrite N.div_small by apply Yi8. reflexivity. Qed.
Lemma YkwV(a:word 64)b i:limb(w2n a+wrap*b) (2+i)=limb b i.
Proof. unfold limb. rewrite N.pow_add_r,<-N.Div0.div_div.
change(radix32^2)with wrap;rewrite YkwU;reflexivity. Qed.
Lemma pair_low(a:word 64)b:limb(w2n a+wrap*b)0=w2n a mod radix32.
Proof.
unfold limb;rewrite N.pow_0_r,N.div_1_r.
change wrap with(radix32*radix32);rewrite<-N.mul_assoc,(N.mul_comm radix32(radix32*b)),N.Div0.mod_add;reflexivity.
Qed.
Lemma pair_high(a:word 64)b:limb(w2n a+wrap*b)1=w2n a/radix32.
Proof.
unfold limb;rewrite N.pow_1_r. change wrap with(radix32*radix32).
rewrite<-N.mul_assoc,(N.mul_comm radix32(radix32*b)),N.div_add by discriminate.
rewrite(N.mul_comm radix32 b),N.Div0.mod_add,N.mod_small by apply YkR6. reflexivity.
Qed.
Definition YkwW(vs:list(panSem.v 64)) (w:world) (_:panSem.v 64) (w':world):Prop:=forall p a b c d,vs=[ValWord p;Y8w a b c d] ->wg w'=wg w/\ YPD w' p(YxG a b c d)0 8/\ forall x,(forall i,i<8 ->cell p i<>x) ->YgM w' x=YgM w x.
Theorem YkwX F:@spec_ok F(strlit "u256_to_digits") (tracked YkR8 200 YkwW).
Proof.
apply(body_ok F[]30 _ _ _ _ _ specs_nil YkQt eq_refl).
intros vs w kx kr Sh(Few&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|x[|? ?]]];try discriminate Sh;try contradiction Few;clear Sh.
cbn[YkR8 four]in Few.
destruct x as[?|[|[[a]|?|? ?] [|[[b]|?|? ?] [|[[c]|?|? ?] [|[[d]|?|? ?] [|? ?]]]]]|? ?];try contradiction Few;clear Few.
unfold guestFn_u256_to_digits;open_step;fwalk;try(apply Hx;unfold after in*;lia).
apply Hr;[unfold after in*;lia|].
repeat match goal with H:ordinaryDomain _|- _=>clear H end.
repeat match goal with H:wordLang.word_sh ast.Lsr _ _=Some _|- _=>apply YkR5 in H end.
intros p' a' b' c' d' E;unfold Y8w in E;injection E as<- <- <- <- <-;split;[reflexivity|].
match goal with|-context[YPD ?W p]=>match W with context[stored(stored(stored(stored(stored(stored(stored(stored w p ?c0)_ ?c1)_ ?c2)_ ?c3)_ ?c4)_ ?c5)_ ?c6)_ ?c7]=>pose proof(YkR3 w p c0 c1 c2 c3 c4 c5 c6 c7)as At end end.
cbv zeta in At;destruct At as(A0&A1&A2&A3&A4&A5&A6&A7).
split.
- intros j _ Hj;assert(j=0\/j=1\/j=2\/j=3\/j=4\/j=5\/j=6\/j=7)as[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]by lia.
all:rewrite ?A0,?A1,?A2,?A3,?A4,?A5,?A6,?A7,?YkR4.
all:unfold YxG;change 18446744073709551616 with wrap.
all:try match goal with H:w2n ?x=_|-w2n ?x=_=>rewrite H end.
all:repeat match goal with|- _=limb(w2n ?x+wrap*?y) ?i=>let j:=eval compute in(i-2)in change(limb(w2n x+wrap*y)i)with(limb(w2n x+wrap*y) (2+j));rewrite(YkwV x y j)end.
all:try rewrite pair_low;try rewrite pair_high;try reflexivity.
+unfold limb;rewrite N.pow_0_r,N.div_1_r;reflexivity.
+unfold limb;rewrite N.pow_1_r,N.mod_small by apply YkR6;reflexivity.
- intros x Sep.
assert(S:p<>x/\ (p+n2w 8)%w<>x/\ (p+n2w 16)%w<>x/\ (p+n2w 24)%w<>x/\ (p+n2w 32)%w<>x/\ (p+n2w 40)%w<>x/\ (p+n2w 48)%w<>x/\ (p+n2w 56)%w<>x).
{ repeat split;[specialize(Sep 0 eq_refl)|specialize(Sep 1 eq_refl)|specialize(Sep 2 eq_refl)|specialize(Sep 3 eq_refl)|specialize(Sep 4 eq_refl)|specialize(Sep 5 eq_refl)|specialize(Sep 6 eq_refl)|specialize(Sep 7 eq_refl)];unfold cell in Sep;rewrite word_mul_n2w in Sep;cbn[N.mul Pos.mul]in Sep;try rewrite(proj1 WORD_ADD_0)in Sep;exact Sep. }
destruct S as(S0&S1&S2&S3&S4&S5&S6&S7).
unfold YgM,stored;cbn[wm];repeat(destruct(decide _);[contradiction|]);reflexivity.
Qed.
End QdQL.
Module QdQM.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN QA0 QBr.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QCE QdQK.
Definition YkwY(vs:list(panSem.v 64)) (w:world) (v:panSem.v 64) (w':world):Prop:=match vs with[panSem.Val(Word p);panSem.Val(Word n)]=>w'=w/\exists r,v=ValWord(n2w r) /\r<=w2n n/\(forall j,r<=j ->j<w2n n ->Ykb w p j=n2w 0) /\(0<r ->Ykb w p(r-1)<>n2w 0)|_=>False end.
Theorem YkwZ F:@spec_ok F(strlit "digits_len") (tracked word_pair 1000 YkwY).
Proof.
apply(body_ok F[]30 _ _ _ _ _ specs_nil YkQs eq_refl).
intros vs w kx kr Sh(Few&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh;unfold word_pair in Few.
unfold guestFn_digits_len;open_step.
rewrite<-(n2w_w2n n)in*;rewrite small_word in*by apply Yi8;set(m:=w2n n)in*;clearbody m;clear n.
assert(Vm:w2n(n2w m:word 64)=m)by(apply small_word;unfold wrap;lia);cbn[YkwY]in Hr;rewrite Vm in Hr.
apply(Ye2(count_state p w m)).
{ exists m;split;[lia|split;[reflexivity|split;[reflexivity|split;[lia|unfold after;lia]]]]. }
intros l u a(i&Le& -> & -> &Zero&Pay);reduce;split;[apply Hx;unfold after in*;lia|split;intro G].
- assert(0<i)by(destruct(N.eq_dec i 0)as[->|];[exfalso;apply G;reflexivity|lia]).
rewrite YkQx by(unfold wrap;lia).
walk;try(apply Hx;unfold after in*;lia).
+apply Hr;[unfold after in*;lia|split;[reflexivity|exists i;split;[reflexivity|split;[exact Le|split;[exact Zero|intros _;apply Ytt in H1;cbn[word_cmp]in H1;exact(YkR0 _ H1)]]]]].
+exists(i-1);split;[lia|split;[reflexivity|split;[reflexivity|split;[|unfold after in*;lia]]]].
intros j A B;destruct(N.eq_dec j(i-1))as[->|];[|apply Zero;lia].
match goal with H1:(if word_cmp NotEqual _ _ then _ else _)=_|- _=>apply YyW in H1;exact(YkR1 _ H1)end.
- assert(i=0)as ->by(destruct(N.eq_dec i 0)as[|D];[assumption|exfalso;apply YyW in G;cbn[word_cmp]in G;rewrite YpD in G;apply N.ltb_ge in G;rewrite small_word in G by(unfold wrap;lia);change(w2n(n2w 0:word 64))with 0 in G;lia]).
walk;try(apply Hx;unfold after in*;lia).
apply Hr;[unfold after in*;lia|split;[reflexivity|exists 0;split;[reflexivity|split;[lia|split;[exact Zero|lia]]]]].
Qed.
Lemma Ykwa a m r:a<radix32^m ->r<=m -> (forall j,r<=j ->j<m ->limb a j=0) ->a<radix32^r.
Proof.
revert r;induction m using N.peano_ind;intros r A R Z.
- assert(r=0)by lia;subst;exact A.
- destruct(N.eq_dec r(N.succ m))as[->|D];[exact A|].
apply IHm;[|lia|intros;apply Z;lia].
specialize(Z m ltac:(lia)ltac:(lia));unfold limb in Z.
rewrite N.mod_small in Z by(apply N.div_lt_upper_bound;[apply N.pow_nonzero;discriminate|rewrite N.pow_succ_r',N.mul_comm in A;exact A]).
pose proof(N.div_mod a(radix32^m) (N.pow_nonzero radix32 m ltac:(discriminate))).
pose proof(N.mod_lt a(radix32^m) (N.pow_nonzero radix32 m ltac:(discriminate))).
rewrite Z,N.mul_0_r in*;lia.
Qed.
Lemma Ykwb w p a m r:a<radix32^m ->YPD w p a 0 m ->r<=m -> (forall j,r<=j ->j<m ->Ykb w p j=n2w 0) -> (0<r ->Ykb w p(r-1)<>n2w 0) ->a<radix32^r/\ (0<r ->radix32^(r-1)<=a).
Proof.
intros A D R Z T;split.
- eapply Ykwa;[exact A|exact R|]. intros j L U.
rewrite<-(D j ltac:(lia)U),Z by assumption;reflexivity.
- intro P;destruct(N.le_gt_cases(radix32^(r-1))a)as[L|L];[exact L|].
exfalso;apply T;[exact P|]. apply word_eq_w2n;rewrite D by lia.
unfold limb;rewrite N.div_small by lia;reflexivity.
Qed.
Lemma Ykwc w p d r:0<d ->d<2^34 ->YPD w p d 0 8 ->r<=8 -> (forall j,r<=j ->j<8 ->Ykb w p j=n2w 0) -> (0<r ->Ykb w p(r-1)<>n2w 0) -> (r=1/\ d<radix32) \/ (r=2/\ radix32<=d/\ 1<=limb d 1<=3).
Proof.
intros P B D R Z T.
destruct(Ykwb w p d 8 r ltac:(change(d<2^256);lia)D R Z T)as[U L].
assert(0<r)by(destruct(N.eq_dec r 0)as[->|];[change(d<1)in U;lia|lia]).
specialize(L H).
assert(r<=2).
{ destruct(N.le_gt_cases r 2);[assumption|].
assert(radix32^2<=radix32^(r-1))by(apply N.pow_le_mono_r;[discriminate|lia]).
change(2^64<=radix32^(r-1))in H1;lia. }
destruct(N.eq_dec r 1)as[->|];[left;split;[reflexivity|exact U]|].
assert(r=2)by lia;subst r;right;split;[reflexivity|].
change(radix32<=d)in L;split;[exact L|].
unfold limb;rewrite N.pow_1_r.
assert(d/radix32<4)by(apply N.div_lt_upper_bound;[discriminate|exact B]).
rewrite N.mod_small by(unfold radix32 in*;lia).
split;[apply N.div_le_lower_bound;[discriminate|rewrite N.mul_1_r;exact L]|lia].
Qed.
End QdQM.
Module QdQN.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN QA0 QBr.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QCE QdQK.
Definition area(base:word 64) (off:N):=(base+n2w off)%w.
Lemma Ykwd base x y i j:x+8*i<1024 ->y+8*j<1024 ->x+8*i<>y+8*j ->cell(area base x)i<>cell(area base y)j.
Proof.
intros A B H E. unfold cell,area in E.
rewrite !word_mul_n2w,<-!WORD_ADD_ASSOC,!word_add_n2w in E.
apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n)in E.
rewrite !small_word in E by(unfold wrap;lia);lia.
Qed.
Lemma Ykwe w p i c q j:cell p i<>cell q j ->Ykb(stored w(cell p i)c)q j=Ykb w q j.
Proof.
unfold Ykb,YgM,stored,cell;cbn[wm]. intro D;destruct(decide _);[contradiction|reflexivity].
Qed.
Definition Ykwf base w a d:=wg w(strlit "u256_ws")=Some(ValWord base) /\ YPD w(area base 424)a 0 8/\ YPD w(area base 560)d 0 8.
Definition cleared base w a d m:=Ykwf base w a d/\ YPD w(area base 216)0 0 m.
Lemma Ykwg base w a d i:i<16 ->cleared base w a d i ->cleared base(stored w(cell(area base 216)i) (n2w 0))a d(i+1).
Proof.
intros I((G&U&V)&Q);split.
- split;[exact G|];split;intros j L B;rewrite Ykwe by(apply Ykwd;lia);auto.
- intros j L B;unfold cell;rewrite YkR2 by lia.
destruct(N.eqb_spec i j);[|apply Q;lia].
unfold limb;rewrite N.Div0.div_0_l;reflexivity.
Qed.
Lemma Ykwh base w a d i:i<8 ->cleared base w a d 16 ->cleared base(stored w(cell(area base 352)i) (n2w 0))a d 16.
Proof.
intros I((G&U&V)&Q);split;[split;[exact G|split]|];intros j L B;rewrite Ykwe by(apply Ykwd;lia);auto.
Qed.
Definition Ykwi base m n:=[ValWord(area base 216);ValWord(area base 352);ValWord(area base 424);ValWord(n2w m);ValWord(area base 560);ValWord(n2w n)].
Definition Ykwj a d n(vs:list(panSem.v 64))w:=exists base m,vs=Ykwi base m n/\ cleared base w a d 16/\ m<=8/\ n<=m/\ a<radix32^m/\ 0<d/\ d<2^34/\ ((n=1/\ d<radix32) \/ (n=2/\ radix32<=d/\ 1<=limb d 1<=3)).
Lemma Ykwk a d vs w:Ykwj a d 1 vs w ->YkwR a d vs w.
Proof.
intros(base&m&->&((G&U&V)&Q)&M&L&A&D&B&[(E&S)|(E&_) ]);[|discriminate].
exists(area base 216),(area base 352),(area base 424),m,(area base 560).
split;[reflexivity|]. split;[exact M|]. split;[exact A|]. split;[exact D|]. split;[exact S|].
split.
- specialize(V 0 ltac:(lia)eq_refl);unfold Ykb,limb in V.
rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0),N.pow_0_r,N.div_1_r,N.mod_small in V by exact S;exact V.
- split;[intros j J K;apply U;lia|]. split;[intros j J K;apply Q;lia|].
split;[intros i j I J;apply Ykwd;lia|].
intros i I;pose proof(Ykwd base 352 216 0 i ltac:(lia)ltac:(lia)ltac:(lia))as X.
unfold cell in X;rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0)in X;exact X.
Qed.
Import QDr.
Definition ws_any a d(vs:list(panSem.v 64))w:=exists n,Ykwj a d n vs w.
Theorem ws_cases F a d: @spec_ok F(strlit "divmnu") (tracked(Ykwj a d 2)YXo(YkwS a d)) -> @spec_ok F(strlit "divmnu") (tracked(ws_any a d)YXo(YkwS a d)).
Proof.
intros Two ps body sh Decl s w vs kx kr M W L Sh((n&X)&Hx&Hr).
assert(n=1 \/n=2)by(destruct X as(?&?&?&?&?&?&?&?&?&[(?&_)|(?&_)]);auto).
destruct H as[->| ->].
- exact(single_spec F a d ps body sh Decl s w vs kx kr M W L Sh(conj(Ykwk _ _ _ _ X) (conj Hx Hr))).
- exact(Two ps body sh Decl s w vs kx kr M W L Sh(conj X(conj Hx Hr))).
Qed.
End QdQN.
Module QdQO.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN QA0 QBr.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QCE QDr QdJK QdQK QdQI QdQL QdQM QdQN Qa1S.
Definition keep_read:=tracked(fun _ _=>True)100(fun _ w _ w'=>w'=w).
Lemma keep_read_ok F:@spec_ok F(strlit "digits_to_u256")keep_read.
Proof.
apply(body_ok F[]30 _ _ _ _ _ specs_nil YkRG eq_refl).
intros vs w kx kr Sh(_&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|? ?]];try discriminate Sh.
unfold guestFn_digits_to_u256;open_step;fwalk;try(apply Hx;unfold after in*;lia).
apply Hr;[unfold after;lia|reflexivity].
Qed.
Definition exact_calls a d:specs:=[(strlit "u256_to_digits",tracked YkR8 200 YkwW); (strlit "digits_len",tracked word_pair 1000 YkwY); (strlit "divmnu",tracked(ws_any a d)YXo(YkwS a d)); (strlit "digits_to_u256",keep_read)].
Definition two_case F a d:=@spec_ok F(strlit "divmnu") (tracked(Ykwj a d 2)YXo(YkwS a d)).
Lemma exact_calls_ok F a d:two_case F a d -> @specs_ok F(exact_calls a d).
Proof.
intro T;apply specs_cons;[apply YkwX|apply specs_cons;[apply YkwZ|apply specs_cons;[apply ws_cases;exact T|apply specs_cons;[apply keep_read_ok|apply specs_nil]]]].
Qed.
Definition exact_args base a d(vs:list(panSem.v 64))w:=vs=[ValWord(area base 424);ValWord(n2w 8);word256(n2w d)] /\ wg w(strlit "u256_ws")=Some(ValWord base) /\ YPD w(area base 424)a 0 8/\ a<2^256/\ 0<d/\ d<2^34/\ d<=a.
Definition exact_result base a d(_:list(panSem.v 64)) (w:world) (_:panSem.v 64)w':=wg w' (strlit "u256_ws")=Some(ValWord base) /\ YPD w' (area base 216) (a/d)0 8.
Definition clear_state E base a d n target(l:env) (w:world) (k:N):Prop:=exists i,i<=n/\ l=upd(strlit "i") (ValWord(n2w i))E/\ k+60*(n-i)<=target/\ cleared base w a d(if n=?16 then i else 16).
Lemma digits_spec F base a d:two_case F a d -> @spec_ok F(strlit "digits_divmod") (tracked(exact_args base a d)YkRO(exact_result base a d)).
Proof.
intro T;apply(body_ok F(exact_calls a d)40 _ _ _ _ _(exact_calls_ok F a d T)YkRF eq_refl).
intros vs w kx kr Sh((->&Glob&Read&A&D&B&AD)&Hx&Hr);clear Sh.
unfold guestFn_digits_divmod,exact_calls,keep_read;cbn[Yh body].
lwalk;fin2 Hx.
1,2:vm_compute;discriminate.
rewrite Glob in H,H0,H1;injection H as<-;injection H0 as<-;injection H1 as<-.
destruct(H3(area base 560) (n2w d) (n2w 0) (n2w 0) (n2w 0)eq_refl)as(GG&VV&Frame).
assert(E:YxG(n2w d) (n2w 0) (n2w 0) (n2w 0)=d).
{ unfold YxG;rewrite small_word by(unfold wrap;lia);rewrite N.add_0_r;reflexivity. }
rewrite E in VV.
assert(UU:YPD w' (area base 424)a 0 8).
{ intros j L U. unfold Ykb. rewrite Frame;[apply Read;lia|intros i I;apply Ykwd;lia]. }
match goal with X:YkwY _ w' _ ?u,Y:YkwY _ ?u _ _|- _=>destruct Y as(->&m&Em&M&Zm&Tm);destruct X as(->&n&En&N&Zn&Tn);injection Em as ->;injection En as ->end.
change(w2n(n2w 8:word 64))with 8 in*.
destruct(Ykwb _ _ a 8 m A UU M Zm Tm)as(Ma&_).
destruct(Ykwb _ _ d 8 n ltac:(change(d<2^256);lia)VV N Zn Tn)as(_&Nd).
pose proof(Ykwc _ _ d n D B VV N Zn Tn)as Cases.
assert(NM:n<=m).
{ destruct(N.le_gt_cases n m);[assumption|].
assert(radix32^m<=radix32^(n-1))by(apply N.pow_le_mono_r;[discriminate|lia]).
specialize(Nd ltac:(lia));lia. }
match goal with|- goes _ _(While _ _) ?l _ ?x _ _ _ _=>apply(Ye2(clear_state l base a d 16 5000))end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[split;[rewrite GG;exact Glob|auto]|intros j L U;change(j<0)in U;lia]. }
intros l u e(i&Li&->&Pay&Cl);enter2 Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin2 Hx.
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in*;lia|apply Ykwg;assumption]]]. }
apply YyW in G;cbn[word_cmp]in G;rewrite YpD in G;apply N.ltb_ge in G.
rewrite !small_word in G by(unfold wrap;lia). assert(i=16)by lia;subst i.
clear G;lwalk;fin2 Hx.
{ match goal with L:(if word_cmp Lower _ _ then _ else _)<>n2w 0|- _=>apply more_up in L;unfold wrap;lia end. }
match goal with|- goes _ _(While _ _) ?l _ ?x _ _ _ _=>apply(Ye2(clear_state l base a d 8 8000))end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after in*;lia|exact Cl]]]. }
intros l' u' e' (j&Lj&->&Pay'&Cl');enter2 Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin2 Hx.
exists(j+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in*;lia|apply Ykwh;assumption]]]. }
clear G;lwalk;fin2 Hx.
{ exists n,(base),m. split;[reflexivity|]. split;[exact Cl'|]. auto 8. }
apply Hr;[unfold after,YkRO,YXo,round_price in*;lia|].
subst w'1.
match goal with Y:YkwS _ _ _ _ _ _|- _=>destruct Y as(Keep&q&tail&Eq&Ans);injection Eq as<- _ end.
split;[rewrite Keep;exact(proj1(proj1 Cl'))|exact Ans].
Qed.
End QdQO.
Module QdQP.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN QA0 QBr.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QCE QDr QdJK QdQI Qa1S Q3M.
Definition Ykwl a b c d x(vs:list(panSem.v 64)) (_:world) :=vs=[Y8w a b c d;word256 x].
Definition Ykwm a b c d(x:word 64) (_:list(panSem.v 64)) (w:world) (v:panSem.v 64)w' :=w'=w/\ ((v=ValWord(n2w 1) /\ YxG a b c d<w2n x) \/ (v=ValWord(n2w 0) /\ w2n x<=YxG a b c d)).
Lemma Ykwn a b c d(x:word 64): (b<>n2w 0 \/c<>n2w 0 \/d<>n2w 0) ->w2n x<=YxG a b c d.
Proof.
intros H. pose proof(Yi8 x)as L. unfold wrap in L.
assert(P:forall z:word 64,z<>n2w 0 ->0<w2n z).
{ intros z Z;destruct(N.eq_dec(w2n z)0)as[E|];[exfalso;apply Z;rewrite<- (n2w_w2n z),E;reflexivity|lia]. }
unfold YxG;destruct H as[N|[N|N]];apply P in N;lia.
Qed.
Lemma Ykwo F a b c d x:@spec_ok F(strlit "u256_lt") (tracked(Ykwl a b c d x)100(Ykwm a b c d x)).
Proof.
apply(body_ok F[]40 _ _ _ _ _ specs_nil YkRH eq_refl).
intros vs w kx kr Sh(->&Hx&Hr);clear Sh.
unfold guestFn_u256_lt,Y8w,word256,zw;cbn[Yh body];lwalk;try(apply Hx;unfold after;lia).
all:apply Hr;[unfold after;lia|split;[reflexivity|]].
all:repeat match goal with|E:(if word_cmp NotEqual ?t _ then _ else _)<>_|- _=>apply Ytt in E;apply YkR0 in E|E:(if word_cmp NotEqual ?t _ then _ else _)=_|- _=>apply YyW in E;apply YkR1 in E;subst t|E:(if word_cmp Lower _ _ then _ else _)<>_|- _=>apply Ytt in E;cbn[word_cmp]in E;rewrite YpD in E;apply N.ltb_lt in E|E:(if word_cmp Lower _ _ then _ else _)=_|- _=>apply YyW in E;cbn[word_cmp]in E;rewrite YpD in E;apply N.ltb_ge in E end.
all:try solve[match goal with E:w2n ?y<w2n _|- _=>change(w2n y<0)in E;lia end].
all:try solve[right;split;[reflexivity|apply Ykwn;auto]].
all:change(YxG a(n2w 0) (n2w 0) (n2w 0))with(w2n a+0);rewrite N.add_0_r;first[left;split;[reflexivity|assumption]|right;split;[reflexivity|assumption]].
Qed.
End QdQP.
Module QdQQ.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN QA0 QBr.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QCE QDr QdJK QdQK QdQI Qa0g.
Lemma Ykwp(x y:word 64):w2n x<radix32 ->w2n y<radix32 ->w2n(word_or x(word_or(word_lsl y 32) (n2w 0)))=w2n x+w2n y*radix32.
Proof.
intros A B. rewrite<- (n2w_w2n y)at 1;rewrite word_lsl_n2w. change(dimindex 64-1)with 63.
cbn[N.ltb N.compare Pos.compare Pos.compare_cont].
unfold word_or. change(w2n(n2w 0:word 64))with 0.
rewrite N.lor_0_r,n2w_w2n. change(2^32)with radix32.
rewrite(small_word(w2n y*radix32))by(unfold wrap,radix32 in*;lia).
unfold radix32;rewrite pack_lanes by exact A. rewrite small_word by(unfold wrap,radix32 in*;lia).
reflexivity.
Qed.
Lemma Ykwq a i:a/radix32^i=limb a i+radix32*(a/radix32^(i+1)).
Proof.
unfold limb;rewrite N.pow_add_r,N.pow_1_r,<-N.Div0.div_div.
rewrite N.add_comm. apply N.div_mod;discriminate.
Qed.
Lemma Ykwr a:a<2^256 ->a=(limb a 0+limb a 1*radix32)+wrap*((limb a 2+limb a 3*radix32)+wrap*((limb a 4+limb a 5*radix32)+wrap*(limb a 6+limb a 7*radix32))).
Proof.
intros B. pose proof(Ykwq a 0)as E.
rewrite N.pow_0_r,N.div_1_r in E.
do 7(cbn[N.add Pos.add Pos.succ Pos.add_carry]in E;rewrite(Ykwq a _)in E).
cbn[N.add Pos.add Pos.succ Pos.add_carry]in E.
rewrite N.div_small in E by exact B. unfold wrap,radix32 in*;lia.
Qed.
Definition read_args a(vs:list(panSem.v 64))w:=exists p,vs=[ValWord p] /\ YPD w p a 0 8/\ a<2^256.
Definition read_result a(_:list(panSem.v 64)) (w:world) (v:panSem.v 64)w' :=w'=w/\ exists b c d e,v=Y8w b c d e/\ YxG b c d e=a.
Lemma Ykws a w p i:YPD w p a 0 8 ->i+1<8 ->w2n(word_or(Ykb w p i) (word_or(word_lsl(Ykb w p(i+1))32) (n2w 0)))=limb a i+limb a(i+1)*radix32.
Proof.
intros D U. rewrite Ykwp;rewrite !D by lia;try apply YkwO;reflexivity.
Qed.
Lemma Ykwt F a:@spec_ok F(strlit "digits_to_u256") (tracked(read_args a)100(read_result a)).
Proof.
apply(body_ok F[]30 _ _ _ _ _ specs_nil YkRG eq_refl).
intros vs w kx kr Sh((p&->&D&B)&Hx&Hr);clear Sh.
unfold guestFn_digits_to_u256;open_step;fwalk;try(apply Hx;unfold after in*;lia).
apply Hr;[unfold after;lia|].
unfold read_result;split;[reflexivity|]. do 4 eexists;split;[reflexivity|].
repeat match goal with H:wordLang.word_sh ast.Lsl _ _=Some ?y|- _=>apply YkQy in H;[subst y|reflexivity]end.
pose proof(Ykws a w p 0 D eq_refl)as L0.
pose proof(Ykws a w p 2 D eq_refl)as L2.
pose proof(Ykws a w p 4 D eq_refl)as L4.
pose proof(Ykws a w p 6 D eq_refl)as L6.
unfold Ykb in L0,L2,L4,L6.
rewrite !word_mul_n2w in L0,L2,L4,L6.
cbn[N.add Pos.add Pos.succ Pos.add_carry N.mul Pos.mul]in L0,L2,L4,L6.
rewrite(proj1 WORD_ADD_0)in L0.
change(w2n(n2w 32:word 64))with 32.
unfold YxG;rewrite L0,L2,L4,L6;symmetry;exact(Ykwr a B).
Qed.
End QdQQ.
Module QdQR.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN QA0 QBr.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QCE QdQD Qa0g.
Lemma joined_value(lo r u v:word 64)i:i<64 ->w2n r<2^63 ->wordLang.word_sh ast.Lsl r(w2n(n2w 1:word 64))=Some u ->wordLang.word_sh ast.Lsr lo(w2n(n2w i:word 64))=Some v ->w2n(word_or u(word_or(word_and v(word_and(n2w 1) (word_1comp(n2w 0)))) (n2w 0))) =2*w2n r+(w2n lo/2^i mod 2).
Proof.
intros I R S T. change(Some(word_lsl r 1)=Some u)in S. injection S as<-.
rewrite small_word in T by(unfold wrap;lia). unfold wordLang.word_sh in T.
replace(dimindex 64<=?i)with false in T by(symmetry;apply N.leb_gt;change(i<64);lia).
rewrite Bool.andb_false_r in T. change(Some(word_lsr lo i)=Some v)in T. injection T as<-.
replace(word_and(n2w 1) (word_1comp(n2w 0:word 64)))with(n2w 1:word 64)by(vm_compute;reflexivity).
assert(A:w2n lo/2^i<wrap).
{ eapply N.le_lt_trans;[apply N.Div0.div_le_upper_bound|exact(Yi8 lo)].
assert(2^i<>0)by(apply N.pow_nonzero;lia). nia. }
pose proof(N.mod_lt(w2n lo/2^i)2 ltac:(lia))as B.
rewrite<- (n2w_w2n r)at 1. rewrite word_lsl_n2w,word_lsr_n2w_div.
unfold word_or,word_and. change(w2n(n2w 0:word 64))with 0.
change(w2n(n2w 1:word 64))with(N.ones 1).
change(dimindex 64-1<?1)with false. cbv iota.
rewrite N.lor_0_r,(small_word _ A),N.land_ones.
change(2^1)with 2. repeat(rewrite(small_word(w2n lo/2^i mod 2))by(unfold wrap in*;lia)). rewrite(small_word(w2n r*2))by(unfold wrap in*;lia).
rewrite N.lor_comm, (pack_lanes _ _ 1 B). rewrite small_word by(unfold wrap in*;lia). lia.
Qed.
Lemma q_push i q t:0<i ->i<=64 ->q*2^i<2^64 ->wordLang.word_sh ast.Lsl(n2w 1:word 64) (w2n(n2w(i-1):word 64))=Some t ->word_or(n2w(q*2^i)) (word_or t(n2w 0))=n2w((2*q+1)*2^(i-1)).
Proof.
intros I J L S. rewrite small_word in S by(unfold wrap;lia).
apply YkQy in S;[subst t|lia]. rewrite word_lsl_n2w.
change(dimindex 64-1)with 63. destruct(N.ltb_spec 63(i-1));[lia|].
assert(A:2^(i-1)<2^i)by(apply N.pow_lt_mono_r;lia).
assert(B:2^i<=2^64)by(apply N.pow_le_mono_r;lia).
rewrite N.mul_1_l. unfold word_or. change(w2n(n2w 0:word 64))with 0.
rewrite N.lor_0_r,!small_word by(unfold wrap in*;lia).
rewrite n2w_w2n,small_word by(unfold wrap in*;lia). rewrite N.lor_comm. rewrite(pack_lanes _ q _ A).
replace(q*2^i)with(q*(2*2^(i-1)))by(rewrite<-N.pow_succ_r';replace(N.succ(i-1))with i by lia;reflexivity).
f_equal;ring.
Qed.
Definition Ykwu(vs:list(panSem.v 64)) (_:world) :=exists x d,vs=[ValWord x;ValWord d] /\ 0<w2n d/\ w2n d<=2^63.
Definition Ykwv(vs:list(panSem.v 64)) (w:world) (v:panSem.v 64) (w':world) :=exists x d q r,vs=[ValWord x;ValWord d] /\ v=panSem.RStruct[ValWord q;ValWord r] /\ w'=w/\ YZX(w2n x) (w2n d)1(w2n q) (w2n r).
Definition Ykww(x d:word 64) (w:world) (l:env) (u:world) (a:N):Prop:=exists i q r,i<=64/\ YZX(w2n x) (w2n d) (2^i)q(w2n r) /\ q*2^i<2^64/\ l=[(strlit "i",ValWord(n2w i));(strlit "r",ValWord r);(strlit "q",ValWord(n2w(q*2^i)));(strlit "a",ValWord x);(strlit "b",ValWord d)] /\u=w/\ a+100*i<=6500.
Theorem Ykwx F:@spec_ok F(strlit "udivmod") (tracked Ykwu 7000 Ykwv).
Proof.
apply(body_ok F[]40 _ _ _ _ _ specs_nil QdJK.YkRI eq_refl).
intros vs w kx kr Sh((lo&d&->&H&D)&Hx&Hr). clear Sh.
unfold guestFn_udivmod;open_step;walk;try(apply Hx;unfold after in*;lia).
{ apply Ytt in H0. cbn[word_cmp]in H0. apply bool_decide_spec in H0. subst d. change(0<0)in H. lia. }
{ match goal with X:context[word_cmp Lower _ _] |- _=>apply Ytt in X;cbn[word_cmp]in X;rewrite YpD in X;apply N.ltb_lt in X end.
apply Hr;[unfold after;lia|]. exists lo,d,(n2w 0),lo. split;[reflexivity|]. split;[reflexivity|].
split;[reflexivity|]. apply Ykvq;[assumption|apply N.div_1_r]. }
apply(Ye2(Ykww lo d w)).
{ exists 64,0,(n2w 0). split;[lia|]. split.
- apply Ykvq;[exact H|]. apply N.div_small. exact(Yi8 lo).
- split;[lia|]. split;[reflexivity|]. split;[reflexivity|unfold after;lia]. }
intros l u a(i&q&r&Le&P&Low&->&->&Pay);reduce;split;[apply Hx;unfold after in*;lia|split;intro G].
- assert(Pos:0<i)by(destruct(N.eq_dec i 0)as[->|];[exfalso;apply G;reflexivity|lia]).
rewrite YkQx by(unfold wrap;lia).
walk;try(apply Hx;unfold after in*;lia).
all:match goal with X:context[word_cmp NotLower _ _] |- _=>rename X into Cond end.
all:assert(I:i-1<64)by lia;pose proof(joined_value lo r w0 w1(i-1)I ltac:(pose proof(proj1 P);lia)Sh Sh0)as J;remember(word_or w0(word_or(word_and w1(word_and(n2w 1) (word_1comp(n2w 0)))) (n2w 0)))as t;assert(Pow:2^i=2^(i-1)*2)by(rewrite N.mul_comm,<-N.pow_succ_r';replace(N.succ(i-1))with i by lia;reflexivity);pose proof P as P';rewrite Pow in P';pose proof(division_bit _ _ _ _ _ _(N.pow_nonzero 2(i-1)ltac:(lia))P' (eq_refl: (w2n lo/2^(i-1))mod 2=(w2n lo/2^(i-1))mod 2))as V;cbv zeta in V;rewrite<- J in V.
+apply Ytt in Cond. cbn[word_cmp]in Cond. rewrite YpD in Cond.
apply Bool.negb_true_iff,N.ltb_ge in Cond.
rewrite(proj2(N.leb_le _ _)Cond)in V.
rewrite(q_push i q w2 Pos Le Low Sh1).
exists(i-1),(2*q+1),(t-d)%w. split;[lia|]. split;[rewrite sub_value by assumption;exact V|].
split.
*assert(U:q<2^(64-i)).
{ apply N.mul_lt_mono_pos_r with(p:=2^i);[pose proof(N.pow_nonzero 2 i ltac:(lia));lia|].
rewrite<-N.pow_add_r. replace(64-i+i)with 64 by lia. exact Low. }
assert(W:2^64=2^(64-i)*2^i)by(rewrite<-N.pow_add_r;f_equal;lia).
pose proof(N.mul_le_mono_r _ _(2^i) (ltac:(lia):q+1<=2^(64-i))). nia.
*split;[reflexivity|]. split;[reflexivity|unfold after in*;lia].
+apply YyW in Cond. cbn[word_cmp]in Cond. rewrite YpD in Cond.
apply Bool.negb_false_iff,N.ltb_lt in Cond.
rewrite(proj2(N.leb_gt _ _)Cond)in V.
exists(i-1),(2*q),t. split;[lia|]. split;[exact V|].
replace(2*q*2^(i-1))with(q*2^i)by(rewrite Pow;ring).
split;[exact Low|]. split;[reflexivity|]. split;[reflexivity|unfold after in*;lia].
- apply YyW in G. rewrite QdKa.small_less in G by lia.
apply N.ltb_ge in G. assert(i=0)by lia. subst i.
split;[apply Hx;unfold after in*;lia|]. apply Hr;[unfold after in*;lia|].
exists lo,d,(n2w(q*2^0)),r. split;[reflexivity|]. split;[reflexivity|].
split;[reflexivity|]. rewrite small_word by(unfold wrap in*;lia).
rewrite N.pow_0_r,N.mul_1_r. exact P.
Qed.
End QdQR.
Module QdQS.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN QA0 QBr Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QDr QCE Qa1S QgM QdQI.
Lemma Ykwy(a b:word 64):word_or a b=n2w 0<->a=n2w 0/\ b=n2w 0.
Proof.
split;[|intros[-> ->];reflexivity].
intro E;apply(f_equal w2n)in E;unfold word_or in E;change(w2n(n2w 0:word 64))with 0 in E.
rewrite small_word in E by(apply(Yb4s _ _ 64 eq_refl);[exact(w2n_lt a)|exact(w2n_lt b)]).
apply N.lor_eq_0_iff in E as[A B];split;[rewrite<- (n2w_w2n a),A|rewrite<- (n2w_w2n b),B];reflexivity.
Qed.
Lemma Ykwz(a b c d:word 64):word_or a(word_or b(word_or c(word_or d(n2w 0))))=n2w 0<->YxG a b c d=0.
Proof.
rewrite !Ykwy. unfold YxG.
split;[intros(->&->&->&->&_);reflexivity|].
intro H;repeat split;apply word_eq_w2n;change(w2n(n2w 0:word 64))with 0;lia.
Qed.
Definition Ykx0(vs:list(panSem.v 64)) (_:world)v(_:world) :=forall x,vs=[ValWord x] ->v=word256 x.
Definition Ykx1:=tracked(fun _ _=>True)100 Ykx0.
Lemma from_spec F:@spec_ok F(strlit "u256_from_word")Ykx1.
Proof.
apply(body_ok F[]5 _ _ _ _ _ specs_nil YaJW eq_refl).
intros vs w kx kr Sh(_&Hx&Hr).
destruct vs as[|[[x]|?|? ?] [|? ?]];try discriminate Sh.
unfold guestFn_u256_from_word;open_step;walk;try(apply Hx;unfold after in*;lia).
apply Hr;[unfold after;lia|intros y E;injection E as<-;reflexivity].
Qed.
Definition Ykx2(vs:list(panSem.v 64)) (_:world) (v:panSem.v 64) (_:world) :=forall a b c d,vs=[Y8w a b c d] ->exists z,v=ValWord z/\ (z=n2w 0<->YxG a b c d<>0).
Definition Ykx3:=tracked(fun _ _=>True)100 Ykx2.
Lemma Ykx4 F:@spec_ok F(strlit "u256_is_zero")Ykx3.
Proof.
apply(body_ok F[]5 _ _ _ _ _ specs_nil YaJX eq_refl).
intros vs w kx kr Sh(_&Hx&Hr).
destruct vs as[|[|xs|] [|? ?]];try discriminate Sh.
destruct xs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|[[c]|?|? ?] [|[[d]|?|? ?] [|? ?]]]]];try discriminate Sh.
unfold guestFn_u256_is_zero;open_step;lwalk;try(apply Hx;unfold after in*;lia).
assert(O:wordLang.word_op Or[a;b;c;d]=Some(word_or a(word_or b(word_or c(word_or d(n2w 0))))))by reflexivity.
rewrite O;lwalk;try(apply Hx;unfold after in*;lia).
all:apply Hr;[unfold after;lia|intros x y u v E;unfold Y8w in E;injection E as<- <- <- <-;eexists;split;[reflexivity|]].
all:rewrite<-Ykwz;cbn[word_cmp]in H.
all:destruct(bool_decide _)eqn:Z;[apply bool_decide_spec in Z|assert(NZ:word_or a(word_or b(word_or c(word_or d(n2w 0))))<>n2w 0)by(intro Y;match type of Z with ?b=false=>assert(b=true)by(apply bool_decide_spec;exact Y)end;congruence)].
all:assert(Nz:(n2w 1:word 64)<>n2w 0)by(intro Y;apply(f_equal w2n)in Y;discriminate);intuition congruence.
Qed.
End QdQS.
Module QdQT.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN QA0 QBr.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QCE QDr QdJK QdQI QdQL QdQQ QdQN QdQO QdQP QdQR QdQD Qa1S Q3M QdQS.
Definition flex_digits a d:spec:=fun vs w kx kr=>exists base,tracked(exact_args base a d)YkRO(exact_result base a d)vs w kx kr.
Definition both_calls a b c d x:specs:=[ (strlit "u256_lt",tracked(Ykwl a b c d x)100(Ykwm a b c d x)); (strlit "udivmod",tracked Ykwu 7000 Ykwv); (strlit "u256_to_digits",tracked YkR8 200 YkwW); (strlit "digits_divmod",flex_digits(YxG a b c d) (w2n x)); (strlit "digits_to_u256",tracked(read_args(YxG a b c d/w2n x))100(read_result(YxG a b c d/w2n x)))].
Lemma both_calls_ok F a b c d x:two_case F(YxG a b c d) (w2n x) -> @specs_ok F(both_calls a b c d x).
Proof.
intro T;apply specs_cons;[apply Ykwo|apply specs_cons;[apply Ykwx|apply specs_cons;[apply YkwX|apply specs_cons;[|apply specs_cons;[apply Ykwt|apply specs_nil]]]]].
intros ps body sh Decl s w vs kx kr M W L Sh(base&H).
exact(digits_spec F base _ _ T ps body sh Decl s w vs kx kr M W L Sh H).
Qed.
Definition result_pair n(_:list(panSem.v 64)) (_:world) (v:panSem.v 64) (_:world):=exists a b c d r s t u,v=panSem.RStruct[ValWord a;ValWord b;ValWord c;ValWord d;r;s;t;u] /\ YxG a b c d=n.
Ltac together:=repeat first[match goal with H:(if word_cmp Equal(n2w _) (n2w 1)then _ else _)=_|- _=>discriminate H|H:(if word_cmp Equal(n2w 0) (n2w 1)then _ else _)<>_|- _=>exfalso;apply H;reflexivity end|exact I|progress intros|fields|open_tracked|one_step|wide|match goal with|- _/\ _=>split end].
Lemma both_value F a b c d x:0<w2n x ->w2n x<2^34 ->two_case F(YxG a b c d) (w2n x) -> @spec_ok F(strlit "u256_divmod") (tracked(Ykwl a b c d x)YkRS(result_pair(YxG a b c d/w2n x))).
Proof.
intros P B T;apply(body_ok F(both_calls a b c d x)40 _ _ _ _ _(both_calls_ok F a b c d x T)YkRJ eq_refl).
intros vs w kx kr Sh(E&Hx&Hr);unfold Ykwl in E;subst vs;clear Sh.
unfold guestFn_u256_divmod,both_calls,Y8w,word256,zw;cbn[Yh body];together;fin3 Hx.
{ apply Ytt in H;cbn[word_cmp]in H;apply bool_decide_spec in H.
apply Ykwy in H as[X _];subst x;change(0<0)in P;lia. }
{ reflexivity. }
match goal with Y:Ykwm _ _ _ _ _ _ _ _ _|- _=>destruct Y as(->&[(->&L)|(->&L)])end.
- unfold ValWord;together;fin3 Hx.
apply Hr;[unfold after,YkRS,YkRO,YXo,round_price in*;lia|].
do 8 eexists;split;[reflexivity|rewrite N.div_small by exact L;reflexivity].
- unfold ValWord;together;fin3 Hx.
+exists a,x;split;[reflexivity|split;[exact P|lia]].
+match goal with Y:Ykwv _ _ _ _|- _=>destruct Y as(aa&xx&q&r&Eq&->&_&QR);injection Eq as<- <- end.
match goal with E:(if word_cmp Equal(word_or _ _)_ then _ else _)<>_|- _=>apply Ytt in E;cbn[word_cmp]in E;apply bool_decide_spec in E;rewrite !Ykwy in E;destruct E as(->&->&->&_)end.
together;apply Hr;[unfold after,YkRS,YkRO,YXo,round_price in*;lia|].
do 8 eexists;split;[reflexivity|].
change(w2n q+0=(w2n a+0)/w2n x). rewrite !N.add_0_r;symmetry;exact(proj1(Ykvs _ _ _ _ QR)).
+destruct v as[[base]|?|? ?];cbv beta iota;together;fin3 Hx.
destruct(H6(area base 424)a b c d eq_refl)as(GG&DD&_).
assert(Lim:YxG a b c d<2^256).
{ clear;pose proof(Yi8 a);pose proof(Yi8 b);pose proof(Yi8 c);pose proof(Yi8 d);unfold YxG,wrap in*;lia. }
exists base;split.
{ split;[rewrite n2w_w2n;reflexivity|]. split;[rewrite GG;exact H4|auto 6]. }
split;[intros;fin3 Hx|]. intros r u cost C(GU&Q);together;fin3 Hx.
match goal with Y:wg u _=Some ?z|- _=>is_var z;rewrite GU in Y;injection Y as<- end. unfold ValWord;cbv beta iota.
together;fin3 Hx.
{ exists(area base 216);split;[reflexivity|split;[exact Q|]].
eapply N.le_lt_trans;[|exact Lim];apply N.div_le_upper_bound;[lia|].
clear -P;generalize(YxG a b c d);intros y;nia. }
destruct H9 as(_&e&f&g&h&->&Ans).
destruct(quad_words r(eq_sym H7))as(r1&r2&r3&r4&->).
unfold Y8w;cbv beta iota;together;fin3 Hx.
apply Hr;[unfold after,YkRS,YkRO,YXo,round_price in*;lia|].
do 8 eexists;split;[reflexivity|exact Ans].
Qed.
End QdQT.
Module QdQU.
Import NArith Lia.
Local Open Scope N_scope.
  Definition Ykx5(n d i a:N) :=1<=i/\ i<=1284/\ a<2^256/\ (a=0 \/ (0<d/\ ((514*d<=n/\ i<=256/\ 2^(i-1) <=a) \/ (n<514*d/\ a*2^(i-1028) <2^256)))).
Lemma Ykx6 n d a:a<2^256 -> (d=0 ->a=0) ->Ykx5 n d 1 a.
Proof.
intros A Z. unfold Ykx5. split;[lia|]. split;[lia|]. split;[exact A|].
destruct(N.eq_dec a 0);[now left|]. right. split;[lia|].
destruct(N.le_gt_cases(514*d)n).
- left. change(514*d<=n/\ 1<=256/\ 1<=a). lia.
- right. change(n<514*d/\ a*1<2^256). lia.
Qed.
Lemma Ykx7 n d i a:Ykx5 n d i a ->a<>0 ->i<=1283/\ 0<d.
Proof.
intros(_&I&_&[Z|[D[[_[J _]]|[_ A]]]])H;try lia.
assert(i<>1284);[intro E;subst i;change(a*2^256<2^256)in A;lia|lia].
Qed.
Lemma Ykx8 n d i a b:Ykx5 n d i a ->a<>0 ->b<2^256 ->b= (a*n)/(i*d) ->Ykx5 n d(i+1)b.
Proof.
intros W H B E. destruct(Ykx7 _ _ _ _ W H)as[I D].
destruct W as(Lo&_&_&[Z|[_[[L[J G]]|[L G]]]]);[contradiction| |].
- assert(Q:2*a<=b).
{ rewrite E. apply N.div_le_lower_bound;[nia|].
assert(T:2*(i*d)<=n)by nia. pose proof(N.mul_le_mono_l _ _ a T). nia. }
assert(P:2^((i+1)-1)<=b).
{ replace(i+1-1)with(N.succ(i-1))by lia.
rewrite N.pow_succ_r';lia. }
assert(i<>256).
{ intro T;subst i. change(2^256<=b)in P. lia. }
unfold Ykx5. split;[lia|]. split;[lia|]. split;[exact B|].
right. split;[exact D|]. left. repeat split;lia.
- unfold Ykx5. split;[lia|]. split;[lia|]. split;[exact B|].
right. split;[exact D|]. right. split;[exact L|].
destruct(N.le_gt_cases 1028 i)as[J|J].
+assert(Q:(i*d)*b<=a*n)by(rewrite E;apply N.Div0.mul_div_le).
assert(T:2*n<i*d)by nia.
assert(R:2*b<=a).
{ destruct(N.eq_dec b 0);[lia|].
pose proof(proj1(N.mul_lt_mono_pos_l b _ _ ltac:(lia))T). nia. }
replace(i+1-1028)with(N.succ(i-1028))by lia.
rewrite N.pow_succ_r'. nia.
+replace(i+1-1028)with 0 by lia. rewrite N.pow_0_r,N.mul_1_r. exact B.
Qed.
End QdQU.
Module QdQV.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN Qk5 QA0 QBr.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QCE QDr QdJK Qa1S QgM QdQI QdQH.
Definition fixed_cost(f:mlstring) :=match Yamu f with Some n=>n|None=>0 end.
Lemma priced_return F f ps body sh(G:list(panSem.v 64)->Prop) (P:list(panSem.v 64)->panSem.v 64->Prop) :Yky f ps body sh ->Yamu f=Some(fixed_cost f) -> (forall(s t:state 64 F)vs v,code s=Yi ->locals s=FEMPTY|++ZIP(map fst ps,vs) ->List.map snd ps=List.map(shape_of(a:=64))vs ->G vs ->evaluate(body,s)=(Some(panSem.Return v),t) ->P vs v) -> @spec_ok F f(tracked(fun vs _=>G vs) (fixed_cost f) (fun vs _ v _=>P vs v)).
Proof.
intros D C R ps' body' sh' D' s w vs kx kr M W L Sh(A&Hx&Hr)r t k E Nt K.
unfold Yky in D;rewrite D in D';injection D' as<- <- <-.
pose proof(@Yamv F _ _ _ _ _ D C s r t k M E Nt K)as Le.
destruct r as[[]|];try exact(Hx k Le).
exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YB4|].
apply Hr;[exact Le|eapply R;[exact(proj1 M)|exact L|exact Sh|exact A|exact E]].
Qed.
Definition Ykx9(vs:list(panSem.v 64)) :=exists a b,vs=[word256 a;word256 b] /\ w2n a*w2n b<2^64.
Definition YkxA(vs:list(panSem.v 64))v:=forall a b,vs=[word256 a;word256 b] ->v=word256(n2w(w2n a*w2n b)).
Definition YkxB(vs:list(panSem.v 64)) :=exists a b c d w,vs=[Y8w a b c d;word256 w].
Definition YkxC(vs:list(panSem.v 64))v:=forall a b c d w,vs=[Y8w a b c d;word256 w] ->YkwF v(YxG a b c d*w2n w).
Definition YkxD f G P:=tracked(fun vs _=>G vs) (fixed_cost f) (fun vs _ v _=>P vs v).
Local Transparent Yi guestAst.
Lemma full_decl:Yky(strlit "u256_mul_full")YaJY(Yh guestFn_u256_mul_full) (Comb[One;One;One;One;One;One;One;One]).
Proof. vm_compute;reflexivity. Qed.
Example mul_costs:fixed_cost(strlit "u256_mul")<=100000/\ fixed_cost(strlit "u256_mul_full")<=100000.
Proof. split;vm_compute;discriminate. Qed.
Local Opaque Yi guestAst.
Lemma YkxE F:@spec_ok F(strlit "u256_mul") (YkxD(strlit "u256_mul")Ykx9 YkxA).
Proof.
refine(priced_return F _ _ _ _ _ _ YaJZ _ _);[vm_compute;reflexivity|].
intros s t vs v C L _(a&b&->&B)E x y Eq. unfold word256 in Eq. injection Eq as<- <-.
eapply YkwD;[exact C| | |exact E|exact B];rewrite L;reflexivity.
Qed.
Lemma YkxF F:@spec_ok F(strlit "u256_mul_full") (YkxD(strlit "u256_mul_full")YkxB YkxC).
Proof.
refine(priced_return F _ _ _ _ _ _ full_decl _ _);[vm_compute;reflexivity|].
intros s t vs v C L _ _ E a b c d w ->. eapply full_return;[exact C| | |exact E];rewrite L;reflexivity.
Qed.
End QdQV.
Module QdQW.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN QA0 QBr Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QCE QDr QdJK Qa1S QgM QdQI QdQV QdQS Qqb.
Definition small_quotient(vs:list(panSem.v 64)) (_:world) (v:panSem.v 64) (_:world) :=forall a b c d x,vs=[Y8w a b c d;word256 x] ->0<w2n x ->w2n x<2^34 ->exists e f g h,v=Y8w e f g h/\ YxG e f g h=YxG a b c d/w2n x.
Definition div_op:=tracked(fun _ _=>True)YkRT small_quotient.
Definition trap_op:=YkxD(strlit "trap_with") (fun _=>True) (fun _ _=>False).
Definition taylor_ops:specs:=[ (strlit "u256_from_word",Ykx1); (strlit "u256_is_zero",Ykx3); (strlit "u256_mul",YkxD(strlit "u256_mul")Ykx9 YkxA); (strlit "u256_mul_full",YkxD(strlit "u256_mul_full")YkxB YkxC); (strlit "u256_div",div_op); (strlit "u256_add",Ye4 100000); (strlit "trap_with",trap_op)].
Local Transparent Yi guestAst.
Lemma add_decl:Yky(strlit "u256_add")YaJY(Yh guestFn_u256_add) (Comb[One;One;One;One]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Lemma taylor_ops_ok F:@spec_ok F(strlit "u256_div")div_op -> @specs_ok F taylor_ops.
Proof.
intros D.
apply specs_cons;[apply from_spec|].
apply specs_cons;[apply Ykx4|].
apply specs_cons;[apply YkxE|].
apply specs_cons;[apply YkxF|].
apply specs_cons;[exact D|].
apply specs_cons;[eapply(fixed_low F _ 100000 _ _ _ _ add_decl);[vm_compute;reflexivity|vm_compute;discriminate]|].
apply specs_cons;[|apply specs_nil].
refine(priced_return F _ _ _ _ _ _ YPi _ _);[vm_compute;reflexivity|].
intros s t vs v C L S A E. exact(YRb _ _ _ E).
Qed.
Example trap_price:fixed_cost(strlit "trap_with")<=100000.
Proof. vm_compute;discriminate. Qed.
End QdQW.
Module QdQX.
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
Import QaP QeQ Qay QbM Qao QT QN Qbn Qds Qg3 QrN QA0 QBr Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QCE QDr QdJK Qa1S QgM Q3M QdQI QdQU QdQV QdQS QdQW.
Definition blob_inputs(vs:list(panSem.v 64)) (_:world) :=exists n,vs=[ValWord(n2w 1);n;ValWord(n2w 11684671)].
Definition blob_op:=tracked blob_inputs 6000000000000000(fun _ _ _ _=>True).
Local Transparent Yi guestAst.
Lemma exp_decl:Yky(strlit "taylor_exponential") [(strlit "factor",One);(strlit "numerator",One);(strlit "denominator",One)] (Yh guestFn_taylor_exponential) (Comb[One;One;One;One]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Local Opaque fixed_cost YkRT.
Ltac pay_series:=unfold after in*;try rewrite quotient_work_value in*;repeat match goal with H: ?X|- _=>lazymatch X with N.le _ _=>fail|N.lt _ _=>fail|_=>clear H end end;lia.
Local Abbreviation den:= (n2w 11684671:word 64).
Lemma quad_limit a b c d:YxG a b c d<2^256.
Proof.
pose proof(Yi8 a);pose proof(Yi8 b);pose proof(Yi8 c);pose proof(Yi8 d).
unfold YxG,wrap in*;lia.
Qed.
Lemma limb_factor i:1<=i ->i<=1283 ->0<i*11684671/\ i*11684671<2^34/\ w2n(n2w i:word 64)*w2n den=i*11684671.
Proof.
intros L H;rewrite small_word by(unfold wrap;lia);change(w2n den)with 11684671;lia.
Qed.
Definition series(n:word 64) (l:env) (_:world) (k:N):Prop:=exists i out a b c d z,l=[(strlit "nz",ValWord z);(strlit "zero",zero256);(strlit "i",ValWord(n2w i));(strlit "out",out); (strlit "acc",Y8w a b c d);(strlit "num",word256 n);(strlit "den",word256 den); (strlit "factor",ValWord(n2w 1));(strlit "numerator",ValWord n);(strlit "denominator",ValWord den)] /\ (z=n2w 0<->YxG a b c d<>0) /\ Ykx5(w2n n)11684671 i(YxG a b c d) /\ k+4500000000000*(1284-i)<=5900000000000000.
Ltac from_eq:=match goal with H:Ykx0[Val(Word ?x)]_ ?v _|-_=>is_var v;specialize(H x eq_refl);subst v end.
Ltac assumption_false:=match goal with H:False|-_=>destruct H end.
Ltac twalk:=repeat first[assumption_false|exact I|from_eq|progress intros|fields|open_tracked|one_step|match goal with|- _/\ _=>split end].
Lemma blob_spec F:@spec_ok F(strlit "u256_div")div_op ->@spec_ok F(strlit "taylor_exponential")blob_op.
Proof.
intros D.
apply(body_ok F taylor_ops 60 _ _ _ _ _(taylor_ops_ok F D)exp_decl eq_refl).
intros vs w kx kr Sh((n&->)&Hx&Hr);destruct n as[[n]|?|? ?];try discriminate Sh;clear Sh.
destruct mul_costs as[MC FC].
unfold guestFn_taylor_exponential,taylor_ops,Ykx1,Ykx3,YkxD,trap_op,div_op,YkxD;open_step;twalk;try(apply Hx;pay_series).
{ exists(n2w 1),den;split;reflexivity. }
match goal with H:YkxA _ ?v|- _=>specialize(H(n2w 1)den eq_refl);subst v end.
match goal with H:Ykx2 _ _ ?v _|- _=>destruct(H den(n2w 0) (n2w 0) (n2w 0)eq_refl)as(z&->&Nz)end.
apply(Ye2(series n)).
{ exists 1,zero256,den,(n2w 0),(n2w 0),(n2w 0),z. split;[reflexivity|split;[exact Nz|split]].
- apply Ykx6;[reflexivity|discriminate].
- unfold after;lia. }
clear -Hx Hr MC FC.
intros l u k(i&out&a&b&c&d&z&->&Nz&W&Pay).
pose proof(proj1 W)as Lo. pose proof(proj1(proj2 W))as Hi.
reduce;split;[apply Hx;unfold after;lia|split;intro G].
2:{ twalk;rewrite ?quotient_work_value in*;try(apply Hx;pay_series);try(apply Hr;[pay_series|exact I]). }
twalk;try(apply Hx;pay_series).
{ exists a,b,c,d,n;reflexivity. }
assert(A:YxG a b c d<>0).
{ apply Nz;cbn[word_cmp]in G;destruct(bool_decide _)eqn:E;[apply bool_decide_spec in E;exact E|contradiction]. }
pose proof(proj1(Ykx7 _ _ _ _ W A))as Step.
match goal with H:YkxC _ ?p|- _=>destruct(H a b c d n eq_refl)as(aa&bb&cc&dd&ee&ff&gg&hh&->&P)end.
pose proof trap_price as TC.
twalk.
assert(O:wordLang.word_op Or[ee;ff;gg;hh]=Some(word_or ee(word_or ff(word_or gg(word_or hh(n2w 0))))))by reflexivity.
change(wordLang.word_op Or[ee;ff;gg;hh])with(Some(word_or ee(word_or ff(word_or gg(word_or hh(n2w 0)))))). cbv iota beta. twalk. all:try(apply Hx;pay_series).
{ clear -Lo Step. exists(n2w i),den;split;[reflexivity|].
destruct(limb_factor i Lo Step)as(_&L&V). rewrite V. clear -L. exact(N.lt_trans _(2^34) (2^64)L eq_refl). }
assert(High:YxG ee ff gg hh=0).
{ apply Ykwz. cbn[word_cmp]in H4. destruct(bool_decide _)eqn:E.
- apply bool_decide_spec in E;exact E.
- apply(f_equal w2n)in H4;discriminate. }
destruct(limb_factor i Lo Step)as(Pos&Lim&V).
match goal with H:YkxA _ ?x|- _=>specialize(H(n2w i)den eq_refl);rewrite V in H;subst x end.
assert(Di:w2n(n2w(i*11684671):word 64)=i*11684671)by(clear -Lim;apply small_word;unfold wrap;lia).
match goal with H:small_quotient _ _ ?q _|- _=>destruct(H aa bb cc dd(n2w(i*11684671))eq_refl ltac:(rewrite Di;exact Pos)ltac:(rewrite Di;exact Lim))as(j&l&m&o&->&Q)end.
match goal with H:Ykx2 _ _ ?x _|- _=>destruct(H j l m o eq_refl)as(nz&->&Z)end.
exists(i+1),v,j,l,m,o,nz. split;[rewrite word_add_n2w;reflexivity|split;[exact Z|split]].
- eapply Ykx8;[exact W|exact A|apply quad_limit|].
rewrite Di in Q. rewrite Q,<-P. rewrite High,N.mul_0_r,N.add_0_r;reflexivity.
- match goal with B3:k3<=_,B4:k4<=_,B5:k5<=_|- _=>clear -Pay H H1 H5 MC FC Step B3 B4 B5 end.
unfold after in*;rewrite quotient_work_value in*;lia.
Qed.
Theorem blob_price F:@spec_ok F(strlit "u256_div")div_op -> @Yb1 F YA(Yh guestFn_calculate_blob_gas_price)6000000000000100.
Proof.
intros D.
refine(Ypa F[(strlit "taylor_exponential",blob_op)]10 _[strlit "excess_blob_gas"]_ _ _).
{ apply specs_cons;[apply blob_spec;exact D|apply specs_nil]. }
intros vs w L. destruct vs as[|x[|? ?]];try discriminate L.
unfold guestFn_calculate_blob_gas_price,blob_op;cbn[Yh body];twalk;unfold after in*;try lia.
exists x;reflexivity.
Qed.
End QdQX.
Module QdQY.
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
Import QaP QeQ Qay QbM Qao QT QN Qbn Qds Qg3 QrN QA0 QBr Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QCE QDr QdJK QdQI QdQO QdQP QdQT Qa1S QgM QdQW QdQX.
Definition needed_two F:=forall a d,a<2^256 ->0<d ->d<2^34 ->two_case F a d.
Lemma exact_quotient F a b c d x:0<w2n x ->w2n x<2^34 ->needed_two F -> @spec_ok F(strlit "u256_div") (tracked(Ykwl a b c d x)YkRT small_quotient).
Proof.
intros P B Two.
apply(body_ok F[(strlit "u256_divmod",tracked(Ykwl a b c d x)YkRS(result_pair(YxG a b c d/w2n x)))]20 _ _ _ _ _(specs_cons _ _ _(both_value F a b c d x P B(Two _ _(quad_limit a b c d)P B))specs_nil)YaJa eq_refl).
intros vs w kx kr Sh(E&Hx&Hr);unfold Ykwl in E;subst vs;clear Sh.
unfold guestFn_u256_div,YaJY;cbn[Yh body];together;try(apply Hx;unfold after,YkRT in*;lia).
all:try reflexivity.
match goal with Y:result_pair _ _ _ _ _|- _=>destruct Y as(aa&bb&cc&dd&r&s&t&u&->&A)end.
cbv beta iota;together;try(apply Hx;unfold after,YkRT in*;lia).
apply Hr;[unfold after,YkRT in*;lia|].
intros i j k' l y Y _ _;unfold Y8w,word256 in Y;injection Y as<- <- <- <- <-.
exists aa,bb,cc,dd;split;[reflexivity|exact A].
Qed.
Theorem quotient_case F:needed_two F ->@spec_ok F(strlit "u256_div")div_op.
Proof.
intros Two ps body sh Decl s w vs kx kr M W L Sh(_&Hx&Hr).
destruct(classical_dec(exists a b c d x,vs=[Y8w a b c d;word256 x] /\ 0<w2n x/\ w2n x<2^34))as[(a&b&c&d&x&E&P&B)|Neg].
- exact(exact_quotient F a b c d x P B Two ps body sh Decl s w vs kx kr M W L Sh(conj E(conj Hx Hr))).
- apply(Yt8 F _ _ _ _ _ YaJa(YkRU F)ps body sh Decl s w vs kx kr M W L Sh).
split;[exact Hx|]. intros v w' k Le _. apply Hr;[exact Le|].
intros a b c d x E P B;exfalso;apply Neg;exists a,b,c,d,x;auto.
Qed.
Theorem blob_from_two F:needed_two F -> @Yb1 F YA(Yh guestFn_calculate_blob_gas_price)6000000000000100.
Proof. intro T. apply blob_price,quotient_case;exact T. Qed.
End QdQY.
Module QdQZ.
Import Base Classical.
Import QdQK Qa0g.
Open Scope N_scope.
Lemma YkxG a b s:s<>0 ->b<>0 ->a*s/(b*s)=a/b.
Proof. intros. apply N.Div0.div_mul_cancel_r;assumption. Qed.
Lemma YkxH a i s:s<=32 ->limb(a*2^s) (i+1) = (limb a(i+1)*2^s+limb a i/2^(32-s))mod radix32.
Proof.
intros S.
assert(B:radix32=2^(32-s)*2^s).
{ rewrite<-N.pow_add_r. replace(32-s+s)with 32 by lia. reflexivity. }
unfold limb. rewrite N.pow_add_r,N.pow_1_r.
replace(a*2^s/(radix32^i*radix32))with(a/radix32^i/2^(32-s)).
2:{ rewrite N.Div0.div_div. rewrite B at 3. rewrite N.mul_assoc.
symmetry. apply YkxG;[apply N.pow_nonzero;lia|apply N.neq_mul_0;split;apply N.pow_nonzero;discriminate]. }
rewrite<-N.Div0.div_div.
set(x:=a/radix32^i).
replace(x/2^(32-s))with(x mod radix32/2^(32-s)+x/radix32*2^s).
2:{ pose proof(N.div_mod x radix32 ltac:(discriminate))as E.
rewrite B in E at 1.
replace(2^(32-s)*2^s*(x/radix32)+x mod radix32)with(x mod radix32+x/radix32*2^s*2^(32-s))in E by ring.
rewrite E at 3. rewrite N.div_add by(apply N.pow_nonzero;lia). reflexivity. }
rewrite N.add_comm. rewrite<-N.Div0.add_mod_idemp_l.
rewrite<- (N.Div0.add_mod_idemp_l(x/radix32 mod radix32*2^s)). rewrite N.Div0.mul_mod_idemp_l. reflexivity.
Qed.
Lemma YkxI a s:limb(a*2^s)0=(limb a 0*2^s)mod radix32.
Proof. unfold limb. rewrite N.pow_0_r,!N.div_1_r,N.Div0.mul_mod_idemp_l. reflexivity. Qed.
Lemma YkxJ a i s:s<=32 ->N.land(N.lor(limb a(i+1)*2^s) (limb a i/2^(32-s))) (N.ones 32) =limb(a*2^s) (i+1).
Proof.
intros S. rewrite YkxH by exact S. rewrite N.land_ones,N.lor_comm,pack_lanes.
- rewrite N.add_comm. reflexivity.
- apply N.Div0.div_lt_upper_bound.
rewrite<-N.pow_add_r. replace(32-s+s)with 32 by lia. apply YkwO.
Qed.
End QdQZ.
Module QdQa.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN QA0 QBr.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QCE QDr.
  Definition YkxK(n s:N) :Prop:=n<4/\ 2^31<=n*2^s/\ n*2^s<2^32.
Theorem YkxL F(n:N) (L:0<n) (U:n<=3) : @spec_ok F(strlit "nlz32") (tracked(fun vs _=>vs=[ValWord(n2w n)])200(fun _ w v w'=>w'=w/\ exists s,v=ValWord(n2w s) /\ YkxK n s/\ 30<=s/\ s<=31)).
Proof.
apply(body_ok F[]40 _ _ _ _ _ specs_nil shift_decl eq_refl).
intros vs w kx kr Sh(->&Hx&Hr). clear Sh.
assert(n=1 \/n=2 \/n=3)by lia.
destruct H as[-> | [-> | ->]];unfold guestFn_nlz32;open_step.
all:repeat first[solve[apply Hx;unfold after in*;lia] |solve[match goal with X:_<>n2w 0|- _=>exfalso;apply X;vm_compute;reflexivity end] |solve[match goal with X:_=n2w 0|- _=>vm_compute in X;discriminate X end] |progress intros|progress values|match goal with|- match wordLang.word_sh ?o ?a ?k with _=>_ end=>let s:=eval vm_compute in(wordLang.word_sh o a k)in change(wordLang.word_sh o a k)with s;cbv iota end|open_step|match goal with|- _/\ _=>split end].
all:apply Hr;[unfold after;lia|split;[reflexivity|]].
all:first[exists 31;split;[vm_compute;reflexivity|unfold YkxK;repeat split;vm_compute;congruence] |exists 30;split;[vm_compute;reflexivity|unfold YkxK;repeat split;vm_compute;congruence]].
Qed.
End QdQa.
Module QdQb.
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
Import QaP QeQ Qay QbM QT QN Qds QrN QA0 QBr Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QCE QdQK QdQZ.
Definition masked(x:word 64):=word_and x(word_and(n2w 4294967295) (word_1comp(n2w 0))).
Lemma YkxM(x:word 64)s:w2n x<radix32 ->s<=32 ->w2n(word_lsl x s)=w2n x*2^s.
Proof.
intros X S;rewrite<- (n2w_w2n x)at 1;rewrite word_lsl_n2w.
change(dimindex 64-1)with 63;destruct(N.ltb_spec 63 s);[lia|].
apply small_word. assert(2^s<=radix32)by(apply N.pow_le_mono_r;lia).
unfold radix32,wrap in*;nia.
Qed.
Lemma YkxN(x:word 64)s:w2n(word_lsr x s)=w2n x/2^s.
Proof.
rewrite word_lsr_n2w_div;apply small_word;pose proof(Yi8 x).
eapply N.le_lt_trans;[|exact H];apply N.div_le_upper_bound;[apply N.pow_nonzero;lia|].
pose proof(N.pow_nonzero 2 s ltac:(discriminate));nia.
Qed.
Lemma YkxO a i s(x y:word 64):w2n x=limb a(i+1) ->w2n y=limb a i ->s<=32 ->w2n(masked(word_or(word_lsl x s) (word_or(word_lsr y(32-s)) (n2w 0))))=limb(a*2^s) (i+1).
Proof.
intros X Y S;unfold masked;rewrite YkR4,<-YkxJ by exact S.
unfold word_or;change(w2n(n2w 0:word 64))with 0;rewrite N.lor_0_r,n2w_w2n.
rewrite small_word by(apply(Yb4s _ _ 64 eq_refl);[exact(Yi8 _)|exact(Yi8 _)]).
rewrite YkxM,YkxN,X,Y,N.land_ones;[reflexivity|rewrite X;apply YkwO|exact S].
Qed.
Lemma YkxP a s(x:word 64):w2n x=limb a 0 ->s<=32 ->w2n(masked(word_lsl x s))=limb(a*2^s)0.
Proof.
intros X S;unfold masked;rewrite YkR4,YkxI,YkxM,X; [reflexivity|rewrite X;apply YkwO|exact S].
Qed.
Lemma YkxQ a m s(x:word 64):0<m ->a<radix32^m ->w2n x=limb a(m-1) ->s<=32 ->w2n(word_lsr x(32-s))=limb(a*2^s)m.
Proof.
intros M A X S.
assert(Z:limb a m=0)by(unfold limb;rewrite N.div_small by exact A;reflexivity).
pose proof(YkxH a(m-1)s S)as E. replace(m-1+1)with m in E by lia.
rewrite E,Z,N.mul_0_l,N.add_0_l,YkxN,X,N.mod_small;[reflexivity|].
apply N.div_lt_upper_bound;[apply N.pow_nonzero;lia|].
pose proof(YkwO a(m-1));pose proof(N.pow_nonzero 2(32-s)ltac:(discriminate));nia.
Qed.
Import QdQa.
Lemma YkxR d s:d<2^34 ->YkxK(limb d 1)s ->s<=31 ->d*2^s<radix32^2/\ 2^31<=limb(d*2^s)1.
Proof.
intros B(_&L&U)S.
assert(H:limb d 1=d/radix32).
{ unfold limb;rewrite N.pow_1_r,N.mod_small;[reflexivity|apply N.div_lt_upper_bound;[discriminate|unfold radix32;lia]]. }
assert(R:d mod radix32<radix32)by(apply N.mod_lt;discriminate).
assert(E:d=radix32*limb d 1+d mod radix32)by(rewrite H;apply N.div_mod;discriminate).
assert(A:d*2^s<radix32^2).
{ destruct(N.eq_dec s 31)as[->|Ne].
- change(2^31)with 2147483648 in*;unfold radix32 in*;lia.
- assert(K:2^s<=2^30)by(apply N.pow_le_mono_r;lia).
apply N.le_lt_trans with(m:=d*2^30);[apply N.mul_le_mono_l;exact K|unfold radix32;lia]. }
split;[exact A|].
unfold limb;rewrite N.pow_1_r,N.mod_small.
- apply N.div_le_lower_bound;[discriminate|].
apply N.le_trans with(m:=radix32*(limb d 1*2^s));[apply N.mul_le_mono_l;exact L|].
rewrite N.mul_assoc;apply N.mul_le_mono_r;lia.
- apply N.div_lt_upper_bound;[discriminate|exact A].
Qed.
End QdQb.
Module QdQc.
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
Import QaP QeQ Qay QbM QT QN Qds QrN QA0 QBr.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QCE QDr QdQK QdQE QdQD QdQb Qa0g QdQF.
Lemma YkxS(x y:word 64):w2n x<radix32 ->w2n y<radix32 ->w2n(x*y)%w=w2n x*w2n y.
Proof.
intros X Y;rewrite<-(n2w_w2n x)at 1;rewrite<-(n2w_w2n y)at 1;rewrite word_mul_n2w.
apply small_word;unfold radix32,wrap in*;nia.
Qed.
Definition joined(x y:word 64):=word_or(word_lsl x 32) (word_or y(n2w 0)).
Lemma digit_join(x y:word 64):w2n x<radix32 ->w2n y<radix32 ->w2n(joined x y)=w2n x*radix32+w2n y.
Proof.
intros X Y. unfold joined,word_or. change(w2n(n2w 0:word 64))with 0;rewrite N.lor_0_r,n2w_w2n.
rewrite YkxM by(try assumption;lia).
rewrite N.lor_comm,pack_lanes by exact Y.
rewrite small_word by(unfold radix32,wrap in*;nia);unfold radix32;lia.
Qed.
Definition YkxT hi(x t v q r:word 64):=trial radix32 hi(w2n x) (w2n t) (w2n v) (w2n q) (w2n r).
Lemma YkxU(x y z t v:word 64):w2n x<radix32 ->w2n y<radix32 ->w2n z<radix32 ->w2n t<radix32 ->w2n v<radix32 ->w2n z*radix32+w2n y<radix32*w2n t+w2n v ->w2n t<=w2n z ->YkxT(w2n z*radix32+w2n y)x t v(n2w 4294967295) (joined z y-n2w 4294967295*t)%w.
Proof.
intros X Y Z T V H G. unfold YkxT.
assert(P:w2n(n2w 4294967295:word 64)=radix32-1)by reflexivity.
assert(L:w2n(n2w 4294967295:word 64)<radix32)by reflexivity.
rewrite sub_value,digit_join,YkxS,P;try assumption.
- apply Ykvx;unfold radix32 in*;lia.
- rewrite YkxS,digit_join,P by assumption;unfold radix32 in*;lia.
Qed.
Lemma YkxV(x k q v:word 64):w2n x<radix32 ->w2n k<=w2n q ->w2n q<radix32 ->w2n v<radix32 ->let p:=(q*v)%w in let t:=(x-k-masked p)%w in let next:=(word_lsr p 32-word_asr t 32)%w in borrow radix32(w2n x) (w2n q*w2n v) (w2n k) (w2n(masked t)) (w2n next) /\ w2n next<=w2n q.
Proof.
intros X K Q V p t next;unfold masked at 1;rewrite YkR4,<-YkxS by assumption.
apply(Ykw4 x k p(masked p) (w2n q));try assumption.
- unfold p;rewrite YkxS by assumption;apply N.mul_le_mono_l;unfold radix32 in*;lia.
- apply YkR4.
Qed.
Lemma YkxW hi x t v q r:w2n x<radix32 ->w2n t<radix32 ->w2n v<radix32 ->YkxT hi x t v q r ->w2n r<radix32 ->w2n(joined r x)<w2n(q*v)%w ->YkxT hi x t v(q-n2w 1)%w(r+t)%w/\ w2n(q-n2w 1)%w=w2n q-1.
Proof.
intros X T V H R C. pose proof(proj1(proj2 H))as Q.
rewrite digit_join,YkxS in C by assumption.
destruct(Ykvz _ _ _ _ _ _ _ T R C H)as(P&Step).
assert(E:w2n(q-n2w 1)%w=w2n q-1)by(rewrite sub_value;change(w2n(n2w 1:word 64))with 1;lia).
split;[unfold YkxT;rewrite E,sum_value;[exact Step|unfold radix32,wrap in*;lia]|exact E].
Qed.
Definition YkxX hi(x t v q:word 64):=let y:=hi*radix32+w2n x in let d:=w2n t*radix32+w2n v in YZX y d 1(w2n q) (y-w2n q*d).
Lemma YkxY hi x t v q r:w2n x<radix32 ->w2n v<radix32 ->YkxT hi x t v q r -> (radix32<=w2n r \/ (w2n r<radix32/\ w2n(q*v)%w<=w2n(joined r x))) ->YkxX hi x t v q.
Proof.
intros X V H C;apply(Ykw0 _ _ _ _ _ _ _ V H).
destruct C as[C|(R&C)];[left;exact C|right].
rewrite digit_join,YkxS in C by(try assumption;exact(proj1(proj2 H)));exact C.
Qed.
End QdQc.
Module QdQd.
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
Import QaP QeQ Qay QbM QT QN Qds QrN QA0 QBr.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QCE QdQK QdQN.
Lemma YkxZ p w a i m x:i<m ->m<=17 ->YPD w p a(i+1)m ->w2n x=limb a i ->YPD(stored w(cell p i)x)p a i m.
Proof.
intros L H A X j J K;unfold cell;rewrite YkR2 by lia.
destruct(N.eqb_spec i j)as[->|];[exact X|apply A;lia].
Qed.
Definition staged base w a d s i:=cleared base w a d 16/\ YPD w(area base 144) (d*2^s)i 2.
Lemma Ykxa base w a d s i x:i<2 ->staged base w a d s(i+1) ->w2n x=limb(d*2^s)i ->staged base(stored w(cell(area base 144)i)x)a d s i.
Proof.
intros I(((G&U&V)&Q)&T)X;split;[|apply YkxZ;auto;lia].
split;[split;[exact G|split]|];intros j L B;rewrite Ykwe by(apply Ykwd;lia);auto.
Qed.
Definition Ykxb base w a d s m i:=staged base w a d s 0/\ YPD w(area base 0) (a*2^s)i(m+1).
Lemma Ykxc base w a d s m i x:i<=m ->m<=8 ->Ykxb base w a d s m(i+1) ->w2n x=limb(a*2^s)i ->Ykxb base(stored w(cell(area base 0)i)x)a d s m i.
Proof.
intros I M((((G&U&V)&Q)&T)&A)X;split;[|apply YkxZ;auto;lia].
split;[split;[split;[exact G|split]|]|];intros j L B;rewrite Ykwe by(apply Ykwd;lia);auto.
Qed.
Lemma Ykxd(p:word 64):cell p 0=p.
Proof. unfold cell;rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma Ykxe base w a d s m x:m<=8 ->staged base w a d s 0 ->w2n x=limb(a*2^s)m ->Ykxb base(stored w(cell(area base 0)m)x)a d s m m.
Proof.
intros M A X;apply Ykxc;try assumption;[lia|split;[exact A|intros j J K;lia]].
Qed.
End QdQd.
Module QdQe.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN QA0 QBr.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QCE QDr QdQK QdQN QdQO QdQa QdQJ QdQb QdQd.
Definition Ykxf(n:N):spec:=tracked(fun vs _=>vs=[ValWord(n2w n)])200(fun _ w v w'=>w'=w/\ exists s,v=ValWord(n2w s) /\ YkxK n s/\ 30<=s/\ s<=31).
Definition Ykxg d:specs:=[(strlit "nlz32",Ykxf(limb d 1));(strlit "div64by32",tracked YkwK 4000 YkwL)].
Lemma Ykxh F d:1<=limb d 1<=3 ->@specs_ok F(Ykxg d).
Proof. intro P;apply specs_cons;[apply YkxL;lia|apply specs_cons;[apply YkwN|apply specs_nil]]. Qed.
Lemma Ykxi(x y:word 64)s:s<=32 ->wordLang.word_sh ast.Lsr x(w2n(n2w 32-n2w s:word 64)%w)=Some y ->y=word_lsr x(32-s).
Proof.
intros S E. rewrite sub_value in E by(rewrite !small_word by(unfold wrap;lia);lia).
rewrite !small_word in E by(unfold wrap;lia).
unfold wordLang.word_sh in E;replace(dimindex 64<=? 32-s)with false in E by(symmetry;apply N.leb_gt;change(32-s<64);lia).
rewrite Bool.andb_false_r in E;apply(f_equal(fun o=>match o with Some z=>z|None=>y end))in E;symmetry;exact E.
Qed.
Lemma Ykxj i:i<wrap ->(if word_cmp Lower(n2w 0:word 64) (n2w i)then n2w 1 else n2w 0:word 64)=n2w 0 ->i=0.
Proof.
intros L G;apply YyW in G;cbn[word_cmp]in G;rewrite YpD in G;apply N.ltb_ge in G.
rewrite !small_word in G by(unfold wrap in*;lia);lia.
Qed.
Ltac norm_shifts:=repeat match goal with|H:wordLang.word_sh ast.Lsl _(w2n(n2w ?s))=Some ?z|- _=>rewrite small_word in H by(unfold wrap;lia);apply YkQy in H;[subst z|lia] |H:wordLang.word_sh ast.Lsr _ _=Some ?z|- _=>apply Ykxi in H;[subst z|lia]end.
Lemma Ykxk a i s(x y:word 64):0<i ->w2n x=limb a i ->w2n y=limb a(i-1) ->s<=32 ->w2n(masked(word_or(word_lsl x s) (word_or(word_lsr y(32-s)) (n2w 0))))=limb(a*2^s)i.
Proof. intros I X Y S;pose proof(YkxO a(i-1)s x y);replace(i-1+1)with i in H by lia;auto. Qed.
Definition Ykxl E top n(Inv:world->N->Prop) (l:env) (w:world)k:=exists i,i<=n/\ l=upd(strlit "i") (ValWord(n2w i))E/\ k+100*i<=top/\ Inv w(i+1).
Definition Ykxm:panLang.prog 64*panLang.prog 64:=ltac:(let p:=eval cbv[Yh body guestFn_divmnu]in(Yh guestFn_divmnu)in match p with context[Seq(While ?g(Seq ?a(Dec(strlit "ujn") ?sh ?x ?r))) ?t]=>exact(While g(Seq a(Dec(strlit "ujn")sh x r)),t)end).
Definition pair_env base m s j i top low:env:= [(strlit "vsec",ValWord low);(strlit "vtop",ValWord top); (strlit "s",ValWord(n2w s));(strlit "vn",ValWord(area base 144));(strlit "un",ValWord(area base 0)); (strlit "j",ValWord(n2w j));(strlit "i",ValWord i); (strlit "q",ValWord(area base 216));(strlit "r",ValWord(area base 352));(strlit "u",ValWord(area base 424)); (strlit "m",ValWord(n2w m));(strlit "v",ValWord(area base 560));(strlit "n",ValWord(n2w 2))].
Definition pair_ready base a d m s w:=2<=m/\ m<=8/\ a<radix32^m/\ 0<d/\ d<2^34/\ YkxK(limb d 1)s/\ 30<=s/\ s<=31/\ Ykxb base w a d s m 0.
Definition pair_loop a d:=forall base m s w k(kx:N->Prop) (kr:panSem.v 64->world->N->Prop),pair_ready base a d m s w ->k<=6000 -> (forall x,x<=YXo ->kx x) -> (forall v u x,x<=YXo ->wg u=wg w ->YPD u(area base 216) (a/d)0 8 ->kr v u x) ->goes(Ykxg d)38(fst Ykxm) (pair_env base m s(m-2+1) (n2w 0) (Ykb w(area base 144)1) (Ykb w(area base 144)0))w k kx(fun _ _=>kx) (fun l u x=>kept(Ykxg d)38(snd Ykxm)l u x kx(fun _ _=>kx) (fun _ _=>kx)kr)kr.
Lemma two_digits F a d:pair_loop a d ->two_case F a d.
Proof. intro Core.
destruct(N.le_gt_cases 1(limb d 1))as[L|L];[destruct(N.le_gt_cases(limb d 1)3)as[H|H]|].
2,3:intros ps body sh Decl s w vs kx kr M W Loc Shape((base&m&_&_&_&_&_&_&_&[(E&_)|(_&Top)])&_);[discriminate|lia].
apply(body_ok F(Ykxg d)40 _ _ _ _ _(Ykxh F d(conj L H))YkRA eq_refl).
intros vs w kx kr Sh((base&m&->&Cl&M&N&A&D&B&_)&Hx&Hr);clear Sh.
destruct Cl as((G&U&V)&Q).
unfold guestFn_divmnu,Ykxg,Ykxf,Ykwi;cbn[Yh body].
one_step;do 2(one_step;[fin Hx|]);one_step;one_step;[fin Hx|];split;intro First.
{ exfalso;apply First;reflexivity. }
clear First;lwalk;fin Hx.
{ change([ValWord(Ykb w(area base 560)1)]=[ValWord(n2w(limb d 1))]).
rewrite<-(V 1 ltac:(lia)eq_refl),n2w_w2n;reflexivity. }
rewrite G in H0,H1;injection H0 as<-;injection H1 as<-.
match goal with Y:_=w/\ exists s,_|- _=>destruct Y as(->&s&Eq&SC&SL&SU);injection Eq as ->end.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye2(Ykxl l 3000 1(fun z i=>wg z=wg w/\ staged base z a d s i)))end.
{ exists 1;split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[reflexivity|]. split;[unfold cleared,Ykwf;auto|intros j J K;lia]. }
rename G into Global. intros l u k' (i&I&->&Cost&Gu&Inv);enter Hx.
{ apply more_left in G;[|unfold wrap;lia]. lwalk;fin Hx.
norm_shifts. exists(i-1);split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[exact Gu|]. replace(i-1+1)with i by lia. apply Ykxa;[lia|exact Inv|].
destruct Inv as(((_&_&V0)&_)&_).
apply Ykxk;[lia|apply V0;lia|apply V0;lia|lia]. }
apply Ykxj in G;[subst i|unfold wrap;lia]. lwalk;fin Hx;norm_shifts.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye2(Ykxl l 5000(m-1) (fun z i=>wg z=wg w/\ Ykxb base z a d s m i)))end.
{ exists(m-1);split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[exact Gu|]. replace(m-1+1)with m by lia.
match goal with|- Ykxb _(stored ?v _ _)_ _ _ _ _=>assert(Y:staged base v a d s 0)end.
{
pose proof(Ykxa base u a d s 0(masked(word_lsl(YgM u(area base 560))s))eq_refl Inv)as Z.
rewrite Ykxd in Z. apply Z. apply YkxP;[|lia].
destruct Inv as(((_&_&V0)&_)&_);specialize(V0 0 ltac:(lia)eq_refl);unfold Ykb in V0;rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0)in V0;exact V0. }
apply Ykxe;[exact M|exact Y|].
apply YkxQ;[lia|exact A|destruct Y as(((_&UU&_)&_)&_);apply UU;lia|lia]. }
intros l' u' k'' (j&J&->&Cost'&Gu'&Inv');enter Hx.
{ apply more_left in G;[|unfold wrap;lia]. lwalk;fin Hx;norm_shifts.
exists(j-1);split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[exact Gu'|]. replace(j-1+1)with j by lia. apply Ykxc;[lia|exact M|exact Inv'|].
destruct Inv' as((((_&UU&_)&_)&_)&_).
apply Ykxk;[lia|apply UU;lia|apply UU;lia|lia]. }
apply Ykxj in G;[subst j|unfold wrap;lia]. lwalk;fin Hx;norm_shifts.
rewrite(span_word m 2)by lia.
match goal with|- goes _ _ _ _ ?state ?cost _ _ _ _=>refine(Core base m s state cost kx kr _ _ Hx _)end.
- unfold pair_ready;split;[exact N|split;[exact M|split;[exact A|split;[exact D|split;[exact B|split;[exact SC|split;[exact SL|split;[exact SU|]]]]]]]].
pose proof(Ykxc base u' a d s m 0(masked(word_lsl(YgM u' (area base 424))s))ltac:(lia)M Inv')as Z.
rewrite Ykxd in Z. apply Z;apply YkxP;[|lia].
destruct Inv' as((((_&UU&_)&_)&_)&_);specialize(UU 0 ltac:(lia)eq_refl);unfold Ykb in UU;rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0)in UU;exact UU.
- unfold after;lia.
- intros r z t Le Keep Ans. apply Hr;[exact Le|]. split.
+rewrite Keep;exact Gu'.
+exists(area base 216);eexists;split;[reflexivity|exact Ans].
Qed.
End QdQe.
Module QdQf.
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
Import QaP QeQ Qay QbM QT QN Qds QrN QA0 QBr.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QCE QdQK QdQN QdQQ QdQD QdQe QdQb.
Definition value_at w p j:=w2n(Ykb w p j).
Definition pair_at w p j:=value_at w p(j+1)*radix32+value_at w p j.
Definition Ykxn base a d j(w:world):=YPD w(area base 144)d 0 2/\ YPD w(area base 0)a 0 j/\ YPD w(area base 216) (a/d)j 8/\ value_at w(area base 0)j<radix32/\ value_at w(area base 0) (j+1)<radix32/\ exists q,YZX a d(radix32^j)q(pair_at w(area base 0)j).
Lemma Ykxo d:d<radix32^2 ->d=limb d 1*radix32+limb d 0.
Proof.
intros D. pose proof(Ykwq d 0)as E. rewrite N.pow_0_r,N.div_1_r in E.
change(0+1)with 1 in E;rewrite(Ykwq d 1),N.div_small in E by exact D.
rewrite N.mul_0_r,N.add_0_r,N.mul_comm,N.add_comm in E;exact E.
Qed.
Lemma Ykxp base a d m s w:pair_ready base a d m s w ->Ykxn base(a*2^s) (d*2^s) (m-1)w.
Proof.
intros(N&M&A&D&B&SC&SL&SU&(((_&Q)&V)&U)).
assert(R:radix32<=d).
{ destruct(N.le_gt_cases radix32 d);[assumption|].
destruct SC as(_&L&_);unfold limb in L;rewrite N.pow_1_r,N.div_small in L by lia;change(2^31<=0)in L;lia. }
assert(S:2^s<>0)by(apply N.pow_nonzero;lia).
assert(H0:a*2^s<radix32^(m-1)*(d*2^s)).
{ rewrite N.mul_assoc. apply N.mul_lt_mono_pos_r;[lia|].
apply N.lt_le_trans with(m:=radix32^m);[exact A|].
replace m with(N.succ(m-1))at 1 by lia;rewrite N.pow_succ_r',N.mul_comm;apply N.mul_le_mono_l;exact R. }
assert(H:a*2^s/radix32^(m-1)<d*2^s)by(apply N.div_lt_upper_bound;[apply N.pow_nonzero;discriminate|exact H0]).
split;[exact V|]. split;[intros i I J;apply U;lia|]. split.
- intros i I J;rewrite Q by lia. unfold limb.
assert(Small:a*2^s/(d*2^s)<radix32^i).
{ apply N.div_lt_upper_bound;[nia|].
apply N.lt_le_trans with(m:=radix32^(m-1)*(d*2^s)).
- exact H0.
- rewrite(N.mul_comm(d*2^s));apply N.mul_le_mono_r;apply N.pow_le_mono_r;[discriminate|exact I]. }
rewrite N.Div0.div_0_l,N.div_small by exact Small;reflexivity.
- unfold pair_at,value_at. rewrite !U by lia.
split;[apply YkwO|split;[apply YkwO|]].
exists 0;apply Ykvq;[|].
all:assert(E:a*2^s/radix32^(m-1)=limb(a*2^s) (m-1+1)*radix32+limb(a*2^s) (m-1)).
all:try(rewrite(Ykxo _(N.lt_trans _ _ _ H(proj1(YkxR d s B SC SU))))at 1;unfold limb;rewrite N.pow_0_r,N.div_1_r,N.pow_1_r,N.Div0.div_div,N.pow_add_r,N.pow_1_r;reflexivity).
+rewrite<-E;exact H.
Qed.
Lemma Ykxq base a d j w w' q:Ykxn base a d(j+1)w ->YPD w' (area base 144)d 0 2 ->YPD w' (area base 0)a 0 j ->YPD w' (area base 216) (a/d) (j+1)8 ->value_at w' (area base 0)j<radix32 ->value_at w' (area base 0) (j+1)<radix32 ->value_at w' (area base 216)j=q ->YZX(pair_at w(area base 0) (j+1)*radix32+value_at w(area base 0)j)d 1 q(pair_at w' (area base 0)j) ->Ykxn base a d j w'.
Proof.
intros(_&U&_&_&_&p&P)V U' Q' X Y Z D.
unfold value_at in D. rewrite U in D by lia.
destruct(YkwP _ _ _ _ _ _ _ P D)as(Next&Val).
split;[exact V|split;[exact U'|split;[|split;[exact X|split;[exact Y|eexists;exact Next]]]]].
intros i I J. destruct(N.eq_dec i j)as[->|];[rewrite Val;exact Z|apply Q';lia].
Qed.
End QdQf.
Module QdQg.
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
Import QaP QeQ Qay QbM QT QN Qds QrN QA0 QBr.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdQK QdQc QdQE QdQD QdQb.
Definition difference(x k q v:word 64):=(x-k-masked(q*v)%w)%w.
Definition Ykxr x k q v:=masked(difference x k q v).
Definition Ykxs(x k q v:word 64):= (word_lsr(q*v)%w 32-word_asr(difference x k q v)32)%w.
Lemma Ykxt(x y z u v q:word 64):w2n x<radix32 ->w2n y<radix32 ->w2n z<radix32 ->w2n u<radix32 ->w2n v<radix32 ->w2n q<radix32 ->YkxX(w2n z*radix32+w2n y)x v u q ->let a:=Ykxr x(n2w 0)q u in let k:=Ykxs x(n2w 0)q u in let c:=Ykxr y k q v in let h:=Ykxs y k q v in(z-h)%w=n2w 0/\ w2n a<radix32/\ w2n c<radix32/\ YZX((w2n z*radix32+w2n y)*radix32+w2n x) (w2n v*radix32+w2n u)1(w2n q) (w2n c*radix32+w2n a).
Proof.
intros X Y Z U V Q D a k c h.
destruct(YkxV x(n2w 0)q u X(N.le_0_l _)Q U)as[A K].
destruct(YkxV y k q v Y K Q V)as[C H].
destruct(Ykw1 radix32 _ _ _ _ _ _ _ _ _ _ eq_refl Z U V A C D)as[E R].
split;[|split;[exact(proj1 A)|split;[exact(proj1 C)|exact R]]].
change(w2n z=w2n h)in E. apply word_eq_w2n in E. rewrite E. word_ring.
Qed.
End QdQg.
Module QdQh.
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
Import QaP QeQ Qay QbM QT QN Qds QrN QA0 QBr.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QCE QDr QdQK QdQN QdQe QdQZ.
Definition finish_state name E q(w0:world)x m0 n top(l:env) (w:world)k:=exists i,m0<=i/\ i<=n/\ l=upd name(ValWord(n2w i))E/\ k+100*(n-i)<=top/\ wg w=wg w0/\ YPD w q x 0 8.
Lemma finish_division base a d m s w k(kx:N->Prop) (kr:panSem.v 64->world->N->Prop)i t v:2<=m ->m<=8 ->0<d ->a<radix32^m ->radix32<=d ->YPD w(area base 216) (a*2^s/(d*2^s))0 8 ->k<=17*round_price+8000 -> (forall x,x<=YXo ->kx x) -> (forall r u x,x<=YXo ->wg u=wg w ->YPD u(area base 216) (a/d)0 8 ->kr r u x) ->kept(Ykxg d)38(snd Ykxm) (pair_env base m s 0 i t v)w k kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros M U D A R Q K Hx Hr. rewrite YkxG in Q by(try apply N.pow_nonzero;lia).
unfold Ykxg,pair_env,Ykxm;cbn[snd]. lwalk;fin Hx.
rewrite span_word by lia.
match goal with|-goes _ _(While _ _) ?e _ _ _ _ _ _=>apply(Ye2(finish_state(strlit "j")e(area base 216)w(a/d) (m-1)m(17*round_price+9000)))end.
{ exists(m-2+1);split;[lia|split;[lia|split;[reflexivity|split;[unfold after;lia|auto]]]]. }
intros l u k' (j&L&J&->&Cost&Gw&Qw);enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
exists(j+1);split;[lia|split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after;lia|split;[exact Gw|]]]]].
intros z Z Y;rewrite YkR2 by lia;destruct(N.eqb_spec j z);[subst z|apply Qw;lia].
assert(E:a/d<radix32^j).
{ apply N.div_lt_upper_bound;[lia|]. apply N.lt_le_trans with(m:=radix32^m);[exact A|].
apply N.le_trans with(m:=radix32^(N.succ j));[apply N.pow_le_mono_r;[discriminate|lia]|].
rewrite N.pow_succ_r';apply N.mul_le_mono_r;exact R. }
unfold limb;rewrite N.div_small by exact E;reflexivity. }
clear G;lwalk;fin Hx.
match goal with|-goes _ _(While _ _) ?e _ _ _ _ _ _=>apply(Ye2(finish_state(strlit "i")e(area base 216)w(a/d)0 2(17*round_price+11000)))end.
{ exists 0;split;[lia|split;[lia|split;[reflexivity|split;[unfold after;lia|auto]]]]. }
intros l' u' k'' (j'&L'&J'&->&Cost'&Gw'&Qw');enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
exists(j'+1);split;[lia|split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after;lia|split;[exact Gw'|]]]]].
intros z Z Y. rewrite(Ykwe u' (area base 352)j' _(area base 216)z)by(apply Ykwd;lia). apply Qw';lia. }
clear G;lwalk;fin Hx;apply Hr;[unfold YXo,after;lia|exact Gw'|exact Qw'].
Qed.
End QdQh.
Module QdQi.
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
Import QaP QeQ Qay QbM QT QN Qds QrN QA0 QBr.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QCE QDr QdQK QdQN QdQO QdQe QdQf QdQh.
Definition round_body:=match fst Ykxm with While _ p=>p|_=>Skip end.
Definition rounds base a d m s w0(l:env) (w:world)k:=exists j i,j<m/\ wg w=wg w0/\ l=pair_env base m s j i(Ykb w(area base 144)1) (Ykb w(area base 144)0) /\ Ykxn base(a*2^s) (d*2^s)j w/\ k+round_price*j<=17*round_price+7900.
Definition one_pair a d:=forall base m s w0 j i w k(kx:N->Prop) (kb:env->world->N->Prop) (kr:panSem.v 64->world->N->Prop),pair_ready base a d m s w0 ->0<j ->j<m ->wg w=wg w0 ->Ykxn base(a*2^s) (d*2^s)j w ->k+round_price*j<=17*round_price+7900 -> (forall x,x<=YXo ->kx x) ->kept(Ykxg d)37 round_body(pair_env base m s j i(Ykb w(area base 144)1) (Ykb w(area base 144)0))w(after k 4)kx kb(rounds base a d m s w0)kr.
Lemma all_pairs a d:one_pair a d ->pair_loop a d.
Proof.
intros Step base m s w k kx kr Ready K Hx Hr.
pose proof Ready as(N&M&A&D&B&SC&SL&SU&_).
unfold Ykxm;cbn[fst snd].
apply(Ye2(rounds base a d m s w)).
{ exists(m-2+1),(n2w 0);split;[lia|split;[reflexivity|split;[reflexivity|split]]].
- replace(m-2+1)with(m-1)by lia;exact(Ykxp _ _ _ _ _ _ Ready).
- unfold round_price;lia. }
intros l u k' (j&i&J&Gu&->&Win&Pay).
apply kept_turn;[change(kx(after k' 4));fin Hx|unfold pair_env;reduce;split;intro G].
- apply more_left in G;[|unfold wrap;lia].
apply(Step base m s w j i u k' kx);assumption.
- apply Ykxj in G;[subst j|unfold wrap;lia].
assert(R:radix32<=d).
{ destruct(N.le_gt_cases radix32 d);[assumption|].
destruct SC as(_&L&_);unfold limb in L;rewrite N.pow_1_r,N.div_small in L by lia;change(2^31<=0)in L;lia. }
destruct Win as(_&_&Q&_).
refine(finish_division base a d m s u(after k' 4)kx kr i(Ykb u(area base 144)1) (Ykb u(area base 144)0)N M D A R Q _ Hx _).
+unfold after;lia.
+intros r z t Le Keep Ans;apply Hr;[exact Le|rewrite Keep;exact Gu|exact Ans].
Qed.
Theorem two_from_round F a d:one_pair a d ->two_case F a d.
Proof. intro S;apply two_digits,all_pairs;exact S. Qed.
End QdQi.
Module QdQj.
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
Import QaP QeQ Qay QbM QT QN Qds QrN QA0 QBr.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QCE QdQK QdQc QdQD QdQN QdQf QdQg.
Definition Ykxu w p i x:=stored w(cell p i)x.
Definition Ykxv base w j a c q:=let un:=area base 0 in let qp:=area base 216 in Ykxu(Ykxu(Ykxu(Ykxu w un j a)un(j+1)c)qp j q)un(j+2) (n2w 0).
Lemma Ykxw w p i j c:i<=16 ->j<=16 ->Ykb(Ykxu w p i c)p j=if i=?j then c else Ykb w p j.
Proof. exact(YkR2 w p i j c). Qed.
Lemma Ykxx w base x y i j c:x+8*i<1024 ->y+8*j<1024 ->x+8*i<>y+8*j ->Ykb(Ykxu w(area base x)i c) (area base y)j=Ykb w(area base y)j.
Proof. intros;apply Ykwe;apply Ykwd;assumption. Qed.
Lemma Ykxy base a d j w(lo hi q:word 64):j<8 ->Ykxn base a d(j+1)w ->w2n lo<radix32 ->w2n hi<radix32 ->YZX(pair_at w(area base 0) (j+1)*radix32+value_at w(area base 0)j)d 1(w2n q) (w2n hi*radix32+w2n lo) ->Ykxn base a d j(Ykxv base w j lo hi q).
Proof.
intros J Win L H D.
assert(E:forall i k,i<>k -> (i=?k)=false)by(intros;apply N.eqb_neq;assumption).
pose proof Win as(V&U&Q&_).
assert(A:value_at(Ykxv base w j lo hi q) (area base 0)j=w2n lo).
{ unfold Ykxv,value_at. rewrite Ykxw by lia.
rewrite E,Ykxx by lia.
rewrite !Ykxw by lia. rewrite E,N.eqb_refl by lia;reflexivity. }
assert(C:value_at(Ykxv base w j lo hi q) (area base 0) (j+1)=w2n hi).
{ unfold Ykxv,value_at. rewrite Ykxw by lia.
rewrite E,Ykxx by lia.
rewrite Ykxw,N.eqb_refl by lia;reflexivity. }
apply(Ykxq _ _ _ _ _ _(w2n q)Win).
- intros i I Y;unfold Ykxv;rewrite !Ykxx by lia;apply V;lia.
- intros i I Y;unfold Ykxv. rewrite Ykxw by lia.
rewrite E,Ykxx by lia.
rewrite !Ykxw by lia. repeat rewrite E by lia. apply U;lia.
- intros i I Y;unfold Ykxv;rewrite Ykxx,Ykxw by lia.
rewrite E,!Ykxx by lia;apply Q;lia.
- rewrite A;exact L.
- rewrite C;exact H.
- unfold Ykxv,value_at;rewrite Ykxx,Ykxw,N.eqb_refl by lia;reflexivity.
- unfold pair_at at 2;rewrite C,A;exact D.
Qed.
Lemma Ykxz base a d j w(q:word 64):j<8 ->d<radix32^2 ->Ykxn base a d(j+1)w ->let un:=area base 0 in let vn:=area base 144 in let x:=Ykb w un j in let y:=Ykb w un(j+1)in let z:=Ykb w un(j+1+1)in let u:=Ykb w vn 0 in let v:=Ykb w vn 1 in w2n q<radix32 ->YkxX(pair_at w un(j+1))x v u q ->let a0:=Ykxr x(n2w 0)q u in let k:=Ykxs x(n2w 0)q u in let c:=Ykxr y k q v in let h:=Ykxs y k q v in(z-h)%w=n2w 0/\ Ykxn base a d j(Ykxv base w j a0 c q) /\ Ykb(Ykxv base w j a0 c q)vn 0=u/\ Ykb(Ykxv base w j a0 c q)vn 1=v.
Proof.
intros J B Win un vn x y z u v Q E a0 k c h.
pose proof Win as(V&U&_&Y&Z&_).
assert(X:w2n x<radix32)by(unfold x,un;rewrite U by lia;apply YkwO).
assert(A:w2n u=limb d 0)by(apply V;lia).
assert(C:w2n v=limb d 1)by(apply V;lia).
destruct(Ykxt x y z u v q X Y Z ltac:(rewrite A;apply YkwO)ltac:(rewrite C;apply YkwO)Q E)as(T&L&H&D).
split;[exact T|]. split.
- apply Ykxy;[exact J|exact Win|exact L|exact H|].
rewrite A,C,<-Ykxo in D by exact B;exact D.
- unfold Ykxv,vn;split;rewrite !Ykxx by lia;reflexivity.
Qed.
End QdQj.
Module QdQk.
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
Import QaP QeQ Qay QbM QT QN Qds QrN QA0 QBr.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QCE QDr QdQK QdQc QdQE QdQb QdQN QdQf QdQe QdQi QdQJ.
Definition estimating E w0 hi x top low bound(l:env) (w:world)k:=exists q r g,w=w0/\ YkxT hi x top low q r/\ (g=false ->YkxX hi x top low q) /\ l=upd(strlit "again") (ValWord(n2w(if g:bool then 1 else 0))) (upd(strlit "rhat") (ValWord r) (upd(strlit "qhat") (ValWord q)E)) /\ k+60*(w2n q+(if g then 1 else 0))<=bound.
Lemma ixs j: (n2w j+n2w 2:word 64)%w=n2w(j+1+1) /\ (n2w j+n2w 2-n2w 1:word 64)%w=n2w(j+1) /\ (n2w j+n2w 2-n2w 2:word 64)%w=n2w j.
Proof.
rewrite<-!word_add_n2w. replace(n2w 2:word 64)with(n2w 1+n2w 1:word 64)%w by reflexivity.
repeat split;word_ring.
Qed.
Definition after_trial:panLang.prog 64:=ltac:(let p:=eval cbv[round_body Ykxm fst]in round_body in match p with context[Dec(strlit "k") ?sh ?x ?r]=>exact(Dec(strlit "k")sh x r)end).
Definition estimated_env base m s h i w q r:env:= [(strlit "again",ValWord(n2w 0));(strlit "rhat",ValWord r); (strlit "qhat",ValWord q);(strlit "ujn2",ValWord(Ykb w(area base 0)h)); (strlit "ujn1",ValWord(Ykb w(area base 0) (h+1))); (strlit "ujn",ValWord(Ykb w(area base 0) (h+1+1)))]++pair_env base m s h i(Ykb w(area base 144)1) (Ykb w(area base 144)0).
Definition discard_trial l:=drop_name(strlit "ujn") (drop_name(strlit "ujn1") (drop_name(strlit "ujn2") (drop_name(strlit "qhat") (drop_name(strlit "rhat") (drop_name(strlit "again")l))))).
Definition after_estimate a d:=forall base m s w0 h i w k(kx:N->Prop) (kb:env->world->N->Prop) (kr:panSem.v 64->world->N->Prop)q r cost,pair_ready base a d m s w0 ->h+1<m ->wg w=wg w0 ->Ykxn base(a*2^s) (d*2^s) (h+1)w ->k+round_price*(h+1)<=17*round_price+7900 -> (forall x,x<=YXo ->kx x) ->cost<=k+257698043000 ->w2n q<radix32 ->YkxX(pair_at w(area base 0) (h+1)) (Ykb w(area base 0)h) (Ykb w(area base 144)1) (Ykb w(area base 144)0)q ->kept(Ykxg d)37 after_trial(estimated_env base m s h i w q r)w(after cost 4)kx kb(fun l=>rounds base a d m s w0(discard_trial l))kr.
Theorem one_exact a d:after_estimate a d ->one_pair a d.
Proof. intro Finish.
intros base m s w0 j i w k kx kb kr Ready P J Gw Win Pay Hx.
pose proof Ready as(N&M&A&D&B&SC&SL&SU&_).
destruct(YkxR d s B SC SU)as(Bound&Top).
assert(Room:k+round_price<=17*round_price+7900)by(unfold round_price in*;lia).
assert(Hx':forall x,x<=k+round_price ->kx x)by(intros;apply Hx;unfold YXo,round_price in*;lia).
remember(j-1)as h. assert(j=h+1)by lia;subst j;clear Heqh.
pose proof Win as(V&U&_&Y&Z&p&R).
set(x:=Ykb w(area base 0)h).
set(y:=Ykb w(area base 0) (h+1)).
set(z:=Ykb w(area base 0) (h+1+1)).
set(t:=Ykb w(area base 144)1).
set(v:=Ykb w(area base 144)0).
change(w2n y<radix32)in Y. change(w2n z<radix32)in Z.
assert(X:w2n x<radix32)by(unfold x;rewrite U by lia;apply YkwO).
assert(T:w2n t<radix32)by(unfold t;rewrite V by lia;apply YkwO).
assert(VV:w2n v<radix32)by(unfold v;rewrite V by lia;apply YkwO).
assert(Hi:w2n z*radix32+w2n y<radix32*w2n t+w2n v).
{ unfold t,v;rewrite !V by lia. rewrite(N.mul_comm radix32),<-Ykxo by exact Bound. exact(proj1 R). }
destruct(ixs h)as(Ix&Iy&Iz).
unfold round_body,Ykxm,Ykxg,pair_env;cbn[fst].
lwalk;try solve[apply Hx';unfold after,round_price;lia].
all:replace(h+1-1)with h in*by lia;rewrite ?Ix,?Iy,?Iz in*;fold x y z t v in H2|- *.
2,3:apply YyW in H2;cbn[word_cmp]in H2;rewrite YpD in H2;apply Bool.negb_false_iff,N.ltb_lt in H2.
2:{ exists z,y,t;split;[reflexivity|exact(conj H2(conj Y T))]. }
1:apply Ytt in H2;cbn[word_cmp]in H2;rewrite YpD in H2;apply Bool.negb_true_iff,N.ltb_ge in H2;fold z in Sh;apply YkQy in Sh;[subst w1|reflexivity].
2:match goal with H:YkwL _ _ _ _|- _=>destruct H as(u1&u2&u3&q0&r0&Eq&Ret&->&QR);injection Eq as<- <- <-;injection Ret as E;try rewrite E end.
all:match goal with|-goes _ _(While _ _) ?e _ _ _ _ _ _=>apply(Ye2(estimating e w(pair_at w(area base 0) (h+1))x t v(k+257698043000)))end.
1:{ exists(n2w 4294967295),(joined z y-n2w 4294967295*t)%w,true.
split;[reflexivity|split;[exact(YkxU x y z t v X Y Z T VV Hi H2)|]].
split;[discriminate|split;[reflexivity|]].
change(w2n(n2w 4294967295:word 64))with 4294967295;unfold after;lia. }
2:{ assert(QR':YkxT(pair_at w(area base 0) (h+1))x t v q0 r0).
{ apply Ykvy;[exact T|exact X| |exact QR]. change(w2n z*radix32+w2n y<radix32*w2n t).
change(w2n z<w2n t)in H2;unfold radix32 in*;lia. }
exists q0,r0,true;split;[reflexivity|split;[exact QR'|split;[discriminate|split;[reflexivity|]]]].
pose proof(proj1(proj2 QR'))as Q;unfold radix32 in Q;unfold after;lia. }
all:intros env1 wm1 cost1(q&r&g&->&Tr&End&->&Cost);enter' Hx'.
1,3:destruct g;[|exfalso;apply G;reflexivity];lwalk;try solve[apply Hx';unfold after,round_price in*;lia].
1-6:repeat match goal with|E:wordLang.word_sh ast.Lsl _ _=Some ?o|- _=>apply YkQy in E;[subst o|reflexivity] |E:(if word_cmp Lower _ _ then _ else _)<>_|- _=>apply Ytt in E;cbn[word_cmp]in E;rewrite YpD in E;apply N.ltb_lt in E|E:(if word_cmp Lower _ _ then _ else _)=_|- _=>apply YyW in E;cbn[word_cmp]in E;rewrite YpD in E;apply N.ltb_ge in E end.
1,4:lazymatch goal with C:w2n _<w2n(?q*_)%w,R0:w2n ?r<w2n(n2w 4294967296) |- _=>destruct(YkxW _ _ _ _ _ _ X T VV Tr R0 C)as(Tr'&Drop);assert(Nq:w2n q<>0)by(intro Eq;rewrite YkxS,Eq,N.mul_0_l in C by(try exact VV;exact(proj1(proj2 Tr)));lia);exists(q-n2w 1)%w,(r+t)%w,true;split;[reflexivity|split;[exact Tr'|split;[discriminate|split;[reflexivity|rewrite Drop;unfold after;lia]]]]end.
1-4:match goal with T0:YkxT _ _ _ _ ?q ?r|- _=>exists q,r,false end;split;[reflexivity|split;[exact Tr|split;[|split;[reflexivity|unfold after;lia]]]].
1-4:intros _;apply(YkxY _ _ _ _ _ _ X VV Tr);first[left;assumption|right;split;assumption].
all:destruct g;[discriminate G|specialize(End eq_refl)].
all:refine(Finish base m s w0 h i w k kx _ kr q r cost1 Ready J Gw Win Pay Hx _(proj1(proj2 Tr))End);lia.
Qed.
End QdQk.
Module QdQl.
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
Import QaP QeQ Qay QbM QT QN Qds QrN QA0 QBr.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QCE QDr QdQb QdQN QdQg QdQe QdQj QdQk.
Definition borrow_env base m s h w q r i b:env:= (strlit "k",ValWord b)::estimated_env base m s h(n2w i)w q r.
Definition borrow_loop base m s h w q r k(l:env) (u:world)cost:=let un:=area base 0 in let vn:=area base 144 in let x:=Ykb w un h in let y:=Ykb w un(h+1)in let v:=Ykb w vn 0 in let t:=Ykb w vn 1 in let low:=Ykxr x(n2w 0)q v in let b1:=Ykxs x(n2w 0)q v in let high:=Ykxr y b1 q t in let b2:=Ykxs y b1 q t in let w1:=Ykxu w un h low in let w2:=Ykxu w1 un(h+1)high in(l=borrow_env base m s h w q r 0(n2w 0) /\ u=w/\ cost<=k+257698043100) \/ (l=borrow_env base m s h w q r 1 b1/\ u=w1/\ cost<=k+257698043300) \/ (l=borrow_env base m s h w q r 2 b2/\ u=w2/\ cost<=k+257698043500).
Theorem after_correct a d:after_estimate a d.
Proof.
intros base m s w0 h i w k kx kb kr q r cost Ready J Gw Win Pay Hx C Q End.
pose proof Ready as(N&M&A&D&B&SC&SL&SU&_).
destruct(YkxR d s B SC SU)as(Bound&Top).
assert(Room:k+round_price<=17*round_price+7900)by(unfold round_price in*;lia).
assert(Hx':forall x,x<=k+round_price ->kx x)by(intros;apply Hx;unfold YXo,round_price in*;lia).
unfold after_trial,estimated_env,pair_env,discard_trial;cbn[List.app].
lwalk;try solve[apply Hx';unfold after,round_price in*;lia].
apply(Ye2(borrow_loop base m s h w q r k)).
{ left;split;[reflexivity|split;[reflexivity|unfold after;lia]]. }
intros l u e[(->&->&K)|[(->&->&K)|(->&->&K)]].
all:unfold borrow_env,estimated_env,pair_env;cbn[List.app];enter' Hx'.
2,4:discriminate G.
3:exfalso;apply G;reflexivity.
1,2:lwalk;try solve[apply Hx';unfold after,round_price in*;lia].
1,2:apply(f_equal(fun o=>match o with Some y=>y|None=>n2w 0 end))in Sh,Sh0;cbv beta iota in Sh,Sh0;subst w1 w2.
- rewrite(word_add_n2w 0 h),N.add_0_l.
right;left;split;[reflexivity|split;[reflexivity|unfold after;lia]].
- rewrite(word_add_n2w 1 h),(N.add_comm 1 h).
pose(low:=Ykxr(Ykb w(area base 0)h) (n2w 0)q(Ykb w(area base 144)0)).
pose proof(Ykxw w(area base 0)h(h+1)low ltac:(lia)ltac:(lia))as R1.
rewrite(proj2(N.eqb_neq h(h+1))ltac:(lia))in R1.
pose proof(Ykxx w base 0 144 h 1 low ltac:(lia)ltac:(lia)ltac:(lia))as R2.
unfold Ykb in R1,R2;unfold low in R1,R2;rewrite R1,R2.
right;right;split;[reflexivity|split;[reflexivity|unfold after;lia]].
- pose proof(Ykxz base(a*2^s) (d*2^s)h w q ltac:(lia)Bound Win Q End)as Post.
cbv zeta in Post;destruct Post as(TT&Win'&V0&V1).
lwalk;try solve[apply Hx';unfold after,round_price in*;lia].
+rewrite TT in H;exfalso;apply H;reflexivity.
+rewrite TT,word_add_n2w.
exists h,(n2w 2);split;[lia|split;[exact Gw|split]].
*match type of V0 with Ykb ?u _ _=_=>transitivity(pair_env base m s h(n2w 2) (Ykb u(area base 144)1) (Ykb u(area base 144)0))end;[rewrite V0,V1;reflexivity|reflexivity].
*split;[exact Win'|unfold after,round_price in*;lia].
Qed.
End QdQl.
Module QdQm.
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
Import QaP QeQ Qay QbM Qao QT QN Qbn Qds QrN QA0 QBr.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdQY QdQl QdQk QdQi.
Theorem sharp_blob_price F: @Yb1 F YA(Yh guestFn_calculate_blob_gas_price)6000000000000100.
Proof. apply blob_from_two. intros a d _ _ _. apply two_from_round,one_exact,after_correct. Qed.
End QdQm.
Module QdQn.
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
Import QaP QeQ Qay QbM QT QN Qds QrN QA0 QBr QCE QDr QdJK Q7t Qbx Qa4x Qk5 Qxk Qa0B QrR QJ Qhj Qqj QaHS Qa8 Qpk QdJJ QdJp QdJY.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdJq Qcn Qfl QdQm.
  Definition blob_price:N:=6000000000000100.
Definition Yky0:=List.fold_left YkO1(List.map strlit["calculate_excess_blob_gas";"validate_header"]) (YkYI|+ (strlit "calculate_blob_gas_price",blob_price)).
Local Transparent Yi guestAst.
Lemma Yky1:Yky(strlit "calculate_blob_gas_price") [(strlit "excess_blob_gas",One)] (Yh guestFn_calculate_blob_gas_price)quad.
Proof. look_up. Qed.
Local Opaque Yi guestAst.
Lemma Yky2 F:@Ydq F(YaI Yky0).
Proof. unfold Yky0;apply YkO4;exact(YlX _ _ _ _ _ _(YkYJ F)Yky1(@sharp_blob_price F)). Qed.
Definition Yky3:N:=10883585092138164305554.
Example blob_header_checked:YaI Yky0(strlit "validate_header")=Some Yky3.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yky0.
Definition Yky4 f:=if bool_decide(f=strlit "validate_header")then Some Yky3 else if bool_decide(f=strlit "validate_headers")then Some headers_price else if bool_decide(f=strlit "nodedb_build")then Some database_price else Yc3d f.
Definition Yky5 vh si ph eb f:=if bool_decide(f=strlit "is_valid_versioned_hashes")then Some vh else if bool_decide(f=strlit "execute_block")then Some eb else if bool_decide(f=strlit "payload_header")then Some ph else if bool_decide(f=strlit "state_init")then Some si else Yky4 f.
Definition Yky6 f:=if bool_decide(f=strlit "is_valid_versioned_hashes") || (bool_decide(f=strlit "execute_block") ||bool_decide(f=strlit "payload_header") ||bool_decide(f=strlit "state_init"))then Some(0,[f])else option_map Y4y(Yky4 f).
Definition Yky7 vh si ph eb(f:funname):N:=if bool_decide(f=strlit "is_valid_versioned_hashes")then vh else Yamw si ph eb f.
  Definition Yky8:N:=8514195507562038337002448.
Example blob_attempt_structure:fine_open_quote Yky6(Yh guestFn_run_attempt)=Some(Yky8,List.map strlit["state_init";"payload_header";"is_valid_versioned_hashes";"execute_block"]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yky4.
Lemma Yky9 vh si ph eb f:YWb(Yky7 vh si ph eb) (Yky6 f) (Yky5 vh si ph eb f).
Proof.
unfold Yky6,Yky5;destruct(bool_decide(f=strlit "is_valid_versioned_hashes"))eqn:V,(bool_decide(f=strlit "execute_block"))eqn:E, (bool_decide(f=strlit "payload_header"))eqn:P,(bool_decide(f=strlit "state_init"))eqn:S;try apply Yamh;intros t[= <-];unfold open_value,Yky7,Yamw;cbn[fst snd map fold_right];rewrite ?V,?E,?P,!N.add_0_r;reflexivity.
Qed.
Theorem YkyA vh si ph eb:Yda(Yky5 vh si ph eb) (Yh guestFn_run_attempt)=Some(Yky8+vh+si+ph+eb).
Proof.
pose proof(Yamm _ _ _(Yky9 vh si ph eb)_ _ blob_attempt_structure)as Eq.
rewrite Eq;change(Some(Yky8+(si+(ph+(vh+(eb+0)))))=Some(Yky8+vh+si+ph+eb));f_equal;lia.
Qed.
Local Transparent Yky4.
Lemma YkyB F:@Ydq F Yky4.
Proof.
intros f args p sh n D;unfold Yky4;destruct(bool_decide(f=strlit "validate_header"))eqn:B.
{ apply bool_decide_spec in B;subst f;intros[= <-];exact(Yky2 F _ _ _ _ _ D blob_header_checked). }
destruct(bool_decide(f=strlit "validate_headers"))eqn:C.
{ apply bool_decide_spec in C;subst f;intros[= <-].
assert(L:FLOOKUP Yi(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,Comb[One;One])))by(vm_compute;reflexivity).
rewrite L in D;injection D as _<- _;pose proof(headers_work F)as H;rewrite headers_checked in H;exact H. }
destruct(bool_decide(f=strlit "nodedb_build"))eqn:G.
{ apply bool_decide_spec in G;subst f;intros[= <-];rewrite(proj2(proj2 database_declarations))in D;injection D as _<- _;exact(database_work F). }
exact(Yc3e _ _ _ _ _ D).
Qed.
Local Opaque Yky4 Yky8.
Theorem YkyC {F} root(start:state 64 F)vh si ph eb:YbZ root start YAb vh ->YbZ root start(Yh guestFn_state_init)si ->YbZ root start(Yh guestFn_payload_header)ph ->YbZ root start(Yh guestFn_execute_block)eb ->YbZ root start(Yh guestFn_run_attempt) (Yky8+vh+si+ph+eb).
Proof.
intros Vh Si Ph Eb;refine(YMu root start _(Yky5 vh si ph eb)_ _ _(YSG _) (YkyA vh si ph eb)).
intros f ps p sh n D;unfold Yky5;destruct attempt_decls as(S&P&E&V).
destruct(bool_decide(f=strlit "is_valid_versioned_hashes"))eqn:B9.
{ apply bool_decide_spec in B9;subst f;intros[= <-];rewrite V in D;injection D as _<- _;exact Vh. }
destruct(bool_decide(f=strlit "execute_block"))eqn:B0.
{ apply bool_decide_spec in B0;subst f;intros[= <-];rewrite E in D;injection D as _<- _;exact Eb. }
destruct(bool_decide(f=strlit "payload_header"))eqn:B1.
{ apply bool_decide_spec in B1;subst f;intros[= <-];rewrite P in D;injection D as _<- _;exact Ph. }
destruct(bool_decide(f=strlit "state_init"))eqn:B2.
{ apply bool_decide_spec in B2;subst f;intros[= <-];rewrite S in D;injection D as _<- _;exact Si. }
intros Price;apply Ydr;exact(YkyB _ _ _ _ _ _ D Price).
Qed.
Theorem YkyD vh:YjL YAb vh ->phase_ok Attempt(Yky8+vh).
Proof. intro V;refine(Ya8 _ _ _(Yab _ _ Ye5 V));intros input ctxt s0 k(_&Vh);cbv zeta;intros a b c A B C;exact(YkyC _ _ vh a b c Vh A B C). Qed.
End QdQn.
Module QdQo.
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
Import QN QT.
Open Scope N_scope.
Import Qa1 QaM Qak Qa5 QJ.
Local Opaque evaluate Yi.
Import QfX.
Import Parameters SourceSemantics.
Import Qad Qax ProtectedGlobal.
Import Q5X Q7j QWx Qa7 QgI Qf0 QtU QbX Qa7X QlY Qbt QaS Qcw.
Definition YVw(gs:fmap varname(v 64)):N:=match FLOOKUP gs(strlit "heap_ptr")with|Some(Val(panSem.Word p))=>if w2n p<=?w2n Yy then w2n Yy-w2n p else w2n Yy+400|_=>w2n Yy+400 end.
Theorem YkyE {F}(s t:state 64 F)ret:code s=Yi ->evaluate(YxM,s)=(Some(panSem.Return ret),t) ->YVw(globals t)+400<=YVw(globals s).
Proof.
intros C E.
destruct(Yhh _ _ _ _ tx_alloc_path _ _ _ _ _(reached_root _ s)E)as(a&z&Path&R&_&Bind).
destruct(YsJ _ _ _ _ _ Path _ _ Bind)as(last&End&Mem);rewrite E in End;injection End as<-.
pose proof(YbDb _ _ _ _ _ Path C ltac:(vm_compute;reflexivity))as Same.
pose proof(eq_trans(YlT _ _ _ _ R)C)as Ca.
rewrite evaluate_eqn in Bind;cbn[evaluate_body]in Bind.
change(extra.OPT_MMAP(eval a) [Const(n2w 400)])with(Some[ValWord(n2w 400:word 64)])in Bind;cbn beta iota in Bind.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate Bind].
destruct(clock a=?0)eqn:Tick;[discriminate Bind|];rewrite fix_clock_evaluate in Bind.
destruct(evaluate(b,_))as[[r|]mid]eqn:Call;[destruct r|];try discriminate Bind.
destruct(_&&_)%bool eqn:Sh;[|discriminate Bind].
destruct(evaluate(YPo,_))as[r last]eqn:Tail;injection Bind as -> <-.
rewrite Ca in L.
destruct(Yed _ _ _ _ _ _ _ _ Yey L)as(n&Eq&Arg& ->).
injection Eq as<-.
destruct(Yd8(set_locals ls(dec_clock a))mid(n2w 400)_ Ca Arg Call)as(p&Hp&Room&Upper&_&_&G).
assert(A:YaJ(w2n(Yac p(n2w 400))) (globals mid)).
{ exists(Yac p(n2w 400));split;[rewrite G,FLOOKUP_UPDATE;reflexivity|split;[lia|exact Upper]]. }
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st)in Tail end.
assert(C1:code first=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)Ca).
destruct(Yie YPo first last _ ret C1 ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)A Tail)as(h&Ptr&Grow&Hi).
unfold YVw;unfold heap_key in Same.
change(FLOOKUP(globals a)(strlit "heap_ptr")=Some(ValWord p))in Hp.
rewrite(f_equal snd Mem:globals t=globals last),Ptr,<-Same,Hp;cbn[ValWord];rewrite(proj2(N.leb_le _ _)Hi).
change(w2n(n2w 400:word 64))with 400 in Room.
destruct(w2n p<=?w2n Yy)eqn:Le;[apply N.leb_le in Le;specialize(Room Le)|];lia.
Qed.
Definition decoder:=Yh guestFn_decode_transaction.
Definition wrapper_call:=match decoder with Dec _ _ _(Dec _ _ _(Seq c _))=>c|_=>Skip end.
Local Lemma YkyF {F} (s t:state 64 F) :code s=Yi ->evaluate(wrapper_call,s)=(None,t) ->exists ret,FLOOKUP(locals t)(strlit "tx")=Some ret/\YVw(globals t)+400<=YVw(globals s).
Proof.
intros C E;unfold wrapper_call,decoder,Yh,guestFn_decode_transaction in E;cbn[body]in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|];[|discriminate E].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
assert(D:FLOOKUP Yi(strlit "decode_transaction_rlp")=Some([(strlit "p",One);(strlit "len",One)],(YxM,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C D L)as ->.
destruct(evaluate(YxM,set_locals ls(dec_clock s)))as[[r|]z]eqn:Call;try destruct r;try discriminate E.
- destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _);[|discriminate E];injection E as<-.
exists v;split;[cbn[set_kvar set_locals set_var locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(YkyE(set_locals ls(dec_clock s))z v C Call)].
- destruct(bool_decide _)in E;[|discriminate E];destruct(FLOOKUP _ _)in E;[|discriminate E].
destruct(_&&_)%bool in E;[|discriminate E];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(eval _ _)in E;[|discriminate E];destruct(_&&_)%bool in E;discriminate E.
Qed.
Import Qa3.
Local Lemma YkyG {F} dst tag key h f args: @Yahz F h -> @Yahz F(Call(Some(Some dst,Some(tag,(key,h))))f args).
Proof.
intros IH st t r E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _);[|injection E as<- _;exact I];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|injection E as<- _;exact I].
destruct(clock st=?0);[injection E as<- _;exact I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]u];[destruct res|];try solve[injection E as<- _;exact I].
- destruct dst;destruct(negb _)in E;[injection E as<- _;exact I|];destruct(is_valid_value _ _ _ _)in E;injection E as<- _;exact I.
- destruct(bool_decide _)in E;[|injection E as<- _;exact I];destruct(FLOOKUP _ _)in E;[|injection E as<- _;exact I].
destruct(_&&_)%bool in E;[exact(IH _ _ _ E)|injection E as<- _;exact I].
Qed.
Local Lemma YkyH {F} id e:@Yahz F(Raise id e).
Proof. intros a b r E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(FLOOKUP _ _)in E;[destruct(eval _ _)in E;[destruct(_&&_)%bool in E|]|];injection E as<- _;exact I. Qed.
Theorem YkyI {F}(s t:state 64 F)ret:code s=Yi ->evaluate(decoder,s)=(Some(panSem.Return ret),t) ->YVw(globals t)+400<=YVw(globals s).
Proof.
intros M E;destruct(returned_decl _ _ _ _ _ _ _ E)as(x&u&_&A& ->).
destruct(returned_decl _ _ _ _ _ _ _ A)as(y&z&_&B& ->).
lazymatch type of B with evaluate(_,?st)=_=>set(st0:=st)in*end.
change(evaluate(Seq wrapper_call(panLang.Return(Var Local(strlit "tx"))),st0)=(Some(panSem.Return ret),z))in B.
rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite fix_clock_evaluate in B.
destruct(evaluate(wrapper_call,st0))as[[r|]v]eqn:Call.
{ injection B as ->_;assert(H:@Yahz F wrapper_call)by(apply YkyG;apply YkyH);exact(False_rect _(H st0 v _ Call)). }
rename B into Tail.
destruct(YkyF st0 v M Call)as(rv&Assigned&Growth).
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval]in Tail;rewrite Assigned in Tail;destruct(_<=? _)in Tail;[injection Tail as -> <-|discriminate Tail].
exact Growth.
Qed.
End QdQo.
Module QdQp.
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
Import QN QT.
Open Scope N_scope.
Import QaM Qak QJ.
Local Opaque evaluate Yi.
Import QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QdQo QaS Qme Qa4x Qbn QdJq Qao.
Lemma YkyJ gs:YVw gs<=w2n Yy+400.
Proof.
unfold YVw;destruct(FLOOKUP _ _)as[[[p]| |]|];try lia;destruct(_<=?_);lia.
Qed.
Lemma YkyK gs gs':YVw gs<w2n Yy+400 -> (forall low,YaJ low gs ->YaJ low gs') ->YVw gs'<=YVw gs.
Proof.
unfold YVw;destruct(FLOOKUP gs _)as[[[p]| |]|]eqn:H;try lia.
destruct(w2n p<=?w2n Yy)eqn:Le;[apply N.leb_le in Le|lia].
intros _ Keep;destruct(Keep(w2n p) (ex_intro _ p(conj H(conj(N.le_refl _)Le))))as(h&P&L&U).
rewrite P;cbn[ValWord];rewrite(proj2(N.leb_le _ _)U);lia.
Qed.
Definition row_tail:=match snd YamS with DecCall _ _ _ _ q=>q|_=>Skip end.
Lemma YkyL {F}(s t:state 64 F)res: (res=None \/res=Some panSem.Continue) ->code s=Yi ->evaluate(snd YamS,s)=(res,t) ->YVw(globals t)+400<=YVw(globals s).
Proof.
intros Resume C E.
unfold YamS,YAb,Yh,guestFn_is_valid_versioned_hashes in E;cbn[body snd]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|destruct Resume as[->| ->];discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|destruct Resume as[->| ->];discriminate E];destruct(clock s=?0)eqn:Tick;[destruct Resume as[->| ->];discriminate E|].
rewrite fix_clock_evaluate in E;destruct(evaluate(b,_))as[[r|]z]eqn:R;[destruct r|];try solve[destruct Resume as[->| ->];discriminate E].
destruct(_&&_)%bool in E;[|destruct Resume as[->| ->];discriminate E].
lazymatch type of E with context[evaluate(?q,?st)]=>destruct(evaluate(q,st))as[r last]eqn:Body end.
injection E as -> <-.
assert(D:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(decoder,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C D L)as ->.
pose proof(YkyI(set_locals ls(dec_clock s))z _ C R)as Grow.
change(YVw(globals z)+400<=YVw(globals s))in Grow.
change(YVw(globals last)+400<=YVw(globals s)).
assert(Kept:YVw(globals last)<=YVw(globals z)).
{ apply YkyK;[pose proof(YkyJ(globals s));lia|].
intros low Old.
lazymatch type of Body with evaluate(_,?st)=_=>set(first:=st)in Body end.
assert(C1:code first=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ R)C).
exact(YGM row_tail first last low res C1 ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Old Body ltac:(destruct Resume as[->| ->];exact I)). }
lia.
Qed.
Definition decoder_rows:N:=7381977.
Definition YkyM:=While(fst YamS) (snd YamS).
Theorem YkyN F:@Yb1 F YA YkyM(YA YkyM+(YA YkyM+YkYN)*decoder_rows).
Proof.
intros s r t k M E Good Work.
set(rank:=fun u:state 64 F=>1+YVw(globals u)/400).
assert(B:k<=YA YkyM+(YA YkyM+YkYN)*rank s).
{ unfold YkyM.
eapply(Yos YA(fst YamS) (snd YamS) (fun st j=>mapped st/\j=rank st)YkYN); [|exact(conj M eq_refl)|exact E|exact Good|exact Work].
intros st j w res u(Map& ->)G Nz Tick Step NT.
split;[intros h;exact(YkYP F(dec_clock st)res u h Map Step NT)|].
unfold rank;destruct res as[exit|];[destruct exit|];try lia.
all:exists(rank u);split.
1,3:match type of Step with _=(?kind,_)=>pose proof(YkyL(dec_clock st)u kind ltac:(first[left;reflexivity|right;reflexivity]) (proj1 Map)Step)as Growth end;change(YVw(globals u)+400<=YVw(globals st))in Growth;unfold rank;lia.
all:exact(conj(YI _(dec_clock st)_ _ Step Map)eq_refl). }
eapply N.le_trans;[exact B|apply N.add_le_mono_l,N.mul_le_mono_l].
unfold rank,decoder_rows;pose proof(YkyJ(globals s))as U;change(w2n Yy)with 2952790016 in U;lia.
Qed.
End QdQp.
Module QdQq.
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
Import QaP QeQ QbM Qao QT QN Qbn Qds QrN QA0 QBr QCE QDr QdJK QdJM Q7t Qa4x Qk5 Qxk Qa0B QrR QJ Qhj Qqj QaHS Qa8 QdJJ QdJp QdJY.
Open Scope N_scope.
Open Scope hol_string_scope.
Import QdJq QdQp.
Definition YkyO(g:exp 64)(b:prog 64):=Some((YA(While g b)+YkYN)*decoder_rows).
Definition YkyP:N:=20339536947229909112476646587150.
Example heap_versioned_checked:normal_quote_using YkyO(fun _=>None)YAb=Some YkyP.
Proof. vm_compute;reflexivity. Qed.
Theorem YkyQ F:@Yb1 F YA YAb YkyP.
Proof.
refine(@YCj F YkyO(fun _=>None)_ YAb YkyP _ heap_versioned_checked);[intros f args p sh k D H;discriminate H|].
unfold YAb,Yh;cbn[guestFn_is_valid_versioned_hashes body loop_obligations];split;[|repeat split].
intros extra E;apply some_value' in E;subst extra;exact(YkyN F).
Qed.
Definition YkyR f:=if bool_decide(f=strlit "is_valid_versioned_hashes")then Some YkyP else if bool_decide(f=strlit "validate_header")then Some YkYR else if bool_decide(f=strlit "validate_headers")then Some headers_price else if bool_decide(f=strlit "nodedb_build")then Some database_price else Yc3d f.
Definition YkyS si ph eb f:=if bool_decide(f=strlit "execute_block")then Some eb else if bool_decide(f=strlit "payload_header")then Some ph else if bool_decide(f=strlit "state_init")then Some si else YkyR f.
Definition YkyT f:=if bool_decide(f=strlit "execute_block") ||bool_decide(f=strlit "payload_header") ||bool_decide(f=strlit "state_init")then Some(0,[f])else option_map Y4y(YkyR f).
Definition YkyU:N:=101152278653741003748579600718163.
Example heap_attempt_structure:fine_open_quote YkyT(Yh guestFn_run_attempt)=Some(YkyU,List.map strlit["state_init";"payload_header";"execute_block"]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque YkyR.
Lemma YkyV si ph eb f:YWb(Yamw si ph eb) (YkyT f) (YkyS si ph eb f).
Proof.
unfold YkyT,YkyS;destruct(bool_decide(f=strlit "execute_block"))eqn:E, (bool_decide(f=strlit "payload_header"))eqn:P,(bool_decide(f=strlit "state_init"))eqn:S;try apply Yamh;intros t[= <-];unfold open_value,Yamw;rewrite ?E,?P;cbn[fst snd map fold_right];rewrite ?E,?P,!N.add_0_r;reflexivity.
Qed.
Theorem YkyW si ph eb:Yda(YkyS si ph eb) (Yh guestFn_run_attempt)=Some(YkyU+si+ph+eb).
Proof.
pose proof(Yamm _ _ _(YkyV si ph eb)_ _ heap_attempt_structure)as Eq.
rewrite Eq;change(Some(YkyU+(si+(ph+(eb+0))))=Some(YkyU+si+ph+eb));f_equal;lia.
Qed.
Local Transparent YkyR.
Lemma YkyX F:@Ydq F YkyR.
Proof.
intros f args p sh n D;unfold YkyR;destruct(bool_decide(f=strlit "is_valid_versioned_hashes"))eqn:A.
{ apply bool_decide_spec in A;subst f;intros[= <-];destruct attempt_decls as(_&_&_&V);rewrite V in D;injection D as _<- _;exact(YkyQ F). }
destruct(bool_decide(f=strlit "validate_header"))eqn:B.
{ apply bool_decide_spec in B;subst f;intros[= <-];exact(YkYJ F _ _ _ _ _ D slot_header_checked). }
destruct(bool_decide(f=strlit "validate_headers"))eqn:C.
{ apply bool_decide_spec in C;subst f;intros[= <-].
assert(L:FLOOKUP Yi(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,Comb[One;One])))by(vm_compute;reflexivity).
rewrite L in D;injection D as _<- _;pose proof(headers_work F)as H;rewrite headers_checked in H;exact H. }
destruct(bool_decide(f=strlit "nodedb_build"))eqn:G.
{ apply bool_decide_spec in G;subst f;intros[= <-];rewrite(proj2(proj2 database_declarations))in D;injection D as _<- _;exact(database_work F). }
exact(Yc3e _ _ _ _ _ D).
Qed.
Local Opaque YkyR YkyU.
Theorem YkyY {F} root(start:state 64 F)si ph eb:YbZ root start(Yh guestFn_state_init)si ->YbZ root start(Yh guestFn_payload_header)ph ->YbZ root start(Yh guestFn_execute_block)eb ->YbZ root start(Yh guestFn_run_attempt) (YkyU+si+ph+eb).
Proof.
intros Si Ph Eb;refine(YMu root start _(YkyS si ph eb)_ _ _(YSG _) (YkyW si ph eb)).
intros f ps p sh n D;unfold YkyS;destruct attempt_decls as(S&P&E&V).
destruct(bool_decide(f=strlit "execute_block"))eqn:B0.
{ apply bool_decide_spec in B0;subst f;intros[= <-];rewrite E in D;injection D as _<- _;exact Eb. }
destruct(bool_decide(f=strlit "payload_header"))eqn:B1.
{ apply bool_decide_spec in B1;subst f;intros[= <-];rewrite P in D;injection D as _<- _;exact Ph. }
destruct(bool_decide(f=strlit "state_init"))eqn:B2.
{ apply bool_decide_spec in B2;subst f;intros[= <-];rewrite S in D;injection D as _<- _;exact Si. }
intros Price;apply Ydr;exact(YkyX _ _ _ _ _ _ D Price).
Qed.
Import Qcn Qfl.
Theorem YkyZ:phase_ok Attempt YkyU.
Proof. refine(Ya8 _ _ _ Ye5);intros input ctxt s0 k _;cbv zeta;intros a b c A B C;exact(YkyY _ _ a b c A B C). Qed.
End QdQq.
Module QdQr.
Import Qbg Qaz Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU Qbz.
Import Parameters.
Import Qa6 Qbd QG QQ QaY QY QaW.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import Qaw QZ Qan QeP Qcd.
Import alignment.
Import extra.
Import option.
Import Qcb Qas Qt5.
Import asm.
Import list.
Import alist.
Import Qc1 Qjp.
Import ffi.
Import QKL QeA QI0.
Import Qkv.
Import QRR QW1 QXL QXC Qu4 QRu QX5 QVj Qev QKd QX6 Qv0 QXU QRA.
Import QYm.
Import QNq QU5 QUP QXR QM4 QYB Qjp QYO QT4 QtR Qp1 QbY Qac QaI QeV QeP QdO Qab QdK Qe8 Qd5 QaQ QT Qag QU Qcb Qan QlG QQ Qaf Qc4 QJ QN QjP QED Qat Qcx QiN QZ Qaa Qas QG QY Qa9 Qai QaT Qav Qa6 Qr1 Qqh Qtp Qbd.
Import HostMemory.
Import Qe2 Qt5 QNq QYJ.
Import QUL Q3l.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
  Definition inc_mark(p:prog 64):bool:=match p with panLang.Call _ f _=>bool_decide(f=strlit "incorporate_tx_into_block")|_=>false end.
Definition below_inc(f:mlstring):bool:=negb(existsb(fun g=>bool_decide(f=strlit g)) ["process_withdrawals";"process_transaction";"process_unchecked_system_transaction";"process_checked_system_transaction";"process_general_purpose_requests";"execute_block";"run_attempt";"main";"verify_stateless_new_payload";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7"]).
Example inc_scope:List.forallb(YaD inc_mark below_inc)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition wrest:=match wb with Seq _ q=>q|_=>panLang.Skip end.
Example wb_shape:wb=Seq Qc4.fresh_tx_call wrest.
Proof. reflexivity. Qed.
Definition wtail:=Seq withdrawal_merge(panLang.Return(panLang.Const(n2w 0))).
Example wrest_shape:exists e1 e2,wrest=Dec(strlit "nwd")One e1(Dec(strlit "wd")One e2(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq(While withdrawal_guard withdrawal_iteration)wtail))) /\ e1=panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 56)]) /\e2=panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 48)]).
Proof. do 2 eexists;repeat split;reflexivity. Qed.
Example inc_free:excludes_site inc_mark below_inc Qc4.fresh_tx_call=true/\ excludes_site inc_mark below_inc(While withdrawal_guard withdrawal_iteration)=true/\excludes_site inc_mark below_inc(Yh guestFn_incorporate_tx_into_block)=true/\inc_mark withdrawal_merge=true.
Proof. repeat split;vm_compute;reflexivity. Qed.
Lemma no_inc {F}(s u:state 64 F)p:code s=Yi ->excludes_site inc_mark below_inc p=true ->reached p s withdrawal_merge u ->False.
Proof. intros C E R;pose proof(YaR _ _ inc_scope p s _ u C E R)as Bad;rewrite(proj2(proj2(proj2 inc_free)))in Bad;discriminate Bad. Qed.
Lemma inc_lookup:FLOOKUP Yi(strlit "incorporate_tx_into_block")=Some([],(Yh guestFn_incorporate_tx_into_block,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma tail_merge {F}(s u:state 64 F):code s=Yi ->reached wtail s withdrawal_merge u ->u=s.
Proof.
intros C R;destruct(seq_head _ _ _ _ _ R)as[(E&_)|[In|(t&E&Later)]].
- discriminate E.
- destruct(YIo _ _ _ _ _ In)as[(_&E)|(b&ls&rt& (vs&A&L&T) &Deep)];[exact E|exfalso].
rewrite C in L;unfold lookup_code in L;rewrite inc_lookup in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
refine(no_inc _ _ _ _(proj1(proj2(proj2 inc_free)))Deep);exact C.
- exfalso;refine(no_inc _ _ _(YN _ _ C _ _(reached_child _ _ _ _ _ _(reached_root(Seq withdrawal_merge panLang.Skip)s) (seq_right_run _ _ _ _ E)))_ Later);vm_compute;reflexivity.
Qed.
Theorem Ykya input ctxt s0 k u lower bo arr pl rows n bs cell nibu en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yh8 u ->reached Yh8 u withdrawal_merge en ->lower<=clock en ->Ya u(strlit "pl")pl ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->FLOOKUP(globals u)YaF=Some(ValWord nibu) ->w2n nibu+64<=w2n cell ->w2n YG<=w2n pl ->w2n nibu+64<=w2n pl ->w2n bs+80<=w2n(YE bs) ->YbR u bo arr pl rows n bs cell ->exists s idx w buf pins directory floor,reached QG.entry_call start wb s/\reached wb s withdrawal_merge en/\w_bs w=bs/\ withdrawal_tables en bo arr idx w/\system_builder_geometry en(w_bs w)(w_ts w)arr buf floor/\ Ya6 en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\ Yvp en(w_ts w)pins/\map fst pins=[24;32;48] /\ withdrawal_scan_catalog en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor/\ FLOOKUP(globals en)YaF=Some(ValWord nibu) /\w2n nibu+64<=floor/\w2n YG<=floor.
Proof.
intros D start U P AtCall Path Cut Pl CSp CellBs Nu NibC Spl NibPl BeforeKey CatU.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yaa _ _ _ D).
pose proof(path_mapped _ _ _ _ M AtCall)as Mu.
assert(Tu:lower<=clock u)by(pose proof(Yas _ _ _ _ Path);lia).
destruct(YS9 YeYf Yh8 start u lower withdrawal_after_block_record M Base U P AtCall Tu)as(b0&out&_&Out&_&CallSite).
destruct(YIo _ _ _ _ _ Path)as[(E&_)|(pc&ls&sh& (vs&Args&Look&Tick) &R)];[discriminate E|].
change(extra.OPT_MMAP(eval u)[Var Local(strlit "pl")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Pl;rewrite Pl in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "process_withdrawals")=Some([(strlit "pl",One)],(wb,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
match type of R with reached _ ?st _ _=>set(s:=st)in*end.
assert(AtBody:reached Yh8 u wb s).
{ eapply reached_child;[apply reached_root|econstructor;exists[ValWord pl];split;[cbn[extra.OPT_MMAP eval];rewrite Pl;reflexivity|split;[exact Look|exact Tick]]]. }
pose proof(reached_trans _ _ _ _ _ _ CallSite AtBody)as Site.
pose proof(Yx6 u s bo arr pl rows n bs cell Mu eq_refl CatU)as CatS.
destruct CatS as((Bs&Low&Plend&Rlow&Rend&Rslot&Nslot) & (idx&O) &InputIndex&hp&directory&parts&records&zones&keybuf&floor&Dir&Views&HeapFloor&FloorRange&BufName&SkEnd&BRegion&CellRegion&BufRegion&SkRegion).
assert(Pls:Ya s(strlit "pl")pl)by reflexivity.
assert(Csx:code s=Yi)by exact(proj1 Mu).
pose proof(R:reached wb s withdrawal_merge en)as Way;rewrite wb_shape in Way.
destruct(seq_head _ _ _ _ _ Way)as[(E&_)|[In|(mid&New&Rest)]];[discriminate E|exfalso;exact(no_inc _ _ _ Csx(proj1 inc_free)In)|].
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call s)by(eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Out Site)|rewrite wb_shape;apply seq_left_run]).
assert(CutM:lower<=clock mid)by(pose proof(Yas _ _ _ _ Rest);lia).
assert(Cut0':lower<=clock s)by(pose proof(evaluate_clock _ _ _ _ New);lia).
destruct(Yg0n start s mid lower bo arr idx M Base Fresh U P Cut0' New O)as(w&suffix&stop&W&Passive).
destruct(Ys3 start s mid lower M Base Fresh U P Cut0' New)as(base&H&T&G&Dom&Byte&Older).
pose proof W as(mid_heap&a&d&e&Hm&Al&Hi&SkW&J&Cap&Bb&Ts&_&_&_&_&_&_&Bgap&Btend&Lr&Lw&Ls&End&_);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Field:forall off,off<=56 ->Yl mid pl off=Yl s pl off).
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
{ intros off Bound;unfold Yl;apply Older;rewrite Yq by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:Ya mid(strlit "pl")pl)by(unfold Ya;rewrite(Yil _ _ _ _ New);exact Pls).
assert(At:reached wb s wrest mid)by(eapply reached_child;[apply reached_root|rewrite wb_shape;apply seq_right_run;exact New]).
  assert(Key:w_buf w=YE bs).
{ assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_tail_dominance_checked as(Closed&Init&_).
destruct withdrawal_key_checks as(BadW&Kw).
destruct(Yfu _ _ _ Closed _ _ _ _ C Init BadW AtCall)as(q&st&K&Reach&Sub).
pose proof(Yc7 Yeg _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Reach)as(bs' &Bs' &Sk').
pose proof(YN _ _ C _ _ Reach)as Cst.
destruct initialized_tail_checked as(_&_&_&_&Kst&Tall&_).
destruct sys_cut_checks as(_&Kt&Ball&_).
assert(Bu:FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs'))by(rewrite(proj2(Yaf _ _ Ball _ _ _ _ Cst Kt Sub));exact Bs').
assert(Su:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs')))by(rewrite(proj2(Yaf _ _ Tall _ _ _ _ Cst Kst Sub));exact Sk').
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bu in Bs;injection Bs as ->.
pose proof(reached_trans _ _ _ _ _ _ AtBody At)as Rum.
pose proof(proj2(Yaf _ _ Tall _ _ _ _(proj1 Mu)Kw Rum))as Km.
rewrite SkW,Su in Km;injection Km as E;exact E. }
destruct wrest_shape as(e1&e2&Sh& -> & ->);rewrite Sh in At,Rest.
destruct(Y7n _ _ _ _ _ _ _ Rest)as[(E&_)|(cnt&ReadN&G1&Rest1)];[discriminate E|].
pose proof(reached_child _ _ _ _ _ _ At G1)as A1.
pose proof(withdrawal_field_read mid pl 56 n cnt Plm(eq_trans(Field 56 ltac:(lia))Nslot)ReadN)as ->.
destruct(Y7n _ _ _ _ _ _ _ Rest1)as[(E&_)|(ptr&ReadP&G2&Rest2)];[discriminate E|].
pose proof(reached_child _ _ _ _ _ _ A1 G2)as A2.
lazymatch type of ReadP with eval ?st _=_=>pose proof(withdrawal_field_read st pl 48 rows ptr ltac:(apply Yat;[discriminate|exact Plm]) (eq_trans(Field 48 ltac:(lia))Rslot)ReadP)as ->end.
destruct(Y7n _ _ _ _ _ _ _ Rest2)as[(E&_)|(i&Zv&G3&Rest3)];[discriminate E|].
cbn[eval]in Zv;injection Zv as<-.
pose proof(reached_child _ _ _ _ _ _ A2 G3)as A3.
match type of Rest3 with reached _ ?st _ _=>set(b:=st)in*end.
assert(Cbx:code b=Yi)by exact(YN _ _ Csx _ _ A3).
destruct(seq_head _ _ _ _ _ Rest3)as[(E&_)|[In|(en' &Loop&Later)]];[discriminate E|exfalso;exact(no_inc _ _ _ Cbx(proj1(proj2 inc_free))In)|].
assert(Cex:code en'=Yi)by exact(YN _ _ Cbx _ _(reached_child _ _ _ _ _ _(reached_root(Seq(While withdrawal_guard withdrawal_iteration)panLang.Skip)b) (seq_right_run _ _ _ _ Loop))).
pose proof(tail_merge _ _ Cex Later)as<-.
assert(BodyLoop:reached wb s(While withdrawal_guard withdrawal_iteration)b)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(reached_trans _ _ _ _ _ _ Site BodyLoop)as Here.
pose proof(YCq mid b _ _ _ _ eq_refl W)as Wb.
assert(Nlim:w2n n<=2^32)by(change(w2n mid_heap<=2952790016)in Hi;change(w2n n<=4294967296);rewrite Eq in Rend;lia).
assert(Nw:Ya b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply YaS|apply Yat;[discriminate|]]).
assert(Rw:Ya b(strlit "wd")rows)by(unfold b;apply Yat;[discriminate|apply YaS]).
assert(Order:w2n(w_bs w)<=w2n bo)by(exact(Ye6w input ctxt s0 k out _ b bo arr idx w D Out Here Wb)).
assert(Src:sourceBase<=w2n bs)by(lia).
pose proof(reached_trans _ _ _ _ _ _ AtBody BodyLoop)as LocalLoop.
assert(Before:w2n cell+8<=w2n(w_bs w))by(rewrite<-Eq;exact CellBs).
assert(NibB:FLOOKUP(globals b)YaF=Some(ValWord nibu))by(rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)Yh8 u _ _(proj1 Mu)ltac:(vm_compute;reflexivity)LocalLoop));exact Nu).
destruct(YeEF start s mid lower bs pl rows n bo arr hp directory parts records zones keybuf cell floor M Base Fresh U P Cut0' New Src Bs InputIndex Dir Views HeapFloor(proj2 FloorRange)BufName CellBs SkEnd BRegion CellRegion BufRegion SkRegion)as(tx&log&Start&J0&Align&ArrB&Fit&Group&Catalog).
pose proof Group as(h&old&fresh&_&_&_&_&_&_&Ts0&_).
pose proof W as(h0&aa&dd&ee&_&_&_&_&Jw&_&_&Tw&_).
rewrite Tw in Ts0;injection Ts0 as<-.
destruct journal_globals_fixed as[(_&Fixed)_].
assert(J1:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite(Yao _ _ Fixed(_,s)(YN _ _(proj1 M)_ _ Fresh)(eq_refl:keeps_key(strlit "journal")YdE Qc4.fresh_tx_call=true)_ _ New);exact J0).
rewrite Jw in J1;injection J1 as<-.
rewrite Eq in Group,Catalog,SkEnd,Key.
assert(MidIndex:YF0 mid(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer keybuf)keybuf).
{ destruct Catalog as(top&more&rs&zs&_&_&I&_).
exact(Y8O mid(w_bs w)pl rows n bo arr(w_ts w) (w_log w) (BuilderKeyBuffer keybuf)keybuf more rs zs I). }
assert(Initial:Yg0a b bo arr idx w pl rows n keybuf cell directory floor).
{ apply(Y7a bo arr idx w pl rows n keybuf cell directory floor mid b eq_refl).
exact(conj(conj W(conj Group MidIndex))Catalog). }
pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&LogEnd&OutEnd&ArrBeforeTx&_).
assert(MergeSite:reached wb s withdrawal_merge en)by exact R.
pose proof(reached_trans _ _ _ _ _ _ AtBody MergeSite)as CallerMerge.
pose proof Cut as LoopCut.
assert(Complete:Yg0a en bo arr idx w pl rows n keybuf cell directory floor).
{ exact(Yg0y bo arr idx w pl rows n keybuf cell directory floor ltac:(lia)Before Fit ltac:(lia)ltac:(lia)input ctxt s0 k out rows(w2n n)lower D Out Order Rlow ltac:(now rewrite<-Eq)Nlim U P b en 0 Here Initial Rw ltac:(unfold b;apply YaS)Nw ltac:(lia)Loop LoopCut). }
assert(We:Yg0U suffix stop en bo arr idx w).
{ apply(Yg0l suffix stop input ctxt s0 k out bo arr idx w rows(w2n n)lower D Out Order Rlow ltac:(rewrite Eq in Rend;exact Rend)Nlim U P b en 0 Here(conj Wb Passive)Rw ltac:(unfold b;apply YaS)Nw ltac:(lia)Loop LoopCut). }
pose proof(proj2 We)as(_&_&_&Source&_).
destruct(Ye4r en w suffix stop Source)as(pins&Offsets&Pin).
assert(Nib0:FLOOKUP(globals en)YaF=Some(ValWord nibu))by(rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)Yh8 u _ _(proj1 Mu)ltac:(vm_compute;reflexivity)CallerMerge));exact Nu).
pose proof Complete as((Wen& (Gen&_)) &Cen).
assert(MergeKey:FLOOKUP(globals en)Ybm=Some(ValWord keybuf))by(rewrite(YeB7 s en _(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Out Site))MergeSite);exact BufName).
destruct(Y2G en bo arr idx w Wen(YIt input ctxt s0 k s _ en D(reached_trans _ _ _ _ _ _ Out Site)MergeSite))as(KeyId&KeyLow&KeyEnd).
assert(Geo:system_builder_geometry en(w_bs w)(w_ts w)arr keybuf floor)by(constructor;[exact MergeKey|exact(conj KeyLow KeyEnd)|exact SkEnd|exact ArrB|exact Align|exact Fit|lia]).
exists s,idx,w,keybuf,pins,directory,floor.
split;[exact(reached_trans _ _ _ _ _ _ Out Site)|split;[exact R|split;[exact(eq_sym Eq)|]]].
refine(conj Wen(conj Geo(conj Gen(conj Pin(conj Offsets(conj Cen(conj Nib0(conj _ _))))))));lia.
Qed.
End QdQr.
Module QdQs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qa0 Qdq QaT Qbm Qcx QZ QQ QG QJ Qaf QY Qab QU QT QN Qag QpZ.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QeO QED.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QKI QM4.
Import SourceSemantics.
Import QWS QWW Qkt Qc7 Qai Qan Qc1 Qah.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import QW7 QWX Qc7 QWr QYk QU5 QUP QVj QkH Qjp Qev Qef QbU Qcv QED Qai Qag QeN QavM QTG Qas.
Import alignment.
Import QavQ Qkv QdO Qgq QeX QeH QiL QTm.
Theorem Ykyb input ctxt s0 k body en w pl rows n bo arr idx buf cell pins nib lower b x u z val hp directory segments records zones floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_withdrawals)body ->reached(Yh guestFn_process_withdrawals)body YaY en ->withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock z ->reached YaY en Ybb b ->reached Ybb b YbX x ->reached YbX x index_body u -> (forall aw,Ya x(strlit "aw")aw ->Yl x(w_ts w)16=Word aw) ->evaluate(index_body,u)=(Some(panSem.Return val),z) ->Ya6 u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->Yvp u(w_ts w)pins ->Yrl u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf segments records zones ->YcW u hp directory segments records zones ->Ymp u hp(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)segments records zones ->YcP segments records zones buf 64 ->YxE directory records zones floor ->w2n nib+64<=floor ->w2n YG<=floor ->exists top more,w2n hp<=w2n top/\YpJ hp segments records zones more records zones/\ Ya6 z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\ Yrl z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf more records zones/\ YcW z top directory more records zones/\ Ymp z top(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)more records zones/\ (forall a,YFf(w_ts w)cell pins a ->memory z a=memory u a) /\ YKN u z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf).
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Cut B It Visit Aw Run G Pin Index Dir Snap Owned HeapFloor NibFloor SpongeFloor.
pose proof(reached_trans _ _ _ _ _ _ It Visit)as Site.
pose proof(reached_trans _ _ _ _ _ _ B Site)as Hit;pose proof(reached_trans _ _ _ _ _ _ At Hit)as Full.
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ Cs _ _ Root)as Ce;pose proof(YN _ _ Ce _ _ At)as Cm.
assert(Key:FLOOKUP(globals u)Ybm=Some(ValWord buf)).
{ rewrite(YeB7 body u _ Ce Full),<-(YeB7 body en _ Ce At);exact KB. }
assert(Ni:FLOOKUP(globals u)YaF=Some(ValWord nib)).
{ rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)_ _ _ _ Cm(eq_refl:keeps_key YaF YsS YaY=true)Hit));exact Nib. }
destruct(Y2G en bo arr idx w W(YIt input ctxt s0 k body _ en D Root At))as(Id&First&Last).
destruct W as(frontier&aa&dd&ee&_&_&_&_&_&_&_&_&_&KeyEnd&LogEnd&OutEnd&_).
rewrite<-Id in First.
refine(YeDR input ctxt s0 k u z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf nib cell pins lower val hp directory segments records zones floor D(reached_trans _ _ _ _ _ _ Root Full)Key Ni NL Floor Before ltac:(lia)Align Hi Off G Pin Index Dir Snap Owned HeapFloor NibFloor SpongeFloor _ U P Run _).
- intros pre HH;pose proof G as(h&xs&ys&_&_&_&_&Fit&_).
assert(M:mapped start)by(split;[exact Cs|exact(YQ guestAst _ s0 D)]).
exact(YeBc start x u pre(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf M(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ B It)))Visit Aw Key eq_refl Hi ltac:(pose proof(w2n_lt h);lia)HH).
- exact Cut.
Qed.
End QdQs.
Module QdQt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 QaL Qae Qa0 Qdq QbE QaT Qbm Qcx QZ QQ QG QJ Qaf QY Qab Qac QU QT QN QpZ.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QeO QED.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QKI QM4.
Import SourceSemantics.
Import QWS QWW Qkt Qc7 Qai Qan Qc1 Qah.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qaw QW7 QWX Qc7 QWr QU5 QUP Qev Qef QbU Qcv Qki QED Qai QTG QGx QeN QYq Qas QTW QYj QBZ QXB QKV QYk.
Import alignment.
Import Qx6 QXQ QYr QTm QYs QOQ QcF QcC QWe Qaz QdO Qgq QiL QeH Qkv.
Import Qkb QN QT QJ Qaf QU QY QZ QarJ QaL Qas9 QKV Qef QV6 QaT Qa0 QED QeN QaM Qki Qcv Qab QXB QGx QsX QBZ Qe2 QdIo QdQs.
Open Scope N_scope.
Lemma timed_account_calls {F} lower root(s:state 64 F)P:code s=Yi ->YkNW lower root s P(Ysy YLL) ->YkNW lower root s P account_scan_writer.
Proof.
intros C Updates f vs cmd ls rt Allowed Lookup en fin val Visit Ev Cut Live.
unfold account_scan_writer in Allowed;apply Bool.orb_true_iff in Allowed as[Reader|Writer].
2:{ exact(Updates f vs cmd ls rt Writer Lookup en fin val Visit Ev Cut Live). }
unfold Ysy in Reader;apply existsb_exists in Reader as(name&In&Eq);apply bool_decide_spec in Eq;subst f.
change(List.In name[strlit "htab_item";strlit "memeq";strlit "u256_eq"])in In.
assert(Same:Yj fin=Yj en);[|rewrite Same;exact Live].
destruct In as[<-|[<-|[<-|[]]]].
- lookup_merge_table_body Lookup(Yh guestFn_htab_item);exact(YFJ(Yh guestFn_htab_item)eq_refl en fin _(YN _ _ C _ _ Visit)Ev).
- lookup_merge_table_body Lookup(Yh guestFn_memeq);exact(YVr en fin _(YN _ _ C _ _ Visit)Ev).
- lookup_merge_table_body Lookup(Yh guestFn_u256_eq);exact(YFJ(Yh guestFn_u256_eq)eq_refl en fin _(YN _ _ C _ _ Visit)Ev).
Qed.
Theorem Ykyc input ctxt s0 k body en b first mid w pl rows n bo arr idx buf cell pins nib lower directory floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_withdrawals)body ->reached(Yh guestFn_process_withdrawals)body YaY en ->withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached YaY en Ybb b ->Yj b=Yj en ->reached Ybb b(While outer_guard YbX)first ->Yj first=Yj b ->evaluate(While outer_guard YbX,first)=(None,mid) ->lower<=clock mid ->Ya6 en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->Yvp en(w_ts w)pins ->withdrawal_scan_catalog en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor ->w2n nib+64<=floor ->w2n YG<=floor ->Ypx mid/\ Ya6 mid(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf).
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P B B0 Here Entry Loop Cut Group Pin Catalog NibFloor SpongeFloor.
set(bs:=w_bs w)in*;set(tx:=w_ts w)in*;set(log:=w_log w)in*;set(builder:=BuilderKeyBuffer buf)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Root At)as ToMerge.
pose proof(YN _ _(proj1 M)_ _ ToMerge)as C.
assert(Low:88<=w2n cell)by(change(w2n YG)with 2701132496 in Floor;lia).
pose proof(YN _ _ C _ _ B)as Cb.
pose proof Group as(hp0&old&fresh&_&_&_&_&_&_&Ts&Bl&Tx&_&Gr&_).
destruct(Ybv en tx tx_rows fresh(Build_record_table 16 20 24 32)Tx(or_intror(or_introl eq_refl)))as(pre&item&post&Row&Slot&Width&_).
assert(Tb:FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(Yj b))(strlit "ts")=Some(ValWord tx));rewrite B0;exact Ts).
assert(SlotB:Yan b tx 16(Yo item))by(change(Yan(Yj b)tx 16(Yo item));rewrite B0;exact Slot).
assert(Peer:YNF en bs pl rows n bo arr tx log builder item).
{ split;[exact(proj2 Slot)|exists hp0,old,fresh;split;[exact Bl|split;[exact Tx|split;[exact Gr|]]]].
rewrite Row;apply in_or_app;right;left;reflexivity. }
assert(FrameId:forall x:state 64 HostMemory.HostMemory,Yj(Yj x)=Yj x)by(intros[];reflexivity).
destruct(Y2G en bo arr idx w W(YIt input ctxt s0 k body _ en D Root At))as(KeyId&KeyLow&KeyEnd).
change(w2n bs+80<=w2n(YE bs))in KeyLow.
change(w2n(YE bs)+64<=w2n tx)in KeyEnd.
assert(KeyEarly:w2n(YE bs)+64<=w2n arr+128).
{ pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&Bound&Log&Out&_).
change(w_buf w=YE bs)in KeyId;rewrite<-KeyId;lia. }
set(Q:=fun y:state 64 HostMemory.HostMemory=>Ya6 y bs pl rows n bo arr tx log builder/\Yvp y tx pins/\ YNF y bs pl rows n bo arr tx log builder item/\memory y cell=memory en cell/\ withdrawal_scan_catalog y bs pl rows n bo arr tx log buf cell directory floor).
assert(Start:Q(Yj first)).
{ rewrite Entry,B0;split;[exact Group|split;[exact Pin|split;[exact Peer|split;[reflexivity|]]]].
exact(withdrawal_scan_catalog_frame en(Yj en)bs pl rows n bo arr tx log buf cell directory floor(FrameId en)Catalog). }
assert(Step:timed_frame lower Ybb b Q YbX).
{ intros x out r It Body Good Time Init.
pose proof Init as(Gx&_&Px&_&_).
assert(Aw:forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw).
{ pose proof(YeBY b x tx(Yo item)Cb Tb SlotB It)as Saved.
intros aw Loc;unfold Ya in Loc,Saved;rewrite Saved in Loc;injection Loc as<-;exact(proj1 Px). }
pose proof(YN _ _ Cb _ _ It)as Cx.
refine(checked_timed_frame lower YbX x Q Cx(fun _=>false)account_scan_writer(timed_account_calls lower _ x Q Cx _)ltac:(intros q X;discriminate X)YbX ltac:(vm_compute;reflexivity)x out r(reached_root _ _)Body Good Time Init).
intros f vs cmd ls rt Check Lookup u result v Visit Run WriterTime(Gu&Pu&Present&Cell&Current).
unfold Ysy in Check;apply existsb_exists in Check as(name&Inside&Id);apply bool_decide_spec in Id;subst name.
pose proof(reached_trans _ _ _ _ _ _ It Visit)as Under.
destruct(withdrawal_scan_catalog_frame(Yj u)u bs pl rows n bo arr tx log buf cell directory floor(eq_sym(FrameId u))Current)as(h&parts&records&zones&Dir&Snapshot&Iu&HeapFloor&FloorBound&Regions).
pose proof Regions as(BlockOwned&TxOwned&CellOwned&BufOwned&CodeOwned).
pose proof Gu as(h' &_&_&Ptr&_&_&_&FitTx&BsU&_).
unfold Yn in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(Change:exists top more rs zs,w2n h<=w2n top/\YpJ h parts records zones more rs zs/\ YcW result top directory more rs zs/\Ymp result top bs pl rows n bo arr tx log builder more rs zs/\ Ya6 result bs pl rows n bo arr tx log builder/\ Yrl result bs pl rows n bo arr tx log builder buf more rs zs/\ (forall a,YFf tx cell pins a ->memory result a=memory u a) /\YKN u result bs pl rows n bo arr tx log builder).
{ destruct(classical_dec(f=strlit "get_code"))as[->|NCode].
- lookup_merge_table_body Lookup(Yh guestFn_get_code).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ ToMerge B)Under))as Mu.
destruct(YIt input ctxt s0 k body _ u D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ B Under)))as(bs' &Name&Key).
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in BsU.
rewrite BsU in Name;injection Name as<-.
destruct(YeC9 u result h directory parts records zones bs pl rows n bo arr tx log builder buf v Mu Dir Gu Iu Snapshot Key KeyLow KeyEnd KeyEarly(proj1 CodeOwned)(proj2 CodeOwned)Run)as(top&more&Grow&Progress&Final&Tables&GroupResult&Ix&Write).
pose proof(YeBl input ctxt s0 k body en bo arr idx w pl rows n builder cell pins b u result v buf D Root At W Low Before Off B Under Run Gu Pu(Y8O u bs pl rows n bo arr tx log builder buf parts records zones Iu))as(_&_&Keep).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
- destruct(classical_dec(f=strlit "idx_start_account"))as[->|NIdx].
+lookup_merge_table_body Lookup(Yh guestFn_idx_start_account).
destruct(Ykyb input ctxt s0 k body en w pl rows n bo arr idx buf cell pins nib lower b x u result v h directory parts records zones floor D Root At W KB Arr Align Hi Floor Before Nib NL Off U P WriterTime B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor)as(top&more&Grow&Progress&GroupResult&Ix&Final&Tables&Keep&Write).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
+assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))by(cbn[YLL map List.In]in*;intuition congruence).
assert(Target:List.In(f,cmd)Yqi).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Lookup(Yh guestFn_add_balance_change)|lookup_merge_table_body Lookup(Yh guestFn_add_nonce_change)|lookup_merge_table_body Lookup(Yh guestFn_add_code_change)|lookup_merge_table_body Lookup(Yh guestFn_bal_remove_change)];cbn[Yqi List.In];tauto. }
refine(YeDA start en b u result bs pl rows n bo arr tx log buf cell pins h directory parts records zones f vs cmd ls rt v M(Yaa _ _ _ D)ToMerge Floor Before Off Names Lookup B Under Run Gu Iu Pu Dir Snapshot BlockOwned TxOwned CellOwned _).
intros key Key.
refine(YeDj start x u f cmd key bs pl rows n bo arr tx log builder(proj1 M) (reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ ToMerge B)It)Target Visit Key Aw Gx _).
intros h0 xs ys q X Y All Member SlotQ WidthQ.
assert(EqAddr:Yo q=Yo item).
{ pose proof(proj1 Px)as SlotI;change(Yl x tx 16=Word(Yo item))in SlotI.
rewrite SlotQ in SlotI;injection SlotI;auto. }
assert(InI:List.In item ys)by(exact(YeAE x h0 bs pl rows n bo arr tx log builder xs ys item Px X Y All)).
pose proof(proj1(proj1 All q(in_or_app _ _ _(or_intror Member))))as Qready.
pose proof(proj1(proj1 All item(in_or_app _ _ _(or_intror InI))))as Iready.
pose proof(Yba x h0 h0 q item(YaQ x h0 q Qready) (YaQ x h0 item Iready)EqAddr)as ->.
exact(proj2 Present). }
destruct Change as(top&more&rs&zs&Grow&Progress&Final&Tables&GroupResult&Ix&Keep&Write).
split;[exact GroupResult|split;[exact(Ye4q u result tx cell pins Pu(proj1(evaluate_invariants _ _ _ _ Run))Keep)|split]].
- exact(Write item Present).
- split;[change(memory result cell=memory en cell);rewrite(Keep _(or_introl eq_refl));exact Cell|].
apply(withdrawal_scan_catalog_frame result(Yj result)bs pl rows n bo arr tx log buf cell directory floor(FrameId result)).
exists top,more,rs,zs;split;[exact Final|split;[exact Tables|split;[exact Ix|split]]].
+exact(YeA1 h directory parts records zones more rs zs floor HeapFloor FloorBound Progress).
+split;[lia|].
exact(YeDk h parts records zones more rs zs bs tx buf cell Progress ltac:(lia)FitTx ltac:(lia)ltac:(lia)ltac:(lia)Regions). }
pose proof(timed_frame_loop lower Ybb b Q outer_guard YbX Step first mid None Here Loop Logic.I Cut Start)as Out.
destruct Out as(Gm&Pins&_&Value&_).
assert(Outer:List.In 32(map fst pins))by(rewrite Off;cbn[List.In];tauto).
apply in_map_iff in Outer as([off tab] &Eq&Inside);cbn in Eq;subst off.
destruct(Pins 32 tab Inside)as(Slot32&Zero).
assert(Empty:Ypx mid).
{ destruct Gm as(h&xs&ys&_&_&_&_&_&_&T&_);exists tx,tab;exact(conj T(Pins 32 tab Inside)). }
exact(conj Empty Gm).
Qed.
End QdQt.
Module QdQu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QJ QbU Qcv Qki Qgc QeN QNZ Qab Q3l Q7s.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Ltac Yir H Way:=let E:=fresh in let v:=fresh "v" in let V:=fresh "V" in let G:=fresh "G" in destruct(Y7n _ _ _ _ _ _ _ H)as[(E&_)|(v&V&G&R1)];[clear -E;pose proof prep_marked as Bad1;rewrite E in Bad1;discriminate Bad1|];pose proof(reached_child _ _ _ _ _ _ Way G)as Way1;clear H Way;rename R1 into H;rename Way1 into Way.
Theorem Ykyd {F}(inc st:state 64 F):code inc=Yi ->reached YaY inc YtJ st ->exists b first z outer,reached YaY inc Ybb b/\ Yj b=Yj inc/\reached Ybb b(While outer_guard YbX)first/\Yj first=Yj b/\ evaluate(While outer_guard YbX,first)=(None,z) /\eval z Ye6Q=Some outer/\st=set_var(strlit "outer")outer z/\reached Ybb b Ybf z.
Proof.
intros Ci Path;destruct site_marks as(_&N1&N2).
destruct(YIo _ _ _ _ _ Path)as[(E&_)|(body&ls&rt& (vs&A&L&Tick) &In2)].
{ change(YtJ=YaY)in E;rewrite<-E in N1;rewrite prep_marked in N1;discriminate N1. }
assert(E1:body=Yh guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in*.
assert(Cb:code b=Yi)by exact Ci.
destruct incorporation_split as(q&Sq&Xq).
assert(Enter:reached YaY inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
assert(Build:reached YaY inc Ybb b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E&_)|[In3|(t&Et&Later)]].
{ pose proof prep_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(YkN2 t st q(none_code _ _ _ Cb Et)Xq Later). }
destruct(YIo _ _ _ _ _ In3)as[(E&_)|(body2&ls2&rt2& (vs2&A2&L2&Tick2) &In4)].
{ change(YtJ=Ybb)in E;rewrite<-E in N2;rewrite prep_marked in N2;discriminate N2. }
assert(E2:body2=Yh guestFn_update_builder_from_tx).
{ unfold lookup_code in L2;rewrite Cb,builder_decl in L2;destruct(_&&_)%bool in L2;[injection L2 as<- _ _;reflexivity|discriminate L2]. }
set(c:=set_locals ls2(dec_clock b))in*.
assert(Enter2:reached Ybb b body2 c)by(eapply reached_child;[apply reached_root|econstructor;exists vs2;split;[exact A2|split;[exact L2|exact Tick2]]]).
destruct builder_loop_split as(g1&g2&g3&Sb);rewrite E2,Sb in In4,Enter2.
Yir In4 Enter2. Yir In4 Enter2. Yir In4 Enter2. Yir In4 Enter2.
match type of In4 with reached _ ?x _ _=>set(first:=x)in*end.
assert(Fc:Yj first=Yj b)by reflexivity.
assert(Cf:code first=Yi)by exact Cb.
pose proof(reached_child _ _ _ _ _ _ Enter2(seq_left_run _ _ _))as AtLoop.
destruct(seq_head _ _ _ _ _ In4)as[(E&_)|[In5|(z&Ez&In5)]].
{ pose proof prep_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
{ exfalso;exact(YkN2 _ _ _ Cf YkN1 In5). }
destruct(Y7n _ _ _ _ _ _ _ In5)as[(E&_)|(outer&Vo&_&In6)].
{ pose proof prep_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
assert(Cz:code z=Yi)by exact(none_code _ _ _ Cf Ez).
assert(Same:st=set_var(strlit "outer")outer z).
{ destruct prep_split as(e&r&Sp&Xr);rewrite Sp in In6.
destruct(seq_head _ _ _ _ _ In6)as[(_&E)|[In7|(w&Ew&In7)]].
- exact E.
- destruct(YkN0 _ _ _ _ _ _ In7)as[E _];discriminate E.
- exfalso;rewrite<-Sp in In7;exact(YkN2 _ _ _(none_code _(set_var(strlit "outer")outer z)_ Cz Ew)Xr In7). }
exists b,first,z,outer;split;[exact Build|split;[reflexivity|split;[exact AtLoop|split;[exact Fc|split;[exact Ez|split;[exact Vo|split;[exact Same|refine(reached_child _ _ _ _ _ _ _(seq_right_run _ _ _ _ Ez));exact Enter2]]]]]]].
Qed.
Local Ltac scan_step H Way:=let E:=fresh in let v:=fresh "v" in let V:=fresh "V" in let G:=fresh "G" in destruct(Y7n _ _ _ _ _ _ _ H)as[(E&_)|(v&V&G&R1)];[clear -E;pose proof scan_marked as Bad1;rewrite E in Bad1;discriminate Bad1|];pose proof(reached_child _ _ _ _ _ _ Way G)as Way1;clear H Way;rename R1 into H;rename Way1 into Way.
Theorem Ykye {F}(inc st:state 64 F):code inc=Yi ->reached YaY inc YgN st ->exists b first z,reached YaY inc Ybb b/\ Yj b=Yj inc/\reached Ybb b(While outer_guard YbX)first/\Yj first=Yj b/\ evaluate(While outer_guard YbX,first)=(None,z) /\reached Ybb b Ybf z/\reached Ybf z YgN st.
Proof.
intros Ci Path;destruct scan_site_marks as(_&N1&N2).
destruct(YIo _ _ _ _ _ Path)as[(E&_)|(body&ls&rt& (vs&A&L&Tick) &In2)].
{ change(YgN=YaY)in E;rewrite<-E in N1;rewrite scan_marked in N1;discriminate N1. }
assert(E1:body=Yh guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in*.
assert(Cb:code b=Yi)by exact Ci.
destruct scan_incorporation_split as(q&Sq&Xq).
assert(Enter:reached YaY inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
assert(Build:reached YaY inc Ybb b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E&_)|[In3|(t&Et&Later)]].
{ pose proof scan_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(YkNj t st q(none_code _ _ _ Cb Et)Xq Later). }
destruct(YIo _ _ _ _ _ In3)as[(E&_)|(body2&ls2&rt2& (vs2&A2&L2&Tick2) &In4)].
{ change(YgN=Ybb)in E;rewrite<-E in N2;rewrite scan_marked in N2;discriminate N2. }
assert(E2:body2=Yh guestFn_update_builder_from_tx).
{ unfold lookup_code in L2;rewrite Cb,builder_decl in L2;destruct(_&&_)%bool in L2;[injection L2 as<- _ _;reflexivity|discriminate L2]. }
set(c:=set_locals ls2(dec_clock b))in*.
assert(Enter2:reached Ybb b body2 c)by(eapply reached_child;[apply reached_root|econstructor;exists vs2;split;[exact A2|split;[exact L2|exact Tick2]]]).
destruct scan_loop_split as(g1&g2&g3&Sb);rewrite E2,Sb in In4,Enter2.
scan_step In4 Enter2. scan_step In4 Enter2. scan_step In4 Enter2. scan_step In4 Enter2.
match type of In4 with reached _ ?x _ _=>set(first:=x)in*end.
assert(Fc:Yj first=Yj b)by reflexivity.
assert(Cf:code first=Yi)by exact Cb.
pose proof(reached_child _ _ _ _ _ _ Enter2(seq_left_run _ _ _))as AtLoop.
destruct(seq_head _ _ _ _ _ In4)as[(E&_)|[In5|(z&Ez&In5)]].
{ pose proof scan_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
{ exfalso;exact(YkNj _ _ _ Cf scan_loop_scope In5). }
exists b,first,z;split;[exact Build|split;[reflexivity|split;[exact AtLoop|split;[exact Fc|split;[exact Ez|split]]]]].
- refine(reached_child _ _ _ _ _ _ _(seq_right_run _ _ _ _ Ez));exact Enter2.
- exact In5.
Qed.
End QdQu.
Module QdQv.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Import Parameters.
Import QG QY.
Import SourceSemantics.
Import lemmas.
Import QeP.
Import alignment.
Import extra.
Import option.
Import Qas Qt5.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKL.
Import QXL.
Import QX6 SiteTracker QdEe.
Import QYm.
Import QNq QYB QYO QT4 QtR Qp1 QbY QaI QeV QeP QdO Qab QdK Qe8 Qd5 QaQ QT QlG QJ QN QED Qat Qcx QiN Qas QG QY Qa9 Qai QaT Qr1 Qqh Qtp.
Import HostMemory.
Import Qt5 QNq QYJ.
Import QUL Q3l.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdGB QdEf Qhv QdQr QdQt Q7s QdQu QY QcJ QbU Qcv Qcx Qp1 QdFz Qaq QeN QKV QdF0.
Local Opaque evaluate.
Theorem Ykyf input ctxt s0 k high u inc b first mid:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start high ->YB QG.entry_call start high ->YbI start high ->Yfe start(high+1) ->reached QG.entry_call start wb u ->reached wb u YaY inc ->reached YaY inc Ybb b ->Yj b=Yj inc ->reached Ybb b(While outer_guard YbX)first ->Yj first=Yj b ->evaluate(While outer_guard YbX,first)=(None,mid) ->high+1<=clock mid ->Ypx mid/\ exists bs pl rows n bo arr tx log builder,Ya6 mid bs pl rows n bo arr tx log builder.
Proof.
intros D start U0 P0 Seeds Txs At Path Build Frame Visit Entry Loop Cut.
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(Yas _ _ _ _ Visit)as T2;pose proof(Yas _ _ _ _ Build)as T3.
pose proof(Yas _ _ _ _ Path)as T4.
destruct withdraw_once as(Once&Lex&Mark&Shape).
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yi)as C.
destruct(YkBi start u _ _ _ Once Lex Mark C At)as(bb&caller&args&ls&rt&Rb&R&Site&Enter& ->).
rewrite Shape in R,Site.
change(clock inc<=clock caller-1)in T4.
destruct(Yk7Y bb(strlit "process_withdrawals")Yh8 caller args eq_refl R Site)as(z1&v1&h&t0&E1&V&E2&E3&Lh&Lt&R1).
pose proof(Yas _ _ _ _(Y8 _ _ _ _ R1))as T5.
destruct(Yk5a input ctxt s0 k high bb z1 v1 h t0 D U0 P0 Seeds Rb E1 E2 E3 Lh Lt ltac:(lia))as(bo&arr&pl&rows&n&bs&cell&nib&Pl&Bs&Cat&Ch&Done).
destruct(Yk5i input ctxt s0 k high bb t0 bo arr pl rows n bs cell nib D U0 P0 Txs Done(strlit "process_withdrawals")Yh8 caller args(proj1(proj2 block_walks))R1 Site ltac:(lia))as(Rs&Ms&Pls&Nu&Cs).
pose proof(proj1(proj1(proj1 Cs)))as Cu.
pose proof Done as[((b1&_&_&_&_&Sw&Low&Sp&_) &_)_ _ _ KeyLo _ _ _ NibC NibPl _ _].
assert(Ent:reached Yh8 caller wb(set_locals ls(dec_clock caller))).
{ unfold YJ in Site;cbn in Site;destruct Site as(_& <-);eapply reached_child;[apply reached_root|econstructor;exact Enter]. }
destruct(Ykya input ctxt s0 k caller high bo arr pl rows n bs cell nib inc D U0 P0 Rs(reached_trans _ _ _ _ _ _ Ent Path)ltac:(lia)Pls Sw Low Nu NibC Sp NibPl KeyLo Cu)as(s&idx&w&buf&pins&directory&floor&Root&To&Eq&W& [KB _ _ Arr Al Hi _] &Group&Pin&Off&Catalog&Nib&NibFloor&SpongeFloor).
destruct(Ykyc input ctxt s0 k s inc b first mid w pl rows n bo arr idx buf cell pins nib high directory floor D Root To W KB Arr Al Hi Sw ltac:(rewrite Eq;exact Low)Nib NibC Off U0 P0 Build Frame Visit Entry Loop ltac:(lia)Group Pin Catalog NibFloor SpongeFloor)as(E&G).
split;[exact E|do 9 eexists;exact G].
Qed.
End QdQv.
Module QdQw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QJ Qbd Qgc QeN QaW Qab Q3l Q7s.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdQr QdQu QRu QatF.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Example wd_prep_cut:forallb(cut_entry inc_mark prep_mark YqY)(functions guestAst)=true/\ YfA inc_mark prep_mark YqY wb=true/\ YfA inc_mark prep_mark YqY YtJ=false/\ Ye1 inc_mark wb=[withdrawal_merge;withdrawal_merge;withdrawal_merge;withdrawal_merge].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example wd_scan_cut:forallb(cut_entry inc_mark scan_mark YqY)(functions guestAst)=true/\ YfA inc_mark scan_mark YqY wb=true/\ YfA inc_mark scan_mark YqY YgN=false/\ Ye1 inc_mark wb=[withdrawal_merge;withdrawal_merge;withdrawal_merge;withdrawal_merge].
Proof. vm_compute;repeat split;reflexivity. Qed.
End QdQw.
Module QdQx.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qkb QN QT QJ QU QZ.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Import asm.
Import QarJ QaL QED Qas9 QKV Qef.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QV6 QaT Qa0 QED QeN QyL QNZ QaM Qgc Qab Q3l Qcx Qat QbE Qa9.
Lemma from_return_only {F}(s t:state 64 F)e q:reached(panLang.Return e)s q t ->q=panLang.Return e/\ t=s.
Proof. intro R;induction R as[|a v q w R IH Step];[auto|destruct IH as[-> ->];inversion Step]. Qed.
Local Opaque Yi evaluate.
Lemma Ykyg {F}(z:state 64 F)outer bs pl rows n bo arr tx log builder:Ypx z ->Ya6 z bs pl rows n bo arr tx log builder ->eval z Ye6Q=Some outer ->Ye68(set_var(strlit "outer")outer z) (strlit "outer")0.
Proof.
intros M(hp&old&fresh&_&_&_&_&_&_&Ts&_&Rows&_& (Items&_) &_)V.
destruct(Ybv z tx tx_rows fresh(Build_record_table 32 20 24 8)Rows ltac:(cbn;tauto))as(pre&r&post&Is&Row).
assert(Rdy:YaB z hp r).
{ refine(proj1(Items r _));rewrite Is;apply List.in_or_app;right;apply List.in_or_app;right;left;reflexivity. }
destruct Row as((_&Cell) &_).
destruct M as(tx0&tab&T0& (_&Sl) &Zero).
rewrite Ts in T0;injection T0 as<-.
change(Yl z tx 32=Word(Yo r))in Cell;rewrite Cell in Sl;injection Sl as<-.
destruct Rdy as(_&_&_&_&_&_&_&_&Cases).
assert(Slot:Yan z(Yo r)24(n2w 0)).
{ split;[|exact Zero]. destruct Cases as[(Lay&_)|(pos&next& (( (Lay&_) &_) &_))];destruct Lay as(_&_&_&_&_&_&_&_&_& (Dom&_) &_);exact Dom. }
assert(Out:outer=ValWord(Yo r)).
{ unfold Ye6Q in V;cbn[eval extra.OPT_MMAP]in V;rewrite Ts in V.
cbn in V;destruct(classical_dec _)in V;[|discriminate V];unfold Yl in Cell;change(n2w 32+n2w 0)%w with(n2w 32:word 64)in V;rewrite Cell in V;injection V as<-;reflexivity. }
subst outer;exists(Yo r),(n2w 0);split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
split;[exact Slot|vm_compute;exact(N.le_refl 0)].
Qed.
Lemma Ykyh {F} (s t:state 64 F)g p q:eval s g=Some(ValWord(n2w 0)) ->reached(While g p)s q t ->q=While g p.
Proof.
intros Zero Path. enough(q=While g p/\ t=s)by tauto.
induction Path as[|a v c u Path IH Step];[auto|].
destruct IH as[-> ->];inversion Step;subst;match goal with H:eval s g=Some(ValWord ?w) |- _=>first[constr_eq H Zero;fail 1|rewrite Zero in H;injection H as<-;contradiction]end.
Qed.
Lemma Ykyi {F}(s t:state 64 F):Ypx s ->reached Ybf s YgN t ->False.
Proof.
intros(tx&tab&Ts&Slot&Count)Run;rewrite storage_tail_shape in Run.
destruct(Y7n _ _ _ _ _ _ _ Run)as[(E&_)|(v&Read&_&Prep)];[discriminate E|].
change(eval s(field_load "ts" 32)=Some v)in Read;rewrite(Ye4c s "ts" tx 32 tab Ts Slot)in Read;injection Read as<-.
rewrite prep_shape in Prep.
destruct(seq_head _ _ _ _ _ Prep)as[(E&_)|[At|(mid&AssignCap&Tail)]];[discriminate E|apply YkN0 in At as(E&_);discriminate E|].
rewrite evaluate_eqn in AssignCap;cbn[Ye6L evaluate_body]in AssignCap.
lazymatch type of AssignCap with context[eval ?st ?exp]=>destruct(eval st exp)as[c|]eqn:LoadedValue;[|discriminate AssignCap];assert(O:Ya st(strlit "outer")tab)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)end.
unfold Ye6K in LoadedValue;cbn[eval]in LoadedValue;rewrite(Ybj _ _ _(n2w 24)O)in LoadedValue.
change(mem_load One(tab+n2w 24)%w(memaddrs s)(memory s)(structs s)=Some c)in LoadedValue.
cbn[mem_load mem_load_f]in LoadedValue;destruct(classical_dec _)in LoadedValue;[|discriminate LoadedValue].
unfold Yl in Count;cbn[set_var set_locals memory]in LoadedValue;rewrite Count in LoadedValue;injection LoadedValue as<-.
destruct(is_valid_value _ _ _ _)in AssignCap;[injection AssignCap as<-|discriminate AssignCap].
destruct(seq_head _ _ _ _ _ Tail)as[(E&_)|[At|(last&Reset&Finish)]];[discriminate E|apply YkN0 in At as(E&_);discriminate E|].
destruct(seq_head _ _ _ _ _ Finish)as[(E&_)|[At|(x&_&End)]];[discriminate E| |apply from_return_only in End as(E&_);discriminate E].
assert(Zero:eval last outer_guard=Some(ValWord(n2w 0))).
{ rewrite evaluate_eqn in Reset;cbn[Ye6M evaluate_body eval]in Reset;destruct(is_valid_value _ _ _ _)in Reset;[injection Reset as<-|discriminate Reset].
cbn[outer_guard Qaso.Y6J eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
pose proof(Ykyh _ _ _ _ _ Zero At)as Eq;discriminate Eq.
Qed.
End QdQx.
Module QdQy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QJ Qav Qbd QbU Qcv QeN Qab Q3l Q7s.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdLF QdQr.
Import lemmas.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Definition wd_m(p:prog 64):bool:=match p with|Seq(panLang.Call _ f[panLang.Load _(Op _[Var Global g;panLang.Const k]);_])_=>bool_decide(f=strlit "htab_union_into" /\ g=strlit "bs" /\ k=n2w 24) |_=>false end.
Definition wd_sub f:=negb(bool_decide(f=strlit "merge_tx_into_block")) &&negb(bool_decide(f=strlit "incorporate_tx_into_block")) &&below_inc f.
Example wd_merge_cut:forallb(cut_entry inc_mark wd_m wd_sub)(functions guestAst)=true/\ YfA inc_mark wd_m wd_sub wb=true/\ YfA inc_mark wd_m wd_sub merge_program=false/\ forallb(YaD wd_m wd_sub)(functions guestAst)=true/\ excludes_site wd_m wd_sub Ybb=true.
Proof. repeat split;vm_compute;reflexivity. Qed.
Import Qu5.
Example Ykyj:exists left right,merge_program=Seq left right/\excludes_site wd_m wd_sub left=true/\excludes_site wd_m wd_sub right=true.
Proof. do 2 eexists;split;[reflexivity|vm_compute;split;reflexivity]. Qed.
Theorem Ykyk {F}(inc st:state 64 F):code inc=Yi ->reached YaY inc merge_program st ->exists b t,reached YaY inc Ybb b/\ Yj b=Yj inc/\evaluate(Ybb,b)=(None,t) /\ Yj st=Yj t/\clock st<=clock t.
Proof.
intros Ci Path;destruct wd_merge_cut as(_&_&_&Closed&No).
destruct(YIo _ _ _ _ _ Path)as[(E&_)|(body&ls&rt& (vs&A&L&Tick) &In2)];[discriminate E|].
assert(E1:body=Yh guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in*.
assert(Cb:code b=Yi)by exact Ci.
assert(Enter:reached YaY inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,incorporation_body_exact in In2,Enter.
assert(Build:reached YaY inc Ybb b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
assert(Mark:wd_m merge_program=true)by reflexivity.
destruct(seq_head _ _ _ _ _ In2)as[(E&_)|[In3|(t&Et&Later)]].
- rewrite E in Mark;discriminate Mark.
- pose proof(YaR _ _ Closed _ _ _ _ Cb No In3);congruence.
- exists b,t;split;[exact Build|split;[reflexivity|split;[exact Et|]]].
pose proof(none_code _ _ _ Cb Et)as Ct.
destruct(seq_head _ _ _ _ _ Later)as[(E&_)|[Next|(last&El&End)]].
+rewrite E in Mark;discriminate Mark.
+destruct(YIo _ _ _ _ _ Next)as[(E&_)|(p&ls' &rt' & (vals&_&Look&_) &Edge)];[discriminate E|].
assert(Ep:p=merge_program).
{ unfold lookup_code in Look;rewrite Ct,merge_root_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _;reflexivity|discriminate Look]. }
assert(Ce:code(set_locals ls'(dec_clock t))=Yi)by exact Ct.
destruct Ykyj as(l&r&Eq&X&Y).
rewrite Ep in Edge;rewrite Eq in Edge at 1.
destruct(seq_head _ _ _ _ _ Edge)as[(_& ->)|[Left|(m&Run&Right)]].
*split;[reflexivity|cbn[set_locals dec_clock set_clock clock];lia].
*pose proof(YaR _ _ Closed _ _ _ _ Ce X Left);congruence.
*pose proof(YaR _ _ Closed _ _ _ _(none_code _ _ _ Ce Run)Y Right);congruence.
+pose proof(YaR _ _ Closed(panLang.Return(panLang.Const(n2w 0)))_ _ _(none_code _ _ _ Ct El)eq_refl End);congruence.
Qed.
End QdQy.
Module QdQz.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qkb QN QT QJ.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Import asm.
Import QarJ QED Qas9 QKV Qef.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QV6 QaT Qa0 QED QeN QaM Qab Q3l Qcx Qat QbE QaJ Qbi Qa9.
Lemma from_return_only {F}(s t:state 64 F)e q:reached(panLang.Return e)s q t ->q=panLang.Return e/\ t=s.
Proof. intro R;induction R as[|a v q w R IH Step];[auto|destruct IH as[-> ->];inversion Step]. Qed.
Local Opaque Yi evaluate.
Import Qwm Qaz QhN QbO Qc2 QaJ.
  Definition Ykyl(bs:word 64):word 64:=n2w(w2n(YE bs)-64).
Theorem Ykym {F}(s:state 64 F)bs pl rows n bo arr tx log builder:Ya6 s bs pl rows n bo arr tx log builder ->exists hp old fresh,Yh7 s hp(YdP(YbE bs pl rows n log bo arr builder tx)tx)bs tx(Ykyl bs)old fresh/\ List.Forall2(YaU s tx)tx_rows fresh/\ (forall r,List.In r fresh ->YaB s hp r).
Proof.
intros(hp&old&fresh&Ptr&Al&Lim&_&_&Bs&Ts&Old&Tx&Nd&Group&Fit).
set(owns:=YdP(YbE bs pl rows n log bo arr builder tx)tx)in*.
assert(Key:owns(YE bs)64)by(left;right;right;right;left;left;left;split;reflexivity).
destruct(Fit _ _ Key)as(Lo&_&Hi).
assert(End:w2n(Ykyl bs)+128=w2n(YE bs)+64).
{ unfold Ykyl;rewrite w2n_n2w,N.mod_small;[lia|change(w2n(YE bs)-64<2^64);pose proof(w2n_lt(YE bs))as Bound;change(w2n(YE bs)<2^64)in Bound;lia]. }
exists hp,old,fresh;split.
2:{ split;[exact Tx|intros r R;apply(proj1(proj1 Group r(List.in_or_app _ _ _(or_intror R))))]. }
unfold Yh7;split;[exact Ptr|];split;[exact Al|];split;[exact Lim|];split;[exact Bs|];split;[exact Ts|];split;[exact Old|].
split.
- intros spec In;destruct(Ybv s tx tx_rows fresh spec Tx In)as(pre&r&post&Is&Row).
exists r;split;[rewrite Is;apply List.in_or_app;right;left;reflexivity|exact Row].
- split;[intros r R;apply(proj1(proj1 Group r(List.in_or_app _ _ _(or_introl R))))|].
split;[exact(Y8M s hp owns _ Group)|];split;[exact Nd|];split.
+intros q In b len c k(-> & ->)Seg;unfold Yds;rewrite End.
replace(w2n(YE bs)+64-w2n(YE bs))with 64 by lia.
exact(proj2(proj1 Group q In)_ _ _ _ Key Seg).
+split;[exact Fit|];split;[exact Lo|];split;[lia|];split;[lia|].
split;[left;left|right];split;reflexivity.
Qed.
End QdQz.
Module QdR0.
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
Import Qkb QN QT QJ Qaf Qav QU QY QZ Qbs.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Import asm.
Import QarJ QED QKV QdLF.
Definition Ykyn(p:prog 64):bool:=match p with|Dec k _(panLang.Load One(Op _[Var Local j;_]))_=>bool_decide(k=strlit "cap" /\j=strlit "outer") |_=>false end.
Example outer_cap_closed:forallb(YaD Ykyn Ye01)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section Selected.
Variable site:prog 64.
Hypothesis selected:Ykyn site=true.
Lemma Ykyo {F}(s dest:state 64 F)p q:reached(Seq p q)s site dest ->code s=Yi ->excludes_site Ykyn Ye01 p=true ->exists t,reached(Seq p q)s q t/\reached q t site dest.
Proof.
intros R C Closed;destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(part&t&E&Rest)];[exfalso;pose proof selected as Mark;rewrite<-Bad in Mark;discriminate Mark|].
inversion E;subst.
- pose proof(YaR _ _ outer_cap_closed _ _ _ _ C Closed Rest)as Bad;rewrite selected in Bad;discriminate Bad.
- exists t;split;[eapply reached_child;[apply reached_root|exact E]|exact Rest].
Qed.
Lemma Ykyp {F}(s dest:state 64 F)name sh e q:reached(Dec name sh e q)s site dest ->Ykyn(Dec name sh e q)=false ->exists v,eval s e=Some v/\reached q(set_var name v s)site dest.
Proof.
intros R No;destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(part&t&E&Rest)];[exfalso;pose proof selected as Mark;rewrite<-Bad,No in Mark;discriminate Mark|].
inversion E;subst;eauto.
Qed.
Theorem Ykyq {F}(s dest:state 64 F):code s=Yi ->(forall st,reached body s YTb st ->Ypx st) ->site=merge_stage ->reached body s site dest ->forall cap,eval dest(panLang.Load One(Op asm.Add[Var Local(strlit "outer");panLang.Const(n2w 24)]))=Some cap ->cap=ValWord(n2w 0).
Proof.
intros C Zero Same R;assert(Start:reached body s body s)by(apply reached_root).
do 5(let middle:=fresh "middle" in destruct(Ykyo _ _ _ _ R(YN _ _ C _ _ Start)eq_refl)as(middle&To&Rest);pose proof(reached_trans _ _ _ _ _ _ Start To)as Next;clear R To Start;rename Next into Start,Rest into R).
destruct(Zero _ Start)as(ts&tab&Ts&Slot&Count).
destruct(Ykyp _ _ _ _ _ _ R eq_refl)as(v&Read&A).
lazymatch type of Start with reached _ _ _ ?st=>change(eval st(field_load "ts" 32)=Some v)in Read end.
rewrite(Ye4c _ "ts" ts 32 tab Ts Slot)in Read;injection Read as<-.
destruct(Ykyp _ _ _ _ _ _ A eq_refl)as(b&_&B).
intros cap LoadedValue.
rewrite Same in B.
destruct(Ya3 _ _ _ _ B)as[(_& <-)|(piece&u&E&Into)].
2:{ exfalso;pose proof(reached_child _ _ _ _ _ _(reached_root _ _)E)as Visit.
assert(Cu:code u=Yi)by(eapply YN;[|exact Visit];exact(YN _ _ C _ _ Start)).
inversion E;subst;lazymatch type of Into with reached ?p _ _ _=>pose proof(YaR _ _ outer_cap_closed p _ _ _ Cu eq_refl Into)as Bad;discriminate Bad end. }
lazymatch type of LoadedValue with eval ?st _=_=>assert(Outer:Ya st(strlit "outer")tab)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)end.
cbn[eval extra.OPT_MMAP]in LoadedValue;rewrite Outer in LoadedValue.
lazymatch type of Outer with Ya ?st _ _=>change(mem_load One(tab+(n2w 24+n2w 0))%w(memaddrs st)(memory st)(structs st)=Some cap)in LoadedValue end.
rewrite(proj1 WORD_ADD_0)in LoadedValue;cbn[mem_load mem_load_f]in LoadedValue;destruct(classical_dec _)in LoadedValue;[|discriminate LoadedValue].
unfold Yl in Count;cbn[set_var set_locals memory]in LoadedValue;rewrite Count in LoadedValue;injection LoadedValue as<-.
reflexivity.
Qed.
End Selected.
Theorem Ykyr {F}(s:state 64 F):code s=Yi ->(forall st,reached body s YTb st ->Ypx st) ->outer_entries s 0.
Proof.
intros C Zero u v R Read;exists(n2w 0);split;[exact(Ykyq merge_stage eq_refl s u C Zero eq_refl R v Read)|reflexivity].
Qed.
End QdR0.
Module QdR1.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qau Qat QZ QJ Qaf QQ QY QbY Qab Qh5 Qaz QhN QN QT QaX QvP QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa9 Qkk Qau Qbm Qaz Qaa QaT Qat QhN QJ Qef.
Import alignment.
Import Q2U.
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
Import QN QT QQ QaQ Qaa QiF Qef QJ Qaf Qbb Qnj QG Qha QgV QY Qkb Qab.
Import alignment.
Import QiP QmI Qpi Qpj QZ.
Import QaZ QrA Qau Qvg QZ4 QZI QaNF Qok Qkb QNJ QpZ Qa0 Qa9 Qat Qbm QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qwm Qb9b QZU Qvg QbX QFU.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation YqM:=(Yh guestFn_htab_get).
Import Qb9g Qb9h.
Import Qb9i.
Import Qb9j QKV QdCh Qaa Qas9.
Theorem Ykys {F}(initial s t:state 64 F)hp owns bs ts arr old others off bspec tspec ow:mapped initial ->reached QG.entry_call initial(Yy3 off)s ->List.In bspec(block_rows++[YaL]) ->record_offset bspec=off ->List.In tspec tx_rows ->record_offset tspec=off ->record_key_size tspec=record_key_size bspec ->off<>32 ->Yh7 s hp owns bs ts arr old others ->(Yl s ts 32=panSem.Word ow/\Yl s ow 24=panSem.Word(n2w 0)) ->evaluate(Yy3 off,s)=(None,t) ->exists h old',w2n hp<=w2n h/\Yh7 t h owns bs ts arr old' others/\(Yl t ts 32=panSem.Word ow/\Yl t ow 24=panSem.Word(n2w 0)).
Proof.
intros M At Ib Ob It Ot Wd Off T(Co&Zero)Run.
destruct(Yf3j initial s t hp owns bs ts arr old others off bspec tspec M At Ib Ob It Ot Wd T Run)as(h&pre&dst&post&a&Eold&Sdst&G&T2&Keep&Dom&Byte).
pose proof T as(H&_&_&_&_&Bind&TxB&ReadyOld&Grp&ND&_&Bounds&_&_&_&OB&OT).
set(peers:=pre++post++others).
destruct(TxB(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(qt&Iqt& ((_&Sqt) &_&_)).
assert(Aqt:Yo qt=ow)by(cbn[record_offset]in Sqt;rewrite Co in Sqt;injection Sqt as ->;reflexivity).
exists h,(pre++Yd7 dst a::post);split;[exact G|split;[exact T2|]].
split;[rewrite(Yf3Y s t hp owns bs ts arr old others peers ts 72 32 T OT ltac:(lia)Keep);exact Co|].
pose proof(Yk1L s hp qt(proj1(proj1 Grp qt(List.in_or_app _ _ _(or_intror Iqt)))))as(_&Bound).
rewrite<-Aqt in Zero|-*;unfold Yl in Zero|-*.
erewrite Keep;[exact Zero|right;exists qt;split;[unfold peers;rewrite !List.in_app_iff;tauto|exact(header_segment qt)]|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Import QdR0 QdLF Qbs Qav.
Theorem Ykyt {F}(initial x:state 64 F)hp owns bs ts arr old others:mapped initial ->reached QG.entry_call initial merge_program x ->Yh7 x hp owns bs ts arr old others ->Ypx x ->outer_entries x 0.
Proof.
intros M A0 T0(ts' &ow&Ts' & (Dom&Ptr) &Zero).
pose proof T0 as(_&_&_&_&Ts&_);rewrite Ts in Ts';injection Ts' as<-.
assert(F0:Yl x ts 32=panSem.Word ow/\Yl x ow 24=panSem.Word(n2w 0))by auto.
apply Ykyr;[exact(YN _ _(proj1 M)_ _ A0)|].
intros dest D0.
destruct(Ye4f _ _ _ _ D0(YN _ _(proj1 M)_ _ A0)eq_refl)as(u1&R1&To1&D1).
assert(V1:reached QG.entry_call initial(Yy3 24)x)by(eapply reached_child;[exact A0|apply seq_left_run]).
destruct(Ykys initial _ _ _ owns bs ts arr _ others 24(Build_record_table 24 52 56 128)(Build_record_table 24 52 56 32)ow M V1 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T0 F0 R1)as(h1&o1&L1&T1&F1).
pose proof(reached_trans _ _ _ _ _ _ A0 To1)as A1.
destruct(Ye4f _ _ _ _ D1(YN _ _(proj1 M)_ _ A1)eq_refl)as(u2&R2&To2&D2).
assert(V2:reached QG.entry_call initial(Yy3 8)u1)by(eapply reached_child;[exact A1|apply seq_left_run]).
destruct(Ykys initial _ _ _ owns bs ts arr _ others 8(Build_record_table 8 20 24 128)(Build_record_table 8 20 24 32)ow M V2 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T1 F1 R2)as(h2&o2&L2&T2&F2).
pose proof(reached_trans _ _ _ _ _ _ A1 To2)as A2.
destruct(Ye4f _ _ _ _ D2(YN _ _(proj1 M)_ _ A2)eq_refl)as(u3&R3&To3&D3).
assert(V3:reached QG.entry_call initial(Yy3 40)u2)by(eapply reached_child;[exact A2|apply seq_left_run]).
destruct(Ykys initial _ _ _ owns bs ts arr _ others 40(Build_record_table 40 52 56 32)(Build_record_table 40 52 56 8)ow M V3 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T2 F2 R3)as(h3&o3&L3&T3&F3).
pose proof(reached_trans _ _ _ _ _ _ A2 To3)as A3.
destruct(Ye4f _ _ _ _ D3(YN _ _(proj1 M)_ _ A3)eq_refl)as(u4&R4&To4&D4).
assert(V4:reached QG.entry_call initial(Yy3 16)u3)by(eapply reached_child;[exact A3|apply seq_left_run]).
destruct(Ykys initial _ _ _ owns bs ts arr _ others 16(Build_record_table 16 20 24 128)(Build_record_table 16 20 24 32)ow M V4 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T3 F3 R4)as(h4&o4&L4&T4&F4).
pose proof(reached_trans _ _ _ _ _ _ A3 To4)as A4.
destruct(Ye4f _ _ _ _ D4(YN _ _(proj1 M)_ _ A4)eq_refl)as(u5&R5&To5&D5).
assert(V5:reached QG.entry_call initial(Yy3 48)u4)by(eapply reached_child;[exact A4|apply seq_left_run]).
destruct(Ykys initial _ _ _ owns bs ts arr _ others 48(Build_record_table 48 32 32 32)(Build_record_table 48 32 32 8)ow M V5 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T4 F4 R5)as(h5&o5&L5&T5&F5).
pose proof(reached_trans _ _ _ _ _ _ A4 To5)as A5.
destruct(Ya3 _ _ _ _ D5)as[(_& <-)|(p&u&E&Rest)].
- exists ts,ow;split;[exact(proj1(proj2(proj2(proj2(proj2 T5)))))|].
split;[split;[rewrite(YbH _ _ _ _(reached_trans _ _ _ _ _ _ To1(reached_trans _ _ _ _ _ _ To2(reached_trans _ _ _ _ _ _ To3(reached_trans _ _ _ _ _ _ To4 To5)))));exact Dom|exact(proj1 F5)]|exact(proj2 F5)].
- inversion E;subst;pose proof(YaR _ _(proj1 storage_decl_checks)_ _ _ _(YN _ _(proj1 M)_ _(reached_child _ _ _ _ _ _ A5 E)) (proj2 storage_decl_checks)Rest)as Bad;discriminate Bad.
Qed.
End QdR1.
Module QdR2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qkb QN QT QJ.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Import asm.
Import QarJ QED Qas9 QKV Qef.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QV6 QaT Qa0 QED QeN QaM Qab Q3l QQ Qcx Qat Qa9.
Local Opaque Yi evaluate.
Import Qwm Qaz QhN QdQz QdR1 QdLF QdLK QG QbT Qac.
Theorem wd_merge_bound {F}(initial x:state 64 F)bs pl rows n bo arr tx log builder:mapped initial ->reached QG.entry_call initial merge_program x ->Ya6 x bs pl rows n bo arr tx log builder ->Ypx x ->Ybq x merge_program 812197114648575819775.
Proof.
intros M A Tables Empty.
destruct(Ykym x bs pl rows n bo arr tx log builder Tables)as(hp&old&fresh&Top&_).
pose proof(Ykyt initial x hp _ bs tx _ old fresh M A Top Empty)as Zero.
pose proof(YkiP initial x hp _ bs tx _ old fresh M A Top Zero)as Sites.
exact(merge_counted_work x 3145727 0(path_mapped _ _ _ _ M A)ltac:(vm_compute;reflexivity)Sites Zero).
Qed.
End QdR2.
Module QdR3.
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
Import QU Qab QaM QaX QaQ Qat QaCs ProtectedGlobal Qay.
Import QN QT QQ QJ Qem QeN Qfl.
Open Scope N_scope.
Import QN QT QQ QJ Qem QeN QdJG QdJH Qfl.
Open Scope N_scope.
Import QbY QdJG QdJI Qhj FrameIterationWork.
Import QU QQ ProtectedGlobal Qay QbM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qa9 Qat QT QU QQ QN Qha Qab QaT QJ.
Import Qef.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import QiN QaQ.
Import QbX QaM.
Import QbT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRM QED Qab2.
Theorem Ykyu {F}(s:state 64 F)bo arr idx w addr:mapped s ->withdrawal_tables s bo arr idx w ->Ya s(strlit "addr")addr ->QbT.Ybq s(Yh guestFn_destroy_storage)8000000000000.
Proof.
intros M W A.
destruct(Yd3Q _ _ _ _ _ W)as(tx&tab&Ts& (_&Slot) &Root).
apply(YkTc s 0 M);[|vm_compute;reflexivity].
exists tx,tab,addr;exact(conj Ts(conj Slot(conj A(or_introl Root)))).
Qed.
End QdR3.
Module QdR4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QaNv QNn QaNw Qnb QaNx QaNz QPX Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN Qaaw Qaax Qac Qab1 QEC QRR Qab2 Qbf QdR3 Q3l Qf1 QhE Qoj Qav Qca QbT.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Definition Ykyv f:=in_list YjOy f&&negb(bool_decide(f=strlit "destroy_storage")||bool_decide(f=strlit "destroy_account")).
Example wd_closed:forallb(YaD YiV Ykyv)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wd_no {F} p(s t:state 64 F):code s=Yi ->excludes_site YiV Ykyv p=true ->reached p s clear_storage t ->False.
Proof.
intros C X At;pose proof(YaR _ _ wd_closed _ _ _ _ C X At)as Bad;vm_compute in Bad;discriminate Bad.
Qed.
Local Ltac avoid_wd C R:=exfalso;lazymatch type of R with reached ?a ?st _ ?t=>refine(wd_no a st t C _ R);vm_compute;reflexivity end.
Theorem Ykyw {F}(s e:state 64 F)bo arr idx w addr val:mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->reached commit s clear_storage e ->QbT.Ybq e clear_storage 8000000000000.
Proof.
intros M S Lo Hi A V Run.
destruct(Ykgu _ _(proj1 M)Run)as(key&Key).
refine(Ykyu e bo arr idx w key(path_mapped _ _ _ _ M Run)_ Key).
destruct(seq_head _ _ _ _ _ Run)as[(Bad&_)|[Lft|(u&Write&Rest)]];[discriminate Bad|avoid_wd(proj1 M)Lft|].
pose proof(Yd3Z s u bo arr idx w addr val(Var Local(strlit "addr"))(Var Local(strlit "a"))M S Lo Hi A V Write)as U.
pose proof(YI _ _ _ _ Write M)as Mu.
lazymatch type of Rest with reached(DecCall ?key0 ?sh0 ?f0 ?xs0 ?tail0)_ _ _=>destruct(step_call key0 sh0 f0 xs0 tail0 u YiV clear_storage e ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Rest)as[(body&ls&rt&Ent&At)|(pc&ls&sh&v&mid& (vs&Args&L&_) &Call&_&_&Tail)]end.
{ pose proof(Qca.entry_body _ _ _ _ _ _(proj1 Mu)Ent)as E;change(body=Yh guestFn_acct_is_empty)in E;subst body;avoid_wd(proj1 Mu)At. }
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 Mu)Call)as Data end.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D&_&B&_).
set(b:=set_var(strlit "e")v(set_locals(locals u)mid))in Tail.
assert(Up:withdrawal_tables b bo arr idx w)by(exact(Yd3S bo arr idx w u b Mem G D B U)).
assert(Mb:mapped b)by(exact(YI _ _ _ _ Call Mu)).
destruct(seq_head _ _ _ _ _ Tail)as[(Bad&_)|[Test|(z&E&Done)]];[discriminate Bad| |avoid_wd(proj1(YI _ _ _ _ E Mb))Done].
destruct(reached_step _ _ _ _ Test)as[(Bad&_)|(q&x&Edge&Later)];[discriminate Bad|].
inversion Edge;subst.
match type of Later with reached(if ?cond then _ else _)_ _ _=>destruct cond;[|avoid_wd(proj1 Mb)Later]end.
destruct(YIo _ _ _ _ _ Later)as[(Bad&_)|(body&ls1&rt&Ent&At)];[discriminate Bad|].
pose proof(Qca.entry_body _ _ _ _ _ _(proj1 Mb)Ent)as Eq;change(body=Yh guestFn_destroy_account)in Eq;subst body.
destruct(seq_head _ _ _ _ _ At)as[(Bad&_)|[First|(z&E&Done)]];[discriminate Bad| |avoid_wd(proj1(YI _(set_locals ls1(dec_clock b))_ _ E Mb))Done].
destruct(YIo _ _ _ _ _ First)as[(Bad&_)|(bb&ls2&rt2&Ent2&At2)];[discriminate Bad|].
destruct(Ykgs(set_locals ls1(dec_clock b))_ _ _ _(proj1 Mb)Ent2)as(-> &_).
destruct(YjOw(set_locals ls2(dec_clock(set_locals ls1(dec_clock b))))_ _(proj1 Mb)At2 ltac:(vm_compute;reflexivity))as(_& ->).
exact Up.
Qed.
End QdR4.
Module QdR5.
Import QcK Qas.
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
Import QT QU QQ Qac Qaf QJ Qab QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import Qcn0 Qcmw QbP8 Qaaw QED Qai QG Qaf Qb9 Qah QiN QRR QEC.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qcn1 QdR4 QhE Qf1 QFj Qby QTg Qoj Qav Qca QY.
Local Abbreviation getter:=(Yh guestFn_get_account).
Definition wd_writer_ready {F}(s:state 64 F)addr:= (forall en loaded value,reached credit_body s getter en ->Yj en=Yj s ->Ya en(strlit "addr")addr ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->exists hp,Yn loaded hp/\aligned 3 hp/\w2n hp<=w2n Yy) ->forall x,reached credit_body s writer_commit x ->exists en loaded value hp next,reached credit_body s getter en/\Yj en=Yj s/\Ya en(strlit "addr")addr/\ evaluate(getter,en)=(Some(panSem.Return value),loaded) /\ Ya x(strlit "addr")addr/\Ya x(strlit "a")hp/\fresh_output loaded x hp next/\table_heap_frame loaded x hp next.
Definition wd_reach:=Eval vm_compute in YjQ credit_body.
Example wd_paths:forallb(YqG[strlit "modify_state_commit"]YiV(no_destroy wd_reach))(functions guestAst)=true/\ excludes_site YiV(no_destroy wd_reach)credit_body=true/\ forallb(YaD other_commit(in_list wd_reach))(functions guestAst)=true/\ excludes_site other_commit(in_list wd_reach)credit_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example wd_call:FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit_body,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem wd_credit_destroys input ctxt s0 k out s bo arr idx w ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out credit_body s ->withdrawal_complete_tables_layout s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n ca ->w2n ca+27<=w2n(w_bs w) ->Ya s(strlit "addr")ca ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->wd_writer_ready s ca ->cheap_destroys credit_body s.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P Ready.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as M.
assert(Read:forall g z val,reached credit_body s getter g ->Yj g=Yj s ->Ya g(strlit "addr")ca ->evaluate(getter,g)=(Some(panSem.Return val),z) ->withdrawal_complete_tables_layout z bo arr idx w).
{ intros g z val At E Key Run;exact(output_withdrawal_account_complete_layout input ctxt s0 k out g z bo arr idx w ca 0 val D Out(reached_trans _ _ _ _ _ _ Site At)(complete_tables_at_frame_layout s g _ _ _ _ E Input)Order Lo HiKey Key U P Run(N.le_0_l _)). }
destruct wd_paths as(Cl&Cr&Sites&Root).
refine(cheap_through[strlit "modify_state_commit"](no_destroy wd_reach)credit_body s Cl Cr(proj1 M)_).
intros f x0 x args b0 ls0 rt0 N0 Ac Here En.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
pose proof(Qca.entry_body _ _ _ _ _ _(YN _ _(proj1 M)_ _ Ac)En)as Id;change(b0=commit_body)in Id;subst b0.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Ac Here En)as At.
assert(Point:x0=writer_commit).
{ pose proof(Qav.YaR _ _ Sites credit_body s x0 x(proj1 M)Root Ac)as Not;unfold other_commit in Not.
assert(Inv:QAL.invokes(strlit "modify_state_commit")x0=true)by(destruct x0;try contradiction Here;destruct Here as(-> &_);reflexivity).
rewrite Inv in Not;cbn[andb]in Not;apply Bool.negb_false_iff in Not;exact(writer_point_shape _ Not). }
subst x0.
assert(Pos:forall en loaded value,reached credit_body s getter en ->Yj en=Yj s ->Ya en(strlit "addr")ca ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->exists hp,Yn loaded hp/\aligned 3 hp/\w2n hp<=w2n Yy).
{ intros g z val V E Arg Get.
destruct(proj1(Read g z val V E Arg Get))as(ptr&aa&dd&ee&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Ready Pos x Ac)as(g&z&val&hp&top&Visit&E&Arg&Get&Ax&Ap&Fresh&Frame).
set(u:=set_locals ls0(dec_clock x))in*.
assert(A:Ya u(strlit "addr")ca/\Ya u(strlit "a")hp).
{ pose proof En as(vs' &Args' &Lookup' &_);destruct Here as(_& <-).
cbn[extra.OPT_MMAP eval]in Args';rewrite Ax,Ap in Args';injection Args' as<-.
unfold lookup_code in Lookup';rewrite(YN _ _(proj1 M)_ _ Ac),wd_call in Lookup'.
destruct(_&&_)%bool in Lookup';[|discriminate Lookup'];injection Lookup' as<- <-;split;reflexivity. }
destruct Fresh as[H N Al Span Names Dom Byte Keep _].
assert(After:withdrawal_tables x bo arr idx w).
{ refine(Yd3A z x bo arr idx w hp top(proj1(Read g z val Visit E Arg Get))H N Al Span _ Dom Byte _).
- intros key I;apply Names;intro Eq;subst key;cbn in I;intuition discriminate.
- intros a Old _;exact(table_older_words _ _ _ _ Frame a Old). }
intros e Path r t j Run Ok Work.
apply(N.le_trans j 8000000000000);[|apply N.le_add_r].
exact(Ykyw u e bo arr idx w ca hp(path_mapped _ _ _ _ M At) (YCq x u _ _ _ _ eq_refl After)Lo HiKey(proj1 A)(proj2 A)Path r t j Run Ok Work).
Qed.
End QdR5.
Module QdR6.
Import QcVb Qra QCp.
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
Import QQ0 QblL Qbg4 QbfU Qdl Q06 Qas QT QU QQ QbF Qac QJ Qab QcRP QlZ Qfb QoQ Qnu QN QG.
Open Scope N_scope.
Import QkF QiM Qat QJ QG2 QHj QcK Qoj QD3.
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
Import QT QaM QQ Qac Qab QJ Qae Qby Qad QN.
Import QTg QaN QU QFj QAL QajO QajP.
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
Import QfV QhE.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QdLT.
  Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation finish:=(panLang.Return(Const(n2w 0))).
Local Abbreviation field off:=(Op asm.Add[Var Local(strlit "a");Const(n2w off)]).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation copy:=(Y7f(strlit "a")).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Ykyx(T:prog 64):Prop:=forall F(s u:state 64 F)hp,mapped s ->Ya s(strlit "a")hp ->w2n hp+56<=2952790016 ->reached T s writer_commit u ->changed_copy hp s u.
Lemma Ykyy:Ykyx(Seq writer_commit finish).
Proof.
intros F s u hp M Ptr Room R.
destruct(step_seq _ _ _ writer_point writer_commit u eq_refl eq_refl R)as[In|(m&_&In)].
- destruct(reached_step _ _ _ _ In)as[[_ ->]|(p1&s1&E&Later)];[apply changed_copy_refl|exfalso].
pose proof(Qav.YaR _ _ ProofBatch0156.QdLT.commit_point_table p1 s1 writer_commit u)as X.
unfold writer_commit in E;inversion E;subst.
assert(B:p1=commit)by(match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>exact(Qca.entry_body _ _ _ _ _ _(proj1 M)H)end);subst.
specialize(X(proj1 M)ltac:(vm_compute;reflexivity)Later);vm_compute in X;discriminate X.
- exfalso;destruct(reached_step _ _ _ _ In)as[[E _]|(p1&s1&E&_)];[discriminate E|inversion E].
Qed.
Lemma Ykyz:Ykyx(DecCall(strlit "nb")(Comb[One;One;One;One])(strlit "u256_add")[panLang.Load(Comb[One;One;One;One])(field 8);Var Local(strlit "amount")](Seq(Store(field 8)(Var Local(strlit "nb")))(Seq writer_commit finish))).
Proof.
intros F s u hp M Ptr Room R.
destruct(step_call _ _ _ _ _ _ writer_point writer_commit u eq_refl eq_refl R)as[(b&ls&rt&En&In)|(b&ls&rt&v&m&En&Run&Sh&_&In)].
- exfalso;assert(Ok:in_list account_reach(strlit "u256_add")=true)by(vm_compute;reflexivity).
pose proof(Qav.YeI _ _ ProofBatch0156.QdLT.commit_point_table s _ _ _ _ _(proj1 M)En Ok)as X.
assert(Cb:code(set_locals ls(dec_clock s))=Yi)by exact(proj1 M).
pose proof(Qav.YaR _ _ ProofBatch0156.QdLT.commit_point_table b _ writer_commit u Cb X In)as Y;vm_compute in Y;discriminate Y.
- pose proof En as(vs&_&L&_);rewrite(proj1 M)in L.
assert(Cb:code(set_locals ls(dec_clock s))=Yi)by exact(proj1 M).
pose proof(@Yt3 F 8(strlit "u256_add")eq_refl vs b ls rt L(set_locals ls(dec_clock s))m _ Cb Run)as Pure.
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
refine(changed_copy_trans hp s m2 u C3(Ykyy F m2 u hp(YI _ _ _ _ Run2 Mx)_ Room I2)).
unfold Ya;rewrite(copy_pointer _ _ _ C3);exact Ptr.
Qed.
Section Path.
Variable T:prog 64.
Hypothesis tail:Ykyx T.
Local Abbreviation body:=(writer_body T).
Theorem Ykz0 {F}(s w:state 64 F)addr:mapped s ->Ya s(strlit "addr")addr -> (forall en loaded value,reached body s getter en ->Yj en=Yj s ->Ya en(strlit "addr")addr ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->exists hp,Yn loaded hp/\aligned 3 hp/\w2n hp<=w2n Yy) ->reached body s writer_commit w ->exists en loaded value hp next,reached body s getter en/\Yj en=Yj s/\Ya en(strlit "addr")addr/\ evaluate(getter,en)=(Some(panSem.Return value),loaded) /\ Ya w(strlit "addr")addr/\Ya w(strlit "a")hp/\fresh_output loaded w hp next/\table_heap_frame loaded w hp next.
Proof.
intros Map Addr Position Way.
unfold writer_body at 1 in Way.
assert(Arg:forall ls rt b,QJ.entry_call s(strlit "get_account")[Var Local(strlit "addr")]b ls rt ->b=getter/\Ya(set_locals ls(dec_clock s))(strlit "addr")addr).
{ intros ls rt b(vs&Args&Lookup&_);rewrite(proj1 Map)in Lookup;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
destruct(Qbt.Yed _ _ _ _ _ _ _ _(proj1 ProofBatch0156.QhE.writer_callees)Lookup)as(x&E&Name& ->).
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
destruct(YdbW before copied(strlit "a")hp Mb Heap Align Cap Copy)as(Ptr&Fit&NamesCopy&Frame&HighCopy).
pose proof(reached_child _ _ _ _ _ _ ToCopy(seq_right_run _ _ _ _ Copy))as AtTail.
assert(Room:w2n hp+56<=2952790016)by(pose proof(proj2(table_heap_span _ _ _ _ Frame))as Limit;change(w2n Yy)with 2952790016 in Limit;lia).
destruct(tail F copied w hp(path_mapped _ _ _ _ Map AtTail)Ptr Room Later)as[Names Dm By La Lp _ _ Other].
assert(Address:Ya w(strlit "addr")addr).
{ unfold Ya;rewrite La,(Ybg(strlit "addr")copy eq_refl _ _ _ Copy Logic.I).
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
  Definition Ykz1 {F}:=@Ykz0 create_rest Ykyz F.
End QdR6.
Module QdR7.
Import QcK Qas.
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
Import QT QU QQ Qac QJ Qab QN.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import Qcmw QbP8 QED Qai QG Qb9 Qah QiN QEC.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qcn1 QdR4 QhE Qf1 QFj Qby QTg.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import QdR5 QdR6.
Theorem wd_cheap_create input ctxt s0 k out s bo arr idx w ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out credit_body s ->withdrawal_complete_tables_layout s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n ca ->w2n ca+27<=w2n(w_bs w) ->Ya s(strlit "addr")ca ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->cheap_destroys credit_body s.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as M.
refine(wd_credit_destroys input ctxt s0 k out s bo arr idx w ca D Out Site Input Order Lo HiKey Akey U P _).
intros Pos x R;exact(Ykz1 s x ca M Akey Pos R).
Qed.
End QdR7.
Module QdR8.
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
Import QT QU Qaf QJ Qab QN.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import Qcmw QbP8 QED Qai QG Qaf Qb9 QiN QRR QEC.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qcn1 QbPN QhC QaM QaIw QY QdR7 Qf1 QJ.
Theorem wd_row_create input ctxt s0 k out s bo arr idx w rows j count ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out withdraw_credit_call s -> (withdrawal_complete_tables_layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->Ya s(strlit "w")(Yg1 rows(n2w j)44) ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->QJ.entry_call s(strlit "create_ether")[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]credit_body ls rt ->cheap_destroys credit_body(set_locals ls(dec_clock s)).
Proof.
intros D start Out Site State Order Lo Size Active Row U P(vs&Args&L&Tick).
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=Yi)by(exact(YN _ _ Code _ _(reached_trans _ _ _ _ _ _ Out Site))).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(Ybj s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <-|discriminate L].
lazymatch goal with|- cheap_destroys _ ?e=>set(en:=e)in*end.
assert(Path:reached Yaq out credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,YBA;apply called_run with(rt:=One);exists[ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact Tick]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin&End).
exact(wd_cheap_create input ctxt s0 k out en bo arr idx w addr D Out Path(complete_tables_at_frame_layout s en _ _ _ _ eq_refl State)Order Begin End eq_refl U P).
Qed.
End QdR8.
Module QdR9.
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
Import Qbf QT QU QQ Qaf QJ Qab QN.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import Qcmw QbP8 QED Qai QG Qaf Qb9 Qah QiN QEC.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qcn1 QbPN QhC QaM QaIw QY QdR7 Qf1 QJ.
Import QdR8 SiteTracker QsI Qe0 Qbf Qca.
Definition wd_caller {F}(en:state 64 F):=forall ls rt,QJ.entry_call en(strlit "create_ether")[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]credit_body ls rt ->cheap_destroys credit_body(set_locals ls(dec_clock en)).
Theorem wd_iter_create input ctxt s0 k out s t bo arr idx w rows j n:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out withdrawal_iteration s -> (withdrawal_complete_tables_layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->lreach withdrawal_iteration s withdraw_credit_call t ->wd_caller t.
Proof.
intros D start Out Site W Order Lo Span Live Rows Iw U P Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site(Y8 _ _ _ _ Run))as At.
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Out Site))as C.
destruct(QsI.lreach_dec _ _ _ _ _ _ _ Run)as[(Bad&_)|(raw&V&B1)];[discriminate Bad|].
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(Yvy s _ _ _ _ 44 Rows Iw)in V;injection V as<-.
destruct(QsI.lreach_dec _ _ _ _ _ _ _ B1)as[(Bad&_)|(amt&_&B2)];[discriminate Bad|].
lazymatch type of B2 with lreach _ ?YRx _ _=>set(b:=YRx)in*end.
destruct(Qe0.YmD _ _ _ _ _ _ _ _ B2)as[(Bad&_)|(pc&ls&rt&val&mid& (vs&Args&Look&_) &Get&_&Tail)];[discriminate Bad|].
assert(Cb:code b=Yi)by exact C.
rewrite Cb in Look;pose proof(Yb3 8(strlit "u256_mul")ltac:(vm_compute;reflexivity)vs pc ls rt Look(set_locals ls(dec_clock b))mid _ Cb Get)as Data.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Get)as(Dom&_&Byte&_).
destruct(Qe0.lreach_seq _ _ _ _ _ Tail)as[(Bad&_)|[Left|(last&_&Right)]];[discriminate Bad| |pose proof(Qca.lreach_sub _ _ _ _ Right)as Bad;cbn in Bad;intuition discriminate].
destruct(Qe0.YGb _ _ _ _ _ _ Left)as(_& ->).
intros ls1 rt1 Enter;refine(wd_row_create input ctxt s0 k out _ bo arr idx w rows j n ls1 rt1 D Out At _ Order Lo Span Live _ U P Enter).
- lazymatch goal with|- withdrawal_complete_tables_layout ?g _ _ _ _=>refine(complete_tables_at_frame_layout mid g bo arr idx w eq_refl _)end.
exact(complete_tables_same_layout bo arr idx w b _ Mem G Dom Byte(complete_tables_at_frame_layout s b _ _ _ _ eq_refl W)).
- unfold Ya,b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QdR9.
Module QdRA.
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
Import QT QU QJ Qab QN.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import Qcmw QbP8 QED Qai QG Qb9 QiN QEC.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qcn1 QbPN Qdo QaM QaIw Qd0 QdR7 QJ.
Import QdR8 SiteTracker QsI Qe0.
Import QdR9 QYg QdLE.
Theorem wd_loop_create input ctxt s0 k out bo arr idx w rows n:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->n<=2^32 ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->forall s t j,reached Yaq out(While withdrawal_guard withdrawal_iteration)s -> (withdrawal_complete_tables_layout)s bo arr idx w ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->j<=n ->lreach(While withdrawal_guard withdrawal_iteration)s withdraw_credit_call t ->wd_caller t.
Proof.
intros D start Out Order Lo Size Cap U P initial t j0 Site0 W0 Rows0 I0 N0 B0 Run.
set(I:=fun x=>reached Yaq out(While withdrawal_guard withdrawal_iteration)x/\ withdrawal_complete_tables_layout x bo arr idx w/\Ya x(strlit "wd")rows/\Ya x(strlit "nwd")(n2w n) /\exists j,Ya x(strlit "i")(n2w j) /\j<=n).
assert(Base:I initial)by(exact(conj Site0(conj W0(conj Rows0(conj N0(ex_intro _ j0(conj I0 B0))))))).
assert(Step:forall x y r flag,I x ->eval x withdrawal_guard=Some(ValWord flag) ->flag<>n2w 0 ->clock x<>0 ->evaluate(withdrawal_iteration,dec_clock x)=(r,y) ->(r=None \/r=Some panSem.Continue) ->I y).
{ intros s mid r flag(Site&W&Rows&Nw&j&Iw&Bound)G Nz Tick Body[->| ->].
2:{ pose proof(YfU withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;contradiction. }
pose proof(Yc8l s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
pose proof(withdrawal_iteration_complete_layout input ctxt s0 k out(dec_clock s)mid bo arr idx w rows j n 0 D Out Here((complete_tables_at_frame_layout)s(dec_clock s)bo arr idx w eq_refl W)Order Lo Size Live Rows Iw U P Body ltac:(lia))as Mid.
assert(L:clock mid<clock s)by(pose proof(evaluate_clock _ _ _ _ Body)as Cl;change(clock mid<=clock s-1)in Cl;lia).
pose proof(YhI(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock s)(n2w j)Iw)as Inc.
pose proof(YhI(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock s)(n2w n)Nw)as Count.
pose proof(YhI(strlit "wd")withdrawal_iteration 0 eq_refl(dec_clock s)rows Rows)as Array.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count,Array.
unfold I;split;[exact(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz Tick Body(or_introl eq_refl)))|].
split;[exact Mid|split;[exact Array|split;[exact Count|exists(j+1);split;[exact Inc|lia]]]]. }
destruct(Ykhw _ _ _ I _ _ Base Step Run)as[(Bad&_)|(s&flag& (Site&W&Rows&Nw&j&Iw&Bound) &G&Nz&Tick&Lex)];[discriminate Bad|].
pose proof(Yc8l s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
exact(wd_iter_create input ctxt s0 k out(dec_clock s)t bo arr idx w rows j n D Out Here(complete_tables_at_frame_layout s(dec_clock s)bo arr idx w eq_refl W)Order Lo Size Live Rows Iw U P Lex).
Qed.
End QdRA.
Module QdRB.
Import Qbg Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Import Parameters.
Import QG QQ QaY QY.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import Qaw QZ QeP.
Import alignment.
Import extra.
Import option.
Import Qcb Qas Qt5.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKL.
Import QRR QXL QXC Qu4 QRu QX5 QX6 Qv0 QXU.
Import QYm.
Import QNq QYB QYO QT4 QtR Qp1 QbY Qac QeV QeP QdO Qab QdK Qe8 Qd5 QaQ QT QU Qcb QlG QQ Qaf Qc4 QJ QN QjP QED Qat QiN QZ Qaa Qas QG QY Qa9 Qai QaT Qr1 Qqh Qtp.
Import HostMemory.
Import Qt5 QNq QYJ QWT Qgo.
Import QUL Q3l.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQr QdRA QdR9 SiteTracker QsI Qe0 Qca Qgo QbPN.
Theorem wd_local_credit input ctxt s0 k u bo arr pl rows n bs cell en s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start Yh8 u ->reached Yh8 u wb s ->Yj s=Yj u ->Ya s(strlit "pl")pl ->YbR u bo arr pl rows n bs cell ->YcB u bs ->lreach wb s withdraw_credit_call en ->wd_caller en.
Proof.
intros D start U P AtCall AtBody Frame Pls CatU LinkU Way.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yaa _ _ _ D).
pose proof(path_mapped _ _ _ _ M AtCall)as Mu.
assert(Tu:0<=clock u)by lia.
destruct(YS9 YeYf Yh8 start u 0 withdrawal_after_block_record M Base U P AtCall Tu)as(b0&out&_&Out&_&CallSite).
pose proof(reached_trans _ _ _ _ _ _ CallSite AtBody)as Site.
pose proof(Yx6 u s bo arr pl rows n bs cell Mu Frame CatU)as CatS.
destruct CatS as((Bs&Low&Plend&Rlow&Rend&Rslot&Nslot) & (idx&O) &InputIndex&hp&directory&parts&records&zones&keybuf&floor&Dir&Views&HeapFloor&FloorRange&BufName&SkEnd&BRegion&CellRegion&BufRegion&SkRegion).
assert(Csx:code s=Yi)by exact(YN _ _(proj1 Mu)_ _ AtBody).
rewrite wb_shape in Way.
destruct(Qe0.lreach_seq _ _ _ _ _ Way)as[(E&_)|[In|(mid&New&Rest)]];[discriminate E|apply Qe0.YGb in In as(Bad&_);discriminate Bad|].
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call s)by(eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Out Site)|rewrite wb_shape;apply seq_left_run]).
assert(Cut0':0<=clock s)by lia.
destruct(Yg0n start s mid 0 bo arr idx M Base Fresh U P Cut0' New O)as(w&suffix&stop&W&Passive).
destruct(Ys3 start s mid 0 M Base Fresh U P Cut0' New)as(base&H&T&G&Dom&Byte&Older).
pose proof W as(mid_heap&a&d&e&Hm&Al&Hi&SkW&J&Cap&Bb&Ts&_&_&_&_&_&_&Bgap&Btend&Lr&Lw&Ls&End&_);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Field:forall off,off<=56 ->Yl mid pl off=Yl s pl off).
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
{ intros off Bound;unfold Yl;apply Older;rewrite Yq by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:Ya mid(strlit "pl")pl)by(unfold Ya;rewrite(Yil _ _ _ _ New);exact Pls).
assert(At:reached wb s wrest mid)by(eapply reached_child;[apply reached_root|rewrite wb_shape;apply seq_right_run;exact New]).
destruct wrest_shape as(e1&e2&Sh& -> & ->);rewrite Sh in At,Rest.
destruct(QsI.lreach_dec _ _ _ _ _ _ _ Rest)as[(E&_)|(cnt&ReadN&Rest1)];[discriminate E|].
pose proof(withdrawal_field_read mid pl 56 n cnt Plm(eq_trans(Field 56 ltac:(lia))Nslot)ReadN)as ->.
destruct(QsI.lreach_dec _ _ _ _ _ _ _ Rest1)as[(E&_)|(ptr&ReadP&Rest2)];[discriminate E|].
lazymatch type of ReadP with eval ?st _=_=>pose proof(withdrawal_field_read st pl 48 rows ptr ltac:(apply Yat;[discriminate|exact Plm]) (eq_trans(Field 48 ltac:(lia))Rslot)ReadP)as ->end.
destruct(QsI.lreach_dec _ _ _ _ _ _ _ Rest2)as[(E&_)|(i&Zv&Rest3)];[discriminate E|].
cbn[eval]in Zv;injection Zv as<-.
match type of Rest3 with lreach _ ?st _ _=>set(b:=st)in*end.
destruct(Qe0.lreach_seq _ _ _ _ _ Rest3)as[(E&_)|[In|(last&_&Later)]];[discriminate E| |pose proof(Qca.lreach_sub _ _ _ _ Later)as Bad;cbn in Bad;intuition discriminate].
assert(BodyLoop:reached wb s(While withdrawal_guard withdrawal_iteration)b).
{ assert(A1:=reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ ReadN eq_refl)).
assert(A2:=reached_child _ _ _ _ _ _ A1(dec_run _ _ _ _ _ _ ReadP eq_refl)).
assert(A3:=reached_child _ _ _ _ _ _ A2(dec_run(strlit "i")One(panLang.Const(n2w 0))_(set_var(strlit "wd")(ValWord rows)(set_var(strlit "nwd")(ValWord n)mid)) (ValWord(n2w 0))eq_refl eq_refl)).
eapply reached_child;[exact A3|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _ Site BodyLoop)as Here.
pose proof(YCq mid b _ _ _ _ eq_refl W)as Wb.
assert(Nlim:w2n n<=2^32)by(change(w2n mid_heap<=2952790016)in Hi;change(w2n n<=4294967296);rewrite Eq in Rend;lia).
assert(Nw:Ya b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply YaS|apply Yat;[discriminate|]]).
assert(Rw:Ya b(strlit "wd")rows)by(unfold b;apply Yat;[discriminate|apply YaS]).
assert(Order:w2n(w_bs w)<=w2n bo)by(exact(Ye6w input ctxt s0 k out _ b bo arr idx w D Out Here Wb)).
assert(Src:sourceBase<=w2n bs)by(lia).
assert(LinkM:YixC b w).
{ apply(Yov mid b(w_bs w)eq_refl);rewrite<-Eq.
apply(YixM s mid bs base mid_heap ltac:(lia)ltac:(rewrite Eq,Ts;lia)H Hm ltac:(rewrite Ts;lia)Dom Byte(fun a L E=>Older a ltac:(lia)ltac:(lia)));exact(Yov u s bs Frame LinkU). }
exact(wd_loop_create input ctxt s0 k out bo arr idx w rows(w2n n)D Out Order Rlow ltac:(rewrite Eq in Rend;exact Rend)Nlim U P b en 0 Here(conj Wb LinkM)Rw ltac:(unfold b;apply YaS)Nw ltac:(lia)In).
Qed.
End QdRB.
Module QdRC.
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
Import Parameters.
Import QdH.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagY.
Import ast.
Import QagZ QaQ Qaga Qagb Qagc Qah3.
Import Qah4 QcrP QcrR QcrI QcrO QcrL.
Import QcrS QcrH QcrG.
Import SiteTracker QJ Qah3 Qah4.
Import QcT Qav QTR QdQr QbPN.
Local Abbreviation enc:=(Yh guestFn_process_withdrawals).
Local Abbreviation bl:=(Yh guestFn_create_ether).
Definition Ykz2(p:prog 64):bool:=match p with|DecCall a _ f[Var Local k] (Seq(panLang.Call _ g _) (DecCall j _ h _ _))=>bool_decide(a=strlit "a" /\ f=strlit "get_account" /\ k=strlit "addr" /\ g=strlit "acct_copy" /\ j=strlit "nb" /\ h=strlit "u256_add") |_=>false end.
Definition Ykz3(f:funname):=bool_decide(f=strlit "create_ether").
Definition Ykz4(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>Ykz3 f|_=>false end.
Definition Ykz5 f:=below_inc f.
Example wc_checks:forallb(Yrq Ykz2 Ykz3)(functions guestAst)=true/\ forallb(YaD(Yiw Ykz2(fun _=>false))(fun _=>true))(functions guestAst)=true/\ excludes_site(Yiw Ykz2(fun _=>false))(fun _=>true)enc=true/\ forallb(YaD Ykz4 Ykz5)(functions guestAst)=true/\ forallb(YaD(fun _=>false)Ykz5)(functions guestAst)=true/\ excludes_site(fun _=>false)Ykz5 enc=true/\ List.filter Ykz4(Qca.subs enc)=[withdraw_credit_call].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ykz6 {F}(s t:state 64 F):code s=Yi ->reached enc s bl t ->exists u ls rt,lreach enc s withdraw_credit_call u/\ QJ.entry_call u(strlit "create_ether")[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]bl ls rt/\t=set_locals ls(dec_clock u).
Proof.
intros C At;destruct wc_checks as(D&P&Top&T&Fm&H&Only).
destruct(Ygm Ykz2(fun _=>false)Ykz3 D P enc s t bl C Top eq_refl At eq_refl)as(p&u&Path&_& [Bad|(f&args&ls&rt&N&Here&En&E)]);[discriminate Bad|].
unfold Ykz3 in N;apply bool_decide_spec in N;subst f.
assert(Mk:Ykz4 p=true)by(destruct p;try contradiction;destruct Here as(-> &_);reflexivity).
pose proof(YMt Ykz4 Ykz5 enc s p u T Fm H C Path Mk)as Lex.
assert(I:List.In p(List.filter Ykz4(Qca.subs enc)))by(apply List.filter_In;split;[exact(Qca.lreach_sub _ _ _ _ Lex)|exact Mk]).
rewrite Only in I;destruct I as[<-|[]];destruct Here as(_& <-).
exists u,ls,rt;auto.
Qed.
End QdRC.
Module QdRD.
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
Import Qds QeC Qhc Qfo QmY Qkw QmX QjS QWI Qf1 QJ QQ QN QT QbT.
Open Scope N_scope.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Definition wd_clear:=[(strlit "destroy_storage",Ykgm)].
Definition wd_cost P(p:prog 64):option N:=option_map QeC.rc(Qfo.cost(QeC.known(YbL P)sharp_rows)Yea 40 p[]).
Definition wd_credit_quote:=wd_cost wd_clear credit_body.
Definition wd_credit_price:N:=186512071819953123387.
Example wd_credit_check:wd_cost wd_clear credit_body=Some wd_credit_price.
Proof. vm_compute;reflexivity. Qed.
Lemma wd_cost_sound {F} root(start:state 64 F)P p n:List.Forall(YaW root start)P ->wd_cost P p=Some n ->YbZ root start p n.
Proof.
intros G Q;unfold wd_cost in Q;destruct(Qfo.cost _ _ _ _ _)as[o|]eqn:C;[injection Q as<-|discriminate Q].
exact(Qfo.YakE root start YoX Yea YHQ Ykdq sharp_rows _ 40 _ o(YSl F) (YDH _ _ _ G)C).
Qed.
Local Opaque wd_cost.
Lemma wd_create {F}(s:state 64 F):mapped s ->cheap_destroys credit_body s ->Ybq s credit_body wd_credit_price.
Proof.
intros M D.
assert(G:List.Forall(YaW credit_body s)wd_clear).
{ constructor;[|constructor].
intros ps p sh Lookup.
assert(E:FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(Yh guestFn_destroy_storage,One)))by(vm_compute;reflexivity).
cbn[fst]in Lookup;rewrite E in Lookup;injection Lookup as<- <- <-.
intros u r t k At _;exact(D u At r t k). }
intros r t k;exact(wd_cost_sound credit_body s wd_clear credit_body wd_credit_price G wd_credit_check s r t k(reached_root _ _)M).
Qed.
End QdRD.
Module QdRE.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QU.
Import Parameters.
Import QG.
Import SourceSemantics.
Import lemmas.
Import QeP.
Import alignment.
Import extra.
Import option.
Import Qcb Qas Qt5.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKL.
Import QXL.
Import QX6 SiteTracker QdEe.
Import QYm.
Import QNq QYB QYO QT4 QtR Qp1 QbY QaI QeV QeP QdO Qab QdK Qe8 Qd5 QaQ QT QU Qcb QlG QJ QN QED Qat QiN Qas QG Qa9 Qai QaT Qr1 Qqh Qtp.
Import HostMemory.
Import Qt5 QNq QYJ Qgo.
Import QUL Q3l.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdGB QdEf Qhv QdQr Q7s QdQu QcJ Qp1 QdFz Qaq QeN QdF0.
Local Opaque evaluate.
Import Qcb.
Theorem Ykz7 input ctxt s0 k high u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start high ->YB QG.entry_call start high ->YbI start high ->Yfe start(high+1) ->reached QG.entry_call start wb u ->high+1<=clock u ->exists bo arr pl rows n bs cell,Ya u(strlit "pl")pl/\YbR u bo arr pl rows n bs cell/\YcB u bs.
Proof.
intros D start U0 P0 Seeds Txs At Cut.
destruct withdraw_once as(Once&Lex&Mark&Shape).
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yi)as C.
destruct(YkBi start u _ _ _ Once Lex Mark C At)as(bb&caller&args&ls&rt&Rb&R&Site&Enter& ->).
rewrite Shape in R,Site.
change(high+1<=clock caller-1)in Cut.
destruct(Yk7Y bb(strlit "process_withdrawals")Yh8 caller args eq_refl R Site)as(z1&v1&h&t0&E1&V&E2&E3&Lh&Lt&R1).
pose proof(Yas _ _ _ _(Y8 _ _ _ _ R1))as T5.
destruct(Yk5a input ctxt s0 k high bb z1 v1 h t0 D U0 P0 Seeds Rb E1 E2 E3 Lh Lt ltac:(lia))as(bo&arr&pl&rows&n&bs&cell&nib&Pl&Bs&Cat&Ch&Done).
destruct(Yk5i input ctxt s0 k high bb t0 bo arr pl rows n bs cell nib D U0 P0 Txs Done(strlit "process_withdrawals")Yh8 caller args(proj1(proj2 block_walks))R1 Site ltac:(lia))as(Rs&Ms&Pls&Nu&Cs).
pose proof(proj1(proj1(proj1 Cs)))as Cu.
pose proof(proj1(proj2(proj2(proj1(proj1 Cs)))))as Link.
exists bo,arr,pl,rows,n,bs,cell.
split;[|split;[exact(Yx6 caller(set_locals ls(dec_clock caller))bo arr pl rows n bs cell Ms eq_refl Cu)|exact(Yov caller(set_locals ls(dec_clock caller))bs eq_refl Link)]].
unfold YJ in Site;cbn in Site;destruct Site as(_& <-).
destruct Enter as(vs&Args&Look&Tick).
change(extra.OPT_MMAP(eval caller)[Var Local(strlit "pl")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Pls;rewrite Pls in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "process_withdrawals")=Some([(strlit "pl",One)],(wb,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-;reflexivity|discriminate Look].
Qed.
End QdRE.
Module QdRF.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ Qfk Qem Qgc QeN Qfl Qso Qwq QsZ QMv QWd QPV.
Open Scope N_scope.
Import QcJ QdJE.
Local Opaque inner_limit YgN evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YF4 YtJ Yid.
Import QdQv QdQw QdQu Q7s Q3l QdQr Qav.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQy Qab QbT QQ.
Import QdRB QdRC QdRE QdGB QdFz QdF0 QUL Qac SiteTracker.
Import Qf1 Qav QcK.
Definition Ykz8(f:mlstring):bool:=negb(named(List.map strlit["clear_account_preserving_balance";"create_ether";"create_finish";"depth0_prepare";"destroy_account";"destroy_storage";"finish_child";"frame_prologue";"frame_start";"generic_call";"generic_create";"increment_nonce";"modify_state_commit";"move_ether";"op_call";"op_callcode";"op_create";"op_create2";"op_delegatecall";"op_dispatch";"op_selfdestruct";"op_staticcall";"process_create_message";"process_message";"process_message_call";"run_frames";"set_account_balance";"set_code";"set_delegation";"start_child"])f).
Import FrameIterationWork QWI QRM.
Definition Ykz9:=[strlit "process_transaction";strlit "process_unchecked_system_transaction";strlit "process_withdrawals"].
Example top_paths:forallb(YqG Ykz9 YiV Ykz8)(functions guestAst)=true/\ excludes_site YiV Ykz8 QG.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Definition YkzA(start e:S):=exists h,reached QG.entry_call start YR h/\reached YR h clear_storage e.
Definition outside_price(start:S)p(s:S):=forall e,reached p s clear_storage e ->YkzA start e \/QbT.Ybq e YEn Ykgm.
Definition outside_body(start:S)p:=forall s,reached QG.entry_call start p s ->outside_price start p s.
Definition YkzB(start:S):=outside_price start QG.entry_call start.
Theorem YkzC start:mapped start ->outside_body start(Yh guestFn_process_transaction) ->outside_body start(Yh guestFn_process_unchecked_system_transaction) -> (forall s,reached QG.entry_call start wb s ->cheap_destroys wb s) ->YkzB start.
Proof.
intros M Tx Sys Wd e Path.
destruct(YmO Ykz9 YiV Ykz8(proj1 top_paths)_ _ _ _(proj1 M) (proj2 top_paths)Path ltac:(vm_compute;reflexivity))as(f&q&x&args&b&ls&rt&N&Ac&Here&En&Inside).
pose proof(path_mapped _ _ _ _ M Ac)as Mx.
pose proof(QcK.Ybz _ _ _ _ _ _ _ _ _ Ac Here En)as Body.
unfold Ykz9,named in N;cbn[existsb]in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|[N|[N|N]]];[ | | |discriminate];apply bool_decide_spec in N;subst f.
- pose proof(QdF0.YXr x _ args b ls rt(Yh guestFn_process_transaction)Mx En ltac:(vm_compute;do 2 eexists;reflexivity))as E;subst b.
exact(Tx _ Body e Inside).
- pose proof(QdF0.YXr x _ args b ls rt(Yh guestFn_process_unchecked_system_transaction)Mx En ltac:(vm_compute;do 2 eexists;reflexivity))as E;subst b.
exact(Sys _ Body e Inside).
- pose proof(QdF0.YXr x _ args b ls rt(Yh guestFn_process_withdrawals)Mx En ltac:(vm_compute;do 2 eexists;reflexivity))as E;subst b.
right;exact(Wd _ Body e Inside).
Qed.
End QdRF.
Module QdRG.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qaw Qcy Qb6 Qfk Qem QbL Qgc QeN Qcl Qcn Qfl QrC Quc QMv QWd.
Open Scope N_scope.
Import QcJ QbL.
Local Opaque inner_limit YgN evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YF4 YtJ Yid.
Import QdQv QdQw QdQu Q7s Q3l QdQr Qav Qaf.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQy Qab QQ.
Import QdRB QdRC QdRE QdGB QdFz QdF0 QUL Qcb Qgo Qac SiteTracker Qp1 Qaq.
Import Qf1 Qav QcK QcR Qej.
Definition YkzD:=[strlit "create_ether"].
Definition YkzE(f:mlstring):bool:=named(List.map strlit["_decode_step";"_decode_witness_node";"_decode_witness_node_body";"_decode_witness_node_mpt";"_resolve_step";"_rlp_validate_items_body";"add_balance_change";"add_code_change";"add_nonce_change";"add_storage_write";"alloc";"bal_ensure_account";"bal_list_remove_idx";"bal_remove_change";"bswap64";"compact_to_nibbles";"create_ether";"decode_account_from_leaf";"decode_witness_to_mpt";"get_code";"get_pre_tx_account";"get_pre_tx_storage";"heap_mark";"heap_release";"htab_del";"htab_find_leaf";"htab_first_diff";"htab_get";"htab_grow";"htab_item";"htab_new";"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";"htab_union_into";"idx_start_account";"idx_start_storage";"incorporate_tx_into_block";"keccak256";"keccak_absorb_block";"keccak_f1600";"key_to_nibbles";"lst_new";"lst_push";"lst_upsert_idx";"memcpy";"memeq";"memzero";"merge_tx_into_block";"mpt_fail";"mul64x64";"node_new_branch";"node_new_ext";"node_new_hashed";"node_new_leaf";"nodedb_lookup";"process_withdrawals";"record_pre_state_read";"remove_storage_write";"rlp_decode_fully";"rlp_fail";"rlp_item";"rlp_item_header";"rlp_item_total";"rlp_item_total_unchecked";"rlp_list_count";"rlp_list_to_slices";"rlp_read_length";"rlp_validate_items";"scratch_alloc";"scratch_mark";"scratch_release";"sk_make";"st_le32";"st_le64";"state_fresh_tx";"stor_lookup";"trap_with";"trie_lookup";"trie_walk";"u256_eq";"u256_from_be";"u256_mul";"update_builder_from_tx";"ws_account_leaf";"ws_get_account_optional";"ws_get_code";"ws_get_storage";"ws_storage_root_of";"ws_storage_trie"])f.
Example wd_paths:forallb(YqG YkzD YiV YkzE)(functions guestAst)=true/\ excludes_site YiV YkzE wb=true.
Proof. vm_compute;split;reflexivity. Qed.
Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
Theorem YkzF:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)wb sys ->cheap_destroys wb sys).
Proof.
refine(Ya8 _ _ _(Yab _ _(Yab _ _ Ye5 Ycn)(Yab _ _(Yi9 2 _ Ycn)(Yi9 2 _ Yei)))).
intros input ctxt s0 k((D&Un) &Facts&Meter&Runs&_)sys Root.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock(k+2)s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
assert(Seeds:YbI(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
pose proof(Yg3 2 _ _ _ _ Root)as R.
pose proof(YN _ _(proj1 M)_ _ R)as C.
destruct(Ykz7 input ctxt s0(k+2) (0+1)_ D U1 P1 Seeds Txs R(N.le_add_l _ _))as(bo&arr&pl&rows&n&bs&cell&Pl&Prior&Link).
unfold Yef in Un;cbv zeta in Un;destruct Un as(M0&Sites0&_).
destruct(Yfa(set_clock k s0)M0 B(Yfb _(proj1 M0)Sites0))as(U0&P0).
destruct withdraw_once as(Once&Lex&Mark&Shape).
destruct(YkBi _ sys _ _ _ Once Lex Mark(proj1 M0)Root)as(bb&caller&args&ls&rt&Rb&At&Site&Enter&Eq).
rewrite Shape in At,Site.
assert(Rs:reached QG.entry_call(set_clock k s0)Yh8 caller)by exact(reached_trans _ _ _ _ _ _ Rb(Y8 _ _ _ _ At)).
assert(Body:reached Yh8 caller wb sys).
{ rewrite Eq;unfold YJ in Site;cbn in Site;destruct Site as(_& <-);eapply reached_child;[apply reached_root|econstructor;exact Enter]. }
assert(Frame:Yj sys=Yj caller)by(rewrite Eq;reflexivity).
assert(Ms:mapped(Ycw 2 sys))by exact(path_mapped _ _ _ _ M R).
assert(Back:Yj caller=Yj(Ycw 2 sys))by exact(eq_sym Frame).
refine(cheap_through YkzD YkzE wb sys(proj1 wd_paths)(proj2 wd_paths)C _).
intros f q x args1 b ls1 rt1 N Ac Here En.
unfold YkzD,named in N;cbn[existsb]in N;rewrite Bool.orb_false_r in N;apply bool_decide_spec in N;subst f.
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Root Ac))as Mx.
pose proof(QdF0.YXr x _ args1 b ls1 rt1(Yh guestFn_create_ether)Mx En ltac:(vm_compute;do 2 eexists;reflexivity))as Ebody;subst b.
pose proof(QcK.Ybz _ _ _ _ _ _ _ _ _ Ac Here En)as Path.
set(st:=set_locals ls1(dec_clock x))in*.
destruct(Ykz6 sys st C Path)as(en&locals&ret&L&Ent&Esite).
pose proof(wd_local_credit input ctxt s0 k caller bo arr pl rows n bs cell en sys D U0 P0 Rs Body Frame Pl(Yx6 _ _ _ _ _ _ _ _ _ Ms Back Prior) (Yov _ _ _ Back Link)L locals ret Ent)as Cheap.
rewrite Esite;exact Cheap.
Qed.
End Facts.
End QdRG.
Module QdRH.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QJ QY Qfk Qem Qgc QeN Qcl Qcn Qfl Qso Qwq QsZ QMv QWd QPV.
Open Scope N_scope.
Import QcJ QdJE.
Local Opaque inner_limit YgN evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YF4 YtJ Yid.
Import QdQv QdQw QdQu Q7s Q3l QdQr.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQy Qab.
Import QdRB QdRC QdRE QdGB QdFz QdF0 QUL SiteTracker.
Import Qf1 QcK QcR Qej.
Import FrameIterationWork Qa3 QWI QdRF QdRG.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation driver:=(Yh guestFn_run_frames).
Import words.
Local Abbreviation stop:=(panLang.Return(Const(n2w 0))).
Lemma Yb4F(start s:S)p u:reached QG.entry_call start driver s ->reached driver s p u ->p=driver \/p=Seq Yce stop \/p=Yce \/p=stop \/exists h,reached QG.entry_call start YR h/\reached YR h p u.
Proof.
intros Root Path;induction Path as[|q t p u Before IH Child];[now left|].
destruct IH as[->|[->|[->|[->|(h&At&Way)]]]].
- change(child_run(Dec(strlit "go")One(Const(n2w 1)) (Seq Yce stop))t p u)in Child.
inversion Child;subst;right;left;reflexivity.
- inversion Child;subst;[right;right;left|right;right;right;left];reflexivity.
- unfold Yce in Child;inversion Child;subst.
+right;right;right;right;exists(dec_clock t);split;[exact(reached_trans _ _ _ _ _ _ Root(reached_child _ _ _ _ _ _ Before Child))|apply reached_root].
+right;right;left;reflexivity.
- inversion Child.
- right;right;right;right;exists h;exact(conj At(reached_child _ _ _ _ _ _ Way Child)).
Qed.
Lemma outside_driver start:outside_body start driver.
Proof.
intros s Root e Way;left;destruct(Yb4F start s _ _ Root Way)as[E|[E|[E|[E|J]]]];try discriminate E;exact J.
Qed.
Theorem YkzG:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)(Yh guestFn_process_transaction)) ->covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)(Yh guestFn_process_unchecked_system_transaction)) ->covered_starts(fun _ _ s0 k=>YkzB(set_clock k s0)).
Proof.
intros Tx Sys;refine(Ya8 _ _ _(Yab _ _ Ycn(Yab _ _ Tx(Yab _ _ Sys(YkzF Ycn Yei))))).
intros input ctxt s0 k((M&_) &T&S0&W);exact(YkzC _ M T S0 W).
Qed.
End QdRH.
Module QdRI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import QT QN QdI Qhw Qab.
Import lemmas.
Import SourceSemantics.
Import QT QN QkO QbX QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import Qhw.
Import Base.
Import Parameters.
Import panSem.
Import QiZ Qhw QT Qav QaW QcT QaH Qab Qaq QJ Qdk Qck QN QG.
Import QdI QcHg QaX.
Import panLang.
Open Scope N_scope.
Local Abbreviation YfO:= (Yh guestFn_frame_start).
Local Definition startup_name(f:funname) :=bool_decide(f=strlit "frame_start").
Local Definition startup_body_mark(p:prog 64) :=match p with Dec k _ _(Dec d _ _(Seq(Call _ f _)_)) =>bool_decide(k=strlit "err")&&bool_decide(d=strlit "done")&&bool_decide(f=strlit "frame_prologue") |_=>false end.
Local Definition startup_call_mark p:=Yb6T(strlit "frame_start")p.
Local Definition startup_tail_mark p:=Yb6W p||Yhpd p.
Local Example startup_origins_checked:YBi startup_body_mark Ymx startup_name/\ YBi startup_call_mark startup_tail_mark Ymx/\ excludes_site(Yiw startup_body_mark Ymx)(fun _=>true)QG.entry_call=true/\ excludes_site(Yiw startup_call_mark startup_tail_mark)(fun _=>true)QG.entry_call=true/\ startup_body_mark QG.entry_call=false/\startup_call_mark QG.entry_call=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Definition invokes_startup(p:prog 64) :=match p with Call _ f _|DecCall _ _ f _ _=>startup_name f|_=>false end.
Local Example only_startup_call:List.forallb startup_call_mark(Ye1 invokes_startup QG.entry_call)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example startup_body_checked:startup_body_mark YfO=true.
Proof. reflexivity. Qed.
Local Lemma child_start_tail_exact p:Yhpd p=true ->p=Qhw.Y0R.
Proof.
unfold Yhpd;intro Mark.
repeat match type of Mark with context[match ?q with _=>_ end]=>destruct q;try discriminate Mark end.
apply andb_true_iff in Mark as(Call&Zero).
apply Yb6X in Call;apply bool_decide_spec in Zero.
subst;reflexivity.
Qed.
Local Definition prologue_name(f:funname) :=bool_decide(f=strlit "frame_prologue").
Local Definition prologue_mark(p:prog 64) :=match p with Seq _(Dec k _ _(Seq(If _(Dec v _ _ _)_)_)) =>bool_decide(k=strlit "msg")&&bool_decide(v=strlit "v") |_=>false end.
Local Definition invokes_prologue(p:prog 64) :=match p with Call _ f _|DecCall _ _ f _ _=>prologue_name f|_=>false end.
Local Definition prologue_call:prog 64:=match YfO with Dec _ _ _(Dec _ _ _(Seq c _))=>c|_=>panLang.Skip end.
Local Example prologue_origins_checked:YBi prologue_mark Ymx prologue_name/\ excludes_site(Yiw prologue_mark Ymx)(fun _=>true)QG.entry_call=true/\ prologue_mark QG.entry_call=false/\prologue_mark prologue=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example only_prologue_call:Ye1 invokes_prologue QG.entry_call=[prologue_call].
Proof. vm_compute;reflexivity. Qed.
Local Example prologue_route_checked:unique_route[declaration_tail;declaration_tail;seq_first]invokes_prologue YfO prologue_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yi evaluate.
Theorem YkzH {F}(start entry:state 64 F):code start=Yi ->reached QG.entry_call start YfO entry ->exists caller,Yj entry=Yj caller/\clock entry+1<=clock caller/\ (reached QG.entry_call start Ycj caller \/ (reached QG.entry_call start Qhw.Y0R caller/\reached Qhw.Y0R caller YfO entry)).
Proof.
intros Code Visit.
destruct startup_origins_checked as((D0&P0) & (D1&P1) &E0&E1&Off0&Off1).
destruct(Ygm _ _ _ D0 P0 _ _ _ _ Code E0 Off0 Visit startup_body_checked)as(p&s&At&Edge& [Impossible|(f&args&ls&rt&Name&Call&Enter& ->)]); [discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
assert(Tick:clock(set_locals ls(dec_clock s))+1<=clock s).
{ destruct Enter as(vs&_&_&Nz);change(clock s-1+1<=clock s);lia. }
assert(Mark:invokes_startup p=true).
{ destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[->_];reflexivity. }
pose proof(Yc7 invokes_startup _ _ _ _ Code At Mark)as Member.
pose proof(proj1(List.forallb_forall _ _)only_startup_call _ Member)as Exact.
apply Yb6X in Exact.
change(p=start_call)in Exact;subst p.
destruct(Ygm _ _ _ D1 P1 _ _ _ _ Code E1 Off1 At eq_refl)as(parent&pre&Path&InTail& [Tail|(g&a&l&r&Bad&_)]);[|discriminate Bad].
unfold startup_tail_mark in Tail;apply orb_true_iff in Tail as[Root|Child].
- apply Yb6a in Root;subst parent.
exists s;split;[reflexivity|split;[exact Tick|left]].
change(child_run(Seq start_call Yqq)pre start_call s)in InTail.
inversion InTail;subst;exact Path.
- apply child_start_tail_exact in Child;subst parent.
exists s;split;[reflexivity|split;[exact Tick|right]].
unfold Qhw.Y0R in InTail.
inversion InTail;subst;split;[exact Path|].
eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact Edge].
Qed.
Import Qbw.
Theorem YkzI {F}(start en:state 64 F):code start=Yi ->reached QG.entry_call start prologue en ->exists entry,reached QG.entry_call start YfO entry/\ Yj en=Yj entry/\clock en+1<=clock entry/\reached YfO entry prologue en.
Proof.
intros Code Visit.
destruct prologue_origins_checked as((D0&P0) &E0&Off0&Mk).
destruct(Ygm _ _ _ D0 P0 _ _ _ _ Code E0 Off0 Visit Mk)as(p&s&At&Edge& [Impossible|(f&args&ls&rt&Name&Call&Enter& ->)]);[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
assert(Mark:invokes_prologue p=true).
{ destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[->_];reflexivity. }
pose proof(Yc7 invokes_prologue _ _ _ _ Code At Mark)as Member.
rewrite only_prologue_call in Member;destruct Member as[<-|[]].
destruct(YeX _ _ _ _ _ _ prologue_route_checked Code At)as(entry&Origin&Follow).
assert(Same:Yj s=Yj entry/\clock s=clock entry).
{ destruct Follow as(b1&u1&B1&R1&b2&u2&B2&R2&b3&u3&B3&R3&_& <-).
cbn in B1;injection B1 as<-;cbn in B2;injection B2 as<-;cbn in B3;injection B3 as<-.
cbn[Yh guestFn_frame_start body]in R1.
inversion R1;subst;clear R1;inversion R2;subst;clear R2;inversion R3;subst;split;reflexivity. }
destruct Enter as(vs&_&_&Nz).
exists entry;split;[exact Origin|split;[exact(proj1 Same)|]].
split;[rewrite<-(proj2 Same);change(clock s-1+1<=clock s);lia|].
exact(reached_child _ _ _ _ _ _(YdD _ _ _ _ _ Follow)Edge).
Qed.
End QdRI.
Module QdRJ.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qfk Qem Qgc QeN Qfl Qso Qwq QsZ QMv QWd QPV.
Open Scope N_scope.
Import QcJ QdJE.
Local Opaque inner_limit YgN evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YF4 YtJ Yid.
Import QdQv QdQw QdQu Q7s Q3l QdQr Qav.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQy Qab QQ.
Import QdRB QdRC QdRE QdGB QdFz QdF0 QUL Qac SiteTracker.
Import Qf1 Qav QcK.
Import FrameIterationWork Qa3 QWI QdRF QdRG.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation driver:=(Yh guestFn_run_frames).
Import words.
Local Abbreviation stop:=(panLang.Return(Const(n2w 0))).
Import Qhw QdRH.
Definition YkzJ(p:prog 64):bool:=match p with|Seq(panLang.Call(Some(None,None))f[])(panLang.Return(Const _))=>bool_decide(f=strlit "frame_start")|_=>false end.
Definition before_child(f:mlstring):bool:=negb(named(List.map strlit["generic_call";"generic_create";"op_call";"op_callcode";"op_create";"op_create2";"op_delegatecall";"op_dispatch";"op_staticcall";"start_child"])f).
Example child_paths:forallb(YqG[strlit "run_frames"]YkzJ before_child)(functions guestAst)=true/\ excludes_site YkzJ before_child QG.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma child_price(start s:S):mapped start ->reached QG.entry_call start Y0R s ->outside_price start Y0R s.
Proof.
intros M R e At.
destruct(YmO _ _ _(proj1 child_paths)_ _ _ _(proj1 M) (proj2 child_paths)R ltac:(vm_compute;reflexivity))as(f&q&x&args&b&ls&rt&N&Ac&Here&En&Inside).
unfold named in N;cbn[existsb]in N;rewrite Bool.orb_false_r in N;apply bool_decide_spec in N;subst f.
pose proof(QdF0.YXr x _ args b ls rt driver(path_mapped _ _ _ _ M Ac)En ltac:(vm_compute;do 2 eexists;reflexivity))as B;subst b.
exact(outside_driver start _(QcK.Ybz _ _ _ _ _ _ _ _ _ Ac Here En)e(reached_trans _ _ _ _ _ _ Inside At)).
Qed.
End QdRJ.
Module QdRK.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qfk Qem Qgc QeN Qfl Qso Qwq QsZ QMv QWd QPV.
Open Scope N_scope.
Import QcJ QdJE.
Local Opaque inner_limit YgN evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YF4 YtJ Yid.
Import QdQv QdQw QdQu Q7s Q3l QdQr Qav.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQy Qab QQ.
Import QdRB QdRC QdRE QdGB QdFz QdF0 QUL Qac SiteTracker Qaq.
Import Qf1 Qav QcK.
Import FrameIterationWork Qa3 QWI QdRF QdRG.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import finite_map.
Import QbF8 Qca QdRH.
Definition harmless f:=Ykz8 f&&negb(named(List.map strlit["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"main";"process_checked_system_transaction";"process_general_purpose_requests";"process_transaction";"process_unchecked_system_transaction";"process_withdrawals";"run_attempt";"verify_stateless_new_payload"])f).
Lemma YkzK:forallb(YaD YiV harmless)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition routes p names:=forallb(fun q=>negb(YiV q))(Qca.subs p) &&forallb(fun f=>harmless f||named names f)(Qca.callees p).
Local Opaque harmless YiV.
Definition route_price(start:S)p(s:S)f:=forall q x args b ls rt,lreach p s q x ->YJ q f args ->QJ.entry_call x f args b ls rt ->outside_price start b(set_locals ls(dec_clock x)).
Lemma destroy_matches:YiV clear_storage=true.
Proof. vm_compute;reflexivity. Qed.
Theorem outside_routes start p s names:mapped s ->routes p names=true -> (forall f,named names f=true ->route_price start p s f) ->outside_price start p s.
Proof.
intros M R K e Visit;unfold routes in R;apply andb_true_iff in R as[No Calls].
destruct(YfVk _ _ _ _ Visit)as[L|(q&x&f&args&b&ls&rt&L&H&E&Rest)].
- pose proof(proj1(forallb_forall _ _)No _(lreach_sub _ _ _ _ L))as X;cbn beta in X;rewrite destroy_matches in X;discriminate.
- pose proof(proj1(forallb_forall _ _)Calls _(YK4 _ _ _ _(lreach_sub _ _ _ _ L)H))as X.
apply orb_true_iff in X as[A|N];[|exact(K f N q x args b ls rt L H E e Rest)].
pose proof(Ydb _ _ _ _(proj1 M)L)as C.
pose proof(YeI _ _ YkzK x f args b ls rt C E A)as Ex.
pose proof(YaR _ _ YkzK b(set_locals ls(dec_clock x))_ _ C Ex Rest)as Z.
rewrite destroy_matches in Z;discriminate.
Qed.
Definition outside_writer start p f:=forall s,reached QG.entry_call start p s ->route_price start p s f.
Lemma delegate_body start p s f b:mapped start ->reached QG.entry_call start p s -> (exists ps sh,FLOOKUP Yi f=Some(ps,(b,sh))) ->outside_body start b ->route_price start p s f.
Proof.
intros M R D K q x args bd ls rt L H E.
pose proof(reached_trans _ _ _ _ _ _ R(Y8 _ _ _ _ L))as A.
pose proof(QdF0.YXr x f args bd ls rt b(path_mapped _ _ _ _ M A)E D)as X;subst bd.
exact(K _(QcK.Ybz _ _ _ _ _ _ _ _ _ A H E)).
Qed.
Lemma route_depth0_prepare start:mapped start ->outside_body start(Yh guestFn_set_delegation) ->outside_body start(Yh guestFn_depth0_prepare).
Proof.
intros M H0 s R.
refine(outside_routes start(Yh guestFn_depth0_prepare)s[strlit "set_delegation"] (path_mapped _ _ _ _ M R)ltac:(vm_compute;reflexivity)_).
intros f N;unfold named in N;cbn[existsb]in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|N];[ |discriminate];apply bool_decide_spec in N;subst f.
- exact(delegate_body _ _ _(strlit "set_delegation") (Yh guestFn_set_delegation)M R ltac:(vm_compute;do 2 eexists;reflexivity)H0).
Qed.
Lemma route_frame_prologue start:mapped start ->outside_writer start(Yh guestFn_frame_prologue)(strlit "move_ether") ->outside_body start(Yh guestFn_frame_prologue).
Proof.
intros M H0 s R.
refine(outside_routes start(Yh guestFn_frame_prologue)s[strlit "move_ether"] (path_mapped _ _ _ _ M R)ltac:(vm_compute;reflexivity)_).
intros f N;unfold named in N;cbn[existsb]in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|N];[ |discriminate];apply bool_decide_spec in N;subst f.
- exact(H0 s R).
Qed.
Lemma route_frame_start start:mapped start ->outside_body start(Yh guestFn_frame_prologue) ->outside_body start(Yh guestFn_frame_start).
Proof.
intros M H0 s R.
refine(outside_routes start(Yh guestFn_frame_start)s[strlit "frame_prologue"] (path_mapped _ _ _ _ M R)ltac:(vm_compute;reflexivity)_).
intros f N;unfold named in N;cbn[existsb]in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|N];[ |discriminate];apply bool_decide_spec in N;subst f.
- exact(delegate_body _ _ _(strlit "frame_prologue") (Yh guestFn_frame_prologue)M R ltac:(vm_compute;do 2 eexists;reflexivity)H0).
Qed.
Lemma route_process_message start:mapped start ->outside_body start(Yh guestFn_frame_start) ->outside_body start(Yh guestFn_depth0_prepare) ->outside_body start(Yh guestFn_process_message).
Proof.
intros M H1 H2 s R.
refine(outside_routes start(Yh guestFn_process_message)s[strlit "run_frames";strlit "frame_start";strlit "depth0_prepare"] (path_mapped _ _ _ _ M R)ltac:(vm_compute;reflexivity)_).
intros f N;unfold named in N;cbn[existsb]in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|[N|[N|N]]];[ | | |discriminate];apply bool_decide_spec in N;subst f.
- exact(delegate_body _ _ _(strlit "run_frames") (Yh guestFn_run_frames)M R ltac:(vm_compute;do 2 eexists;reflexivity) (outside_driver start)).
- exact(delegate_body _ _ _(strlit "frame_start") (Yh guestFn_frame_start)M R ltac:(vm_compute;do 2 eexists;reflexivity)H1).
- exact(delegate_body _ _ _(strlit "depth0_prepare") (Yh guestFn_depth0_prepare)M R ltac:(vm_compute;do 2 eexists;reflexivity)H2).
Qed.
Lemma route_process_create_message start:mapped start ->outside_writer start(Yh guestFn_process_create_message)(strlit "create_finish") ->outside_body start(Yh guestFn_process_message) ->outside_writer start(Yh guestFn_process_create_message)(strlit "increment_nonce") ->outside_writer start(Yh guestFn_process_create_message)(strlit "destroy_storage") ->outside_body start(Yh guestFn_process_create_message).
Proof.
intros M H0 H1 H2 H3 s R.
refine(outside_routes start(Yh guestFn_process_create_message)s[strlit "create_finish";strlit "process_message";strlit "increment_nonce";strlit "destroy_storage"] (path_mapped _ _ _ _ M R)ltac:(vm_compute;reflexivity)_).
intros f N;unfold named in N;cbn[existsb]in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|[N|[N|[N|N]]]];[ | | | |discriminate];apply bool_decide_spec in N;subst f.
- exact(H0 s R).
- exact(delegate_body _ _ _(strlit "process_message") (Yh guestFn_process_message)M R ltac:(vm_compute;do 2 eexists;reflexivity)H1).
- exact(H2 s R).
- exact(H3 s R).
Qed.
Lemma route_process_message_call start:mapped start ->outside_body start(Yh guestFn_process_create_message) ->outside_body start(Yh guestFn_process_message) ->outside_body start(Yh guestFn_process_message_call).
Proof.
intros M H0 H1 s R.
refine(outside_routes start(Yh guestFn_process_message_call)s[strlit "process_create_message";strlit "process_message"] (path_mapped _ _ _ _ M R)ltac:(vm_compute;reflexivity)_).
intros f N;unfold named in N;cbn[existsb]in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|[N|N]];[ | |discriminate];apply bool_decide_spec in N;subst f.
- exact(delegate_body _ _ _(strlit "process_create_message") (Yh guestFn_process_create_message)M R ltac:(vm_compute;do 2 eexists;reflexivity)H0).
- exact(delegate_body _ _ _(strlit "process_message") (Yh guestFn_process_message)M R ltac:(vm_compute;do 2 eexists;reflexivity)H1).
Qed.
Lemma route_process_transaction start:mapped start ->outside_writer start(Yh guestFn_process_transaction)(strlit "clear_account_preserving_balance") ->outside_body start(Yh guestFn_process_message_call) ->outside_writer start(Yh guestFn_process_transaction)(strlit "increment_nonce") ->outside_writer start(Yh guestFn_process_transaction)(strlit "create_ether") ->outside_writer start(Yh guestFn_process_transaction)(strlit "set_account_balance") ->outside_body start(Yh guestFn_process_transaction).
Proof.
intros M H0 H1 H2 H3 H4 s R.
refine(outside_routes start(Yh guestFn_process_transaction)s[strlit "clear_account_preserving_balance";strlit "process_message_call";strlit "increment_nonce";strlit "create_ether";strlit "set_account_balance"] (path_mapped _ _ _ _ M R)ltac:(vm_compute;reflexivity)_).
intros f N;unfold named in N;cbn[existsb]in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|[N|[N|[N|[N|N]]]]];[ | | | | |discriminate];apply bool_decide_spec in N;subst f.
- exact(H0 s R).
- exact(delegate_body _ _ _(strlit "process_message_call") (Yh guestFn_process_message_call)M R ltac:(vm_compute;do 2 eexists;reflexivity)H1).
- exact(H2 s R).
- exact(H3 s R).
- exact(H4 s R).
Qed.
Lemma route_process_unchecked_system_transaction start:mapped start ->outside_body start(Yh guestFn_process_message_call) ->outside_body start(Yh guestFn_process_unchecked_system_transaction).
Proof.
intros M H0 s R.
refine(outside_routes start(Yh guestFn_process_unchecked_system_transaction)s[strlit "process_message_call"] (path_mapped _ _ _ _ M R)ltac:(vm_compute;reflexivity)_).
intros f N;unfold named in N;cbn[existsb]in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|N];[ |discriminate];apply bool_decide_spec in N;subst f.
- exact(delegate_body _ _ _(strlit "process_message_call") (Yh guestFn_process_message_call)M R ltac:(vm_compute;do 2 eexists;reflexivity)H0).
Qed.
End QdRK.
Module QdRL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QG Qdg QbW QcT QaEv Qaf Qaq QaW QaH Qak Qaj QaEz.
Local Opaque evaluate Yi guestAst.
Lemma YkzL {F}(s t:state 64 F)v:evaluate(YbAV,s)=(Some(panSem.Return v),t) ->Yx t=Yx s.
Proof.
intro E;change(evaluate(panLang.Return(Var Global(strlit "journal_n")),s)=(Some(panSem.Return v),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(FLOOKUP _ _)in E;[|discriminate E].
destruct(_<=?_)in E;[injection E as _<-;reflexivity|discriminate E].
Qed.
Theorem YkzM {F}(start en:state 64 F):code start=Yi ->reached QG.entry_call start Ya4 en ->exists prep,reached QG.entry_call start preparation prep/\reached preparation prep Ya4 en/\Yx en=Yx prep.
Proof.
intros C Site;destruct depth_origins as((D&P) &Only).
destruct(Ygm _ _ _ D P QG.entry_call start en Ya4 C eq_refl eq_refl Site eq_refl)as(p&s&Seen&Edge& [Bad|(f&xs&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
assert(Inv:Ybqw p=true)by(destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];exact Name).
pose proof(Yc7 _ _ _ _ _ C Seen Inv)as In;rewrite Only in In;destruct In as[<-|[]].
destruct checked_child_restore_parents as(_&_&_&_&A&B&D1&E&G).
destruct(YkM _ _ _ _ _ A C Seen eq_refl)as(u5&P5&X5).
destruct(YkM _ _ _ _ _ B C P5 eq_refl)as(u6&P6&X6).
destruct(YkM _ _ _ _ _ D1 C P6 eq_refl)as(u7&P7&X7).
destruct(YkM _ _ _ _ _ E C P7 eq_refl)as(u8&P8&X8).
exists u8;split;[exact P8|];split.
- eapply reached_child;[|exact Edge].
eapply reached_child;[|exact X5].
eapply reached_child;[|exact X6].
eapply reached_child;[|exact X7].
eapply reached_child;[apply reached_root|exact X8].
- change(Yx s=Yx u8).
assert(G5:Yx s=Yx u5)by(unfold YbAa in X5;inversion X5;subst;reflexivity).
assert(G6:Yx u5=Yx u6)by(unfold YbAb in X6;inversion X6;subst;reflexivity).
assert(G7:Yx u6=Yx u7).
{ pose proof(YN _ _ C _ _ P7)as Cu.
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(YbAV,One)))by(vm_compute;reflexivity).
unfold YbAc in X7;inversion X7;subst;match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>destruct En as(vs&Args&L&_);pose proof(Yal _ _ _ _ _ _ _ _ _ Cu Fn L)as Eq end.
- discriminate Eq.
- subst;match goal with H:evaluate(_,_)=(Some(panSem.Return _),_)|-_=>exact(YkzL _ _ _ H)end. }
assert(G8:Yx u7=Yx u8)by(inversion X8;subst;reflexivity).
now rewrite G5,G6,G7,G8.
Qed.
End QdRL.
Module QdRM.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qaw Qcy Qb6 Qfk Qem QbL Qgc QeN Qcl Qcn Qfl QrC Qso Qwq QsZ QMv QWd QPV.
Open Scope N_scope.
Import QcJ QbL QdJE.
Local Opaque inner_limit YgN evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YF4 YtJ Yid.
Import QdQv QdQw QdQu Q7s Q3l QdQr Qav QcT Qaf.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQy Qab QbT QQ.
Import QdRB QdRC QdRE QdGB QdFz QdF0 QUL Qac SiteTracker.
Import Qf1 Qav QcK QcR Qej.
Import FrameIterationWork Qa3 QWI QRM QdRF QdRG.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import finite_map.
Import QdRH Q3u QdRK QdRL QaH Qdg QyN Qcza QcSr.
Definition YkzN(f:funname):=bool_decide(f=strlit "destroy_storage").
Lemma YkzO:forallb(Yrq YiV YkzN)(functions guestAst)=true/\ forallb(YaD(Yiw YiV(fun _=>false))(fun _=>true))(functions guestAst)=true/\ excludes_site(Yiw YiV(fun _=>false))(fun _=>true)QG.entry_call=true/\ YiV QG.entry_call=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YkzP(start e:S):mapped start ->reached QG.entry_call start clear_storage e ->Y5g e ->QbT.Ybq e YEn Ykgm.
Proof.
intros M R(tx&tab&Ts& (_&Slot) &Root).
destruct YkzO as(D&P&Top&Off).
destruct(Ygm YiV(fun _=>false)YkzN D P QG.entry_call start e clear_storage(proj1 M)Top Off R destroy_matches)as(p&u&Path&_& [Bad|(f&args&ls&rt&N&Here&En&E)]);[discriminate Bad|].
unfold YkzN in N;apply bool_decide_spec in N;subst f.
destruct(Ykgs u _ _ _ _(YN _ _(proj1 M)_ _ Path)En)as(_&a&A).
refine(YkTc e inner_limit(path_mapped _ _ _ _ M R)_ ltac:(vm_compute;reflexivity)).
exists tx,tab,a;refine(conj Ts(conj Slot(conj _(or_introl Root))));rewrite E;exact A.
Qed.
Theorem YkzQ:covered_starts(fun _ _ s0 k=>YiOS(set_clock k s0)1).
Proof.
refine(Ya8 _ _ _(Yab _ _(Yab _ _ Ye5 Ycn)Yei)).
intros input ctxt s0 k((D&Facts) &Meter&_).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as((_&Inside) &_).
destruct(Inside(N.le_0_l _))as((_& (Sys&Tx&Res&_) &_) &_).
exact(proj2(YjRV input ctxt s0 k 0 D U1 P1 Res(fun _=>conj Sys Tx))(N.le_0_l _)).
Qed.
Theorem YkzR:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)Ya4).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ycn(Yi9 1 _ YkzQ))).
intros input ctxt s0 k((M&_) &Writers)depth Site.
destruct(YkzM _ _(proj1 M)Site)as(prep&At&Step&Same).
refine(outside_routes _ Ya4 depth[strlit "set_delegation"] (path_mapped _ _ _ _ M Site)ltac:(vm_compute;reflexivity)_).
intros f N;unfold named in N;cbn[existsb]in N;rewrite Bool.orb_false_r in N;apply bool_decide_spec in N;subst f.
intros q x args b ls rt L H E e R.
pose proof(Y8 _ _ _ _ L)as Lex.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Lex))as Mx.
pose proof(QdF0.YXr x _ args b ls rt YcL Mx E ltac:(vm_compute;do 2 eexists;reflexivity))as B;subst b.
pose proof(QcK.Ybz _ _ _ _ _ _ _ _ _ Lex H E)as V.
destruct(Writers _ _ _(Yg3 1 _ _ _ _ At)(Yg3 1 _ _ _ _ Step)Same(Yg3 1 _ _ _ _ V))as(_&_&_&Empty&_).
right;refine(YkzP _ _ M(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ V R))_).
exact(Empty _(Yg3 1 _ _ _ _ R)ltac:(change(1<=clock e+1);lia)).
Qed.
End QdRM.
Module QdRN.
Import Base Classical.
Import words alignment.
Import finite_map.
Import alist.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qan Qah Qai QQ QG QN QJ QY QaT Qat Qau Qaz Qas QZ Qab QU Qac QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qaw QT QaI.
Import Q8Z Q8d QaM ProtectedGlobal Qak QFu.
Import QkC Q9J QET Qh5 QqO Q9g Qbl Q8p QaU.
Import extra.
Import Q6A Qbf QaXr QdG SiteTracker QyX Qfc Qh0 QbX Qb9.
Import Qb3K Qb34 Qby QbYG QaE Qdr QcFC Qb3O QLV QrH QeS Qc0 QXD Qb3J QbXq.
Local Definition edit_name(balance:bool):=if balance then strlit "set_account_balance" else strlit "increment_nonce".
Definition YkzS(flag:bool)(p:prog 64):bool:=match p with|Seq(panLang.Call(Some(None,None))f _)_=>bool_decide(f=edit_name flag) |_=>false end.
Section Edit.
Variable flag:bool.
Local Abbreviation cut:= (before_mark(YkzS flag)YqS).
Local Definition edit_args(balance:bool):list(exp 64):=if balance then[Var Local(strlit "sender");Var Local(strlit "bal")]else[Var Local(strlit "sender")].
Local Definition edit_params(balance:bool):=if balance then[(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])]else[(strlit "addr",One)].
Local Definition allowed f:=bool_decide(f=edit_name false) ||bool_decide(f=edit_name true) ||bool_decide(f=strlit "calculate_blob_gas_price") ||arithmetic_reader 8 f.
Local Example edits_checked:checked_frame_control YRz allowed cut=true/\ (keeps_local(strlit "sender")cut&&nobind(strlit "sender")cut)%bool=true.
Proof. destruct flag;vm_compute;split;reflexivity. Qed.
Local Example edits_bound balance:allcalls(edit_name balance)cut=(if flag&&negb balance then[edit_args balance]else[]) /\ FLOOKUP Yi(edit_name balance)=Some(edit_params balance,(Ysh balance,One)).
Proof. destruct flag,balance;vm_compute;split;reflexivity. Qed.
Lemma sender_edit_entry {F} balance(caller:state 64 F)args body ls rt key:code caller=Yi ->args=edit_args balance ->Ya caller(strlit "sender")key ->QJ.entry_call caller(edit_name balance)args body ls rt ->body=Ysh balance/\ FLOOKUP ls(strlit "addr")=Some(ValWord key).
Proof.
intros C ->S(vs&A&Look&Tick);rewrite C in Look.
pose proof(proj2(edits_bound balance))as Fn;unfold lookup_code in Look;rewrite Fn in Look.
destruct balance;cbn[edit_args extra.OPT_MMAP eval]in A;unfold Ya in S;rewrite S in A.
- destruct(FLOOKUP(locals caller)(strlit "bal"))as[v|]in A;[injection A as<-|discriminate A].
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look];split;[reflexivity|cbn[edit_params list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
- injection A as<-;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look];split;[reflexivity|cbn[edit_params list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.
Theorem YkzT target(watch:state 64 HostMemory.HostMemory->Prop)input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage(regions:word 64->N->Prop):let inv:=fun u:state 64 HostMemory.HostMemory=>YcQ bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\YiH tx storage u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out Ygv price ->reached Ygv price YqS s ->caller_path(YkzS flag)target e YqS s ->lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage -> (forall b len,regions b len ->w2n bs<=w2n b) -> (forall u v,memory v=memory u ->watch u ->watch v) -> (forall balance u v r,reached Ygv price(Ysh balance)u ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->Ya u(strlit "addr")key ->inv u ->evaluate(Ysh balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->w2n log+YP<=w2n bo -> (forall b len a,regions b len ->YD b len a ->~(w2n log<=w2n a<w2n log+YP) ->memory v a=memory u a) ->watch u ->watch v) -> (forall u v r,reached Ygv price Ytc u ->evaluate(Ytc,u)=(Some(panSem.Return r),v) -> (forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v) ->inv s ->watch s ->inv e/\watch e.
Proof.
intros inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above FloorR Wdata Wedit Wprice Init StartW.
set(pair:=fun u=>inv u/\watch u).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rp Site))as Ms.
destruct(YBE _ _ _ _ _ Path)as(last&Before&Last).
destruct(YAg _ _ _ _ _ Path)as(last' &Before' &Clock);rewrite Before in Before';injection Before' as<-.
destruct(Y0v start price lower bo M(Yaa _ _ _ D)U P Rp ltac:(pose proof(Yas _ _ _ _ Site);pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia)Bo)as(scratch&actual&_&_&Names).
destruct(Names _ _ Site)as(Js&_);rewrite J in Js;injection Js as<-.
assert(Frame:forall u v,Yj v=Yj u ->pair u ->pair v).
{ intros u v Fr((Lu&Cu&Eu) &Wu);split;[|exact(Wdata u v(f_equal(@memory _ _)Fr)Wu)]. split;[change(YcQ bs pl rows n bo arr tx log buf regions(Yj v));rewrite Fr;exact Lu|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr Cu)|].
change(YiH tx storage(Yj v));rewrite Fr;exact Eu. }
assert(Calls:YlE cut s pair allowed).
{ intros site u f args pc ls rt At Here NamesOk Call z val Exec AtU.
pose proof(Y8 _ _ _ _ At)as R;pose proof(YeF cut s site u _ args pc ls rt R Here Call)as CutVisit.
pose proof(Y63(YkzS flag)YqS s site u f args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame(Yj u)en eq_refl AtU)as((L&Scan&Empty) &Wu).
apply(Frame z(Yj z)eq_refl).
pose proof(Ydb _ _ _ _(proj1 Ms)At)as Cu.
assert(Edit:forall balance,f=edit_name balance ->pair z).
{ intros balance ->;pose proof(Ygi _ _ _ _ _ _ At Here)as Actual;rewrite(proj1(edits_bound balance))in Actual;destruct(flag&&negb balance)%bool;[destruct Actual as[Eq|[]]|contradiction].
assert(Addr:Ya u(strlit "sender")key)by(unfold Ya;rewrite(YjI _ _ _ _ _(proj2 edits_checked)At);exact Sender).
destruct(sender_edit_entry balance u args pc ls rt key Cu(eq_sym Eq)Addr Call)as(-> &Name).
pose proof(YaP _ _ _ _ CutVisit)as Time;rewrite Before,Exec in Time;cbn[snd]in Time.
destruct(ordinary_sender_edit_regions input ctxt s0 k out price en z lower balance val bs pl rows n bo arr tx log buf cell dir floor key storage regions D U P Out Price Inner Bo(proj1(Names _ _ Inner))ltac:(intros en1 nib At1 Nib NB b len O;specialize(FloorR b len O);lia)SB Bs Arr Floor Tx Cell Buf Code Fit Q Name L Scan Above Empty Exec ltac:(lia))as((Lz&Cz&_&_&Sl&Root) &_&JournalEnd&Words);split;[exact(conj Lz(conj Cz(conj Sl Root)))|exact(Wedit balance en z val Inner(proj1(Names _ _ Inner))Name(conj L(conj Scan Empty))Exec ltac:(lia)JournalEnd Words Wu)]. }
unfold allowed in NamesOk;apply Bool.orb_true_iff in NamesOk as[W|Read].
- apply Bool.orb_true_iff in W as[Either|Bl].
+apply Bool.orb_true_iff in Either as[N|B];apply bool_decide_spec in N||apply bool_decide_spec in B; [exact(Edit false N)|exact(Edit true B)].
+apply bool_decide_spec in Bl;subst f;destruct Call as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(Ytc,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions D Out(reached_trans _ _ _ _ _ _ Price Inner)ltac:(lia)L Scan Exec)as(Lz&Cz&High).
pose proof L as((h&_&_&H&_) &_).
split;[|exact(Wprice en z val Inner Exec High Wu)]. exact(conj Lz(conj Cz(YelT bs pl rows n bo arr tx log buf storage regions en z h L H ltac:(lia)Above Empty(fun a Lo _=>High a Lo)))).
- destruct Call as(vs&Args&Look&Tick);rewrite Cu in Look;pose proof(Yb3 8 f Read vs pc ls rt Look en z _(proj1 Me)Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz&Cz).
split;[|exact(Wdata en z(f_equal fst Data)Wu)]. split;[exact Lz|split;[exact Cz|]];unfold YiH,YeB,Yl;rewrite(f_equal fst Data:memory z=memory en);exact Empty. }
apply(Frame(Yj last)e(eq_sym Last)).
refine(Y2S _ s pair(proj1 Ms)YRz allowed Calls _ _(proj1 edits_checked)s last _(lr0 _ _)Before Logic.I(Frame s(Yj s)eq_refl(conj Init StartW))).
intros p Sp;apply Ydrv;exact(YcrB cut s pair p Sp).
Qed.
End Edit.
End QdRN.
Module QdRO.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qan Qah Qai QQ QG QN QJ QY QaT Qat Qau Qaz Qas QZ Qab QU Qac QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qzn Qbk QT QaI.
Import QS2 QaM ProtectedGlobal Qak QFu.
Import QkC Q9I Q9J QET Qh5 Q2a Q9g QWQ Q8p Qb30 Qbt.
Import extra.
Import Qb39 Qb3J SiteTracker QbX Qb9.
Import Qb3K Qb3L QyJ.
Local Abbreviation mark:=(YfK "acct").
Import Qb3O QdRN.
Section Site.
Variable flag:bool.
Variable target:prog 64.
Local Example shape_checks:first_before mark(YkzS flag)Yun=Some second_account_site/\ arithmetic_prefix mark Yun=true/\spine_slot mark(strlit "sender")Yun=true/\ second_account_site=DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]YqS.
Proof. destruct flag;vm_compute;repeat split;reflexivity. Qed.
Import Qb3N QXD Qdr.
Theorem YkzU input ctxt s0 k out p e lower key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out Yun p ->caller_path(YkzS flag)target e Yun p ->lower<=clock e ->Ya p(strlit "sender")key ->exists bound,reached Yun p YqS bound/\ caller_path(YkzS flag)target e YqS bound/\ Ya bound(strlit "sender")key/\ forall bs pl rows n bo arr tx log buf c dir floor(regions:word 64->N->Prop),w2n YG<=w2n bs ->w2n bs<=floor ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->(forall b len,regions b len ->w2n bs<=w2n b) ->query_owned regions key ->YcQ bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->YcQ bs pl rows n bo arr tx log buf regions bound/\ withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor/\ (forall b len a,regions b len ->YD b len a ->memory bound a=memory p a) /\ forall storage,w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->YiH tx storage p ->YiH tx storage bound.
Proof.
intros D start U P Out Site Path Cut Sender.
destruct shape_checks as(First&Pure&Slots&Shape).
destruct(YxQ mark(YkzS flag)_ _ _ _ _ Path First)as(s&Head&Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as S.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Mp.
pose proof(path_mapped _ _ _ _ Mp Seen)as Ms.
pose proof(YdNa _ _ _ _ _ Head Pure(proj1 Mp))as Data.
assert(Send:Ya s(strlit "sender")key)by(unfold Ya;rewrite(Yzk _ _ _ _ _ _ Head Slots);exact Sender).
rewrite Shape in Tail,Seen.
destruct(YSE(YkzS flag)target e s(strlit "acct")One(strlit "get_account") [Var Local(strlit "sender")]YqS eq_refl Tail)as(pc&ls&rt&value&z&Call&Run&Edge&End).
set(en:=set_locals ls(dec_clock s))in*.
destruct Call as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yal s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
assert(Here:reached Yaq out(Yh guestFn_get_account)en).
{ eapply reached_child;[exact S|rewrite Shape;eapply bound_run with(rt:=rt);exists vs;auto]. }
rewrite(proj1 Ms)in Look.
destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(arg& -> &Name&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as<-.
destruct(YGE input ctxt s0 k out _ en D Out Here)as(owner&nib&B&Nib&Nlo).
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ End))as Time;change(clock e<=clock z)in Time.
eexists;split;[exact(reached_child _ _ _ _ _ _ Seen Edge)|split;[exact End|]].
split;[exact Send|intros bs pl rows n bo arr tx log buf c dir floor regions SB Fl Low Tx Key High Q Layout Scan].
destruct(ordinary_lookup_data p s bs pl rows n bo arr tx log buf regions c dir floor Mp Data ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp))) (Qbk.reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Head))Layout Scan)as(Ls&Cs).
pose proof Ls as((_&_&_&_&_&_&_&_&Bs&_) &_).
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
destruct(ordinary_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value D(reached_trans _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len I;specialize(High b len I);lia)Low Tx Key U P Ls Ce Q Name Run ltac:(lia))as(Lz&Cz&Words).
split;[exact Lz|split].
- exact(withdrawal_scan_catalog_frame z(set_var(strlit "acct")value(set_locals(locals s)z))_ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz).
- split.
+intros b len a I A;change(memory z a=memory p a);rewrite(Words b len a I A).
change(memory s a=memory p a);exact(f_equal(fun mm=>mm a)(f_equal fst Data)).
+intros storage Below Above Empty.
assert(Ee:YiH tx storage en).
{ change(YiH tx storage s);unfold YiH,YeB,Yl;rewrite(f_equal fst Data:memory s=memory p);exact Empty. }
exact(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value D(reached_trans _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len I;specialize(High b len I);lia)Low Tx Key U P Ls Ce Q Name Run ltac:(lia)Below Above Ee).
Qed.
End Site.
End QdRO.
Module QdRP.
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
Import Qagq QT Qaaz QU QQ Qac QJ Qab Qbj QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qagr QdT Qbj Qaa QbXq QC5 QhE QdR4 Qf1 Q3l Qav Qoj.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Definition YkzV f:=copy_allow f||in_list point_reach f.
Example edit_closed:forallb(YaD YiV YkzV)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YkzW {F} p(s t:state 64 F):code s=Yi ->excludes_site YiV YkzV p=true ->reached p s clear_storage t ->False.
Proof.
intros C X At;pose proof(YaR _ _ edit_closed _ _ _ _ C X At)as Bad;vm_compute in Bad;discriminate Bad.
Qed.
Theorem YkzX {F} root(start b t:state 64 F)balance hp:mapped start ->reached root start(YgOU balance)b ->Yn b hp ->w2n hp<=w2n Yy ->YgOW b balance ->reached(YgOU balance)b clear_storage t ->exists mid,reached root start Ywk mid/\reached Ywk mid clear_storage t/\ YdUH b mid hp(Yac hp(n2w 56)) /\w2n hp+56<=w2n(Yac hp(n2w 56))<=w2n Yy/\ Ya mid(strlit "a")hp/\ FLOOKUP(locals mid)(strlit "addr")=FLOOKUP(locals b)(strlit "addr").
Proof.
intros M R H Hi Amount Run;pose proof(path_mapped _ _ _ _ M R)as Mb.
destruct(seq_head _ _ _ _ _ Run)as[(Bad&_)|[Bad|(u&Copy&Rest)]];[discriminate Bad|exfalso;refine(YkzW _ _ _(proj1 Mb)_ Bad);vm_compute;reflexivity|].
destruct(YdUJ b u hp Mb H Hi Copy)as(A&Room&G&Old).
destruct(seq_head _ _ _ _ _ Rest)as[(Bad&_)|[Bad|(mid&Put&Commit)]];[discriminate Bad|exfalso;refine(YkzW _ _ _(proj1(YI _ _ _ _ Copy Mb))_ Bad);destruct balance;vm_compute;reflexivity|].
assert(Width:forall v,eval u(YgOS balance)=Some v ->8*N.of_nat(List.length(flatten v))<=32).
{ intros v Ev;destruct balance.
- destruct(Ydh b u(Some(strlit "a"))(strlit "acct_copy")[Var Local(strlit "a")]Copy)as(pc&ls&sh&val&z&_&_&_&Bind).
change(FLOOKUP(locals u)(strlit "amount")=Some v)in Ev;rewrite Bind in Ev;cbn[YFM]in Ev;rewrite FLOOKUP_UPDATE in Ev.
specialize(Amount eq_refl v Ev);lia.
- pose proof(YgOV u _ _ v Ev);lia. }
set(off:=YgOR balance);assert(Small:off<=8)by(unfold off,YgOR;destruct balance;lia).
assert(At:w2n(hp+n2w off)%w=w2n hp+off)by(apply Yq;pose proof(w2n_lt Yy);lia).
destruct(YMV _ _ u mid None _ 32(Ybj u _ hp(n2w off)A)ltac:(rewrite At;pose proof(w2n_lt Yy);lia)Width Put)as(Gm&Writes).
exists mid;split;[eapply reached_child;[eapply reached_child;[exact R|apply seq_right_run;exact Copy]|apply seq_right_run;exact Put]|].
split;[exact Commit|split].
2: { split;[exact Room|].
destruct(Ydh b u(Some(strlit "a"))(strlit "acct_copy")[Var Local(strlit "a")]Copy)as(pc&ls&sh&val&z&_&_&_&Bind).
pose proof(proj1(YeVJ u mid _ _ Put))as L.
split;[unfold Ya;rewrite L;exact A|rewrite L,Bind;cbn[YFM];rewrite FLOOKUP_UPDATE;reflexivity]. }
split;[rewrite Gm;exact G|].
intros a Low;rewrite Writes;[apply Old;exact Low|left;lia].
Qed.
End QdRP.
Module QdRQ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qc1 Qan Qah Qai QQ QG QN QJ QY Qae QaT Qat Qau Qaz Qas Qab QU Qad Qac QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QKy Qbk QT QaI.
Import QaM QxE ProtectedGlobal Qak QFu.
Import QET Qh5 Qb30 Qbt.
Import extra.
Import SiteTracker QbX Qb9.
Import QbXq Qaaz QbXr QyJ Qby QXD Qb3N Qf1 QaI QdRP QhE Q3l Qca QY.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Theorem YkzY input ctxt s0 k out s t lower balance bs pl rows n bo arr tx log buf cell dir floor key(regions:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out(Ysh balance)s -> (forall en nib,reached Yaq out(Yh guestFn_get_account)en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->forall b len,regions b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n YG<=w2n bs ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->YcQ bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->reached(Ysh balance)s clear_storage t ->lower<=clock t ->exists mid,reached(Ysh balance)s Ywk mid/\ reached Ywk mid clear_storage t/\ YcQ bs pl rows n bo arr tx log buf regions mid/\ withdrawal_scan_catalog mid bs pl rows n bo arr tx log buf cell dir floor/\ (forall b len a,regions b len ->YD b len a ->memory mid a=memory s a) /\ Ya mid(strlit "addr")key/\ (exists copied,Ya mid(strlit "a")copied) /\ forall storage,w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->YiH tx storage s ->YiH tx storage mid.
Proof.
intros D start U P Out Site EF SB Floor Cell Buf Key Fit Q Addr Layout Scan Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as R.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M R)as Ms.
pose proof(reached_root(Ysh balance)s)as Self;rewrite sender_edit_shape in Self at 2;rewrite sender_edit_shape in Run.
destruct(step_call(strlit "a")One(strlit "get_account") [Var Local(strlit "addr")] (YgOU balance)s YiV clear_storage t ltac:(destruct balance;vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Run)as[(pc&ls&rt&Ent&At0)|(pc&ls&rt&value&z&Ent&Get&Shape&Ret&Rest)].
{ pose proof(Qca.entry_body _ _ _ _ _ _(proj1 Ms)Ent)as E;change(pc=Yh guestFn_get_account)in E;subst pc.
exfalso;refine(YkzW _(set_locals ls(dec_clock s))_(proj1 Ms)_ At0);vm_compute;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Self(bound_run _ _ _ _ _ _ _ _ _ Ent))as Enter.
pose proof(reached_child _ _ _ _ _ _ Self(continuation_run _ _ _ _ _ _ _ _ _ _ _ Ent Get Shape Ret))as Next.
destruct Ent as(vs&Args&Look&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yal s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
rewrite(proj1 Ms)in Look;destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(v& -> &Name&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with reached _ ?st _ _=>set(b:=st)in*end.
destruct(YGE input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Enter))as(owner&nib&B&Nib&Nlo).
pose proof Layout as((_&_&_&_&_&_&_&_&Bs&_) &_);change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
pose proof(Yas _ _ _ _ Rest)as Rem;change(clock t<=clock z)in Rem.
destruct(ordinary_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key value D(reached_trans _ _ _ _ _ _ R Enter)Nib Nlo SB ltac:(lia)ltac:(lia) (EF en nib(reached_trans _ _ _ _ _ _ Site Enter)Nib Nlo)Cell Buf Key U P Layout Ce Q Name Get ltac:(lia))as(Lz&Cz&Kz).
assert(Amount:YgOW b balance).
{ intros Bal x X;apply(YgOZ start s balance(proj1 M)R Bal x);unfold b in X;cbn[set_var set_locals locals]in X;rewrite FLOOKUP_UPDATE in X;exact X. }
pose proof Lz as(Group&Bounds&_);pose proof Group as(h&_&_&Hp&_&Limit&_).
destruct(YkzX _ s b t balance h Ms Next Hp Limit Amount Rest)as(mid&At&Commit& (G&Old) &Room&Copied&LocalAddr).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
pose proof(path_mapped _ _ _ _ Ms At)as Mm.
set(top:=Yac h(n2w 56))in*.
assert(Ht:Yn mid top)by(unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Cb:withdrawal_scan_catalog b bs pl rows n bo arr tx log buf cell dir floor)by(exact(withdrawal_scan_catalog_frame z b _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)).
assert(Dm:memaddrs mid=memaddrs b)by(rewrite(proj2 Mm);exact(eq_sym(proj2 Mb))).
assert(Be:be mid=be b)by(rewrite(Qbk.reached_byte_order _ _ _ _ At);symmetry;exact(Qbk.reached_byte_order _ _ _ _ Next)).
destruct(active_catalog_older_frame b mid h top bs pl rows n bo arr tx log buf cell dir floor Mb Group Cb Hp Ht ltac:(apply aligned_align)ltac:(lia)Dm Be(fun a _ E=>Old a E)ltac:(intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity))as(Gm&Cm).
exists mid;split;[exact At|split;[exact Commit|split]].
- exact(Y3N b mid bs pl rows n bo arr tx log buf regions h top Lz Gm Hp Ht ltac:(lia)Dm Be(fun a _ E=>Old a E)).
- split;[exact Cm|split].
+intros base len a Inside W. destruct W as[Left Right].
destruct(Bounds h Hp base len Inside)as(_&_&Hi).
rewrite(Old a ltac:(lia));exact(Kz base len a Inside(conj Left Right)).
+split.
*unfold Ya;rewrite LocalAddr;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
*split;[exists h;exact Copied|]. intros storage Ltx Above Empty.
pose proof(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key storage value D(reached_trans _ _ _ _ _ _ R Enter)Nib Nlo SB ltac:(lia)ltac:(lia) (EF en nib(reached_trans _ _ _ _ _ _ Site Enter)Nib Nlo)Cell Buf Key U P Layout Ce Q Name Get ltac:(lia)Ltx Above Empty)as Ez.
exact(YelT bs pl rows n bo arr tx log buf storage regions b mid h Lz Hp Ltx Above Ez(fun a _ E=>Old a E)).
Qed.
End QdRQ.
Module QdRR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qab QaL QU QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP Qdr QhA.
Import lemmas.
Import QaB.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QaNv QNn QaNw Qnb QaNx QaNz QPX Qt3 QaE QaT Qa0 QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN Qaaw Qaax Qab1 QZ QEC QRR Q3u Qab2 Qbf Qic Q3l Qf1 QhE Qoj Qca.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qas QED QhX QaE QiN QdY QbE Qa0 QZ QaL.
Open Scope N_scope.
Import Qat QbV Qbi Qa9 QdO QQ.
Import Parameters.
Import Ast.
Import QLG QT Qab QN QJ QU Qaz QaT QEC QaB Qa0.
Import extra.
Import QcFA Q3u Qdr QRR QaB Qic QcFB QdR4.
Local Ltac avoid_wd C R:=exfalso;lazymatch type of R with reached ?a ?st _ ?t=>refine(wd_no a st t C _ R);vm_compute;reflexivity end.
Section SenderCommit.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(extra:word 64->N->Prop)(key storage:word 64).
Theorem YkzZ(s e:state 64 F)val:mapped s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->query_owned extra key ->sender_commit_invariant bs pl rows n bo arr tx log buf cell dir floor extra storage s ->Ya s(strlit "addr")key ->Ya s(strlit "a")val ->reached commit s clear_storage e ->Y5g e.
Proof.
intros M Low Past Tx Floor Cell Buf Code Q(Lu&Cu&J&Cap&Sl&Rt)A V Run.
destruct(seq_head _ _ _ _ _ Run)as[(Bad&_)|[Lft|(u&Write&Rest)]];[discriminate Bad|avoid_wd(proj1 M)Lft|].
destruct(Yd3X s u(strlit "set_account") (Var Local(strlit "addr")) (Var Local(strlit "a")) (Yh guestFn_set_account)key val(proj1 M)ltac:(vm_compute;reflexivity)A V Write)as(en0&fin0&rv0&Exec0&K0&Val0&Entry0&Exit0).
assert(Me0:mapped en0)by(change(mapped(Yj en0));rewrite Entry0;exact M).
destruct(YaG(YGm TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a")))_ en0 fin0 rv0 eq_refl Exec0)as(u0&Put0&End0).
pose proof(eq_trans Exit0(Ykz _ _ _ _ End0))as Out0.
destruct(sender_commit_frame bs pl rows n bo arr tx log buf cell dir floor extra storage s en0 Entry0(conj Lu(conj Cu(conj J(conj Cap(conj Sl Rt))))))as(L0&C0&J0&Cap0&Sl0&Rt0).
destruct(ordinary_sender_write_call en0 u0 bs pl rows n bo arr tx log buf cell dir floor extra(Var Local(strlit "addr"))(Var Local(strlit "a"))key val Me0 L0 C0 Low Past Tx Floor Cell Buf Code J0 Cap0 K0 Val0 Q Put0)as(Lv&Cv&Jv&Capv&Store&Words).
destruct(Store storage Sl0)as(Sv&Root).
pose proof(YI _ _ _ _ Write M)as Mu.
lazymatch type of Rest with reached(DecCall ?key0 ?sh0 ?f0 ?xs0 ?tail0)_ _ _=>destruct(step_call key0 sh0 f0 xs0 tail0 u YiV clear_storage e ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Rest)as[(body&ls&rt&Ent&At)|(pc&ls&sh&v&mid& (vs&Args&L&_) &Call&_&_&Tail)]end.
{ pose proof(Qca.entry_body _ _ _ _ _ _(proj1 Mu)Ent)as E;change(body=Yh guestFn_acct_is_empty)in E;subst body;avoid_wd(proj1 Mu)At. }
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 Mu)Call)as Data end.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D&_&B&_).
set(b:=set_var(strlit "e")v(set_locals(locals u)mid))in Tail.
pose proof Lv as((h&os&fs&Hp&Al&Lim&Bf&Tf&Bs&Ts&Bl&Tr&_) &_).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(Ybv _ _ _ _ _ Tr InPeer)as(xs&q0&ys&Eq& (Access&Field) &_).
assert(Up:Y5g b).
{ exists tx,storage;unfold Yan,YeB,Yl;change(globals b=globals u)in G;change(memory b=memory u)in Mem;change(memaddrs b=memaddrs u)in D.
rewrite G,Mem,D;change(FLOOKUP(globals(Yj u))(strlit "ts")=Some(ValWord tx) /\ (memaddrs(Yj u)(tx+n2w 32)%w/\memory(Yj u)(tx+n2w 32)%w=Word storage) /\memory(Yj u)(storage+n2w 56)%w=Word(n2w 0)).
rewrite Out0;refine(conj Ts(conj(conj Access Sv)_));exact(eq_trans Root Rt0). }
assert(Mb:mapped b)by(exact(YI _ _ _ _ Call Mu)).
destruct(seq_head _ _ _ _ _ Tail)as[(Bad&_)|[Test|(z&E&Done)]];[discriminate Bad| |avoid_wd(proj1(YI _ _ _ _ E Mb))Done].
destruct(reached_step _ _ _ _ Test)as[(Bad&_)|(q&x&Edge&Later)];[discriminate Bad|].
inversion Edge;subst.
match type of Later with reached(if ?cond then _ else _)_ _ _=>destruct cond;[|avoid_wd(proj1 Mb)Later]end.
destruct(YIo _ _ _ _ _ Later)as[(Bad&_)|(body&ls1&rt&Ent&At)];[discriminate Bad|].
pose proof(Qca.entry_body _ _ _ _ _ _(proj1 Mb)Ent)as Eq1;change(body=Yh guestFn_destroy_account)in Eq1;subst body.
destruct(seq_head _ _ _ _ _ At)as[(Bad&_)|[First|(z&E&Done)]];[discriminate Bad| |avoid_wd(proj1(YI _(set_locals ls1(dec_clock b))_ _ E Mb))Done].
destruct(YIo _ _ _ _ _ First)as[(Bad&_)|(bb&ls2&rt2&Ent2&At2)];[discriminate Bad|].
destruct(Ykgs(set_locals ls1(dec_clock b))_ _ _ _(proj1 Mb)Ent2)as(-> &_).
destruct(YjOw(set_locals ls2(dec_clock(set_locals ls1(dec_clock b))))_ _(proj1 Mb)At2 ltac:(vm_compute;reflexivity))as(_& ->).
exact Up.
Qed.
End SenderCommit.
End QdRR.
Module QdRS.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qc1 Qan Qah Qai QQ QG QN QJ QY QaT Qat Qaz Qas Qab QU Qac QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qaw QT QaI.
Import Q8Z Q8d QaM ProtectedGlobal Qak QFu.
Import Q9J QET Qh5 QqO Q8p.
Import extra.
Import Qb3J Q6A SiteTracker QbX Qb9.
Import QbXq Qby QXD QcFB QbYG Qu4 QdRQ QdRR QdRP Q3l QhE QaI Qca Q3u.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Theorem Ykza input ctxt s0 k out price s t lower balance bs pl rows n bo arr tx log buf cell dir floor key storage(regions:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out Ygv price ->reached Ygv price(Ysh balance)s ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) -> (forall en nib,reached Yaq out(Yh guestFn_get_account)en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->forall b len,regions b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->YcQ bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n tx+72<=w2n storage ->YiH tx storage s ->reached(Ysh balance)s clear_storage t ->lower<=clock t ->Y5g t.
Proof.
intros D start U P Out Price Site Bo Journal EF SB Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(reached_trans _ _ _ _ _ _ Price Site)as Inner.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YkzY input ctxt s0 k out s t lower balance bs pl rows n bo arr tx log buf cell dir floor key regions D U P Out Inner EF SB ltac:(lia)Cell Buf Code Fit Q Addr Layout Scan Run Cut)as(mid&Visit&Commit&Lm&Cm&Words&A& (copied&V) &Root).
destruct(Y0v start price lower bo M(Yaa _ _ _ D)U P Rp ltac:(pose proof(Yas _ _ _ _ Site);pose proof(Yas _ _ _ _ Run);lia)Bo)as(scratch&actual&Order&Before&Globals).
destruct(Globals _ _ Site)as(Js&Cs&Sk);rewrite Journal in Js;injection Js as<-.
pose proof Layout as((_&_&_&_&_&_&_&_&B&_) &_).
pose proof(YwG input ctxt s0 k out _ s bs scratch D Out Inner B Sk)as Ls.
destruct(Globals _ _(reached_trans _ _ _ _ _ _ Site Visit))as(Jm&Cap&_).
destruct(Root storage ltac:(lia)Above Empty)as(Slot&Zero).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rp(reached_trans _ _ _ _ _ _ Site Visit)))as Mm.
destruct(seq_head _ _ _ _ _ Commit)as[(Bad&_)|[Call|(u&Exec&Done)]];[discriminate Bad| |exfalso;refine(YkzW _ _ _(proj1(YI _ _ _ _ Exec Mm))_ Done);vm_compute;reflexivity].
destruct(YIo _ _ _ _ _ Call)as[(Bad&_)|(body&ls&rt&Ent&At)];[discriminate Bad|].
pose proof(Qca.entry_body _ _ _ _ _ _(proj1 Mm)Ent)as E;change(body=Yh guestFn_modify_state_commit)in E;subst body.
destruct Ent as(vs&Args&Look&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A,V;rewrite A,V in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(Yh guestFn_modify_state_commit,One)))by(vm_compute;reflexivity).
assert(Arg:Ya(set_locals ls(dec_clock mid))(strlit "addr")key/\Ya(set_locals ls(dec_clock mid))(strlit "a")copied).
{ unfold lookup_code in Look;rewrite(proj1 Mm),Fn in Look.
destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <-;split;reflexivity. }
exact(YkzZ bs pl rows n bo arr tx log buf cell dir floor regions key storage(set_locals ls(dec_clock mid))t copied Mm ltac:(lia)ltac:(lia)Tx Floor Cell Buf Code Q(sender_commit_frame bs pl rows n bo arr tx log buf cell dir floor regions storage mid(set_locals ls(dec_clock mid))eq_refl(conj Lm(conj Cm(conj Jm(conj Cap(conj Slot Zero)))))) (proj1 Arg) (proj2 Arg)At).
Qed.
End QdRS.
Module QdRT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qan Qah Qai QQ QG QN QJ Qaf QY QaT Qat Qaz Qas Qab QU QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qaw QT QaI QVw.
Import Q8Z Q8d QS2 QaM ProtectedGlobal Qak QFu.
Import QkC.
Local Abbreviation mark:=(YfK "sender").
Import Q9I Q9J QET Qh5 QqO Q2a Q65 QWQ Q8p.
Import extra.
Import Qb39 Qb3J Q6A SiteTracker QbX Qb9.
Import Qb3K Qb34.
Local Abbreviation check:= (Yh guestFn_check_transaction).
Import Qb3L QcFD QcFI QcFK QXD QbYG QcFG QcFL QdRO QdRN QdRS Qb3O Q3u.
Definition edit_f(flag:bool):=if flag then strlit "set_account_balance" else strlit "increment_nonce".
Definition edit_x(flag:bool):list(exp 64):=if flag then[Var Local(strlit "sender");Var Local(strlit "bal")]else[Var Local(strlit "sender")].
Theorem Ykzb flag target body ls rt t input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key storage:let regions:=Yn0(Yqs bs pl rows n bo arr tx log buf)key in let inv:=fun u:state 64 HostMemory.HostMemory=>YcQ bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf c dir floor/\YiH tx storage u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out Ygv p ->caller_path(YkzS flag)target e Ygv p ->lower<=clock e ->FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n bs+80<=w2n key ->query_owned regions key ->Ya p(strlit "sender")key ->w2n tx+72<=w2n storage ->inv p ->reached Ygv p body(set_locals ls(dec_clock e)) ->QJ.entry_call e(edit_f flag)(edit_x flag)body ls rt ->reached body(set_locals ls(dec_clock e)) (Yh guestFn_destroy_storage)t ->lower<=clock t ->Y5g t.
Proof.
intros regions inv D start U P Out Site Path Cut Bo J SB Bs Arr Floor Tx Low Buf Code Fit Q Sender Above(Lp&Cp&Ep)PathB Ent Destroy TimeT.
destruct(YSE(YkzS flag)target e p(strlit "price")(Comb[One;One;One;One]) (strlit "check_transaction")Yaer Yun eq_refl Path)as(pc&ls0&rt0&value&z&Call&Run&Edge&Tail).
assert(C:code p=Yi)by(exact(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _(reached_trans _ _ _ _ _ _ Out Site))).
destruct Call as(vs&Args&Look&Tick).
pose proof(Yal p _ _ _ _ _ _ _ _ C ProofBatch0076.Qb3L.check_decl Look)as ->.
set(en:=set_locals ls0(dec_clock p))in*.
assert(Slot:FLOOKUP(locals en)(strlit "sender")=FLOOKUP(locals p)(strlit "sender"))by(exact(ProofBatch0076.Qb3L.YemB p vs check ls0 rt0 C Args Look)).
assert(Here:reached Yaq out check en).
{ eapply reached_child;[exact Site|];eapply bound_run with(rt:=rt0);exists vs;exact(conj Args(conj Look Tick)). }
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Time.
change(clock e<=clock z)in Time.
assert(Se:Ya en(strlit "sender")key)by(unfold Ya;rewrite Slot;exact Sender).
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cp)).
destruct(ordinary_check_storage input ctxt s0 k out en z lower bs pl rows n bo arr tx log buf c dir floor key storage value D U P Out Here Run ltac:(lia)SB ltac:(lia)Code Floor Tx Buf Low Fit Q Se Lp Ce Above Ep)as(Lz&Cz&Ez).
set(bound:=set_var(strlit "price")value(set_locals(locals p)z))in*.
assert(Re:reached Ygv p Yun bound)by(eapply reached_child;[apply reached_root|exact Edge]).
assert(Cb:withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame z bound _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)).
assert(Sb:Ya bound(strlit "sender")key)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender).
assert(High:forall b len,regions b len ->w2n bs<=w2n b)by(intros b len[[_ Hi]|[-> ->]];lia).
destruct(YkzU flag target input ctxt s0 k out bound e lower key D U P Out(reached_trans _ _ _ _ _ _ Site Re)Tail Cut Sb)as(q&Seen&Way&Send&Transfer).
destruct(Transfer bs pl rows n bo arr tx log buf c dir floor regions SB ltac:(lia)Low Buf ltac:(lia)High Q Lz Cb)as(Lq&Cq&_&Saved).
pose proof(Saved storage ltac:(lia)Above Ez)as Eq.
pose proof(reached_trans _ _ _ _ _ _ Re Seen)as Second.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Y0v start p lower bo M(Yaa _ _ _ D)U P(reached_trans _ _ _ _ _ _ Out Site)ltac:(pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia)Bo)as(scratch&actual&_&_&Names).
destruct(Names _ _(reached_root Ygv p))as(Jp&_);rewrite J in Jp;injection Jp as<-.
destruct(YkzT flag target(fun _=>True)input ctxt s0 k out p q e lower bs pl rows n bo arr tx log buf c dir floor key storage regions D U P Out Site Second Way Cut Bo(proj1(Names _ _ Second))SB Bs Arr Floor Tx Low Buf ltac:(lia)Fit Q Send Above High ltac:(auto)ltac:(auto)ltac:(auto) (conj Lq(conj Cq Eq))Logic.I)as((Le&Ce' &Ee) &_).
assert(Name:Ya e(strlit "sender")key).
{ unfold Ya;rewrite(QWQ.Yzk _ _ _ _ _(strlit "sender")Way ltac:(destruct flag;vm_compute;reflexivity));exact Send. }
pose proof(YN _ _ C _ _(cut_path_reaches _ _ _ _ _ Path))as CodeE.
destruct(QcFD.sender_edit_entry flag e(edit_x flag)body ls rt key CodeE eq_refl Name Ent)as(-> &Addr).
set(ent:=set_locals ls(dec_clock e))in*.
exact(Ykza input ctxt s0 k out p ent t lower flag bs pl rows n bo arr tx log buf c dir floor key storage regions D U P Out Site PathB Bo(proj1(Names _ _ PathB))ltac:(intros en1 nib At1 Nib NB b len O;specialize(High b len O);lia)SB Bs Arr Floor Tx Low Buf ltac:(lia)Fit Q Addr Le(withdrawal_scan_catalog_frame e ent _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ce')Above Ee Destroy TimeT).
Qed.
End QdRT.
Module QdRU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbRY QcH5 QFu QaM QfF Qdx Qab QJ Qaq Qap Qby QN QT Qak QbX QaH Qkm Qmv.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import SiteTracker QdDo.
Import QdRN QdRT QUX Qnx QeS.
Section Edit.
Variable flag:bool.
Local Abbreviation f:=(edit_f flag).
Fixpoint edit_spine(p:prog 64):bool:=match p with|Seq a b=>if YkzS flag p then negb(mentions f b)else negb(mentions f a)&&edit_spine b|Dec _ _ _ b=>edit_spine b|DecCall _ _ g _ b=>negb(bool_decide(g=f))&&edit_spine b|_=>false end.
Lemma Ykzc {F}(en e:state 64 F)p q args:edit_spine p=true ->lreach p en q e ->YJ q f args ->exists tail,caller_path(YkzS flag)(Seq(panLang.Call(Some(None,None))f args)tail)e p en.
Proof.
revert en;induction p;intros en Check At Here;cbn[edit_spine]in Check;try discriminate Check.
all:lazymatch type of At with|lreach(Seq ?a ?b)_ _ _=>destruct(YkzS flag(Seq a b))eqn:H in Check; [apply negb_true_iff in Check;destruct(lreach_seq _ _ _ _ _ _ _ At Here)as[First|(z&Run&Bad)]; [|rewrite(Y5N _ _ _ _ _ _ Bad Here)in Check;discriminate];unfold YkzS in H;destruct a;try discriminate H;repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end;destruct(lreach_plain _ _ _ _ _ First)as(-> & ->);destruct Here as(-> & ->);exists b;apply at_mark;exact H|apply andb_true_iff in Check as(No&Next);apply negb_true_iff in No;destruct(Yza _ _ _ _ _ _ _ At Here No)as(z&Run&Rest);destruct(IHp2 z Next Rest Here)as(tail&Way);exists tail;eapply Yxi;eassumption] |lreach(Dec _ _ _ _)_ _ _=>destruct(lreach_dec _ _ _ _ _ _ _ _ _ At Here)as(v&Read&Sh&Rest);destruct(IHp _ Check Rest Here)as(tail&Way);exists tail;eapply after_dec;[reflexivity|exact Read|exact Sh|exact Way] |lreach(DecCall _ _ _ _ _)_ _ _=>apply andb_true_iff in Check as(No&Next);destruct(Yfy _ _ _ _ _ _ _ _ At)as[(-> &_)|(pc&ls&rt&val&mid&Call&Run&Sh&Rt&Rest)]; [destruct Here as(-> &_);apply negb_true_iff in No;assert(X:bool_decide(f=f)=true)by(apply bool_decide_spec;reflexivity);congruence|destruct(IHp _ Next Rest Here)as(tail&Way);exists tail;eapply after_bind;[reflexivity|exact Call|exact Run|exact Sh|exact Rt|exact Way]]end.
Qed.
End Edit.
Section Site.
Variable flag:bool.
Local Abbreviation f:=(edit_f flag).
Lemma Yi8z {F}(en e:state 64 F)q args:lreach Yae en q e ->YJ q f args ->exists mid tail,evaluate(Qc4.fresh_tx_call,en)=(None,mid) /\args=edit_x flag/\ caller_path(YkzS flag)(Seq(panLang.Call(Some(None,None))f args)tail)e(Ydv false)mid.
Proof.
intros Path Here.
assert(All:allcalls f Yae=[edit_x flag])by(destruct flag;vm_compute;reflexivity).
pose proof(Ygi _ _ _ _ _ _ Path Here)as A;rewrite All in A;destruct A as[Eq|[]].
rewrite Yh8U in Path.
destruct(Yza _ _ _ _ _ _ _ Path Here ltac:(destruct flag;vm_compute;reflexivity))as(mid&Run&Rest).
destruct(Ykzc flag mid e(Ydv false)q args ltac:(destruct flag;vm_compute;reflexivity)Rest Here)as(tail&Way).
exists mid,tail;exact(conj Run(conj(eq_sym Eq)Way)).
Qed.
End Site.
End QdRU.
Module QdRV.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QdO Qan Qah Qai QQ QG QN QJ QY QaT Qat Qaz Qas Qab QaQ.
Import panLang.
Import Qaw QT QaI.
Import Q8Z Q8d QS2 QaM Qnx ProtectedGlobal Qak QFu.
Import QkC Q9J QET Qh5 QqO.
Import extra.
Import Qb3J Q6A SiteTracker QbX Qb9.
Import QcGP QoN QQG QcGB QbL QgG Qbd QaW QXX QcF4 QS2 QET Qr5 QG QJ QN QT QQ QY Qaw Qah Qai QaI Qak QbY Qc4 Qab Qnx Qh5 Qas QaM.
Import Parameters.
Import Qas QG QN QT QJ QQ QY.
Import QET Qak Qnx Qc4 Qai QbL QcGi.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QdRN QdRT QcK Q3u.
Section Site.
Variable flag:bool.
Local Example edit_price_path:first_before(YfK "price")(YkzS flag)(Ydv false)=Some Ygv.
Proof. destruct flag;vm_compute;reflexivity. Qed.
  Theorem Ykzd tail body ls rt t input ctxt s0 k first en m e lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let guard:=YgP first bo arr pl rows n bs ws in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->guard init) -> (forall u v r,reached QG.entry_call start Yae u ->evaluate(Yae,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdC iter ->YyQ iter) ->reached QG.entry_call start Yae en ->evaluate(Qc4.fresh_tx_call,en)=(None,m) ->caller_path(YkzS flag) (Seq(panLang.Call(Some(None,None))(edit_f flag)(edit_x flag))tail)e(Ydv false)m ->lower<=clock e ->mapped first ->YoE start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->QJ.entry_call e(edit_f flag)(edit_x flag)body ls rt ->reached body(set_locals ls(dec_clock e)) (Yh guestFn_destroy_storage)t ->lower<=clock t ->Y5g t.
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code Ent Destroy TimeT.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as B.
assert(Te:lower<=clock en)by(pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(Ycd _ _ _ U P)as(Up&Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(YhnU _ _ Fresh);pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached QG.entry_call start YdC iter ->YyQ iter)by(intros iter T R;exact(Input iter ltac:(lia)R)).
destruct(Yhls start first(lower+1)bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)as(decoded&recipient&Dec& (Named&Rc&Rng&RF&hp&fp&sp&Ap&_&Room) &Al&KR).
destruct(YxQ(YfK "price") (YkzS flag)_ _ _ _ _ Path edit_price_path)as(p&Head&Tail).
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct(YhnV input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded D U P Seed Body Input At Named Fresh Head ltac:(lia)Mf Output Low Sponge Bo ltac:(lia))as(key&ts&log&buf&dir&floor&Sender&Fit&Q&Fl&Buf&Size&L&C&BoP&J&Qs&Ls&Hts&PriceWords&storage&Above&Empty).
assert(Rm:reached QG.entry_call start(Ydv false)m)by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ Head))as Rp.
destruct ProofBatch0117.QcF4.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&Site).
pose proof(Yc7 YiI _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
set(target:=Seq(panLang.Call(Some(None,None))(edit_f flag)(edit_x flag))tail)in*.
assert(To:reached Ygv p body(set_locals ls(dec_clock e))).
{ eapply QcK.Ybz with(f:=edit_f flag)(args:=edit_x flag)(rt:=rt);[eapply reached_child;[exact(cut_path_reaches _ _ _ _ _ Tail)|apply seq_left_run]|split;reflexivity|exact Ent]. }
exact(Ykzb flag target body ls rt t input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf ws dir floor key storage D U P Ro Site Tail Time BoP J Sponge ltac:(lia)Arr Fl ltac:(lia)Low Size Code Fit Qs Sender Above(conj Ls(conj C Empty))To Ent Destroy TimeT).
Qed.
End Site.
End QdRV.
Module QdRW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcb QG Qd5 Qb8 QaiF QQ Qah QJ QN QT Qac QU Qaw Qai Qan Qab QaM.
Import lemmas.
Import extra.
Import asm.
Import panLang.
Import Parameters SourceSemantics.
Import QnE QbY QaX QG QQ QN QT QJ QaI Qai Qac.
Import alignment.
Import Qd5.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import QaA Qak QQ Qdi QgW QaX QG.
Import SourceSemantics.
Import Qah QaT QG Qaw QU Qan Qac Qak QaX Qb8.
Import words alignment.
Import QdO Qan QaT Qat QaQ.
Import ProtectedGlobal QFu.
Import SiteTracker QbX.
Import Qr5 QvP Qb8 Qmv Qb3r QcGn Qdc QnE QPM QaP QaX QWA QG QJ QN QT QU QQ Qac Qaw Qah Qai QaI QbY Qcb Qab Qh5 Qas QET QaM Qak.
Import QnE QLe QSB Qd5.
Open Scope N_scope.
  Theorem Ykze input ctxt s0 k(sc:state 64 HostMemory.HostMemory)lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yae sc ->lower<=clock sc ->exists b sys bo arr pl rows n bs cell,reached QG.entry_call start YaM b/\lower<=clock b/\ reached YaM b(Yh guestFn_process_unchecked_system_transaction)sys/\lower<=clock sys/\ globals sys=globals b/\memory sys=memory b/\ FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) /\Ya b(strlit "pl")pl/\ w2n YG<=w2n cell/\w2n cell+8<=w2n bs/\YbR b bo arr pl rows n bs cell.
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as B.
destruct(YJp start sc M Site)as(init&head&ordinal&ls0&val&last&Seen&ToEn&_).
pose proof(Yas _ _ _ _ ToEn)as Ti.
destruct(Yhnt input ctxt s0 k init lower(n2w 0)0 D M B U P Seen ltac:(lia)ltac:(lia))as(b&bret&h&hret&Rb&_&Beacon&_&_&Ch&Hist&Ci&_).
pose proof(evaluate_clock _ _ _ _ Hist)as Th.
destruct beacon_call_shape as(S&A).
pose proof Beacon as Run;rewrite A in Run.
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid0&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(Yh guestFn_process_unchecked_system_transaction,One)))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as Eq;subst pc.
assert(Rsys:reached YaM b(Yh guestFn_process_unchecked_system_transaction)(set_locals ls(dec_clock b))).
{ assert(CallAt:reached YaM b YjF b)by(rewrite S;eapply reached_child;[apply reached_root|apply seq_left_run]).
eapply reached_child;[exact CallAt|];rewrite A;apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkD _ _ _ _ Run)]]. }
pose proof(evaluate_clock _ _ _ _ Body)as Tb.
assert(Cb:clock(set_locals(locals b)mid0)=clock mid0)by reflexivity.
pose proof(Yas _ _ _ _ Rsys)as Tsb.
destruct(Yhnq input ctxt s0 k b _ lower D Rb Rsys ltac:(lia)U P)as(bo&arr&pl&rows&n&bs&cell&Ws&Pl&Sp&Lo&Cat).
exists b,(set_locals ls(dec_clock b)),bo,arr,pl,rows,n,bs,cell;split;[exact Rb|split;[lia|split;[exact Rsys|split;[lia|split;[reflexivity|split;[reflexivity|]]]]]].
exact(conj Ws(conj Pl(conj Sp(conj Lo Cat)))).
Qed.
End QdRW.
Module QdRX.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import QT Qag Qan QaI QQ Qac QJ QY QN Qak Qh5.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QG Qai Qag QJ Qaf QT QN Qah Qaw QQ QaH QY Qab Qak Qac QaI Qan Qaz Qbz QaB Qgr QmN Qb8 QbY Qd5 Qa6 Qcd QdK Qe8 QfA Qh5 QqO QXX QoN QQG QIu QT6 QkP Qqw QxA QJc QuY Q2h Q9n QH7 QcII QMn QcIK QcIL QcIM QcIN Qc3y.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QKn QcIO QcIP QkV Qc3z QcD6 QdRW QbYN QcCt.
Definition Ykzf(start en:state 64 HostMemory.HostMemory)lower:=exists b bo arr pl rows n bs ws,let guard:=YgP b bo arr pl rows n bs ws in(forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->guard init) /\ (forall u v rv,reached QG.entry_call start Yae u ->evaluate(Yae,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->guard u ->guard v) /\ (forall iter,lower<=clock iter ->reached QG.entry_call start YdC iter ->YyQ iter) /\ mapped b/\YoE start b bo arr/\w2n ws+8<=w2n bs/\ w2n YG<=w2n bs/\w2n bs+80<=w2n bo/\w2n bo<=w2n arr/\w2n(YE bs)+64<=w2n arr+128/\guard en.
Theorem Ykzg input ctxt s0 k lower en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Yhq start(lower+1) ->reached QG.entry_call start Yae en ->lower+1<=clock en ->Ykzf start en(lower+1).
Proof.
intros D start U P Res64 Ren Time.
assert(Res:YhrI(fun ws=>w2n YG<=w2n ws)start(lower+1)).
{
intros b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw.
destruct(Res64 b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(SysJ&Rest).
split;[|exact Rest].
intros be E;split;[|exact(SysJ be E)].
intros ls rv z sys Entry Root Guard Rows Word Run Cut.
pose proof(YhS9 input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E)as Room.
pose proof(YgPg Yk2 sys input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)as Band.
exact(Yhgv input ctxt s0 k b sys z(lower+1)bs pl rows n bo arr ws(be+n2w 32)%w rv D Rb Pl Entry Root U P Cut Run Cat Sw Low Band Room(fun j=>Yhgc Yk2 sys j input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)).
}
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as B.
destruct(Ykze input ctxt s0 k en(lower+1)D U P Ren Time)as(b&sys&bo&arr&pl&rows&n&bs&ws&Rb&Tb&Rsys&Tsys&Gsys&Msys&Ws&Pl&Sw&Low&Cat).
pose proof(reached_trans _ _ _ _ _ _ Rb Rsys)as Root.
pose proof(Yeiu input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Receipt.
pose proof(Yeix input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Seed.
destruct(Y9u input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as(BsBase&Tables&KeyBo).
pose proof(Yhnw input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Vectors.
destruct Vectors as(rcs0&count0&logs&logdata&stable&data& (_&_&_&Fields) &_).
destruct(Fields 64(n2w 0)ltac:(right;right;right;right;right;left;reflexivity))as(_&_&Zero).
pose proof(YewP input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Rows.
pose proof Receipt as(pub&rcs&count&_&_&_&BsBo&BoR&RA&_).
pose proof Cat as(_&_&_&hp&dir&parts&records&zones&keybuf&floor&_&_&_&_&_&KeyEnd&_).
assert(BoLo:88<=w2n bo)by(change sourceBase with 2701131776 in BsBase;lia).
assert(BoArr:w2n bo<=w2n arr)by lia.
assert(Sponge:w2n YG<=w2n bs)by lia.
assert(Gb:YgP b bo arr pl rows n bs ws b).
{ split;[exact(path_mapped _ _ _ _ M Rb)|split;[split|split]].
- exact(YPv b bo arr pl rows n bs ws _ Cat Zero).
- intros c ->;exact Cat.
- reflexivity.
- exact Rows. }
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(SysJ&BodyGap&Spans).
destruct(YYp start b(lower+1)M B U P Rb Tb)as(before&Rbefore&ToB&BeB&Entry).
pose proof(Yas _ _ _ _ ToB)as Tbb.
destruct(YYO input ctxt s0 k(lower+1)D U P before Rbefore ltac:(lia))as(be&hpE&Be&Hp&Room&Digit&Loc).
assert(BeAtB:FLOOKUP(globals b)(strlit "be")=Some(ValWord be))by(rewrite BeB;exact Be).
destruct(Entry(be+n2w 32)%w hpE Hp Room)as(Mfirst&BoB).
assert(Ehp:hpE=bo).
{ pose proof(proj1(proj1(proj2 Gb)))as(h0&key0&owner0&tab0&_&_&_&_& (N&_) &_).
rewrite BoB in N;injection N as E;exact E. }
subst hpE.
pose proof location_keys_checked as(CSk&CJ&CBs&CNib&CWs).
pose proof(proj2(Yaf _ _ CBs _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key(strlit "bs")YdE YpB=true)ToB))as KBs.
pose proof Cat as((BsG0&_) &_).
assert(XBs:w2n bs+72<=w2n(be+n2w 32)%w).
{ apply(proj2(proj2(proj2(proj2(proj2 Loc)))));rewrite<-KBs;exact BsG0. }
assert(Bs88:88<=w2n bs)by(change sourceBase with 2701131776 in BsBase;lia).
pose proof(proj1(proj2 Tables))as BeforeKey.
assert(KeyBound:w2n(YE bs)+52<=w2n bo).
{ destruct(Ym5 input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) & (index&h&key&log&owner&tab&_&Key&_&_&_&KeyEnd2&LogEnd&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-;rewrite Sk in Key;injection Key as<-;lia. }
assert(KeyX:w2n(YE bs)+52<=w2n(be+n2w 32)%w).
{ destruct(Ym5 input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-.
rewrite(proj2(Yaf _ _ CSk _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key sk_key YdE YpB=true)ToB))in Sk.
pose proof(proj1(proj2(proj2(proj2 Loc)))_ Sk);lia. }
assert(K88:88<=w2n(YE bs))by lia.
assert(KBo24:w2n(YE bs)+24<=w2n bo)by lia.
destruct beacon_call_shape as(Sb&Ab).
destruct history_call_is_system as(hargs&Ah).
assert(BeaconJ:forall bret,evaluate(YjF,b)=(None,bret) ->lower+1<=clock bret -> (YgP b bo arr pl rows n bs ws b/\YkX b bs bo/\memory b(be+n2w 32)%w=memory b(be+n2w 32)%w) ->YgP b bo arr pl rows n bs ws bret/\YkX bret bs bo/\memory bret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros bret Run0 T0 J0.
assert(CallAt:reached YaM b YjF b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run0,CallAt.
exact(Y6I input ctxt s0 k b b bret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low(reached_trans _ _ _ _ _ _ Rb CallAt)(YN _ _(proj1 M)_ _ Rb)Run0 T0(proj1(SysJ be BeAtB))before(YN _ _(proj1 M)_ _ Rbefore)(reached_trans _ _ _ _ _ _ ToB CallAt)Loc K88 KBo24 KeyX J0). }
assert(HistJ:forall h hret,reached YlK b Yja h ->evaluate(Ygk,h)=(None,hret) ->lower+1<=clock hret -> (YgP b bo arr pl rows n bs ws h/\YkX h bs bo/\memory h(be+n2w 32)%w=memory b(be+n2w 32)%w) ->YgP b bo arr pl rows n bs ws hret/\YkX hret bs bo/\memory hret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros h hret Rh Run0 T0 J0.
assert(CallAt:reached Yja h Ygk h).
{ change(reached(Seq Ygk Yhd)h Ygk h);eapply reached_child;[apply reached_root|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rb Rh)CallAt)as Rs.
rewrite Ah in Run0,Rs.
exact(Y6I input ctxt s0 k b h hret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low Rs(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Rb Rh))Run0 T0(proj2(SysJ be BeAtB)h hargs Rh Ah)before(YN _ _(proj1 M)_ _ Rbefore)ltac:(rewrite<-Ah;exact(reached_trans _ _ _ _ _ _ ToB(reached_trans _ _ _ _ _ _ Rh CallAt)))Loc K88 KBo24 KeyX J0). }
assert(JointAt:forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->lower+1<=clock init ->YgP b bo arr pl rows n bs ws init/\YkX init bs bo/\memory init(be+n2w 32)%w=memory b(be+n2w 32)%w)by(intros init R Ti;exact(Yhr1 input ctxt s0 k b b init(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D M B U P BoLo ltac:(lia)Room XBs Rb eq_refl(conj Gb(conj(Yewe b bs bo BsBase Tables)eq_refl))BeaconJ HistJ R Ti)).
assert(Init:forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->YgP b bo arr pl rows n bs ws init)by(intros init R;exact(proj1(JointAt init R(Yewb start en init(lower+1)M Ren ltac:(lia)R)))).
assert(InitC:forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->YgP b bo arr pl rows n bs ws init/\YkX init bs bo)by(intros init R;pose proof(JointAt init R(Yewb start en init(lower+1)M Ren ltac:(lia)R))as(G0&H0&_);exact(conj G0 H0)).
assert(KW:Yhqm start(lower+1+1)).
{ intros b' init be' Rb' R Ti Beb.
pose proof(YeT start b' b(proj1 M)Rb' Rb)as ->.
rewrite BeAtB in Beb;injection Beb as<-.
exact(proj2(proj2(JointAt init R ltac:(lia)))). }
assert(StateAt:forall x,reached QG.entry_call start Yae x ->lower+1<=clock x ->YgP b bo arr pl rows n bs ws x/\YkX x bs bo).
{ intros x Rx Tx.
exact(Yewd start b x(lower+1)bo arr pl rows n bs ws M B U P InitC(fun u v rv Ru Ev Tv C=>proj1(BodyGap u v rv Ru Ev Tv(proj1 C)(proj2 C)))Rx Tx). }
assert(Body:forall u v rv,reached QG.entry_call start Yae u ->evaluate(Yae,u)=(Some(panSem.Return rv),v) ->lower+1<=clock v ->YgP b bo arr pl rows n bs ws u ->YgP b bo arr pl rows n bs ws v).
{ intros u v rv Ru Ev Tv _;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu&Hu);exact(proj1(proj1(BodyGap u v rv Ru Ev Tv Gu Hu))). }
exists b,bo,arr,pl,rows,n,bs,ws.
refine(conj Init(conj Body(conj(fun iter T R=>proj1(Spans iter T R))(conj(path_mapped _ _ _ _ M Rb)(conj Seed(conj Low(conj Sponge(conj BsBo(conj BoArr(conj _(proj1(StateAt en Ren Time)))))))))))). lia.
Qed.
End QdRX.
Module QdRY.
  Import Qby QaH QcZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qdc QbB QU ProtectedGlobal.
Import Parameters.
Import QG QQ QY Qbw QbN QaX Qa5.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import QhI QbY Qab Qat QfS Qa9.
Import alignment.
Import QbX Qd7 QfF Qgk Qap.
Import Qee.
Import extra.
Import option.
Import QbM QaQ Qas Qt5.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import Qca QcK.
Import QiB Qa2 Qa7 Qg6 Qbe QqE Qha.
Import Qf0 QgI QgM QC3 QzZ Qww.
Import QUk QaNl QHu QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QNI QKL.
Import words alignment.
Import SourceSemantics Parameters.
Import Qas Qbw Qat Qby QN QT QJ QU QG QQ QY QbN QaX QaT Qab QbX Qd7.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QbX Qd7 QN QT QJ QU QG QQ QY QbN QaX QaT Qab QNI QYN Qb1F.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
Import QaX Qa5 QbB QHu Qg6 Qd7 QcZ Qcoh QZg QcxQ.
Definition Ykzh(start:state 64 HostMemory.HostMemory)msg site q sc els e u ls rt val mid c:=In site[Yh5;YcT] /\q=site/\reached QG.entry_call start site sc/\Ya sc(strlit "m")msg/\ QJ.entry_call sc(strlit "process_message_call")[Var Local(strlit "m")]YhO els One/\ e=set_locals els(dec_clock sc) /\reached site sc YhO e/\Ya e(strlit "msg")msg/\ follows_route YpR YhO e Yd9 u/\follows_route[seq_first;conditional_yes]Yd9 u create_branch u/\ reached QG.entry_call start create_branch u/\reached Yd9 u create_branch u/\Ya u(strlit "msg")msg/\ QJ.entry_call u(strlit "account_deployable")YFz(Yh guestFn_account_deployable)ls rt/\ evaluate(Yh guestFn_account_deployable,set_locals ls(dec_clock u))=(Some(panSem.Return val),mid) /\ reached create_branch u QcZ.creation_body c/\Yj c=Yj mid/\clock c<=clock mid/\ Ya c(strlit "msg")msg/\reached QG.entry_call start QcZ.creation_body c.
Theorem Ykzi(start c:state 64 HostMemory.HostMemory):mapped start ->reached QG.entry_call start QcZ.creation_body c ->exists msg site sc els e u ls rt val mid,Ykzh start msg site site sc els e u ls rt val mid c.
Proof.
intros Map Rc;pose proof(proj1 Map)as C.
destruct(Yj2E _ _ _ _ _ start c creation_callers C Rc)as(p&v&m&lc&In0&Rv&Mv&Mc&Ec&Eqc&VC).
destruct In0 as[<-|[]].
rename m into msg.
destruct(YeX _ _ _ _ start v create_route_checked C Rv)as(e&Re&Steps).
destruct(Yj2E _ _ _ _ _ start e route_callers C Re)as(site&sc&m&els&In2&Rsc&Msc&Me&Enter&Ee&CE).
pose proof(YcTH _ _ _ _(strlit "msg")e v create_route_checked ltac:(vm_compute;reflexivity)(YN _ _ C _ _ Re)Steps)as Lm.
assert(m=msg)by(unfold Ya in Mv,Me;rewrite Mv,Me in Lm;injection Lm as E0;exact(eq_sym E0)).
subst m.
change(follows_route(YpR++[seq_first;conditional_yes;binding_tail;seq_second])YhO e creation_call v)in Steps.
destruct(YHH _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
destruct(YV7 e u p(YN _ _ C _ _ Re)Prefix)as(Slot& ->).
assert(Ru:reached QG.entry_call start Yd9 u)by exact(reached_trans _ _ _ _ _ _ Re(YdD _ _ _ _ _ Prefix)).
pose proof(YHH[seq_first;conditional_yes][binding_tail;seq_second]Yd9 u creation_call v Suffix)as(q&b&Pick&Rest).
pose proof Pick as Shape;rewrite(proj2 Ysu)in Shape.
destruct Shape as(q1&u1&D1&E1&q2&u2&D2&E2&Q&T);cbn[descend]in D1,D2;injection D1 as<-;injection D2 as<-;subst q u2.
assert(b=u)by(inversion E1;subst;inversion E2;subst;reflexivity).
subst b.
pose proof(YdD _ _ _ _ _ Pick)as Inner.
pose proof(reached_trans _ _ _ _ _ _ Ru Inner)as Rb.
destruct Rest as(cont&z& [= <-] &Bind&f&y& [= <-] &Guard&_&T);subst y.
change(child_run create_branch u YL5 z)in Bind;change(child_run YL5 z creation_call v)in Guard.
destruct(Ymq _ _ _ _ _ _ _ _ u z YbWY(YN _ _ C _ _ Rb)Bind)as(pc&ls&rt&val&mid&EnterD&RunD& ->).
assert(Tail:reached create_branch u creation_call v)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact Bind]|exact Guard]).
unfold YL5 in Guard;inversion Guard;subst.
lazymatch goal with E:evaluate(If YDO Yt7 panLang.Skip,_)=(None,_) |- _=>apply YbWX in E;subst end.
pose proof(Qca.entry_body u _ _ _ _ _(YN _ _ C _ _ Rb)EnterD)as Body;change(pc=Yh guestFn_account_deployable)in Body;subst pc.
assert(Mu:Ya u(strlit "msg")msg)by(unfold Ya in Mv|- *;cbn[set_var set_locals locals]in Mv;rewrite FLOOKUP_UPDATE in Mv;exact Mv).
exists msg,site,sc,els,(set_locals els(dec_clock sc)),u,ls,rt,val,mid.
unfold Ykzh.
assert(Late:clock(set_locals lc(dec_clock(set_var(strlit "dep")val(set_locals(locals u)mid))))<=clock mid)by(change(clock mid-1<=clock mid);lia).
repeat match goal with|- _/\ _=>split end;try assumption;try reflexivity.
exact(reached_trans _ _ _ _ _ _ Tail VC).
Qed.
End QdRY.
Module QdRZ.
    Import QYy QZy QhA.
Import Q6w.
Import Q4C Qas.
Import QUS Q0q Qgk Qaw QbL QcK QXH QGS QJ QVV QJm Qx9 QSb.
Import QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qaw Qah QQ QaH Qgk QAi Qai QJ Qab QQt QcG QkY QbL QfF QY QN QG Qby.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w Q0G Qap.
Import alignment.
Import QT8 Qcvf Q4D QSb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qx9 QSR Q5T QY1 Q5l Qxd Qcvk Qclf Qclz Q22 QcwB Qcm0.
Import QcwC.
Import Qcvg QcwD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcwF QcwG Qi4 QcQ0 QfI QLN QSR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa2 Qlp.
Import Qat QYX.
Import Qcwp Qcwq Qcwr QcxO QcxP QcvR QT8 QcwD QaX QZg QmH Qhv QkV Qbw QaI QRe.
  Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcxQ QZg QcZ.
    Import Qcxm QcxL Qcwp QcxP QmO QlO Qat Qcxn QaM Qqg Qcxj Qcxl QT8 Qcxq.
Local Opaque evaluate Yi guestAst.
  Import QdRY QxM Q3u.
Theorem Ykzj input ctxt s0 k lower(c:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Ymw start(lower+1) ->Yfe start(lower+1) ->Yhq start(lower+1) ->lower+1+1<=clock c ->reached QG.entry_call start QcZ.creation_body c ->exists sc bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base,YOF start(lower+1)sc c bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base.
Proof.
intros D start U P Systems Txs Rest TimeP R.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Ykzi start c M R)as(msg&site&sc&els&e&u&lsd&rtd&val&mid&In0&_&Rsc&Msc&Enter&Ee&CE&Me&Steps&Pick&Ru&_&Mu&EnterD&RunD&DC&SameC&Late&Mc&Rc).
assert(ToP:reached site sc QcZ.creation_body c).
{ exact(reached_trans _ _ _ _ _ _ CE(reached_trans _ _ _ _ _ _(YdD _ _ _ _ _ Steps)(reached_trans _ _ _ _ _ _(YdD _ _ _ _ _ Pick)DC))). }
pose proof(Yas _ _ _ _ ToP)as Tsc.
destruct In0 as[<-|[<-|[]]].
{ exfalso;subst e.
exact(system_never_creates input ctxt s0 k(lower+1)sc u els msg D U P Rsc Msc ltac:(lia) (reached_trans _ _ _ _ _ _ Rsc CE)Me Steps Pick). }
pose proof(YM6 input ctxt s0 k sc lower D U P Systems Txs Rest Rsc ltac:(lia))as Facts.
destruct(YLd input ctxt s0 k sc lower D U P Systems Txs Rest Rsc ltac:(lia))as(Reserve&Links&FeeSite).
pose proof Facts as(e1&b1&bo1&arr1&pl1&rows1&n1&bs1&ws1&_&_&_&_&_&_&_&_&_& (env&Indexed) &_).
assert(Indexed1:YD0 start sc env(lower+1)).
{ destruct Indexed as((pr&md&R1&R2&R3&R4&R5&R6) &pre&mid0&fst0&bs0&pl0&rows0&n0&bo0&arr0&ws0&cells0& (A1&A2&A3&A4&A5)).
assert(Lo:lower+1<=clock env)by lia.
split;[exists pr,md;exact(conj R1(conj R2(conj R3(conj R4(conj Lo R6)))))|].
exists pre,mid0,fst0,bs0,pl0,rows0,n0,bo0,arr0,ws0,cells0;exact(conj A1(conj A2(conj A3(conj Lo A5)))). }
subst e.
destruct(YjNg input ctxt s0 k lower sc u c mid els lsd rtd val msg D U P(fun m0 Hm=>YR0 input ctxt s0 k lower D U P Rest sc m0 Rsc ltac:(lia)Hm) (Y5B input ctxt s0 k(lower+1) (lower+1)sc env D U P Systems Txs Indexed1(N.le_refl _))Facts Reserve Links(FeeSite(ex_intro _ env Indexed1))Rsc Enter Steps Pick Mu EnterD RunD ltac:(lia)DC SameC Mc)as(bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&packet&stop&base&Entry&WarmC&ReadsC).
exists sc,bo,arr,pl,rows,n,bs,ws,msg,tx,log,buf,dir,floor,fence,first,packet,stop,base;exact Entry.
Qed.
Import Qcl Qcn QcR Qej QrC Qcy Qb6 Qai QbL Qaw.
Theorem Ykzk:covered_starts(fun _ _ s0 k=>forall c,reached QG.entry_call(set_clock k s0)QcZ.creation_body c ->Y5g c).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 3 _ Ycn)(Yi9 3 _ Yei)))).
intros input ctxt s0 k(D&Facts&Meter&_)c Root.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock(k+3)s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
destruct(Ycd _ _ _ U1 P1)as(U2&P2).
destruct(proj2 Meter 0 U1 P1)as((_&Inside) &_).
destruct(Inside(N.le_0_l _))as((_& (Sys&Tx&Res&_) &_) &_).
destruct(Ykzj input ctxt s0(k+3)1(Ycw 3 c)D U2 P2 Sys Tx Res ltac:(change(3<=clock c+3);lia) (Yg3 3 _ _ _ _ Root))as(sc&bo&arr&pl&rows&n&bs&ws&msg&tx&log&buf&dir&floor&fence&first&packet&stop&base&_&_&_&_&_&_&_&_&_&_&_&_&_& (_&Cold&_) &_).
exact(YenI _ _ _ Cold).
Qed.
End QdRZ.
Module QdRa.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QQ QJ QY Qfk Qem Qgc QeN Qcl Qcn Qfl Qso Qwq QsZ QMv QWd QPV.
Open Scope N_scope.
Import QcJ Qhv QdJE.
Local Opaque inner_limit YgN evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YF4 YtJ Yid.
Import QdQv QdQw QdQu QdQx Q7s Q3l QdQr Qaf.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQy QdR2 QBZ Qab QKV QQ.
Import QdRB QdRC QdRE QdGB QdFz QdF0 QUL Qac SiteTracker Qaq.
Import Qf1 QcK QcR.
Import FrameIterationWork Qa3 QWI QdRF QdRG.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import finite_map.
Import QdRH QdRK QdRL QaH Qdg QyN QdRM QdRZ QdDo Qkm Qoj Qaj QaL Qdr QZ.
Local Abbreviation creation:=(Yh guestFn_process_create_message).
Lemma creation_direct_memory(c x:S)q args:mapped c ->lreach creation c q x ->YJ q(strlit "destroy_storage")args ->Yx x=Yx c.
Proof.
intros M L H.
cbv[Yh guestFn_process_create_message body]in L.
destruct(Qkm.Yfy _ _ _ _ _ _ _ _ L)as[(-> &_)|(b&ls&rt&val&u&E&Run&_&_&Lex)].
{ destruct H as[Bad _];discriminate Bad. }
pose proof(QdF0.YXr c _ _ b ls rt YbAV M E ltac:(vm_compute;do 2 eexists;reflexivity))as B;subst b.
destruct(QdDo.lreach_dec _ _ _ _ _ _ _ _ _ Lex H)as(v&_&_&Tail).
destruct(QdDo.lreach_seq _ _ _ _ _ _ _ Tail H)as[First|(z&_&Later)].
- destruct(QdDo.lreach_plain _ _ _ _ _ First)as(_& ->).
exact(YkzL _ _ _ Run).
- pose proof(QdDo.Y5N _ _ _ _ _ _ Later H)as Bad;vm_compute in Bad;discriminate.
Qed.
Theorem direct_creation_destroy:covered_starts(fun _ _ s0 k=>outside_writer(set_clock k s0)creation(strlit "destroy_storage")).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ycn Ykzk)).
intros input ctxt s0 k((M&_) &Empty)c R q x args b ls rt L H E e Rest.
pose proof(path_mapped _ _ _ _ M R)as Mc.
pose proof(creation_direct_memory _ _ _ _ Mc L H)as Same.
pose proof(Y8 _ _ _ _ L)as Lex.
pose proof(YN _ _(proj1 Mc)_ _ Lex)as Cx.
destruct(Ykgs x args b ls rt Cx E)as(-> &_).
destruct(YjOw(set_locals ls(dec_clock x))clear_storage e Cx Rest ltac:(vm_compute;reflexivity))as(_& ->).
pose proof(reached_trans _ _ _ _ _ _ R(QcK.Ybz _ _ _ _ _ _ _ _ _ Lex H E))as Site.
right;refine(YkzP _ _ M Site _).
destruct(Empty c R)as(tx&tab&Ts& (Access&Slot) &Root).
assert(G:globals x=globals c)by exact(f_equal snd Same).
assert(A:memory x=memory c)by exact(f_equal fst Same).
assert(Ad:memaddrs x=memaddrs c)by exact(eq_trans(proj2(path_mapped _ _ _ _ Mc Lex))(eq_sym(proj2 Mc))).
exists tx,tab;change(FLOOKUP(globals x)(strlit "ts")=Some(ValWord tx) /\ Yan x tx 32 tab/\YeB x tab).
unfold Yan,YeB,Yl;rewrite G,Ad,A;exact(conj Ts(conj(conj Access Slot)Root)).
Qed.
End QdRa.
Module QdRb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbRY QcH5 QFu QaM QcZ Qd7 QfF Qdx Qaj Qab Qbf QQ Qac QJ Qaq Qap Qby QN QT QU Qak QbX QaH Q3u QxM Qkm QlD Qmv QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcH6 SiteTracker QdDo.
Local Abbreviation increment:=(Yvl(strlit "increment_nonce")[Var Local(strlit "target")]).
Local Abbreviation clear:= (Yvl(strlit "destroy_storage")[Var Local(strlit "target")]).
Local Abbreviation target_exp:=(panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 32)])).
Local Abbreviation target_decl:=(Dec(strlit "target")One target_exp(Seq clear YhoJ)).
Theorem Ykzl {F}(en site:state 64 F)msg tx fence q args:mapped en ->Ya en(strlit "msg")msg ->storage_before en tx fence ->lreach creation_body en q site ->YJ q(strlit "increment_nonce")args ->exists z,reached creation_body en YhoJ z/\ evaluate(Yvl(strlit "mark_account_created")[Var Local(strlit "target")],z)=(None,site) /\ reached creation_body en(Seq increment YfG)site/\ args=[Var Local(strlit "target")] /\ Yx z=Yx en/\memaddrs z=memaddrs en/\be z=be en/\ forall key,Yl en msg 32=Word key ->Ya z(strlit "target")key.
Proof.
intros M Msg Storage Path Here.
change(lreach(DecCall(strlit "snapshot")One(strlit "state_snapshot") []target_decl)en q site)in Path.
destruct(Yfy _ _ _ _ _ _ _ _ Path)as[(-> &_)|(p&ls&rt&value&mid&Ent&Snap&S1&S2&DecPath)].
{ destruct Here as[X _];discriminate. }
assert(Step:child_run creation_body en target_decl(set_var(strlit "snapshot")value(set_locals(locals en)mid))).
{ cbv[creation_body Yh guestFn_process_create_message body];econstructor;eassumption. }
destruct Ent as(vs&Args&Look&Tick).
set(d:=set_var(strlit "snapshot")value(set_locals(locals en)mid))in*.
assert(Rd:reached creation_body en target_decl d)by(exact(reached_child _ _ _ _ _ _(reached_root _ _)Step)).
rewrite(proj1 M)in Look.
pose proof(Yb3 10(strlit "state_snapshot")eq_refl vs p ls rt Look(set_locals ls(dec_clock en))mid _(proj1 M)Snap)as Data.
destruct(evaluate_invariants _ _ _ _ Snap)as(D&_&B&_).
assert(Md:mapped d)by(exact(path_mapped _ _ _ _ M Rd)).
destruct(QdDo.lreach_dec _ _ _ _ _ _ _ _ _ DecPath Here)as(v&Read&Sh&SeqPath).
assert(Word:exists w,v=ValWord w).
{ exact(YfI v(eq_sym Sh)). }
destruct Word as(w& ->);set(caller:=set_var(strlit "target")(ValWord w)d)in*.
assert(Rc:reached creation_body en(Seq clear YhoJ)caller)by(eapply reached_child;[exact Rd|eapply dec_run;[exact Read|reflexivity]]).
destruct(QdDo.Yza _ _ _ _ _ _ _ SeqPath Here eq_refl)as(z&Clear&Rest).
assert(Rz:reached creation_body en YhoJ z)by(eapply reached_child;[exact Rc|econstructor;exact Clear]).
unfold YhoJ in Rest.
destruct(QdDo.Yza _ _ _ _ _ _ _ Rest Here eq_refl)as(marked&ExecuteMark&Next).
destruct(QdDo.lreach_seq _ _ _ _ _ _ _ Next Here)as[Plain|(y&_&Bad)].
2:{ pose proof(QdDo.Y5N _ _ _ _ _ _ Bad Here)as X;vm_compute in X;discriminate. }
destruct(QdDo.lreach_plain _ _ _ _ _ Plain)as(-> & ->).
destruct Here as[_ Eq];subst args.
assert(AtMark:reached creation_body en(Seq increment YfG)marked)by(eapply reached_child;[exact Rz|econstructor;exact ExecuteMark]).
destruct(Y8p caller z _ _ Clear)as(pc&env&sh&v&fin& (argv&Actual&Lookup&Ck) &Execute&Shape& ->).
assert(Fn:FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(Yh guestFn_destroy_storage,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Md)Fn Lookup)as ->.
assert(Empty:storage_before(set_locals env(dec_clock caller))tx fence).
{ refine(YFx en _ tx fence Storage D _ _).
- rewrite(f_equal snd Data:globals mid=globals en);reflexivity.
- intros a _ _;exact(f_equal(fun x=>fst x a)Data). }
pose proof(YSH(set_locals env(dec_clock caller))fin v Md(YenI _ tx fence Empty)Execute)as Clean.
destruct(evaluate_invariants _ _ _ _ Execute)as(D1&_&B1&_).
exists(set_locals(locals caller)fin);split;[exact Rz|split;[exact ExecuteMark|split;[exact AtMark|split;[reflexivity|split;[exact(eq_trans Clean Data)|split;[exact(eq_trans D1 D)|split;[exact(eq_trans B1 B)|]]]]]]].
intros key Cell;assert(Nd:Ya d(strlit "msg")msg)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg).
destruct(YKx d(strlit "msg")32 w Read)as(ptr&Named&ReadCell).
unfold Ya in Nd,Named;rewrite Nd in Named;injection Named as<-.
change(Yl mid msg 32=Word w)in ReadCell;unfold Yl in ReadCell;rewrite(f_equal fst Data:memory mid=memory en)in ReadCell;change(Yl en msg 32=Word w)in ReadCell;rewrite Cell in ReadCell;injection ReadCell as<-.
unfold caller,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QdRb.
